#include <algorithm>
#include <bit>
#include <cstdint>
#include <limits>
#include <vector>

using I = std::int64_t;
constexpr int half = WIDTH / 2;
#ifdef FULL_PREDICTOR
constexpr int predictorStride = 1;
#else
constexpr int predictorStride = 2;
#endif
constexpr I shift = I{1} << 33;
constexpr I factor = FACTOR;
static_assert(factor == TOTAL * 1024 || (TOTAL == 7 && factor == TOTAL * 262144));
constexpr I offset = I{1} << 54;
static_assert(WIDTH >= 8 && WIDTH <= 8192 && (WIDTH & (WIDTH - 1)) == 0);
static_assert(0 < DROP && DROP < TOTAL && TOTAL <= 40);
static_assert(0 <= RADIUS && RADIUS <= 9 && RADIUS * (TOTAL - DROP) <= DROP);

// Both entries of a register pair have the same successor on a keep.
static I *push(I *x, I *work, const std::uint8_t *word, int length) {
    for (int j = 0; j < length; ++j) {
        const I *kept = x + word[j] * half;
        for (int z = 0; z < half; ++z) {
            I y = (TOTAL - DROP) * kept[z] + TOTAL - 1;
            work[2*z] = (DROP * x[2*z] + y) / TOTAL;
            work[2*z+1] = (DROP * x[2*z+1] + y) / TOTAL;
        }
        std::swap(x, work);
    }
    return x;
}

// A leading one is the anchor; a leading zero counts toward the gap.
static I panel(const std::uint32_t *table, int word, const I *first) {
    constexpr int size = WIDTH / 8;
    if (word < size) return 0;
    int gap = word >= half ? 0 : word >= 2*size ? 1 : 2;
    std::uint32_t code = table[(word >> (2-gap)) - size];
    I t = code % 16;
    if (gap == 0 && first)
        return (__int128(code / 16) * factor * first[t] + first[16]-1)/first[16];
    I price = gap == 0 ? t*(t+1) : gap == 1 ? -2*RADIUS*t : 2*RADIUS*RADIUS;
    return (code / 16) * price * factor;
}

// Downward log via a chord on the normalized mantissa. Inputs are in [1, 2^47].
static I chord(std::uint64_t x, const I *grid) {
    int e = std::bit_width(x)-1;
    std::uint64_t mantissa = (x << (63-e)) >> 15;
    int j = (mantissa >> 32) - 65536;
    I rem = mantissa & 0xffffffff;
    return e*grid[65536] + grid[j] + ((grid[j+1]-grid[j])*rem >> 32);
}

// Only a proposal: the caller verifies the final potential with unbounded integers.
extern "C" void balance(int size, const std::int32_t *edges, const I *peaks, I *v) {
    std::vector<I> temp(size);
    for (int round = 0; round < 900; ++round) {
        for (int i = 0; i < size; ++i) {
            auto step = [&](int e) { return __int128(peaks[e]) + v[edges[4*e+2]]; };
            auto x = (v[i] + 3*std::max(step(2*i), step(2*i+1))) / 4;
            temp[i] = std::clamp<__int128>(x, -(I{1} << 61), I{1} << 61);
        }
        std::copy(temp.begin(), temp.end(), v);
    }
}

#ifdef FLAG_BITS
constexpr int registers = 1 << FLAG_BITS;
static_assert(FLAG_BITS > 0 && FLAG_BITS <= 8 && registers <= WIDTH);

extern "C" void prepare(int count, int block, const std::int32_t *edges, const std::uint8_t *text,
                        const std::int32_t *offsets, const std::int32_t *tokens, const I *loss, I *out) {
    constexpr I pad = I{1} << 46;
    #pragma omp parallel for schedule(dynamic, 64)
    for (int i = 0; i < (count << block); ++i) {
        auto leaf = edges + 8*(i >> block);
        int length = leaf[1] + block;
        std::uint8_t word[130];
        for (int j = 0; j < block; ++j) word[j] = (i >> (block-1-j)) & 1;
        std::copy_n(text+leaf[0], leaf[1], word+block);
        I *dest = out + i*registers;
        for (int j = offsets[i]; j < offsets[i+1]; ++j) {
            int omit = length + j - offsets[i+1];
            int flip = (tokens[j] & 1) * (registers-1);
            for (int dropped = 0; dropped < 2; ++dropped) {
                const I *row = loss + ((tokens[j] & ~1) + dropped)*registers;
                I a[registers], b[registers];
                I *x = a, *y = b;
                for (int z = 0; z < registers; ++z) x[z] = pad + row[z ^ flip];
                for (int k = 0; k < length; ++k) {
                    if (dropped && k == omit) continue;
                    for (int z = 0; z < registers; ++z) {
                        I keep = x[word[k]*(registers/2) + z/2];
                        y[z] = (DROP*x[z] + (TOTAL-DROP)*keep + TOTAL-1)/TOTAL;
                    }
                    std::swap(x, y);
                }
                for (int z = 0; z < registers; ++z) dest[z] += x[z] - pad;
            }
        }
    }
}
#endif

extern "C" int scan(int count, int symbols, int stride, const std::int32_t *edges, const std::uint8_t *text,
                    const std::int32_t *bias, const std::uint16_t *codes, const std::uint32_t *local,
                    const I *prediction, const I *keep, const I *drop, const I *prices, const I *start, I *peaks,
                    const std::int32_t *delta, const I *first, const I *alphabet, const I *grid,
                    I *residual, I *pairs
#ifdef FLAG_BITS
                    , const I *prepared, const std::int32_t *supplement
#endif
                    ) {
    int invalid = 0;
    #pragma omp parallel for schedule(dynamic, 32) reduction(|:invalid)
    for (int index = 0; index < count; ++index) {
        auto edge = edges + 4*index;
        auto word = text + edge[0];
        auto sel = codes + index*half;
        auto value = [=](int i) {
            I v = I(bias[i]) + (delta ? delta[i >> stride] : 0);
#ifdef FLAG_BITS
            if (supplement) v += supplement[i];
#endif
            return v;
        };
        int bit = index % 2, length = edge[1], exit = edge[3];
        I site[WIDTH], continuation[WIDTH], a[WIDTH], b[WIDTH];
        bool valid = std::all_of(sel, sel+half, [=](int code) { return code < symbols; });
        if (!valid) {
            invalid = 1;
            continue;
        }
        for (int z = 0; z < WIDTH; ++z) {
            site[z] = prediction[(bit ? WIDTH-1-z : z)/predictorStride] + keep[sel[z/2]];
            if (z/half == bit) site[z] += drop[sel[z % half]];
            continuation[z] = (shift + value(edge[2]*WIDTH + (bit ? WIDTH-1-z : z))) * factor;
        }
        auto cost = push(site, a, word, length);
        auto future = push(continuation, b, word+length-exit, exit);
        I peak = std::numeric_limits<I>::min();
        for (int z = 0; z < WIDTH; ++z) {
            I extra = 0;
            if constexpr (RADIUS > 0) {
                auto row = local + index*(WIDTH/4);
                extra = panel(row, z, first) + panel(row + WIDTH/8, WIDTH-1-z, first);
            }
            I x = cost[z] + future[z] + extra + (prices ? prices[index] : 0)
                  - (shift + value((index/2)*WIDTH + z))*factor;
#ifdef FLAG_BITS
            if (!residual) x += prepared[index*registers + z/(WIDTH/registers)];
#endif
            if (residual) residual[index*WIDTH + z] = x;
            peak = std::max(peak, x);
        }
        peaks[index] = peak;
    }
    if (invalid || !residual) return invalid;

    #pragma omp parallel for schedule(dynamic, 32)
    for (int index = 0; index < count; ++index) {
        auto edge = edges + 4*index;
        auto word = text + edge[0];
        int bit = index % 2, length = edge[1], dest = edge[2], exit = edge[3];
        auto left = codes + dest*WIDTH;
        auto right = codes + index*half;
        I refund[WIDTH], continuation[WIDTH], a[WIDTH], b[WIDTH];
        for (int z = 0; z < WIDTH; ++z) {
            constexpr I unit = I{1} << 23;
            I l = alphabet[left[bit ? half-1-z/2 : z/2]];
            I x = (unit-l) * alphabet[right[z/2]];
            I y = l * (unit - (z/half == bit ? alphabet[right[z % half]] : 0));
            I gain = 2*(chord(x+y, grid)-grid[65536]-1)-chord(x, grid)-chord(y, grid)-168;
            refund[z] = offset - DROP*(TOTAL-DROP)*std::max<I>(0, gain)/TOTAL;
        }
        auto saving = push(refund, a, word, length);
        I peak = std::numeric_limits<I>::min();
        for (int change = 0; change < 2; ++change) {
            auto next = residual + (2*dest+change)*WIDTH;
            int action = 4*(index/2) + 2*(change ^ bit) + bit;
            I extra = start ? start[action] : 0;
            for (int z = 0; z < WIDTH; ++z)
                continuation[z] = offset + next[bit ? WIDTH-1-z : z];
            auto second = push(continuation, b, word+length-exit, exit);
            for (int z = 0; z < WIDTH; ++z) {
                I x = residual[index*WIDTH+z] + second[z] - offset + extra;
#ifdef FLAG_BITS
                x += prepared[action*registers + z/(WIDTH/registers)];
#endif
                peak = std::max(peak, x + (change ? 0 : saving[z]-offset));
            }
        }
        pairs[index] = peak;
    }
    return 0;
}
