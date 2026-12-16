#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using U=uint32_t;
using W=uint64_t;
constexpr int T=1<<23,G=16384,off=7*T;
struct Leaf { W w; int m, to[2], len[2]; };
vector<int> caps;
vector<Leaf> leaves;
vector<W> start;
void check(bool b) { if(!b)throw runtime_error("raw check"); }
void visit(W w,int m,int f) {
    if(m>=caps[min(f,int(caps.size())-1)]){
        start.push_back(w<<(64-m)); leaves.push_back({w,m,{0,0},{0,0}});
    }else for(int b=0;b<2;b++)visit(2*w+b,m+1,f+(b!=int(w&1)));
}
void trie(int n) {
    visit(0,1,0);
    check(int(start.size())==n && is_sorted(start.begin(),start.end()));
    for(int b=0;b<2;b++) {
        int j=b?n-1:0;
        for(int i=0;i<n;i++){
            W v=(b?~start[i]:start[i])>>1;
            if(!b)while(j+1<n&&start[j+1]<=v)++j;
            if(b)while(start[j]>v)--j;
            check(v>=start[j] && (v>>(64-leaves[j].m))==leaves[j].w);
            leaves[i].to[b]=j;
            int len=leaves[i].m+1-leaves[j].m;
            check(len>=0 && len<=leaves[i].m);
            leaves[i].len[b]=len;
        }
    }
}
auto t0=chrono::steady_clock::now();
int secs(){return chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now()-t0).count();}
template<int D,int M,int N,int H>
struct Challenge {
    static constexpr int S=M-D, K=N/2;
    int q[N], ell[G+1],ent,soft[22529];
    U prior[N];
    struct Cell {int x[2][H];};
    struct Row {int v[H];};
    void cost(const Leaf& leaf, Cell& row) const {
        alignas(64) U reg[2][N],sel[N];
        W w=leaf.w;
        int m=leaf.m;
        if(w&1)reverse_copy(prior,prior+N,reg[0]);
        else copy(prior,prior+N,reg[0]);
        for(int t=0;t<m;t++) {
            U *a=reg[t&1],*b=reg[1-(t&1)];
            int bit=(w>>t)&1;
            U *c=b+(bit?K:0),*e=b+(bit?0:K);
            const U *p=a+(bit?K:0),*r=a+(bit?0:K);
            #pragma omp simd
            for(int j=0;j<K;j++) {
                c[j]=max(1u,(D*p[j]+S*(a[j*2]+a[j*2+1])+M/2)/M);
                e[j]=max(1u,(D*r[j]+M/2)/M);
            }
        }
        U *p=reg[m&1];
        for(int i=0;i<K;i++) {
            U a=S*(p[i*2]+p[i*2+1]);
            for(int j=i;j<N;j+=K) {
                U total=a+D*p[j];
                sel[j]=clamp<U>((W(a)*G+total/2)/total,1,G-1);
            }
        }
        for(int b=0;b<2;b++) {
            for(int i=0;i<N;i++){
                U x=(i/K==b)?ell[G-sel[i]]:0;
                U y=ell[sel[b*K+i/2]]+q[b?N-1-i:i];
                reg[0][i]=(D*x+S*y+M-1)/M;
            }
            for(int t=0;t<m;t++){
                U *x=reg[t&1],*y=reg[1-(t&1)];
                U *u=x+(((w>>(m-t-1))&1)?K:0);
                #pragma omp simd
                for(int i=0;i<K;i++){
                    y[2*i]=(D*x[2*i]+S*u[i]+M-1)/M;
                    y[2*i+1]=(D*x[2*i+1]+S*u[i]+M-1)/M;
                }
            }
            for(int i=0;i<H;i++){
                U *x=reg[m&1]+i*(N/H);
                int g=int(*max_element(x,x+N/H))+ent;
                row.x[b][i]=g-g/480+(g%480<0);
            }
        }
    }
    static inline void push(const int *a,int *b,int bit) {
        const int *u=a+(bit?H/2:0);
        #pragma omp simd
        for(int i=0;i<H/2;i++){
            b[2*i]=(D*U(a[2*i])+S*U(u[i])+M-1)/M;
            b[2*i+1]=(D*U(a[2*i+1])+S*U(u[i])+M-1)/M;
        }
    }
    int advance(const Leaf& w,const Cell& cost,const Row *bias,const Row& old,Row& out,int center,bool record) const {
        alignas(64) int score[2][H], temp[2][H];
        for(int b=0;b<2;b++){
            const int *v=bias[w.to[b]].v;
            if(b){reverse_copy(v,v+H,temp[0]);v=temp[0];}
            for(int j=w.len[b]-1,u=1;j>=0;j--,u^=1){
                push(v,temp[u],(w.w>>j)&1);
                v=temp[u];
            }
            #pragma omp simd
            for(int j=0;j<H;j++)score[b][j]=v[j]+cost.x[b][j];
        }
        int best=-50*T;
        #pragma omp simd reduction(max:best)
        for(int j=0;j<H;j++){
            int a=score[0][j],b=score[1][j];
            int idx=min(22528,(15*min(1<<22,abs(a-b)))>>8);
            int diff=max(a,b)+soft[idx]-old.v[j];
            if(record)best=max(best,diff);
            out.v[j]=clamp(old.v[j]+((5*(diff-center))>>3),0,2*off);
        }
        return best;
    }
    void run(int n,int steps,int target) {
        for(auto& x:prior)cin>>x;
        for(auto& x:ell)cin>>x;
        for(auto& x:q)cin>>x;
        cin>>ent;
        for(auto& x:soft)cin>>x;
        check(bool(cin) && soft[0]==(T+479)/480 && ell[G]==0);
        trie(n);
        cout<<D<<"/"<<M<<" leaves "<<n<<" cells "<<W(n)*H<<" secs "<<secs()<<endl;
        Cell *costs=new Cell[n];
        Row *a=new Row[n],*b=new Row[n];
        for(int j=0;j<n;j+=250000){
            #pragma omp parallel for schedule(static)
            for(int i=j;i<min(j+250000,n);i++) {
                cost(leaves[i],costs[i]);
                fill_n(a[i].v,H,off);
            }
            if(!j||j%1000000==0||n<=j+250000)cout<<"prices "<<min(j+250000,n)<<" secs "<<secs()<<endl;
        }
        for(int j=1;j<=steps;j++){
            int center=a[0].v[0]-off;
            int peak=-50*T;
            bool record=j==1 || j%50==0 || j==steps;
            #pragma omp parallel for schedule(static) reduction(max:peak)
            for(int i=0;i<n;i++)peak=max(peak,advance(leaves[i],costs[i],a,a[i],b[i],center,record));
            if(record)cout<<"pass "<<j<<" peak "<<peak<<" secs "<<secs()<<endl;
            if(j==steps)check(peak==target);
            swap(a,b);
        }
        delete[] costs; delete[] a; delete[] b;
    }
};
int main() {
    int rate,n,steps,target,num;
    cin>>rate>>n>>steps>>target>>num;
    check(bool(cin)&&num>0 && num<=16&&n>0&&n<8000000&&steps>0);
    caps.resize(num);
    for(auto& c:caps)cin>>c;
    switch(rate){
        case 40: Challenge<2,5,2048,64>().run(n,steps,target);break;
        case 45: Challenge<9,20,2048,64>().run(n,steps,target);break;
        case 55: Challenge<11,20,2048,64>().run(n,steps,target);break;
        case 60: Challenge<3,5,1024,128>().run(n,steps,target);break;
        default: return 2;
    }
}
