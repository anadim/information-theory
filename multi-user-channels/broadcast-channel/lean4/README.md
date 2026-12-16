# Reproducing the Zero-Axiom Lean 4 Broadcast Channel Proof

This directory contains the complete, zero-`sorry`, zero-custom-axiom Lean 4 formalization (`46` files, `Lean v4.35.0-rc3`) proving:

- `K2.K2_capacity_region_uncomputable` — no computable function approximates the private-message capacity region of every finite rational two-receiver discrete memoryless broadcast channel within any fixed finite tolerance.
- `K2.K2_sum_capacity_uncomputable` — same for private sum capacity.
- `K2.no_computable_alphabet_family_algorithm` — no computable procedure generates alphabet-size-specific capacity approximation algorithms as alphabet sizes grow.
- Plus 5 additional strengthenings (`ℓ₂` Hausdorff distance, max-alphabet generator, sum-capacity generator, and uniform approximation schemes).

Both independent Palomar-grade adversarial audits — [`KERNEL-AUDIT-1.md`](KERNEL-AUDIT-1.md) (124,593 transitive declarations replayed at trust level 0) and [`KERNEL-AUDIT-2.md`](KERNEL-AUDIT-2.md) — returned **`PALOMAR-CERTIFIED`**.

## Scope

This formalization covers **two-receiver discrete memoryless broadcast channels with growing alphabets**: operational sum capacity and capacity region, inapproximable to any fixed finite additive error (plus nonexistence of computable alphabet-indexed solver generators).

It does **not** cover:
- **Marton undecidability** (the audited proof traversal does not reach `MartonOneUse`).
- **The fixed 17-output alphabet result.**
- **The fixed-percentage claim for channels with strictly positive transitions.**
- **The other channel rows** (interference, relay, diamond, index coding, network coding, feedback, source coding, and multiple descriptions).

---

## Step-by-Step Reproduction

### Prerequisites
- Linux or macOS (x86_64 or arm64), ~20 GB free disk space, `git`, `curl`.
- Install `elan` (the Lean 4 toolchain manager) if you do not already have it:

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
```

### 1. Clone this repository

`lakefile.toml` imports both `teorth/pfr` (`rev = 3dc4c45214d4fc62391a9250b6d6cea41adbe9e9`) and `vidick/MIPRE-formalization` (`rev = 5926bdff5db621f44682a101007ef2fe3ae8d970`) directly via git, fetched automatically by Lake from `lake-manifest.json`.

```bash
git clone <repository-url>
cd information-theory/multi-user-channels/broadcast-channel
```

### 2. Fetch prebuilt Mathlib `.olean` cache & build `K2.MainTheorem`

```bash
cd lean4
# Download prebuilt Mathlib cache (avoids hours of compiling Mathlib from scratch)
lake exe cache get

# Compile the full 46-file formalization
lake build K2
```

### 3. Verify Zero `sorry`, Zero Custom Axioms, and Exact Kernel Axiom Output

```bash
# Confirm zero sorry, zero admit, zero custom axiom declarations, zero unsafe/native_decide
grep -rnwE 'sorry|admit|sorryAx|native_decide|implemented_by|extern' K2/ | grep -v '^[^:]*:[0-9]*:\s*--' || echo "CLEAN: 0 matches"
grep -rnE '^\s*(private |protected )?axiom' K2/ || echo "CLEAN: 0 custom axioms"

# Independent Lean 4 kernel check in module mode (isolates private PFR import from Mathlib)
lake env lean --stdin << 'EOF'
module
public import K2.MainTheorem
#check (K2.K2_sum_capacity_uncomputable : K2.SumCapacityUncomputable)
#check (K2.K2_capacity_region_uncomputable : K2.CapacityRegionUncomputable)
#check (K2.K2_capacity_region_uncomputable_L2 : K2.CapacityRegionUncomputableL2)
#check (K2.no_computable_alphabet_family_algorithm : K2.NoComputableAlphabetAlgorithmFamily)
#check (K2.no_computable_max_alphabet_algorithm_family : K2.NoComputableMaxAlphabetAlgorithmFamily)
#check (K2.no_computable_sum_capacity_alphabet_algorithm : K2.NoComputableSumCapacityAlgorithmFamily)
#check (K2.no_sum_capacity_approximation_scheme : K2.NoSumCapacityApproximationScheme)
#check (K2.no_capacity_region_approximation_scheme : K2.NoCapacityRegionApproximationScheme)
#print axioms K2.K2_sum_capacity_uncomputable
#print axioms K2.K2_capacity_region_uncomputable
#print axioms K2.K2_capacity_region_uncomputable_L2
#print axioms K2.no_computable_alphabet_family_algorithm
#print axioms K2.no_computable_max_alphabet_algorithm_family
#print axioms K2.no_computable_sum_capacity_alphabet_algorithm
#print axioms K2.no_sum_capacity_approximation_scheme
#print axioms K2.no_capacity_region_approximation_scheme
EOF
```

Expected output: every single `#print axioms` line prints **strictly**:
```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Pinned Upstream Commits
| Dependency | Repository | Exact Commit |
|---|---|---|
| Lean 4 | `leanprover/lean4` | `v4.35.0-rc3` (`470d5ce1400764999581fd26d5d72b00d990b0f4`) |
| `MIPRE` | `https://github.com/vidick/MIPRE-formalization` | `5926bdff5db621f44682a101007ef2fe3ae8d970` |
| `PFR` | `https://github.com/teorth/pfr` | `3dc4c45214d4fc62391a9250b6d6cea41adbe9e9` |
| `Mathlib` | `leanprover-community/mathlib4` | `c55e6e786f49471c72fbddbec5415808896aec1e` |


> *Note:* `KERNEL-AUDIT-1.md` and `KERNEL-AUDIT-2.md` record historical independent zero-trust replays of the `K2` core prior to the unified `NetInfo` packaging; run `lake build K2` (or `lake build` in `../../lean4/` for the full `ExtraChannels.MasterAudit`) to verify the current snapshot directly.
