# K2Uncomputability — Lean 4 Zero-Axiom Formalization Status

**STATUS: 100% COMPLETE — UNCONDITIONAL, ZERO-`sorry`, AXIOM-FREE (`{propext, Classical.choice, Quot.sound}` ONLY)!**

**Target:** Zero-`sorry`, zero-extra-axiom (`{propext, Classical.choice, Quot.sound}` only) Lean 4 proof of the uncomputability of the private-message capacity region and sum capacity of finite rational two-receiver DMBCs (two-receiver broadcast core), including nonexistence of any computable alphabet-indexed family of approximation algorithms.
**Toolchain:** `leanprover/lean4:v4.35.0-rc3` (`ELAN_HOME="$PWD/.elan"`, `LEAN_NUM_THREADS=2`).
**Architecture:** Full Lean 4 `module` mode across all 46 `.lean` files (`private import PFR.Main` in `K2/BinaryPFR.lean` eliminates all `MIPRE` + `Mathlib` + `PFR` declaration collisions).
**Upstream pillars:**
- `MIPRE` (pinned via `lakefile.toml`) (`TailoredGameValue.tailored_halting_reduction`, `MIPRE.Tailored.Sofic.mainTheoremII`)
- `teorth/pfr` (`3dc4c45214d4fc62391a9250b6d6cea41adbe9e9`, `PFR_conjecture'` wrapped as `K2.binaryPFR`)

## Module Status (Updated 2026-12-14 17:52 UTC — Round 3 Final Unconditional Closure)

| Module | Stage | Files | Lines | Literal `sorry` | `admit` / custom `axiom` | `lake build` (`.olean`) | `#print axioms` |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `K2/BinaryPFR.lean` | Stage 1 | 1 | 48 | **0** | 0 / 0 | **PASSED** (`1/1`) | **CLEAN** |
| `K2/Defs.lean` + `K2/DefsAudit.lean` | Stage 2 | 2 | 5,032 | **0** | 0 / 0 | **PASSED** (`2/2`) | **CLEAN** |
| `K2/ZPCtoFA.lean` | Stage 3 | 1 | 1,074 | **0** | 0 / 0 | **PASSED** (`1/1`) | **CLEAN** |
| `K2/BlockPencils1.lean` | Stage 4 | 1 | 1,593 | **0** | 0 / 0 | **PASSED** (`1/1`) | **CLEAN** |
| `K2/BlockPencils2.lean` | Stage 5 | 1 | 1,620 | **0** | 0 / 0 | **PASSED** (`1/1`) | **CLEAN** |
| `K2/Catalogue.lean` + `K2/Catalogue/*.lean` | Stage 6 | 22 | 4,278 | **0** | 0 / 0 | **PASSED** (`22/22`) | **CLEAN** |
| `K2/Fourier*.lean` | Stage 7 | 8 | 3,091 | **0** | 0 / 0 | **PASSED** (`8/8`) | **CLEAN** |
| `K2/PartitionSum.lean` | Stage 8 | 1 | 3,509 | **0** | 0 / 0 | **PASSED** (`1/1`) | **CLEAN** |
| `K2/BoolAndTransfer.lean` + `K2/BoolAndTransfer/*.lean` | Stage 9 | 6 | 6,707 | **0** | 0 / 0 | **PASSED** (`6/6`) | **CLEAN** |
| `K2/TransferBridgeRaw.lean` + `K2/TransferBridge.lean` + `K2/MainTheorem.lean` | Stage 10 | 3 | 2,540 | **0** | 0 / 0 | **PASSED** (`3/3`, 0 warnings) | **CLEAN** (`54/54`) |
| **TOTAL** | **Stages 1–10** | **46** | **31,218** | **0** | **0 / 0** | **46 / 46 `.olean`s BUILT (`10,427` jobs)** | **100% CLEAN** |

Repo-wide audit across all 46 files / 31,218 lines:
- Exact literal `sorry` count: **0** (`grep -rnwE 'sorry|admit|sorryAx' K2/` → 0 matches)
- `admit`: **0**
- Custom `axiom` declarations (`grep -rnE '^\s*axiom\b' K2/`): **0**
- `unsafe` / `implemented_by` / `extern` / `native_decide`: **0**
- Full library build (`lake build`, default target `K2` with `globs = ["K2.+"]`): **PASSED (`10,427/10,427` jobs, EXIT=0)**, all 46 `.olean`s present and up to date.

## Unconditional Main Theorems (`K2.MainTheorem`, targeting `K2.Defs` alone)

All 8 unconditional uncomputability theorems are proved from `K2.Defs` alone by composing:
- **Seam A (`K2.enumeratedCatalogue : K2.EnumeratedCatalogue`)**: `MIPRE` (`TailoredGameValue.tailored_halting_reduction`) → `K2.FA.halting_reduction` (Stage 6) → `K2.Catalogue.enumeration` (Stage 6) + `K2.BlockPencils1/2` (Stages 1–10) + `K2.FourierPFR` [`K2.binaryPFR`] (the core pipeline, the core pipeline) + `K2.PartitionSum.source_no_val` (Stage 6).
- **Seam B (`K2.pointwiseChannelTransfer : K2.PointwiseChannelTransfer`)**: primitive-recursive channel/benchmark printers `chanDefs`/`benchDefs` (`K2.TransferBridgeRaw`, the core pipeline) + capacity-equivalence bridge (`K2.TransferBridge`, the core pipeline) + Booleanization, hash-mask converse, and zero-error type-binning achievability (`K2.BoolAndTransfer`, the core pipeline).

Verified both inside `K2.MainTheorem` (`54/54` `#print axioms`) and via standalone downstream `lake env lean --stdin` against the expanded quantifier statements over `K2.RationalDMBC`, `K2.CapacityRegion`, `K2.SumCapacity`, `Computable`, and `Nat.Partrec.Code` (EXIT=0, 0 warnings):

```text
'K2.K2_sum_capacity_uncomputable' depends on axioms: [propext, Classical.choice, Quot.sound]
'K2.K2_capacity_region_uncomputable' depends on axioms: [propext, Classical.choice, Quot.sound]
'K2.K2_capacity_region_uncomputable_L2' depends on axioms: [propext, Classical.choice, Quot.sound]
'K2.no_computable_alphabet_family_algorithm' depends on axioms: [propext, Classical.choice, Quot.sound]
'K2.no_computable_max_alphabet_algorithm_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'K2.no_computable_sum_capacity_alphabet_algorithm' depends on axioms: [propext, Classical.choice, Quot.sound]
'K2.no_sum_capacity_approximation_scheme' depends on axioms: [propext, Classical.choice, Quot.sound]
'K2.no_capacity_region_approximation_scheme' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Full Cross-Module Axiom Gate (`K2/MainTheorem.lean`, 54/54 CLEAN)

All 54 `#print axioms` checks in `K2/MainTheorem.lean` report **ONLY** `[propext, Classical.choice, Quot.sound]`:
- All 8 unconditional main theorems (`K2_sum_capacity_uncomputable`, `K2_capacity_region_uncomputable`, `K2_capacity_region_uncomputable_L2`, `no_computable_alphabet_family_algorithm`, `no_computable_max_alphabet_algorithm_family`, `no_computable_sum_capacity_alphabet_algorithm`, `no_sum_capacity_approximation_scheme`, `no_capacity_region_approximation_scheme`)
- Both seam discharges (`K2.enumeratedCatalogue`, `K2.pointwiseChannelTransfer`, `K2.channelTransfer`, `K2.TransferBridge.{chanDefs_benchDefs_gap, computable_chanDefs, computable_benchDefs}`, `K2.Catalogue.{no_game_separator, root_uncomputable}`)
- All upstream pillar theorems (`K2.FA.halting_reduction`, `K2.Block.{round_cuts, diagonal_approx}`, `K2.Pencil.diagonal_pencils`, `K2.Catalogue.{source_yes, source_no, source_root, Certificate.good, source_certified}`, `K2.FourierPFR.{Catalogue.rigid, gate_loud}`, `K2.PartitionSum.{Geometry.bound, Gates.estimate, no_of_ledger, source_no_val}`, `K2.binaryPFR`).
