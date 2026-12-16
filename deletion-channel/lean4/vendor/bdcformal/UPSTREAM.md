# Analytic dependency provenance

The 22 `BDCFormal/*.lean` files are exactly the recursive `BDCFormal` import closure of `BDCFormal.ThinningConverse` and `BDCFormal.LogArithmetic` from [`factoreminv/bdc` at `9268117afb0348a3540536be4d0143d17de53ff0`](https://github.com/factoreminv/bdc/tree/9268117afb0348a3540536be4d0143d17de53ff0/upper_formal/BDCFormal). The original MIT license is included. No Howard numerical data, generated block, imported capacity bound, or prebuilt BDC `.olean` is used.

`stable-4.34.patch` is the complete diff against that source. It changes proof scripts only: `convert` goal count, redundant simplifier/tactic arguments, deprecated `if` lemmas and proof-local instances. In particular no channel, capacity, code, limit, or inequality statement was changed. The files are compiled as a local library under the same warning-as-error settings as the generated checker. Mathlib is pinned separately in the project manifest.
