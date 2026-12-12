# PresburgerPowers

A Lean 4 formalization of the undecidability of the existential-universal fragment of Presburger arithmetic with two power predicates: the first-order theory of `(ℤ; 0, 1, <, +, a^ℕ, b^ℕ)` for multiplicatively independent integers `a, b > 1`.

`phi_iff_halts` is the reduction: for every two-counter machine `M`, a sentence with two existential powers of `b` followed by seven universal powers holds exactly when `M` halts, and `syntax_reduction` computes it as a quantifier-free formula over `{0, 1, <, +}`. `undecidable` and `sigma_one_complete` derive the paper's corollary: the true sentences of this shape are undecidable, and they form a `Σ₁`-complete set whose negations form a `Π₁`-complete set.

The three results the paper cites rather than proves are hypotheses, since Mathlib doesn't have them: `MatveevBound`, the lower bound on linear forms in logarithms, which every theorem uses; `MinskyHard`, Minsky's reduction of r.e. sets to two-counter machines, which `undecidable` and `sigma_one_complete` use; and `ExistentialDecidable`, the decidability of the existential theory, which only `sigma_one_complete` uses.

## Build

Install Lean through [elan](https://github.com/leanprover/elan), then fetch Mathlib's compiled files and build:

```sh
lake exe cache get
lake build
```

The toolchain and Mathlib version are pinned in `lean-toolchain` and `lake-manifest.json`.
