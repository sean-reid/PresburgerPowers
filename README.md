# PresburgerPowers

A Lean 4 formalization of [The ∃∀ fragment of Presburger arithmetic with two power predicates is undecidable](https://arxiv.org/abs/2612.19489), on the first-order theory of `(ℤ; 0, 1, <, +, a^ℕ, b^ℕ)` for multiplicatively independent integers `a, b > 1`.

`phi_iff_halts` is the reduction: for every two-counter machine `M`, a sentence with two existential powers of `b` followed by five universal powers of `b` and two of `a` holds exactly when `M` halts, and `syntax_reduction` computes it as a quantifier-free formula over `{0, 1, <, +}`. `undecidable` and `sigma_one_complete` derive the paper's corollary: the true sentences of the first prefix form a `Σ₁`-complete set and those of the second, two universal powers followed by seven existential ones, a `Π₁`-complete set, so both are undecidable.

The three results the paper cites rather than proves are hypotheses, since Mathlib doesn't have them: `MatveevBound`, the lower bound on linear forms in logarithms, which every theorem but `syntax_reduction` uses; `MinskyHard`, Minsky's reduction of r.e. sets to two-counter machines, which `undecidable` and `sigma_one_complete` use; and `ExistentialDecidable`, the decidability of the existential theory, which only `sigma_one_complete` uses.

## Build

Install Lean through [elan](https://github.com/leanprover/elan), then fetch Mathlib's compiled files and build:

```sh
lake exe cache get
lake build
```

The toolchain and Mathlib version are pinned in `lean-toolchain` and `lake-manifest.json`.
