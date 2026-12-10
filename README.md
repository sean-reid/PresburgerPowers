# PresburgerPowers

A Lean 4 formalization of the undecidability of the existential-universal fragment of Presburger arithmetic with two power predicates: the first-order theory of `(ℤ; 0, 1, <, +, a^ℕ, b^ℕ)` for multiplicatively independent integers `a, b > 1`.

The main theorem is the reduction behind the result. For every two-counter machine `M`, a computable sentence with two existential powers of `b` followed by seven universal powers holds exactly when `M` halts. It takes the bound from Matveev's theorem on linear forms in logarithms as a hypothesis, since Mathlib doesn't have it.

## Build

Install Lean through [elan](https://github.com/leanprover/elan), then fetch Mathlib's compiled files and build:

```sh
lake exe cache get
lake build
```

The toolchain and Mathlib version are pinned in `lean-toolchain` and `lake-manifest.json`.
