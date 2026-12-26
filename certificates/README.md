# Certificates for special cases

Subtractable is a proof engine in development. These are special cases and algebraic steps of the main theorem that it proved on its own terms, separately from the Lean proof in `DiscreteSmoothing/`. The general theorem does not depend on them.

Each folder contains

- `question.sub`: the statements,
- `proof.json`: the proofs as the engine saved them,
- `proof.md`: the same proofs, step by step, to read,
- `proof.lean`: the same proofs translated to Lean 4.36.0, without Mathlib. Each file is complete in itself: `lake env lean certificates/order4_width1/proof.lean` checks it and prints the axioms,
- `verdict.txt`: the result for each statement.

| Folder | Content |
|---|---|
| `lagrange_signs` | interpolation at 0, the signs of the weights and uniqueness, for n = 1, 2, 3 |
| `zolotarev_elliptic` | algebraic identities behind the formulas for orders 4 and 8, and order 8 with n = 1 |
| `order4_width1` | order 4, first class, n = 1 |
| `order5_width1_and_2` | order 5, first class, n = 1 and 2 |
| `recurrence_and_chebyshev` | steps of the recurrence, and Chebyshev polynomials of low degree |
| `low_order_controls` | orders 1, 2, 3 with n = 1, compared with the known results |

## License

The files in this folder are not covered by the license of the repository. The `proof.lean` files begin with a part of Subtractable, which has not been released. You may read these files and run them to check the proofs.
