# External Lean Barriers (`RubikCubicMaps`)

**Count:** `1` atomic cited classical theorem hypothesis; `0` `sorry` outside `Challenge.lean`, `0` `native_decide`, `0` custom axioms.

All `4/4` compared theorems (`C1`–`C4`) are formalized in pure-kernel Lean 4 (`v4.35.0`) + Mathlib (`v4.35.0`) with axioms restricted to `{propext, Classical.choice, Quot.sound}` across all 398 explicitly listed declarations in `RubikCubicMaps/Verify.lean`. Every self-contained original proof—including the unconditional counterexamples for `f = 3` and `f = 4`, the full three-face bipartite matching classification and commutator analysis (`Theorem B`), the sharp three-face extrema and `A_k` realizations for every odd `k ≥ 5`, existence of a minimal face-preserving quotient `Q` (proved by minimizing the base dart count; the planar consequence is paper-only), the color-refinement construction of `Q` and uniqueness of the minimal quotient up to an isomorphism that commutes with the projections from the original map, vertex and edge primitivity on `Q`, exclusion of `PGL₂(7)` on 8 vertices via half-turns, joint base-position determination, spanning-tree covering transport, coboundary vanishing and abelianized pair-difference separation, Goursat/centrality pair-projection separation, lower-central-series descent without assuming solvability, `A_4 / V_4` four-turn closure on the tetrahedron base, and exact kernel/order calculations—is proved completely inside Lean.

## Problem Provenance (not a hypothesis)

- **Mathieu Dutour Sikirić**, *A variation on the Rubik's cube*, `arXiv:2012.00473v1` (2020), Section 4, pp. 5–6, poses Conjecture 1 (first law of cubology), reporting checks on many plane graphs, for example those with at most 40 vertices and faces of size 6 or `p` with `3 ≤ p ≤ 5` (p. 6). Lean states it as the definition `FirstLawOfCubology`; no theorem assumes it, and `C1` proves its negation. It is the primary antecedent, distinct from the external `JonesCycleTheorem` hypothesis below.

- **Giovanni Luca Marchetti**, *Rubik's Abstract Polytopes*, `arXiv:2502.13518v2` (2025), studies regular abstract polytopes. Proposition 3.5 (p. 9) gives order `2^3 · 3! / 2 = 24` for the hosohedron `{2,3}`. Its graph is the theta map, the `k = 1` case of Theorem 5 (`C3`). Proposition 3.2 (p. 7) expresses the character of a move through holonomy around face orbits, anticipating the transport constraint of Lemma 10 in the regular case. Lemma 4.3 (p. 14) gives the tetrahedron order 3,732,480. The classification here permits nonregular cubic maps with simple face boundaries. None of the four Lean statements takes a result of Marchetti as a hypothesis.

## Unconditional Compared Theorems (`3/4`: `C1`, `C2`, `C3`)

- **`C1` (`disproof_first_law_of_cubology`)**, **`C2` (`theorem_B_three_faces`)**, and **`C3` (`theorem_B_extrema`)** carry **zero** external hypotheses.

## Atomic Cited Classical Hypothesis (`1/4`: `C4`)

1. **`JonesCycleTheorem` (used only in `C4`: `theorem_A_four_or_more_faces`):**
   States the two finite primitive permutation group results needed to identify the vertex and edge base-position groups of the minimal quotient `Q`:
   - If a primitive permutation group `H ≤ Sym(α)` contains a cycle fixing at least `3` points, then `A_α ≤ H`.
   - If `|α| = 8` and a primitive permutation group `H ≤ Sym(α)` contains a cycle fixing exactly `2` points (a 6-cycle), then `A_α ≤ H` or `H` is conjugate in `Sym(α)` to a subgroup of `PGL₂(7)` acting on `ℙ¹(𝔽₇)`.
   - **Mathematical source:** G. A. Jones (2014), *Primitive permutation groups containing a cycle*, `arXiv:1209.5169`, Theorem 1.2 and Corollary 1.3 (relying on the Classification of Finite Simple Groups, CFSG).
   - **Outside-Lean class:** `external_literature_not_in_mathlib`.
   - **Barrier reason:** The Classification of Finite Simple Groups and Jones's classification of primitive permutation groups containing a cycle are not formalized in Mathlib `v4.35.0`.
   - **Isolating the boundary:** Every geometric and group-theoretic step around `JonesCycleTheorem`—primitivity of `vertexMoveGroup Q` and `edgeMoveGroup Q`, the `n = 4` direct case, the `PGL₂(7)` exclusion for four hexagons on `8` vertices (`not_PGL2_7_four_hexagons`), the joint base-position group `P`, covering transport, lower-central-series coordinate separation, exact kernels, and exact orders—is proved inside pure-kernel Lean 4.
