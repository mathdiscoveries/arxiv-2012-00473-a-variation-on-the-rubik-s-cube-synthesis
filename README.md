# Exact Rubik Groups of Oriented Cubic Maps with Simple Face Boundaries (`RubikCubicMaps`)

Pure-kernel Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization refuting Conjecture 1 (the *first law of cubology*) of Mathieu Dutour Sikirić (*A variation on the Rubik's cube*, `arXiv:2012.00473v1`, §4, pp. 5–6) and establishing exact move-group classifications for every finite connected oriented cellular cubic map with simple face boundaries.

Companion page: https://mathdiscoveries.org/results/arxiv-2012-00473-a-variation-on-the-rubik-s-cube-synthesis

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Compared Theorems (`4/4` Core)

All four compared theorems (`4/4`) are proved in `Solution.lean` and the `RubikCubicMaps` library modules with `0` `sorry` outside `Challenge.lean`, `0` `native_decide`, and only the standard Lean axioms `{propext, Classical.choice, Quot.sound}` across all 398 explicitly listed declarations in [RubikCubicMaps/Verify.lean](RubikCubicMaps/Verify.lean). By design of the Palomar Comparator interface, [Challenge.lean](Challenge.lean) holds 4 intentional `sorry` theorem stubs compared against `Solution.lean` via [comparator.json](comparator.json):

| ID | Declaration | Scope & Hypotheses | Module |
|---|---|---|---|
| `C1` | `disproof_first_law_of_cubology` | C1 asserts existence of simultaneous counterexamples to all four clauses, one with three faces and one with at least four. The proof uses a six-vertex map and a double cover of the tetrahedron. Vertex counts and the covering property are features of the proof witnesses. | [Disproof.lean](RubikCubicMaps/Disproof.lean) |
| `C2` | `theorem_B_three_faces` | Unconditional exact classification for all three-face maps (`f = 3`): bipartite matching presentation (`v = 2k`, `k` odd), converse existence, exact coordinate characterization of `R`, `R_V ≅ G² ⋊ S₂`, `H₁ ≅ W₃(2)`, `H₂ ≅ D₃(G)`, `H₃ ≅ C_δ`, and `|R| · |B| = 8 δ |G|⁵` | [ThreeFace.lean](RubikCubicMaps/ThreeFace.lean) |
| `C3` | `theorem_B_extrema` | Unconditional sharp three-face extrema: exact orders `24` (`k = 1`) and `648` (`k = 3`), sharp minimum `8k⁴` (`3 ∣ k`) or `24k⁴` (`3 ∤ k`) with equality iff `G = ⟨a⟩`, and sharp maximum `24(k!/2)⁵` with equality iff `G = A_k`, both realized for every odd `k ≥ 5` | [ThreeFaceExtrema.lean](RubikCubicMaps/ThreeFaceExtrema.lean), [Main.lean](RubikCubicMaps/Main.lean) |
| `C4` | `theorem_A_four_or_more_faces` | Exact classification for all maps with `f ≥ 4` faces via the minimal face-preserving covering quotient `Q`, spanning-tree monodromy `G ≤ S_d`, face-class/parity subgroup `T ≤ B × C₂`, exact coordinate characterization of `R`, exact kernels `H₁ ≅ W_m(2)`, `H₂ ≅ D_m(G) ⋊ A_m`, `H₃ ≅ W_n(3)`, and exact orders `|R_V|` and `|R|`, parameterized only by atomic `JonesCycleTheorem` | [Quotient.lean](RubikCubicMaps/Quotient.lean), [Transport.lean](RubikCubicMaps/Transport.lean), [LowerCentral.lean](RubikCubicMaps/LowerCentral.lean), [Separation.lean](RubikCubicMaps/Separation.lean) |

## External Hypotheses and Barriers

Three of the four compared theorems (`C1`, `C2`, `C3`) are completely unconditional. `C4` (`theorem_A_four_or_more_faces`) takes one atomic external citation hypothesis, `JonesCycleTheorem` (G. A. Jones, *Primitive permutation groups containing a cycle*, `arXiv:1209.5169`, Theorem 1.2 and Corollary 1.3, relying on CFSG). Full details are documented in [RubikCubicMaps/BARRIERS.md](RubikCubicMaps/BARRIERS.md).

## Prior Work and Antecedents

- **Mathieu Dutour Sikirić**, *"A variation on the Rubik's cube"* (`https://arxiv.org/abs/2012.00473`) (`arXiv:2012.00473v1`) — Primary open-access target preprint read directly: introduces the face-turn move group on 3-valent maps, reports checking Conjecture 1 on many plane graphs (for example those with at most 40 vertices and faces of size 6 or p with 3 <= p <= 5, p. 6), and poses Conjecture 1 (first law of cubology) refuted by C1 and replaced by C2-C4. The preprint appeared in the [Proceedings of the 3rd Croatian Combinatorial Days](https://doi.org/10.5592/CO/CCD.2020.03), 2021, pp. 27–34. Conjecture 1 and the reported scope of the planar checks appear on p. 32.
- **Gareth A. Jones** (2014), *"Primitive permutation groups containing a cycle"* (`https://arxiv.org/abs/1209.5169`) (`doi:10.1017/S000497271300049X`) (`arXiv:1209.5169`) — Jones (2014), Theorem 1.2 and Corollary 1.3 (relying on the Classification of Finite Simple Groups): supplies the single atomic external citation hypothesis JonesCycleTheorem used in C4.
- **Giovanni Luca Marchetti** (2025), *"Rubik's Abstract Polytopes"* (`https://arxiv.org/abs/2502.13518`) (`arXiv:2502.13518v2`) — Full text read. C3 (theorem_B_extrema, k = 1) independently derives the order 24 for the theta map from the three-face order formula of C2. This recovers the {2,3} hosohedron case of Giovanni Luca Marchetti's Proposition 3.5. Defines Rubik groups of abstract regular polytopes; Proposition 3.2 gives the holonomy character framework, and the groups are determined for hosohedra (Prop. 3.5), simplices (Prop. 4.1, with the tetrahedron order 3,732,480 in Lemma 4.3), hypercubes (Prop. 5.1, converse outlined) and 4-valent square tori (Prop. 6.1). In rank 3 this covers specific regular cubic maps, whose orders agree with ours; it does not treat general oriented 3-valent maps or Dutour Sikirić's conjecture.
- **Daniel Salkinder** (2021), *"n x n x n Rubik's Cubes and God's Number"* (`https://arxiv.org/abs/2112.08602`) (`arXiv:2112.08602`) — Full text read. First-law criteria for n x n x n cubes (Theorems 8-9 and 17-18), group orders (Corollaries 3-4) and an Omega(n^2/log n) lower bound on God's number (Theorem 20); cubes only, not general oriented 3-valent maps.
- **Gareth A. Jones** (*Primitive permutation groups containing a cycle*, `arXiv:1209.5169`, 2014): Theorem 1.2 and Corollary 1.3 supply the primitive-group input isolated as `JonesCycleTheorem` in `C4`.
- **Giovanni Luca Marchetti** (*Rubik's Abstract Polytopes*, `arXiv:2502.13518v2`, 2025): Rubik groups of abstract regular polytopes. Proposition 3.2 gives the holonomy character framework that parallels our necessity argument, and Lemma 4.3 computes the tetrahedron order 3,732,480. In rank 3 this covers specific regular cubic maps (hosohedra, the tetrahedron, the cube), whose orders agree with ours; general oriented 3-valent maps are not treated.
- Related cubology works (`Zbl 1424.05285`, *The first law of cubology for the Rubik's Revenge*; `arXiv:2112.08602`, *n × n × n Rubik's Cubes and God's Number*) treat `n × n × n` cubes rather than general oriented 3-valent maps.

## Module Architecture

- [Challenge.lean](Challenge.lean) — Standalone Palomar specification module declaring all domain definitions and the 4 compared theorem stubs (`sorry`).
- [Solution.lean](Solution.lean) — Entry point re-exporting `RubikCubicMaps`.
- [RubikCubicMaps/Defs.lean](RubikCubicMaps/Defs.lean) — Core definitions matching `Challenge.lean`.
- [RubikCubicMaps/Basic.lean](RubikCubicMaps/Basic.lean) — Map incidence lemmas, cycle structure of face turns, exact filtration order formula, and cardinality helpers.
- [RubikCubicMaps/ThreeFaceModel.lean](RubikCubicMaps/ThreeFaceModel.lean) — Bipartite matching model, converse map construction, and necessity of `ThreeFaceAllowed`.
- [RubikCubicMaps/ThreeFace.lean](RubikCubicMaps/ThreeFace.lean) — Sufficiency of `ThreeFaceAllowed`, commutator analysis, exact kernels, and Theorem B (`C2`).
- [RubikCubicMaps/ThreeFaceExtrema.lean](RubikCubicMaps/ThreeFaceExtrema.lean) — Exact orders for `k = 1, 3` and sharp minimum/maximum bounds and realizations for all odd `k ≥ 5` (`C3`).
- [RubikCubicMaps/Disproof.lean](RubikCubicMaps/Disproof.lean) — Concrete `f = 3` (`k = 3`, 18 darts) and `f = 4` (24-dart degree-2 tetrahedron cover) refutations of all four clauses of Conjecture 1 (`C1`).
- [RubikCubicMaps/Quotient.lean](RubikCubicMaps/Quotient.lean) — Minimal face-preserving quotient `Q`, primitivity, `PGL₂(7)` exclusion, and joint base-position group `P` (Theorem A §§1–2).
- [RubikCubicMaps/Refinement.lean](RubikCubicMaps/Refinement.lean) — Color refinement and stable partitions, their correspondence with face-preserving coverings, and uniqueness of the minimal quotient up to an isomorphism that commutes with the projections from `M` (Theorem A §1). These results are not among the compared theorems.
- [RubikCubicMaps/Transport.lean](RubikCubicMaps/Transport.lean) — Spanning-tree covering coordinates, local stabilizer and kernel slot surjectivity, abelianized pair-difference separation, `n = 4` all-odd 4-turn closure, and exact `kAb.range` (Theorem A §§3–4, §6 even-lift).
- [RubikCubicMaps/LowerCentral.lean](RubikCubicMaps/LowerCentral.lean) — Self-contained Hall–Witt / Three-Subgroup commutator calculus and lower-central-series descent without solvability assumptions (Theorem A §5).
- [RubikCubicMaps/Separation.lean](RubikCubicMaps/Separation.lean) — Goursat/centrality pair-projection separation, full derived-subgroup product, full coordinate characterization, exact kernels `H₁, H₂, H₃`, and exact orders `|R_V|, |R|` (Theorem A §§5–6, `C4`).
- [RubikCubicMaps/Main.lean](RubikCubicMaps/Main.lean) — Exports the 4 compared theorems matching `Challenge.lean`.
- [RubikCubicMaps/Sanity.lean](RubikCubicMaps/Sanity.lean) — Calibration examples and domain witnesses. Both first-law checks demonstrate failure. The map witness for C4 does not establish the Jones hypothesis.
- [RubikCubicMaps/Verify.lean](RubikCubicMaps/Verify.lean) — `#print axioms` audit over 398 listed declarations.

## Building and Checking

```bash
lake build RubikCubicMaps Challenge Solution
lake build RubikCubicMaps.Sanity
lake env lean RubikCubicMaps/Verify.lean
```

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
