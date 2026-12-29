/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RubikCubicMaps.Disproof
public import RubikCubicMaps.ThreeFace
public import RubikCubicMaps.ThreeFaceExtrema
public import RubikCubicMaps.Separation

@[expose] public section

namespace RubikCubicMaps

open Classical

/-- Claim C1 (Disproof of Dutour Sikirić's Conjecture 1, unconditional):
the First Law of Cubology fails across all four clauses (i)-(iv) both among three-face maps
and among maps with at least four faces. -/
theorem disproof_first_law_of_cubology :
    (∃ (N : ℕ) (M : OrientedCubicMap (Fin N)),
      Nat.card M.Face = 3 ∧
      ¬ Nonempty (M.H₁ ≃* (Fin (Nat.card M.Edge - 1) → Multiplicative (ZMod 2))) ∧
      ¬ Nonempty (M.H₂ ≃* alternatingGroup M.Edge) ∧
      ¬ Nonempty (M.H₃ ≃* (Fin (Nat.card M.Vertex - 1) → Multiplicative (ZMod 3))) ∧
      ¬ Nonempty (M.R_V ≃* alternatingGroup M.Vertex) ∧
      ¬ Nonempty (M.R_V ≃* Equiv.Perm M.Vertex) ∧
      ¬ FirstLawOfCubology M) ∧
    (∃ (N : ℕ) (M : OrientedCubicMap (Fin N)),
      4 ≤ Nat.card M.Face ∧
      ¬ Nonempty (M.H₁ ≃* (Fin (Nat.card M.Edge - 1) → Multiplicative (ZMod 2))) ∧
      ¬ Nonempty (M.H₂ ≃* alternatingGroup M.Edge) ∧
      ¬ Nonempty (M.H₃ ≃* (Fin (Nat.card M.Vertex - 1) → Multiplicative (ZMod 3))) ∧
      ¬ Nonempty (M.R_V ≃* alternatingGroup M.Vertex) ∧
      ¬ Nonempty (M.R_V ≃* Equiv.Perm M.Vertex) ∧
      ¬ FirstLawOfCubology M) :=
  disproof_first_law_of_cubology_proved

/-- Claim C2 (Theorem B — Three faces, unconditional):
exact bipartite matching classification, converse existence, coordinate characterization of `R`,
exact vertex action `G² ⋊ S₂`, kernels `H₁ ≅ W₃(2)`, `H₂ ≅ D₃(G)`, `H₃ ≅ C_δ`, and exact order
`|R| = 8 δ |G|⁵ / |B|`. -/
theorem theorem_B_three_faces :
    (∀ {D : Type} [Fintype D] [DecidableEq D] (M : OrientedCubicMap D),
      Nat.card M.Face = 3 →
      ∃ (k : ℕ) (_ : Odd k) (a b : Equiv.Perm (Fin k))
        (e : D ≃ Fin 2 × Fin 3 × Fin k),
        IsFullCycle a ∧ IsFullCycle b ∧ IsFullCycle (b⁻¹ * a) ∧
        IsThreeFaceIso M k a b e ∧
        Nat.card M.Vertex = 2 * k ∧
        let G := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k)))
        let δ : ℕ :=
          if ∃ χ : G →* Multiplicative (ZMod 3),
            χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 ∧
            χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1)
          then 1 else 3
        (∀ g : Equiv.Perm D × Equiv.Perm D,
          g ∈ M.rubikGroup ↔ ThreeFaceAllowed a b (e.permCongr g.1) (e.permCongr g.2)) ∧
        Nonempty (M.R_V ≃* ((Fin 2 → G) ⋊[permActFull (Fin 2) G] Equiv.Perm (Fin 2))) ∧
        Nonempty (M.H₁ ≃* ZeroSum (Fin 3) 2) ∧
        Nonempty (M.H₂ ≃* AbelianizationZeroSum (Fin 3) G) ∧
        Nonempty (M.H₃ ≃* Multiplicative (ZMod δ)) ∧
        Nat.card (Abelianization G) ∣ (Nat.card G) ^ 5 ∧
        Nat.card M.rubikGroup * Nat.card (Abelianization G) = 8 * δ * (Nat.card G) ^ 5) ∧
    (∀ (k : ℕ), Odd k → ∀ a b : Equiv.Perm (Fin k),
      IsFullCycle a → IsFullCycle b → IsFullCycle (b⁻¹ * a) →
      ∃ M : OrientedCubicMap (Fin 2 × Fin 3 × Fin k),
        M.rev = threeFaceRev k ∧ M.faceNext = threeFaceNext a b ∧ Nat.card M.Face = 3) :=
  theorem_B_three_faces_proved

/-- Claim C3 (Theorem B sharp extrema — Three faces, unconditional):
exact group orders for `k = 1` (`24`) and `k = 3` (`648`), and for every odd `k ≥ 5` the sharp
minimum `8 k⁴` (`3 ∣ k`) / `24 k⁴` (`3 ∤ k`) with equality iff `G = ⟨a⟩`, and sharp maximum
`24 (k!/2)⁵` with equality iff `G = A_k`, both realized for every odd `k ≥ 5`. -/
theorem theorem_B_extrema :
    (∀ {D : Type} [Fintype D] [DecidableEq D] (M : OrientedCubicMap D),
      Nat.card M.Face = 3 → Nat.card M.Vertex = 2 → Nat.card M.rubikGroup = 24) ∧
    (∀ {D : Type} [Fintype D] [DecidableEq D] (M : OrientedCubicMap D),
      Nat.card M.Face = 3 → Nat.card M.Vertex = 6 → Nat.card M.rubikGroup = 648) ∧
    (∀ (k : ℕ), Odd k → 5 ≤ k →
      (∀ {D : Type} [Fintype D] [DecidableEq D] (M : OrientedCubicMap D)
        (a b : Equiv.Perm (Fin k)) (e : D ≃ Fin 2 × Fin 3 × Fin k),
        IsThreeFaceIso M k a b e →
        IsFullCycle a → IsFullCycle b → IsFullCycle (b⁻¹ * a) →
        let G := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k)))
        let minOrd := if 3 ∣ k then 8 * k ^ 4 else 24 * k ^ 4
        let maxOrd := 24 * (Nat.factorial k / 2) ^ 5
        minOrd ≤ Nat.card M.rubikGroup ∧
        (Nat.card M.rubikGroup = minOrd ↔ G = Subgroup.zpowers a) ∧
        Nat.card M.rubikGroup ≤ maxOrd ∧
        (Nat.card M.rubikGroup = maxOrd ↔ G = alternatingGroup (Fin k))) ∧
      (∃ M : OrientedCubicMap (Fin 2 × Fin 3 × Fin k),
        Nat.card M.Face = 3 ∧
        Nat.card M.rubikGroup = if 3 ∣ k then 8 * k ^ 4 else 24 * k ^ 4) ∧
      (∃ M : OrientedCubicMap (Fin 2 × Fin 3 × Fin k),
        Nat.card M.Face = 3 ∧
        Nat.card M.rubikGroup = 24 * (Nat.factorial k / 2) ^ 5)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D _ _ M hf3 hV2
    rcases theorem_B_three_faces_proved.1 M hf3 with
      ⟨k, _, a, b, _, _, _, _, _, hcardV, _, _, _, _, _, _, hord⟩
    have hk1 : k = 1 := by omega
    subst hk1
    exact threeFace_order_k1 a b (Nat.card M.rubikGroup) hord
  · intro D _ _ M hf3 hV6
    rcases theorem_B_three_faces_proved.1 M hf3 with
      ⟨k, _, a, b, _, ha, hb, hba, _, hcardV, _, _, _, _, _, _, hord⟩
    have hk3 : k = 3 := by omega
    subst hk3
    exact threeFace_order_k3 a b ha hb hba (Nat.card M.rubikGroup) hord
  · intro k hk hk5
    refine ⟨?_, ?_, ?_⟩
    · intro D _ _ M a b e hiso ha hb hba
      let M₀ := mkThreeFaceMap k hk a b ha hb hba
      have hmapIso : IsMapIso M M₀ e := hiso
      have hord :
          Nat.card M.rubikGroup *
            Nat.card (Abelianization (Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k))))) =
          8 * threeFaceDelta a b *
            (Nat.card (Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k))))) ^ 5 := by
        rw [Nat.card_congr hmapIso.rubikEquiv.toEquiv]
        exact (tfMap_card_rubikGroup hk ha hb hba).2
      exact threeFace_extrema_bounds hk hk5 a b ha hb hba (Nat.card M.rubikGroup) hord
    · rcases exists_min_threeFace_pair hk hk5 with ⟨a, b, ha, hb, hba, hG⟩
      let M := mkThreeFaceMap k hk a b ha hb hba
      have hord := (tfMap_card_rubikGroup hk ha hb hba).2
      have hbd := threeFace_extrema_bounds hk hk5 a b ha hb hba (Nat.card M.rubikGroup) hord
      exact ⟨M, mkThreeFaceMap_card_face hk ha hb hba, hbd.2.1.mpr hG⟩
    · rcases exists_max_threeFace_pair hk hk5 with ⟨a, b, ha, hb, hba, hG⟩
      let M := mkThreeFaceMap k hk a b ha hb hba
      have hord := (tfMap_card_rubikGroup hk ha hb hba).2
      have hbd := threeFace_extrema_bounds hk hk5 a b ha hb hba (Nat.card M.rubikGroup) hord
      exact ⟨M, mkThreeFaceMap_card_face hk ha hb hba, hbd.2.2.2.mpr hG⟩

/-- Claim C4 (Theorem A — Four or more faces, parameterized only by atomic `JonesCycleTheorem`):
existence of a minimal face-preserving quotient `Q` of constant covering degree `d` (every
face-preserving covering `Q → Q'` has degree 1), spanning-tree sheet numbering and
monodromy `G ≤ S_d`, face-class/parity subgroup `T ≤ B × ZMod 2`, exact coordinate
characterization of `R`, exact kernels `H₁ ≅ W_m(2)`, `H₂ ≅ D_m(G) ⋊ A_m`, `H₃ ≅ W_n(3)`, and
exact orders `|R_V|` and `|R|`. The statement is existential in `Q`. The library
module `RubikCubicMaps/Refinement.lean` proves separately that the vertex fibres of every minimal
quotient of `M` are the classes of color refinement on `M`, and that any two minimal quotients
are isomorphic over `M`. -/
theorem theorem_A_four_or_more_faces (hJones : JonesCycleTheorem)
    {D : Type} [Fintype D] [DecidableEq D] (M : OrientedCubicMap D)
    (hf : 4 ≤ Nat.card M.Face) :
    ∃ (nDarts d : ℕ) (Q : OrientedCubicMap (Fin nDarts))
      (π : D → Fin nDarts)
      (eC : D ≃ Q.Vertex × Fin d × ZMod 3)
      (eS : D ≃ Q.Edge × Fin d × ZMod 2)
      (hEdge : Fin nDarts → Equiv.Perm (Fin d))
      (T_sub : Finset (Fin nDarts)),
      IsMapCovering M Q π d ∧
      (∀ (n' d' : ℕ) (Q' : OrientedCubicMap (Fin n')) (π' : Fin nDarts → Fin n'),
        IsMapCovering Q Q' π' d' → d' = 1) ∧
      IsCompatibleCoords M Q π d eC eS ∧
      (∀ x : D, (eS x).2.1 = hEdge (π x) (eC x).2.1) ∧
      (subdividedSubgraph Q T_sub).Connected ∧
      T_sub.card + 1 = Nat.card Q.Vertex + Nat.card Q.Edge ∧
      (∀ q ∈ T_sub, hEdge q = 1) ∧
      4 ≤ Nat.card Q.Vertex ∧
      Nat.card M.Vertex = d * Nat.card Q.Vertex ∧
      Nat.card M.Edge = d * Nat.card Q.Edge ∧
      let G := Subgroup.closure (Set.range hEdge)
      let T := faceClassParitySubgroup Q hEdge
      (∀ g : Equiv.Perm D × Equiv.Perm D,
        g ∈ M.rubikGroup ↔
          ∃ (σ : Equiv.Perm Q.Vertex) (τ : Equiv.Perm Q.Edge)
            (x : Q.Vertex → G) (y : Q.Edge → G)
            (cc : Q.Vertex → ZMod 3) (bb : Q.Edge → ZMod 2),
            (∀ i u z, eC (g.1 (eC.symm (i, u, z))) = (σ i, (x i).1 u, z + cc i)) ∧
            (∀ j u w, eS (g.2 (eS.symm (j, u, w))) = (τ j, (y j).1 u, w + bb j)) ∧
            (∑ i : Q.Vertex, cc i = 0) ∧
            (∑ j : Q.Edge, bb j = 0) ∧
            Equiv.Perm.sign σ = Equiv.Perm.sign τ ∧
            (∏ i : Q.Vertex, Abelianization.of (x i)) =
              (∏ j : Q.Edge, Abelianization.of (y j)) ∧
            ((∏ i : Q.Vertex, Abelianization.of (x i)), signMod2 σ) ∈ T) ∧
      Nonempty (M.H₁ ≃* ZeroSum Q.Edge 2) ∧
      Nonempty (M.H₂ ≃*
        (AbelianizationZeroSum Q.Edge G ⋊[permAct Q.Edge G] alternatingGroup Q.Edge)) ∧
      Nonempty (M.H₃ ≃* ZeroSum Q.Vertex 3) ∧
      (2 * Nat.card (Abelianization G)) ∣
        (Nat.factorial (Nat.card Q.Vertex) * (Nat.card G) ^ (Nat.card Q.Vertex) * Nat.card T) ∧
      Nat.card M.R_V * (2 * Nat.card (Abelianization G)) =
        Nat.factorial (Nat.card Q.Vertex) * (Nat.card G) ^ (Nat.card Q.Vertex) * Nat.card T ∧
      (4 * (Nat.card (Abelianization G)) ^ 2) ∣
        (Nat.factorial (Nat.card Q.Vertex) * Nat.factorial (Nat.card Q.Edge) *
          (Nat.card G) ^ (Nat.card Q.Vertex + Nat.card Q.Edge)) ∧
      Nat.card M.rubikGroup * (4 * (Nat.card (Abelianization G)) ^ 2) =
        2 ^ (Nat.card Q.Edge - 1) * 3 ^ (Nat.card Q.Vertex - 1) *
          Nat.factorial (Nat.card Q.Vertex) * Nat.factorial (Nat.card Q.Edge) *
          (Nat.card G) ^ (Nat.card Q.Vertex + Nat.card Q.Edge) * Nat.card T :=
  theorem_A_four_or_more_faces_proved hJones M hf

end RubikCubicMaps
