/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RubikCubicMaps

/-! # Specification Calibration and Hypothesis-Satisfiability Witnesses

Calibration examples for specification definitions, with concrete witnesses for
map, group, covering, projective-line and helper-lemma hypotheses. Both checks of
`FirstLawOfCubology` exhibit its failure. The C4 witness supplies a map with at
least four faces. Jones's cycle theorem remains a separate cited hypothesis.
-/

@[expose] public section

namespace RubikCubicMaps

/-! ## 1. Concrete `OrientedCubicMap` Witnesses (`k = 1`, `k = 3`, and 24-Dart Cover) -/

lemma fin1_fullCycle : IsFullCycle (1 : Equiv.Perm (Fin 1)) :=
  fun x y => ⟨0, by fin_cases x; fin_cases y; rfl⟩

/-- The `k = 1` theta map (`6` darts, `2` vertices, `3` edges, `3` faces, `|R| = 24`). -/
def thetaMap : OrientedCubicMap (Fin 2 × Fin 3 × Fin 1) :=
  mkThreeFaceMap 1 ⟨0, rfl⟩ 1 1 fin1_fullCycle fin1_fullCycle
    (by simpa using fin1_fullCycle)

lemma sanity_thetaMap_counts :
    Nat.card (OrientedCubicMap.Vertex thetaMap) = 2 ∧
    Nat.card (OrientedCubicMap.Edge thetaMap) = 3 ∧
    Nat.card (OrientedCubicMap.Face thetaMap) = 3 := by
  have hD : Nat.card (Fin 2 × Fin 3 × Fin 1) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hV := thetaMap.card_darts_eq_three_mul_vertex
  have hE := thetaMap.card_darts_eq_two_mul_edge
  have hF : Nat.card thetaMap.Face = 3 := mkThreeFaceMap_card_face ⟨0, rfl⟩ _ _ _
  omega

lemma sanity_orientedCubicMap_neg : ¬ Nonempty (OrientedCubicMap (Fin 0)) :=
  fun ⟨M⟩ => Fin.elim0 M.nonempty.some

lemma sanity_thetaMap_rubik_card :
    Nat.card (OrientedCubicMap.rubikGroup thetaMap) = 24 := by
  have hord := (tfMap_card_rubikGroup (k := 1) ⟨0, rfl⟩ (a := 1) (b := 1)
    fin1_fullCycle fin1_fullCycle (by simpa using fin1_fullCycle)).2
  exact threeFace_order_k1 1 1 (Nat.card thetaMap.rubikGroup) hord

lemma rhoFin3_fullCycle : IsFullCycle rhoFin3 := fun x y => by
  fin_cases x <;> fin_cases y
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩

lemma rhoFin3_sq_fullCycle : IsFullCycle ((rhoFin3⁻¹)⁻¹ * rhoFin3) := fun x y => by
  have heq : (rhoFin3⁻¹)⁻¹ * rhoFin3 = rhoFin3 ^ 2 := by decide
  rw [heq]
  fin_cases x <;> fin_cases y
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

/-- Concrete 3-face map (`k = 3`, `18` darts, `6` vertices, `9` edges, `3` faces, `|R| = 648`). -/
def threeFaceK3Map : OrientedCubicMap (Fin 2 × Fin 3 × Fin 3) :=
  mkThreeFaceMap 3 ⟨1, rfl⟩ rhoFin3 rhoFin3⁻¹
    rhoFin3_fullCycle (isFullCycle_inv rhoFin3_fullCycle) rhoFin3_sq_fullCycle

lemma sanity_threeFaceK3Map_order :
    Nat.card (OrientedCubicMap.rubikGroup threeFaceK3Map) = 648 := by
  have hord := (tfMap_card_rubikGroup (k := 3) ⟨1, rfl⟩ (a := rhoFin3) (b := rhoFin3⁻¹)
    rhoFin3_fullCycle (isFullCycle_inv rhoFin3_fullCycle) rhoFin3_sq_fullCycle).2
  exact threeFace_order_k3 rhoFin3 rhoFin3⁻¹
    rhoFin3_fullCycle (isFullCycle_inv rhoFin3_fullCycle) rhoFin3_sq_fullCycle
    (Nat.card threeFaceK3Map.rubikGroup) hord

lemma sanity_tetCovMap_nonempty :
    Nonempty (OrientedCubicMap.Face tetCovMap) ∧ Nat.card (Fin 2 × TetDart) = 24 := by
  exact ⟨tetCovMap.nonempty_face, by rw [Nat.card_eq_fintype_card]; decide⟩

/-! ## 2. Calibration of `OrientedCubicMap` Operations, Turns, Projections, and Kernels -/

def d0 : Fin 2 × Fin 3 × Fin 1 := (0, 0, 0)
noncomputable def f0 : thetaMap.Face := thetaMap.faceOf d0
noncomputable def gF0 : thetaMap.rubikGroup :=
  ⟨thetaMap.faceTurn f0, Subgroup.subset_closure ⟨f0, rfl⟩⟩

lemma sanity_rot_pos :
    OrientedCubicMap.rot thetaMap d0 = thetaMap.faceNext (thetaMap.rev d0) := rfl

lemma sanity_rot_neg :
    OrientedCubicMap.rot thetaMap d0 ≠ d0 := thetaMap.rot_ne d0

lemma sanity_vertexOf_pos :
    OrientedCubicMap.vertexOf thetaMap d0 = thetaMap.vertexOf (thetaMap.rot d0) :=
  (thetaMap.vertexOf_rot d0).symm

lemma sanity_vertexOf_neg :
    OrientedCubicMap.vertexOf thetaMap d0 ≠ thetaMap.vertexOf (1, 0, 0) := by
  intro h
  rw [thetaMap.vertexOf_eq_iff] at h
  rcases h with h | h | h
  · exact (by decide : ((1 : Fin 2), (0 : Fin 3), (0 : Fin 1)) ≠ (0, 0, 0)) h
  · have hr : thetaMap.rot d0 = (0, 2, 0) := by decide
    rw [hr] at h
    exact (by decide : ((1 : Fin 2), (0 : Fin 3), (0 : Fin 1)) ≠ (0, 2, 0)) h
  · have hr2 : thetaMap.rot (thetaMap.rot d0) = (0, 1, 0) := by decide
    rw [hr2] at h
    exact (by decide : ((1 : Fin 2), (0 : Fin 3), (0 : Fin 1)) ≠ (0, 1, 0)) h

lemma sanity_edgeOf_pos :
    OrientedCubicMap.edgeOf thetaMap d0 = thetaMap.edgeOf (thetaMap.rev d0) :=
  (thetaMap.edgeOf_rev d0).symm

lemma sanity_edgeOf_neg :
    OrientedCubicMap.edgeOf thetaMap d0 ≠ thetaMap.edgeOf (0, 1, 0) := by
  intro h
  rw [thetaMap.edgeOf_eq_iff] at h
  rcases h with h | h
  · exact (by decide : ((0 : Fin 2), (1 : Fin 3), (0 : Fin 1)) ≠ (0, 0, 0)) h
  · have hr : thetaMap.rev d0 = (1, 0, 0) := by decide
    rw [hr] at h
    exact (by decide : ((0 : Fin 2), (1 : Fin 3), (0 : Fin 1)) ≠ (1, 0, 0)) h

lemma sanity_faceOf_pos :
    OrientedCubicMap.faceOf thetaMap (thetaMap.faceNext d0) = thetaMap.faceOf d0 :=
  thetaMap.faceOf_faceNext' d0

lemma sanity_faceOf_neg :
    OrientedCubicMap.faceOf thetaMap (thetaMap.rev d0) ≠ thetaMap.faceOf d0 :=
  thetaMap.distinct_edge_face' d0

lemma sanity_faceLength_pos :
    2 ≤ OrientedCubicMap.faceLength thetaMap f0 :=
  thetaMap.two_le_faceLength f0

lemma sanity_faceLength_neg :
    OrientedCubicMap.faceLength thetaMap f0 ≠ 0 := by
  have := thetaMap.two_le_faceLength f0; omega

lemma sanity_turnCornerFn_pos :
    OrientedCubicMap.turnCornerFn thetaMap f0 d0 = thetaMap.faceNext d0 := by
  unfold OrientedCubicMap.turnCornerFn; simp [f0]

lemma sanity_turnCornerFn_neg :
    OrientedCubicMap.turnCornerFn thetaMap f0 d0 ≠ d0 := by
  rw [sanity_turnCornerFn_pos]; exact thetaMap.faceNext_ne d0

lemma sanity_turnCornerInvFn_pos :
    OrientedCubicMap.turnCornerInvFn thetaMap f0 d0 = thetaMap.faceNext.symm d0 := by
  unfold OrientedCubicMap.turnCornerInvFn; simp [f0]

lemma sanity_turnCornerInvFn_neg :
    OrientedCubicMap.turnCornerInvFn thetaMap f0 d0 ≠ d0 := by
  rw [sanity_turnCornerInvFn_pos]
  intro h
  exact thetaMap.faceNext_ne d0 ((Equiv.symm_apply_eq _).mp h).symm

lemma sanity_turnCorner_pos :
    OrientedCubicMap.turnCorner thetaMap f0 d0 = thetaMap.faceNext d0 :=
  sanity_turnCornerFn_pos

lemma sanity_turnCorner_neg :
    OrientedCubicMap.turnCorner thetaMap f0 d0 ≠ d0 :=
  sanity_turnCornerFn_neg

lemma sanity_turnSideFn_pos :
    OrientedCubicMap.turnSideFn thetaMap f0 d0 = thetaMap.faceNext d0 := by
  unfold OrientedCubicMap.turnSideFn; simp [f0]

lemma sanity_turnSideFn_neg :
    OrientedCubicMap.turnSideFn thetaMap f0 d0 ≠ d0 := by
  rw [sanity_turnSideFn_pos]; exact thetaMap.faceNext_ne d0

lemma sanity_turnSideInvFn_pos :
    OrientedCubicMap.turnSideInvFn thetaMap f0 d0 = thetaMap.faceNext.symm d0 := by
  unfold OrientedCubicMap.turnSideInvFn; simp [f0]

lemma sanity_turnSideInvFn_neg :
    OrientedCubicMap.turnSideInvFn thetaMap f0 d0 ≠ d0 := by
  rw [sanity_turnSideInvFn_pos]
  intro h
  exact thetaMap.faceNext_ne d0 ((Equiv.symm_apply_eq _).mp h).symm

lemma sanity_turnSide_pos :
    OrientedCubicMap.turnSide thetaMap f0 d0 = thetaMap.faceNext d0 :=
  sanity_turnSideFn_pos

lemma sanity_turnSide_neg :
    OrientedCubicMap.turnSide thetaMap f0 d0 ≠ d0 :=
  sanity_turnSideFn_neg

lemma sanity_faceTurn_pos :
    OrientedCubicMap.faceTurn thetaMap f0 ∈ thetaMap.rubikGroup :=
  Subgroup.subset_closure ⟨f0, rfl⟩

lemma sanity_faceTurn_neg :
    OrientedCubicMap.faceTurn thetaMap f0 ≠ 1 := by
  intro h
  have h1 : thetaMap.turnCorner f0 d0 = d0 :=
    congrArg (fun p : Equiv.Perm _ × Equiv.Perm _ => p.1 d0) h
  exact sanity_turnCorner_neg h1

lemma sanity_permOnQuot_pos :
    OrientedCubicMap.permOnQuot (G := (⊥ : Subgroup (Equiv.Perm (Fin 2)))) 1
      (fun _ _ _ => rfl) = 1 :=
  Equiv.Perm.ext fun q => Quotient.inductionOn' q fun _ => rfl

lemma sanity_permOnQuot_neg :
    OrientedCubicMap.permOnQuot (G := (⊥ : Subgroup (Equiv.Perm (Fin 2))))
      (Equiv.swap (0 : Fin 2) 1)
      (fun g hg d => by rw [Subgroup.mem_bot.mp hg]; rfl) ≠ 1 := by
  intro h
  have h0 : Quotient.mk (MulAction.orbitRel (⊥ : Subgroup (Equiv.Perm (Fin 2))) (Fin 2)) 1 =
      Quotient.mk (MulAction.orbitRel (⊥ : Subgroup (Equiv.Perm (Fin 2))) (Fin 2)) 0 :=
    congrArg (fun p : Equiv.Perm _ => p (Quotient.mk _ (0 : Fin 2))) h
  rcases Quotient.exact h0 with ⟨⟨g, hg⟩, hgd⟩
  have hg1 : g = 1 := Subgroup.mem_bot.mp hg
  simp [hg1] at hgd

lemma sanity_projV_pos : OrientedCubicMap.projV thetaMap 1 = 1 := map_one _

lemma sanity_projV_neg : OrientedCubicMap.projV thetaMap gF0 ≠ 1 := by
  intro h
  have hv : thetaMap.vertexOf (thetaMap.turnCorner f0 d0) = thetaMap.vertexOf d0 :=
    congrArg (fun p : Equiv.Perm thetaMap.Vertex => p (thetaMap.vertexOf d0)) h
  rw [sanity_turnCorner_pos] at hv
  have hfn : thetaMap.faceNext d0 = (1, 1, 0) := by decide
  rw [hfn] at hv
  have hv1 : thetaMap.vertexOf ((1 : Fin 2), (1 : Fin 3), (0 : Fin 1)) = thetaMap.vertexOf (1, 0, 0) := by
    rw [thetaMap.vertexOf_eq_iff]
    right; right; decide
  rw [hv1] at hv
  exact sanity_vertexOf_neg hv.symm

lemma sanity_projC_pos : OrientedCubicMap.projC thetaMap 1 = 1 := map_one _

lemma sanity_projC_neg : OrientedCubicMap.projC thetaMap gF0 ≠ 1 := by
  intro h
  have h1 : thetaMap.turnCorner f0 d0 = d0 := congrArg (fun p : Equiv.Perm _ => p d0) h
  exact sanity_turnCorner_neg h1

lemma sanity_projCE_pos : OrientedCubicMap.projCE thetaMap 1 = 1 := map_one _

lemma sanity_projCE_neg : OrientedCubicMap.projCE thetaMap gF0 ≠ 1 := by
  intro h
  exact sanity_projC_neg (congrArg Prod.fst h)

lemma sanity_R_V_pos : (1 : Equiv.Perm thetaMap.Vertex) ∈ OrientedCubicMap.R_V thetaMap :=
  Subgroup.one_mem _

lemma sanity_R_V_neg : OrientedCubicMap.R_V thetaMap ≠ ⊥ := by
  intro h
  have hmem : thetaMap.projV gF0 ∈ thetaMap.R_V := ⟨gF0, rfl⟩
  rw [h, Subgroup.mem_bot] at hmem
  exact sanity_projV_neg hmem

lemma sanity_R_C_pos : (1 : Equiv.Perm (Fin 2 × Fin 3 × Fin 1)) ∈ OrientedCubicMap.R_C thetaMap :=
  Subgroup.one_mem _

lemma sanity_R_C_neg : OrientedCubicMap.R_C thetaMap ≠ ⊥ := by
  intro h
  have hmem : thetaMap.projC gF0 ∈ thetaMap.R_C := ⟨gF0, rfl⟩
  rw [h, Subgroup.mem_bot] at hmem
  exact sanity_projC_neg hmem

lemma sanity_R_CE_pos :
    (1 : Equiv.Perm (Fin 2 × Fin 3 × Fin 1) × Equiv.Perm thetaMap.Edge) ∈
      OrientedCubicMap.R_CE thetaMap :=
  Subgroup.one_mem _

lemma sanity_R_CE_neg : OrientedCubicMap.R_CE thetaMap ≠ ⊥ := by
  intro h
  have hmem : thetaMap.projCE gF0 ∈ thetaMap.R_CE := ⟨gF0, rfl⟩
  rw [h, Subgroup.mem_bot] at hmem
  exact sanity_projCE_neg hmem

lemma sanity_projCE_to_C_pos : OrientedCubicMap.projCE_to_C thetaMap 1 = 1 := map_one _

lemma sanity_projCE_to_C_neg :
    OrientedCubicMap.projCE_to_C thetaMap ⟨thetaMap.projCE gF0, ⟨gF0, rfl⟩⟩ ≠ 1 := by
  intro h
  exact sanity_projC_neg (congrArg Subtype.val h)

lemma sanity_projC_to_V_pos : OrientedCubicMap.projC_to_V thetaMap 1 = 1 := map_one _

lemma sanity_projC_to_V_neg :
    OrientedCubicMap.projC_to_V thetaMap ⟨thetaMap.projC gF0, ⟨gF0, rfl⟩⟩ ≠ 1 := by
  intro h
  have hV : thetaMap.projV gF0 = 1 := by
    have hv := congrArg Subtype.val h
    apply Equiv.Perm.ext
    intro q
    refine Quotient.inductionOn' q fun d => ?_
    exact congrArg (fun p : Equiv.Perm thetaMap.Vertex => p (thetaMap.vertexOf d)) hv
  exact sanity_projV_neg hV

lemma sanity_H1_pos : (1 : thetaMap.rubikGroup) ∈ OrientedCubicMap.H₁ thetaMap :=
  Subgroup.one_mem _

lemma sanity_H1_neg : gF0 ∉ OrientedCubicMap.H₁ thetaMap :=
  sanity_projCE_neg

lemma sanity_H2_pos : (1 : thetaMap.R_CE) ∈ OrientedCubicMap.H₂ thetaMap :=
  Subgroup.one_mem _

lemma sanity_H2_neg : (⟨thetaMap.projCE gF0, ⟨gF0, rfl⟩⟩ : thetaMap.R_CE) ∉ OrientedCubicMap.H₂ thetaMap :=
  sanity_projCE_to_C_neg

lemma sanity_H3_pos : (1 : thetaMap.R_C) ∈ OrientedCubicMap.H₃ thetaMap :=
  Subgroup.one_mem _

lemma sanity_H3_neg : (⟨thetaMap.projC gF0, ⟨gF0, rfl⟩⟩ : thetaMap.R_C) ∉ OrientedCubicMap.H₃ thetaMap :=
  sanity_projC_to_V_neg

/-! ## 3. Calibration of `ZeroSum`, `AbelianizationZeroSum`, `permActFull`, `permAct`, `IsFullCycle`, `signMod2` -/

lemma sanity_zeroSum_pos :
    (fun i : Fin 3 => if i = 0 ∨ i = 1 then Multiplicative.ofAdd (1 : ZMod 2) else 1) ∈
      ZeroSum (Fin 3) 2 := by
  change ∑ i : Fin 3, Multiplicative.toAdd
    (if i = 0 ∨ i = 1 then Multiplicative.ofAdd (1 : ZMod 2) else 1) = 0
  decide

lemma sanity_zeroSum_neg :
    (fun i : Fin 3 => if i = 0 then Multiplicative.ofAdd (1 : ZMod 2) else 1) ∉
      ZeroSum (Fin 3) 2 := by
  intro h
  change ∑ i : Fin 3, Multiplicative.toAdd
    (if i = 0 then Multiplicative.ofAdd (1 : ZMod 2) else 1) = 0 at h
  exact (by decide : (∑ i : Fin 3, Multiplicative.toAdd
    (if i = 0 then Multiplicative.ofAdd (1 : ZMod 2) else 1)) ≠ 0) h

lemma sanity_abZeroSum_pos :
    (fun _ : Fin 2 => (1 : Multiplicative (ZMod 2))) ∈
      AbelianizationZeroSum (Fin 2) (Multiplicative (ZMod 2)) :=
  Subgroup.one_mem _

lemma sanity_abZeroSum_neg :
    (fun i : Fin 2 => if i = 0 then Multiplicative.ofAdd (1 : ZMod 2) else 1) ∉
      AbelianizationZeroSum (Fin 2) (Multiplicative (ZMod 2)) := by
  intro h
  change (∏ i : Fin 2, Abelianization.of
    (if i = 0 then Multiplicative.ofAdd (1 : ZMod 2) else 1)) = 1 at h
  rw [Fin.prod_univ_two] at h
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, map_one, mul_one] at h
  have hl := congrArg (Abelianization.lift (MonoidHom.id (Multiplicative (ZMod 2)))) h
  simp only [map_one] at hl
  exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) hl

lemma sanity_permActFull_pos :
    permActFull (Fin 2) (Multiplicative (ZMod 2)) 1 = 1 := map_one _

lemma sanity_permActFull_neg :
    permActFull (Fin 2) (Multiplicative (ZMod 2)) (Equiv.swap 0 1) ≠ 1 := by
  intro h
  let v : Fin 2 → Multiplicative (ZMod 2) :=
    fun i => if i = 0 then Multiplicative.ofAdd (1 : ZMod 2) else 1
  have hv := congrArg (fun f : MulAut _ => f v 0) h
  change v ((Equiv.swap (0 : Fin 2) 1)⁻¹ 0) = v 0 at hv
  have h0 : v ((Equiv.swap (0 : Fin 2) 1)⁻¹ 0) = 1 := by decide
  have h1 : v 0 = Multiplicative.ofAdd (1 : ZMod 2) := by decide
  rw [h0, h1] at hv
  exact (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1) hv

lemma sanity_permAct_pos :
    permAct (Fin 3) (Multiplicative (ZMod 2)) 1 = 1 := map_one _

lemma sanity_permAct_neg :
    permAct (Fin 3) (Multiplicative (ZMod 2))
      ⟨rhoFin3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩ ≠ 1 := by
  intro h
  let v : AbelianizationZeroSum (Fin 3) (Multiplicative (ZMod 2)) :=
    ⟨fun i => if i = 0 ∨ i = 1 then Multiplicative.ofAdd (1 : ZMod 2) else 1, by
      change (∏ i : Fin 3, Abelianization.of
        (if i = 0 ∨ i = 1 then Multiplicative.ofAdd (1 : ZMod 2) else 1)) = 1
      rw [Fin.prod_univ_three]
      simp only [show ¬((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1) by decide,
        ↓reduceIte, map_one, mul_one, ← map_mul]
      have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
        rw [← ofAdd_add]; decide
      rw [show (if True ∨ (0 : Fin 3) = 1 then Multiplicative.ofAdd (1 : ZMod 2) else 1) =
          Multiplicative.ofAdd (1 : ZMod 2) by simp,
        show (if (1 : Fin 3) = 0 ∨ True then Multiplicative.ofAdd (1 : ZMod 2) else 1) =
          Multiplicative.ofAdd (1 : ZMod 2) by simp, hsq, map_one]⟩
  have hv := congrArg (fun f : MulAut _ => (f v).1 2) h
  change v.1 (rhoFin3⁻¹ 2) = v.1 2 at hv
  have h2 : rhoFin3⁻¹ (2 : Fin 3) = 1 := by decide
  rw [h2] at hv
  have hv1 : v.1 1 = Multiplicative.ofAdd (1 : ZMod 2) := by simp [v]
  have hv2 : v.1 2 = 1 := by simp [v]
  rw [hv1, hv2] at hv
  exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) hv

lemma sanity_isFullCycle_pos : IsFullCycle rhoFin3 := rhoFin3_fullCycle

lemma sanity_isFullCycle_neg : ¬ IsFullCycle (1 : Equiv.Perm (Fin 2)) := by
  rintro h
  rcases h 0 1 with ⟨k, hk⟩
  simp at hk

lemma sanity_signMod2_pos :
    signMod2 (1 : Equiv.Perm (Fin 2)) = 1 := by
  unfold signMod2; simp

lemma sanity_signMod2_neg :
    signMod2 (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by
  unfold signMod2
  rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp only [show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte]
  intro h
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd h)

/-! ## 4. Calibration of `mobiusFn` and `PGL2_7` -/

lemma sanity_mobiusFn_pos : mobiusFn 1 0 0 1 none = none := by
  simp [mobiusFn]

lemma sanity_mobiusFn_neg : mobiusFn 0 1 1 0 none ≠ none := by
  simp [mobiusFn]; decide

/-- Concrete non-identity element `x ↦ 3x` of `PGL₂(7)` on `Option (ZMod 7)`. -/
def mul3PGL2 : Equiv.Perm (Option (ZMod 7)) where
  toFun := mobiusFn 3 0 0 1
  invFun := mobiusFn 5 0 0 1
  left_inv x := by
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    cases x with
    | none => simp [mobiusFn]
    | some z =>
      simp only [mobiusFn, zero_mul, zero_add, one_ne_zero, ↓reduceIte, add_zero]
      congr 1
      rw [div_one, div_one]
      have h15 : (5 : ZMod 7) * 3 = 1 := by decide
      rw [← mul_assoc, h15, one_mul]
  right_inv x := by
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    cases x with
    | none => simp [mobiusFn]
    | some z =>
      simp only [mobiusFn, zero_mul, zero_add, one_ne_zero, ↓reduceIte, add_zero]
      congr 1
      rw [div_one, div_one]
      have h15 : (3 : ZMod 7) * 5 = 1 := by decide
      rw [← mul_assoc, h15, one_mul]

lemma sanity_pgl2_7_pos : mul3PGL2 ∈ PGL2_7 :=
  ⟨3, 0, 0, 1, by decide, fun _ => rfl⟩

lemma sanity_pgl2_7_neg : Equiv.swap (some (0 : ZMod 7)) (some 1) ∉ PGL2_7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rintro ⟨a, b, c, d, hdet, hfn⟩
  have hnone := hfn none
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at hnone
  simp only [mobiusFn] at hnone
  have hc0 : c = 0 := by
    by_contra hc
    simp [hc] at hnone
  subst hc0
  have hd0 : d ≠ 0 := fun hd => by subst hd; simp at hdet
  have hlin : ∀ z : ZMod 7, Equiv.swap (some (0 : ZMod 7)) (some 1) (some z) =
      some ((a * z + b) / d) := fun z => by
    have hz := hfn (some z)
    simpa [mobiusFn, hd0] using hz
  have h0 : (1 : ZMod 7) = b / d := by
    have := hlin 0; simp at this; exact this
  have h2 : (2 : ZMod 7) = (a * 2 + b) / d := by
    have := hlin 2
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at this
    exact Option.some.inj this
  have h3 : (3 : ZMod 7) = (a * 3 + b) / d := by
    have := hlin 3
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at this
    exact Option.some.inj this
  have hb : b = d := by
    calc b = (b / d) * d := (div_mul_cancel₀ b hd0).symm
      _ = 1 * d := by rw [← h0]
      _ = d := one_mul d
  have h2d : 2 * d = a * 2 + b := by
    calc 2 * d = ((a * 2 + b) / d) * d := by rw [← h2]
      _ = a * 2 + b := div_mul_cancel₀ _ hd0
  have h3d : 3 * d = a * 3 + b := by
    calc 3 * d = ((a * 3 + b) / d) * d := by rw [← h3]
      _ = a * 3 + b := div_mul_cancel₀ _ hd0
  have ha : a = d := by
    calc a = (a * 3 + b) - (a * 2 + b) := by ring
      _ = 3 * d - 2 * d := by rw [← h3d, ← h2d]
      _ = d := by ring
  rw [ha, hb] at h2d
  have hd_zero : d = 0 := by
    have hsub : (d * 2 + d) - 2 * d = 0 := by rw [← h2d, sub_self]
    have hsimp : (d * 2 + d) - 2 * d = d := by ring
    exact hsimp ▸ hsub
  exact hd0 hd_zero

/-! ## 5. Calibration of Three-Face, Covering, and Conjecture Definitions -/

lemma sanity_threeFaceMatching_pos :
    threeFaceMatching (1 : Equiv.Perm (Fin 3)) rhoFin3 0 = 1 := rfl

lemma sanity_threeFaceMatching_neg :
    threeFaceMatching (1 : Equiv.Perm (Fin 3)) rhoFin3 2 ≠ 1 := by
  change rhoFin3 ≠ 1; decide

lemma sanity_threeFaceRev_pos :
    threeFaceRev 1 (0, 0, 0) = (1, 0, 0) := by decide

lemma sanity_threeFaceRev_neg :
    threeFaceRev 1 (0, 0, 0) ≠ (0, 0, 0) := by decide

lemma sanity_threeFaceNext_pos :
    threeFaceNext (1 : Equiv.Perm (Fin 1)) 1 (0, 0, 0) = (1, 1, 0) := by decide

lemma sanity_threeFaceNext_neg :
    threeFaceNext (1 : Equiv.Perm (Fin 1)) 1 (0, 0, 0) ≠ (0, 0, 0) := by decide

lemma sanity_isThreeFaceIso_pos :
    IsThreeFaceIso thetaMap 1 1 1 (Equiv.refl _) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

lemma sanity_isThreeFaceIso_neg :
    ¬ IsThreeFaceIso thetaMap 1 1 1 (threeFaceRev 1) := by
  rintro ⟨_, hfn⟩
  have h0 := hfn (0, 0, 0)
  exact (by decide : threeFaceRev 1 (threeFaceNext (1 : Equiv.Perm (Fin 1)) 1 (0, 0, 0)) ≠
    threeFaceNext (1 : Equiv.Perm (Fin 1)) 1 (threeFaceRev 1 (0, 0, 0))) h0

lemma sanity_threeFaceCornerEquiv_pos :
    threeFaceCornerEquiv (1 : Equiv.Perm (Fin 1)) 1 (0, 0, 0) = (0, 0, 2) := by decide

lemma sanity_threeFaceCornerEquiv_neg :
    threeFaceCornerEquiv (1 : Equiv.Perm (Fin 1)) 1 (0, 0, 0) ≠ (0, 0, 0) := by decide

lemma sanity_t0Fin3_pos : t0Fin3 0 = 1 := by decide

lemma sanity_t0Fin3_neg : t0Fin3 ≠ 1 := by decide

lemma sanity_rhoFin3_neg : rhoFin3 ≠ 1 := by decide

lemma sanity_threeFaceForcedPi_pos :
    threeFaceForcedPi (1 : Multiplicative (ZMod 1) →* Multiplicative (ZMod 3)) 1 1 false = 1 := by
  simp [threeFaceForcedPi]

lemma sanity_threeFaceForcedPi_neg :
    threeFaceForcedPi (1 : Multiplicative (ZMod 1) →* Multiplicative (ZMod 3)) 1 1 true ≠ 1 := by
  simp only [threeFaceForcedPi, ↓reduceIte, map_one, toAdd_one, sub_self, zero_sub]
  decide

lemma sanity_threeFaceAllowed_pos :
    ThreeFaceAllowed (k := 1) 1 1 1 1 :=
  mkThreeFaceMap_rubikGroup_le_allowed (k := 1) ⟨0, rfl⟩
    fin1_fullCycle fin1_fullCycle (by simpa using fin1_fullCycle)
    (Subgroup.one_mem _)

lemma sanity_threeFaceAllowed_neg :
    ¬ ThreeFaceAllowed (k := 1) 1 1 1 (threeFaceRev 1) := by
  rintro ⟨u, w, exch, π, y, flip, _, _, _, hfl, hc, hs⟩
  have hex : exch = false := by
    have h0 := hc 0 0 0
    simp only [Equiv.Perm.one_apply, Equiv.apply_symm_apply] at h0
    have hfst := congrArg Prod.fst h0
    cases exch
    · rfl
    · simp at hfst
  have hflip1 : ∀ j : Fin 3, flip j = 1 := fun j => by
    have h0 := hs 0 j 0
    change threeFaceRev 1 (0, j, 0) = (if flip j = 0 then (0 : Fin 2) else 1, π j, (y j).1 0) at h0
    have hfst := congrArg Prod.fst h0
    change (1 : Fin 2) = if flip j = 0 then 0 else 1 at hfst
    have h2 : flip j = 0 ∨ flip j = 1 := by
      generalize flip j = t
      fin_cases t
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h2 with h | h
    · rw [h] at hfst; simp at hfst
    · exact h
  have hsum : ∑ j : Fin 3, flip j = 1 := by
    simp only [hflip1]; decide
  exact (by decide : (1 : ZMod 2) ≠ 0) (hsum.symm.trans hfl)

lemma sanity_rubikGroup_neg :
    (1, threeFaceRev 1) ∉ OrientedCubicMap.rubikGroup thetaMap := fun h =>
  sanity_threeFaceAllowed_neg
    (mkThreeFaceMap_rubikGroup_le_allowed (k := 1) ⟨0, rfl⟩
      fin1_fullCycle fin1_fullCycle (by simpa using fin1_fullCycle) h)

lemma sanity_isMapCovering_pos :
    IsMapCovering thetaMap thetaMap id 1 :=
  ⟨Nat.one_pos, fun _ => rfl, fun _ => rfl, fun q => by simp [Finset.filter_eq'], rfl⟩

lemma sanity_isMapCovering_neg :
    ¬ IsMapCovering thetaMap thetaMap id 2 := by
  intro h
  have hc := h.2.2.2.1 (0, 0, 0)
  simp [Finset.filter_eq'] at hc

lemma sanity_isCompatibleCoords_pos :
    ∃ eC eS, IsCompatibleCoords thetaMap thetaMap id 1 eC eS := by
  rcases exists_covering_transport thetaMap thetaMap id 1 sanity_isMapCovering_pos with ⟨td⟩
  exact ⟨td.eC, td.eS, td.compat⟩

lemma sanity_isCompatibleCoords_neg :
    ¬ ∃ eC eS, IsCompatibleCoords thetaMap thetaMap (fun _ => d0) 1 eC eS := by
  rintro ⟨eC, _, h1, _⟩
  obtain ⟨x, hx⟩ := eC.surjective (thetaMap.vertexOf (1, 0, 0), 0, 0)
  have hfst : (eC x).1 = thetaMap.vertexOf (1, 0, 0) := congrArg Prod.fst hx
  exact sanity_vertexOf_neg ((h1 x).symm.trans hfst)

lemma sanity_subdividedSubgraph_pos :
    (subdividedSubgraph thetaMap (Finset.univ : Finset (Fin 2 × Fin 3 × Fin 1))).Adj
      (Sum.inl (thetaMap.vertexOf d0))
      (Sum.inr (thetaMap.edgeOf d0)) :=
  ⟨d0, Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩

lemma sanity_subdividedSubgraph_neg :
    ¬ (subdividedSubgraph thetaMap (∅ : Finset (Fin 2 × Fin 3 × Fin 1))).Adj
        (Sum.inl (thetaMap.vertexOf d0))
        (Sum.inr (thetaMap.edgeOf d0)) := by
  rintro ⟨q, hq, _⟩
  exact Finset.notMem_empty q hq

lemma sanity_faceClassParitySubgroup_pos :
    (1 : Abelianization (Subgroup.closure (Set.range fun _ : Fin 2 × Fin 3 × Fin 1 => rhoFin3)) ×
      Multiplicative (ZMod 2)) ∈
      faceClassParitySubgroup thetaMap (fun _ => rhoFin3) :=
  Subgroup.one_mem _

lemma sanity_faceClassParitySubgroup_neg :
    (Abelianization.of
      (⟨rhoFin3, Subgroup.subset_closure ⟨d0, rfl⟩⟩ :
        Subgroup.closure (Set.range fun _ : Fin 2 × Fin 3 × Fin 1 => rhoFin3)),
      (1 : Multiplicative (ZMod 2))) ∉
      faceClassParitySubgroup thetaMap (fun _ => rhoFin3) := by
  classical
  let hE : Fin 2 × Fin 3 × Fin 1 → Equiv.Perm (Fin 3) := fun _ => rhoFin3
  let G := Subgroup.closure (Set.range hE)
  let g0 : G := ⟨rhoFin3, Subgroup.subset_closure ⟨d0, rfl⟩⟩
  have hT_le : faceClassParitySubgroup thetaMap hE ≤
      (MonoidHom.fst (Abelianization G) (Multiplicative (ZMod 2))).ker := by
    unfold faceClassParitySubgroup
    rw [Subgroup.closure_le]
    rintro _ ⟨F, rfl⟩
    change (∏ q ∈ Finset.univ.filter (fun q => thetaMap.faceOf q = F),
      Abelianization.of (⟨(hE (thetaMap.rev q))⁻¹ * hE q, _⟩ : G)) = 1
    have h1 : ∀ q, (⟨(hE (thetaMap.rev q))⁻¹ * hE q,
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨thetaMap.rev q, rfl⟩))
          (Subgroup.subset_closure ⟨q, rfl⟩)⟩ : G) = 1 := fun q => Subtype.ext (by simp [hE])
    simp [h1]
  intro hmem
  have hfst : Abelianization.of g0 = 1 := hT_le hmem
  have hcomm : ∀ x y : G, x * y = y * x := by
    intro x y
    have hle : G ≤ Subgroup.zpowers rhoFin3 := by
      rw [Subgroup.closure_le]; rintro _ ⟨_, rfl⟩; exact Subgroup.mem_zpowers rhoFin3
    rcases hle x.2 with ⟨a, ha⟩
    rcases hle y.2 with ⟨b, hb⟩
    apply Subtype.ext
    change x.1 * y.1 = y.1 * x.1
    rw [← ha, ← hb, ← zpow_add, ← zpow_add, add_comm]
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  have hl := congrArg (Abelianization.lift (MonoidHom.id G)) hfst
  simp only [map_one] at hl
  exact sanity_rhoFin3_neg (congrArg Subtype.val hl)

lemma sanity_firstLawOfCubology_pos :
    ∃ (N : ℕ) (M : OrientedCubicMap (Fin N)), ¬ FirstLawOfCubology M := by
  rcases disproof_first_law_of_cubology.1 with ⟨N, M, _, _, _, _, _, _, hnot⟩
  exact ⟨N, M, hnot⟩

lemma sanity_firstLawOfCubology_neg :
    ¬ FirstLawOfCubology threeFaceK3Map := by
  intro h
  rcases h.1 with ⟨e1⟩
  have h1 := Nat.card_congr e1.toEquiv
  have hH1 : Nat.card threeFaceK3Map.H₁ = 4 := by
    change Nat.card (tfMap (k := 3) ⟨1, rfl⟩ rhoFin3_fullCycle
      (isFullCycle_inv rhoFin3_fullCycle) rhoFin3_sq_fullCycle).H₁ = 4
    rw [Nat.card_congr (tfMap_h1Equiv (k := 3) ⟨1, rfl⟩ (a := rhoFin3) (b := rhoFin3⁻¹)
      rhoFin3_fullCycle (isFullCycle_inv rhoFin3_fullCycle) rhoFin3_sq_fullCycle).toEquiv,
      card_ZeroSum (Fin 3) 2]
    decide
  have hE : Nat.card threeFaceK3Map.Edge = 9 := by
    have hD : Nat.card (Fin 2 × Fin 3 × Fin 3) = 18 := by
      rw [Nat.card_eq_fintype_card]; decide
    have h2 := threeFaceK3Map.card_darts_eq_two_mul_edge
    omega
  have hR : Nat.card (Fin (Nat.card threeFaceK3Map.Edge - 1) → Multiplicative (ZMod 2)) = 256 := by
    rw [hE, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    norm_num
  omega

/-- The hypotheses of `minimal_quotient_unique` hold for the theta map and its color-refinement
quotient, taken twice. -/
lemma sanity_minimal_quotient_unique_hyp_satisfiable :
    ∃ (n d : ℕ) (Q : OrientedCubicMap (Fin n)) (π : Fin 2 × Fin 3 × Fin 1 → Fin n),
      IsMapCovering thetaMap Q π d ∧
      ∀ (n' d' : ℕ) (Q' : OrientedCubicMap (Fin n')) (π' : Fin n → Fin n'),
        IsMapCovering Q Q' π' d' → d' = 1 := by
  rcases exists_colorRefinement_quotient thetaMap with ⟨n, d, Q, π, hcov, _, hmin⟩
  exact ⟨n, d, Q, π, hcov, hmin⟩

/-! ## 6. Hypothesis-Satisfiability Witnesses for Main and Specification Theorems -/

/-- Hypothesis-satisfiability witness for `theorem_A_four_or_more_faces` (modulo the cited
`JonesCycleTheorem` binder): exhibits a finite oriented cubic map with at least four faces. -/
lemma sanity_theorem_A_hyp_satisfiable :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D)
      (M : OrientedCubicMap D) (_ : 4 ≤ Nat.card M.Face), True := by
  rcases disproof_first_law_of_cubology.2 with ⟨N, M, hf4, _⟩
  exact ⟨Fin N, inferInstance, inferInstance, M, hf4, trivial⟩

end RubikCubicMaps
