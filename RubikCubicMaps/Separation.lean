/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RubikCubicMaps.Quotient
public import RubikCubicMaps.Transport
public import RubikCubicMaps.LowerCentral

@[expose] public section

namespace RubikCubicMaps

open Classical

/-!
# Theorem A (§§5–6): Coordinate Separation, Exact Kernels, and Group Orders

This module completes the proof of Theorem A (`f ≥ 4`) by combining:
1. `Quotient.lean` (`exists_minimal_quotient`, `minimal_quotient_joint_image`) identifying the
   base position image `td.basePos.range = baseJointGroup Q`;
2. `Transport.lean` (`exists_covering_transport`, `kernel_slotV_surj`, `kernel_slotE_surj`,
   `kAb_pair_diff_V`, `kAb_pair_diff_E`, `exists_lift_even_sheetSum_one`, `kAb_range_iff`);
3. `LowerCentral.lean` (`derived_prod_le_of_pair_proj_and_ab_diff`).

Sections:
- Section 1: Linking `Quotient` and `Transport` (`td.basePos.range = baseJointGroup Q`)
- Section 2: Pair-projection surjectivity on `K` (§5: `V-V`, `E-E`, `V-E`, `E-V`)
- Section 3: Full derived-subgroup direct product `[G, G]^{V ⊕ E} × {1} ≤ K` and exact `K`
- Section 4: Full coordinate characterization `mem_rubikGroup_iff` (§6)
- Section 5: Exact kernels `H₁ ≅ W_m(2)`, `H₂ ≅ D_m(G) ⋊ A_m`, `H₃ ≅ W_n(3)` and orders `|R_V|`, `|R|`
- Section 6: Final assembly `theorem_A_four_or_more_faces_proved`
-/

/-! ## Section 1: Base Position Image Identification and Elementary Helpers -/

private lemma sign_eq_of_signMod2_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    (h : signMod2 σ = signMod2 τ) : Equiv.Perm.sign σ = Equiv.Perm.sign τ := by
  unfold signMod2 at h
  have h' : (if Equiv.Perm.sign σ = 1 then (0 : ZMod 2) else 1) =
      (if Equiv.Perm.sign τ = 1 then (0 : ZMod 2) else 1) :=
    Multiplicative.ofAdd.injective h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h2 | h2
  · rw [h1, h2]
  · rw [h1, h2] at h'; simp at h'
  · rw [h1, h2] at h'; simp at h'
  · rw [h1, h2]

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod3_cases (z : ZMod 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma subgroup_eq_top_of_faceTurnGen {D : Type} [Fintype D] [DecidableEq D]
    {M : OrientedCubicMap D} (H : Subgroup M.rubikGroup)
    (hgen : ∀ F : M.Face,
      (⟨M.faceTurn F, Subgroup.subset_closure ⟨F, rfl⟩⟩ : M.rubikGroup) ∈ H) :
    ∀ g : M.rubikGroup, g ∈ H := by
  rintro ⟨g, hg⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨F, rfl⟩
    exact hgen F
  | one => exact H.one_mem
  | mul x y hx hy ihx ihy => exact H.mul_mem ihx ihy
  | inv x hx ihx => exact H.inv_mem ihx

private lemma sep_exists_two_outside_pair {α : Type*} [Fintype α] [DecidableEq α]
    (h4 : 4 ≤ Fintype.card α) (c d : α) :
    ∃ u v : α, u ≠ v ∧ u ≠ c ∧ u ≠ d ∧ v ≠ c ∧ v ≠ d := by
  let S : Finset α := Finset.univ \ {c, d}
  have hcard : 2 ≤ S.card := by
    have hcd : ({c, d} : Finset α).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨u, hu, v, hv, huv⟩
  simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hu hv
  exact ⟨u, v, huv, hu.1, hu.2, hv.1, hv.2⟩

private lemma exists_alternating_map_pair {α : Type*} [Fintype α] [DecidableEq α]
    (h4 : 4 ≤ Fintype.card α) {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ ∈ alternatingGroup α, σ a = c ∧ σ b = d := by
  let π₁ : Equiv.Perm α := Equiv.swap a c
  have h1a : π₁ a = c := Equiv.swap_apply_left a c
  have h1b_ne : π₁ b ≠ c := by
    intro h
    exact hab (π₁.injective (h1a.trans h.symm))
  let π₂ : Equiv.Perm α := Equiv.swap (π₁ b) d
  have h2c : π₂ c = c := Equiv.swap_apply_of_ne_of_ne h1b_ne.symm hcd
  let π : Equiv.Perm α := π₂ * π₁
  have hπa : π a = c := by change π₂ (π₁ a) = c; rw [h1a, h2c]
  have hπb : π b = d := by change π₂ (π₁ b) = d; exact Equiv.swap_apply_left (π₁ b) d
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
  · exact ⟨π, Equiv.Perm.mem_alternatingGroup.mpr hs, hπa, hπb⟩
  · rcases sep_exists_two_outside_pair h4 c d with ⟨u, v, huv, huc, hud, hvc, hvd⟩
    refine ⟨Equiv.swap u v * π, Equiv.Perm.mem_alternatingGroup.mpr ?_, ?_, ?_⟩
    · rw [map_mul, Equiv.Perm.sign_swap huv, hs]; decide
    · change Equiv.swap u v (π a) = c
      rw [hπa, Equiv.swap_apply_of_ne_of_ne huc.symm hvc.symm]
    · change Equiv.swap u v (π b) = d
      rw [hπb, Equiv.swap_apply_of_ne_of_ne hud.symm hvd.symm]

private lemma exists_alternating_map_one {α : Type*} [Fintype α] [DecidableEq α]
    (h4 : 4 ≤ Fintype.card α) (a c : α) :
    ∃ σ ∈ alternatingGroup α, σ a = c := by
  rcases Finset.exists_mem_ne (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset α).card) a
    with ⟨b, _, hba⟩
  rcases Finset.exists_mem_ne (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset α).card) c
    with ⟨d, _, hdc⟩
  rcases exists_alternating_map_pair h4 hba.symm hdc.symm with ⟨σ, hσ, ha, _⟩
  exact ⟨σ, hσ, ha⟩

private lemma exists_three_distinct {α : Type*} [Fintype α] [DecidableEq α]
    (h3 : 3 ≤ Fintype.card α) :
    ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have hpos : 0 < (Finset.univ : Finset α).card := by rw [Finset.card_univ]; omega
  rcases Finset.card_pos.mp hpos with ⟨a, _⟩
  rcases Finset.exists_mem_ne (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset α).card) a
    with ⟨b, _, hba⟩
  have hcard : 0 < (Finset.univ \ ({a, b} : Finset α)).card := by
    have hab2 : ({a, b} : Finset α).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  rcases Finset.card_pos.mp hcard with ⟨c, hc⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hc
  exact ⟨a, b, c, hba.symm, Ne.symm hc.2, Ne.symm hc.1⟩

private lemma exists_two_distinct_ne {α : Type*} [Fintype α] [DecidableEq α]
    (h3 : 3 ≤ Fintype.card α) (a : α) :
    ∃ b c : α, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  let S : Finset α := Finset.univ.erase a
  have hcard : 2 ≤ S.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    omega
  rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨b, hb, c, hc, hbc⟩
  exact ⟨b, c, (Finset.mem_erase.mp hb).1, (Finset.mem_erase.mp hc).1, hbc⟩

private lemma card_alternatingGroup_mul_two {α : Type*} [Fintype α] [DecidableEq α]
    (h2 : 2 ≤ Fintype.card α) :
    Nat.card (alternatingGroup α) * 2 = Nat.factorial (Fintype.card α) := by
  have hker : (signMod2Hom α).ker = alternatingGroup α := by
    ext σ
    exact signMod2_eq_one_iff σ
  have hsurj : Function.Surjective (signMod2Hom α) := by
    intro ε
    rcases Finset.one_lt_card.mp (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset α).card)
      with ⟨a, _, b, _, hab⟩
    have hcases : ε = 1 ∨ ε = Multiplicative.ofAdd (1 : ZMod 2) := by
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd ε) with h0 | h1
      · left; exact Multiplicative.toAdd.injective (by simpa using h0)
      · right; exact Multiplicative.toAdd.injective (by simpa using h1)
    rcases hcases with rfl | rfl
    · exact ⟨1, map_one (signMod2Hom α)⟩
    · refine ⟨Equiv.swap a b, ?_⟩
      change signMod2 (Equiv.swap a b) = Multiplicative.ofAdd (1 : ZMod 2)
      unfold signMod2
      rw [Equiv.Perm.sign_swap hab]
      simp
  have heq := QuotientGroup.quotientKerEquivOfSurjective (signMod2Hom α) hsurj
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (signMod2Hom α).ker
  rw [Nat.card_congr heq.toEquiv, hker] at hlag
  have hdom : Nat.card (Equiv.Perm α) = Nat.factorial (Fintype.card α) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  have hcod : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  rw [hdom, hcod] at hlag
  linarith

namespace CoveringTransportData

variable {D DQ : Type} [Fintype D] [DecidableEq D] [Fintype DQ] [DecidableEq DQ]
variable {M : OrientedCubicMap D} {Q : OrientedCubicMap DQ} {π : D → DQ} {d : ℕ}
variable (td : CoveringTransportData M Q π d)

/-- The base position homomorphism `td.basePos` has range equal to `jointMoveGroup Q`. -/
theorem basePos_range_eq_jointMoveGroup :
    td.basePos.range = jointMoveGroup Q := by
  apply le_antisymm
  · rintro _ ⟨⟨g, hg⟩, rfl⟩
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨F, rfl⟩
      change td.basePos (td.faceTurnGen F) ∈ jointMoveGroup Q
      rw [td.basePos_faceTurn]
      exact Subgroup.subset_closure ⟨td.hcov.faceEquiv F, rfl⟩
    | one =>
      change td.basePos 1 ∈ jointMoveGroup Q
      rw [map_one]
      exact Subgroup.one_mem _
    | mul x y hx hy ihx ihy =>
      change td.basePos (⟨x, hx⟩ * ⟨y, hy⟩) ∈ jointMoveGroup Q
      rw [map_mul]
      exact Subgroup.mul_mem _ ihx ihy
    | inv x hx ihx =>
      change td.basePos (⟨x, hx⟩⁻¹) ∈ jointMoveGroup Q
      rw [map_inv]
      exact Subgroup.inv_mem _ ihx
  · rw [jointMoveGroup, Subgroup.closure_le]
    rintro _ ⟨F', rfl⟩
    refine ⟨td.faceTurnGen (td.hcov.faceEquiv.symm F'), ?_⟩
    rw [td.basePos_faceTurn, Equiv.apply_symm_apply]

/-- For a minimal quotient `Q` with at least four faces, `td.basePos.range = baseJointGroup Q`. -/
theorem basePos_range_eq_baseJointGroup (hJones : JonesCycleTheorem)
    (hfQ : 4 ≤ Nat.card Q.Face)
    (hmin : ∀ (n' d' : ℕ) (Q' : OrientedCubicMap (Fin n')) (π' : DQ → Fin n'),
      IsMapCovering Q Q' π' d' → d' = 1) :
    td.basePos.range = baseJointGroup Q := by
  rw [td.basePos_range_eq_jointMoveGroup]
  have h := minimal_quotient_joint_image hJones Q hfQ hmin
  unfold baseJointGroup
  split_ifs with hodd
  · exact h.1 hodd
  · rw [h.2 hodd]
    ext p; rfl

/-! ## Section 2: Pair-Projection Surjectivity on the Base Kernel `K` (§5) -/

private lemma exists_shared_dart_of_hamiltonian {F' J' : Q.Face}
    (hF_ham : Q.faceLength F' = Nat.card Q.Vertex)
    (hJ_lt : Q.faceLength J' < Nat.card Q.Vertex) :
    ∃ q : DQ, Q.faceOf q = F' ∧ Q.faceOf (Q.rev q) = J' := by
  have hneFJ : F' ≠ J' := by intro h; subst h; omega
  obtain ⟨q₀, hq₀⟩ := Quotient.exists_rep J'
  have hq₀' : Q.faceOf q₀ = J' := hq₀
  have hsup : (Q.turnVertex F').support = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Q.card_support_turnVertex, hF_ham, Nat.card_eq_fintype_card]
  have hmove : Q.turnVertex F' (Q.vertexOf q₀) ≠ Q.vertexOf q₀ := by
    have hmem : Q.vertexOf q₀ ∈ (Q.turnVertex F').support := by
      rw [hsup]; exact Finset.mem_univ _
    exact Equiv.Perm.mem_support.mp hmem
  have hface_rev_eq_rot : ∀ r : DQ, Q.faceOf (Q.rev r) = Q.faceOf (Q.rot r) := fun r => by
    have hfn : Q.faceNext (Q.rev r) = Q.rot r := by
      rw [Q.faceNext_eq_rot_mul_rev]
      change Q.rot (Q.rev (Q.rev r)) = Q.rot r
      rw [Q.rev_apply_rev]
    rw [← hfn, Q.faceOf_faceNext']
  have hnotall : ¬ (Q.faceOf q₀ ≠ F' ∧ Q.faceOf (Q.rot.symm q₀) ≠ F' ∧ Q.faceOf (Q.rot q₀) ≠ F') := by
    rintro ⟨h0, h1, h2⟩
    exact hmove (Q.turnVertex_apply_of_not_on_face h0 h1 h2)
  have h0 : Q.faceOf q₀ ≠ F' := by rw [hq₀']; exact hneFJ.symm
  by_cases hrot : Q.faceOf (Q.rot q₀) = F'
  · refine ⟨Q.rev q₀, ?_, ?_⟩
    · rw [hface_rev_eq_rot, hrot]
    · rw [Q.rev_apply_rev, hq₀']
  · have hsymm : Q.faceOf (Q.rot.symm q₀) = F' := by
      by_contra h1
      exact hnotall ⟨h0, h1, hrot⟩
    refine ⟨Q.rot.symm q₀, hsymm, ?_⟩
    rw [hface_rev_eq_rot, Equiv.apply_symm_apply, hq₀']

private lemma mem_normal_of_abelianization_eq_one {H : Type*} [Group H]
    (N : Subgroup H) [N.Normal]
    (hab : ∀ a b : H, QuotientGroup.mk (s := N) (a * b * a⁻¹) = QuotientGroup.mk (s := N) b)
    {x : H} (hx : Abelianization.of x = 1) : x ∈ N := by
  have hcomm : ∀ q₁ q₂ : H ⧸ N, q₁ * q₂ = q₂ * q₁ := by
    intro q₁ q₂
    refine QuotientGroup.induction_on q₁ fun a => QuotientGroup.induction_on q₂ fun b => ?_
    have h1 := hab a b
    have h2 : QuotientGroup.mk (s := N) (a * b * a⁻¹) * QuotientGroup.mk (s := N) a =
        QuotientGroup.mk (s := N) b * QuotientGroup.mk (s := N) a := congrArg (· * _) h1
    have h3 : QuotientGroup.mk (s := N) (a * b * a⁻¹) * QuotientGroup.mk (s := N) a =
        QuotientGroup.mk (s := N) (a * b) := by
      change QuotientGroup.mk (s := N) (a * b * a⁻¹ * a) = _
      simp [mul_assoc]
    exact h3.symm.trans h2
  let : CommGroup (H ⧸ N) := { (inferInstance : Group (H ⧸ N)) with mul_comm := hcomm }
  have hmk : QuotientGroup.mk' N x = 1 := by
    have h1 : Abelianization.lift (QuotientGroup.mk' N) (Abelianization.of x) = 1 := by
      rw [hx, map_one]
    simpa [Abelianization.lift_of] using h1
  exact (QuotientGroup.eq_one_iff _).mp hmk

/-- Vertex-vertex pair-projection surjectivity on the base kernel `K` (§5). -/
theorem pair_proj_V (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q)
    (i j : Q.Vertex) (hij : i ≠ j) (x : td.G × Multiplicative (ZMod 3)) :
    ∃ k : td.K, (td.kCoord k).1 i = x ∧ (td.kCoord k).1 j = 1 := by
  have hV4 : 4 ≤ Fintype.card Q.Vertex := by rw [← Nat.card_eq_fintype_card]; exact h4
  let LV := td.G × Multiplicative (ZMod 3)
  let evalV : Q.Vertex → (td.K →* LV) := fun v =>
    { toFun := fun k => (td.kCoord k).1 v
      map_one' := by simp
      map_mul' := fun k₁ k₂ => by simp }
  let NV : Q.Vertex → Q.Vertex → Subgroup LV := fun u w =>
    { carrier := { a | ∃ k : td.K, evalV u k = a ∧ evalV w k = 1 }
      one_mem' := ⟨1, map_one _, map_one _⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, rfl, h1⟩ ⟨k₂, rfl, h2⟩
        exact ⟨k₁ * k₂, map_mul _ _ _, by rw [map_mul, h1, h2, mul_one]⟩
      inv_mem' := by
        rintro _ ⟨k, rfl, h1⟩
        exact ⟨k⁻¹, map_inv _ _, by rw [map_inv, h1, inv_one]⟩ }
  have hNV_norm : ∀ u w : Q.Vertex, (NV u w).Normal := by
    intro u w
    refine ⟨fun a ha b => ?_⟩
    rcases ha with ⟨k, rfl, hkw⟩
    rcases td.kernel_slotV_surj h4 hf4 hP u b with ⟨h, hh⟩
    dsimp only at hh
    refine ⟨h * k * h⁻¹, ?_, ?_⟩
    · simp only [map_mul, map_inv]; change (td.kCoord h).1 u * _ * ((td.kCoord h).1 u)⁻¹ = _; rw [hh]
    · simp only [map_mul, map_inv]; rw [hkw, mul_one, mul_inv_cancel]
  have hNV_eq : ∀ u₁ w₁ u₂ w₂ : Q.Vertex, u₁ ≠ w₁ → u₂ ≠ w₂ → NV u₁ w₁ = NV u₂ w₂ := by
    have hle : ∀ u₁ w₁ u₂ w₂ : Q.Vertex, u₁ ≠ w₁ → u₂ ≠ w₂ → NV u₁ w₁ ≤ NV u₂ w₂ := by
      intro u₁ w₁ u₂ w₂ h1 h2 a ha
      rcases ha with ⟨k, hk1, hkw⟩
      rcases exists_alternating_map_pair hV4 h1 h2 with ⟨σ, hσA, hσ1, hσ2⟩
      have hpP : (σ, (1 : Equiv.Perm Q.Edge)) ∈ td.basePos.range := by
        rw [hP]
        exact alternatingGroup_prod_le_baseJointGroup Q
          (Subgroup.mem_prod.mpr ⟨hσA, (alternatingGroup Q.Edge).one_mem⟩)
      rcases hpP with ⟨g, hg⟩
      let k' : td.K := ⟨g * k.1 * g⁻¹, td.conj_mem_K g k⟩
      have hc := (td.kCoord_conj g k).1
      have hinv1 : (td.basePos g).1⁻¹ u₂ = u₁ := by
        rw [hg]; change σ⁻¹ u₂ = u₁; rw [← hσ1]; simp
      have hinv2 : (td.basePos g).1⁻¹ w₂ = w₁ := by
        rw [hg]; change σ⁻¹ w₂ = w₁; rw [← hσ2]; simp
      have hk'2 : evalV w₂ k' = 1 := by
        change (td.kCoord k').1 w₂ = 1
        rw [hc w₂, hinv2]
        have hkw' : (td.kCoord k).1 w₁ = 1 := hkw
        rw [hkw', mul_one, mul_inv_cancel]
      have hk'1 : evalV u₂ k' = td.localV g u₁ * a * (td.localV g u₁)⁻¹ := by
        change (td.kCoord k').1 u₂ = _
        rw [hc u₂, hinv1]
        have hk1' : (td.kCoord k).1 u₁ = a := hk1
        rw [hk1']
      have hconj_mem : td.localV g u₁ * a * (td.localV g u₁)⁻¹ ∈ NV u₂ w₂ :=
        ⟨k', hk'1, hk'2⟩
      have h := (hNV_norm u₂ w₂).conj_mem _ hconj_mem (td.localV g u₁)⁻¹
      have heq : (td.localV g u₁)⁻¹ * (td.localV g u₁ * a * (td.localV g u₁)⁻¹) *
          (td.localV g u₁)⁻¹⁻¹ = a := by group
      rwa [heq] at h
    intro u₁ w₁ u₂ w₂ h1 h2
    exact le_antisymm (hle u₁ w₁ u₂ w₂ h1 h2) (hle u₂ w₂ u₁ w₁ h2 h1)
  rcases exists_three_distinct (by omega : 3 ≤ Fintype.card Q.Vertex) with ⟨v₀, v₁, v₂, h01, h12, h02⟩
  let N₀ : Subgroup LV := NV v₀ v₁
  let : N₀.Normal := hNV_norm v₀ v₁
  have hNV_N₀ : ∀ u w : Q.Vertex, u ≠ w → NV u w = N₀ := fun u w huw =>
    hNV_eq u w v₀ v₁ huw h01
  let qV : Q.Vertex → (td.K →* LV ⧸ N₀) := fun u => (QuotientGroup.mk' N₀).comp (evalV u)
  have hker_eq : ∀ u w : Q.Vertex, (qV u).ker = (qV w).ker := by
    have hker_le : ∀ u w : Q.Vertex, (qV u).ker ≤ (qV w).ker := by
      intro u w k hk
      by_cases huw : u = w
      · subst huw; exact hk
      · have hku : evalV u k ∈ NV u w := by
          rw [hNV_N₀ u w huw]
          exact (QuotientGroup.eq_one_iff _).mp hk
        rcases hku with ⟨k', hk'u, hk'w⟩
        have hdiff_u : evalV u (k * k'⁻¹) = 1 := by
          rw [map_mul, map_inv, hk'u, mul_inv_cancel]
        have hdiff_w : evalV w (k * k'⁻¹) = evalV w k := by
          rw [map_mul, map_inv, hk'w, inv_one, mul_one]
        have hmem : evalV w k ∈ N₀ := by
          rw [← hNV_N₀ w u (Ne.symm huw)]
          exact ⟨k * k'⁻¹, hdiff_w, hdiff_u⟩
        exact (QuotientGroup.eq_one_iff _).mpr hmem
    intro u w
    exact le_antisymm (hker_le u w) (hker_le w u)
  -- Subgroup of `M.rubikGroup` acting trivially on `qV v₀` by conjugation.
  let ActsTriv : Subgroup M.rubikGroup :=
    { carrier := { g | ∀ k : td.K, qV v₀ ⟨g * k.1 * g⁻¹, td.conj_mem_K g k⟩ = qV v₀ k }
      one_mem' := by
        intro k
        have heq : (⟨(1 : M.rubikGroup) * k.1 * 1⁻¹, td.conj_mem_K 1 k⟩ : td.K) = k := by
          apply Subtype.ext; simp
        rw [heq]
      mul_mem' := by
        intro g₁ g₂ hg₁ hg₂ k
        let k₂ : td.K := ⟨g₂ * k.1 * g₂⁻¹, td.conj_mem_K g₂ k⟩
        have heq : (⟨(g₁ * g₂) * k.1 * (g₁ * g₂)⁻¹, td.conj_mem_K (g₁ * g₂) k⟩ : td.K) =
            ⟨g₁ * k₂.1 * g₁⁻¹, td.conj_mem_K g₁ k₂⟩ := by
          apply Subtype.ext; simp [k₂, mul_assoc]
        rw [heq, hg₁ k₂, hg₂ k]
      inv_mem' := by
        intro g hg k
        let k' : td.K := ⟨g⁻¹ * k.1 * g, by
          simpa using td.conj_mem_K g⁻¹ k⟩
        have heq : (⟨g * k'.1 * g⁻¹, td.conj_mem_K g k'⟩ : td.K) = k := by
          apply Subtype.ext; simp [k', mul_assoc]
        have h1 := hg k'
        rw [heq] at h1
        have heq2 : (⟨g⁻¹ * k.1 * g⁻¹⁻¹, td.conj_mem_K g⁻¹ k⟩ : td.K) = k' := by
          apply Subtype.ext; simp [k']
        rw [heq2, h1] }
  have hActsTriv_of_central_fix : ∀ (g : M.rubikGroup) (u : Q.Vertex),
      (td.basePos g).1 u = u → (td.localV g u).1 = 1 → g ∈ ActsTriv := by
    intro g u hfix hloc1 k
    let k' : td.K := ⟨g * k.1 * g⁻¹, td.conj_mem_K g k⟩
    have hinv_u : (td.basePos g).1⁻¹ u = u := by
      apply (td.basePos g).1.injective
      change (td.basePos g).1 ((td.basePos g).1⁻¹ u) = (td.basePos g).1 u
      rw [hfix]; simp
    have hsame : evalV u k' = evalV u k := by
      change (td.kCoord k').1 u = (td.kCoord k).1 u
      rw [(td.kCoord_conj g k).1 u, hinv_u]
      refine Prod.ext ?_ ?_
      · simp [hloc1]
      · simp only [Prod.snd_mul, Prod.snd_inv]
        rw [mul_right_comm, mul_inv_cancel, one_mul]
    have hker_u : k' * k⁻¹ ∈ (qV u).ker := by
      change qV u (k' * k⁻¹) = 1
      rw [map_mul, map_inv]
      change QuotientGroup.mk' N₀ (evalV u k') * (QuotientGroup.mk' N₀ (evalV u k))⁻¹ = 1
      rw [hsame, mul_inv_cancel]
    have hker_v0 : k' * k⁻¹ ∈ (qV v₀).ker := by rw [hker_eq v₀ u]; exact hker_u
    have h1 : qV v₀ k' * (qV v₀ k)⁻¹ = 1 := by
      rw [← map_inv, ← map_mul]; exact hker_v0
    exact mul_inv_eq_one.mp h1
  have hActsTriv_nonHam : ∀ F : M.Face,
      Q.faceLength (td.hcov.faceEquiv F) < Nat.card Q.Vertex →
      td.faceTurnGen F ∈ ActsTriv := by
    intro F hlt
    let F' := td.hcov.faceEquiv F
    have hlt' : (Q.turnVertex F').support.card < (Finset.univ : Finset Q.Vertex).card := by
      rw [Q.card_support_turnVertex, Finset.card_univ, ← Nat.card_eq_fintype_card]; exact hlt
    have hne_univ : (Q.turnVertex F').support ≠ Finset.univ := by
      intro h; rw [h] at hlt'; exact lt_irrefl _ hlt'
    have hnot_all : ¬ ∀ u : Q.Vertex, u ∈ (Q.turnVertex F').support := by
      intro hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    push Not at hnot_all
    rcases hnot_all with ⟨u, hu⟩
    have hfix_q : Q.turnVertex F' u = u := Equiv.Perm.notMem_support.mp hu
    have hfix : (td.basePos (td.faceTurnGen F)).1 u = u := by
      rw [td.basePos_faceTurn]; exact hfix_q
    have hloc := td.faceTurn_localV_of_fixed F hfix_q
    exact hActsTriv_of_central_fix (td.faceTurnGen F) u hfix (by rw [hloc]; rfl)
  have hActsTriv_gen : ∀ F : M.Face, td.faceTurnGen F ∈ ActsTriv := by
    intro F
    let F' := td.hcov.faceEquiv F
    have hle := faceLength_le_card_vertex Q F'
    by_cases hlt : Q.faceLength F' < Nat.card Q.Vertex
    · exact hActsTriv_nonHam F hlt
    · have hham : Q.faceLength F' = Nat.card Q.Vertex := by omega
      rcases exists_nonHamiltonian_face Q hf4 with ⟨J', hJ'_lt⟩
      let J := td.hcov.faceEquiv.symm J'
      have hJ_acts : td.faceTurnGen J ∈ ActsTriv := by
        apply hActsTriv_nonHam J
        rwa [Equiv.apply_symm_apply]
      rcases exists_shared_dart_of_hamiltonian hham hJ'_lt with ⟨q, hqF, hqJ⟩
      have htw := td.twoStepReturn_vertex_twist q
      have hFq : td.hcov.faceEquiv.symm (Q.faceOf q) = F := by
        rw [hqF]; exact Equiv.symm_apply_apply _ _
      have hJq : td.hcov.faceEquiv.symm (Q.faceOf (Q.rev q)) = J := by
        rw [hqJ]
      rw [hFq, hJq] at htw
      have hw_acts : td.faceTurnGen J * td.faceTurnGen F ∈ ActsTriv :=
        hActsTriv_of_central_fix _ (Q.vertexOf q) htw.1 (by rw [htw.2])
      have hres := ActsTriv.mul_mem (ActsTriv.inv_mem hJ_acts) hw_acts
      simpa [mul_assoc] using hres
  have hActsTriv_all : ∀ g : M.rubikGroup, g ∈ ActsTriv :=
    subgroup_eq_top_of_faceTurnGen ActsTriv hActsTriv_gen
  -- Step 1: `LV / N₀` is abelian.
  have hquot_ab : ∀ a b : LV,
      QuotientGroup.mk (s := N₀) (a * b * a⁻¹) = QuotientGroup.mk (s := N₀) b := by
    intro a b
    rcases td.kernel_slotV_surj h4 hf4 hP v₀ a with ⟨h, hh⟩
    rcases td.kernel_slotV_surj h4 hf4 hP v₀ b with ⟨k, hk⟩
    have hact := hActsTriv_all h.1 k
    have hbase : (td.basePos h.1).1 = 1 := congrArg Prod.fst h.2
    have hconj : evalV v₀ ⟨h.1 * k.1 * h.1⁻¹, td.conj_mem_K h.1 k⟩ = a * b * a⁻¹ := by
      change (td.kCoord ⟨h.1 * k.1 * h.1⁻¹, _⟩).1 v₀ = _
      rw [(td.kCoord_conj h.1 k).1 v₀, hbase]
      change td.localV h.1 v₀ * (td.kCoord k).1 v₀ * (td.localV h.1 v₀)⁻¹ = a * b * a⁻¹
      have hh' : td.localV h.1 v₀ = a := hh
      have hk' : (td.kCoord k).1 v₀ = b := hk
      rw [hh', hk']
    change QuotientGroup.mk (s := N₀) (evalV v₀ ⟨h.1 * k.1 * h.1⁻¹, _⟩) =
      QuotientGroup.mk (s := N₀) (evalV v₀ k) at hact
    rw [hconj] at hact
    have hk' : evalV v₀ k = b := hk
    rwa [hk'] at hact
  -- Step 2: `qV u = qV v₀` for all `u : Q.Vertex`.
  have hqV_eq : ∀ u : Q.Vertex, ∀ k : td.K, qV u k = qV v₀ k := by
    intro u k
    rcases exists_alternating_map_one hV4 u v₀ with ⟨σ, hσA, hσu⟩
    have hpP : (σ, (1 : Equiv.Perm Q.Edge)) ∈ td.basePos.range := by
      rw [hP]
      exact alternatingGroup_prod_le_baseJointGroup Q
        (Subgroup.mem_prod.mpr ⟨hσA, (alternatingGroup Q.Edge).one_mem⟩)
    rcases hpP with ⟨g, hg⟩
    have hinv : (td.basePos g).1⁻¹ v₀ = u := by
      rw [hg]; change σ⁻¹ v₀ = u; rw [← hσu]; simp
    have hact := hActsTriv_all g k
    change QuotientGroup.mk (s := N₀) (evalV v₀ ⟨g * k.1 * g⁻¹, _⟩) = qV v₀ k at hact
    have hconj : evalV v₀ ⟨g * k.1 * g⁻¹, td.conj_mem_K g k⟩ =
        td.localV g u * evalV u k * (td.localV g u)⁻¹ := by
      change (td.kCoord ⟨g * k.1 * g⁻¹, _⟩).1 v₀ = _
      rw [(td.kCoord_conj g k).1 v₀, hinv]; rfl
    rw [hconj, hquot_ab] at hact
    exact hact
  -- Step 3: `ker(abVHom) ≤ N₀`.
  have hker_ab_le : ∀ a : LV, td.abVHom a = 1 → a ∈ N₀ := by
    intro a ha
    have ha1 : Abelianization.of a.1 = 1 := congrArg Prod.fst ha
    have ha2 : a.2 = 1 := congrArg Prod.snd ha
    let emb : td.G →* LV := MonoidHom.inl td.G (Multiplicative (ZMod 3))
    have hab_a : Abelianization.of a = 1 := by
      have heq : a = emb a.1 := Prod.ext rfl ha2
      rw [heq]
      have hmap : Abelianization.of (emb a.1) = Abelianization.map emb (Abelianization.of a.1) := by
        simp [Abelianization.map_of]
      rw [hmap, ha1, map_one]
    exact mem_normal_of_abelianization_eq_one N₀ hquot_ab hab_a
  -- Step 4: Every `x : LV` lies in `N₀` via `kAb_pair_diff_V` at `v₀, v₁, v₂`.
  have hxN₀ : x ∈ N₀ := by
    have hpair := td.kAb_pair_diff_V h4 hf4 hP v₀ v₁ h01 (td.abVHom x)
    rcases hpair with ⟨k, hk⟩
    have hkv0 : td.abVHom (evalV v₀ k) = td.abVHom x := by
      have h := congrFun (congrArg Prod.fst hk) v₀
      simp only [↓reduceIte] at h
      exact h
    have hkv2 : td.abVHom (evalV v₂ k) = 1 := by
      have h := congrFun (congrArg Prod.fst hk) v₂
      simp only [h02.symm, h12.symm, ↓reduceIte] at h
      exact h
    have h2_mem : evalV v₂ k ∈ N₀ := hker_ab_le _ hkv2
    have h0_mem : evalV v₀ k * x⁻¹ ∈ N₀ :=
      hker_ab_le _ (by rw [map_mul, map_inv, hkv0, mul_inv_cancel])
    have hq2 : qV v₂ k = 1 := (QuotientGroup.eq_one_iff _).mpr h2_mem
    have hq0 : qV v₀ k = 1 := by rw [← hqV_eq v₂ k, hq2]
    have hqx : QuotientGroup.mk (s := N₀) (evalV v₀ k) * (QuotientGroup.mk (s := N₀) x)⁻¹ = 1 := by
      have h1 : QuotientGroup.mk' N₀ (evalV v₀ k * x⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr h0_mem
      rwa [map_mul, map_inv] at h1
    have hq0' : QuotientGroup.mk (s := N₀) (evalV v₀ k) = 1 := hq0
    rw [hq0', one_mul, inv_eq_one] at hqx
    exact (QuotientGroup.eq_one_iff _).mp hqx
  rw [← hNV_N₀ i j hij] at hxN₀
  exact hxN₀

/-- Edge-edge pair-projection surjectivity on the base kernel `K` (§5). -/
theorem pair_proj_E (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q)
    (i j : Q.Edge) (hij : i ≠ j) (y : td.G × Multiplicative (ZMod 2)) :
    ∃ k : td.K, (td.kCoord k).2 i = y ∧ (td.kCoord k).2 j = 1 := by
  have hE6 : 6 ≤ Fintype.card Q.Edge := by
    have := Q.three_mul_vertex_eq_two_mul_edge; rw [← Nat.card_eq_fintype_card]; omega
  let LE := td.G × Multiplicative (ZMod 2)
  let evalE : Q.Edge → (td.K →* LE) := fun e =>
    { toFun := fun k => (td.kCoord k).2 e
      map_one' := by simp
      map_mul' := fun k₁ k₂ => by simp }
  let NE : Q.Edge → Q.Edge → Subgroup LE := fun u w =>
    { carrier := { a | ∃ k : td.K, evalE u k = a ∧ evalE w k = 1 }
      one_mem' := ⟨1, map_one _, map_one _⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, rfl, h1⟩ ⟨k₂, rfl, h2⟩
        exact ⟨k₁ * k₂, map_mul _ _ _, by rw [map_mul, h1, h2, mul_one]⟩
      inv_mem' := by
        rintro _ ⟨k, rfl, h1⟩
        exact ⟨k⁻¹, map_inv _ _, by rw [map_inv, h1, inv_one]⟩ }
  have hNE_norm : ∀ u w : Q.Edge, (NE u w).Normal := by
    intro u w
    refine ⟨fun a ha b => ?_⟩
    rcases ha with ⟨k, rfl, hkw⟩
    rcases td.kernel_slotE_surj h4 hf4 hP u b with ⟨h, hh⟩
    dsimp only at hh
    refine ⟨h * k * h⁻¹, ?_, ?_⟩
    · simp only [map_mul, map_inv]; change (td.kCoord h).2 u * _ * ((td.kCoord h).2 u)⁻¹ = _; rw [hh]
    · simp only [map_mul, map_inv]; rw [hkw, mul_one, mul_inv_cancel]
  have hNE_eq : ∀ u₁ w₁ u₂ w₂ : Q.Edge, u₁ ≠ w₁ → u₂ ≠ w₂ → NE u₁ w₁ = NE u₂ w₂ := by
    have hle : ∀ u₁ w₁ u₂ w₂ : Q.Edge, u₁ ≠ w₁ → u₂ ≠ w₂ → NE u₁ w₁ ≤ NE u₂ w₂ := by
      intro u₁ w₁ u₂ w₂ h1 h2 a ha
      rcases ha with ⟨k, hk1, hkw⟩
      rcases exists_alternating_map_pair (by omega : 4 ≤ Fintype.card Q.Edge) h1 h2 with ⟨τ, hτA, hτ1, hτ2⟩
      have hpP : ((1 : Equiv.Perm Q.Vertex), τ) ∈ td.basePos.range := by
        rw [hP]
        exact alternatingGroup_prod_le_baseJointGroup Q
          (Subgroup.mem_prod.mpr ⟨(alternatingGroup Q.Vertex).one_mem, hτA⟩)
      rcases hpP with ⟨g, hg⟩
      let k' : td.K := ⟨g * k.1 * g⁻¹, td.conj_mem_K g k⟩
      have hc := (td.kCoord_conj g k).2
      have hinv1 : (td.basePos g).2⁻¹ u₂ = u₁ := by
        rw [hg]; change τ⁻¹ u₂ = u₁; rw [← hτ1]; simp
      have hinv2 : (td.basePos g).2⁻¹ w₂ = w₁ := by
        rw [hg]; change τ⁻¹ w₂ = w₁; rw [← hτ2]; simp
      have hk'2 : evalE w₂ k' = 1 := by
        change (td.kCoord k').2 w₂ = 1
        rw [hc w₂, hinv2]
        have hkw' : (td.kCoord k).2 w₁ = 1 := hkw
        rw [hkw', mul_one, mul_inv_cancel]
      have hk'1 : evalE u₂ k' = td.localE g u₁ * a * (td.localE g u₁)⁻¹ := by
        change (td.kCoord k').2 u₂ = _
        rw [hc u₂, hinv1]
        have hk1' : (td.kCoord k).2 u₁ = a := hk1
        rw [hk1']
      have hconj_mem : td.localE g u₁ * a * (td.localE g u₁)⁻¹ ∈ NE u₂ w₂ :=
        ⟨k', hk'1, hk'2⟩
      have h := (hNE_norm u₂ w₂).conj_mem _ hconj_mem (td.localE g u₁)⁻¹
      have heq : (td.localE g u₁)⁻¹ * (td.localE g u₁ * a * (td.localE g u₁)⁻¹) *
          (td.localE g u₁)⁻¹⁻¹ = a := by group
      rwa [heq] at h
    intro u₁ w₁ u₂ w₂ h1 h2
    exact le_antisymm (hle u₁ w₁ u₂ w₂ h1 h2) (hle u₂ w₂ u₁ w₁ h2 h1)
  rcases exists_three_distinct (by omega : 3 ≤ Fintype.card Q.Edge) with ⟨e₀, e₁, e₂, h01, h12, h02⟩
  let N₀ : Subgroup LE := NE e₀ e₁
  let : N₀.Normal := hNE_norm e₀ e₁
  have hNE_N₀ : ∀ u w : Q.Edge, u ≠ w → NE u w = N₀ := fun u w huw =>
    hNE_eq u w e₀ e₁ huw h01
  let qE : Q.Edge → (td.K →* LE ⧸ N₀) := fun u => (QuotientGroup.mk' N₀).comp (evalE u)
  have hker_eq : ∀ u w : Q.Edge, (qE u).ker = (qE w).ker := by
    have hker_le : ∀ u w : Q.Edge, (qE u).ker ≤ (qE w).ker := by
      intro u w k hk
      by_cases huw : u = w
      · subst huw; exact hk
      · have hku : evalE u k ∈ NE u w := by
          rw [hNE_N₀ u w huw]
          exact (QuotientGroup.eq_one_iff _).mp hk
        rcases hku with ⟨k', hk'u, hk'w⟩
        have hdiff_u : evalE u (k * k'⁻¹) = 1 := by
          rw [map_mul, map_inv, hk'u, mul_inv_cancel]
        have hdiff_w : evalE w (k * k'⁻¹) = evalE w k := by
          rw [map_mul, map_inv, hk'w, inv_one, mul_one]
        have hmem : evalE w k ∈ N₀ := by
          rw [← hNE_N₀ w u (Ne.symm huw)]
          exact ⟨k * k'⁻¹, hdiff_w, hdiff_u⟩
        exact (QuotientGroup.eq_one_iff _).mpr hmem
    intro u w
    exact le_antisymm (hker_le u w) (hker_le w u)
  let ActsTriv : Subgroup M.rubikGroup :=
    { carrier := { g | ∀ k : td.K, qE e₀ ⟨g * k.1 * g⁻¹, td.conj_mem_K g k⟩ = qE e₀ k }
      one_mem' := by
        intro k
        have heq : (⟨(1 : M.rubikGroup) * k.1 * 1⁻¹, td.conj_mem_K 1 k⟩ : td.K) = k := by
          apply Subtype.ext; simp
        rw [heq]
      mul_mem' := by
        intro g₁ g₂ hg₁ hg₂ k
        let k₂ : td.K := ⟨g₂ * k.1 * g₂⁻¹, td.conj_mem_K g₂ k⟩
        have heq : (⟨(g₁ * g₂) * k.1 * (g₁ * g₂)⁻¹, td.conj_mem_K (g₁ * g₂) k⟩ : td.K) =
            ⟨g₁ * k₂.1 * g₁⁻¹, td.conj_mem_K g₁ k₂⟩ := by
          apply Subtype.ext; simp [k₂, mul_assoc]
        rw [heq, hg₁ k₂, hg₂ k]
      inv_mem' := by
        intro g hg k
        let k' : td.K := ⟨g⁻¹ * k.1 * g, by simpa using td.conj_mem_K g⁻¹ k⟩
        have heq : (⟨g * k'.1 * g⁻¹, td.conj_mem_K g k'⟩ : td.K) = k := by
          apply Subtype.ext; simp [k', mul_assoc]
        have h1 := hg k'
        rw [heq] at h1
        have heq2 : (⟨g⁻¹ * k.1 * g⁻¹⁻¹, td.conj_mem_K g⁻¹ k⟩ : td.K) = k' := by
          apply Subtype.ext; simp [k']
        rw [heq2, h1] }
  have hActsTriv_gen : ∀ F : M.Face, td.faceTurnGen F ∈ ActsTriv := by
    intro F
    let F' := td.hcov.faceEquiv F
    have hlt : Q.faceLength F' < Nat.card Q.Edge := by
      have := faceLength_add_two_le_card_edge Q h4 F'; omega
    have hlt' : (Q.turnEdge F').support.card < (Finset.univ : Finset Q.Edge).card := by
      rw [Q.card_support_turnEdge, Finset.card_univ, ← Nat.card_eq_fintype_card]; exact hlt
    have hne_univ : (Q.turnEdge F').support ≠ Finset.univ := by
      intro h; rw [h] at hlt'; exact lt_irrefl _ hlt'
    have hnot_all : ¬ ∀ u : Q.Edge, u ∈ (Q.turnEdge F').support := by
      intro hall; exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    push Not at hnot_all
    rcases hnot_all with ⟨u, hu⟩
    have hfix_q : Q.turnEdge F' u = u := Equiv.Perm.notMem_support.mp hu
    have hfix : (td.basePos (td.faceTurnGen F)).2 u = u := by
      rw [td.basePos_faceTurn]; exact hfix_q
    have hloc := td.faceTurn_localE_of_fixed F hfix_q
    intro k
    let k' : td.K := ⟨td.faceTurnGen F * k.1 * (td.faceTurnGen F)⁻¹, td.conj_mem_K _ k⟩
    have hinv_u : (td.basePos (td.faceTurnGen F)).2⁻¹ u = u := by
      apply (td.basePos (td.faceTurnGen F)).2.injective
      change (td.basePos (td.faceTurnGen F)).2 ((td.basePos (td.faceTurnGen F)).2⁻¹ u) =
        (td.basePos (td.faceTurnGen F)).2 u
      rw [hfix]; simp
    have hsame : evalE u k' = evalE u k := by
      change (td.kCoord k').2 u = (td.kCoord k).2 u
      rw [(td.kCoord_conj _ k).2 u, hinv_u, hloc, one_mul, inv_one, mul_one]
    have hker_u : k' * k⁻¹ ∈ (qE u).ker := by
      change qE u (k' * k⁻¹) = 1
      rw [map_mul, map_inv]
      change QuotientGroup.mk' N₀ (evalE u k') * (QuotientGroup.mk' N₀ (evalE u k))⁻¹ = 1
      rw [hsame, mul_inv_cancel]
    have hker_e0 : k' * k⁻¹ ∈ (qE e₀).ker := by rw [hker_eq e₀ u]; exact hker_u
    have h1 : qE e₀ k' * (qE e₀ k)⁻¹ = 1 := by
      rw [← map_inv, ← map_mul]; exact hker_e0
    exact mul_inv_eq_one.mp h1
  have hActsTriv_all : ∀ g : M.rubikGroup, g ∈ ActsTriv :=
    subgroup_eq_top_of_faceTurnGen ActsTriv hActsTriv_gen
  have hquot_ab : ∀ a b : LE,
      QuotientGroup.mk (s := N₀) (a * b * a⁻¹) = QuotientGroup.mk (s := N₀) b := by
    intro a b
    rcases td.kernel_slotE_surj h4 hf4 hP e₀ a with ⟨h, hh⟩
    rcases td.kernel_slotE_surj h4 hf4 hP e₀ b with ⟨k, hk⟩
    have hact := hActsTriv_all h.1 k
    have hbase : (td.basePos h.1).2 = 1 := congrArg Prod.snd h.2
    have hconj : evalE e₀ ⟨h.1 * k.1 * h.1⁻¹, td.conj_mem_K h.1 k⟩ = a * b * a⁻¹ := by
      change (td.kCoord ⟨h.1 * k.1 * h.1⁻¹, _⟩).2 e₀ = _
      rw [(td.kCoord_conj h.1 k).2 e₀, hbase]
      change td.localE h.1 e₀ * (td.kCoord k).2 e₀ * (td.localE h.1 e₀)⁻¹ = a * b * a⁻¹
      have hh' : td.localE h.1 e₀ = a := hh
      have hk' : (td.kCoord k).2 e₀ = b := hk
      rw [hh', hk']
    change QuotientGroup.mk (s := N₀) (evalE e₀ ⟨h.1 * k.1 * h.1⁻¹, _⟩) =
      QuotientGroup.mk (s := N₀) (evalE e₀ k) at hact
    rw [hconj] at hact
    have hk' : evalE e₀ k = b := hk
    rwa [hk'] at hact
  have hqE_eq : ∀ u : Q.Edge, ∀ k : td.K, qE u k = qE e₀ k := by
    intro u k
    rcases exists_alternating_map_one (by omega : 4 ≤ Fintype.card Q.Edge) u e₀ with ⟨τ, hτA, hτu⟩
    have hpP : ((1 : Equiv.Perm Q.Vertex), τ) ∈ td.basePos.range := by
      rw [hP]
      exact alternatingGroup_prod_le_baseJointGroup Q
        (Subgroup.mem_prod.mpr ⟨(alternatingGroup Q.Vertex).one_mem, hτA⟩)
    rcases hpP with ⟨g, hg⟩
    have hinv : (td.basePos g).2⁻¹ e₀ = u := by
      rw [hg]; change τ⁻¹ e₀ = u; rw [← hτu]; simp
    have hact := hActsTriv_all g k
    change QuotientGroup.mk (s := N₀) (evalE e₀ ⟨g * k.1 * g⁻¹, _⟩) = qE e₀ k at hact
    have hconj : evalE e₀ ⟨g * k.1 * g⁻¹, td.conj_mem_K g k⟩ =
        td.localE g u * evalE u k * (td.localE g u)⁻¹ := by
      change (td.kCoord ⟨g * k.1 * g⁻¹, _⟩).2 e₀ = _
      rw [(td.kCoord_conj g k).2 e₀, hinv]; rfl
    rw [hconj, hquot_ab] at hact
    exact hact
  have hker_ab_le : ∀ a : LE, td.abEHom a = 1 → a ∈ N₀ := by
    intro a ha
    have ha1 : Abelianization.of a.1 = 1 := congrArg Prod.fst ha
    have ha2 : a.2 = 1 := congrArg Prod.snd ha
    let emb : td.G →* LE := MonoidHom.inl td.G (Multiplicative (ZMod 2))
    have hab_a : Abelianization.of a = 1 := by
      have heq : a = emb a.1 := Prod.ext rfl ha2
      rw [heq]
      have hmap : Abelianization.of (emb a.1) = Abelianization.map emb (Abelianization.of a.1) := by
        simp [Abelianization.map_of]
      rw [hmap, ha1, map_one]
    exact mem_normal_of_abelianization_eq_one N₀ hquot_ab hab_a
  have hyN₀ : y ∈ N₀ := by
    have hpair := td.kAb_pair_diff_E h4 hf4 hP e₀ e₁ h01 (td.abEHom y)
    rcases hpair with ⟨k, hk⟩
    have hke0 : td.abEHom (evalE e₀ k) = td.abEHom y := by
      have h := congrFun (congrArg Prod.snd hk) e₀
      simp only [↓reduceIte] at h
      exact h
    have hke2 : td.abEHom (evalE e₂ k) = 1 := by
      have h := congrFun (congrArg Prod.snd hk) e₂
      simp only [h02.symm, h12.symm, ↓reduceIte] at h
      exact h
    have h2_mem : evalE e₂ k ∈ N₀ := hker_ab_le _ hke2
    have h0_mem : evalE e₀ k * y⁻¹ ∈ N₀ :=
      hker_ab_le _ (by rw [map_mul, map_inv, hke0, mul_inv_cancel])
    have hq2 : qE e₂ k = 1 := (QuotientGroup.eq_one_iff _).mpr h2_mem
    have hq0 : qE e₀ k = 1 := by rw [← hqE_eq e₂ k, hq2]
    have hqy : QuotientGroup.mk (s := N₀) (evalE e₀ k) * (QuotientGroup.mk (s := N₀) y)⁻¹ = 1 := by
      have h1 : QuotientGroup.mk' N₀ (evalE e₀ k * y⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr h0_mem
      rwa [map_mul, map_inv] at h1
    have hq0' : QuotientGroup.mk (s := N₀) (evalE e₀ k) = 1 := hq0
    rw [hq0', one_mul, inv_eq_one] at hqy
    exact (QuotientGroup.eq_one_iff _).mp hqy
  rw [← hNE_N₀ i j hij] at hyN₀
  exact hyN₀

/-- Vertex-edge mixed pair-projection surjectivity on the base kernel `K` (§5). -/
theorem pair_proj_VE (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q)
    (i : Q.Vertex) (j : Q.Edge) (x : td.G × Multiplicative (ZMod 3)) :
    ∃ k : td.K, (td.kCoord k).1 i = x ∧ (td.kCoord k).2 j = 1 := by
  have hE6 : 6 ≤ Fintype.card Q.Edge := by
    have := Q.three_mul_vertex_eq_two_mul_edge; rw [← Nat.card_eq_fintype_card]; omega
  let LV := td.G × Multiplicative (ZMod 3)
  let MVE : Q.Edge → Subgroup LV := fun e =>
    { carrier := { a | ∃ k : td.K, (td.kCoord k).1 i = a ∧ (td.kCoord k).2 e = 1 }
      one_mem' := ⟨1, by simp, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, rfl, h1⟩ ⟨k₂, rfl, h2⟩
        exact ⟨k₁ * k₂, by simp, by simp [h1, h2]⟩
      inv_mem' := by
        rintro _ ⟨k, rfl, h1⟩
        exact ⟨k⁻¹, by simp, by simp [h1]⟩ }
  have hnorm : ∀ e : Q.Edge, (MVE e).Normal := by
    intro e
    refine ⟨fun a ha b => ?_⟩
    rcases ha with ⟨k, rfl, hke⟩
    rcases td.kernel_slotV_surj h4 hf4 hP i b with ⟨h, hh⟩
    dsimp only at hh
    refine ⟨h * k * h⁻¹, ?_, ?_⟩
    · simp only [map_mul, map_inv, Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply]; rw [hh]
    · simp only [map_mul, map_inv, Prod.snd_mul, Prod.snd_inv, Pi.mul_apply, Pi.inv_apply,
        hke, mul_one, mul_inv_cancel]
  have hMVE_eq : ∀ e₁ e₂ : Q.Edge, MVE e₁ = MVE e₂ := by
    have hle : ∀ e₁ e₂ : Q.Edge, MVE e₁ ≤ MVE e₂ := by
      intro e₁ e₂ a ha
      rcases ha with ⟨k, hki, hke1⟩
      rcases exists_alternating_map_one (by omega : 4 ≤ Fintype.card Q.Edge) e₁ e₂ with ⟨τ, hτA, hτ⟩
      have hpP : ((1 : Equiv.Perm Q.Vertex), τ) ∈ td.basePos.range := by
        rw [hP]
        exact alternatingGroup_prod_le_baseJointGroup Q
          (Subgroup.mem_prod.mpr ⟨(alternatingGroup Q.Vertex).one_mem, hτA⟩)
      rcases hpP with ⟨g, hg⟩
      let k' : td.K := ⟨g * k.1 * g⁻¹, td.conj_mem_K g k⟩
      have hinvV : (td.basePos g).1⁻¹ i = i := by rw [hg]; rfl
      have hinvE : (td.basePos g).2⁻¹ e₂ = e₁ := by
        rw [hg]; change τ⁻¹ e₂ = e₁; rw [← hτ]; simp
      have hk'E : (td.kCoord k').2 e₂ = 1 := by
        rw [(td.kCoord_conj g k).2 e₂, hinvE, hke1, mul_one, mul_inv_cancel]
      have hk'V : (td.kCoord k').1 i = td.localV g i * a * (td.localV g i)⁻¹ := by
        rw [(td.kCoord_conj g k).1 i, hinvV, hki]
      have hconj : td.localV g i * a * (td.localV g i)⁻¹ ∈ MVE e₂ := ⟨k', hk'V, hk'E⟩
      have h := (hnorm e₂).conj_mem _ hconj (td.localV g i)⁻¹
      have heq : (td.localV g i)⁻¹ * (td.localV g i * a * (td.localV g i)⁻¹) *
          (td.localV g i)⁻¹⁻¹ = a := by group
      rwa [heq] at h
    intro e₁ e₂
    exact le_antisymm (hle e₁ e₂) (hle e₂ e₁)
  rcases Finset.exists_mem_ne (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset Q.Edge).card) j
    with ⟨j', _, hjj'⟩
  rcases td.kernel_slotV_surj h4 hf4 hP i x with ⟨k, hki⟩
  rcases td.pair_proj_E h4 hf4 hP j j' hjj'.symm ((td.kCoord k).2 j) with ⟨k₁, hk1j, hk1j'⟩
  have h1 : (td.kCoord k₁).1 i ∈ MVE j := by
    rw [hMVE_eq j j']
    exact ⟨k₁, rfl, hk1j'⟩
  have h2 : (td.kCoord (k * k₁⁻¹)).1 i ∈ MVE j := by
    refine ⟨k * k₁⁻¹, rfl, ?_⟩
    simp only [map_mul, map_inv, Prod.snd_mul, Prod.snd_inv, Pi.mul_apply, Pi.inv_apply,
      hk1j, mul_inv_cancel]
  have hprod := (MVE j).mul_mem h2 h1
  have heq : (td.kCoord (k * k₁⁻¹)).1 i * (td.kCoord k₁).1 i = x := by
    simp only [map_mul, map_inv, Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply,
      inv_mul_cancel_right, hki]
  rwa [heq] at hprod

/-- Edge-vertex mixed pair-projection surjectivity on the base kernel `K` (§5). -/
theorem pair_proj_EV (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q)
    (j : Q.Edge) (i : Q.Vertex) (y : td.G × Multiplicative (ZMod 2)) :
    ∃ k : td.K, (td.kCoord k).2 j = y ∧ (td.kCoord k).1 i = 1 := by
  have hV4 : 4 ≤ Fintype.card Q.Vertex := by rw [← Nat.card_eq_fintype_card]; exact h4
  let LE := td.G × Multiplicative (ZMod 2)
  let MEV : Q.Vertex → Subgroup LE := fun v =>
    { carrier := { a | ∃ k : td.K, (td.kCoord k).2 j = a ∧ (td.kCoord k).1 v = 1 }
      one_mem' := ⟨1, by simp, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, rfl, h1⟩ ⟨k₂, rfl, h2⟩
        exact ⟨k₁ * k₂, by simp, by simp [h1, h2]⟩
      inv_mem' := by
        rintro _ ⟨k, rfl, h1⟩
        exact ⟨k⁻¹, by simp, by simp [h1]⟩ }
  have hnorm : ∀ v : Q.Vertex, (MEV v).Normal := by
    intro v
    refine ⟨fun a ha b => ?_⟩
    rcases ha with ⟨k, rfl, hkv⟩
    rcases td.kernel_slotE_surj h4 hf4 hP j b with ⟨h, hh⟩
    dsimp only at hh
    refine ⟨h * k * h⁻¹, ?_, ?_⟩
    · simp only [map_mul, map_inv, Prod.snd_mul, Prod.snd_inv, Pi.mul_apply, Pi.inv_apply]; rw [hh]
    · simp only [map_mul, map_inv, Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply,
        hkv, mul_one, mul_inv_cancel]
  have hMEV_eq : ∀ v₁ v₂ : Q.Vertex, MEV v₁ = MEV v₂ := by
    have hle : ∀ v₁ v₂ : Q.Vertex, MEV v₁ ≤ MEV v₂ := by
      intro v₁ v₂ a ha
      rcases ha with ⟨k, hkj, hkv1⟩
      rcases exists_alternating_map_one hV4 v₁ v₂ with ⟨σ, hσA, hσ⟩
      have hpP : (σ, (1 : Equiv.Perm Q.Edge)) ∈ td.basePos.range := by
        rw [hP]
        exact alternatingGroup_prod_le_baseJointGroup Q
          (Subgroup.mem_prod.mpr ⟨hσA, (alternatingGroup Q.Edge).one_mem⟩)
      rcases hpP with ⟨g, hg⟩
      let k' : td.K := ⟨g * k.1 * g⁻¹, td.conj_mem_K g k⟩
      have hinvV : (td.basePos g).1⁻¹ v₂ = v₁ := by
        rw [hg]; change σ⁻¹ v₂ = v₁; rw [← hσ]; simp
      have hinvE : (td.basePos g).2⁻¹ j = j := by rw [hg]; rfl
      have hk'V : (td.kCoord k').1 v₂ = 1 := by
        rw [(td.kCoord_conj g k).1 v₂, hinvV, hkv1, mul_one, mul_inv_cancel]
      have hk'E : (td.kCoord k').2 j = td.localE g j * a * (td.localE g j)⁻¹ := by
        rw [(td.kCoord_conj g k).2 j, hinvE, hkj]
      have hconj : td.localE g j * a * (td.localE g j)⁻¹ ∈ MEV v₂ := ⟨k', hk'E, hk'V⟩
      have h := (hnorm v₂).conj_mem _ hconj (td.localE g j)⁻¹
      have heq : (td.localE g j)⁻¹ * (td.localE g j * a * (td.localE g j)⁻¹) *
          (td.localE g j)⁻¹⁻¹ = a := by group
      rwa [heq] at h
    intro v₁ v₂
    exact le_antisymm (hle v₁ v₂) (hle v₂ v₁)
  rcases Finset.exists_mem_ne (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset Q.Vertex).card) i
    with ⟨i', _, hii'⟩
  rcases td.kernel_slotE_surj h4 hf4 hP j y with ⟨k, hkj⟩
  rcases td.pair_proj_V h4 hf4 hP i i' hii'.symm ((td.kCoord k).1 i) with ⟨k₁, hk1i, hk1i'⟩
  have h1 : (td.kCoord k₁).2 j ∈ MEV i := by
    rw [hMEV_eq i i']
    exact ⟨k₁, rfl, hk1i'⟩
  have h2 : (td.kCoord (k * k₁⁻¹)).2 j ∈ MEV i := by
    refine ⟨k * k₁⁻¹, rfl, ?_⟩
    simp only [map_mul, map_inv, Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply,
      hk1i, mul_inv_cancel]
  have hprod := (MEV i).mul_mem h2 h1
  have heq : (td.kCoord (k * k₁⁻¹)).2 j * (td.kCoord k₁).2 j = y := by
    simp only [map_mul, map_inv, Prod.snd_mul, Prod.snd_inv, Pi.mul_apply, Pi.inv_apply,
      inv_mul_cancel_right, hkj]
  rwa [heq] at hprod

/-! ## Section 3: Full Derived-Subgroup Direct Product and Exact Kernel `K` -/

/-- Repacking isomorphism moving `(V → G × C_3) × (E → G × C_2)` into
`((V ⊕ E → G) × ((V → C_3) × (E → C_2)))`. -/
noncomputable def kPack :
    ((Q.Vertex → td.G × Multiplicative (ZMod 3)) ×
     (Q.Edge → td.G × Multiplicative (ZMod 2))) ≃*
    ((Q.Vertex ⊕ Q.Edge → td.G) ×
     ((Q.Vertex → Multiplicative (ZMod 3)) × (Q.Edge → Multiplicative (ZMod 2)))) where
  toFun p := (Sum.elim (fun i => (p.1 i).1) (fun j => (p.2 j).1),
              (fun i => (p.1 i).2, fun j => (p.2 j).2))
  invFun q := (fun i => (q.1 (Sum.inl i), q.2.1 i),
               fun j => (q.1 (Sum.inr j), q.2.2 j))
  left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => Prod.ext rfl rfl) (funext fun _ => Prod.ext rfl rfl)
  right_inv := fun ⟨f, _, _⟩ =>
    Prod.ext (funext fun s => by cases s <;> rfl) (Prod.ext rfl rfl)
  map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ =>
    Prod.ext (funext fun s => by cases s <;> rfl) (Prod.ext rfl rfl)

/-- The full derived-subgroup direct product `[G, G]^V × [G, G]^E` lies in `td.kCoord.range`
with trivial twists and flips. -/
theorem derived_prod_mem_kCoord_range (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q)
    (x : Q.Vertex → td.G) (y : Q.Edge → td.G)
    (hx : ∀ i : Q.Vertex, Abelianization.of (x i) = 1)
    (hy : ∀ j : Q.Edge, Abelianization.of (y j) = 1) :
    ((fun i => (x i, (1 : Multiplicative (ZMod 3)))),
     (fun j => (y j, (1 : Multiplicative (ZMod 2))))) ∈ td.kCoord.range := by
  have hV4 : 4 ≤ Fintype.card Q.Vertex := by rw [← Nat.card_eq_fintype_card]; exact h4
  have hE6 : 6 ≤ Fintype.card Q.Edge := by
    have := Q.three_mul_vertex_eq_two_mul_edge; rw [← Nat.card_eq_fintype_card]; omega
  let Kpack := td.kCoord.range.map td.kPack.toMonoidHom
  have hpair : ∀ p q : Q.Vertex ⊕ Q.Edge, p ≠ q → ∀ g : td.G,
      ∃ c ∈ Kpack, c.1 p = g ∧ c.1 q = 1 := by
    intro p q hpq g
    cases p with
    | inl i =>
      cases q with
      | inl i' =>
        have hne : i ≠ i' := fun h => hpq (congrArg Sum.inl h)
        rcases td.pair_proj_V h4 hf4 hP i i' hne (g, 1) with ⟨k, hk1, hk2⟩
        exact ⟨td.kPack (td.kCoord k), ⟨td.kCoord k, ⟨k, rfl⟩, rfl⟩,
          congrArg Prod.fst hk1, congrArg Prod.fst hk2⟩
      | inr j =>
        rcases td.pair_proj_VE h4 hf4 hP i j (g, 1) with ⟨k, hk1, hk2⟩
        exact ⟨td.kPack (td.kCoord k), ⟨td.kCoord k, ⟨k, rfl⟩, rfl⟩,
          congrArg Prod.fst hk1, congrArg Prod.fst hk2⟩
    | inr j =>
      cases q with
      | inl i =>
        rcases td.pair_proj_EV h4 hf4 hP j i (g, 1) with ⟨k, hk1, hk2⟩
        exact ⟨td.kPack (td.kCoord k), ⟨td.kCoord k, ⟨k, rfl⟩, rfl⟩,
          congrArg Prod.fst hk1, congrArg Prod.fst hk2⟩
      | inr j' =>
        have hne : j ≠ j' := fun h => hpq (congrArg Sum.inr h)
        rcases td.pair_proj_E h4 hf4 hP j j' hne (g, 1) with ⟨k, hk1, hk2⟩
        exact ⟨td.kPack (td.kCoord k), ⟨td.kCoord k, ⟨k, rfl⟩, rfl⟩,
          congrArg Prod.fst hk1, congrArg Prod.fst hk2⟩
  have hdiff : ∀ p : Q.Vertex ⊕ Q.Edge, ∃ q₁ q₂ : Q.Vertex ⊕ Q.Edge,
      q₁ ≠ p ∧ q₂ ≠ p ∧ q₁ ≠ q₂ ∧
      (∀ g : td.G, ∃ c ∈ Kpack, c.1 p * g⁻¹ ∈ lcs td.G 2 ∧
        ∀ r : Q.Vertex ⊕ Q.Edge, r ≠ p → r ≠ q₁ → c.1 r ∈ lcs td.G 2) ∧
      (∀ g : td.G, ∃ c ∈ Kpack, c.1 p * g⁻¹ ∈ lcs td.G 2 ∧
        ∀ r : Q.Vertex ⊕ Q.Edge, r ≠ p → r ≠ q₂ → c.1 r ∈ lcs td.G 2) := by
    intro p
    cases p with
    | inl i =>
      rcases exists_two_distinct_ne (by omega : 3 ≤ Fintype.card Q.Vertex) i with ⟨i₁, i₂, h1i, h2i, h12⟩
      have hmake : ∀ i' : Q.Vertex, i' ≠ i → ∀ g : td.G,
          ∃ c ∈ Kpack, c.1 (Sum.inl i) * g⁻¹ ∈ lcs td.G 2 ∧
            ∀ r : Q.Vertex ⊕ Q.Edge, r ≠ Sum.inl i → r ≠ Sum.inl i' → c.1 r ∈ lcs td.G 2 := by
        intro i' hi' g
        rcases td.kAb_pair_diff_V h4 hf4 hP i i' hi'.symm (Abelianization.of g, 1) with ⟨k, hk⟩
        refine ⟨td.kPack (td.kCoord k), ⟨td.kCoord k, ⟨k, rfl⟩, rfl⟩, ?_, ?_⟩
        · rw [← abelianization_eq_one_iff_mem_lcs2]
          have h0 : Abelianization.of ((td.kCoord k).1 i).1 = Abelianization.of g := by
            have h := congrArg Prod.fst (congrFun (congrArg Prod.fst hk) i)
            simp only [↓reduceIte] at h
            exact h
          change Abelianization.of (((td.kCoord k).1 i).1 * g⁻¹) = 1
          rw [map_mul, map_inv, h0, mul_inv_cancel]
        · intro r hr1 hr2
          rw [← abelianization_eq_one_iff_mem_lcs2]
          cases r with
          | inl u =>
            have hu1 : u ≠ i := fun h => hr1 (congrArg Sum.inl h)
            have hu2 : u ≠ i' := fun h => hr2 (congrArg Sum.inl h)
            have h0 := congrArg Prod.fst (congrFun (congrArg Prod.fst hk) u)
            simp only [hu1, hu2, ↓reduceIte] at h0
            exact h0
          | inr e =>
            have h0 := congrArg Prod.fst (congrFun (congrArg Prod.snd hk) e)
            exact h0
      exact ⟨Sum.inl i₁, Sum.inl i₂,
        fun h => h1i (Sum.inl.inj h), fun h => h2i (Sum.inl.inj h),
        fun h => h12 (Sum.inl.inj h), hmake i₁ h1i, hmake i₂ h2i⟩
    | inr j =>
      rcases exists_two_distinct_ne (by omega : 3 ≤ Fintype.card Q.Edge) j with ⟨j₁, j₂, h1j, h2j, h12⟩
      have hmake : ∀ j' : Q.Edge, j' ≠ j → ∀ g : td.G,
          ∃ c ∈ Kpack, c.1 (Sum.inr j) * g⁻¹ ∈ lcs td.G 2 ∧
            ∀ r : Q.Vertex ⊕ Q.Edge, r ≠ Sum.inr j → r ≠ Sum.inr j' → c.1 r ∈ lcs td.G 2 := by
        intro j' hj' g
        rcases td.kAb_pair_diff_E h4 hf4 hP j j' hj'.symm (Abelianization.of g, 1) with ⟨k, hk⟩
        refine ⟨td.kPack (td.kCoord k), ⟨td.kCoord k, ⟨k, rfl⟩, rfl⟩, ?_, ?_⟩
        · rw [← abelianization_eq_one_iff_mem_lcs2]
          have h0 : Abelianization.of ((td.kCoord k).2 j).1 = Abelianization.of g := by
            have h := congrArg Prod.fst (congrFun (congrArg Prod.snd hk) j)
            simp only [↓reduceIte] at h
            exact h
          change Abelianization.of (((td.kCoord k).2 j).1 * g⁻¹) = 1
          rw [map_mul, map_inv, h0, mul_inv_cancel]
        · intro r hr1 hr2
          rw [← abelianization_eq_one_iff_mem_lcs2]
          cases r with
          | inl u =>
            have h0 := congrArg Prod.fst (congrFun (congrArg Prod.fst hk) u)
            exact h0
          | inr e =>
            have he1 : e ≠ j := fun h => hr1 (congrArg Sum.inr h)
            have he2 : e ≠ j' := fun h => hr2 (congrArg Sum.inr h)
            have h0 := congrArg Prod.fst (congrFun (congrArg Prod.snd hk) e)
            simp only [he1, he2, ↓reduceIte] at h0
            exact h0
      exact ⟨Sum.inr j₁, Sum.inr j₂,
        fun h => h1j (Sum.inr.inj h), fun h => h2j (Sum.inr.inj h),
        fun h => h12 (Sum.inr.inj h), hmake j₁ h1j, hmake j₂ h2j⟩
  have hmem := derived_prod_le_of_pair_proj_and_ab_diff Kpack hpair hdiff (Sum.elim x y)
    (fun s => by cases s with | inl i => exact hx i | inr j => exact hy j)
  rcases hmem with ⟨p, hp, hpeq⟩
  have htarget : td.kPack ((fun i => (x i, (1 : Multiplicative (ZMod 3)))),
      (fun j => (y j, (1 : Multiplicative (ZMod 2))))) =
      (Sum.elim x y, 1) := by
    refine Prod.ext (funext fun s => by cases s <;> rfl) (Prod.ext rfl rfl)
  have hp' : p = ((fun i => (x i, (1 : Multiplicative (ZMod 3)))),
      (fun j => (y j, (1 : Multiplicative (ZMod 2))))) :=
    td.kPack.injective (hpeq.trans htarget.symm)
  rwa [← hp']

/-- Exact characterization of the base kernel coordinate image `td.kCoord.range`. -/
theorem kCoord_range_iff (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q)
    (v : Q.Vertex → td.G × Multiplicative (ZMod 3))
    (e : Q.Edge → td.G × Multiplicative (ZMod 2)) :
    (v, e) ∈ td.kCoord.range ↔
      (∑ i : Q.Vertex, Multiplicative.toAdd (v i).2 = 0) ∧
      (∑ j : Q.Edge, Multiplicative.toAdd (e j).2 = 0) ∧
      (∏ i : Q.Vertex, Abelianization.of (v i).1 = ∏ j : Q.Edge, Abelianization.of (e j).1) ∧
      ((∏ i : Q.Vertex, Abelianization.of (v i).1), (1 : Multiplicative (ZMod 2))) ∈
        faceClassParitySubgroup Q td.hEdge := by
  constructor
  · rintro ⟨k, hk⟩
    have hv : v = td.localV k.1 := (congrArg Prod.fst hk).symm
    have he : e = td.localE k.1 := (congrArg Prod.snd hk).symm
    subst hv; subst he
    have hnec := td.necessity k.1
    have hsg : signMod2 (td.basePos k.1).1 = 1 := by
      have hk1 : (td.basePos k.1).1 = 1 := congrArg Prod.fst k.2
      rw [hk1]; simp [signMod2]
    refine ⟨hnec.1, hnec.2.1, hnec.2.2.2.1, ?_⟩
    have hnecT := hnec.2.2.2.2
    rw [hsg] at hnecT
    exact hnecT
  · rintro ⟨hv, he, hsh, hT⟩
    have hv_prod : ∏ i : Q.Vertex, (v i).2 = 1 := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_prod, toAdd_one]
      exact hv
    have he_prod : ∏ j : Q.Edge, (e j).2 = 1 := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_prod, toAdd_one]
      exact he
    have hkAb_mem :
        ((fun i => (Abelianization.of (v i).1, (v i).2)),
         (fun j => (Abelianization.of (e j).1, (e j).2))) ∈ td.kAb.range :=
      (td.kAb_range_iff h4 hf4 hP _ _).mpr ⟨hv_prod, he_prod, hsh, hT⟩
    rcases hkAb_mem with ⟨k₁, hk₁⟩
    let x' : Q.Vertex → td.G := fun i => (v i).1 * ((td.kCoord k₁).1 i).1⁻¹
    let y' : Q.Edge → td.G := fun j => (e j).1 * ((td.kCoord k₁).2 j).1⁻¹
    have hx' : ∀ i : Q.Vertex, Abelianization.of (x' i) = 1 := fun i => by
      have h0 := congrArg Prod.fst (congrFun (congrArg Prod.fst hk₁) i)
      change Abelianization.of ((v i).1 * ((td.kCoord k₁).1 i).1⁻¹) = 1
      rw [map_mul, map_inv]
      have h0' : Abelianization.of ((td.kCoord k₁).1 i).1 = Abelianization.of (v i).1 := h0
      rw [h0', mul_inv_cancel]
    have hy' : ∀ j : Q.Edge, Abelianization.of (y' j) = 1 := fun j => by
      have h0 := congrArg Prod.fst (congrFun (congrArg Prod.snd hk₁) j)
      change Abelianization.of ((e j).1 * ((td.kCoord k₁).2 j).1⁻¹) = 1
      rw [map_mul, map_inv]
      have h0' : Abelianization.of ((td.kCoord k₁).2 j).1 = Abelianization.of (e j).1 := h0
      rw [h0', mul_inv_cancel]
    rcases td.derived_prod_mem_kCoord_range h4 hf4 hP x' y' hx' hy' with ⟨k₂, hk₂⟩
    refine ⟨k₂ * k₁, ?_⟩
    rw [map_mul, hk₂]
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · have h0 := congrArg Prod.snd (congrFun (congrArg Prod.fst hk₁) i)
      refine Prod.ext ?_ ?_
      · change (v i).1 * ((td.kCoord k₁).1 i).1⁻¹ * ((td.kCoord k₁).1 i).1 = (v i).1
        rw [inv_mul_cancel_right]
      · change (1 : Multiplicative (ZMod 3)) * ((td.kCoord k₁).1 i).2 = (v i).2
        rw [one_mul]; exact h0
    · have h0 := congrArg Prod.snd (congrFun (congrArg Prod.snd hk₁) j)
      refine Prod.ext ?_ ?_
      · change (e j).1 * ((td.kCoord k₁).2 j).1⁻¹ * ((td.kCoord k₁).2 j).1 = (e j).1
        rw [inv_mul_cancel_right]
      · change (1 : Multiplicative (ZMod 2)) * ((td.kCoord k₁).2 j).2 = (e j).2
        rw [one_mul]; exact h0

/-! ## Section 4: Full Coordinate Characterization of `M.rubikGroup` (§6) -/

/-- Exact coordinate characterization of `M.rubikGroup` for `f ≥ 4` (Theorem A). -/
theorem mem_rubikGroup_iff (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q)
    (g : Equiv.Perm D × Equiv.Perm D) :
    g ∈ M.rubikGroup ↔
      ∃ (σ : Equiv.Perm Q.Vertex) (τ : Equiv.Perm Q.Edge)
        (x : Q.Vertex → td.G) (y : Q.Edge → td.G)
        (cc : Q.Vertex → ZMod 3) (bb : Q.Edge → ZMod 2),
        (∀ i u z, td.eC (g.1 (td.eC.symm (i, u, z))) = (σ i, (x i).1 u, z + cc i)) ∧
        (∀ j u w, td.eS (g.2 (td.eS.symm (j, u, w))) = (τ j, (y j).1 u, w + bb j)) ∧
        (∑ i : Q.Vertex, cc i = 0) ∧
        (∑ j : Q.Edge, bb j = 0) ∧
        Equiv.Perm.sign σ = Equiv.Perm.sign τ ∧
        (∏ i : Q.Vertex, Abelianization.of (x i)) =
          (∏ j : Q.Edge, Abelianization.of (y j)) ∧
        ((∏ i : Q.Vertex, Abelianization.of (x i)), signMod2 σ) ∈
          faceClassParitySubgroup Q td.hEdge := by
  constructor
  · intro hg
    let g' : M.rubikGroup := ⟨g, hg⟩
    have hnec := td.necessity g'
    exact ⟨(td.basePos g').1, (td.basePos g').2,
      fun i => (td.localV g' i).1, fun j => (td.localE g' j).1,
      fun i => Multiplicative.toAdd (td.localV g' i).2,
      fun j => Multiplicative.toAdd (td.localE g' j).2,
      td.actionC g', td.actionS g',
      hnec.1, hnec.2.1, hnec.2.2.1, hnec.2.2.2.1, hnec.2.2.2.2⟩
  · rintro ⟨σ, τ, x, y, cc, bb, hactC, hactS, hcc, hbb, hsg, hsh, hT⟩
    have hrange : ((∏ i : Q.Vertex, Abelianization.of (x i)), signMod2 σ) ∈ td.sheetParityHom.range := by
      rw [td.sheetParityHom_range]; exact hT
    rcases hrange with ⟨g₁, hg₁⟩
    have hg₁_sh : td.sheetSum g₁ = ∏ i : Q.Vertex, Abelianization.of (x i) :=
      congrArg Prod.fst hg₁
    have hg₁_par : signMod2 (td.basePos g₁).1 = signMod2 σ :=
      congrArg Prod.snd hg₁
    have hg₁_sgV : Equiv.Perm.sign (td.basePos g₁).1 = Equiv.Perm.sign σ :=
      sign_eq_of_signMod2_eq hg₁_par
    have hg₁_sgE : Equiv.Perm.sign (td.basePos g₁).2 = Equiv.Perm.sign τ :=
      (td.necessity g₁).2.2.1.symm.trans (hg₁_sgV.trans hsg)
    have hdiff_even : (σ, τ) * (td.basePos g₁)⁻¹ ∈
        (alternatingGroup Q.Vertex).prod (alternatingGroup Q.Edge) := by
      rw [Subgroup.mem_prod]
      refine ⟨Equiv.Perm.mem_alternatingGroup.mpr ?_, Equiv.Perm.mem_alternatingGroup.mpr ?_⟩
      · change Equiv.Perm.sign (σ * (td.basePos g₁).1⁻¹) = 1
        rw [map_mul, map_inv, hg₁_sgV, mul_inv_cancel]
      · change Equiv.Perm.sign (τ * (td.basePos g₁).2⁻¹) = 1
        rw [map_mul, map_inv, hg₁_sgE, mul_inv_cancel]
    rcases td.exists_lift_even_sheetSum_one h4 hP hdiff_even with ⟨g₂, hg₂pos, hg₂sh⟩
    let g₀ : M.rubikGroup := g₂ * g₁
    have hg₀pos : td.basePos g₀ = (σ, τ) := by
      change td.basePos (g₂ * g₁) = (σ, τ)
      rw [map_mul, hg₂pos, inv_mul_cancel_right]
    have hg₀sh : td.sheetSum g₀ = ∏ i : Q.Vertex, Abelianization.of (x i) := by
      change td.sheetSum (g₂ * g₁) = _
      rw [map_mul, hg₂sh, hg₁_sh, one_mul]
    have hnec0 := td.necessity g₀
    let v : Q.Vertex → td.G × Multiplicative (ZMod 3) :=
      fun i => ((td.localV g₀ i).1⁻¹ * x i, (td.localV g₀ i).2⁻¹ * Multiplicative.ofAdd (cc i))
    let e : Q.Edge → td.G × Multiplicative (ZMod 2) :=
      fun j => ((td.localE g₀ j).1⁻¹ * y j, (td.localE g₀ j).2⁻¹ * Multiplicative.ofAdd (bb j))
    have hv_sum : ∑ i : Q.Vertex, Multiplicative.toAdd (v i).2 = 0 := by
      simp only [v, toAdd_mul, toAdd_inv, toAdd_ofAdd, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, hnec0.1, hcc, neg_zero, add_zero]
    have he_sum : ∑ j : Q.Edge, Multiplicative.toAdd (e j).2 = 0 := by
      simp only [e, toAdd_mul, toAdd_inv, toAdd_ofAdd, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, hnec0.2.1, hbb, neg_zero, add_zero]
    have hv_sh : ∏ i : Q.Vertex, Abelianization.of (v i).1 = 1 := by
      simp only [v, map_mul, map_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      change (td.sheetSum g₀)⁻¹ * (∏ i : Q.Vertex, Abelianization.of (x i)) = 1
      rw [hg₀sh, inv_mul_cancel]
    have he_sh : ∏ j : Q.Edge, Abelianization.of (e j).1 = 1 := by
      simp only [e, map_mul, map_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      rw [← hnec0.2.2.2.1, ← hsh]
      change (td.sheetSum g₀)⁻¹ * (∏ i : Q.Vertex, Abelianization.of (x i)) = 1
      rw [hg₀sh, inv_mul_cancel]
    have hk_mem : (v, e) ∈ td.kCoord.range :=
      (td.kCoord_range_iff h4 hf4 hP v e).mpr
        ⟨hv_sum, he_sum, hv_sh.trans he_sh.symm, by rw [hv_sh]; exact Subgroup.one_mem _⟩
    rcases hk_mem with ⟨k, hk⟩
    let gfin : M.rubikGroup := g₀ * k.1
    have hpos_fin : td.basePos gfin = (σ, τ) := by
      change td.basePos (g₀ * k.1) = (σ, τ)
      rw [map_mul, hg₀pos, show td.basePos k.1 = 1 from k.2, mul_one]
    have hlocV_fin : ∀ i, td.localV gfin i = (x i, Multiplicative.ofAdd (cc i)) := fun i => by
      change td.localV (g₀ * k.1) i = _
      rw [td.localV_mul, show (td.basePos k.1).1 = 1 from congrArg Prod.fst k.2]
      have hki : td.localV k.1 i = v i := congrFun (congrArg Prod.fst hk) i
      change td.localV g₀ i * td.localV k.1 i = _
      rw [hki]
      refine Prod.ext ?_ ?_
      · change (td.localV g₀ i).1 * ((td.localV g₀ i).1⁻¹ * x i) = x i
        rw [mul_inv_cancel_left]
      · change (td.localV g₀ i).2 * ((td.localV g₀ i).2⁻¹ * Multiplicative.ofAdd (cc i)) = _
        rw [mul_inv_cancel_left]
    have hlocE_fin : ∀ j, td.localE gfin j = (y j, Multiplicative.ofAdd (bb j)) := fun j => by
      change td.localE (g₀ * k.1) j = _
      rw [td.localE_mul, show (td.basePos k.1).2 = 1 from congrArg Prod.snd k.2]
      have hkj : td.localE k.1 j = e j := congrFun (congrArg Prod.snd hk) j
      change td.localE g₀ j * td.localE k.1 j = _
      rw [hkj]
      refine Prod.ext ?_ ?_
      · change (td.localE g₀ j).1 * ((td.localE g₀ j).1⁻¹ * y j) = y j
        rw [mul_inv_cancel_left]
      · change (td.localE g₀ j).2 * ((td.localE g₀ j).2⁻¹ * Multiplicative.ofAdd (bb j)) = _
        rw [mul_inv_cancel_left]
    have heq_g : gfin.1 = g := by
      refine Prod.ext (Equiv.Perm.ext fun d₀ => ?_) (Equiv.Perm.ext fun d₀ => ?_)
      · apply td.eC.injective
        obtain ⟨⟨i, u, z⟩, rfl⟩ := td.eC.symm.surjective d₀
        rw [td.actionC gfin, hactC, hpos_fin, hlocV_fin]
        simp
      · apply td.eS.injective
        obtain ⟨⟨j, u, w⟩, rfl⟩ := td.eS.symm.surjective d₀
        rw [td.actionS gfin, hactS, hpos_fin, hlocE_fin]
        simp
    rw [← heq_g]
    exact gfin.2

/-! ## Section 5: Exact Kernels `H₁`, `H₂`, `H₃` and Group Orders `|R_V|`, `|R|` -/

lemma vertexOf_eq_iff_eC (x₁ x₂ : D) :
    M.vertexOf x₁ = M.vertexOf x₂ ↔
      (td.eC x₁).1 = (td.eC x₂).1 ∧ (td.eC x₁).2.1 = (td.eC x₂).2.1 := by
  have hrot := td.compat.2.1
  constructor
  · intro h
    rw [M.vertexOf_eq_iff] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨(hrot x₁).1.symm, (hrot x₁).2.1.symm⟩
    · exact ⟨((hrot (M.rot x₁)).1.trans (hrot x₁).1).symm,
        ((hrot (M.rot x₁)).2.1.trans (hrot x₁).2.1).symm⟩
  · rintro ⟨h1, h2⟩
    have hz : (td.eC x₂).2.2 = (td.eC x₁).2.2 ∨
        (td.eC x₂).2.2 = (td.eC x₁).2.2 + 1 ∨
        (td.eC x₂).2.2 = (td.eC x₁).2.2 + 1 + 1 := by
      rcases zmod3_cases ((td.eC x₂).2.2 - (td.eC x₁).2.2) with h | h | h
      · left; exact sub_eq_zero.mp h
      · right; left; exact eq_add_of_sub_eq' (by simpa [add_comm] using h)
      · right; right
        have : (td.eC x₂).2.2 = (td.eC x₁).2.2 + 2 := eq_add_of_sub_eq' (by simpa [add_comm] using h)
        rw [this]; ring
    rw [M.vertexOf_eq_iff]
    rcases hz with h | h | h
    · left; exact td.eC.injective (Prod.ext h1.symm (Prod.ext h2.symm h))
    · right; left
      apply td.eC.injective
      refine Prod.ext (h1.symm.trans (hrot x₁).1.symm)
        (Prod.ext (h2.symm.trans (hrot x₁).2.1.symm) (h.trans (hrot x₁).2.2.symm))
    · right; right
      apply td.eC.injective
      refine Prod.ext (h1.symm.trans ((hrot (M.rot x₁)).1.trans (hrot x₁).1).symm)
        (Prod.ext (h2.symm.trans ((hrot (M.rot x₁)).2.1.trans (hrot x₁).2.1).symm)
          (h.trans ((hrot (M.rot x₁)).2.2.trans (by rw [(hrot x₁).2.2])).symm))

lemma edgeOf_eq_iff_eS (x₁ x₂ : D) :
    M.edgeOf x₁ = M.edgeOf x₂ ↔
      (td.eS x₁).1 = (td.eS x₂).1 ∧ (td.eS x₁).2.1 = (td.eS x₂).2.1 := by
  have hrev := td.compat.2.2.2.2.1
  constructor
  · intro h
    rw [M.edgeOf_eq_iff] at h
    rcases h with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨(hrev x₁).1.symm, (hrev x₁).2.1.symm⟩
  · rintro ⟨h1, h2⟩
    have hw : (td.eS x₂).2.2 = (td.eS x₁).2.2 ∨ (td.eS x₂).2.2 = (td.eS x₁).2.2 + 1 := by
      rcases zmod2_eq_zero_or_one ((td.eS x₂).2.2 - (td.eS x₁).2.2) with h | h
      · left; exact sub_eq_zero.mp h
      · right; exact eq_add_of_sub_eq' (by simpa [add_comm] using h)
    rw [M.edgeOf_eq_iff]
    rcases hw with h | h
    · left; exact td.eS.injective (Prod.ext h1.symm (Prod.ext h2.symm h))
    · right
      apply td.eS.injective
      refine Prod.ext (h1.symm.trans (hrev x₁).1.symm)
        (Prod.ext (h2.symm.trans (hrev x₁).2.1.symm) (h.trans (hrev x₁).2.2.symm))

lemma projV_eq_iff (g₁ g₂ : M.rubikGroup) :
    M.projV g₁ = M.projV g₂ ↔
      (td.basePos g₁).1 = (td.basePos g₂).1 ∧ ∀ i, (td.localV g₁ i).1 = (td.localV g₂ i).1 := by
  let u₀ : Fin d := ⟨0, td.hcov.1⟩
  constructor
  · intro h
    have hpt : ∀ (i : Q.Vertex) (u : Fin d),
        (td.basePos g₁).1 i = (td.basePos g₂).1 i ∧
        (td.localV g₁ i).1.1 u = (td.localV g₂ i).1.1 u := by
      intro i u
      let x := td.eC.symm (i, u, 0)
      have hv : M.vertexOf (g₁.1.1 x) = M.vertexOf (g₂.1.1 x) :=
        congrArg (fun p : Equiv.Perm M.Vertex => p (M.vertexOf x)) h
      have he := (td.vertexOf_eq_iff_eC (g₁.1.1 x) (g₂.1.1 x)).mp hv
      rw [td.actionC g₁ i u 0, td.actionC g₂ i u 0] at he
      exact he
    exact ⟨Equiv.Perm.ext fun i => (hpt i u₀).1,
      fun i => Subtype.ext (Equiv.Perm.ext fun u => (hpt i u).2)⟩
  · rintro ⟨hσ, hx⟩
    apply Equiv.Perm.ext
    intro q
    refine Quotient.inductionOn' q fun x => ?_
    obtain ⟨⟨i, u, z⟩, rfl⟩ := td.eC.symm.surjective x
    change M.vertexOf (g₁.1.1 (td.eC.symm (i, u, z))) = M.vertexOf (g₂.1.1 (td.eC.symm (i, u, z)))
    rw [td.vertexOf_eq_iff_eC, td.actionC g₁, td.actionC g₂, hσ, hx i]
    exact ⟨rfl, rfl⟩

lemma projC_eq_iff (g₁ g₂ : M.rubikGroup) :
    M.projC g₁ = M.projC g₂ ↔
      (td.basePos g₁).1 = (td.basePos g₂).1 ∧ ∀ i, td.localV g₁ i = td.localV g₂ i := by
  let u₀ : Fin d := ⟨0, td.hcov.1⟩
  constructor
  · intro h
    have hpt : ∀ (i : Q.Vertex) (u : Fin d),
        (td.basePos g₁).1 i = (td.basePos g₂).1 i ∧
        (td.localV g₁ i).1.1 u = (td.localV g₂ i).1.1 u ∧
        Multiplicative.toAdd (td.localV g₁ i).2 = Multiplicative.toAdd (td.localV g₂ i).2 := by
      intro i u
      have hx : td.eC (g₁.1.1 (td.eC.symm (i, u, 0))) = td.eC (g₂.1.1 (td.eC.symm (i, u, 0))) :=
        congrArg td.eC (congrArg (fun p : Equiv.Perm D => p (td.eC.symm (i, u, 0))) h)
      rw [td.actionC g₁ i u 0, td.actionC g₂ i u 0] at hx
      simp only [zero_add, Prod.mk.injEq] at hx
      exact hx
    exact ⟨Equiv.Perm.ext fun i => (hpt i u₀).1,
      fun i => Prod.ext (Subtype.ext (Equiv.Perm.ext fun u => (hpt i u).2.1))
        (Multiplicative.toAdd.injective (hpt i u₀).2.2)⟩
  · rintro ⟨hσ, hl⟩
    apply Equiv.Perm.ext
    intro x
    obtain ⟨⟨i, u, z⟩, rfl⟩ := td.eC.symm.surjective x
    apply td.eC.injective
    change td.eC (g₁.1.1 (td.eC.symm (i, u, z))) = td.eC (g₂.1.1 (td.eC.symm (i, u, z)))
    rw [td.actionC g₁, td.actionC g₂, hσ, hl i]

lemma projCE_snd_eq_iff (g₁ g₂ : M.rubikGroup) :
    (M.projCE g₁).2 = (M.projCE g₂).2 ↔
      (td.basePos g₁).2 = (td.basePos g₂).2 ∧ ∀ j, (td.localE g₁ j).1 = (td.localE g₂ j).1 := by
  let u₀ : Fin d := ⟨0, td.hcov.1⟩
  constructor
  · intro h
    have hpt : ∀ (j : Q.Edge) (u : Fin d),
        (td.basePos g₁).2 j = (td.basePos g₂).2 j ∧
        (td.localE g₁ j).1.1 u = (td.localE g₂ j).1.1 u := by
      intro j u
      let x := td.eS.symm (j, u, 0)
      have he : M.edgeOf (g₁.1.2 x) = M.edgeOf (g₂.1.2 x) :=
        congrArg (fun p : Equiv.Perm M.Edge => p (M.edgeOf x)) h
      have hs := (td.edgeOf_eq_iff_eS (g₁.1.2 x) (g₂.1.2 x)).mp he
      rw [td.actionS g₁ j u 0, td.actionS g₂ j u 0] at hs
      exact hs
    exact ⟨Equiv.Perm.ext fun j => (hpt j u₀).1,
      fun j => Subtype.ext (Equiv.Perm.ext fun u => (hpt j u).2)⟩
  · rintro ⟨hτ, hy⟩
    apply Equiv.Perm.ext
    intro q
    refine Quotient.inductionOn' q fun x => ?_
    obtain ⟨⟨j, u, w⟩, rfl⟩ := td.eS.symm.surjective x
    change M.edgeOf (g₁.1.2 (td.eS.symm (j, u, w))) = M.edgeOf (g₂.1.2 (td.eS.symm (j, u, w)))
    rw [td.edgeOf_eq_iff_eS, td.actionS g₁, td.actionS g₂, hτ, hy j]
    exact ⟨rfl, rfl⟩

/-- Exact kernel `H₁ ≃* ZeroSum Q.Edge 2`. -/
noncomputable def equivH1 (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q) :
    M.H₁ ≃* ZeroSum Q.Edge 2 := by
  have hbase : ∀ g : M.H₁,
      td.basePos g.1 = 1 ∧ (∀ i, td.localV g.1 i = 1) ∧ (∀ j, (td.localE g.1 j).1 = 1) := by
    intro g
    have hg : M.projCE g.1 = 1 := g.2
    have h1 : M.projC g.1 = M.projC 1 := by
      rw [map_one]; exact congrArg Prod.fst hg
    have h2 : (M.projCE g.1).2 = (M.projCE 1).2 := by
      rw [map_one]; exact congrArg Prod.snd hg
    rw [td.projC_eq_iff] at h1
    rw [td.projCE_snd_eq_iff] at h2
    refine ⟨Prod.ext ?_ ?_, fun i => ?_, fun j => ?_⟩
    · simpa using h1.1
    · simpa using h2.1
    · simpa [td.localV_one] using h1.2 i
    · simpa [td.localE_one] using h2.2 j
  let φ : M.H₁ →* ZeroSum Q.Edge 2 :=
    { toFun := fun g => ⟨fun j => (td.localE g.1 j).2, (td.necessity g.1).2.1⟩
      map_one' := Subtype.ext (funext fun j => by simp [td.localE_one])
      map_mul' := fun g₁ g₂ => Subtype.ext (funext fun j => by
        change (td.localE (g₁.1 * g₂.1) j).2 = (td.localE g₁.1 j).2 * (td.localE g₂.1 j).2
        rw [td.localE_mul, show (td.basePos g₂.1).2 = 1 from congrArg Prod.snd (hbase g₂).1]
        rfl) }
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro g₁ g₂ h
    have hfl : ∀ j, (td.localE g₁.1 j).2 = (td.localE g₂.1 j).2 :=
      fun j => congrFun (congrArg Subtype.val h) j
    have hb1 := hbase g₁
    have hb2 := hbase g₂
    have hk : (⟨g₁.1, hb1.1⟩ : td.K) = ⟨g₂.1, hb2.1⟩ := by
      apply td.kCoord_injective
      refine Prod.ext (funext fun i => by change td.localV g₁.1 i = td.localV g₂.1 i; rw [hb1.2.1, hb2.2.1])
        (funext fun j => Prod.ext (by change (td.localE g₁.1 j).1 = (td.localE g₂.1 j).1; rw [hb1.2.2, hb2.2.2])
          (hfl j))
    exact Subtype.ext (congrArg (fun z : td.K => z.1) hk)
  · intro b
    have hmem : ((fun _ : Q.Vertex => ((1 : td.G), (1 : Multiplicative (ZMod 3)))),
        (fun j : Q.Edge => ((1 : td.G), b.1 j))) ∈ td.kCoord.range :=
      (td.kCoord_range_iff h4 hf4 hP _ _).mpr
        ⟨by simp, b.2, by simp, by simp only [map_one, Finset.prod_const_one]; exact Subgroup.one_mem _⟩
    rcases hmem with ⟨k, hk⟩
    have hkV : ∀ i, td.localV k.1 i = 1 := fun i => congrFun (congrArg Prod.fst hk) i
    have hkE : ∀ j, td.localE k.1 j = (1, b.1 j) := fun j => congrFun (congrArg Prod.snd hk) j
    have hk_H1 : k.1 ∈ M.H₁ := by
      change M.projCE k.1 = 1
      refine Prod.ext ?_ ?_
      · change M.projC k.1 = 1
        rw [← map_one M.projC, td.projC_eq_iff]
        exact ⟨by simpa using congrArg Prod.fst k.2, fun i => by rw [hkV i, td.localV_one]⟩
      · change (M.projCE k.1).2 = 1
        rw [show (1 : Equiv.Perm M.Edge) = (M.projCE 1).2 from
            (congrArg Prod.snd (map_one M.projCE)).symm, td.projCE_snd_eq_iff]
        exact ⟨by simpa using congrArg Prod.snd k.2, fun j => by simp [hkE j, td.localE_one]⟩
    exact ⟨⟨k.1, hk_H1⟩, Subtype.ext (funext fun j => by
      change (td.localE k.1 j).2 = b.1 j
      rw [hkE j])⟩

/-- Exact kernel `H₃ ≃* ZeroSum Q.Vertex 3`. -/
noncomputable def equivH3 (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q) :
    M.H₃ ≃* ZeroSum Q.Vertex 3 := by
  have hlift : ∀ x : M.H₃, ∀ g : M.rubikGroup, M.projC g = x.1.1 →
      (td.basePos g).1 = 1 ∧ ∀ i, (td.localV g i).1 = 1 := by
    intro x g hg
    have hV : M.projV g = M.projV 1 := by
      have hxV : (M.projC_to_V x.1).1 = 1 := congrArg Subtype.val x.2
      rw [map_one]
      apply Equiv.Perm.ext
      intro q
      refine Quotient.inductionOn' q fun d₀ => ?_
      have h1 : (M.projC_to_V x.1).1 (M.vertexOf d₀) = M.vertexOf (x.1.1 d₀) := rfl
      rw [hxV] at h1
      change M.vertexOf (g.1.1 d₀) = M.vertexOf d₀
      have hgx : g.1.1 = x.1.1 := hg
      rw [hgx]; exact h1.symm
    rw [td.projV_eq_iff] at hV
    exact ⟨by simpa using hV.1, fun i => by simpa [td.localV_one] using hV.2 i⟩
  let φ : M.H₃ →* ZeroSum Q.Vertex 3 :=
    { toFun := fun x => ⟨fun i => (td.localV x.1.2.choose i).2, (td.necessity _).1⟩
      map_one' := Subtype.ext (funext fun i => by
        have h1 : M.projC (1 : M.H₃).1.2.choose = M.projC 1 := (1 : M.H₃).1.2.choose_spec
        rw [td.projC_eq_iff] at h1
        change (td.localV (1 : M.H₃).1.2.choose i).2 = 1
        rw [h1.2 i, td.localV_one]; rfl)
      map_mul' := fun x₁ x₂ => Subtype.ext (funext fun i => by
        let g₁ := x₁.1.2.choose
        let g₂ := x₂.1.2.choose
        let g₁₂ := (x₁ * x₂).1.2.choose
        have heq : M.projC g₁₂ = M.projC (g₁ * g₂) := by
          rw [map_mul, x₁.1.2.choose_spec, x₂.1.2.choose_spec]
          exact (x₁ * x₂).1.2.choose_spec
        rw [td.projC_eq_iff] at heq
        have hb2 : (td.basePos g₂).1 = 1 := (hlift x₂ g₂ x₂.1.2.choose_spec).1
        change (td.localV g₁₂ i).2 = (td.localV g₁ i).2 * (td.localV g₂ i).2
        rw [heq.2 i, td.localV_mul, hb2]; rfl) }
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro x₁ x₂ h
    let g₁ := x₁.1.2.choose
    let g₂ := x₂.1.2.choose
    have hl1 := hlift x₁ g₁ x₁.1.2.choose_spec
    have hl2 := hlift x₂ g₂ x₂.1.2.choose_spec
    have htw : ∀ i, (td.localV g₁ i).2 = (td.localV g₂ i).2 :=
      fun i => congrFun (congrArg Subtype.val h) i
    have hC : M.projC g₁ = M.projC g₂ := (td.projC_eq_iff g₁ g₂).mpr
      ⟨hl1.1.trans hl2.1.symm, fun i => Prod.ext ((hl1.2 i).trans (hl2.2 i).symm) (htw i)⟩
    apply Subtype.ext; apply Subtype.ext
    rw [← x₁.1.2.choose_spec, ← x₂.1.2.choose_spec]
    exact hC
  · intro c
    have hmem : ((fun i : Q.Vertex => ((1 : td.G), c.1 i)),
        (fun _ : Q.Edge => ((1 : td.G), (1 : Multiplicative (ZMod 2))))) ∈ td.kCoord.range :=
      (td.kCoord_range_iff h4 hf4 hP _ _).mpr
        ⟨c.2, by simp, by simp, by simp only [map_one, Finset.prod_const_one]; exact Subgroup.one_mem _⟩
    rcases hmem with ⟨k, hk⟩
    have hkV : ∀ i, td.localV k.1 i = (1, c.1 i) := fun i => congrFun (congrArg Prod.fst hk) i
    let xR : M.R_C := ⟨M.projC k.1, ⟨k.1, rfl⟩⟩
    have hxH3 : xR ∈ M.H₃ := by
      apply Subtype.ext
      have hV : M.projV k.1 = 1 := by
        rw [← map_one M.projV, td.projV_eq_iff]
        exact ⟨by simpa using congrArg Prod.fst k.2, fun i => by simp [hkV i, td.localV_one]⟩
      apply Equiv.Perm.ext
      intro q
      refine Quotient.inductionOn' q fun d₀ => ?_
      exact congrArg (fun p : Equiv.Perm M.Vertex => p (M.vertexOf d₀)) hV
    refine ⟨⟨xR, hxH3⟩, Subtype.ext (funext fun i => ?_)⟩
    have hsame : M.projC xR.2.choose = M.projC k.1 := xR.2.choose_spec
    rw [td.projC_eq_iff] at hsame
    change (td.localV xR.2.choose i).2 = c.1 i
    rw [hsame.2 i, hkV i]

/-- Exact kernel `H₂ ≃* (AbelianizationZeroSum Q.Edge td.G ⋊[permAct Q.Edge td.G] alternatingGroup Q.Edge)`. -/
noncomputable def equivH2 (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q) :
    M.H₂ ≃* (AbelianizationZeroSum Q.Edge td.G ⋊[permAct Q.Edge td.G] alternatingGroup Q.Edge) := by
  have hlift : ∀ x : M.H₂, ∀ g : M.rubikGroup, M.projCE g = x.1.1 →
      (td.basePos g).1 = 1 ∧ (∀ i, td.localV g i = 1) ∧
      (td.basePos g).2 ∈ alternatingGroup Q.Edge ∧
      (fun j => (td.localE g ((td.basePos g).2⁻¹ j)).1) ∈ AbelianizationZeroSum Q.Edge td.G := by
    intro x g hg
    have hC : M.projC g = M.projC 1 := by
      have h1 : x.1.1.1 = 1 := congrArg Subtype.val x.2
      change g.1.1 = 1
      have hgx : g.1.1 = x.1.1.1 := congrArg Prod.fst hg
      rw [hgx, h1]
    rw [td.projC_eq_iff] at hC
    have hσ1 : (td.basePos g).1 = 1 := by simpa using hC.1
    have hlV1 : ∀ i, td.localV g i = 1 := fun i => by simpa [td.localV_one] using hC.2 i
    have hnec := td.necessity g
    have hτA : (td.basePos g).2 ∈ alternatingGroup Q.Edge := by
      rw [Equiv.Perm.mem_alternatingGroup, ← hnec.2.2.1, hσ1, map_one]
    have hyAb : (fun j => (td.localE g ((td.basePos g).2⁻¹ j)).1) ∈
        AbelianizationZeroSum Q.Edge td.G := by
      change (∏ j : Q.Edge, Abelianization.of (td.localE g ((td.basePos g).2⁻¹ j)).1) = 1
      rw [Equiv.prod_comp (td.basePos g).2⁻¹ (fun j => Abelianization.of (td.localE g j).1),
        ← hnec.2.2.2.1]
      simp [hlV1]
    exact ⟨hσ1, hlV1, hτA, hyAb⟩
  let φ : M.H₂ →*
      (AbelianizationZeroSum Q.Edge td.G ⋊[permAct Q.Edge td.G] alternatingGroup Q.Edge) :=
    { toFun := fun x =>
        let g := x.1.2.choose
        let hl := hlift x g x.1.2.choose_spec
        SemidirectProduct.mk ⟨fun j => (td.localE g ((td.basePos g).2⁻¹ j)).1, hl.2.2.2⟩
          ⟨(td.basePos g).2, hl.2.2.1⟩
      map_one' := by
        let g := (1 : M.H₂).1.2.choose
        have hCE : (M.projCE g).2 = (M.projCE 1).2 :=
          congrArg Prod.snd ((1 : M.H₂).1.2.choose_spec.trans (map_one M.projCE).symm)
        rw [td.projCE_snd_eq_iff] at hCE
        have hτ : (td.basePos g).2 = 1 := by simpa using hCE.1
        have hy : ∀ j, (td.localE g j).1 = 1 := fun j => by simpa [td.localE_one] using hCE.2 j
        apply SemidirectProduct.ext
        · exact Subtype.ext (funext fun j => by
            change (td.localE g ((td.basePos g).2⁻¹ j)).1 = 1; exact hy _)
        · exact Subtype.ext hτ
      map_mul' := fun x₁ x₂ => by
        let g₁ := x₁.1.2.choose
        let g₂ := x₂.1.2.choose
        let g₁₂ := (x₁ * x₂).1.2.choose
        have hCE : (M.projCE g₁₂).2 = (M.projCE (g₁ * g₂)).2 := by
          have h1 : M.projCE g₁₂ = M.projCE (g₁ * g₂) := by
            rw [map_mul, x₁.1.2.choose_spec, x₂.1.2.choose_spec]
            exact (x₁ * x₂).1.2.choose_spec
          exact congrArg Prod.snd h1
        rw [td.projCE_snd_eq_iff] at hCE
        apply SemidirectProduct.ext
        · apply Subtype.ext; funext j
          change (td.localE g₁₂ ((td.basePos g₁₂).2⁻¹ j)).1 =
            (td.localE g₁ ((td.basePos g₁).2⁻¹ j)).1 *
              (td.localE g₂ ((td.basePos g₂).2⁻¹ ((td.basePos g₁).2⁻¹ j))).1
          rw [hCE.1, hCE.2, map_mul]
          change (td.localE (g₁ * g₂) (((td.basePos g₁).2 * (td.basePos g₂).2)⁻¹ j)).1 = _
          rw [mul_inv_rev]
          change (td.localE (g₁ * g₂) ((td.basePos g₂).2⁻¹ ((td.basePos g₁).2⁻¹ j))).1 = _
          rw [td.localE_mul]
          have hcancel : (td.basePos g₂).2 ((td.basePos g₂).2⁻¹ ((td.basePos g₁).2⁻¹ j)) =
              (td.basePos g₁).2⁻¹ j := by simp
          rw [hcancel]
          rfl
        · apply Subtype.ext
          change (td.basePos g₁₂).2 = (td.basePos g₁).2 * (td.basePos g₂).2
          rw [hCE.1, map_mul]; rfl }
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro x₁ x₂ h
    let g₁ := x₁.1.2.choose
    let g₂ := x₂.1.2.choose
    have hl1 := hlift x₁ g₁ x₁.1.2.choose_spec
    have hl2 := hlift x₂ g₂ x₂.1.2.choose_spec
    have hτ : (td.basePos g₁).2 = (td.basePos g₂).2 :=
      congrArg (fun p => p.right.1) h
    have hy_tgt : ∀ j, (td.localE g₁ ((td.basePos g₁).2⁻¹ j)).1 =
        (td.localE g₂ ((td.basePos g₂).2⁻¹ j)).1 :=
      fun j => congrFun (congrArg (fun p => p.left.1) h) j
    have hy : ∀ j, (td.localE g₁ j).1 = (td.localE g₂ j).1 := fun j => by
      have h0 := hy_tgt ((td.basePos g₁).2 j)
      have hc1 : (td.basePos g₁).2⁻¹ ((td.basePos g₁).2 j) = j := by simp
      have hc2 : (td.basePos g₂).2⁻¹ ((td.basePos g₁).2 j) = j := by rw [← hτ]; simp
      rwa [hc1, hc2] at h0
    have hC1 : x₁.1.1.1 = 1 := congrArg Subtype.val x₁.2
    have hC2 : x₂.1.1.1 = 1 := congrArg Subtype.val x₂.2
    have hE : (M.projCE g₁).2 = (M.projCE g₂).2 := (td.projCE_snd_eq_iff g₁ g₂).mpr ⟨hτ, hy⟩
    apply Subtype.ext; apply Subtype.ext
    refine Prod.ext (hC1.trans hC2.symm) ?_
    rw [← congrArg Prod.snd x₁.1.2.choose_spec, ← congrArg Prod.snd x₂.1.2.choose_spec]
    exact hE
  · rintro ⟨y, τ⟩
    let y_src : Q.Edge → td.G := fun j => y.1 (τ.1 j)
    let pS : Equiv.Perm (Q.Edge × Fin d × ZMod 2) :=
      { toFun := fun ⟨j, u, w⟩ => (τ.1 j, (y_src j).1 u, w)
        invFun := fun ⟨j, u, w⟩ => (τ.1⁻¹ j, (y_src (τ.1⁻¹ j)).1⁻¹ u, w)
        left_inv := fun ⟨j, u, w⟩ => by simp
        right_inv := fun ⟨j, u, w⟩ => by simp }
    let g_raw : Equiv.Perm D × Equiv.Perm D := (1, td.eS.symm.permCongr pS)
    have hg_mem : g_raw ∈ M.rubikGroup := by
      rw [td.mem_rubikGroup_iff h4 hf4 hP]
      refine ⟨1, τ.1, fun _ => 1, y_src, fun _ => 0, fun _ => 0, ?_, ?_, by simp, by simp, ?_, ?_, ?_⟩
      · intro i u z; simp [g_raw]
      · intro j u w; simp [g_raw, pS]
      · rw [map_one, Equiv.Perm.mem_alternatingGroup.mp τ.2]
      · simp only [map_one, Finset.prod_const_one]
        change 1 = ∏ j : Q.Edge, Abelianization.of (y.1 (τ.1 j))
        rw [Equiv.prod_comp τ.1 (fun j => Abelianization.of (y.1 j))]
        exact y.2.symm
      · simp only [map_one, Finset.prod_const_one]
        have hs1 : signMod2 (1 : Equiv.Perm Q.Vertex) = 1 := by simp [signMod2]
        rw [hs1]; exact Subgroup.one_mem _
    let g : M.rubikGroup := ⟨g_raw, hg_mem⟩
    have hactS : ∀ j u w, td.eS (g.1.2 (td.eS.symm (j, u, w))) = (τ.1 j, (y_src j).1 u, w) :=
      fun j u w => by simp [g, g_raw, pS]
    let u₀ : Fin d := ⟨0, td.hcov.1⟩
    have hτ_eq : (td.basePos g).2 = τ.1 := Equiv.Perm.ext fun j => by
      have h1 := td.actionS g j u₀ 0
      rw [hactS j u₀ 0] at h1
      exact (congrArg Prod.fst h1).symm
    have hy_eq : ∀ j, (td.localE g j).1 = y_src j := fun j => Subtype.ext (Equiv.Perm.ext fun u => by
      have h1 := td.actionS g j u 0
      rw [hactS j u 0] at h1
      exact (congrArg (fun p => p.2.1) h1).symm)
    let xR : M.R_CE := ⟨M.projCE g, ⟨g, rfl⟩⟩
    have hxH2 : xR ∈ M.H₂ := Subtype.ext rfl
    refine ⟨⟨xR, hxH2⟩, ?_⟩
    have hCE : (M.projCE xR.2.choose).2 = (M.projCE g).2 := congrArg Prod.snd xR.2.choose_spec
    rw [td.projCE_snd_eq_iff] at hCE
    apply SemidirectProduct.ext
    · apply Subtype.ext; funext j
      change (td.localE xR.2.choose ((td.basePos xR.2.choose).2⁻¹ j)).1 = y.1 j
      rw [hCE.1, hCE.2, hτ_eq, hy_eq]
      simp [y_src]
    · apply Subtype.ext
      change (td.basePos xR.2.choose).2 = τ.1
      rw [hCE.1, hτ_eq]

/-- Exact vertex-action order formula and divisibility for `f ≥ 4` (Theorem A). -/
theorem card_R_V_formula (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q) :
    let T := faceClassParitySubgroup Q td.hEdge
    (2 * Nat.card (Abelianization td.G)) ∣
      (Nat.factorial (Nat.card Q.Vertex) * (Nat.card td.G) ^ (Nat.card Q.Vertex)) ∧
    (2 * Nat.card (Abelianization td.G)) ∣
      (Nat.factorial (Nat.card Q.Vertex) * (Nat.card td.G) ^ (Nat.card Q.Vertex) * Nat.card T) ∧
    Nat.card M.R_V * (2 * Nat.card (Abelianization td.G)) =
      Nat.factorial (Nat.card Q.Vertex) * (Nat.card td.G) ^ (Nat.card Q.Vertex) * Nat.card T := by
  intro T
  have hV4 : 4 ≤ Fintype.card Q.Vertex := by rw [← Nat.card_eq_fintype_card]; exact h4
  have hE6 : 6 ≤ Fintype.card Q.Edge := by
    have := Q.three_mul_vertex_eq_two_mul_edge; rw [← Nat.card_eq_fintype_card]; omega
  let W := (Q.Vertex → td.G) ⋊[permActFull Q.Vertex td.G] Equiv.Perm Q.Vertex
  let Φ : W →* Abelianization td.G × Multiplicative (ZMod 2) :=
    { toFun := fun p => (∏ i : Q.Vertex, Abelianization.of (p.left i), signMod2 p.right)
      map_one' := by
        refine Prod.ext (by simp) ?_
        change signMod2 (1 : Equiv.Perm Q.Vertex) = 1
        unfold signMod2; simp
      map_mul' := fun p₁ p₂ => by
        refine Prod.ext ?_ ?_
        · change (∏ i : Q.Vertex, Abelianization.of (p₁.left i * p₂.left (p₁.right⁻¹ i))) =
            (∏ i : Q.Vertex, Abelianization.of (p₁.left i)) *
              (∏ i : Q.Vertex, Abelianization.of (p₂.left i))
          simp only [map_mul, Finset.prod_mul_distrib]
          congr 1
          exact Equiv.prod_comp (p₁.right⁻¹ : Q.Vertex ≃ Q.Vertex)
            (fun i => Abelianization.of (p₂.left i))
        · exact signMod2_mul p₁.right p₂.right }
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨b, ε⟩
    rcases QuotientGroup.mk_surjective b with ⟨g, rfl⟩
    rcases Finset.one_lt_card.mp (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset Q.Vertex).card)
      with ⟨v₀, _, v₁, _, hv01⟩
    let x : Q.Vertex → td.G := fun i => if i = v₀ then g else 1
    have hx : (∏ i : Q.Vertex, Abelianization.of (x i)) = Abelianization.of g := by
      rw [Finset.prod_eq_single v₀]
      · simp [x]
      · intro i _ hi; simp [x, hi]
      · intro h; exact (h (Finset.mem_univ v₀)).elim
    have hε_cases : ε = 1 ∨ ε = Multiplicative.ofAdd (1 : ZMod 2) := by
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd ε) with h0 | h1
      · left; exact Multiplicative.toAdd.injective (by simpa using h0)
      · right; exact Multiplicative.toAdd.injective (by simpa using h1)
    rcases hε_cases with rfl | rfl
    · refine ⟨SemidirectProduct.mk x 1, Prod.ext hx ?_⟩
      change signMod2 (1 : Equiv.Perm Q.Vertex) = 1; simp [signMod2]
    · refine ⟨SemidirectProduct.mk x (Equiv.swap v₀ v₁), Prod.ext hx ?_⟩
      change signMod2 (Equiv.swap v₀ v₁) = Multiplicative.ofAdd (1 : ZMod 2)
      unfold signMod2; rw [Equiv.Perm.sign_swap hv01]; simp
  -- Identify `M.R_V ≃* T.comap Φ`.
  let ψ : M.R_V →* T.comap Φ :=
    { toFun := fun r =>
        let g := r.2.choose
        ⟨SemidirectProduct.mk (fun i => (td.localV g ((td.basePos g).1⁻¹ i)).1) (td.basePos g).1, by
          change ((∏ i : Q.Vertex, Abelianization.of (td.localV g ((td.basePos g).1⁻¹ i)).1),
              signMod2 (td.basePos g).1) ∈ T
          rw [Equiv.prod_comp (td.basePos g).1⁻¹ (fun i => Abelianization.of (td.localV g i).1)]
          exact (td.necessity g).2.2.2.2⟩
      map_one' := by
        let g := (1 : M.R_V).2.choose
        have hV : M.projV g = M.projV 1 := (1 : M.R_V).2.choose_spec.trans (map_one M.projV).symm
        rw [td.projV_eq_iff] at hV
        apply Subtype.ext; apply SemidirectProduct.ext
        · funext i
          change (td.localV g ((td.basePos g).1⁻¹ i)).1 = 1
          simpa [td.localV_one] using hV.2 ((td.basePos g).1⁻¹ i)
        · simpa using hV.1
      map_mul' := fun r₁ r₂ => by
        let g₁ := r₁.2.choose
        let g₂ := r₂.2.choose
        let g₁₂ := (r₁ * r₂).2.choose
        have hV : M.projV g₁₂ = M.projV (g₁ * g₂) := by
          rw [map_mul, r₁.2.choose_spec, r₂.2.choose_spec]
          exact (r₁ * r₂).2.choose_spec
        rw [td.projV_eq_iff] at hV
        apply Subtype.ext; apply SemidirectProduct.ext
        · funext i
          change (td.localV g₁₂ ((td.basePos g₁₂).1⁻¹ i)).1 =
            (td.localV g₁ ((td.basePos g₁).1⁻¹ i)).1 *
              (td.localV g₂ ((td.basePos g₂).1⁻¹ ((td.basePos g₁).1⁻¹ i))).1
          rw [hV.1, hV.2, map_mul]
          change (td.localV (g₁ * g₂) (((td.basePos g₁).1 * (td.basePos g₂).1)⁻¹ i)).1 = _
          rw [mul_inv_rev]
          change (td.localV (g₁ * g₂) ((td.basePos g₂).1⁻¹ ((td.basePos g₁).1⁻¹ i))).1 = _
          rw [td.localV_mul]
          have hcancel : (td.basePos g₂).1 ((td.basePos g₂).1⁻¹ ((td.basePos g₁).1⁻¹ i)) =
              (td.basePos g₁).1⁻¹ i := by simp
          rw [hcancel]
          rfl
        · change (td.basePos g₁₂).1 = (td.basePos g₁).1 * (td.basePos g₂).1
          rw [hV.1, map_mul]; rfl }
  have hψ_bij : Function.Bijective ψ := by
    constructor
    · intro r₁ r₂ h
      let g₁ := r₁.2.choose
      let g₂ := r₂.2.choose
      have hσ : (td.basePos g₁).1 = (td.basePos g₂).1 := congrArg (fun p => p.1.right) h
      have hx_tgt : ∀ i, (td.localV g₁ ((td.basePos g₁).1⁻¹ i)).1 =
          (td.localV g₂ ((td.basePos g₂).1⁻¹ i)).1 :=
        fun i => congrFun (congrArg (fun p => p.1.left) h) i
      have hx : ∀ i, (td.localV g₁ i).1 = (td.localV g₂ i).1 := fun i => by
        have h0 := hx_tgt ((td.basePos g₁).1 i)
        have hc1 : (td.basePos g₁).1⁻¹ ((td.basePos g₁).1 i) = i := by simp
        have hc2 : (td.basePos g₂).1⁻¹ ((td.basePos g₁).1 i) = i := by rw [← hσ]; simp
        rwa [hc1, hc2] at h0
      apply Subtype.ext
      rw [← r₁.2.choose_spec, ← r₂.2.choose_spec]
      exact (td.projV_eq_iff g₁ g₂).mpr ⟨hσ, hx⟩
    · rintro ⟨⟨x, σ⟩, hmem⟩
      let x_src : Q.Vertex → td.G := fun i => x (σ i)
      have hx_ab : (∏ i : Q.Vertex, Abelianization.of (x_src i)) =
          ∏ i : Q.Vertex, Abelianization.of (x i) :=
        Equiv.prod_comp σ (fun i => Abelianization.of (x i))
      rcases Finset.one_lt_card.mp (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset Q.Edge).card)
        with ⟨e₀, _, e₁, _, he01⟩
      let τ : Equiv.Perm Q.Edge := if Equiv.Perm.sign σ = 1 then 1 else Equiv.swap e₀ e₁
      have hsg : Equiv.Perm.sign σ = Equiv.Perm.sign τ := by
        dsimp only [τ]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
        · simp [h1]
        · simp [h1, Equiv.Perm.sign_swap he01]
      let b_src : Abelianization td.G := ∏ i : Q.Vertex, Abelianization.of (x_src i)
      rcases QuotientGroup.mk_surjective b_src with ⟨ge, hge⟩
      let y : Q.Edge → td.G := fun j => if j = e₀ then ge else 1
      have hy_ab : (∏ i : Q.Vertex, Abelianization.of (x_src i)) =
          ∏ j : Q.Edge, Abelianization.of (y j) := by
        have hge' : Abelianization.of ge = b_src := hge
        rw [Finset.prod_eq_single e₀]
        · simp [y, hge', b_src]
        · intro j _ hj; simp [y, hj]
        · intro h; exact (h (Finset.mem_univ e₀)).elim
      let pC : Equiv.Perm (Q.Vertex × Fin d × ZMod 3) :=
        { toFun := fun ⟨i, u, z⟩ => (σ i, (x_src i).1 u, z)
          invFun := fun ⟨i, u, z⟩ => (σ⁻¹ i, (x_src (σ⁻¹ i)).1⁻¹ u, z)
          left_inv := fun ⟨i, u, z⟩ => by simp
          right_inv := fun ⟨i, u, z⟩ => by simp }
      let pS : Equiv.Perm (Q.Edge × Fin d × ZMod 2) :=
        { toFun := fun ⟨j, u, w⟩ => (τ j, (y j).1 u, w)
          invFun := fun ⟨j, u, w⟩ => (τ⁻¹ j, (y (τ⁻¹ j)).1⁻¹ u, w)
          left_inv := fun ⟨j, u, w⟩ => by simp
          right_inv := fun ⟨j, u, w⟩ => by simp }
      let g_raw : Equiv.Perm D × Equiv.Perm D := (td.eC.symm.permCongr pC, td.eS.symm.permCongr pS)
      have hg_mem : g_raw ∈ M.rubikGroup := by
        rw [td.mem_rubikGroup_iff h4 hf4 hP]
        refine ⟨σ, τ, x_src, y, fun _ => 0, fun _ => 0, ?_, ?_, by simp, by simp, hsg, hy_ab, ?_⟩
        · intro i u z; simp [g_raw, pC]
        · intro j u w; simp [g_raw, pS]
        · rw [hx_ab]; exact hmem
      let g : M.rubikGroup := ⟨g_raw, hg_mem⟩
      let u₀ : Fin d := ⟨0, td.hcov.1⟩
      have hactC : ∀ i u z, td.eC (g.1.1 (td.eC.symm (i, u, z))) = (σ i, (x_src i).1 u, z) :=
        fun i u z => by simp [g, g_raw, pC]
      have hσ_eq : (td.basePos g).1 = σ := Equiv.Perm.ext fun i => by
        have h1 := td.actionC g i u₀ 0
        rw [hactC i u₀ 0] at h1
        exact (congrArg Prod.fst h1).symm
      have hx_eq : ∀ i, (td.localV g i).1 = x_src i := fun i => Subtype.ext (Equiv.Perm.ext fun u => by
        have h1 := td.actionC g i u 0
        rw [hactC i u 0] at h1
        exact (congrArg (fun p => p.2.1) h1).symm)
      let r : M.R_V := ⟨M.projV g, ⟨g, rfl⟩⟩
      refine ⟨r, ?_⟩
      have hV : M.projV r.2.choose = M.projV g := r.2.choose_spec
      rw [td.projV_eq_iff] at hV
      apply Subtype.ext; apply SemidirectProduct.ext
      · funext i
        change (td.localV r.2.choose ((td.basePos r.2.choose).1⁻¹ i)).1 = x i
        rw [hV.1, hV.2, hσ_eq, hx_eq]
        simp [x_src]
      · change (td.basePos r.2.choose).1 = σ
        rw [hV.1, hσ_eq]
  -- Now count `W`, `Φ.ker`, and `T.comap Φ`.
  have hcard_R_V : Nat.card M.R_V = Nat.card (T.comap Φ) :=
    Nat.card_congr (Equiv.ofBijective ψ hψ_bij)
  have hcard_W : Nat.card W = Nat.factorial (Nat.card Q.Vertex) * (Nat.card td.G) ^ (Nat.card Q.Vertex) := by
    let : Fintype td.G := Fintype.ofFinite td.G
    have heqW : W ≃ (Q.Vertex → td.G) × Equiv.Perm Q.Vertex :=
      { toFun := fun p => (p.left, p.right)
        invFun := fun q => SemidirectProduct.mk q.1 q.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heqW, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_perm, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, mul_comm]
  have hcard_cod : Nat.card (Abelianization td.G × Multiplicative (ZMod 2)) =
      2 * Nat.card (Abelianization td.G) := by
    rw [Nat.card_prod,
      show Nat.card (Multiplicative (ZMod 2)) = 2 by
        rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card],
      mul_comm]
  have hker_mul : Nat.card Φ.ker * (2 * Nat.card (Abelianization td.G)) =
      Nat.factorial (Nat.card Q.Vertex) * (Nat.card td.G) ^ (Nat.card Q.Vertex) := by
    have heq := QuotientGroup.quotientKerEquivOfSurjective Φ hΦ_surj
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup Φ.ker
    rw [Nat.card_congr heq.toEquiv, hcard_W, hcard_cod] at hlag
    linarith
  let ΦT : T.comap Φ →* T :=
    { toFun := fun p => ⟨Φ p.1, p.2⟩
      map_one' := Subtype.ext (map_one Φ)
      map_mul' := fun p₁ p₂ => Subtype.ext (map_mul Φ p₁.1 p₂.1) }
  have hΦT_surj : Function.Surjective ΦT := by
    rintro ⟨t, ht⟩
    rcases hΦ_surj t with ⟨w, hw⟩
    exact ⟨⟨w, by change Φ w ∈ T; rw [hw]; exact ht⟩, Subtype.ext hw⟩
  have hΦT_ker_card : Nat.card ΦT.ker = Nat.card Φ.ker := by
    refine Nat.card_congr
      { toFun := fun p => ⟨p.1.1, congrArg Subtype.val p.2⟩
        invFun := fun p => ⟨⟨p.1, by change Φ p.1 ∈ T; rw [p.2]; exact T.one_mem⟩, Subtype.ext p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hcomap_card : Nat.card (T.comap Φ) = Nat.card Φ.ker * Nat.card T := by
    have heq := QuotientGroup.quotientKerEquivOfSurjective ΦT hΦT_surj
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup ΦT.ker
    rw [Nat.card_congr heq.toEquiv, hΦT_ker_card] at hlag
    linarith
  have hRV_eq : Nat.card M.R_V * (2 * Nat.card (Abelianization td.G)) =
      Nat.factorial (Nat.card Q.Vertex) * (Nat.card td.G) ^ (Nat.card Q.Vertex) * Nat.card T := by
    rw [hcard_R_V, hcomap_card]
    calc (Nat.card Φ.ker * Nat.card T) * (2 * Nat.card (Abelianization td.G))
        = (Nat.card Φ.ker * (2 * Nat.card (Abelianization td.G))) * Nat.card T := by ring
      _ = Nat.factorial (Nat.card Q.Vertex) * (Nat.card td.G) ^ (Nat.card Q.Vertex) * Nat.card T := by
          rw [hker_mul]
  exact ⟨⟨Nat.card Φ.ker, by linarith⟩, ⟨Nat.card M.R_V, by linarith⟩, hRV_eq⟩

/-- Exact total group order formula and divisibility for `f ≥ 4` (Theorem A). -/
theorem card_rubikGroup_formula (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q) :
    let T := faceClassParitySubgroup Q td.hEdge
    (4 * (Nat.card (Abelianization td.G)) ^ 2) ∣
      (Nat.factorial (Nat.card Q.Vertex) * Nat.factorial (Nat.card Q.Edge) *
        (Nat.card td.G) ^ (Nat.card Q.Vertex + Nat.card Q.Edge)) ∧
    Nat.card M.rubikGroup * (4 * (Nat.card (Abelianization td.G)) ^ 2) =
      2 ^ (Nat.card Q.Edge - 1) * 3 ^ (Nat.card Q.Vertex - 1) *
        Nat.factorial (Nat.card Q.Vertex) * Nat.factorial (Nat.card Q.Edge) *
        (Nat.card td.G) ^ (Nat.card Q.Vertex + Nat.card Q.Edge) * Nat.card T := by
  intro T
  have hE6 : 6 ≤ Fintype.card Q.Edge := by
    have := Q.three_mul_vertex_eq_two_mul_edge; rw [← Nat.card_eq_fintype_card]; omega
  let : Nonempty Q.Vertex := Q.nonempty_vertex
  let : Nonempty Q.Edge := Q.nonempty_edge
  have hH1 : Nat.card M.H₁ = 2 ^ (Nat.card Q.Edge - 1) := by
    rw [Nat.card_congr (td.equivH1 h4 hf4 hP).toEquiv, card_ZeroSum, Nat.card_eq_fintype_card]
  have hH3 : Nat.card M.H₃ = 3 ^ (Nat.card Q.Vertex - 1) := by
    rw [Nat.card_congr (td.equivH3 h4 hf4 hP).toEquiv, card_ZeroSum, Nat.card_eq_fintype_card]
  have hH2_mul : Nat.card M.H₂ * (2 * Nat.card (Abelianization td.G)) =
      Nat.factorial (Nat.card Q.Edge) * (Nat.card td.G) ^ (Nat.card Q.Edge) := by
    have heqS : (AbelianizationZeroSum Q.Edge td.G ⋊[permAct Q.Edge td.G] alternatingGroup Q.Edge) ≃
        AbelianizationZeroSum Q.Edge td.G × alternatingGroup Q.Edge :=
      { toFun := fun p => (p.left, p.right)
        invFun := fun q => SemidirectProduct.mk q.1 q.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcardH2 : Nat.card M.H₂ =
        Nat.card (AbelianizationZeroSum Q.Edge td.G) * Nat.card (alternatingGroup Q.Edge) := by
      rw [Nat.card_congr (td.equivH2 h4 hf4 hP).toEquiv, Nat.card_congr heqS, Nat.card_prod]
    have hAb := card_AbelianizationZeroSum Q.Edge td.G
    have hAlt := card_alternatingGroup_mul_two (α := Q.Edge) (by omega)
    rw [hcardH2, Nat.card_eq_fintype_card (α := Q.Edge)]
    calc (Nat.card (AbelianizationZeroSum Q.Edge td.G) * Nat.card (alternatingGroup Q.Edge)) *
          (2 * Nat.card (Abelianization td.G))
        = (Nat.card (alternatingGroup Q.Edge) * 2) *
          (Nat.card (AbelianizationZeroSum Q.Edge td.G) * Nat.card (Abelianization td.G)) := by ring
      _ = Nat.factorial (Fintype.card Q.Edge) * (Nat.card td.G) ^ Fintype.card Q.Edge := by
          rw [hAlt, hAb]
  rcases td.card_R_V_formula h4 hf4 hP with ⟨⟨qV, hqV⟩, _, hRV⟩
  constructor
  · refine ⟨qV * Nat.card M.H₂, ?_⟩
    calc Nat.factorial (Nat.card Q.Vertex) * Nat.factorial (Nat.card Q.Edge) *
          (Nat.card td.G) ^ (Nat.card Q.Vertex + Nat.card Q.Edge)
        = (Nat.factorial (Nat.card Q.Vertex) * (Nat.card td.G) ^ (Nat.card Q.Vertex)) *
          (Nat.factorial (Nat.card Q.Edge) * (Nat.card td.G) ^ (Nat.card Q.Edge)) := by
            rw [pow_add]; ring
      _ = (2 * Nat.card (Abelianization td.G) * qV) *
          (Nat.card M.H₂ * (2 * Nat.card (Abelianization td.G))) := by rw [hqV, hH2_mul]
      _ = 4 * (Nat.card (Abelianization td.G)) ^ 2 * (qV * Nat.card M.H₂) := by ring
  · rw [M.card_rubikGroup_eq_prod]
    calc (Nat.card M.H₁ * Nat.card M.H₂ * Nat.card M.H₃ * Nat.card M.R_V) *
          (4 * (Nat.card (Abelianization td.G)) ^ 2)
        = Nat.card M.H₁ * Nat.card M.H₃ *
          (Nat.card M.H₂ * (2 * Nat.card (Abelianization td.G))) *
          (Nat.card M.R_V * (2 * Nat.card (Abelianization td.G))) := by ring
      _ = 2 ^ (Nat.card Q.Edge - 1) * 3 ^ (Nat.card Q.Vertex - 1) *
          (Nat.factorial (Nat.card Q.Edge) * (Nat.card td.G) ^ (Nat.card Q.Edge)) *
          (Nat.factorial (Nat.card Q.Vertex) * (Nat.card td.G) ^ (Nat.card Q.Vertex) * Nat.card T) := by
          rw [hH1, hH3, hH2_mul, hRV]
      _ = 2 ^ (Nat.card Q.Edge - 1) * 3 ^ (Nat.card Q.Vertex - 1) *
          Nat.factorial (Nat.card Q.Vertex) * Nat.factorial (Nat.card Q.Edge) *
          (Nat.card td.G) ^ (Nat.card Q.Vertex + Nat.card Q.Edge) * Nat.card T := by
          rw [pow_add]; ring

end CoveringTransportData

/-! ## Section 6: Final Assembly of Theorem A (`f ≥ 4`) -/

/-- Theorem A (Four or more faces, parameterized only by atomic `JonesCycleTheorem`):
exact classification of the Rubik group, kernels `H₁, H₂, H₃`, and orders `|R_V|, |R|`. -/
theorem theorem_A_four_or_more_faces_proved (hJones : JonesCycleTheorem)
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
          (Nat.card G) ^ (Nat.card Q.Vertex + Nat.card Q.Edge) * Nat.card T := by
  rcases exists_minimal_quotient M hf with ⟨nDarts, d, Q, π, hcov, h4, hmin⟩
  have hfQ : 4 ≤ Nat.card Q.Face := by rw [hcov.2.2.2.2]; exact hf
  rcases exists_covering_transport M Q π d hcov with ⟨td⟩
  have hP := td.basePos_range_eq_baseJointGroup hJones hfQ hmin
  rcases td.card_R_V_formula h4 hfQ hP with ⟨_, hRV_div, hRV_eq⟩
  rcases td.card_rubikGroup_formula h4 hfQ hP with ⟨hR_div, hR_eq⟩
  exact ⟨nDarts, d, Q, π, td.eC, td.eS, td.hEdge, td.T_sub,
    td.hcov, hmin, td.compat, td.sheet_rel, td.tree_conn, td.tree_card, td.tree_triv,
    h4, td.card_V, td.card_E,
    td.mem_rubikGroup_iff h4 hfQ hP,
    ⟨td.equivH1 h4 hfQ hP⟩,
    ⟨td.equivH2 h4 hfQ hP⟩,
    ⟨td.equivH3 h4 hfQ hP⟩,
    hRV_div, hRV_eq, hR_div, hR_eq⟩

end RubikCubicMaps
