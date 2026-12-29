/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RubikCubicMaps.Basic
public import Mathlib.Data.Fintype.Perm

/-! # Minimal Base Quotient and Primitivity of Base Position Actions (§§1–2) -/

@[expose] public section

namespace RubikCubicMaps

open Classical
open scoped Pointwise

/-! ## §1. Covering Maps, Minimal Base Quotient, and Quotient Construction -/

/-- Transport an oriented cubic map along a dart bijection `e : D ≃ D'`. -/
noncomputable def OrientedCubicMap.transportEquiv {D D' : Type}
    [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    (M : OrientedCubicMap D) (e : D ≃ D') : OrientedCubicMap D' where
  rev := e.permCongr M.rev
  faceNext := e.permCongr M.faceNext
  nonempty := M.nonempty.map e
  rev_sq := by
    rw [← Equiv.permCongr_mul, M.rev_sq]
    exact (permCongrMulEquiv e).map_one
  rev_ne d' h := by
    obtain ⟨d, rfl⟩ := e.surjective d'
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at h
    exact M.rev_ne d (e.injective h)
  faceNext_ne d' h := by
    obtain ⟨d, rfl⟩ := e.surjective d'
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at h
    exact M.faceNext_ne d (e.injective h)
  rot_cube := by
    rw [← Equiv.permCongr_mul]
    change (permCongrMulEquiv e (M.faceNext * M.rev)) ^ 3 = 1
    rw [← map_pow, M.rot_cube, map_one]
  rot_ne d' h := by
    obtain ⟨d, rfl⟩ := e.surjective d'
    rw [← Equiv.permCongr_mul, Equiv.permCongr_apply, Equiv.symm_apply_apply] at h
    exact M.rot_ne d (e.injective h)
  connected d₁' d₂' := by
    obtain ⟨d₁, rfl⟩ := e.surjective d₁'
    obtain ⟨d₂, rfl⟩ := e.surjective d₂'
    rcases M.connected d₁ d₂ with ⟨g, hg, rfl⟩
    refine ⟨e.permCongr g, ?_, by simp [Equiv.permCongr_apply]⟩
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact Subgroup.subset_closure (Set.mem_insert _ _)
      · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    | one =>
      change permCongrMulEquiv e 1 ∈ _
      rw [map_one]
      exact Subgroup.one_mem _
    | mul x y _ _ ihx ihy =>
      rw [Equiv.permCongr_mul]
      exact Subgroup.mul_mem _ ihx ihy
    | inv x _ ihx =>
      change permCongrMulEquiv e x⁻¹ ∈ _
      rw [map_inv]
      exact Subgroup.inv_mem _ ihx
  distinct_vertex_face d₁' d₂' hrot hface := by
    obtain ⟨d₁, rfl⟩ := e.surjective d₁'
    obtain ⟨d₂, rfl⟩ := e.surjective d₂'
    apply congrArg e
    apply M.distinct_vertex_face d₁ d₂
    · rcases hrot with ⟨i, hi⟩
      refine ⟨i, e.injective ?_⟩
      rw [← Equiv.permCongr_mul] at hi
      change (permCongrMulEquiv e (M.faceNext * M.rev) ^ (i : ℕ)) (e d₁) = e d₂ at hi
      rw [← map_pow] at hi
      simpa [permCongrMulEquiv, Equiv.permCongr_apply] using hi
    · rcases hface with ⟨k, hk⟩
      refine ⟨k, e.injective ?_⟩
      change (permCongrMulEquiv e M.faceNext ^ k) (e d₁) = e d₂ at hk
      rw [← map_zpow] at hk
      simpa [permCongrMulEquiv, Equiv.permCongr_apply] using hk
  distinct_edge_face d' k h := by
    obtain ⟨d, rfl⟩ := e.surjective d'
    apply M.distinct_edge_face d k
    apply e.injective
    change (permCongrMulEquiv e M.faceNext ^ k) (e d) = e.permCongr M.rev (e d) at h
    rw [← map_zpow] at h
    simpa [permCongrMulEquiv, Equiv.permCongr_apply] using h

lemma OrientedCubicMap.isMapIso_transportEquiv {D D' : Type}
    [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    (M : OrientedCubicMap D) (e : D ≃ D') :
    IsMapIso M (M.transportEquiv e) e :=
  ⟨fun d => by simp [transportEquiv, Equiv.permCongr_apply],
   fun d => by simp [transportEquiv, Equiv.permCongr_apply]⟩

lemma IsMapCovering.of_isMapIso {D DQ : Type}
    [Fintype D] [DecidableEq D] [Fintype DQ] [DecidableEq DQ]
    {M : OrientedCubicMap D} {Q : OrientedCubicMap DQ} {e : D ≃ DQ}
    (h : IsMapIso M Q e) : IsMapCovering M Q e 1 := by
  refine ⟨Nat.one_pos, h.1, h.2, ?_, (Nat.card_congr h.faceEquiv).symm⟩
  intro y
  have hfilt : (Finset.univ.filter fun x : D => e x = y) = {e.symm y} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hx => by rw [← hx, Equiv.symm_apply_apply], fun hx => by rw [hx, Equiv.apply_symm_apply]⟩
  rw [hfilt, Finset.card_singleton]

lemma IsMapCovering.comp {D₁ D₂ D₃ : Type}
    [Fintype D₁] [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂] [Fintype D₃] [DecidableEq D₃]
    {M₁ : OrientedCubicMap D₁} {M₂ : OrientedCubicMap D₂} {M₃ : OrientedCubicMap D₃}
    {π₁ : D₁ → D₂} {π₂ : D₂ → D₃} {d₁ d₂ : ℕ}
    (h₁ : IsMapCovering M₁ M₂ π₁ d₁) (h₂ : IsMapCovering M₂ M₃ π₂ d₂) :
    IsMapCovering M₁ M₃ (π₂ ∘ π₁) (d₁ * d₂) := by
  rcases h₁ with ⟨hd1, hrev1, hfn1, hfib1, hface1⟩
  rcases h₂ with ⟨hd2, hrev2, hfn2, hfib2, hface2⟩
  refine ⟨Nat.mul_pos hd1 hd2, fun x => by simp only [Function.comp_apply, hrev1, hrev2],
    fun x => by simp only [Function.comp_apply, hfn1, hfn2], ?_,
    hface2.trans hface1⟩
  intro z
  have hpart := Finset.card_eq_sum_card_fiberwise (f := π₁)
    (s := Finset.univ.filter fun x : D₁ => π₂ (π₁ x) = z)
    (t := Finset.univ.filter fun y : D₂ => π₂ y = z)
    (fun x hx => by simpa using hx)
  change (Finset.univ.filter fun x : D₁ => π₂ (π₁ x) = z).card = d₁ * d₂
  rw [hpart]
  have hsum : ∑ y ∈ Finset.univ.filter (fun y : D₂ => π₂ y = z),
      ((Finset.univ.filter fun x : D₁ => π₂ (π₁ x) = z).filter fun x => π₁ x = y).card =
      ∑ y ∈ Finset.univ.filter (fun y : D₂ => π₂ y = z), d₁ := by
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have heq : ((Finset.univ.filter fun x : D₁ => π₂ (π₁ x) = z).filter fun x => π₁ x = y) =
        Finset.univ.filter fun x : D₁ => π₁ x = y := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h, hy], h⟩⟩
    rw [heq, hfib1 y]
  rw [hsum, Finset.sum_const, smul_eq_mul, hfib2 z, mul_comm]

private lemma card_darts_q {D DQ : Type}
    [Fintype D] [DecidableEq D] [Fintype DQ] [DecidableEq DQ]
    {M : OrientedCubicMap D} {Q : OrientedCubicMap DQ} {π : D → DQ} {d : ℕ}
    (h : IsMapCovering M Q π d) : Nat.card D = d * Nat.card DQ := by
  rcases h with ⟨_, _, _, hfib, _⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hpart := Finset.card_eq_sum_card_fiberwise (f := π) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ] at hpart
  rw [hpart]
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Existence of a minimal face-preserving base quotient `Q` for any oriented cubic map `M`
with at least four faces. -/
theorem exists_minimal_quotient {D : Type} [Fintype D] [DecidableEq D]
    (M : OrientedCubicMap D) (hf : 4 ≤ Nat.card M.Face) :
    ∃ (nDarts d : ℕ) (Q : OrientedCubicMap (Fin nDarts)) (π : D → Fin nDarts),
      IsMapCovering M Q π d ∧
      4 ≤ Nat.card Q.Vertex ∧
      (∀ (n' d' : ℕ) (Q' : OrientedCubicMap (Fin n')) (π' : Fin nDarts → Fin n'),
        IsMapCovering Q Q' π' d' → d' = 1) := by
  let P : ℕ → Prop := fun n =>
    ∃ (d : ℕ) (Q : OrientedCubicMap (Fin n)) (π : D → Fin n), IsMapCovering M Q π d
  have hex : ∃ n, P n := by
    let e := Fintype.equivFin D
    exact ⟨Fintype.card D, 1, M.transportEquiv e, e,
      IsMapCovering.of_isMapIso (M.isMapIso_transportEquiv e)⟩
  let nDarts := Nat.find hex
  rcases Nat.find_spec hex with ⟨d, Q, π, hcov⟩
  have hQface : 4 ≤ Nat.card Q.Face := by
    rw [hcov.2.2.2.2]
    exact hf
  refine ⟨nDarts, d, Q, π, hcov, Q.four_le_card_vertex_of_four_le_face hQface, ?_⟩
  intro n' d' Q' π' hcov'
  have hP' : P n' := ⟨d * d', Q', π' ∘ π, hcov.comp hcov'⟩
  have hle : nDarts ≤ n' := Nat.find_min' hex hP'
  have hdarts : nDarts = d' * n' := by
    have hc := card_darts_q hcov'
    simpa [Nat.card_eq_fintype_card] using hc
  have hn'pos : 0 < n' := by
    rcases Q'.nonempty with ⟨x⟩
    exact Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 x)
  have hd'pos : 0 < d' := hcov'.1
  nlinarith

/-! ## Base Position Groups on a Quotient Map -/

/-- Vertex position group `⟨s_F : F ∈ Face(Q)⟩ ≤ Sym(V_Q)`. -/
noncomputable def vertexMoveGroup {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) : Subgroup (Equiv.Perm Q.Vertex) :=
  Subgroup.closure (Set.range Q.turnVertex)

/-- Edge position group `⟨t_F : F ∈ Face(Q)⟩ ≤ Sym(E_Q)`. -/
noncomputable def edgeMoveGroup {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) : Subgroup (Equiv.Perm Q.Edge) :=
  Subgroup.closure (Set.range Q.turnEdge)

/-- Joint position group `⟨(s_F, t_F) : F ∈ Face(Q)⟩ ≤ Sym(V_Q) × Sym(E_Q)`. -/
noncomputable def jointMoveGroup {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) : Subgroup (Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge) :=
  Subgroup.closure (Set.range fun F : Q.Face => (Q.turnVertex F, Q.turnEdge F))

/-! ## Quotient Construction from a Compatible Dart Equivalence Relation -/

lemma perm_inv_preserves_setoid {α : Type*} [Finite α] (r : Setoid α) (p : Equiv.Perm α)
    (hp : ∀ x y, r x y → r (p x) (p y)) :
    ∀ x y, r x y → r (p.symm x) (p.symm y) := by
  have hpow : ∀ n : ℕ, ∀ x y, r x y → r ((p ^ n) x) ((p ^ n) y) := by
    intro n
    induction n with
    | zero => intro x y h; simpa using h
    | succ m ih =>
      intro x y h
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact hp _ _ (ih x y h)
  have hfin : IsOfFinOrder p := isOfFinOrder_of_finite p
  have hpos : 0 < orderOf p := hfin.orderOf_pos
  have hinv : p.symm = p ^ (orderOf p - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
  intro x y h
  rw [hinv]
  exact hpow (orderOf p - 1) x y h

/-- Quotient a map `Q` by a compatible dart equivalence relation `rD` of constant class size `d'`,
producing a face-preserving degree-`d'` covering onto a map on `Fin n'` whose fibres are exactly
the classes of `rD`. -/
lemma exists_covering_of_dart_setoid_fibers {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) (rD : Setoid DQ) (d' : ℕ)
    (hd' : 0 < d')
    (hface : ∀ d₁ d₂, rD d₁ d₂ → Q.faceOf d₁ = Q.faceOf d₂)
    (hrev : ∀ d₁ d₂, rD d₁ d₂ → rD (Q.rev d₁) (Q.rev d₂))
    (hfn : ∀ d₁ d₂, rD d₁ d₂ → rD (Q.faceNext d₁) (Q.faceNext d₂))
    (hfn_ne : ∀ d, ¬ rD (Q.faceNext d) d)
    (hcard : ∀ d₀ : DQ, (Finset.univ.filter fun d : DQ => rD d d₀).card = d') :
    ∃ (n' : ℕ) (Q' : OrientedCubicMap (Fin n')) (π' : DQ → Fin n'),
      IsMapCovering Q Q' π' d' ∧ ∀ d₁ d₂, π' d₁ = π' d₂ ↔ rD d₁ d₂ := by
  let D' := Quotient rD
  let : Fintype D' := Fintype.ofFinite D'
  let π : DQ → D' := Quotient.mk rD
  have hfn_inv : ∀ d₁ d₂, rD d₁ d₂ → rD (Q.faceNext.symm d₁) (Q.faceNext.symm d₂) :=
    perm_inv_preserves_setoid rD Q.faceNext hfn
  let rev' : Equiv.Perm D' :=
    { toFun := Quotient.map' Q.rev hrev
      invFun := Quotient.map' Q.rev hrev
      left_inv := fun q => Quotient.inductionOn' q fun d => by
        change π (Q.rev (Q.rev d)) = π d; rw [Q.rev_apply_rev]
      right_inv := fun q => Quotient.inductionOn' q fun d => by
        change π (Q.rev (Q.rev d)) = π d; rw [Q.rev_apply_rev] }
  let faceNext' : Equiv.Perm D' :=
    { toFun := Quotient.map' Q.faceNext hfn
      invFun := Quotient.map' Q.faceNext.symm hfn_inv
      left_inv := fun q => Quotient.inductionOn' q fun d => by
        change π (Q.faceNext.symm (Q.faceNext d)) = π d; simp
      right_inv := fun q => Quotient.inductionOn' q fun d => by
        change π (Q.faceNext (Q.faceNext.symm d)) = π d; simp }
  have hπ_rev : ∀ d, π (Q.rev d) = rev' (π d) := fun _ => rfl
  have hπ_fn : ∀ d, π (Q.faceNext d) = faceNext' (π d) := fun _ => rfl
  have hπ_rot : ∀ d, π (Q.rot d) = (faceNext' * rev') (π d) := fun _ => rfl
  have hπ_rot_pow : ∀ (n : ℕ) (d : DQ), π ((Q.rot ^ n) d) = ((faceNext' * rev') ^ n) (π d) := by
    intro n
    induction n with
    | zero => intro d; rfl
    | succ m ih =>
      intro d
      rw [pow_succ', Equiv.Perm.mul_apply, hπ_rot, ih, pow_succ', Equiv.Perm.mul_apply]; rfl
  have hπ_fn_zpow : ∀ (k : ℤ) (d : DQ), π ((Q.faceNext ^ k) d) = (faceNext' ^ k) (π d) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro d; rfl
    | succ m ih =>
      intro d
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hπ_fn, ih, zpow_add, zpow_one]; rfl
    | pred m ih =>
      intro d
      apply faceNext'.injective
      have h1 : Q.faceNext ((Q.faceNext ^ (-(m : ℤ) - 1)) d) = (Q.faceNext ^ (-(m : ℤ))) d := by
        calc Q.faceNext ((Q.faceNext ^ (-(m : ℤ) - 1)) d)
            = (Q.faceNext ^ (1 + (-(m : ℤ) - 1))) d := by rw [zpow_add, zpow_one]; rfl
          _ = (Q.faceNext ^ (-(m : ℤ))) d := by ring_nf
      have h2 : faceNext' ((faceNext' ^ (-(m : ℤ) - 1)) (π d)) = (faceNext' ^ (-(m : ℤ))) (π d) := by
        calc faceNext' ((faceNext' ^ (-(m : ℤ) - 1)) (π d))
            = (faceNext' ^ (1 + (-(m : ℤ) - 1))) (π d) := by rw [zpow_add, zpow_one]; rfl
          _ = (faceNext' ^ (-(m : ℤ))) (π d) := by ring_nf
      rw [← hπ_fn, h1, ih, h2]
  let Q₀ : OrientedCubicMap D' :=
    { rev := rev'
      faceNext := faceNext'
      nonempty := Q.nonempty.map π
      rev_sq := Equiv.Perm.ext fun q => Quotient.inductionOn' q fun d => by
        change π (Q.rev (Q.rev d)) = π d; rw [Q.rev_apply_rev]
      rev_ne := fun q => Quotient.inductionOn' q fun d h => by
        have hr : rD (Q.rev d) d := Quotient.exact h
        exact Q.distinct_edge_face' d (hface _ _ hr)
      faceNext_ne := fun q => Quotient.inductionOn' q fun d h => hfn_ne d (Quotient.exact h)
      rot_cube := Equiv.Perm.ext fun q => Quotient.inductionOn' q fun d => by
        rw [← hπ_rot_pow 3 d]
        change π ((Q.rot ^ 3) d) = π d
        rw [Q.rot_eq, Q.rot_cube]; rfl
      rot_ne := fun q => Quotient.inductionOn' q fun d h => by
        have hr : rD (Q.rot d) d := Quotient.exact h
        have hfeq := hface _ _ hr
        have hveq : Q.vertexOf (Q.rot d) = Q.vertexOf d := Q.vertexOf_rot d
        exact Q.rot_ne d (Q.distinct_vertex_face' hveq hfeq)
      connected := fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun d₁ d₂ => by
        rcases Q.connected d₁ d₂ with ⟨g, hg, rfl⟩
        have hgen : ∀ g ∈ Subgroup.closure ({Q.rev, Q.faceNext} : Set (Equiv.Perm DQ)),
            ∃ g' ∈ Subgroup.closure ({rev', faceNext'} : Set (Equiv.Perm D')),
              ∀ d, π (g d) = g' (π d) := by
          intro g hg
          induction hg using Subgroup.closure_induction with
          | mem x hx =>
            rcases hx with rfl | rfl
            · exact ⟨rev', Subgroup.subset_closure (Set.mem_insert _ _), hπ_rev⟩
            · exact ⟨faceNext', Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), hπ_fn⟩
          | one => exact ⟨1, Subgroup.one_mem _, fun _ => rfl⟩
          | mul x y _ _ ihx ihy =>
            rcases ihx with ⟨x', hx', hxeq⟩
            rcases ihy with ⟨y', hy', hyeq⟩
            exact ⟨x' * y', Subgroup.mul_mem _ hx' hy', fun d => by simp [hxeq, hyeq]⟩
          | inv x _ ihx =>
            rcases ihx with ⟨x', hx', hxeq⟩
            refine ⟨x'⁻¹, Subgroup.inv_mem _ hx', fun d => ?_⟩
            apply x'.injective
            rw [← hxeq]
            change π (x (x.symm d)) = x' (x'.symm (π d))
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rcases hgen g hg with ⟨g', hg', hgeq⟩
        exact ⟨g', hg', (hgeq d₁).symm⟩
      distinct_vertex_face := fun q₁ q₂ hrot hfc =>
        Quotient.inductionOn₂' q₁ q₂ (fun d₁ d₂ hrot hfc => by
          rcases hrot with ⟨i, hi⟩
          rcases hfc with ⟨k, hk⟩
          rw [← hπ_rot_pow i d₁] at hi
          rw [← hπ_fn_zpow k d₁] at hk
          have hr : rD ((Q.rot ^ (i : ℕ)) d₁) ((Q.faceNext ^ k) d₁) :=
            Quotient.exact (hi.trans hk.symm)
          have hfeq : Q.faceOf ((Q.rot ^ (i : ℕ)) d₁) = Q.faceOf d₁ := by
            rw [hface _ _ hr, Q.faceOf_zpow_faceNext]
          have hveq : Q.vertexOf ((Q.rot ^ (i : ℕ)) d₁) = Q.vertexOf d₁ := by
            clear hi hk hr hfeq
            induction (i : ℕ) with
            | zero => rfl
            | succ m ih =>
              rw [pow_succ', Equiv.Perm.mul_apply, Q.vertexOf_rot, ih]
          have hd_eq : (Q.rot ^ (i : ℕ)) d₁ = d₁ := Q.distinct_vertex_face' hveq hfeq
          rw [← hi, hd_eq]) hrot hfc
      distinct_edge_face := fun q k h =>
        Quotient.inductionOn' q (fun d h => by
          rw [← hπ_fn_zpow k d, ← hπ_rev d] at h
          have hr : rD ((Q.faceNext ^ k) d) (Q.rev d) := Quotient.exact h
          have hfeq := hface _ _ hr
          rw [Q.faceOf_zpow_faceNext] at hfeq
          exact Q.distinct_edge_face' d hfeq.symm) h }
  have hcov₀ : IsMapCovering Q Q₀ π d' := by
    refine ⟨hd', hπ_rev, hπ_fn, ?_, ?_⟩
    · intro q
      refine Quotient.inductionOn' q fun d₀ => ?_
      have hset : (Finset.univ.filter fun d : DQ => π d = π d₀) =
          Finset.univ.filter fun d : DQ => rD d d₀ := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Quotient.exact, Quotient.sound⟩
      rw [hset, hcard d₀]
    · have hbij : Q.Face ≃ Q₀.Face :=
        { toFun := Quotient.map' π fun d₁ d₂ hrel => by
            have hf : Q.faceOf d₁ = Q.faceOf d₂ := Quotient.sound hrel
            rw [Q.faceOf_eq_iff] at hf
            refine Quotient.exact ?_
            change Q₀.faceOf (π d₁) = Q₀.faceOf (π d₂)
            rw [Q₀.faceOf_eq_iff]
            rcases hf with ⟨k, rfl⟩
            exact ⟨k, (hπ_fn_zpow k d₁).symm⟩
          invFun := Quotient.lift (Quotient.lift Q.faceOf hface) fun q₁ q₂ hrel => by
            have hf : Q₀.faceOf q₁ = Q₀.faceOf q₂ := Quotient.sound hrel
            rw [Q₀.faceOf_eq_iff] at hf
            refine Quotient.inductionOn₂' q₁ q₂ (fun d₁ d₂ hf => ?_) hf
            rcases hf with ⟨k, hk⟩
            change (faceNext' ^ k) (π d₁) = π d₂ at hk
            rw [← hπ_fn_zpow k d₁] at hk
            have hr : rD ((Q.faceNext ^ k) d₁) d₂ := Quotient.exact hk
            have hfeq := hface _ _ hr
            rw [Q.faceOf_zpow_faceNext] at hfeq
            exact hfeq
          left_inv := fun F => Quotient.inductionOn' F fun d => rfl
          right_inv := fun F => Quotient.inductionOn' F fun q =>
            Quotient.inductionOn' q fun d => rfl }
      exact (Nat.card_congr hbij).symm
  let e := Fintype.equivFin D'
  exact ⟨Fintype.card D', Q₀.transportEquiv e, e ∘ π,
    by simpa using hcov₀.comp (IsMapCovering.of_isMapIso (Q₀.isMapIso_transportEquiv e)),
    fun d₁ d₂ => e.injective.eq_iff.trans ⟨Quotient.exact, fun h => Quotient.sound h⟩⟩

/-- The covering of `exists_covering_of_dart_setoid_fibers` without the description of its
fibres, as the primitivity proofs use it. -/
lemma exists_covering_of_dart_setoid {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) (rD : Setoid DQ) (d' : ℕ)
    (hd' : 0 < d')
    (hface : ∀ d₁ d₂, rD d₁ d₂ → Q.faceOf d₁ = Q.faceOf d₂)
    (hrev : ∀ d₁ d₂, rD d₁ d₂ → rD (Q.rev d₁) (Q.rev d₂))
    (hfn : ∀ d₁ d₂, rD d₁ d₂ → rD (Q.faceNext d₁) (Q.faceNext d₂))
    (hfn_ne : ∀ d, ¬ rD (Q.faceNext d) d)
    (hcard : ∀ d₀ : DQ, (Finset.univ.filter fun d : DQ => rD d d₀).card = d') :
    ∃ (n' : ℕ) (Q' : OrientedCubicMap (Fin n')) (π' : DQ → Fin n'),
      IsMapCovering Q Q' π' d' := by
  rcases exists_covering_of_dart_setoid_fibers Q rD d' hd' hface hrev hfn hfn_ne hcard with
    ⟨n', Q', π', hcov, _⟩
  exact ⟨n', Q', π', hcov⟩

/-! ## Transitivity and Cycle-Block Helpers -/

lemma vertexMoveGroup_pretransitive {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) :
    MulAction.IsPretransitive (vertexMoveGroup Q) Q.Vertex := by
  refine ⟨fun v₁ v₂ => ?_⟩
  refine Quotient.inductionOn₂ v₁ v₂ fun d₁ d₂ => ?_
  rcases Q.connected d₁ d₂ with ⟨g, hg, rfl⟩
  have hstep : ∀ g ∈ Subgroup.closure ({Q.rev, Q.faceNext} : Set (Equiv.Perm DQ)),
      ∀ d : DQ, ∃ h : vertexMoveGroup Q, h • Q.vertexOf d = Q.vertexOf (g d) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      intro d
      rcases hx with rfl | rfl
      · refine ⟨⟨Q.turnVertex (Q.faceOf d), Subgroup.subset_closure ⟨Q.faceOf d, rfl⟩⟩, ?_⟩
        change Q.turnVertex (Q.faceOf d) (Q.vertexOf d) = Q.vertexOf (Q.rev d)
        rw [Q.turnVertex_apply_of_faceOf rfl, Q.vertexOf_faceNext_eq_vertexOf_rev]
      · refine ⟨⟨Q.turnVertex (Q.faceOf d), Subgroup.subset_closure ⟨Q.faceOf d, rfl⟩⟩, ?_⟩
        exact Q.turnVertex_apply_of_faceOf rfl
    | one => intro d; exact ⟨1, rfl⟩
    | mul x y _ _ ihx ihy =>
      intro d
      rcases ihy d with ⟨hy, hyeq⟩
      rcases ihx (y d) with ⟨hx, hxeq⟩
      refine ⟨hx * hy, ?_⟩
      rw [mul_smul, hyeq, hxeq]; rfl
    | inv x _ ihx =>
      intro d
      rcases ihx (x⁻¹ d) with ⟨hx, hxeq⟩
      refine ⟨hx⁻¹, ?_⟩
      change hx.1⁻¹ (Q.vertexOf d) = Q.vertexOf (x⁻¹ d)
      apply hx.1.injective
      change hx.1 (hx.1.symm (Q.vertexOf d)) = hx.1 (Q.vertexOf (x⁻¹ d))
      rw [Equiv.apply_symm_apply]
      change Q.vertexOf d = hx • Q.vertexOf (x⁻¹ d)
      simpa using hxeq.symm
  exact hstep g hg d₁

lemma edgeMoveGroup_pretransitive {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) :
    MulAction.IsPretransitive (edgeMoveGroup Q) Q.Edge := by
  refine ⟨fun e₁ e₂ => ?_⟩
  refine Quotient.inductionOn₂ e₁ e₂ fun d₁ d₂ => ?_
  rcases Q.connected d₁ d₂ with ⟨g, hg, rfl⟩
  have hstep : ∀ g ∈ Subgroup.closure ({Q.rev, Q.faceNext} : Set (Equiv.Perm DQ)),
      ∀ d : DQ, ∃ h : edgeMoveGroup Q, h • Q.edgeOf d = Q.edgeOf (g d) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      intro d
      rcases hx with rfl | rfl
      · exact ⟨1, (Q.edgeOf_rev d).symm⟩
      · refine ⟨⟨Q.turnEdge (Q.faceOf d), Subgroup.subset_closure ⟨Q.faceOf d, rfl⟩⟩, ?_⟩
        exact Q.turnEdge_apply_of_faceOf rfl
    | one => intro d; exact ⟨1, rfl⟩
    | mul x y _ _ ihx ihy =>
      intro d
      rcases ihy d with ⟨hy, hyeq⟩
      rcases ihx (y d) with ⟨hx, hxeq⟩
      refine ⟨hx * hy, ?_⟩
      rw [mul_smul, hyeq, hxeq]; rfl
    | inv x _ ihx =>
      intro d
      rcases ihx (x⁻¹ d) with ⟨hx, hxeq⟩
      refine ⟨hx⁻¹, ?_⟩
      change hx.1⁻¹ (Q.edgeOf d) = Q.edgeOf (x⁻¹ d)
      apply hx.1.injective
      change hx.1 (hx.1.symm (Q.edgeOf d)) = hx.1 (Q.edgeOf (x⁻¹ d))
      rw [Equiv.apply_symm_apply]
      change Q.edgeOf d = hx • Q.edgeOf (x⁻¹ d)
      simpa using hxeq.symm
  exact hstep g hg d₁

/-- Equivalence relation induced by a nonempty block `B` of a transitive group action. -/
noncomputable def blockSetoid {α : Type*} {H : Subgroup (Equiv.Perm α)}
    [MulAction.IsPretransitive H α] {B : Set α} (hB : MulAction.IsBlock H B)
    (hne : B.Nonempty) : Setoid α where
  r x y := ∃ g : H, x ∈ g • B ∧ y ∈ g • B
  iseqv :=
    { refl := fun x => by
        rcases hne with ⟨b, hb⟩
        rcases MulAction.exists_smul_eq H b x with ⟨g, rfl⟩
        exact ⟨g, Set.smul_mem_smul_set hb, Set.smul_mem_smul_set hb⟩
      symm := fun ⟨g, hx, hy⟩ => ⟨g, hy, hx⟩
      trans := fun {x y z} ⟨g₁, hx, hy₁⟩ ⟨g₂, hy₂, hz⟩ => by
        have hnot : ¬ Disjoint (g₁ • B) (g₂ • B) :=
          Set.not_disjoint_iff.mpr ⟨y, hy₁, hy₂⟩
        have heq : g₁ • B = g₂ • B := by
          by_contra hne_eq
          exact hnot (hB hne_eq)
        exact ⟨g₁, hx, heq ▸ hz⟩ }

lemma blockSetoid_invariant {α : Type*} {H : Subgroup (Equiv.Perm α)}
    [MulAction.IsPretransitive H α] {B : Set α} (hB : MulAction.IsBlock H B)
    (hne : B.Nonempty) (g : H) {x y : α} (hxy : blockSetoid hB hne x y) :
    blockSetoid hB hne (g • x) (g • y) := by
  rcases hxy with ⟨h, hx, hy⟩
  exact ⟨g * h, by rw [mul_smul]; exact Set.smul_mem_smul_set hx,
    by rw [mul_smul]; exact Set.smul_mem_smul_set hy⟩

lemma blockSetoid_nontrivial {α : Type*} {H : Subgroup (Equiv.Perm α)}
    [MulAction.IsPretransitive H α] {B : Set α} (hB : MulAction.IsBlock H B)
    (hns : B.Nontrivial) :
    ∃ x y, x ≠ y ∧ blockSetoid hB hns.nonempty x y := by
  rcases hns with ⟨x, hx, y, hy, hxy⟩
  exact ⟨x, y, hxy, ⟨1, by simpa using hx, by simpa using hy⟩⟩

lemma blockSetoid_proper {α : Type*} {H : Subgroup (Equiv.Perm α)}
    [MulAction.IsPretransitive H α] {B : Set α} (hB : MulAction.IsBlock H B)
    (hne : B.Nonempty) (hnu : B ≠ Set.univ) :
    ∃ x y, ¬ blockSetoid hB hne x y := by
  rcases hne with ⟨x, hx⟩
  have hex : ∃ y, y ∉ B := by
    by_contra hall
    push Not at hall
    exact hnu (Set.eq_univ_iff_forall.mpr hall)
  rcases hex with ⟨y, hy⟩
  refine ⟨x, y, fun ⟨g, hxg, hyg⟩ => ?_⟩
  have hnot : ¬ Disjoint (g • B) ((1 : H) • B) :=
    Set.not_disjoint_iff.mpr ⟨x, hxg, by simpa using hx⟩
  have heq : g • B = (1 : H) • B := by
    by_contra hne_eq
    exact hnot (hB hne_eq)
  rw [one_smul] at heq
  exact hy (heq ▸ hyg)

lemma blockSetoid_const_card {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Equiv.Perm α)} [MulAction.IsPretransitive H α]
    {B : Set α} (hB : MulAction.IsBlock H B) (hne : B.Nonempty) (x₀ x : α) :
    (Finset.univ.filter fun y : α => blockSetoid hB hne y x).card =
      (Finset.univ.filter fun y : α => blockSetoid hB hne y x₀).card := by
  rcases MulAction.exists_smul_eq H x₀ x with ⟨g, rfl⟩
  refine Finset.card_bij (fun y _ => g⁻¹ • y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have h := blockSetoid_invariant hB hne g⁻¹ hy
    simpa using h
  · intro y₁ _ y₂ _ h
    exact (MulAction.bijective g⁻¹).1 h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨g • y, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact blockSetoid_invariant hB hne g hy

lemma cycle_support_equiv_of_step {α : Type*} [Finite α]
    (r : Setoid α) (c : Equiv.Perm α) (hc : c.IsCycle)
    (hpres : ∀ x y, r x y → r (c x) (c y))
    {x : α} (hmov : c x ≠ x) (hstep : r (c x) x) :
    ∀ y : α, c y ≠ y → r y x := by
  have hpow : ∀ n : ℕ, r ((c ^ n) x) x := by
    intro n
    induction n with
    | zero => exact r.refl x
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact r.trans (hpres _ _ ih) hstep
  intro y hy
  have hsc : c.SameCycle x y := hc.sameCycle hmov hy
  rcases sameCycle_exists_nat_pow hsc with ⟨n, rfl⟩
  exact hpow n

lemma cycle_support_equiv_of_fixed_equiv {α : Type*} [Finite α]
    (r : Setoid α) (c : Equiv.Perm α) (hc : c.IsCycle)
    (hpres : ∀ x y, r x y → r (c x) (c y))
    {x z : α} (hmov : c x ≠ x) (hfix : c z = z) (hxz : r x z) :
    ∀ y : α, c y ≠ y → r y x := by
  have hstep : r (c x) x := by
    have h1 : r (c x) (c z) := hpres x z hxz
    rw [hfix] at h1
    exact r.trans h1 (r.symm hxz)
  exact cycle_support_equiv_of_step r c hc hpres hmov hstep

/-! ## Primitivity of the Vertex and Edge Position Actions on a Minimal Base -/

private lemma faceOf_rot_eq_faceOf_rev {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) (d : DQ) :
    Q.faceOf (Q.rot d) = Q.faceOf (Q.rev d) := by
  change Q.faceOf (Q.faceNext (Q.rev d)) = Q.faceOf (Q.rev d)
  exact Q.faceOf_faceNext' (Q.rev d)

private lemma vertex_on_face_iff {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) (F : Q.Face) (v : Q.Vertex) :
    Q.turnVertex F v ≠ v ↔ ∃ d : DQ, Q.vertexOf d = v ∧ Q.faceOf d = F := by
  refine Quotient.inductionOn v fun d₀ => ?_
  constructor
  · intro hmov
    have hon : Q.faceOf d₀ = F ∨ Q.faceOf (Q.rot.symm d₀) = F ∨ Q.faceOf (Q.rot d₀) = F := by
      by_contra h
      push Not at h
      exact hmov (Q.turnVertex_apply_of_not_on_face h.1 h.2.1 h.2.2)
    rcases hon with h | h | h
    · exact ⟨d₀, rfl, h⟩
    · exact ⟨Q.rot.symm d₀, Q.vertexOf_rot_symm d₀, h⟩
    · exact ⟨Q.rot d₀, Q.vertexOf_rot d₀, h⟩
  · rintro ⟨d, hdv, hdf⟩
    rw [← hdv, Q.turnVertex_apply_of_faceOf hdf, Q.vertexOf_faceNext_eq_vertexOf_rev]
    exact Q.vertexOf_rev_ne d

private lemma edge_on_face_iff {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) (F : Q.Face) (e : Q.Edge) :
    Q.turnEdge F e ≠ e ↔ ∃ d : DQ, Q.edgeOf d = e ∧ Q.faceOf d = F := by
  refine Quotient.inductionOn e fun d₀ => ?_
  constructor
  · intro hmov
    have hon : Q.faceOf d₀ = F ∨ Q.faceOf (Q.rev d₀) = F := by
      by_contra h
      push Not at h
      exact hmov (Q.turnEdge_apply_of_not_on_face h.1 h.2)
    rcases hon with h | h
    · exact ⟨d₀, rfl, h⟩
    · exact ⟨Q.rev d₀, Q.edgeOf_rev d₀, h⟩
  · rintro ⟨d, hde, hdf⟩
    rw [← hde, Q.turnEdge_apply_of_faceOf hdf]
    intro heq
    rw [eq_comm, Q.edgeOf_eq_iff] at heq
    rcases heq with h | h
    · exact Q.faceNext_ne d h
    · exact Q.distinct_edge_face' d (by rw [← h, Q.faceOf_faceNext'])

/-- Vertex primitivity on any minimal base quotient `Q` with at least four faces. -/
theorem quotient_vertex_preprimitive {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) (hf : 4 ≤ Nat.card Q.Face)
    (hmin : ∀ (n' d' : ℕ) (Q' : OrientedCubicMap (Fin n')) (π' : DQ → Fin n'),
      IsMapCovering Q Q' π' d' → d' = 1) :
    MulAction.IsPreprimitive (vertexMoveGroup Q) Q.Vertex := by
  let : MulAction.IsPretransitive (vertexMoveGroup Q) Q.Vertex := vertexMoveGroup_pretransitive Q
  refine ⟨fun {B} hB => ?_⟩
  by_contra hnt
  change ¬ (B.Subsingleton ∨ B = Set.univ) at hnt
  push Not at hnt
  rcases hnt with ⟨hns, hnu⟩
  have hne : B.Nonempty := hns.nonempty
  let rV : Setoid Q.Vertex := blockSetoid hB hne
  have hrV_turn : ∀ (F : Q.Face) {v₁ v₂ : Q.Vertex}, rV v₁ v₂ →
      rV (Q.turnVertex F v₁) (Q.turnVertex F v₂) := fun F {_ _} h =>
    blockSetoid_invariant hB hne ⟨Q.turnVertex F, Subgroup.subset_closure ⟨F, rfl⟩⟩ h
  have hrV_nontriv : ∃ v₁ v₂, v₁ ≠ v₂ ∧ rV v₁ v₂ := blockSetoid_nontrivial hB hns
  have hrV_proper : ∃ v₁ v₂, ¬ rV v₁ v₂ := blockSetoid_proper hB hne hnu
  -- Step 1: No whole face lies in a single vertex block.
  have hno_face : ∀ (F : Q.Face) (v₀ : Q.Vertex),
      ¬ (∀ v : Q.Vertex, Q.turnVertex F v ≠ v → rV v v₀) := by
    intro F₀ v₀ hall
    let A : Set DQ := {d | ∀ d', Q.faceOf d' = Q.faceOf d → rV (Q.vertexOf d') v₀}
    have hA_fn : ∀ d, d ∈ A ↔ Q.faceNext d ∈ A := by
      intro d
      change (∀ d', Q.faceOf d' = Q.faceOf d → rV (Q.vertexOf d') v₀) ↔
        (∀ d', Q.faceOf d' = Q.faceOf (Q.faceNext d) → rV (Q.vertexOf d') v₀)
      rw [Q.faceOf_faceNext']
    have hA_rev_imp : ∀ d, d ∈ A → Q.rev d ∈ A := by
      intro d hd d' hd'
      set F₁ := Q.faceOf (Q.rev d)
      have hv1_on_F0 : Q.vertexOf (Q.rev d) = Q.vertexOf (Q.faceNext d) :=
        (Q.vertexOf_faceNext_eq_vertexOf_rev d).symm
      have hv1_r : rV (Q.vertexOf (Q.rev d)) v₀ := by
        rw [hv1_on_F0]
        exact hd (Q.faceNext d) (Q.faceOf_faceNext' d)
      have hv2_r : rV (Q.vertexOf (Q.faceNext (Q.rev d))) v₀ := by
        have hrot : Q.faceNext (Q.rev d) = Q.rot d := rfl
        rw [hrot, Q.vertexOf_rot]
        exact hd d rfl
      have hstep : rV (Q.turnVertex F₁ (Q.vertexOf (Q.rev d))) (Q.vertexOf (Q.rev d)) := by
        rw [Q.turnVertex_apply_of_faceOf rfl]
        exact rV.trans hv2_r (rV.symm hv1_r)
      have hmov1 : Q.turnVertex F₁ (Q.vertexOf (Q.rev d)) ≠ Q.vertexOf (Q.rev d) :=
        (vertex_on_face_iff Q F₁ _).mpr ⟨Q.rev d, rfl, rfl⟩
      have hmov' : Q.turnVertex F₁ (Q.vertexOf d') ≠ Q.vertexOf d' :=
        (vertex_on_face_iff Q F₁ _).mpr ⟨d', rfl, hd'⟩
      have hcyc := cycle_support_equiv_of_step rV (Q.turnVertex F₁) (Q.turnVertex_isCycle F₁)
        (fun _ _ h => hrV_turn F₁ h) hmov1 hstep (Q.vertexOf d') hmov'
      exact rV.trans hcyc hv1_r
    have hA_rev : ∀ d, d ∈ A ↔ Q.rev d ∈ A :=
      fun d => ⟨hA_rev_imp d, fun h => by simpa [Q.rev_apply_rev] using hA_rev_imp (Q.rev d) h⟩
    have hA_closed : ∀ g ∈ Subgroup.closure ({Q.rev, Q.faceNext} : Set (Equiv.Perm DQ)),
        ∀ d, g d ∈ A ↔ d ∈ A := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        intro d
        rcases hx with rfl | rfl
        · exact (hA_rev d).symm
        · exact (hA_fn d).symm
      | one => intro _; rfl
      | mul x y _ _ ihx ihy => intro d; exact (ihx (y d)).trans (ihy d)
      | inv x _ ihx =>
        intro d
        have h := ihx (x⁻¹ d)
        simpa using h.symm
    obtain ⟨d₀, hd₀⟩ : ∃ d₀ : DQ, Q.faceOf d₀ = F₀ := Quotient.exists_rep F₀
    have hd₀_mem : d₀ ∈ A := by
      intro d' hd'
      exact hall (Q.vertexOf d') ((vertex_on_face_iff Q F₀ _).mpr ⟨d', rfl, hd'.trans hd₀⟩)
    rcases hrV_proper with ⟨v₁, v₂, hne12⟩
    refine hne12 (rV.trans (b := v₀) ?_ (rV.symm ?_))
    · refine Quotient.inductionOn v₁ fun d₁ => ?_
      rcases Q.connected d₀ d₁ with ⟨g, hg, rfl⟩
      exact ((hA_closed g hg d₀).mpr hd₀_mem) (g d₀) rfl
    · refine Quotient.inductionOn v₂ fun d₂ => ?_
      rcases Q.connected d₀ d₂ with ⟨g, hg, rfl⟩
      exact ((hA_closed g hg d₀).mpr hd₀_mem) (g d₀) rfl
  -- Step 2: Equivalent vertices have the exact same incident faces.
  have hsame_face : ∀ {v₁ v₂ : Q.Vertex} (F : Q.Face), rV v₁ v₂ →
      (Q.turnVertex F v₁ ≠ v₁ ↔ Q.turnVertex F v₂ ≠ v₂) := by
    have himp : ∀ {v₁ v₂ : Q.Vertex} (F : Q.Face), rV v₁ v₂ →
        Q.turnVertex F v₁ ≠ v₁ → Q.turnVertex F v₂ ≠ v₂ := by
      intro v₁ v₂ F h12 hmov1 hfix2
      exact hno_face F v₁ (cycle_support_equiv_of_fixed_equiv rV (Q.turnVertex F)
        (Q.turnVertex_isCycle F) (fun _ _ h => hrV_turn F h) hmov1 hfix2 h12)
    intro v₁ v₂ F h12
    exact ⟨himp F h12, himp F (rV.symm h12)⟩
  -- Step 3: Constant cyclic face triples on vertex blocks.
  let GoodVertex (v : Q.Vertex) : Prop :=
    ∀ d₁ d₂ : DQ, Q.vertexOf d₁ = v → rV (Q.vertexOf d₂) v →
      Q.faceOf d₁ = Q.faceOf d₂ → Q.faceOf (Q.rot d₁) = Q.faceOf (Q.rot d₂)
  -- Helper: agreement of cyclic order on one face pair forces agreement on all three faces.
  have hgood_of_one : ∀ {d₀ : DQ},
      (∀ d' : DQ, rV (Q.vertexOf d') (Q.vertexOf d₀) → Q.faceOf d' = Q.faceOf d₀ →
        Q.faceOf (Q.rot d') = Q.faceOf (Q.rot d₀)) →
      GoodVertex (Q.vertexOf d₀) := by
    intro d₀ hone d₁ d₂ hv1 hv2 hfeq
    -- Express `d₁` in terms of `d₀`, and find the dart `d'` at `vertexOf d₂` with face `faceOf d₀`.
    have hex_d' : ∃ d' : DQ, Q.vertexOf d' = Q.vertexOf d₂ ∧ Q.faceOf d' = Q.faceOf d₀ := by
      have hm0 : Q.turnVertex (Q.faceOf d₀) (Q.vertexOf d₀) ≠ Q.vertexOf d₀ :=
        (vertex_on_face_iff Q _ _).mpr ⟨d₀, rfl, rfl⟩
      have hm2 : Q.turnVertex (Q.faceOf d₀) (Q.vertexOf d₂) ≠ Q.vertexOf d₂ :=
        (hsame_face (Q.faceOf d₀) hv2).mpr hm0
      exact (vertex_on_face_iff Q _ _).mp hm2
    rcases hex_d' with ⟨d', hdv', hdf'⟩
    have hrot_eq : Q.faceOf (Q.rot d') = Q.faceOf (Q.rot d₀) :=
      hone d' (by rw [hdv']; exact hv2) hdf'
    have hrot2_eq : Q.faceOf (Q.rot (Q.rot d')) = Q.faceOf (Q.rot (Q.rot d₀)) := by
      have hm0 : Q.turnVertex (Q.faceOf (Q.rot (Q.rot d₀))) (Q.vertexOf d₀) ≠ Q.vertexOf d₀ :=
        (vertex_on_face_iff Q _ _).mpr ⟨Q.rot (Q.rot d₀), by rw [Q.vertexOf_rot, Q.vertexOf_rot], rfl⟩
      have hm2 : Q.turnVertex (Q.faceOf (Q.rot (Q.rot d₀))) (Q.vertexOf d') ≠ Q.vertexOf d' :=
        (hsame_face _ (by rw [hdv']; exact hv2)).mpr hm0
      rcases (vertex_on_face_iff Q _ _).mp hm2 with ⟨x, hxv, hxf⟩
      rw [eq_comm, Q.vertexOf_eq_iff] at hxv
      rcases hxv with rfl | rfl | rfl
      · exfalso
        have h : Q.faceOf d₀ = Q.faceOf (Q.rot (Q.rot d₀)) := hdf'.symm.trans hxf
        exact Q.rot_sq_ne d₀ (Q.distinct_vertex_face' (by rw [Q.vertexOf_rot, Q.vertexOf_rot]) h.symm)
      · exfalso
        have h : Q.faceOf (Q.rot d₀) = Q.faceOf (Q.rot (Q.rot d₀)) := hrot_eq.symm.trans hxf
        have hv : Q.vertexOf (Q.rot d₀) = Q.vertexOf (Q.rot (Q.rot d₀)) := by
          rw [Q.vertexOf_rot, Q.vertexOf_rot, Q.vertexOf_rot]
        exact Q.rot_ne_rot_sq d₀ (Q.distinct_vertex_face' hv h)
      · exact hxf
    rw [eq_comm, Q.vertexOf_eq_iff] at hv1
    rcases hv1 with rfl | rfl | rfl
    · have hd2 : d₂ = d' := Q.distinct_vertex_face' hdv'.symm (hfeq.symm.trans hdf'.symm)
      rw [hd2, hrot_eq]
    · have hd2 : d₂ = Q.rot d' :=
        Q.distinct_vertex_face' (by rw [Q.vertexOf_rot, hdv']) (hfeq.symm.trans hrot_eq.symm)
      rw [hd2, hrot2_eq]
    · have hd2 : d₂ = Q.rot (Q.rot d') :=
        Q.distinct_vertex_face' (by rw [Q.vertexOf_rot, Q.vertexOf_rot, hdv'])
          (hfeq.symm.trans hrot2_eq.symm)
      rw [hd2, Q.rot_apply_rot_apply_rot, Q.rot_apply_rot_apply_rot, hdf']
  -- Existence of an edge connecting vertices with distinct face triples.
  have hex_diff : ∃ d : DQ, ∃ F : Q.Face,
      Q.turnVertex F (Q.vertexOf d) ≠ Q.vertexOf d ∧
      Q.turnVertex F (Q.vertexOf (Q.faceNext d)) = Q.vertexOf (Q.faceNext d) := by
    by_contra hall
    push Not at hall
    rcases Q.nonempty with ⟨d₀⟩
    let S₀ : Finset Q.Face :=
      {Q.faceOf d₀, Q.faceOf (Q.rot d₀), Q.faceOf (Q.rot (Q.rot d₀))}
    have hstep_same : ∀ d : DQ, ∀ F : Q.Face,
        Q.turnVertex F (Q.vertexOf d) ≠ Q.vertexOf d →
        Q.turnVertex F (Q.vertexOf (Q.faceNext d)) ≠ Q.vertexOf (Q.faceNext d) :=
      fun d F hm => hall d F hm
    have hrev_same : ∀ d : DQ, ∀ F : Q.Face,
        Q.turnVertex F (Q.vertexOf d) ≠ Q.vertexOf d ↔
        Q.turnVertex F (Q.vertexOf (Q.rev d)) ≠ Q.vertexOf (Q.rev d) := by
      intro d F
      constructor
      · intro hm
        rw [← Q.vertexOf_faceNext_eq_vertexOf_rev]
        exact hstep_same d F hm
      · intro hm
        have h := hstep_same (Q.rev d) F hm
        have hrot : Q.faceNext (Q.rev d) = Q.rot d := rfl
        rw [hrot, Q.vertexOf_rot] at h
        exact h
    have hfn_same : ∀ d : DQ, ∀ F : Q.Face,
        Q.turnVertex F (Q.vertexOf d) ≠ Q.vertexOf d ↔
        Q.turnVertex F (Q.vertexOf (Q.faceNext d)) ≠ Q.vertexOf (Q.faceNext d) := by
      intro d F
      rw [Q.vertexOf_faceNext_eq_vertexOf_rev]
      exact hrev_same d F
    have hclosed : ∀ g ∈ Subgroup.closure ({Q.rev, Q.faceNext} : Set (Equiv.Perm DQ)),
        ∀ d F, Q.turnVertex F (Q.vertexOf (g d)) ≠ Q.vertexOf (g d) ↔
          Q.turnVertex F (Q.vertexOf d) ≠ Q.vertexOf d := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        intro d F
        rcases hx with rfl | rfl
        · exact (hrev_same d F).symm
        · exact (hfn_same d F).symm
      | one => intro _ _; rfl
      | mul x y _ _ ihx ihy => intro d F; exact (ihx (y d) F).trans (ihy d F)
      | inv x _ ihx =>
        intro d F
        have h := ihx (x⁻¹ d) F
        simpa using h.symm
    have hsub : (Finset.univ : Finset Q.Face) ⊆ S₀ := by
      intro F _
      obtain ⟨d, rfl⟩ := Quotient.exists_rep F
      rcases Q.connected d₀ d with ⟨g, hg, rfl⟩
      change Q.faceOf (g d₀) ∈ S₀
      have hm : Q.turnVertex (Q.faceOf (g d₀)) (Q.vertexOf d₀) ≠ Q.vertexOf d₀ :=
        (hclosed g hg d₀ _).mp ((vertex_on_face_iff Q _ _).mpr ⟨g d₀, rfl, rfl⟩)
      rcases (vertex_on_face_iff Q _ _).mp hm with ⟨x, hxv, hxf⟩
      rw [eq_comm, Q.vertexOf_eq_iff] at hxv
      rcases hxv with hx | hx | hx <;> (rw [hx] at hxf; simp [S₀, ← hxf])
    have hle3 : Nat.card Q.Face ≤ 3 := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      have h1 := Finset.card_le_card hsub
      dsimp only [S₀] at h1
      have h2 := Finset.card_insert_le (Q.faceOf d₀)
        ({Q.faceOf (Q.rot d₀), Q.faceOf (Q.rot (Q.rot d₀))} : Finset Q.Face)
      have h3 := Finset.card_insert_le (Q.faceOf (Q.rot d₀))
        ({Q.faceOf (Q.rot (Q.rot d₀))} : Finset Q.Face)
      have h4 : ({Q.faceOf (Q.rot (Q.rot d₀))} : Finset Q.Face).card = 1 := Finset.card_singleton _
      omega
    omega
  -- Lemma 3.1: `GoodVertex` holds at the tail of that edge.
  have hex_good : ∃ d₀ : DQ, GoodVertex (Q.vertexOf d₀) := by
    rcases hex_diff with ⟨d, K, hK_on, hK_off⟩
    -- Identify `K` as the third face `Q.faceOf (Q.rot (Q.rot d))`.
    have hK_eq : K = Q.faceOf (Q.rot (Q.rot d)) := by
      rcases (vertex_on_face_iff Q K _).mp hK_on with ⟨x, hxv, hxf⟩
      rw [eq_comm, Q.vertexOf_eq_iff] at hxv
      rcases hxv with hx | hx | hx
      · exfalso
        rw [hx] at hxf
        have hm := (vertex_on_face_iff Q K _).mpr
          ⟨Q.faceNext d, rfl, (Q.faceOf_faceNext' d).trans hxf⟩
        exact hm hK_off
      · exfalso
        rw [hx] at hxf
        have hm := (vertex_on_face_iff Q K _).mpr
          ⟨Q.rev d, (Q.vertexOf_faceNext_eq_vertexOf_rev d).symm,
            (faceOf_rot_eq_faceOf_rev Q d).symm.trans hxf⟩
        exact hm hK_off
      · rw [hx] at hxf; exact hxf.symm
    refine ⟨d, hgood_of_one fun d' hv' hf' => ?_⟩
    -- `Q.faceOf (Q.rot d')` is incident to `vertexOf d'` (hence `vertexOf d`) AND to `vertexOf (faceNext d')` (hence `vertexOf (faceNext d)`).
    have hw_rel : rV (Q.vertexOf (Q.faceNext d')) (Q.vertexOf (Q.faceNext d)) := by
      have h1 : Q.vertexOf (Q.faceNext d') = Q.turnVertex (Q.faceOf d) (Q.vertexOf d') :=
        (Q.turnVertex_apply_of_faceOf hf').symm
      have h2 : Q.vertexOf (Q.faceNext d) = Q.turnVertex (Q.faceOf d) (Q.vertexOf d) :=
        (Q.turnVertex_apply_of_faceOf rfl).symm
      rw [h1, h2]
      exact hrV_turn (Q.faceOf d) hv'
    have hrot_on_v : Q.turnVertex (Q.faceOf (Q.rot d')) (Q.vertexOf d) ≠ Q.vertexOf d :=
      (hsame_face _ hv').mp ((vertex_on_face_iff Q _ _).mpr ⟨Q.rot d', Q.vertexOf_rot d', rfl⟩)
    rcases (vertex_on_face_iff Q _ _).mp hrot_on_v with ⟨x, hxv, hxf⟩
    rw [eq_comm, Q.vertexOf_eq_iff] at hxv
    rcases hxv with rfl | rfl | rfl
    · exfalso
      have h := hxf.symm.trans hf'.symm
      exact Q.rot_ne d' (Q.distinct_vertex_face' (Q.vertexOf_rot d') h)
    · exact hxf.symm
    · exfalso
      -- `Q.faceOf (Q.rot d') = K`, contradicting `hK_off` via `hw_rel`.
      have hrot_on_w' : Q.turnVertex (Q.faceOf (Q.rot d')) (Q.vertexOf (Q.faceNext d')) ≠
          Q.vertexOf (Q.faceNext d') :=
        (vertex_on_face_iff Q _ _).mpr
          ⟨Q.rev d', (Q.vertexOf_faceNext_eq_vertexOf_rev d').symm, (faceOf_rot_eq_faceOf_rev Q d').symm⟩
      have hrot_on_w : Q.turnVertex (Q.faceOf (Q.rot d')) (Q.vertexOf (Q.faceNext d)) ≠
          Q.vertexOf (Q.faceNext d) := (hsame_face _ hw_rel).mp hrot_on_w'
      rw [← hxf, ← hK_eq] at hrot_on_w
      exact hrot_on_w hK_off
  -- Lemma 3.2: Propagation of `GoodVertex` across every edge.
  have hgood_rev : ∀ d : DQ, GoodVertex (Q.vertexOf d) → GoodVertex (Q.vertexOf (Q.rev d)) := by
    intro d hgd
    refine hgood_of_one (d₀ := Q.rev d) fun d₂ hv₂ hf₂ => ?_
    -- `Q.rot (Q.rev d) = Q.faceNext d` has face `Q.faceOf d`.
    set F := Q.faceOf d
    -- Look at `w' := Q.vertexOf d₂ ≈ Q.vertexOf (Q.rev d) = Q.turnVertex F (Q.vertexOf d)`.
    have hF_on_w : Q.turnVertex F (Q.vertexOf (Q.rev d)) ≠ Q.vertexOf (Q.rev d) :=
      (vertex_on_face_iff Q F _).mpr ⟨Q.faceNext d, Q.vertexOf_faceNext_eq_vertexOf_rev d, Q.faceOf_faceNext' d⟩
    have hF_on_w' : Q.turnVertex F (Q.vertexOf d₂) ≠ Q.vertexOf d₂ := (hsame_face F hv₂).mpr hF_on_w
    rcases (vertex_on_face_iff Q F _).mp hF_on_w' with ⟨y, hyv, hyf⟩
    -- Let `d' := Q.faceNext.symm y`; then `Q.faceOf d' = F` and `Q.vertexOf (Q.faceNext d') = Q.vertexOf d₂`.
    let d' := Q.faceNext.symm y
    have hdf' : Q.faceOf d' = F := by
      dsimp [d']; rw [Q.faceOf_faceNext_symm', hyf]
    have hturn_d' : Q.turnVertex F (Q.vertexOf d') = Q.vertexOf d₂ := by
      rw [Q.turnVertex_apply_of_faceOf hdf']
      dsimp [d']; simpa using hyv
    have hturn_d : Q.turnVertex F (Q.vertexOf d) = Q.vertexOf (Q.rev d) := by
      rw [Q.turnVertex_apply_of_faceOf rfl, Q.vertexOf_faceNext_eq_vertexOf_rev]
    have hv'_rel : rV (Q.vertexOf d') (Q.vertexOf d) := by
      have hinv := perm_inv_preserves_setoid rV (Q.turnVertex F) (fun _ _ h => hrV_turn F h)
        (Q.vertexOf d₂) (Q.vertexOf (Q.rev d)) hv₂
      rw [← hturn_d', ← hturn_d, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hinv
      exact hinv
    -- By `GoodVertex (Q.vertexOf d)`, `Q.faceOf (Q.rot d') = Q.faceOf (Q.rot d)`.
    have hrot_d' : Q.faceOf (Q.rot d') = Q.faceOf (Q.rot d) :=
      (hgd d d' rfl hv'_rel hdf'.symm).symm
    -- Hence `Q.rev d'` sits at `Q.vertexOf d₂` with face `Q.faceOf (Q.rev d) = Q.faceOf d₂`, so `Q.rev d' = d₂`!
    have hrev_d'_v : Q.vertexOf (Q.rev d') = Q.vertexOf d₂ := by
      rw [← Q.vertexOf_faceNext_eq_vertexOf_rev]
      dsimp [d']; simpa using hyv
    have hrev_d'_f : Q.faceOf (Q.rev d') = Q.faceOf d₂ := by
      rw [← faceOf_rot_eq_faceOf_rev, hrot_d', faceOf_rot_eq_faceOf_rev, hf₂]
    have hd2_eq : d₂ = Q.rev d' := Q.distinct_vertex_face' hrev_d'_v.symm hrev_d'_f.symm
    rw [hd2_eq]
    have hrot_rev : ∀ x : DQ, Q.rot (Q.rev x) = Q.faceNext x := fun x => by
      rw [Q.faceNext_eq_rot_mul_rev]; rfl
    rw [hrot_rev d', hrot_rev d, Q.faceOf_faceNext', Q.faceOf_faceNext', hdf']
  have hall_good : ∀ d : DQ, GoodVertex (Q.vertexOf d) := by
    rcases hex_good with ⟨d₀, hd₀⟩
    have hclosed : ∀ g ∈ Subgroup.closure ({Q.rev, Q.faceNext} : Set (Equiv.Perm DQ)),
        ∀ d, GoodVertex (Q.vertexOf (g d)) ↔ GoodVertex (Q.vertexOf d) := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        intro d
        rcases hx with rfl | rfl
        · exact ⟨fun h => by simpa [Q.rev_apply_rev] using hgood_rev (Q.rev d) h, hgood_rev d⟩
        · rw [Q.vertexOf_faceNext_eq_vertexOf_rev]
          exact ⟨fun h => by simpa [Q.rev_apply_rev] using hgood_rev (Q.rev d) h, hgood_rev d⟩
      | one => intro _; rfl
      | mul x y _ _ ihx ihy => intro d; exact (ihx (y d)).trans (ihy d)
      | inv x _ ihx =>
        intro d
        have h := ihx (x⁻¹ d)
        simpa using h.symm
    intro d
    rcases Q.connected d₀ d with ⟨g, hg, rfl⟩
    exact (hclosed g hg d₀).mpr hd₀
  -- Step 4: Build the compatible dart setoid `rD` and contradict `hmin`.
  let rD : Setoid DQ :=
    { r := fun d₁ d₂ => rV (Q.vertexOf d₁) (Q.vertexOf d₂) ∧ Q.faceOf d₁ = Q.faceOf d₂
      iseqv :=
        { refl := fun d => ⟨rV.refl _, rfl⟩
          symm := fun ⟨hv, hfc⟩ => ⟨rV.symm hv, hfc.symm⟩
          trans := fun ⟨hv1, hf1⟩ ⟨hv2, hf2⟩ => ⟨rV.trans hv1 hv2, hf1.trans hf2⟩ } }
  have hrD_fn : ∀ d₁ d₂, rD d₁ d₂ → rD (Q.faceNext d₁) (Q.faceNext d₂) := by
    intro d₁ d₂ ⟨hv, hfc⟩
    refine ⟨?_, by rw [Q.faceOf_faceNext', Q.faceOf_faceNext', hfc]⟩
    rw [← Q.turnVertex_apply_of_faceOf rfl, ← Q.turnVertex_apply_of_faceOf hfc.symm]
    exact hrV_turn (Q.faceOf d₁) hv
  have hrD_rot : ∀ d₁ d₂, rD d₁ d₂ → rD (Q.rot d₁) (Q.rot d₂) := by
    intro d₁ d₂ ⟨hv, hfc⟩
    refine ⟨by rw [Q.vertexOf_rot, Q.vertexOf_rot]; exact hv, ?_⟩
    exact hall_good d₁ d₁ d₂ rfl (rV.symm hv) hfc
  have hrD_rev : ∀ d₁ d₂, rD d₁ d₂ → rD (Q.rev d₁) (Q.rev d₂) := by
    intro d₁ d₂ h
    have h1 := hrD_fn d₁ d₂ h
    have h2 := hrD_rot _ _ (hrD_rot _ _ h1)
    have hrr : ∀ d : DQ, Q.rot (Q.rot (Q.faceNext d)) = Q.rev d := by
      intro d
      have : Q.faceNext d = Q.rot (Q.rev d) := by rw [Q.faceNext_eq_rot_mul_rev]; rfl
      rw [this, Q.rot_apply_rot_apply_rot]
    simpa [hrr] using h2
  have hrD_fn_ne : ∀ d, ¬ rD (Q.faceNext d) d := by
    intro d h
    have h1 := hrD_rot _ _ h
    have hfeq : Q.faceOf (Q.rot (Q.faceNext d)) = Q.faceOf (Q.rot d) := h1.2
    have hfn : Q.faceNext d = Q.rot (Q.rev d) := by rw [Q.faceNext_eq_rot_mul_rev]; rfl
    rw [hfn] at hfeq
    rw [faceOf_rot_eq_faceOf_rev Q d] at hfeq
    have hveq : Q.vertexOf (Q.rot (Q.rot (Q.rev d))) = Q.vertexOf (Q.rev d) := by
      rw [Q.vertexOf_rot, Q.vertexOf_rot]
    exact Q.rot_sq_ne (Q.rev d) (Q.distinct_vertex_face' hveq hfeq)
  rcases Q.nonempty with ⟨d_base⟩
  let d' := (Finset.univ.filter fun v : Q.Vertex => rV v (Q.vertexOf d_base)).card
  have hd'_ge2 : 2 ≤ d' := by
    rcases hrV_nontriv with ⟨v₁, v₂, hne12, h12⟩
    have hcard_eq : (Finset.univ.filter fun v : Q.Vertex => rV v v₂).card = d' :=
      blockSetoid_const_card hB hne (Q.vertexOf d_base) v₂
    rw [← hcard_eq]
    have hsub : ({v₁, v₂} : Finset Q.Vertex) ⊆ Finset.univ.filter fun v : Q.Vertex => rV v v₂ := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with h | h
      · rw [h]; exact h12
      · rw [h]
    have hc2 : ({v₁, v₂} : Finset Q.Vertex).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
    linarith [Finset.card_le_card hsub]
  have hrD_card : ∀ d₀ : DQ, (Finset.univ.filter fun d : DQ => rD d d₀).card = d' := by
    intro d₀
    dsimp only [d']
    rw [← blockSetoid_const_card hB hne (Q.vertexOf d_base) (Q.vertexOf d₀)]
    refine Finset.card_bij (fun d _ => Q.vertexOf d) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact hd.1
    · intro d₁ hd₁ d₂ hd₂ hveq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
      exact Q.distinct_vertex_face' hveq (hd₁.2.trans hd₂.2.symm)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hm0 : Q.turnVertex (Q.faceOf d₀) (Q.vertexOf d₀) ≠ Q.vertexOf d₀ :=
        (vertex_on_face_iff Q _ _).mpr ⟨d₀, rfl, rfl⟩
      have hmv : Q.turnVertex (Q.faceOf d₀) v ≠ v := (hsame_face _ hv).mpr hm0
      rcases (vertex_on_face_iff Q _ _).mp hmv with ⟨d, hdv, hdf⟩
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by rw [hdv]; exact hv, hdf⟩⟩, hdv⟩
  rcases exists_covering_of_dart_setoid Q rD d' (by omega) (fun _ _ h => h.2) hrD_rev hrD_fn
    hrD_fn_ne hrD_card with ⟨n', Q', π', hcov'⟩
  have h1 := hmin n' d' Q' π' hcov'
  omega

/-- Edge primitivity on any minimal base quotient `Q` with at least four faces. -/
theorem quotient_edge_preprimitive {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) (hf : 4 ≤ Nat.card Q.Face)
    (hmin : ∀ (n' d' : ℕ) (Q' : OrientedCubicMap (Fin n')) (π' : DQ → Fin n'),
      IsMapCovering Q Q' π' d' → d' = 1) :
    MulAction.IsPreprimitive (edgeMoveGroup Q) Q.Edge := by
  have _ := hf
  let : MulAction.IsPretransitive (edgeMoveGroup Q) Q.Edge := edgeMoveGroup_pretransitive Q
  refine ⟨fun {B} hB => ?_⟩
  by_contra hnt
  change ¬ (B.Subsingleton ∨ B = Set.univ) at hnt
  push Not at hnt
  rcases hnt with ⟨hns, hnu⟩
  have hne : B.Nonempty := hns.nonempty
  let rE : Setoid Q.Edge := blockSetoid hB hne
  have hrE_turn : ∀ (F : Q.Face) {e₁ e₂ : Q.Edge}, rE e₁ e₂ →
      rE (Q.turnEdge F e₁) (Q.turnEdge F e₂) := fun F {_ _} h =>
    blockSetoid_invariant hB hne ⟨Q.turnEdge F, Subgroup.subset_closure ⟨F, rfl⟩⟩ h
  have hrE_nontriv : ∃ e₁ e₂, e₁ ≠ e₂ ∧ rE e₁ e₂ := blockSetoid_nontrivial hB hns
  have hrE_proper : ∃ e₁ e₂, ¬ rE e₁ e₂ := blockSetoid_proper hB hne hnu
  -- Step 1: No whole face lies in a single edge block.
  have hno_face : ∀ (F : Q.Face) (e₀ : Q.Edge),
      ¬ (∀ e : Q.Edge, Q.turnEdge F e ≠ e → rE e e₀) := by
    intro F₀ e₀ hall
    let A : Set DQ := {d | ∀ d', Q.faceOf d' = Q.faceOf d → rE (Q.edgeOf d') e₀}
    have hA_fn : ∀ d, d ∈ A ↔ Q.faceNext d ∈ A := by
      intro d
      change (∀ d', Q.faceOf d' = Q.faceOf d → rE (Q.edgeOf d') e₀) ↔
        (∀ d', Q.faceOf d' = Q.faceOf (Q.faceNext d) → rE (Q.edgeOf d') e₀)
      rw [Q.faceOf_faceNext']
    have hA_rev_imp : ∀ d, d ∈ A → Q.rev d ∈ A := by
      intro d hd d' hd'
      set F₁ := Q.faceOf (Q.rev d)
      -- Both `edgeOf d` and `edgeOf (faceNext d)` lie on `faceOf d`, so they are `rE`-equivalent.
      have he1_r : rE (Q.edgeOf d) e₀ := hd d rfl
      have he2_r : rE (Q.edgeOf (Q.faceNext d)) e₀ := hd (Q.faceNext d) (Q.faceOf_faceNext' d)
      have he12 : rE (Q.edgeOf d) (Q.edgeOf (Q.faceNext d)) := rE.trans he1_r (rE.symm he2_r)
      -- `edgeOf d` is moved by `turnEdge F₁`, while `edgeOf (faceNext d)` is fixed by `turnEdge F₁`.
      have hmov1 : Q.turnEdge F₁ (Q.edgeOf d) ≠ Q.edgeOf d :=
        (edge_on_face_iff Q F₁ _).mpr ⟨Q.rev d, Q.edgeOf_rev d, rfl⟩
      have hfix2 : Q.turnEdge F₁ (Q.edgeOf (Q.faceNext d)) = Q.edgeOf (Q.faceNext d) := by
        apply Q.turnEdge_apply_of_not_on_face
        · rw [Q.faceOf_faceNext']
          exact (Q.distinct_edge_face' d).symm
        · intro heq
          have hfn : Q.faceNext d = Q.rot (Q.rev d) := by rw [Q.faceNext_eq_rot_mul_rev]; rfl
          have hrot_f : Q.faceOf (Q.rot (Q.rot (Q.rev d))) = Q.faceOf (Q.rev d) := by
            rw [← hfn, faceOf_rot_eq_faceOf_rev]
            exact heq
          have hveq : Q.vertexOf (Q.rot (Q.rot (Q.rev d))) = Q.vertexOf (Q.rev d) := by
            rw [Q.vertexOf_rot, Q.vertexOf_rot]
          exact Q.rot_sq_ne (Q.rev d) (Q.distinct_vertex_face' hveq hrot_f)
      have hmov' : Q.turnEdge F₁ (Q.edgeOf d') ≠ Q.edgeOf d' :=
        (edge_on_face_iff Q F₁ _).mpr ⟨d', rfl, hd'⟩
      have hcyc := cycle_support_equiv_of_fixed_equiv rE (Q.turnEdge F₁) (Q.turnEdge_isCycle F₁)
        (fun _ _ h => hrE_turn F₁ h) hmov1 hfix2 he12 (Q.edgeOf d') hmov'
      exact rE.trans hcyc he1_r
    have hA_rev : ∀ d, d ∈ A ↔ Q.rev d ∈ A :=
      fun d => ⟨hA_rev_imp d, fun h => by simpa [Q.rev_apply_rev] using hA_rev_imp (Q.rev d) h⟩
    have hA_closed : ∀ g ∈ Subgroup.closure ({Q.rev, Q.faceNext} : Set (Equiv.Perm DQ)),
        ∀ d, g d ∈ A ↔ d ∈ A := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        intro d
        rcases hx with rfl | rfl
        · exact (hA_rev d).symm
        · exact (hA_fn d).symm
      | one => intro _; rfl
      | mul x y _ _ ihx ihy => intro d; exact (ihx (y d)).trans (ihy d)
      | inv x _ ihx =>
        intro d
        have h := ihx (x⁻¹ d)
        simpa using h.symm
    obtain ⟨d₀, hd₀⟩ : ∃ d₀ : DQ, Q.faceOf d₀ = F₀ := Quotient.exists_rep F₀
    have hd₀_mem : d₀ ∈ A := by
      intro d' hd'
      exact hall (Q.edgeOf d') ((edge_on_face_iff Q F₀ _).mpr ⟨d', rfl, hd'.trans hd₀⟩)
    rcases hrE_proper with ⟨e₁, e₂, hne12⟩
    refine hne12 (rE.trans (b := e₀) ?_ (rE.symm ?_))
    · refine Quotient.inductionOn e₁ fun d₁ => ?_
      rcases Q.connected d₀ d₁ with ⟨g, hg, rfl⟩
      exact ((hA_closed g hg d₀).mpr hd₀_mem) (g d₀) rfl
    · refine Quotient.inductionOn e₂ fun d₂ => ?_
      rcases Q.connected d₀ d₂ with ⟨g, hg, rfl⟩
      exact ((hA_closed g hg d₀).mpr hd₀_mem) (g d₀) rfl
  -- Step 2: Equivalent edges have the exact same pair of incident faces.
  have hsame_face : ∀ {e₁ e₂ : Q.Edge} (F : Q.Face), rE e₁ e₂ →
      (Q.turnEdge F e₁ ≠ e₁ ↔ Q.turnEdge F e₂ ≠ e₂) := by
    have himp : ∀ {e₁ e₂ : Q.Edge} (F : Q.Face), rE e₁ e₂ →
        Q.turnEdge F e₁ ≠ e₁ → Q.turnEdge F e₂ ≠ e₂ := by
      intro e₁ e₂ F h12 hmov1 hfix2
      exact hno_face F e₁ (cycle_support_equiv_of_fixed_equiv rE (Q.turnEdge F)
        (Q.turnEdge_isCycle F) (fun _ _ h => hrE_turn F h) hmov1 hfix2 h12)
    intro e₁ e₂ F h12
    exact ⟨himp F h12, himp F (rE.symm h12)⟩
  -- Step 3: Build the compatible dart setoid `rD` and contradict `hmin`.
  let rD : Setoid DQ :=
    { r := fun d₁ d₂ => rE (Q.edgeOf d₁) (Q.edgeOf d₂) ∧ Q.faceOf d₁ = Q.faceOf d₂
      iseqv :=
        { refl := fun d => ⟨rE.refl _, rfl⟩
          symm := fun ⟨he, hfc⟩ => ⟨rE.symm he, hfc.symm⟩
          trans := fun ⟨he1, hf1⟩ ⟨he2, hf2⟩ => ⟨rE.trans he1 he2, hf1.trans hf2⟩ } }
  have hrD_fn : ∀ d₁ d₂, rD d₁ d₂ → rD (Q.faceNext d₁) (Q.faceNext d₂) := by
    intro d₁ d₂ ⟨he, hfc⟩
    refine ⟨?_, by rw [Q.faceOf_faceNext', Q.faceOf_faceNext', hfc]⟩
    rw [← Q.turnEdge_apply_of_faceOf rfl, ← Q.turnEdge_apply_of_faceOf hfc.symm]
    exact hrE_turn (Q.faceOf d₁) he
  have hrD_rev : ∀ d₁ d₂, rD d₁ d₂ → rD (Q.rev d₁) (Q.rev d₂) := by
    intro d₁ d₂ ⟨he, hfc⟩
    refine ⟨by rw [Q.edgeOf_rev, Q.edgeOf_rev]; exact he, ?_⟩
    have hm1 : Q.turnEdge (Q.faceOf (Q.rev d₁)) (Q.edgeOf d₁) ≠ Q.edgeOf d₁ :=
      (edge_on_face_iff Q _ _).mpr ⟨Q.rev d₁, Q.edgeOf_rev d₁, rfl⟩
    have hm2 : Q.turnEdge (Q.faceOf (Q.rev d₁)) (Q.edgeOf d₂) ≠ Q.edgeOf d₂ :=
      (hsame_face _ he).mp hm1
    rcases (edge_on_face_iff Q _ _).mp hm2 with ⟨x, hxe, hxf⟩
    rw [eq_comm, Q.edgeOf_eq_iff] at hxe
    rcases hxe with rfl | rfl
    · exfalso
      exact Q.distinct_edge_face' d₁ (hxf.symm.trans hfc.symm)
    · exact hxf.symm
  have hrD_fn_ne : ∀ d, ¬ rD (Q.faceNext d) d := by
    intro d ⟨he, _⟩
    have hstep : rE (Q.turnEdge (Q.faceOf d) (Q.edgeOf d)) (Q.edgeOf d) := by
      rw [Q.turnEdge_apply_of_faceOf rfl]
      exact he
    have hmov : Q.turnEdge (Q.faceOf d) (Q.edgeOf d) ≠ Q.edgeOf d :=
      (edge_on_face_iff Q _ _).mpr ⟨d, rfl, rfl⟩
    exact hno_face (Q.faceOf d) (Q.edgeOf d)
      (cycle_support_equiv_of_step rE (Q.turnEdge (Q.faceOf d)) (Q.turnEdge_isCycle _)
        (fun _ _ h => hrE_turn _ h) hmov hstep)
  rcases Q.nonempty with ⟨d_base⟩
  let d' := (Finset.univ.filter fun e : Q.Edge => rE e (Q.edgeOf d_base)).card
  have hd'_ge2 : 2 ≤ d' := by
    rcases hrE_nontriv with ⟨e₁, e₂, hne12, h12⟩
    have hcard_eq : (Finset.univ.filter fun e : Q.Edge => rE e e₂).card = d' :=
      blockSetoid_const_card hB hne (Q.edgeOf d_base) e₂
    rw [← hcard_eq]
    have hsub : ({e₁, e₂} : Finset Q.Edge) ⊆ Finset.univ.filter fun e : Q.Edge => rE e e₂ := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases he with h | h
      · rw [h]; exact h12
      · rw [h]
    have hc2 : ({e₁, e₂} : Finset Q.Edge).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
    linarith [Finset.card_le_card hsub]
  have hrD_card : ∀ d₀ : DQ, (Finset.univ.filter fun d : DQ => rD d d₀).card = d' := by
    intro d₀
    dsimp only [d']
    rw [← blockSetoid_const_card hB hne (Q.edgeOf d_base) (Q.edgeOf d₀)]
    refine Finset.card_bij (fun d _ => Q.edgeOf d) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact hd.1
    · intro d₁ hd₁ d₂ hd₂ heeq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
      rw [Q.edgeOf_eq_iff] at heeq
      rcases heeq with rfl | rfl
      · rfl
      · exfalso
        exact Q.distinct_edge_face' d₁ (hd₂.2.trans hd₁.2.symm)
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hm0 : Q.turnEdge (Q.faceOf d₀) (Q.edgeOf d₀) ≠ Q.edgeOf d₀ :=
        (edge_on_face_iff Q _ _).mpr ⟨d₀, rfl, rfl⟩
      have hme : Q.turnEdge (Q.faceOf d₀) e ≠ e := (hsame_face _ he).mpr hm0
      rcases (edge_on_face_iff Q _ _).mp hme with ⟨d, hde, hdf⟩
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by rw [hde]; exact he, hdf⟩⟩, hde⟩
  rcases exists_covering_of_dart_setoid Q rD d' (by omega) (fun _ _ h => h.2) hrD_rev hrD_fn
    hrD_fn_ne hrD_card with ⟨n', Q', π', hcov'⟩
  have h1 := hmin n' d' Q' π' hcov'
  omega

/-! ## §2. Joint Position Permutations on a Minimal Base -/

/-! ### Cycle Order and `PGL₂(7)` Half-Turn Inversion -/

lemma isCycle_pow_apply_ne_self {α : Type*} [Fintype α] [DecidableEq α]
    {c : Equiv.Perm α} (hc : c.IsCycle) {x : α} (hx : c x ≠ x) {r : ℕ}
    (hr0 : 0 < r) (hrlt : r < orderOf c) : (c ^ r) x ≠ x := by
  intro hfix
  have hpow1 : c ^ r = 1 := by
    ext y
    by_cases hy : c y = y
    · induction r with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have : ∀ n : ℕ, (c ^ n) y = y := by
          intro n
          induction n with
          | zero => rfl
          | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, ihk, hy]
        rw [this m, hy]; rfl
    · rcases sameCycle_exists_nat_pow (hc.sameCycle hx hy) with ⟨k, rfl⟩
      change (c ^ r * c ^ k) x = (c ^ k) x
      rw [← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hfix]
  have hdvd : orderOf c ∣ r := orderOf_dvd_of_pow_eq_one hpow1
  have hle : orderOf c ≤ r := Nat.le_of_dvd hr0 hdvd
  omega

lemma orderOf_eq_card_support_of_isCycle {α : Type*} [Fintype α] [DecidableEq α]
    {c : Equiv.Perm α} (hc : c.IsCycle) : orderOf c = c.support.card := by
  rcases hc with ⟨x, hx, hsame⟩
  have hc' : c.IsCycle := ⟨x, hx, hsame⟩
  have hfin : IsOfFinOrder c := isOfFinOrder_of_finite c
  have hm_pos : 0 < orderOf c := hfin.orderOf_pos
  have hcard : Fintype.card (Fin (orderOf c)) = c.support.card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun i _ => (c ^ (i : ℕ)) x) ?_ ?_ ?_
    · intro i _
      rw [Equiv.Perm.mem_support]
      intro hfix
      have hcomm : c ((c ^ (i : ℕ)) x) = (c ^ (i : ℕ)) (c x) := by
        change (c * c ^ (i : ℕ)) x = (c ^ (i : ℕ) * c) x
        rw [← pow_succ', ← pow_succ]
      rw [hcomm] at hfix
      exact hx ((c ^ (i : ℕ)).injective hfix)
    · intro i _ j _ hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hfix : (c ^ ((j : ℕ) - (i : ℕ))) x = x := by
          apply (c ^ (i : ℕ)).injective
          change (c ^ (i : ℕ) * c ^ ((j : ℕ) - (i : ℕ))) x = (c ^ (i : ℕ)) x
          rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
          exact hij.symm
        exact isCycle_pow_apply_ne_self hc' hx (by omega) (by omega) hfix
      · have hfix : (c ^ ((i : ℕ) - (j : ℕ))) x = x := by
          apply (c ^ (j : ℕ)).injective
          change (c ^ (j : ℕ) * c ^ ((i : ℕ) - (j : ℕ))) x = (c ^ (j : ℕ)) x
          rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
          exact hij
        exact isCycle_pow_apply_ne_self hc' hx (by omega) (by omega) hfix
    · intro y hy
      rw [Equiv.Perm.mem_support] at hy
      rcases sameCycle_exists_nat_pow (hsame hy) with ⟨k, rfl⟩
      refine ⟨⟨k % orderOf c, Nat.mod_lt k hm_pos⟩, Finset.mem_univ _, ?_⟩
      have hdiv := Nat.div_add_mod k (orderOf c)
      conv_rhs => rw [← hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, pow_mul,
        pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply]
  simpa using hcard

private lemma mobiusFn_comp (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ZMod 7)
    (h₂ : a₂ * d₂ - b₂ * c₂ ≠ 0) (x : Option (ZMod 7)) :
    mobiusFn a₁ b₁ c₁ d₁ (mobiusFn a₂ b₂ c₂ d₂ x) =
      mobiusFn (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) x := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  cases x with
  | none =>
    unfold mobiusFn
    by_cases hc₂ : c₂ = 0
    · have ha₂ : a₂ ≠ 0 := by
        intro ha; apply h₂; rw [ha, hc₂]; ring
      simp only [hc₂, mul_zero, add_zero, ↓reduceIte]
      by_cases hc₁ : c₁ = 0
      · simp only [hc₁, zero_mul, ↓reduceIte]
      · have hca : c₁ * a₂ ≠ 0 := mul_ne_zero hc₁ ha₂
        simp only [hc₁, hca, ↓reduceIte]
        congr 1
        exact (mul_div_mul_right a₁ c₁ ha₂).symm
    · simp only [hc₂, ↓reduceIte]
      have hden : c₁ * (a₂ / c₂) + d₁ = (c₁ * a₂ + d₁ * c₂) / c₂ := by
        rw [add_div, mul_div_assoc, mul_div_cancel_right₀ d₁ hc₂]
      have hnum : a₁ * (a₂ / c₂) + b₁ = (a₁ * a₂ + b₁ * c₂) / c₂ := by
        rw [add_div, mul_div_assoc, mul_div_cancel_right₀ b₁ hc₂]
      rw [hden, hnum]
      by_cases h0 : c₁ * a₂ + d₁ * c₂ = 0
      · simp only [h0, zero_div, ↓reduceIte]
      · have h0' : (c₁ * a₂ + d₁ * c₂) / c₂ ≠ 0 := div_ne_zero h0 hc₂
        simp only [h0, h0', ↓reduceIte]
        congr 1
        exact div_div_div_cancel_right₀ hc₂ _ _
  | some t =>
    unfold mobiusFn
    by_cases hw : c₂ * t + d₂ = 0
    · have hne_num : a₂ * t + b₂ ≠ 0 := by
        intro hnum0
        apply h₂
        have hid : a₂ * d₂ - b₂ * c₂ = a₂ * (c₂ * t + d₂) - c₂ * (a₂ * t + b₂) := by ring
        rw [hid, hw, hnum0]; ring
      have hden : (c₁ * a₂ + d₁ * c₂) * t + (c₁ * b₂ + d₁ * d₂) = c₁ * (a₂ * t + b₂) := by
        have hid : (c₁ * a₂ + d₁ * c₂) * t + (c₁ * b₂ + d₁ * d₂) =
            c₁ * (a₂ * t + b₂) + d₁ * (c₂ * t + d₂) := by ring
        rw [hid, hw]; ring
      have hnum : (a₁ * a₂ + b₁ * c₂) * t + (a₁ * b₂ + b₁ * d₂) = a₁ * (a₂ * t + b₂) := by
        have hid : (a₁ * a₂ + b₁ * c₂) * t + (a₁ * b₂ + b₁ * d₂) =
            a₁ * (a₂ * t + b₂) + b₁ * (c₂ * t + d₂) := by ring
        rw [hid, hw]; ring
      simp only [hw, hden, hnum, ↓reduceIte]
      by_cases hc₁ : c₁ = 0
      · simp only [hc₁, zero_mul, ↓reduceIte]
      · have hca : c₁ * (a₂ * t + b₂) ≠ 0 := mul_ne_zero hc₁ hne_num
        simp only [hc₁, hca, ↓reduceIte]
        congr 1
        exact (mul_div_mul_right a₁ c₁ hne_num).symm
    · simp only [hw, ↓reduceIte]
      set w := c₂ * t + d₂
      have hden : c₁ * ((a₂ * t + b₂) / w) + d₁ =
          ((c₁ * a₂ + d₁ * c₂) * t + (c₁ * b₂ + d₁ * d₂)) / w := by
        calc c₁ * ((a₂ * t + b₂) / w) + d₁
            = c₁ * (a₂ * t + b₂) / w + d₁ * w / w := by
              rw [← mul_div_assoc, mul_div_cancel_right₀ d₁ hw]
          _ = (c₁ * (a₂ * t + b₂) + d₁ * w) / w := (add_div _ _ w).symm
          _ = ((c₁ * a₂ + d₁ * c₂) * t + (c₁ * b₂ + d₁ * d₂)) / w := by congr 1; dsimp [w]; ring
      have hnum : a₁ * ((a₂ * t + b₂) / w) + b₁ =
          ((a₁ * a₂ + b₁ * c₂) * t + (a₁ * b₂ + b₁ * d₂)) / w := by
        calc a₁ * ((a₂ * t + b₂) / w) + b₁
            = a₁ * (a₂ * t + b₂) / w + b₁ * w / w := by
              rw [← mul_div_assoc, mul_div_cancel_right₀ b₁ hw]
          _ = (a₁ * (a₂ * t + b₂) + b₁ * w) / w := (add_div _ _ w).symm
          _ = ((a₁ * a₂ + b₁ * c₂) * t + (a₁ * b₂ + b₁ * d₂)) / w := by congr 1; dsimp [w]; ring
      rw [hden, hnum]
      by_cases h0 : (c₁ * a₂ + d₁ * c₂) * t + (c₁ * b₂ + d₁ * d₂) = 0
      · simp only [h0, zero_div, ↓reduceIte]
      · have h0' : ((c₁ * a₂ + d₁ * c₂) * t + (c₁ * b₂ + d₁ * d₂)) / w ≠ 0 :=
          div_ne_zero h0 hw
        simp only [h0, h0', ↓reduceIte]
        congr 1
        exact div_div_div_cancel_right₀ hw _ _

private lemma mobiusFn_scalar (Δ : ZMod 7) (hΔ : Δ ≠ 0) (x : Option (ZMod 7)) :
    mobiusFn Δ 0 0 Δ x = x := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  cases x with
  | none => unfold mobiusFn; simp
  | some t =>
    unfold mobiusFn
    simp only [zero_mul, zero_add, add_zero, hΔ, ↓reduceIte]
    congr 1
    exact mul_div_cancel_left₀ t hΔ

private def mobiusPerm (a b c d : ZMod 7) (h : a * d - b * c ≠ 0) :
    Equiv.Perm (Option (ZMod 7)) where
  toFun := mobiusFn a b c d
  invFun := mobiusFn d (-b) (-c) a
  left_inv x := by
    have h1 := mobiusFn_comp d (-b) (-c) a a b c d h x
    have ha : d * a + -b * c = a * d - b * c := by ring
    have hb : d * b + -b * d = 0 := by ring
    have hc : -c * a + a * c = 0 := by ring
    have hd : -c * b + a * d = a * d - b * c := by ring
    rw [h1, ha, hb, hc, hd]
    exact mobiusFn_scalar (a * d - b * c) h x
  right_inv x := by
    have hinv : d * a - (-b) * (-c) ≠ 0 := by
      have : d * a - (-b) * (-c) = a * d - b * c := by ring
      rw [this]; exact h
    have h1 := mobiusFn_comp a b c d d (-b) (-c) a hinv x
    have ha : a * d + b * -c = a * d - b * c := by ring
    have hb : a * -b + b * a = 0 := by ring
    have hc : c * d + d * -c = 0 := by ring
    have hd : c * -b + d * a = a * d - b * c := by ring
    rw [h1, ha, hb, hc, hd]
    exact mobiusFn_scalar (a * d - b * c) h x

private lemma PGL2_7_mul {g₁ g₂ : Equiv.Perm (Option (ZMod 7))}
    (h₁ : g₁ ∈ PGL2_7) (h₂ : g₂ ∈ PGL2_7) : g₁ * g₂ ∈ PGL2_7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rcases h₁ with ⟨a₁, b₁, c₁, d₁, hd₁, hf₁⟩
  rcases h₂ with ⟨a₂, b₂, c₂, d₂, hd₂, hf₂⟩
  refine ⟨a₁ * a₂ + b₁ * c₂, a₁ * b₂ + b₁ * d₂, c₁ * a₂ + d₁ * c₂, c₁ * b₂ + d₁ * d₂, ?_, ?_⟩
  · have hdet : (a₁ * a₂ + b₁ * c₂) * (c₁ * b₂ + d₁ * d₂) -
        (a₁ * b₂ + b₁ * d₂) * (c₁ * a₂ + d₁ * c₂) =
        (a₁ * d₁ - b₁ * c₁) * (a₂ * d₂ - b₂ * c₂) := by ring
    rw [hdet]
    exact mul_ne_zero hd₁ hd₂
  · intro x
    change g₁ (g₂ x) = _
    rw [hf₁, hf₂]
    exact mobiusFn_comp a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ hd₂ x

private lemma PGL2_7_inv {g : Equiv.Perm (Option (ZMod 7))} (hg : g ∈ PGL2_7) :
    g⁻¹ ∈ PGL2_7 := by
  rcases hg with ⟨a, b, c, d, hd, hf⟩
  have hdet : d * a - (-b) * (-c) ≠ 0 := by
    have : d * a - (-b) * (-c) = a * d - b * c := by ring
    rw [this]; exact hd
  refine ⟨d, -b, -c, a, hdet, fun x => ?_⟩
  have h1 := mobiusFn_comp d (-b) (-c) a a b c d hd (g⁻¹ x)
  rw [← hf (g⁻¹ x)] at h1
  have hgg : g (g⁻¹ x) = x := Equiv.apply_symm_apply g x
  rw [hgg] at h1
  have ha : d * a + -b * c = a * d - b * c := by ring
  have hb : d * b + -b * d = 0 := by ring
  have hc : -c * a + a * c = 0 := by ring
  have hd' : -c * b + a * d = a * d - b * c := by ring
  rw [ha, hb, hc, hd', mobiusFn_scalar (a * d - b * c) hd] at h1
  exact h1.symm

private lemma PGL2_7_exists_to_zero_none (u v : Option (ZMod 7)) (huv : u ≠ v) :
    ∃ g ∈ PGL2_7, g u = some 0 ∧ g v = none := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  cases u with
  | none =>
    cases v with
    | none => exact (huv rfl).elim
    | some y₀ =>
      have hd : (0 : ZMod 7) * (-y₀) - 1 * 1 ≠ 0 := by rw [zero_mul, zero_sub, mul_one]; decide
      refine ⟨mobiusPerm 0 1 1 (-y₀) hd, ⟨0, 1, 1, -y₀, hd, fun _ => rfl⟩, ?_, ?_⟩
      · change mobiusFn 0 1 1 (-y₀) none = some 0
        unfold mobiusFn; simp
      · change mobiusFn 0 1 1 (-y₀) (some y₀) = none
        unfold mobiusFn; simp
  | some x₀ =>
    cases v with
    | none =>
      have hd : (1 : ZMod 7) * 1 - (-x₀) * 0 ≠ 0 := by rw [mul_zero, sub_zero, mul_one]; decide
      refine ⟨mobiusPerm 1 (-x₀) 0 1 hd, ⟨1, -x₀, 0, 1, hd, fun _ => rfl⟩, ?_, ?_⟩
      · change mobiusFn 1 (-x₀) 0 1 (some x₀) = some 0
        unfold mobiusFn; simp
      · change mobiusFn 1 (-x₀) 0 1 none = none
        unfold mobiusFn; simp
    | some y₀ =>
      have hxy : x₀ ≠ y₀ := fun h => huv (congrArg some h)
      have hd : (1 : ZMod 7) * (-y₀) - (-x₀) * 1 ≠ 0 := by
        intro h0
        apply hxy
        have hsub : x₀ - y₀ = (1 : ZMod 7) * (-y₀) - (-x₀) * 1 := by ring
        exact sub_eq_zero.mp (hsub.trans h0)
      refine ⟨mobiusPerm 1 (-x₀) 1 (-y₀) hd, ⟨1, -x₀, 1, -y₀, hd, fun _ => rfl⟩, ?_, ?_⟩
      · change mobiusFn 1 (-x₀) 1 (-y₀) (some x₀) = some 0
        unfold mobiusFn
        have hden : (1 : ZMod 7) * x₀ + -y₀ ≠ 0 := by
          intro h0
          apply hxy
          have hsub : x₀ - y₀ = (1 : ZMod 7) * x₀ + -y₀ := by ring
          exact sub_eq_zero.mp (hsub.trans h0)
        simp only [hden, ↓reduceIte]
        congr 1
        have hnum : (1 : ZMod 7) * x₀ + -x₀ = 0 := by ring
        rw [hnum, zero_div]
      · change mobiusFn 1 (-x₀) 1 (-y₀) (some y₀) = none
        unfold mobiusFn
        have hden : (1 : ZMod 7) * y₀ + -y₀ = 0 := by ring
        simp only [hden, ↓reduceIte]

/-- In the degree-eight exception, use the two fixed points of the order-six face turn
to test how a half-turn conjugates it. -/
theorem pgl2_7_half_turn_inversion (h1 h2 : Equiv.Perm (Option (ZMod 7)))
    (hh1 : h1 ∈ PGL2_7) (hh2 : h2 ∈ PGL2_7)
    (h1_ord : orderOf h1 = 6)
    (h1_fix : (Finset.univ.filter fun x => h1 x = x).card = 2)
    (h2_swap : ∀ x y, h1 x = x → h1 y = y → x ≠ y → h2 x = y ∧ h2 y = x) :
    h2 * h1 * h2⁻¹ = h1⁻¹ := by
  have _ := h1_ord
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hgt1 : 1 < (Finset.univ.filter fun x => h1 x = x).card := by omega
  rcases Finset.one_lt_card.mp hgt1 with ⟨u, hu, v, hv, huv⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  have hsw := h2_swap u v hu hv huv
  rcases PGL2_7_exists_to_zero_none u v huv with ⟨g, hg, hgu, hgv⟩
  set k1 := g * h1 * g⁻¹
  set k2 := g * h2 * g⁻¹
  have hk1_mem : k1 ∈ PGL2_7 := PGL2_7_mul (PGL2_7_mul hg hh1) (PGL2_7_inv hg)
  have hk2_mem : k2 ∈ PGL2_7 := PGL2_7_mul (PGL2_7_mul hg hh2) (PGL2_7_inv hg)
  have hk1_zero : k1 (some 0) = some 0 := by
    change g (h1 (g.symm (some 0))) = some 0
    rw [← hgu, Equiv.symm_apply_apply, hu, hgu]
  have hk1_none : k1 none = none := by
    change g (h1 (g.symm none)) = none
    rw [← hgv, Equiv.symm_apply_apply, hv, hgv]
  have hk2_zero : k2 (some 0) = none := by
    change g (h2 (g.symm (some 0))) = none
    rw [← hgu, Equiv.symm_apply_apply, hsw.1, hgv]
  have hk2_none : k2 none = some 0 := by
    change g (h2 (g.symm none)) = some 0
    rw [← hgv, Equiv.symm_apply_apply, hsw.2, hgu]
  -- Identify `k1` as scalar multiplication `x ↦ λ * x` and `k2` as inversion `x ↦ μ / x`.
  rcases hk1_mem with ⟨a, b, c, d, had, hfk1⟩
  have hc0 : c = 0 := by
    by_contra hcn
    have h := hfk1 none
    rw [hk1_none] at h
    unfold mobiusFn at h
    simp only [hcn, ↓reduceIte] at h
    cases h
  have hd0 : d ≠ 0 := by
    intro hdz; apply had; rw [hc0, hdz]; ring
  have ha0 : a ≠ 0 := by
    intro haz; apply had; rw [hc0, haz]; ring
  have hb0 : b = 0 := by
    have h := hfk1 (some 0)
    rw [hk1_zero] at h
    unfold mobiusFn at h
    simp only [hc0, zero_add, hd0, mul_zero, ↓reduceIte] at h
    have hdiv : b / d = 0 := Option.some.inj h.symm
    exact (div_eq_zero_iff.mp hdiv).resolve_right hd0
  set lam : ZMod 7 := a / d
  have hlam0 : lam ≠ 0 := div_ne_zero ha0 hd0
  have hk1_some : ∀ t : ZMod 7, k1 (some t) = some (lam * t) := by
    intro t
    rw [hfk1 (some t)]
    unfold mobiusFn
    simp only [hc0, hb0, zero_mul, zero_add, add_zero, hd0, ↓reduceIte]
    congr 1
    dsimp [lam]; rw [mul_div_right_comm]
  rcases hk2_mem with ⟨p, q, r, s, hps, hfk2⟩
  have hr0 : r ≠ 0 := by
    intro hrz
    have h := hfk2 none
    rw [hk2_none] at h
    unfold mobiusFn at h
    simp only [hrz, ↓reduceIte] at h
    cases h
  have hp0 : p = 0 := by
    have h := hfk2 none
    rw [hk2_none] at h
    unfold mobiusFn at h
    simp only [hr0, ↓reduceIte] at h
    have hdiv : p / r = 0 := Option.some.inj h.symm
    exact (div_eq_zero_iff.mp hdiv).resolve_right hr0
  have hs0 : s = 0 := by
    by_contra hsn
    have h := hfk2 (some 0)
    rw [hk2_zero] at h
    unfold mobiusFn at h
    simp only [mul_zero, zero_add, hsn, ↓reduceIte] at h
    cases h
  have hq0 : q ≠ 0 := by
    intro hqz; apply hps; rw [hp0, hs0, hqz]; ring
  set mu : ZMod 7 := q / r
  have hk2_some : ∀ t : ZMod 7, t ≠ 0 → k2 (some t) = some (mu / t) := by
    intro t ht
    rw [hfk2 (some t)]
    unfold mobiusFn
    have hrt : r * t ≠ 0 := mul_ne_zero hr0 ht
    simp only [hp0, hs0, zero_mul, zero_add, add_zero, hrt, ↓reduceIte]
    congr 1
    dsimp [mu]; rw [div_div]
  -- Verify `k1 * k2 * k1 = k2` directly.
  have hconj_k : k1 * k2 * k1 = k2 := by
    apply Equiv.Perm.ext
    intro x
    cases x with
    | none =>
      change k1 (k2 (k1 none)) = k2 none
      rw [hk1_none, hk2_none, hk1_zero]
    | some t =>
      change k1 (k2 (k1 (some t))) = k2 (some t)
      by_cases ht : t = 0
      · subst ht
        rw [hk1_zero, hk2_zero, hk1_none]
      · rw [hk1_some t, hk2_some (lam * t) (mul_ne_zero hlam0 ht),
          hk1_some (mu / (lam * t)), hk2_some t ht]
        congr 1
        rw [← mul_div_assoc, mul_div_mul_left mu t hlam0]
  have hk_eq : k2 * k1 * k2⁻¹ = k1⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    calc k1 * (k2 * k1 * k2⁻¹) = (k1 * k2 * k1) * k2⁻¹ := by simp only [mul_assoc]
      _ = k2 * k2⁻¹ := by rw [hconj_k]
      _ = 1 := mul_inv_cancel k2
  have h1_eq : g * (h2 * h1 * h2⁻¹) * g⁻¹ = g * h1⁻¹ * g⁻¹ := by
    have hk2_inv : k2⁻¹ = g * h2⁻¹ * g⁻¹ := by
      dsimp [k2]; simp only [mul_inv_rev, inv_inv, mul_assoc]
    have hk1_inv : k1⁻¹ = g * h1⁻¹ * g⁻¹ := by
      dsimp [k1]; simp only [mul_inv_rev, inv_inv, mul_assoc]
    calc g * (h2 * h1 * h2⁻¹) * g⁻¹
        = (g * h2 * g⁻¹) * (g * h1 * g⁻¹) * (g * h2⁻¹ * g⁻¹) := by simp only [mul_assoc, inv_mul_cancel_left]
      _ = k2 * k1 * k2⁻¹ := by rw [← hk2_inv]
      _ = k1⁻¹ := hk_eq
      _ = g * h1⁻¹ * g⁻¹ := hk1_inv
  calc h2 * h1 * h2⁻¹ = g⁻¹ * (g * (h2 * h1 * h2⁻¹) * g⁻¹) * g := by
        simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    _ = g⁻¹ * (g * h1⁻¹ * g⁻¹) * g := by rw [h1_eq]
    _ = h1⁻¹ := by simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

/-! ### Excluding `PGL₂(7)` for Four Hexagons on Eight Vertices -/

private lemma not_PGL2_7_four_hexagons {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ)
    (hF4 : Nat.card Q.Face = 4) (hV8 : Nat.card Q.Vertex = 8)
    (h6 : ∀ F : Q.Face, Q.faceLength F = 6)
    (e : Q.Vertex ≃ Option (ZMod 7))
    (he : ∀ h ∈ vertexMoveGroup Q, e.permCongr h ∈ PGL2_7) : False := by
  rcases Q.nonempty with ⟨d₀⟩
  set F : Q.Face := Q.faceOf d₀
  set sF : Equiv.Perm Q.Vertex := Q.turnVertex F
  let dk : ℕ → DQ := fun k => (Q.faceNext ^ k) d₀
  let vk : ℕ → Q.Vertex := fun k => Q.vertexOf (dk k)
  have hdk_face : ∀ k, Q.faceOf (dk k) = F := fun k => by
    dsimp [dk, F]
    have : (Q.faceNext ^ k) d₀ = (Q.faceNext ^ (k : ℤ)) d₀ := by rw [zpow_natCast]
    rw [this]; exact Q.faceOf_zpow_faceNext k d₀
  have hsF_vk : ∀ k, sF (vk k) = vk (k + 1) := by
    intro k
    dsimp [sF, vk, dk]
    rw [Q.turnVertex_apply_of_faceOf (hdk_face k), pow_succ', Equiv.Perm.mul_apply]
  have hsF_pow_vk : ∀ m k, (sF ^ m) (vk k) = vk (k + m) := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      rw [pow_succ', Equiv.Perm.mul_apply, ih k, hsF_vk, add_assoc]
  have hsF_ord : orderOf sF = 6 := by
    rw [orderOf_eq_card_support_of_isCycle (Q.turnVertex_isCycle F),
      Q.card_support_turnVertex F, h6 F]
  have hsF_pow6 : sF ^ 6 = 1 := by rw [← hsF_ord]; exact pow_orderOf_eq_one sF
  have hdk_6 : dk 6 = dk 0 := by
    apply Q.distinct_vertex_face'
    · change vk 6 = vk 0
      rw [show (6 : ℕ) = 0 + 6 by rfl, ← hsF_pow_vk 6 0, hsF_pow6]; rfl
    · rw [hdk_face 6, hdk_face 0]
  have hdk_step : ∀ i : Fin 6, Q.faceNext (dk i.val) = dk (i + 1).val := by
    intro i
    have hsucc : Q.faceNext (dk i.val) = dk (i.val + 1) := by
      dsimp [dk]; rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hsucc]
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hdk_6
  have hvk_step : ∀ i : Fin 6, sF (vk i.val) = vk (i + 1).val := by
    intro i
    dsimp [sF, vk]
    rw [Q.turnVertex_apply_of_faceOf (hdk_face i.val), hdk_step i]
  have hvk_pow : ∀ (m : ℕ) (i : Fin 6), (sF ^ m) (vk i.val) = vk (i + Fin.ofNat 6 m).val := by
    intro m
    induction m with
    | zero => intro i; simp
    | succ m ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, ih i, hvk_step]
      have hfin : i + Fin.ofNat 6 m + 1 = i + Fin.ofNat 6 (m + 1) := by
        rw [add_assoc]
        congr 1
        apply Fin.ext
        simp [Fin.ofNat, Fin.add_def, Nat.add_mod]
      rw [hfin]
  have hvk_mov : ∀ i : Fin 6, sF (vk i.val) ≠ vk i.val := fun i =>
    (vertex_on_face_iff Q F _).mpr ⟨dk i.val, rfl, hdk_face i.val⟩
  have hvk_inj : Function.Injective (fun i : Fin 6 => vk i.val) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hfix : (sF ^ (j.val - i.val)) (vk i.val) = vk i.val := by
        rw [hsF_pow_vk, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
        exact hij.symm
      exact isCycle_pow_apply_ne_self (Q.turnVertex_isCycle F) (hvk_mov i)
        (by omega) (by rw [hsF_ord]; omega) hfix
    · have hfix : (sF ^ (i.val - j.val)) (vk j.val) = vk j.val := by
        rw [hsF_pow_vk, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
        exact hij
      exact isCycle_pow_apply_ne_self (Q.turnVertex_isCycle F) (hvk_mov j)
        (by omega) (by rw [hsF_ord]; omega) hfix
  have hvk_on_F : ∀ v : Q.Vertex, sF v ≠ v ↔ ∃ i : Fin 6, vk i.val = v := by
    intro v
    constructor
    · intro hv
      rcases sameCycle_exists_nat_pow ((Q.turnVertex_isCycle F).sameCycle (hvk_mov 0) hv) with ⟨k, rfl⟩
      refine ⟨Fin.ofNat 6 k, ?_⟩
      simpa using (hvk_pow k 0).symm
    · rintro ⟨i, rfl⟩
      exact hvk_mov i
  -- Opposite face along each of the 6 edges of `F`.
  let opp : Fin 6 → Q.Face := fun i => Q.faceOf (Q.rev (dk i.val))
  have hopp_ne_F : ∀ i : Fin 6, opp i ≠ F := fun i => by
    dsimp [opp]
    rw [← hdk_face i.val]
    exact Q.distinct_edge_face' (dk i.val)
  have hrot2_dk : ∀ i : Fin 6, Q.rot (Q.rot (dk i.val)) = Q.rev (dk (i - 1).val) := by
    intro i
    have hstep : dk i.val = Q.faceNext (dk (i - 1).val) := by
      have h := hdk_step (i - 1)
      simpa using h.symm
    have hfn : Q.faceNext (dk (i - 1).val) = Q.rot (Q.rev (dk (i - 1).val)) := by
      rw [Q.faceNext_eq_rot_mul_rev]; rfl
    rw [hstep, hfn, Q.rot_apply_rot_apply_rot]
  have hopp_adj_ne : ∀ i : Fin 6, opp i ≠ opp (i + 1) := by
    intro i h
    have h1 : opp (i + 1) = Q.faceOf (Q.rot (dk (i + 1).val)) :=
      (faceOf_rot_eq_faceOf_rev Q (dk (i + 1).val)).symm
    have h2 : opp i = Q.faceOf (Q.rot (Q.rot (dk (i + 1).val))) := by
      rw [hrot2_dk (i + 1)]; simp [opp]
    have hfeq : Q.faceOf (Q.rot (dk (i + 1).val)) = Q.faceOf (Q.rot (Q.rot (dk (i + 1).val))) :=
      h1.symm.trans (h.symm.trans h2)
    have hveq : Q.vertexOf (Q.rot (dk (i + 1).val)) =
        Q.vertexOf (Q.rot (Q.rot (dk (i + 1).val))) := by
      rw [Q.vertexOf_rot, Q.vertexOf_rot, Q.vertexOf_rot]
    exact Q.rot_ne_rot_sq (dk (i + 1).val) (Q.distinct_vertex_face' hveq hfeq)
  have hJ_on_vk : ∀ {J : Q.Face}, J ≠ F → ∀ i : Fin 6,
      Q.turnVertex J (vk i.val) ≠ vk i.val ↔ opp i = J ∨ opp (i - 1) = J := by
    intro J hJF i
    rw [vertex_on_face_iff]
    constructor
    · rintro ⟨d, hdv, hdf⟩
      dsimp [vk] at hdv
      rw [eq_comm, Q.vertexOf_eq_iff] at hdv
      rcases hdv with h | h | h
      · rw [h, hdk_face] at hdf; exact (hJF hdf.symm).elim
      · left; rw [h, faceOf_rot_eq_faceOf_rev] at hdf; exact hdf
      · right; rw [h, hrot2_dk] at hdf; exact hdf
    · rintro (h | h)
      · exact ⟨Q.rot (dk i.val), Q.vertexOf_rot _, (faceOf_rot_eq_faceOf_rev Q _).trans h⟩
      · exact ⟨Q.rot (Q.rot (dk i.val)), by rw [Q.vertexOf_rot, Q.vertexOf_rot], by rw [hrot2_dk]; exact h⟩
  -- Every vertex off `F` lies on every other face `J ≠ F`.
  have hoff_F_on_J : ∀ {J : Q.Face}, J ≠ F → ∀ v : Q.Vertex, sF v = v → Q.turnVertex J v ≠ v := by
    intro J hJF v hvF
    refine Quotient.inductionOn v (fun d hdF => ?_) hvF
    let S3 : Finset Q.Face := {Q.faceOf d, Q.faceOf (Q.rot d), Q.faceOf (Q.rot (Q.rot d))}
    have h12 : Q.faceOf d ≠ Q.faceOf (Q.rot d) := fun h =>
      Q.rot_ne d (Q.distinct_vertex_face' (Q.vertexOf_rot d).symm h).symm
    have h13 : Q.faceOf d ≠ Q.faceOf (Q.rot (Q.rot d)) := fun h =>
      Q.rot_sq_ne d (Q.distinct_vertex_face' (by rw [Q.vertexOf_rot, Q.vertexOf_rot]) h).symm
    have h23 : Q.faceOf (Q.rot d) ≠ Q.faceOf (Q.rot (Q.rot d)) := fun h =>
      Q.rot_ne_rot_sq d (Q.distinct_vertex_face'
        (by rw [Q.vertexOf_rot, Q.vertexOf_rot, Q.vertexOf_rot]) h)
    have hS3_card : S3.card = 3 := by
      dsimp [S3]
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hS3_sub : S3 ⊆ Finset.univ.erase F := by
      intro K hK
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ K⟩
      intro hKF
      subst hKF
      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hK
      have hm : sF (Q.vertexOf d) ≠ Q.vertexOf d := by
        rw [vertex_on_face_iff]
        rcases hK with h | h | h
        · exact ⟨d, rfl, h.symm⟩
        · exact ⟨Q.rot d, Q.vertexOf_rot d, h.symm⟩
        · exact ⟨Q.rot (Q.rot d), by rw [Q.vertexOf_rot, Q.vertexOf_rot], h.symm⟩
      exact hm hdF
    have herase_card : (Finset.univ.erase F : Finset Q.Face).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ F), Finset.card_univ, ← Nat.card_eq_fintype_card,
        hF4]
    have hS3_eq : S3 = Finset.univ.erase F :=
      Finset.eq_of_subset_of_card_le hS3_sub (by omega)
    have hJ_mem : J ∈ S3 := hS3_eq.symm ▸ Finset.mem_erase.mpr ⟨hJF, Finset.mem_univ J⟩
    simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hJ_mem
    rw [vertex_on_face_iff]
    rcases hJ_mem with h | h | h
    · exact ⟨d, rfl, h.symm⟩
    · exact ⟨Q.rot d, Q.vertexOf_rot d, h.symm⟩
    · exact ⟨Q.rot (Q.rot d), by rw [Q.vertexOf_rot, Q.vertexOf_rot]; rfl, h.symm⟩
  -- For every `J ≠ F`, `opp` takes value `J` at exactly 2 indices of `Fin 6`.
  have hopp_card : ∀ {J : Q.Face}, J ≠ F → (Finset.univ.filter fun i : Fin 6 => opp i = J).card = 2 := by
    intro J hJF
    have hfix_card : (Finset.univ.filter fun i : Fin 6 => Q.turnVertex J (vk i.val) = vk i.val).card = 2 := by
      have hJfix : (Finset.univ.filter fun v : Q.Vertex => Q.turnVertex J v = v).card = 2 := by
        rw [Q.card_fixed_turnVertex J, hV8, h6 J]
      rw [← hJfix]
      refine Finset.card_bij (fun i _ => vk i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ h; exact hvk_inj h
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hvF : sF v ≠ v := fun hFfix => hoff_F_on_J hJF v hFfix hv
        rcases (hvk_on_F v).mp hvF with ⟨i, rfl⟩
        exact ⟨i, by simp [hv], rfl⟩
    have hmov_card : (Finset.univ.filter fun i : Fin 6 => Q.turnVertex J (vk i.val) ≠ vk i.val).card = 4 := by
      have hcomp : (Finset.univ.filter fun i : Fin 6 => Q.turnVertex J (vk i.val) ≠ vk i.val) =
          Finset.univ \ (Finset.univ.filter fun i : Fin 6 => Q.turnVertex J (vk i.val) = vk i.val) := by
        ext i; simp
      rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hfix_card]
    set S1 := Finset.univ.filter fun i : Fin 6 => opp i = J
    set S2 := Finset.univ.filter fun i : Fin 6 => opp (i - 1) = J
    have hunion : (Finset.univ.filter fun i : Fin 6 => Q.turnVertex J (vk i.val) ≠ vk i.val) = S1 ∪ S2 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2]
      exact hJ_on_vk hJF i
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hne := hopp_adj_ne (i - 1)
      have hi : (i - 1) + 1 = i := sub_add_cancel i 1
      rw [hi] at hne
      exact hne (h2.trans h1.symm)
    have hS12_eq : S1.card = S2.card := by
      refine Finset.card_bij (fun i _ => i + 1) ?_ ?_ ?_
      · intro i hi
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa using hi
      · intro i₁ _ i₂ _ h; exact add_right_cancel h
      · intro j hj
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨j - 1, hj, sub_add_cancel j 1⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, ← hS12_eq] at hmov_card
    omega
  -- Find an opposite pair `k, k + 3` with the same opposite face `J`.
  have hex_opp : ∃ k : Fin 6, opp k = opp (k + 3) := by
    by_contra hall
    push Not at hall
    have hc0 : (Finset.univ.filter fun i : Fin 6 => opp i = opp 0).card = 2 :=
      hopp_card (hopp_ne_F 0)
    have hgt1 : 1 < (Finset.univ.filter fun i : Fin 6 => opp i = opp 0).card := by omega
    have hmem0 : (0 : Fin 6) ∈ Finset.univ.filter fun i : Fin 6 => opp i = opp 0 := by simp
    have hex_b : ∃ b : Fin 6, b ≠ 0 ∧ opp b = opp 0 := by
      rcases Finset.one_lt_card.mp hgt1 with ⟨a, ha, b, hb, hab⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_cases ha0 : a = 0
      · exact ⟨b, ha0 ▸ hab.symm, hb⟩
      · exact ⟨a, ha0, ha⟩
    rcases hex_b with ⟨b, hb0, hopp_b⟩
    have hpair : ∀ i : Fin 6, opp i = opp 0 → i = 0 ∨ i = b := by
      have hsub : ({0, b} : Finset (Fin 6)) ⊆ Finset.univ.filter fun i : Fin 6 => opp i = opp 0 := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hi with rfl | rfl
        · rfl
        · exact hopp_b
      have hcard2 : ({0, b} : Finset (Fin 6)).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm hb0]), Finset.card_singleton]
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      intro i hi
      have hmem : i ∈ ({0, b} : Finset (Fin 6)) := heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      simpa using hmem
    -- Auxiliary: any three elements of `Finset.univ \ {F, opp 0}` have a duplicate, in particular two elements distinct from a third are equal.
    have hS2_eq : ∀ {A B C : Q.Face}, A ≠ F → A ≠ opp 0 → B ≠ F → B ≠ opp 0 → C ≠ F → C ≠ opp 0 →
        A ≠ C → B ≠ C → A = B := by
      intro A B C hAF hA0 hBF hB0 hCF hC0 hAC hBC
      by_contra hAB
      have hcard5 : ({F, opp 0, A, B, C} : Finset Q.Face).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [(hopp_ne_F 0).symm, hAF.symm, hBF.symm, hCF.symm]),
          Finset.card_insert_of_notMem (by simp [hA0.symm, hB0.symm, hC0.symm]),
          Finset.card_insert_of_notMem (by simp [hAB, hAC]),
          Finset.card_insert_of_notMem (by simp [hBC]),
          Finset.card_singleton]
      have hle4 : ({F, opp 0, A, B, C} : Finset Q.Face).card ≤ 4 := by
        calc _ ≤ (Finset.univ : Finset Q.Face).card := Finset.card_le_card (Finset.subset_univ _)
          _ = Nat.card Q.Face := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
          _ = 4 := hF4
      omega
    have hnot_three : ∀ {i₁ i₂ i₃ : Fin 6}, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
        opp i₁ = opp i₂ → opp i₁ = opp i₃ → False := by
      intro i₁ i₂ i₃ h12 h13 h23 heq12 heq13
      have hc := hopp_card (hopp_ne_F i₁)
      have hsub : ({i₁, i₂, i₃} : Finset (Fin 6)) ⊆ Finset.univ.filter fun i : Fin 6 => opp i = opp i₁ := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hi with rfl | rfl | rfl
        · rfl
        · exact heq12.symm
        · exact heq13.symm
      have hc3 : ({i₁, i₂, i₃} : Finset (Fin 6)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      have hle := Finset.card_le_card hsub
      omega
    fin_cases b
    · exact hb0 rfl
    · exact hopp_adj_ne 0 hopp_b.symm
    · -- `b = 2`: `opp 1, opp 3, opp 4, opp 5` avoid `F` and `opp 0`.
      have hne0 : ∀ i : Fin 6, i ≠ 0 → i ≠ 2 → opp i ≠ opp 0 := fun i h0 h2 heq => by
        rcases hpair i heq with rfl | rfl <;> contradiction
      have h35 : opp 3 = opp 5 := hS2_eq (hopp_ne_F 3) (hne0 3 (by decide) (by decide))
        (hopp_ne_F 5) (hne0 5 (by decide) (by decide))
        (hopp_ne_F 4) (hne0 4 (by decide) (by decide))
        (hopp_adj_ne 3) (hopp_adj_ne 4).symm
      have h1_eq : opp 1 = opp 3 := hS2_eq (hopp_ne_F 1) (hne0 1 (by decide) (by decide))
        (hopp_ne_F 3) (hne0 3 (by decide) (by decide))
        (hopp_ne_F 4) (hne0 4 (by decide) (by decide))
        (hall 1) (hopp_adj_ne 3)
      exact hnot_three (i₁ := 1) (i₂ := 3) (i₃ := 5) (by decide) (by decide) (by decide)
        h1_eq (h1_eq.trans h35)
    · exact hall 0 hopp_b.symm
    · -- `b = 4`: `opp 1, opp 2, opp 3, opp 5` avoid `F` and `opp 0`.
      have hne0 : ∀ i : Fin 6, i ≠ 0 → i ≠ 4 → opp i ≠ opp 0 := fun i h0 h4 heq => by
        rcases hpair i heq with rfl | rfl <;> contradiction
      have h13 : opp 1 = opp 3 := hS2_eq (hopp_ne_F 1) (hne0 1 (by decide) (by decide))
        (hopp_ne_F 3) (hne0 3 (by decide) (by decide))
        (hopp_ne_F 2) (hne0 2 (by decide) (by decide))
        (hopp_adj_ne 1) (hopp_adj_ne 2).symm
      have h5_eq : opp 5 = opp 1 := hS2_eq (hopp_ne_F 5) (hne0 5 (by decide) (by decide))
        (hopp_ne_F 1) (hne0 1 (by decide) (by decide))
        (hopp_ne_F 2) (hne0 2 (by decide) (by decide))
        (hall 2).symm (hopp_adj_ne 1)
      exact hnot_three (i₁ := 1) (i₂ := 3) (i₃ := 5) (by decide) (by decide) (by decide)
        h13 h5_eq.symm
    · have h50 := hopp_adj_ne 5
      exact h50 (by simpa using hopp_b)
  -- Apply `pgl2_7_half_turn_inversion` to `sJ` and `h = sF ^ 3`.
  rcases hex_opp with ⟨k, hkk3⟩
  set J : Q.Face := opp k
  have hJF : J ≠ F := hopp_ne_F k
  set sJ : Equiv.Perm Q.Vertex := Q.turnVertex J
  set h : Equiv.Perm Q.Vertex := sF ^ 3
  have hkk3' : opp (k + 3) = J := hkk3.symm
  have hkne : k ≠ k + 3 := by fin_cases k <;> decide
  have hopp_J_eq : ∀ i : Fin 6, opp i = J ↔ i = k ∨ i = k + 3 := by
    have hc := hopp_card hJF
    have hsub : ({k, k + 3} : Finset (Fin 6)) ⊆ Finset.univ.filter fun i : Fin 6 => opp i = J := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hi with rfl | rfl
      · rfl
      · exact hkk3'
    have hc2 : ({k, k + 3} : Finset (Fin 6)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hkne]), Finset.card_singleton]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro i
    constructor
    · intro hi
      have hmem : i ∈ ({k, k + 3} : Finset (Fin 6)) :=
        heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      simpa using hmem
    · rintro (rfl | rfl)
      · rfl
      · exact hkk3'
  have hfix1 : sJ (vk (k + 2).val) = vk (k + 2).val := by
    by_contra hm
    change Q.turnVertex J (vk (k + 2).val) ≠ vk (k + 2).val at hm
    rw [hJ_on_vk hJF (k + 2), hopp_J_eq, hopp_J_eq] at hm
    fin_cases k <;> exact (by revert hm; decide)
  have hfix2 : sJ (vk (k + 5).val) = vk (k + 5).val := by
    by_contra hm
    change Q.turnVertex J (vk (k + 5).val) ≠ vk (k + 5).val at hm
    rw [hJ_on_vk hJF (k + 5), hopp_J_eq, hopp_J_eq] at hm
    fin_cases k <;> exact (by revert hm; decide)
  have hfix_ne : vk (k + 2).val ≠ vk (k + 5).val := fun heq => by
    have := hvk_inj heq
    fin_cases k <;> simp at this
  have hfix_all : ∀ v : Q.Vertex, sJ v = v → v = vk (k + 2).val ∨ v = vk (k + 5).val := by
    have hc : (Finset.univ.filter fun v : Q.Vertex => sJ v = v).card = 2 := by
      rw [Q.card_fixed_turnVertex J, hV8, h6 J]
    have hsub : ({vk (k + 2).val, vk (k + 5).val} : Finset Q.Vertex) ⊆
        Finset.univ.filter fun v : Q.Vertex => sJ v = v := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with rfl | rfl
      · exact hfix1
      · exact hfix2
    have hc2 : ({vk (k + 2).val, vk (k + 5).val} : Finset Q.Vertex).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hfix_ne]), Finset.card_singleton]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro v hv
    have hmem : v ∈ ({vk (k + 2).val, vk (k + 5).val} : Finset Q.Vertex) :=
      heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    simpa using hmem
  have hh_vk : ∀ i : Fin 6, h (vk i.val) = vk (i + 3).val := fun i => hvk_pow 3 i
  have hh_inv : h⁻¹ = h := by
    apply inv_eq_of_mul_eq_one_right
    dsimp [h]; rw [← pow_add]; exact hsF_pow6
  have hsJ_ord : orderOf sJ = 6 := by
    rw [orderOf_eq_card_support_of_isCycle (Q.turnVertex_isCycle J),
      Q.card_support_turnVertex J, h6 J]
  have hsJ_mem : sJ ∈ vertexMoveGroup Q := Subgroup.subset_closure ⟨J, rfl⟩
  have hh_mem : h ∈ vertexMoveGroup Q :=
    Subgroup.pow_mem (vertexMoveGroup Q) (Subgroup.subset_closure ⟨F, rfl⟩) 3
  have hconj_e : e.permCongr h * e.permCongr sJ * (e.permCongr h)⁻¹ = (e.permCongr sJ)⁻¹ := by
    refine pgl2_7_half_turn_inversion (e.permCongr sJ) (e.permCongr h) (he sJ hsJ_mem)
      (he h hh_mem) ?_ ?_ ?_
    · change orderOf (permCongrMulEquiv e sJ) = 6
      rw [MulEquiv.orderOf_eq, hsJ_ord]
    · have hcard : (Finset.univ.filter fun v : Q.Vertex => sJ v = v).card = 2 := by
        rw [Q.card_fixed_turnVertex J, hV8, h6 J]
      rw [← hcard]
      refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [Equiv.permCongr_apply] at hx
        exact e.injective (by simpa using hx)
      · intro x₁ _ x₂ _ h; exact e.symm.injective h
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨e v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Equiv.permCongr_apply, hv]⟩,
          Equiv.symm_apply_apply e v⟩
    · intro x y hx hy hxy
      simp only [Equiv.permCongr_apply] at hx hy ⊢
      have hvx : sJ (e.symm x) = e.symm x := e.injective (by simpa using hx)
      have hvy : sJ (e.symm y) = e.symm y := e.injective (by simpa using hy)
      have hvne : e.symm x ≠ e.symm y := fun heq => hxy (e.symm.injective heq)
      rcases hfix_all (e.symm x) hvx with h1 | h1 <;> rcases hfix_all (e.symm y) hvy with h2 | h2
      · exact (hvne (h1.trans h2.symm)).elim
      · constructor
        · rw [h1, hh_vk, show (k + 2 + 3 : Fin 6) = k + 5 by fin_cases k <;> decide, ← h2,
            Equiv.apply_symm_apply]
        · rw [h2, hh_vk, show (k + 5 + 3 : Fin 6) = k + 2 by fin_cases k <;> decide, ← h1,
            Equiv.apply_symm_apply]
      · constructor
        · rw [h1, hh_vk, show (k + 5 + 3 : Fin 6) = k + 2 by fin_cases k <;> decide, ← h2,
            Equiv.apply_symm_apply]
        · rw [h2, hh_vk, show (k + 2 + 3 : Fin 6) = k + 5 by fin_cases k <;> decide, ← h1,
            Equiv.apply_symm_apply]
      · exact (hvne (h1.trans h2.symm)).elim
  have hconj : h * sJ * h⁻¹ = sJ⁻¹ := (permCongrMulEquiv e).injective (by
    simp only [map_mul, map_inv]
    exact hconj_e)
  -- Compute `sJ` directly on the two shared edges `k` and `k + 3`.
  have hsJ_edge : ∀ i : Fin 6, opp i = J → sJ (vk (i + 1).val) = vk i.val := by
    intro i hi
    have hv_rev : Q.vertexOf (Q.rev (dk i.val)) = vk (i + 1).val := by
      rw [← Q.vertexOf_faceNext_eq_vertexOf_rev, hdk_step i]
    rw [← hv_rev]
    dsimp [sJ]
    rw [Q.turnVertex_apply_of_faceOf hi]
    have hrot : Q.faceNext (Q.rev (dk i.val)) = Q.rot (dk i.val) := rfl
    rw [hrot, Q.vertexOf_rot]
  have hsJ1 : sJ (vk (k + 1).val) = vk k.val := hsJ_edge k rfl
  have hsJ4 : sJ (vk (k + 4).val) = vk (k + 3).val := by
    have := hsJ_edge (k + 3) hkk3'
    simpa [add_assoc] using this
  -- Evaluate `h * sJ * h⁻¹ = sJ⁻¹` at `vk (k + 4).val`.
  have heval := congrArg (fun p : Equiv.Perm Q.Vertex => p (vk (k + 4).val)) hconj
  rw [hh_inv] at heval
  change h (sJ (h (vk (k + 4).val))) = sJ⁻¹ (vk (k + 4).val) at heval
  rw [hh_vk, show (k + 4 + 3 : Fin 6) = k + 1 by fin_cases k <;> decide, hsJ1, hh_vk] at heval
  have hsJ3 : sJ (vk (k + 3).val) = vk (k + 4).val := by
    rw [heval]
    exact Equiv.apply_symm_apply sJ _
  have hsq_fix : (sJ ^ 2) (vk (k + 4).val) = vk (k + 4).val := by
    rw [pow_two, Equiv.Perm.mul_apply, hsJ4, hsJ3]
  have hmov4 : sJ (vk (k + 4).val) ≠ vk (k + 4).val := by
    rw [hsJ4]
    intro heq
    have := hvk_inj heq
    fin_cases k <;> simp at this
  exact isCycle_pow_apply_ne_self (Q.turnVertex_isCycle J) hmov4 (by omega)
    (by rw [hsJ_ord]; omega) hsq_fix

/-! ### Degree-4 Preprimitive Groups Contain `A₄` -/

private def v4Fin4 : Fin 3 → Equiv.Perm (Fin 4)
  | ⟨0, _⟩ => Equiv.swap 0 1 * Equiv.swap 2 3
  | ⟨1, _⟩ => Equiv.swap 0 2 * Equiv.swap 1 3
  | ⟨2, _⟩ => Equiv.swap 0 3 * Equiv.swap 1 2

private def pairActFn (g : Equiv.Perm (Fin 4)) (j : Fin 3) : Fin 3 :=
  if g * v4Fin4 j * g⁻¹ = v4Fin4 0 then 0
  else if g * v4Fin4 j * g⁻¹ = v4Fin4 1 then 1
  else 2

private lemma v4Fin4_inj : Function.Injective v4Fin4 := by
  intro i j hij
  revert i j hij; decide

private lemma pairActFn_conj (g : Equiv.Perm (Fin 4)) (j : Fin 3) :
    g * v4Fin4 j * g⁻¹ = v4Fin4 (pairActFn g j) := by
  revert g j; decide

private lemma pairActFn_mul (g₁ g₂ : Equiv.Perm (Fin 4)) (j : Fin 3) :
    pairActFn (g₁ * g₂) j = pairActFn g₁ (pairActFn g₂ j) := by
  apply v4Fin4_inj
  rw [← pairActFn_conj (g₁ * g₂) j, ← pairActFn_conj g₁ (pairActFn g₂ j),
    ← pairActFn_conj g₂ j]
  simp only [mul_inv_rev, mul_assoc]

private lemma pairActFn_one (j : Fin 3) : pairActFn 1 j = j := by
  revert j; decide

private def pairAct : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3) where
  toFun g :=
    { toFun := pairActFn g
      invFun := pairActFn g⁻¹
      left_inv := fun j => by rw [← pairActFn_mul, inv_mul_cancel, pairActFn_one]
      right_inv := fun j => by rw [← pairActFn_mul, mul_inv_cancel, pairActFn_one] }
  map_one' := Equiv.Perm.ext pairActFn_one
  map_mul' g₁ g₂ := Equiv.Perm.ext (pairActFn_mul g₁ g₂)

private lemma pairActFn_fix_block_prop (g : Equiv.Perm (Fin 4)) (j : Fin 3) :
    pairActFn g j = j →
      (g 0 = 0 ∨ g 0 = j.succ) ∧ (g j.succ = 0 ∨ g j.succ = j.succ) ∨
      (g 0 ≠ 0 ∧ g 0 ≠ j.succ ∧ g j.succ ≠ 0 ∧ g j.succ ≠ j.succ) := by
  revert g j; decide

private lemma alternatingGroup_fin4_sq (σ : Equiv.Perm (Fin 4)) :
    Equiv.Perm.sign σ = 1 → ∃ x : Equiv.Perm (Fin 4), x ^ 2 = σ := by
  revert σ; decide

private lemma fin3_perm_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ := by
  have h01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; exact (by decide : (0 : Fin 3) ≠ 1) this
  have h02 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; exact (by decide : (0 : Fin 3) ≠ 2) this
  have h12 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; exact (by decide : (1 : Fin 3) ≠ 2) this
  have hmk : ∀ τ : Equiv.Perm (Fin 3), σ 0 = τ 0 → σ 1 = τ 1 → σ 2 = τ 2 → σ = τ := by
    intro τ e0 e1 e2
    apply Equiv.Perm.ext
    intro i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  rcases (show σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 by omega) with e0 | e0 | e0 <;>
    rcases (show σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 by omega) with e1 | e1 | e1 <;>
    rcases (show σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2 by omega) with e2 | e2 | e2
  all_goals
    try (exfalso; first | exact h01 (e0.trans e1.symm) | exact h02 (e0.trans e2.symm) |
      exact h12 (e1.trans e2.symm))
  · exact Or.inl (hmk 1 e0 e1 e2)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hmk (Equiv.swap 1 2) e0 e1 e2))))
  · exact Or.inr (Or.inl (hmk (Equiv.swap 0 1) e0 e1 e2))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmk (Equiv.swap 0 1 * Equiv.swap 1 2) e0 e1 e2)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmk (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ e0 e1 e2)))))
  · exact Or.inr (Or.inr (Or.inl (hmk (Equiv.swap 0 2) e0 e1 e2)))

private lemma subgroup_fin3_card_dvd_three (K : Subgroup (Equiv.Perm (Fin 3)))
    (hnofix : ∀ j : Fin 3, ∃ σ ∈ K, σ j ≠ j) : 3 ∣ Nat.card K := by
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hc_ord : orderOf c = 3 := by
    have hpow3 : c ^ 3 = 1 := by decide
    have h1 : c ≠ 1 := by decide
    have h2 : c ^ 2 ≠ 1 := by decide
    have hdvd : orderOf c ∣ 3 := orderOf_dvd_of_pow_eq_one hpow3
    have hpos : 0 < orderOf c := (isOfFinOrder_of_finite c).orderOf_pos
    have hne1 : orderOf c ≠ 1 := fun h => h1 (by rw [← pow_one c, ← h, pow_orderOf_eq_one])
    have hne2 : orderOf c ≠ 2 := fun h => h2 (by rw [← h, pow_orderOf_eq_one])
    have hle : orderOf c ≤ 3 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hc_mem : c ∈ K := by
    rcases hnofix 0 with ⟨σ₁, hσ₁, h0⟩
    rcases fin3_perm_cases σ₁ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h0 rfl).elim
    · -- `σ₁ = swap 0 1`, fixes `2`.
      rcases hnofix 2 with ⟨σ₂, hσ₂, h2⟩
      rcases fin3_perm_cases σ₂ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (h2 rfl).elim
      · exact (h2 (by decide)).elim
      · have hprod : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 = c⁻¹ := by decide
        have hcc : c = (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2)⁻¹ := by rw [hprod, inv_inv]
        exact hcc ▸ K.inv_mem (K.mul_mem hσ₁ hσ₂)
      · have hprod : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = c := rfl
        exact hprod ▸ K.mul_mem hσ₁ hσ₂
      · exact hσ₂
      · have hcc : c = ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹)⁻¹ := (inv_inv c).symm
        exact hcc ▸ K.inv_mem hσ₂
    · -- `σ₁ = swap 0 2`, fixes `1`.
      rcases hnofix 1 with ⟨σ₂, hσ₂, h1⟩
      rcases fin3_perm_cases σ₂ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (h1 rfl).elim
      · have hprod : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 = c := by decide
        exact hprod ▸ K.mul_mem hσ₁ hσ₂
      · exact (h1 (by decide)).elim
      · have hprod : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2 = c⁻¹ := by decide
        have hcc : c = (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2)⁻¹ := by rw [hprod, inv_inv]
        exact hcc ▸ K.inv_mem (K.mul_mem hσ₁ hσ₂)
      · exact hσ₂
      · have hcc : c = ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹)⁻¹ := (inv_inv c).symm
        exact hcc ▸ K.inv_mem hσ₂
    · exact (h0 (by decide)).elim
    · exact hσ₁
    · have hcc : c = ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹)⁻¹ := (inv_inv c).symm
      exact hcc ▸ K.inv_mem hσ₁
  have hdvd : orderOf (⟨c, hc_mem⟩ : K) ∣ Nat.card K := orderOf_dvd_natCard _
  have hord_sub : orderOf (⟨c, hc_mem⟩ : K) = 3 := by
    rw [Subgroup.orderOf_mk, hc_ord]
  rwa [hord_sub] at hdvd

private lemma card_dvd_card_of_pretransitive {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (H : Subgroup (Equiv.Perm α)) [MulAction.IsPretransitive H α] :
    Fintype.card α ∣ Nat.card H := by
  rcases ‹Nonempty α› with ⟨x₀⟩
  let f : H → α := fun g => g.1 x₀
  let s := (Finset.univ.filter fun g : H => f g = x₀).card
  have hfib : ∀ y : α, (Finset.univ.filter fun g : H => f g = y).card = s := by
    intro y
    rcases MulAction.exists_smul_eq H x₀ y with ⟨h, rfl⟩
    refine Finset.card_bij (fun g _ => h⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hg ⊢
      change h.1⁻¹ (g.1 x₀) = x₀
      rw [hg]
      exact Equiv.symm_apply_apply h.1 x₀
    · intro g₁ _ g₂ _ heq; exact mul_left_cancel heq
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hg
      refine ⟨h * g, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      change h.1 (g.1 x₀) = h.1 x₀
      rw [hg]
  have hpart := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ, hfib, Finset.sum_const, smul_eq_mul] at hpart
  rw [Nat.card_eq_fintype_card, hpart]
  exact dvd_mul_right _ _

private lemma alternatingGroup_le_of_isPreprimitive_fin4 (H : Subgroup (Equiv.Perm (Fin 4)))
    (hprim : MulAction.IsPreprimitive H (Fin 4)) :
    alternatingGroup (Fin 4) ≤ H := by
  let : MulAction.IsPretransitive H (Fin 4) := hprim.toIsPretransitive
  -- `pairAct` restricted to `H` fixes no `j : Fin 3`.
  have hnofix : ∀ j : Fin 3, ∃ σ ∈ (pairAct.comp H.subtype).range, σ j ≠ j := by
    intro j
    by_contra hall
    push Not at hall
    have hfix : ∀ g : H, pairActFn g.1 j = j := fun g => hall (pairAct g.1) ⟨g, rfl⟩
    let B : Set (Fin 4) := {0, j.succ}
    have hB_block : MulAction.IsBlock H B := by
      have hmove : ∀ g : H, g • B = B ∨ Disjoint (g • B) B := by
        intro g
        rcases pairActFn_fix_block_prop g.1 j (hfix g) with ⟨h0, hj⟩ | ⟨h00, h0j, hj0, hjj⟩
        · left
          ext x
          simp only [Set.mem_smul_set, B, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨y, rfl | rfl, rfl⟩
            · exact h0
            · exact hj
          · rintro (rfl | rfl)
            · rcases h0 with h00 | h0j
              · exact ⟨0, Or.inl rfl, h00⟩
              · rcases hj with hj0 | hjj
                · exact ⟨j.succ, Or.inr rfl, hj0⟩
                · exact ((Fin.succ_ne_zero j) (g.1.injective (hjj.trans h0j.symm))).elim
            · rcases h0 with h00 | h0j
              · rcases hj with hj0 | hjj
                · exact ((Fin.succ_ne_zero j) (g.1.injective (hj0.trans h00.symm))).elim
                · exact ⟨j.succ, Or.inr rfl, hjj⟩
              · exact ⟨0, Or.inl rfl, h0j⟩
        · right
          rw [Set.disjoint_left]
          rintro x ⟨y, hy, rfl⟩ hx
          simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hy hx
          rcases hy with rfl | rfl <;> rcases hx with hx | hx
          · exact h00 hx
          · exact h0j hx
          · exact hj0 hx
          · exact hjj hx
      intro g₁ g₂ hne
      rcases hmove (g₂⁻¹ * g₁) with heq | hdisj
      · exfalso
        apply hne
        calc g₁ • B = g₂ • ((g₂⁻¹ * g₁) • B) := by rw [← mul_smul, mul_inv_cancel_left]
          _ = g₂ • B := by rw [heq]
      · rw [Set.disjoint_left] at hdisj ⊢
        intro x hx1 hx2
        have h1 : g₂⁻¹ • x ∈ (g₂⁻¹ * g₁) • B := by
          rw [mul_smul]; exact Set.smul_mem_smul_set hx1
        have h2 : g₂⁻¹ • x ∈ B := by
          rcases hx2 with ⟨b, hb, rfl⟩
          simpa using hb
        exact hdisj h1 h2
    have htriv : B.Subsingleton ∨ B = Set.univ := hprim.isTrivialBlock_of_isBlock hB_block
    rcases htriv with hsub | huniv
    · exact (Fin.succ_ne_zero j) (hsub (Set.mem_insert_of_mem 0 rfl) (Set.mem_insert 0 _))
    · have hex : ∃ x : Fin 4, x ∉ B := by
        fin_cases j
        · exact ⟨2, by simp [B]⟩
        · exact ⟨1, by simp [B]⟩
        · exact ⟨1, by simp [B]⟩
      rcases hex with ⟨x, hx⟩
      exact hx (huniv.symm ▸ Set.mem_univ x)
  have h3_range : 3 ∣ Nat.card (pairAct.comp H.subtype).range :=
    subgroup_fin3_card_dvd_three _ hnofix
  have hrange_dvd : Nat.card (pairAct.comp H.subtype).range ∣ Nat.card H := by
    have heq := QuotientGroup.quotientKerEquivRange (pairAct.comp H.subtype)
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (pairAct.comp H.subtype).ker
    rw [Nat.card_congr heq.toEquiv] at hlag
    exact ⟨Nat.card (pairAct.comp H.subtype).ker, hlag⟩
  have h3_dvd : 3 ∣ Nat.card H := h3_range.trans hrange_dvd
  have h4_dvd : 4 ∣ Nat.card H := by
    simpa [Fintype.card_fin] using card_dvd_card_of_pretransitive H
  have h12_dvd : 12 ∣ Nat.card H :=
    (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd h3_dvd h4_dvd
  have hpos : 0 < Nat.card H := Nat.card_pos_iff.mpr ⟨⟨1⟩, inferInstance⟩
  have hcard_ge12 : 12 ≤ Nat.card H := Nat.le_of_dvd hpos h12_dvd
  have hmul : H.index * Nat.card H = 24 := by
    have h := H.index_mul_card
    have hS4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    omega
  have hind_le2 : H.index ≤ 2 := by nlinarith
  have hind_pos : 0 < H.index := by nlinarith
  rcases (by omega : H.index = 1 ∨ H.index = 2) with h1 | h2
  · have htop : H = ⊤ := Subgroup.index_eq_one.mp h1
    rw [htop]
    exact le_top
  · -- Any subgroup of index 2 contains every square `x ^ 2`.
    have hsq_mem : ∀ x : Equiv.Perm (Fin 4), x ^ 2 ∈ H := by
      intro x
      by_cases hx : x ∈ H
      · rw [pow_two]; exact H.mul_mem hx hx
      · have hqcard : Fintype.card (Equiv.Perm (Fin 4) ⧸ H) = 2 := by
          rw [← Nat.card_eq_fintype_card]; exact h2
        let q0 : Equiv.Perm (Fin 4) ⧸ H := (1 : Equiv.Perm (Fin 4))
        let q1 : Equiv.Perm (Fin 4) ⧸ H := x
        have hq01 : q0 ≠ q1 := by
          intro h
          have hmem : (1 : Equiv.Perm (Fin 4))⁻¹ * x ∈ H := QuotientGroup.eq.mp h
          simpa using hx hmem
        have huniv2 : ({q0, q1} : Finset (Equiv.Perm (Fin 4) ⧸ H)) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_insert_of_notMem (by simp [hq01]), Finset.card_singleton, hqcard]
        have hq2_mem : ((x ^ 2 : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) ⧸ H) ∈
            ({q0, q1} : Finset (Equiv.Perm (Fin 4) ⧸ H)) := by
          rw [huniv2]; exact Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq2_mem
        rcases hq2_mem with hq | hq
        · have hmem : (x ^ 2)⁻¹ * (1 : Equiv.Perm (Fin 4)) ∈ H := QuotientGroup.eq.mp hq
          simpa using H.inv_mem hmem
        · exfalso
          have hmem : (x ^ 2)⁻¹ * x ∈ H := QuotientGroup.eq.mp hq
          have heq : (x ^ 2)⁻¹ * x = x⁻¹ := by
            rw [pow_two, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
          rw [heq] at hmem
          exact hx (by simpa using H.inv_mem hmem)
    intro σ hσ
    rw [Equiv.Perm.mem_alternatingGroup] at hσ
    rcases alternatingGroup_fin4_sq σ hσ with ⟨x, rfl⟩
    exact hsq_mem x

private lemma isPreprimitive_map_permCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (H : Subgroup (Equiv.Perm α)) (e : α ≃ β)
    (hprim : MulAction.IsPreprimitive H α) :
    MulAction.IsPreprimitive (H.map (permCongrMulEquiv e).toMonoidHom) β := by
  let H' := H.map (permCongrMulEquiv e).toMonoidHom
  let : MulAction.IsPretransitive H α := hprim.toIsPretransitive
  have htrans : MulAction.IsPretransitive H' β := by
    refine ⟨fun y₁ y₂ => ?_⟩
    rcases MulAction.exists_smul_eq H (e.symm y₁) (e.symm y₂) with ⟨g, hg⟩
    refine ⟨⟨e.permCongr g.1, ⟨g.1, g.2, rfl⟩⟩, ?_⟩
    change e.permCongr g.1 y₁ = y₂
    rw [Equiv.permCongr_apply]
    have hg' : g.1 (e.symm y₁) = e.symm y₂ := hg
    rw [hg', Equiv.apply_symm_apply]
  refine ⟨fun {B} hB => ?_⟩
  let A : Set α := e ⁻¹' B
  have hA_smul : ∀ g : H, e '' (g • A) = (⟨e.permCongr g.1, ⟨g.1, g.2, rfl⟩⟩ : H') • B := by
    intro g
    ext y
    constructor
    · rintro ⟨x, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨e a, ha, ?_⟩
      change e.permCongr g.1 (e a) = e (g.1 a)
      simp [Equiv.permCongr_apply]
    · rintro ⟨b, hb, rfl⟩
      refine ⟨g.1 (e.symm b), ⟨e.symm b, ?_, rfl⟩, ?_⟩
      · simpa [A] using hb
      · change e (g.1 (e.symm b)) = e.permCongr g.1 b
        simp [Equiv.permCongr_apply]
  have hA_block : MulAction.IsBlock H A := by
    intro g₁ g₂ hne
    have hne' : (⟨e.permCongr g₁.1, ⟨g₁.1, g₁.2, rfl⟩⟩ : H') • B ≠
        (⟨e.permCongr g₂.1, ⟨g₂.1, g₂.2, rfl⟩⟩ : H') • B := by
      rw [← hA_smul g₁, ← hA_smul g₂]
      intro heq
      exact hne (Set.image_injective.mpr e.injective heq)
    have hdisj := hB hne'
    rw [← hA_smul g₁, ← hA_smul g₂] at hdisj
    rw [Set.disjoint_left] at hdisj ⊢
    intro x hx1 hx2
    exact hdisj (Set.mem_image_of_mem e hx1) (Set.mem_image_of_mem e hx2)
  have hAtriv : A.Subsingleton ∨ A = Set.univ := hprim.isTrivialBlock_of_isBlock hA_block
  rcases hAtriv with hsub | huniv
  · left
    intro y₁ hy₁ y₂ hy₂
    have h := hsub (show e.symm y₁ ∈ A by simpa [A] using hy₁)
      (show e.symm y₂ ∈ A by simpa [A] using hy₂)
    exact e.symm.injective h
  · right
    ext y
    simp only [Set.mem_univ, iff_true]
    have h : e.symm y ∈ A := huniv.symm ▸ Set.mem_univ _
    simpa [A] using h

private lemma alternatingGroup_le_of_isPreprimitive_card_four {α : Type*}
    [Fintype α] [DecidableEq α] (H : Subgroup (Equiv.Perm α))
    (hcard : Fintype.card α = 4) (hprim : MulAction.IsPreprimitive H α) :
    alternatingGroup α ≤ H := by
  let e : α ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  have hprim' : MulAction.IsPreprimitive (H.map (permCongrMulEquiv e).toMonoidHom) (Fin 4) :=
    isPreprimitive_map_permCongr H e hprim
  have hle' := alternatingGroup_le_of_isPreprimitive_fin4 _ hprim'
  intro σ hσ
  have hσ' : e.permCongr σ ∈ alternatingGroup (Fin 4) := by
    rw [Equiv.Perm.mem_alternatingGroup] at hσ ⊢
    rw [Equiv.Perm.sign_permCongr]
    exact hσ
  rcases hle' hσ' with ⟨τ, hτH, hτeq⟩
  have hστ : τ = σ := (permCongrMulEquiv e).injective hτeq
  exact hστ ▸ hτH

/-! ### Applying Jones's Cycle Theorem to Vertex and Edge Move Groups -/

private lemma exists_shortest_face {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) :
    ∃ F₀ : Q.Face,
      (∀ F : Q.Face, Q.faceLength F₀ ≤ Q.faceLength F) ∧
      Nat.card Q.Face * Q.faceLength F₀ ≤ 3 * Nat.card Q.Vertex := by
  have hne : (Finset.univ : Finset Q.Face).Nonempty := by
    rcases Q.nonempty_face with ⟨F⟩
    exact ⟨F, Finset.mem_univ F⟩
  rcases Finset.exists_min_image Finset.univ Q.faceLength hne with ⟨F₀, _, hmin⟩
  refine ⟨F₀, fun F => hmin F (Finset.mem_univ F), ?_⟩
  have hsum : ∑ F : Q.Face, Q.faceLength F₀ ≤ ∑ F : Q.Face, Q.faceLength F :=
    Finset.sum_le_sum fun F _ => hmin F (Finset.mem_univ F)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    Q.sum_faceLength, Q.card_darts_eq_three_mul_vertex] at hsum
  exact hsum

/-- On any minimal base quotient `Q` with at least four faces, the edge position group contains
the alternating group `A_m`. -/
theorem edgeMoveGroup_ge_alternating (hJones : JonesCycleTheorem)
    {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) (hf : 4 ≤ Nat.card Q.Face)
    (hmin : ∀ (n' d' : ℕ) (Q' : OrientedCubicMap (Fin n')) (π' : DQ → Fin n'),
      IsMapCovering Q Q' π' d' → d' = 1) :
    alternatingGroup Q.Edge ≤ edgeMoveGroup Q := by
  have hprim := quotient_edge_preprimitive Q hf hmin
  rcases exists_shortest_face Q with ⟨F₀, _, hshort⟩
  have hn4 : 4 ≤ Nat.card Q.Vertex := Q.four_le_card_vertex_of_four_le_face hf
  have h32 := Q.three_mul_vertex_eq_two_mul_edge
  have h4p : 4 * Q.faceLength F₀ ≤ 2 * Nat.card Q.Edge := by
    calc 4 * Q.faceLength F₀ ≤ Nat.card Q.Face * Q.faceLength F₀ := Nat.mul_le_mul_right _ hf
      _ ≤ 3 * Nat.card Q.Vertex := hshort
      _ = 2 * Nat.card Q.Edge := h32
  have hfix : 3 ≤ (Finset.univ.filter fun e : Q.Edge => Q.turnEdge F₀ e = e).card := by
    rw [Q.card_fixed_turnEdge F₀]
    omega
  exact hJones.1 (edgeMoveGroup Q) hprim (Q.turnEdge F₀)
    (Subgroup.subset_closure ⟨F₀, rfl⟩) (Q.turnEdge_isCycle F₀) hfix

/-- On any minimal base quotient `Q` with at least four faces, the vertex position group contains
the alternating group `A_n`. -/
theorem vertexMoveGroup_ge_alternating (hJones : JonesCycleTheorem)
    {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) (hf : 4 ≤ Nat.card Q.Face)
    (hmin : ∀ (n' d' : ℕ) (Q' : OrientedCubicMap (Fin n')) (π' : DQ → Fin n'),
      IsMapCovering Q Q' π' d' → d' = 1) :
    alternatingGroup Q.Vertex ≤ vertexMoveGroup Q := by
  have hprim := quotient_vertex_preprimitive Q hf hmin
  have hn4 : 4 ≤ Nat.card Q.Vertex := Q.four_le_card_vertex_of_four_le_face hf
  rcases Q.cubic_euler with ⟨heul_le, heul_dvd⟩
  rcases exists_shortest_face Q with ⟨F₀, hF₀_min, hshort⟩
  by_cases hn_eq4 : Nat.card Q.Vertex = 4
  · rw [Nat.card_eq_fintype_card] at hn_eq4
    exact alternatingGroup_le_of_isPreprimitive_card_four (vertexMoveGroup Q) hn_eq4 hprim
  · by_cases hf5 : 5 ≤ Nat.card Q.Face
    · have h5p : 5 * Q.faceLength F₀ ≤ 3 * Nat.card Q.Vertex :=
        (Nat.mul_le_mul_right _ hf5).trans hshort
      have hfix : 3 ≤ (Finset.univ.filter fun v : Q.Vertex => Q.turnVertex F₀ v = v).card := by
        rw [Q.card_fixed_turnVertex F₀]
        omega
      exact hJones.1 (vertexMoveGroup Q) hprim (Q.turnVertex F₀)
        (Subgroup.subset_closure ⟨F₀, rfl⟩) (Q.turnVertex_isCycle F₀) hfix
    · have hf4 : Nat.card Q.Face = 4 := by omega
      have h4p : 4 * Q.faceLength F₀ ≤ 3 * Nat.card Q.Vertex := by
        rw [hf4] at hshort; exact hshort
      have h4dvd : 4 ∣ (Nat.card Q.Vertex - 4) := by
        have hsub : Nat.card Q.Vertex + 4 - 2 * Nat.card Q.Face = Nat.card Q.Vertex - 4 := by omega
        rw [hsub] at heul_dvd; exact heul_dvd
      rcases h4dvd with ⟨g, hg⟩
      by_cases hn12 : 12 ≤ Nat.card Q.Vertex
      · have hfix : 3 ≤ (Finset.univ.filter fun v : Q.Vertex => Q.turnVertex F₀ v = v).card := by
          rw [Q.card_fixed_turnVertex F₀]
          omega
        exact hJones.1 (vertexMoveGroup Q) hprim (Q.turnVertex F₀)
          (Subgroup.subset_closure ⟨F₀, rfl⟩) (Q.turnVertex_isCycle F₀) hfix
      · have hn8 : Nat.card Q.Vertex = 8 := by omega
        by_cases hp5 : Q.faceLength F₀ ≤ 5
        · have hfix : 3 ≤ (Finset.univ.filter fun v : Q.Vertex => Q.turnVertex F₀ v = v).card := by
            rw [Q.card_fixed_turnVertex F₀]
            omega
          exact hJones.1 (vertexMoveGroup Q) hprim (Q.turnVertex F₀)
            (Subgroup.subset_closure ⟨F₀, rfl⟩) (Q.turnVertex_isCycle F₀) hfix
        · have hp6 : Q.faceLength F₀ = 6 := by omega
          have hall6 : ∀ F : Q.Face, Q.faceLength F = 6 := by
            have hsum : ∑ F : Q.Face, Q.faceLength F = 24 := by
              rw [Q.sum_faceLength, Q.card_darts_eq_three_mul_vertex, hn8]
            have hge6 : ∀ F : Q.Face, 6 ≤ Q.faceLength F := fun F => hp6 ▸ hF₀_min F
            intro F
            by_contra hne6
            have hgt6 : 7 ≤ Q.faceLength F := by have := hge6 F; omega
            have hsum_ge : ∑ K : Q.Face, (if K = F then 7 else 6) ≤ ∑ K : Q.Face, Q.faceLength K := by
              refine Finset.sum_le_sum fun K _ => ?_
              by_cases hKF : K = F
              · simp only [hKF, ↓reduceIte]; exact hgt6
              · simp only [hKF, ↓reduceIte]; exact hge6 K
            have hsum_eval : ∑ K : Q.Face, (if K = F then 7 else 6) = 25 := by
              rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
              have h1 : (Finset.univ.filter fun K : Q.Face => K = F).card = 1 := by
                have : (Finset.univ.filter fun K : Q.Face => K = F) = {F} := by ext K; simp
                rw [this, Finset.card_singleton]
              have h2 : (Finset.univ.filter fun K : Q.Face => ¬ K = F).card = 3 := by
                have hcomp : (Finset.univ.filter fun K : Q.Face => ¬ K = F) =
                    Finset.univ \ (Finset.univ.filter fun K : Q.Face => K = F) := by ext K; simp
                rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
                  ← Nat.card_eq_fintype_card, hf4, h1]
              rw [h1, h2]
            omega
          have hcard8 : Fintype.card Q.Vertex = 8 := by rw [← Nat.card_eq_fintype_card]; exact hn8
          have hfix2 : (Finset.univ.filter fun v : Q.Vertex => Q.turnVertex F₀ v = v).card = 2 := by
            rw [Q.card_fixed_turnVertex F₀, hn8, hp6]
          rcases hJones.2 (vertexMoveGroup Q) hcard8 hprim (Q.turnVertex F₀)
            (Subgroup.subset_closure ⟨F₀, rfl⟩) (Q.turnVertex_isCycle F₀) hfix2 with hA | ⟨e, he⟩
          · exact hA
          · exact (not_PGL2_7_four_hexagons Q hf4 hn8 hall6 e he).elim

/-! ### Joint Base Position Image `jointMoveGroup Q` -/

/-- Equal-parity subgroup `{(σ, τ) ∈ Sym(α) × Sym(β) | sign σ = sign τ}`. -/
def quotEqualParitySubgroup (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    Subgroup (Equiv.Perm α × Equiv.Perm β) where
  carrier := {p | Equiv.Perm.sign p.1 = Equiv.Perm.sign p.2}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change Equiv.Perm.sign (a.1 * b.1) = Equiv.Perm.sign (a.2 * b.2)
    rw [map_mul, map_mul, ha, hb]
  inv_mem' {a} ha := by
    change Equiv.Perm.sign a.1⁻¹ = Equiv.Perm.sign a.2⁻¹
    rw [map_inv, map_inv, ha]

private lemma two_mul_factorial_lt_factorial_three_half (k : ℕ) (hk : 2 ≤ k) :
    2 * Nat.factorial (2 * k) < Nat.factorial (3 * k) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h2 : Nat.factorial (2 * (k + 1)) = (2 * k + 2) * (2 * k + 1) * Nat.factorial (2 * k) := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have h3 : Nat.factorial (3 * (k + 1)) =
        (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * Nat.factorial (3 * k) := by
      have : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [h2, h3]
    have hcoeff : (2 * k + 2) * (2 * k + 1) ≤ (3 * k + 3) * (3 * k + 2) * (3 * k + 1) := by
      have h1 : (2 * k + 2) * (2 * k + 1) ≤ (3 * k + 3) * (3 * k + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      calc (2 * k + 2) * (2 * k + 1) ≤ (3 * k + 3) * (3 * k + 2) := h1
        _ = (3 * k + 3) * (3 * k + 2) * 1 := (Nat.mul_one _).symm
        _ ≤ (3 * k + 3) * (3 * k + 2) * (3 * k + 1) := Nat.mul_le_mul_left _ (by omega)
    have hpos : 0 < (2 * k + 2) * (2 * k + 1) := by positivity
    calc 2 * ((2 * k + 2) * (2 * k + 1) * Nat.factorial (2 * k))
        = (2 * k + 2) * (2 * k + 1) * (2 * Nat.factorial (2 * k)) := by ring
      _ < (2 * k + 2) * (2 * k + 1) * Nat.factorial (3 * k) := Nat.mul_lt_mul_of_pos_left ih hpos
      _ ≤ (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * Nat.factorial (3 * k) :=
        Nat.mul_le_mul_right _ hcoeff

private lemma two_mul_card_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α]
    (h2 : 2 ≤ Fintype.card α) :
    2 * Nat.card (alternatingGroup α) = Nat.factorial (Fintype.card α) := by
  have hsurj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm α →* ℤˣ) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · rcases Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α) with ⟨a, b, hab⟩
      exact ⟨Equiv.swap a b, Equiv.Perm.sign_swap hab⟩
  have heq := QuotientGroup.quotientKerEquivOfSurjective (Equiv.Perm.sign : Equiv.Perm α →* ℤˣ) hsurj
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (Equiv.Perm.sign : Equiv.Perm α →* ℤˣ).ker
  rw [Nat.card_congr heq.toEquiv] at hlag
  have hker : (Equiv.Perm.sign : Equiv.Perm α →* ℤˣ).ker = alternatingGroup α := rfl
  have hZ : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have hS : Nat.card (Equiv.Perm α) = Nat.factorial (Fintype.card α) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  rw [hker, hZ, hS] at hlag
  exact hlag.symm

private lemma swap_inv_eq {α : Type*} [DecidableEq α] (x y : α) :
    (Equiv.swap x y)⁻¹ = Equiv.swap x y :=
  Equiv.symm_swap x y

private lemma conj_swap {α : Type*} [DecidableEq α] (ρ : Equiv.Perm α) (x y : α) :
    ρ * Equiv.swap x y * ρ⁻¹ = Equiv.swap (ρ x) (ρ y) := by
  ext z
  obtain ⟨w, rfl⟩ := ρ.surjective z
  change ρ (Equiv.swap x y (ρ.symm (ρ w))) = Equiv.swap (ρ x) (ρ y) (ρ w)
  rw [Equiv.symm_apply_apply]
  by_cases hwx : w = x
  · subst hwx; simp
  · by_cases hwy : w = y
    · subst hwy; simp
    · rw [Equiv.swap_apply_of_ne_of_ne hwx hwy,
        Equiv.swap_apply_of_ne_of_ne (fun h => hwx (ρ.injective h)) (fun h => hwy (ρ.injective h))]

private lemma threeCycle_mem_alternating {α : Type*} [Fintype α] [DecidableEq α]
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) :
    Equiv.swap a b * Equiv.swap b c ∈ alternatingGroup α := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hab,
    Equiv.Perm.sign_swap hbc]
  decide

private lemma conj_threeCycle_in_alternating {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Fintype.card α)
    {a₁ b₁ c₁ a₂ b₂ c₂ : α}
    (h1 : a₁ ≠ b₁ ∧ a₁ ≠ c₁ ∧ b₁ ≠ c₁) (h2 : a₂ ≠ b₂ ∧ a₂ ≠ c₂ ∧ b₂ ≠ c₂) :
    ∃ σ : alternatingGroup α,
      σ.1 * (Equiv.swap a₁ b₁ * Equiv.swap b₁ c₁) * σ.1⁻¹ =
        Equiv.swap a₂ b₂ * Equiv.swap b₂ c₂ := by
  -- Build a permutation `τ` mapping `(a₁, b₁, c₁) ↦ (a₂, b₂, c₂)`.
  let τ₁ : Equiv.Perm α := Equiv.swap a₁ a₂
  let τ₂ : Equiv.Perm α := Equiv.swap (τ₁ b₁) b₂ * τ₁
  have hτ₂_a : τ₂ a₁ = a₂ := by
    dsimp [τ₂, τ₁]
    rw [Equiv.swap_apply_left]
    have hne : Equiv.swap a₁ a₂ b₁ ≠ a₂ := fun h => h1.1 (Equiv.swap a₁ a₂ |>.injective (by simpa using h.symm))
    exact Equiv.swap_apply_of_ne_of_ne hne.symm h2.1
  have hτ₂_b : τ₂ b₁ = b₂ := by dsimp [τ₂]; rw [Equiv.swap_apply_left]
  let τ : Equiv.Perm α := Equiv.swap (τ₂ c₁) c₂ * τ₂
  have hτ_a : τ a₁ = a₂ := by
    dsimp [τ]; rw [hτ₂_a]
    have hne : τ₂ c₁ ≠ a₂ := fun h => h1.2.1 (τ₂.injective (h.trans hτ₂_a.symm)).symm
    exact Equiv.swap_apply_of_ne_of_ne hne.symm h2.2.1
  have hτ_b : τ b₁ = b₂ := by
    dsimp [τ]; rw [hτ₂_b]
    have hne : τ₂ c₁ ≠ b₂ := fun h => h1.2.2 (τ₂.injective (h.trans hτ₂_b.symm)).symm
    exact Equiv.swap_apply_of_ne_of_ne hne.symm h2.2.2
  have hτ_c : τ c₁ = c₂ := by dsimp [τ]; rw [Equiv.swap_apply_left]
  -- Pick two distinct elements `x, y ∉ {a₂, b₂, c₂}` to adjust parity if needed.
  have hcard_rest : 2 ≤ (Finset.univ \ ({a₂, b₂, c₂} : Finset α)).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hle3 : ({a₂, b₂, c₂} : Finset α).card ≤ 3 := by
      have hc1 := Finset.card_insert_le a₂ ({b₂, c₂} : Finset α)
      have hc2 := Finset.card_insert_le b₂ ({c₂} : Finset α)
      have hc3 : ({c₂} : Finset α).card = 1 := Finset.card_singleton _
      omega
    omega
  rcases Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ ({a₂, b₂, c₂} : Finset α)).card) with
    ⟨x, hx, y, hy, hxy⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hx hy
  have hconj_eq : ∀ ρ : Equiv.Perm α, ρ a₁ = a₂ → ρ b₁ = b₂ → ρ c₁ = c₂ →
      ρ * (Equiv.swap a₁ b₁ * Equiv.swap b₁ c₁) * ρ⁻¹ = Equiv.swap a₂ b₂ * Equiv.swap b₂ c₂ := by
    intro ρ ha hb hc
    calc ρ * (Equiv.swap a₁ b₁ * Equiv.swap b₁ c₁) * ρ⁻¹
        = (ρ * Equiv.swap a₁ b₁ * ρ⁻¹) * (ρ * Equiv.swap b₁ c₁ * ρ⁻¹) := by
          simp only [mul_assoc, inv_mul_cancel_left]
      _ = Equiv.swap (ρ a₁) (ρ b₁) * Equiv.swap (ρ b₁) (ρ c₁) := by
          rw [conj_swap, conj_swap]
      _ = Equiv.swap a₂ b₂ * Equiv.swap b₂ c₂ := by rw [ha, hb, hc]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hsign | hsign
  · exact ⟨⟨τ, Equiv.Perm.mem_alternatingGroup.mpr hsign⟩, hconj_eq τ hτ_a hτ_b hτ_c⟩
  · let σ : Equiv.Perm α := Equiv.swap x y * τ
    have hσ_even : σ ∈ alternatingGroup α := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hxy, hsign]; decide
    refine ⟨⟨σ, hσ_even⟩, hconj_eq σ ?_ ?_ ?_⟩
    · dsimp [σ]; rw [hτ_a]; exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.1) (Ne.symm hy.1)
    · dsimp [σ]; rw [hτ_b]; exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.2.1) (Ne.symm hy.2.1)
    · dsimp [σ]; rw [hτ_c]; exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.2.2) (Ne.symm hy.2.2)

private lemma alternatingGroup_normal_eq_top {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Fintype.card α) (N : Subgroup (alternatingGroup α)) [hN : N.Normal]
    (hne : N ≠ ⊥) : N = ⊤ := by
  -- Step 1: If `N` contains one 3-cycle, then `N = ⊤`.
  have htop_of_three : ∀ {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      (⟨Equiv.swap a b * Equiv.swap b c, threeCycle_mem_alternating hab hbc⟩ : alternatingGroup α) ∈ N →
      N = ⊤ := by
    intro a b c hab hac hbc hmem
    have hall_three : ∀ {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z),
        (⟨Equiv.swap x y * Equiv.swap y z, threeCycle_mem_alternating hxy hyz⟩ : alternatingGroup α) ∈ N := by
      intro x y z hxy hxz hyz
      rcases conj_threeCycle_in_alternating h5 ⟨hab, hac, hbc⟩ ⟨hxy, hxz, hyz⟩ with ⟨σ, hσ⟩
      have hconj := hN.conj_mem _ hmem σ
      have heq : σ * ⟨Equiv.swap a b * Equiv.swap b c, threeCycle_mem_alternating hab hbc⟩ * σ⁻¹ =
          ⟨Equiv.swap x y * Equiv.swap y z, threeCycle_mem_alternating hxy hyz⟩ :=
        Subtype.ext hσ
      exact heq ▸ hconj
    have hcl : Subgroup.closure {σ : Equiv.Perm α | σ.IsThreeCycle} ≤
        N.map (alternatingGroup α).subtype := by
      rw [Subgroup.closure_le]
      intro τ hτ
      have hτ3 : τ.IsThreeCycle := hτ
      have hcyc : τ.IsCycle := hτ3.isCycle
      have hsupp : τ.support.card = 3 := hτ3.card_support
      have hord : orderOf τ = 3 := by
        rw [orderOf_eq_card_support_of_isCycle hcyc, hsupp]
      rcases hcyc with ⟨x, hx, _⟩
      set y := τ x
      set z := τ y
      have hxy : x ≠ y := Ne.symm hx
      have hyz : y ≠ z := fun h => hxy (τ.injective h)
      have hxz : x ≠ z := fun h =>
        isCycle_pow_apply_ne_self hτ3.isCycle hx (r := 2) (by omega) (by rw [hord]; omega)
          (by rw [pow_two, Equiv.Perm.mul_apply]; exact h.symm)
      have hzx : τ z = x := by
        have h3 : (τ ^ 3) x = x := by
          rw [← hord, pow_orderOf_eq_one]; rfl
        simpa [pow_succ, pow_zero, Equiv.Perm.mul_apply, y, z] using h3
      have hsupp_eq : τ.support = {x, y, z} := by
        have hsub : ({x, y, z} : Finset α) ⊆ τ.support := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [Equiv.Perm.mem_support]
          rcases hw with rfl | rfl | rfl
          · exact hx
          · exact Ne.symm hyz
          · rw [hzx]; exact hxz
        have hc3 : ({x, y, z} : Finset α).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
            Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hτ_eq : τ = Equiv.swap x y * Equiv.swap y z := by
        ext w
        by_cases hwx : w = x
        · rw [hwx]
          change y = Equiv.swap x y (Equiv.swap y z x)
          rw [Equiv.swap_apply_of_ne_of_ne hxy hxz, Equiv.swap_apply_left]
        · by_cases hwy : w = y
          · rw [hwy]
            change z = Equiv.swap x y (Equiv.swap y z y)
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hxz) (Ne.symm hyz)]
          · by_cases hwz : w = z
            · rw [hwz]
              change τ z = Equiv.swap x y (Equiv.swap y z z)
              rw [hzx, Equiv.swap_apply_right, Equiv.swap_apply_right]
            · have hfix : τ w = w := by
                by_contra hmov
                have hmem : w ∈ τ.support := Equiv.Perm.mem_support.mpr hmov
                rw [hsupp_eq] at hmem
                simp [hwx, hwy, hwz] at hmem
              change τ w = Equiv.swap x y (Equiv.swap y z w)
              rw [hfix, Equiv.swap_apply_of_ne_of_ne hwy hwz, Equiv.swap_apply_of_ne_of_ne hwx hwy]
      rw [hτ_eq]
      exact ⟨⟨Equiv.swap x y * Equiv.swap y z, threeCycle_mem_alternating hxy hyz⟩,
        hall_three hxy hxz hyz, rfl⟩
    rw [Equiv.Perm.closure_three_cycles_eq_alternating] at hcl
    apply eq_top_iff.mpr
    intro g _
    rcases hcl g.2 with ⟨g', hg', hval⟩
    have : g' = g := Subtype.ext hval
    exact this ▸ hg'
  -- Helper: commutator `g * t * g⁻¹ * t⁻¹` lies in `N` whenever `g ∈ N` and `t ∈ A_α`.
  have hcomm_mem : ∀ {g : alternatingGroup α}, g ∈ N → ∀ t : alternatingGroup α,
      g * t * g⁻¹ * t⁻¹ ∈ N := by
    intro g hg t
    have h1 : t * g⁻¹ * t⁻¹ ∈ N := hN.conj_mem g⁻¹ (N.inv_mem hg) t
    have h2 : g * (t * g⁻¹ * t⁻¹) ∈ N := N.mul_mem hg h1
    simpa [mul_assoc] using h2
  -- Helper 1: `g ∈ N` with 4 distinct `a, b, c, d` and `g a = b, g b = c, g c = d` gives `N = ⊤`.
  have hfour : ∀ {g : alternatingGroup α}, g ∈ N → ∀ {a b c d : α},
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      g.1 a = b → g.1 b = c → g.1 c = d → N = ⊤ := by
    intro g hg a b c d hab hac had hbc hbd hcd hga hgb hgc
    let t : alternatingGroup α := ⟨Equiv.swap a b * Equiv.swap b c, threeCycle_mem_alternating hab hbc⟩
    have hk : g * t * g⁻¹ * t⁻¹ ∈ N := hcomm_mem hg t
    have hk_eq : (g * t * g⁻¹ * t⁻¹).1 = Equiv.swap a d * Equiv.swap d b := by
      have hgt : g.1 * t.1 * g.1⁻¹ = Equiv.swap b c * Equiv.swap c d := by
        calc g.1 * (Equiv.swap a b * Equiv.swap b c) * g.1⁻¹
            = (g.1 * Equiv.swap a b * g.1⁻¹) * (g.1 * Equiv.swap b c * g.1⁻¹) := by
              simp only [mul_assoc, inv_mul_cancel_left]
          _ = Equiv.swap (g.1 a) (g.1 b) * Equiv.swap (g.1 b) (g.1 c) := by
              rw [conj_swap, conj_swap]
          _ = Equiv.swap b c * Equiv.swap c d := by rw [hga, hgb, hgc]
      have htinv : t.1⁻¹ = Equiv.swap b c * Equiv.swap a b := by
        dsimp [t]; rw [mul_inv_rev, swap_inv_eq, swap_inv_eq]
      change (g.1 * t.1 * g.1⁻¹) * t.1⁻¹ = Equiv.swap a d * Equiv.swap d b
      rw [hgt, htinv]
      ext x
      by_cases hxa : x = a
      · subst hxa
        change Equiv.swap b c (Equiv.swap c d (Equiv.swap b c (Equiv.swap x b x))) =
          Equiv.swap x d (Equiv.swap d b x)
        rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hbd) (Ne.symm hcd),
          Equiv.swap_apply_of_ne_of_ne had hab, Equiv.swap_apply_left]
      · by_cases hxb : x = b
        · subst hxb
          change Equiv.swap x c (Equiv.swap c d (Equiv.swap x c (Equiv.swap a x x))) =
            Equiv.swap a d (Equiv.swap d x x)
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hac,
            Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_of_ne_of_ne hab hac,
            Equiv.swap_apply_right, Equiv.swap_apply_right]
        · by_cases hxc : x = c
          · subst hxc
            change Equiv.swap b x (Equiv.swap x d (Equiv.swap b x (Equiv.swap a b x))) =
              Equiv.swap a d (Equiv.swap d b x)
            rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc),
              Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbc hbd,
              Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hcd (Ne.symm hbc),
              Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) hcd]
          · by_cases hxd : x = d
            · subst hxd
              change Equiv.swap b c (Equiv.swap c x (Equiv.swap b c (Equiv.swap a b x))) =
                Equiv.swap a x (Equiv.swap x b x)
              rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm had) (Ne.symm hbd),
                Equiv.swap_apply_of_ne_of_ne (Ne.symm hbd) (Ne.symm hcd),
                Equiv.swap_apply_right, Equiv.swap_apply_right,
                Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) hbd]
            · simp only [Equiv.Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne hxa hxb,
                Equiv.swap_apply_of_ne_of_ne hxb hxc,
                Equiv.swap_apply_of_ne_of_ne hxc hxd,
                Equiv.swap_apply_of_ne_of_ne hxd hxb,
                Equiv.swap_apply_of_ne_of_ne hxa hxd]
    exact htop_of_three had hab hbd.symm (by
      have heq : g * t * g⁻¹ * t⁻¹ =
          ⟨Equiv.swap a d * Equiv.swap d b, threeCycle_mem_alternating had hbd.symm⟩ := Subtype.ext hk_eq
      exact heq ▸ hk)
  -- Helper 2: `g ∈ N` with 5 distinct `a, b, c, d, e` and `g a = b, g b = c, g d = e` gives `N = ⊤`.
  have hfive32 : ∀ {g : alternatingGroup α}, g ∈ N → ∀ {a b c d e : α},
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      g.1 a = b → g.1 b = c → g.1 d = e → N = ⊤ := by
    intro g hg a b c d e hab hac had hae hbc hbd hbe hcd hce hde hga hgb hgd
    let t : alternatingGroup α := ⟨Equiv.swap a b * Equiv.swap b d, threeCycle_mem_alternating hab hbd⟩
    let k : alternatingGroup α := g * t * g⁻¹ * t⁻¹
    have hk : k ∈ N := hcomm_mem hg t
    have hgt : g.1 * t.1 * g.1⁻¹ = Equiv.swap b c * Equiv.swap c e := by
      calc g.1 * (Equiv.swap a b * Equiv.swap b d) * g.1⁻¹
          = (g.1 * Equiv.swap a b * g.1⁻¹) * (g.1 * Equiv.swap b d * g.1⁻¹) := by
            simp only [mul_assoc, inv_mul_cancel_left]
        _ = Equiv.swap (g.1 a) (g.1 b) * Equiv.swap (g.1 b) (g.1 d) := by
            rw [conj_swap, conj_swap]
        _ = Equiv.swap b c * Equiv.swap c e := by rw [hga, hgb, hgd]
    have htinv : t.1⁻¹ = Equiv.swap b d * Equiv.swap a b := by
      dsimp [t]; rw [mul_inv_rev, swap_inv_eq, swap_inv_eq]
    have hk_eq : k.1 = (Equiv.swap b c * Equiv.swap c e) * (Equiv.swap b d * Equiv.swap a b) := by
      change (g.1 * t.1 * g.1⁻¹) * t.1⁻¹ = _; rw [hgt, htinv]
    refine hfour hk had hac hae hcd.symm hde hce ?_ ?_ ?_
    · rw [hk_eq]
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hcd) hde,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hbd) (Ne.symm hcd)]
    · rw [hk_eq]
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm had) (Ne.symm hbd),
        Equiv.swap_apply_of_ne_of_ne hbc hbe, Equiv.swap_apply_left]
    · rw [hk_eq]
      simp only [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc),
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hbc) hcd,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hbe) (Ne.symm hce)]
  -- Helper 3: `g ∈ N` with 5 distinct `a, b, c, d, e` and `g a = b, g c = d, g e = e` gives `N = ⊤`.
  have hfive221 : ∀ {g : alternatingGroup α}, g ∈ N → ∀ {a b c d e : α},
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      g.1 a = b → g.1 c = d → g.1 e = e → N = ⊤ := by
    intro g hg a b c d e hab hac had hae hbc hbd hbe hcd hce hde hga hgc hge
    let t : alternatingGroup α := ⟨Equiv.swap a c * Equiv.swap c e, threeCycle_mem_alternating hac hce⟩
    let k : alternatingGroup α := g * t * g⁻¹ * t⁻¹
    have hk : k ∈ N := hcomm_mem hg t
    have hgt : g.1 * t.1 * g.1⁻¹ = Equiv.swap b d * Equiv.swap d e := by
      calc g.1 * (Equiv.swap a c * Equiv.swap c e) * g.1⁻¹
          = (g.1 * Equiv.swap a c * g.1⁻¹) * (g.1 * Equiv.swap c e * g.1⁻¹) := by
            simp only [mul_assoc, inv_mul_cancel_left]
        _ = Equiv.swap (g.1 a) (g.1 c) * Equiv.swap (g.1 c) (g.1 e) := by
            rw [conj_swap, conj_swap]
        _ = Equiv.swap b d * Equiv.swap d e := by rw [hga, hgc, hge]
    have htinv : t.1⁻¹ = Equiv.swap c e * Equiv.swap a c := by
      dsimp [t]; rw [mul_inv_rev, swap_inv_eq, swap_inv_eq]
    have hk_eq : k.1 = (Equiv.swap b d * Equiv.swap d e) * (Equiv.swap c e * Equiv.swap a c) := by
      change (g.1 * t.1 * g.1⁻¹) * t.1⁻¹ = _; rw [hgt, htinv]
    refine hfour hk hab had hae hbd hbe hde ?_ ?_ ?_
    · rw [hk_eq]
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    · rw [hk_eq]
      simp only [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) hbc,
        Equiv.swap_apply_of_ne_of_ne hbc hbe,
        Equiv.swap_apply_of_ne_of_ne hbd hbe, Equiv.swap_apply_left]
    · rw [hk_eq]
      simp only [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm had) (Ne.symm hcd),
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hcd) hde,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hbe) (Ne.symm hde)]
  -- Pick a non-identity element `g ∈ N`.
  have hex_g : ∃ g ∈ N, g ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hne
    ext x
    exact ⟨fun hx => hall x hx, fun hx => by rw [Subgroup.mem_bot.mp hx]; exact N.one_mem⟩
  rcases hex_g with ⟨g, hg, hg1⟩
  have hmove : ∃ a : α, g.1 a ≠ a := by
    by_contra hall
    push Not at hall
    exact hg1 (Subtype.ext (Equiv.Perm.ext hall))
  rcases hmove with ⟨a, ha⟩
  set b := g.1 a
  have hab : a ≠ b := Ne.symm ha
  -- Helper for any 3-chain `g x = y, g y = z` (`x, y, z` distinct).
  have hthree_chain : ∀ {x y z : α}, x ≠ y → x ≠ z → y ≠ z → g.1 x = y → g.1 y = z → N = ⊤ := by
    intro x y z hxy hxz hyz hgx hgy
    by_cases hgz : g.1 z = x
    · by_cases hall_fix : ∀ w : α, w ≠ x → w ≠ y → w ≠ z → g.1 w = w
      · have hgeq : g.1 = Equiv.swap x y * Equiv.swap y z := by
          ext w
          by_cases hwx : w = x
          · subst hwx
            rw [hgx]
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxy hxz,
              Equiv.swap_apply_left]
          · by_cases hwy : w = y
            · subst hwy
              rw [hgy]
              simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne (Ne.symm hxz) (Ne.symm hyz)]
            · by_cases hwz : w = z
              · subst hwz
                rw [hgz]
                simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
              · rw [hall_fix w hwx hwy hwz]
                simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hwy hwz,
                  Equiv.swap_apply_of_ne_of_ne hwx hwy]
        exact htop_of_three hxy hxz hyz (by
          have heq : g = ⟨Equiv.swap x y * Equiv.swap y z, threeCycle_mem_alternating hxy hyz⟩ :=
            Subtype.ext hgeq
          exact heq ▸ hg)
      · push Not at hall_fix
        rcases hall_fix with ⟨d, hdx, hdy, hdz, hgd_ne⟩
        set e := g.1 d
        have hde : d ≠ e := Ne.symm hgd_ne
        have hex_ne : e ≠ x := fun h => hdz (g.1.injective (h.trans hgz.symm))
        have hey_ne : e ≠ y := fun h => hdx (g.1.injective (h.trans hgx.symm))
        have hez_ne : e ≠ z := fun h => hdy (g.1.injective (h.trans hgy.symm))
        exact hfive32 hg hxy hxz (Ne.symm hdx) (Ne.symm hex_ne) hyz (Ne.symm hdy)
          (Ne.symm hey_ne) (Ne.symm hdz) (Ne.symm hez_ne) hde hgx hgy rfl
    · set d := g.1 z
      have hxd : x ≠ d := Ne.symm hgz
      have hyd : y ≠ d := fun h => hxz (g.1.injective (hgx.trans h))
      have hzd : z ≠ d := fun h => hyz (g.1.injective (hgy.trans h))
      exact hfour hg hxy hxz hxd hyz hyd hzd hgx hgy rfl
  by_cases hgb : g.1 b = a
  · -- `g` swaps `a` and `b`; since `g` is even, it must move some `c ∉ {a, b}`.
    have hex_c : ∃ c : α, c ≠ a ∧ c ≠ b ∧ g.1 c ≠ c := by
      by_contra hall
      push Not at hall
      have hgeq : g.1 = Equiv.swap a b := by
        ext w
        by_cases hwa : w = a
        · subst hwa; simp [b]
        · by_cases hwb : w = b
          · subst hwb; simp [hgb]
          · simp [hall w hwa hwb, Equiv.swap_apply_of_ne_of_ne hwa hwb]
      have hsign : Equiv.Perm.sign g.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp g.2
      rw [hgeq, Equiv.Perm.sign_swap hab] at hsign
      exact (by decide : (-1 : ℤˣ) ≠ 1) hsign
    rcases hex_c with ⟨c, hca, hcb, hgc_ne⟩
    set d := g.1 c
    have hcd : c ≠ d := Ne.symm hgc_ne
    have hda : d ≠ a := fun h => hcb (g.1.injective (h.trans hgb.symm))
    have hdb : d ≠ b := fun h => hca (g.1.injective (h.trans rfl))
    by_cases hgd : g.1 d = c
    · -- `g` swaps `a ↔ b` and `c ↔ d`. Take `k = g * (a b c) * g⁻¹ * (a b c)⁻¹`.
      have hcard_rest : 1 ≤ (Finset.univ \ ({a, b, c, d} : Finset α)).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        have hle4 : ({a, b, c, d} : Finset α).card ≤ 4 := by
          have hc1 := Finset.card_insert_le a ({b, c, d} : Finset α)
          have hc2 := Finset.card_insert_le b ({c, d} : Finset α)
          have hc3 := Finset.card_insert_le c ({d} : Finset α)
          have hc4 : ({d} : Finset α).card = 1 := Finset.card_singleton _
          omega
        omega
      rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ \ ({a, b, c, d} : Finset α)).card) with
        ⟨e, he⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at he
      let t : alternatingGroup α := ⟨Equiv.swap a b * Equiv.swap b c, threeCycle_mem_alternating hab hcb.symm⟩
      let k : alternatingGroup α := g * t * g⁻¹ * t⁻¹
      have hk : k ∈ N := hcomm_mem hg t
      have hgt : g.1 * t.1 * g.1⁻¹ = Equiv.swap b a * Equiv.swap a d := by
        calc g.1 * (Equiv.swap a b * Equiv.swap b c) * g.1⁻¹
            = (g.1 * Equiv.swap a b * g.1⁻¹) * (g.1 * Equiv.swap b c * g.1⁻¹) := by
              simp only [mul_assoc, inv_mul_cancel_left]
          _ = Equiv.swap (g.1 a) (g.1 b) * Equiv.swap (g.1 b) (g.1 c) := by
              rw [conj_swap, conj_swap]
          _ = Equiv.swap b a * Equiv.swap a d := by rw [hgb]
      have htinv : t.1⁻¹ = Equiv.swap b c * Equiv.swap a b := by
        dsimp [t]; rw [mul_inv_rev, swap_inv_eq, swap_inv_eq]
      have hk_eq : k.1 = (Equiv.swap b a * Equiv.swap a d) * (Equiv.swap b c * Equiv.swap a b) := by
        change (g.1 * t.1 * g.1⁻¹) * t.1⁻¹ = _; rw [hgt, htinv]
      refine hfive221 hk (Ne.symm hca) hab (Ne.symm hda) (Ne.symm he.1)
        hcb hcd (Ne.symm he.2.2.1) (Ne.symm hdb) (Ne.symm he.2.1) (Ne.symm he.2.2.2)
        ?_ ?_ ?_
      · rw [hk_eq]
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hca hcd, Equiv.swap_apply_of_ne_of_ne hcb hca]
      · rw [hk_eq]
        change Equiv.swap b a (Equiv.swap a d (Equiv.swap b c (Equiv.swap a b b))) = d
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab (Ne.symm hca),
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hdb hda]
      · rw [hk_eq]
        simp only [Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne he.1 he.2.1,
          Equiv.swap_apply_of_ne_of_ne he.2.1 he.2.2.1,
          Equiv.swap_apply_of_ne_of_ne he.1 he.2.2.2,
          Equiv.swap_apply_of_ne_of_ne he.2.1 he.1]
    · exact hthree_chain hcd (Ne.symm hgd) (fun h => hcd (g.1.injective h)) rfl rfl
  · exact hthree_chain hab (Ne.symm hgb) (fun h => hab (g.1.injective h)) rfl rfl

/-- Exact joint position group on any minimal base quotient `Q` with at least four faces:
`A_n × A_m` when all faces have odd length, and the equal-parity subgroup of `S_n × S_m`
otherwise. -/
theorem minimal_quotient_joint_image (hJones : JonesCycleTheorem)
    {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) (hf : 4 ≤ Nat.card Q.Face)
    (hmin : ∀ (n' d' : ℕ) (Q' : OrientedCubicMap (Fin n')) (π' : DQ → Fin n'),
      IsMapCovering Q Q' π' d' → d' = 1) :
    ((∀ F : Q.Face, Odd (Q.faceLength F)) →
      jointMoveGroup Q = (alternatingGroup Q.Vertex).prod (alternatingGroup Q.Edge)) ∧
    (¬ (∀ F : Q.Face, Odd (Q.faceLength F)) →
      jointMoveGroup Q = quotEqualParitySubgroup Q.Vertex Q.Edge) := by
  have hV_ge := vertexMoveGroup_ge_alternating hJones Q hf hmin
  have hE_ge := edgeMoveGroup_ge_alternating hJones Q hf hmin
  have hn4 : 4 ≤ Nat.card Q.Vertex := Q.four_le_card_vertex_of_four_le_face hf
  have h32 := Q.three_mul_vertex_eq_two_mul_edge
  have hm6 : 6 ≤ Nat.card Q.Edge := by omega
  -- Upper bound: `jointMoveGroup Q ≤ quotEqualParitySubgroup Q.Vertex Q.Edge`.
  have hle_eq : jointMoveGroup Q ≤ quotEqualParitySubgroup Q.Vertex Q.Edge := by
    rw [jointMoveGroup, Subgroup.closure_le]
    rintro _ ⟨F, rfl⟩
    change Equiv.Perm.sign (Q.turnVertex F) = Equiv.Perm.sign (Q.turnEdge F)
    rw [Q.sign_turnVertex F, Q.sign_turnEdge F]
  -- Projections of `jointMoveGroup Q` equal `vertexMoveGroup Q` and `edgeMoveGroup Q`.
  have hmap_fst : (jointMoveGroup Q).map (MonoidHom.fst _ _) = vertexMoveGroup Q := by
    unfold jointMoveGroup vertexMoveGroup
    rw [MonoidHom.map_closure]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨_, ⟨F, rfl⟩, h⟩ => ⟨F, h⟩, fun ⟨F, h⟩ => ⟨_, ⟨F, rfl⟩, h⟩⟩
  have hmap_snd : (jointMoveGroup Q).map (MonoidHom.snd _ _) = edgeMoveGroup Q := by
    unfold jointMoveGroup edgeMoveGroup
    rw [MonoidHom.map_closure]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨_, ⟨F, rfl⟩, h⟩ => ⟨F, h⟩, fun ⟨F, h⟩ => ⟨_, ⟨F, rfl⟩, h⟩⟩
  -- Edge kernel fixing all vertices: `N = {τ ∈ A_E | (1, τ) ∈ jointMoveGroup Q}`.
  let N : Subgroup (alternatingGroup Q.Edge) :=
    { carrier := {τ | ((1 : Equiv.Perm Q.Vertex), τ.1) ∈ jointMoveGroup Q}
      one_mem' := by
        change ((1 : Equiv.Perm Q.Vertex), (1 : Equiv.Perm Q.Edge)) ∈ jointMoveGroup Q
        exact Subgroup.one_mem (jointMoveGroup Q)
      mul_mem' := fun {a b} ha hb => by
        have ha' : ((1 : Equiv.Perm Q.Vertex), a.1) ∈ jointMoveGroup Q := ha
        have hb' : ((1 : Equiv.Perm Q.Vertex), b.1) ∈ jointMoveGroup Q := hb
        change ((1 : Equiv.Perm Q.Vertex), a.1 * b.1) ∈ jointMoveGroup Q
        have h := Subgroup.mul_mem (jointMoveGroup Q) ha' hb'
        simpa using h
      inv_mem' := fun {a} ha => by
        have ha' : ((1 : Equiv.Perm Q.Vertex), a.1) ∈ jointMoveGroup Q := ha
        change ((1 : Equiv.Perm Q.Vertex), a.1⁻¹) ∈ jointMoveGroup Q
        have h := Subgroup.inv_mem (jointMoveGroup Q) ha'
        simpa using h }
  have hN_normal : N.Normal := by
    refine ⟨fun a ha g => ?_⟩
    change ((1 : Equiv.Perm Q.Vertex), g.1 * a.1 * g.1⁻¹) ∈ jointMoveGroup Q
    have hgE : g.1 ∈ (jointMoveGroup Q).map (MonoidHom.snd _ _) := by
      rw [hmap_snd]; exact hE_ge g.2
    rcases hgE with ⟨⟨v, e⟩, hve, rfl⟩
    have hconj := Subgroup.mul_mem _ (Subgroup.mul_mem _ hve ha) (Subgroup.inv_mem _ hve)
    simpa [mul_assoc] using hconj
  have hN_nontriv : N ≠ ⊥ := by
    intro hbot
    -- If `N = ⊥`, then `fst : jointMoveGroup Q →* Equiv.Perm Q.Vertex` is injective.
    have hinj : Function.Injective ((MonoidHom.fst _ _).comp (jointMoveGroup Q).subtype) := by
      intro x y hxy
      apply Subtype.ext
      apply Prod.ext hxy
      have hdiff : ((1 : Equiv.Perm Q.Vertex), x.1.2⁻¹ * y.1.2) ∈ jointMoveGroup Q := by
        have h := Subgroup.mul_mem (jointMoveGroup Q) (Subgroup.inv_mem (jointMoveGroup Q) x.2) y.2
        have h1 : x.1.1⁻¹ * y.1.1 = 1 := by
          have hxy' : x.1.1 = y.1.1 := hxy
          rw [hxy', inv_mul_cancel]
        have heq : x.1⁻¹ * y.1 = ((1 : Equiv.Perm Q.Vertex), x.1.2⁻¹ * y.1.2) :=
          Prod.ext h1 rfl
        exact heq ▸ h
      have hsign : Equiv.Perm.sign (x.1.2⁻¹ * y.1.2) = 1 := by
        have heq := hle_eq hdiff
        change Equiv.Perm.sign (1 : Equiv.Perm Q.Vertex) = Equiv.Perm.sign (x.1.2⁻¹ * y.1.2) at heq
        simpa using heq.symm
      have hmemN : (⟨x.1.2⁻¹ * y.1.2, hsign⟩ : alternatingGroup Q.Edge) ∈ N := hdiff
      rw [hbot] at hmemN
      have h1 : x.1.2⁻¹ * y.1.2 = 1 := congrArg Subtype.val hmemN
      exact (inv_mul_eq_one.mp h1)
    have hcard_le : Nat.card (jointMoveGroup Q) ≤ Nat.card (Equiv.Perm Q.Vertex) :=
      Nat.card_le_card_of_injective _ hinj
    have hcard_ge : Nat.card (alternatingGroup Q.Edge) ≤ Nat.card (jointMoveGroup Q) := by
      have hsurj_range : Nat.card (edgeMoveGroup Q) ≤ Nat.card (jointMoveGroup Q) := by
        rw [← hmap_snd]
        let φ : jointMoveGroup Q →* Equiv.Perm Q.Edge :=
          (MonoidHom.snd _ _).comp (jointMoveGroup Q).subtype
        have hrange : φ.range = (jointMoveGroup Q).map (MonoidHom.snd _ _) := by
          ext e; simp [φ]
        rw [← hrange]
        have heq := QuotientGroup.quotientKerEquivRange φ
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
        rw [Nat.card_congr heq.toEquiv] at hlag
        have hpos : 0 < Nat.card φ.ker := Nat.card_pos_iff.mpr ⟨⟨1⟩, inferInstance⟩
        nlinarith
      have hsub_le : Nat.card (alternatingGroup Q.Edge) ≤ Nat.card (edgeMoveGroup Q) :=
        Nat.card_le_card_of_injective
          (fun x : alternatingGroup Q.Edge => (⟨x.1, hE_ge x.2⟩ : edgeMoveGroup Q))
          (fun a b h => Subtype.ext (congrArg (Subtype.val : edgeMoveGroup Q → Equiv.Perm Q.Edge) h))
      exact hsub_le.trans hsurj_range
    have hcard_V : Nat.card (Equiv.Perm Q.Vertex) = Nat.factorial (Nat.card Q.Vertex) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm]
    have hcard_AE : 2 * Nat.card (alternatingGroup Q.Edge) = Nat.factorial (Nat.card Q.Edge) := by
      rw [Nat.card_eq_fintype_card (α := Q.Edge)]
      exact two_mul_card_alternatingGroup (α := Q.Edge) (by rw [← Nat.card_eq_fintype_card]; omega)
    rcases Q.even_card_vertex with ⟨k, hk⟩
    have hn_2k : Nat.card Q.Vertex = 2 * k := by omega
    have hm_3k : Nat.card Q.Edge = 3 * k := by omega
    have hlt := two_mul_factorial_lt_factorial_three_half k (by omega)
    rw [← hn_2k, ← hm_3k, ← hcard_V, ← hcard_AE] at hlt
    omega
  have hN_top : N = ⊤ :=
    alternatingGroup_normal_eq_top (by rw [← Nat.card_eq_fintype_card]; omega) N hN_nontriv
  -- Therefore `A_V × A_E ≤ jointMoveGroup Q`.
  have hprod_le : (alternatingGroup Q.Vertex).prod (alternatingGroup Q.Edge) ≤ jointMoveGroup Q := by
    rintro ⟨σ, τ⟩ ⟨hσ, hτ⟩
    have hσ' : σ ∈ alternatingGroup Q.Vertex := hσ
    have hτ' : τ ∈ alternatingGroup Q.Edge := hτ
    have hσV : σ ∈ (jointMoveGroup Q).map (MonoidHom.fst _ _) := by
      rw [hmap_fst]; exact hV_ge hσ'
    rcases hσV with ⟨⟨σ', τ₀⟩, hστ₀, hσeq⟩
    change σ' = σ at hσeq
    subst hσeq
    have hτ₀_even : τ₀ ∈ alternatingGroup Q.Edge := by
      rw [Equiv.Perm.mem_alternatingGroup] at hσ' ⊢
      have heq := hle_eq hστ₀
      change Equiv.Perm.sign σ' = Equiv.Perm.sign τ₀ at heq
      rw [← heq, hσ']
    have hdiff : ((1 : Equiv.Perm Q.Vertex), τ₀⁻¹ * τ) ∈ jointMoveGroup Q := by
      have hmem : (⟨τ₀⁻¹ * τ, Subgroup.mul_mem _ (Subgroup.inv_mem _ hτ₀_even) hτ'⟩ :
          alternatingGroup Q.Edge) ∈ N := by rw [hN_top]; trivial
      exact hmem
    have hmul := Subgroup.mul_mem _ hστ₀ hdiff
    simpa using hmul
  constructor
  · -- Case 1: All faces have odd length.
    intro hodd
    apply le_antisymm _ hprod_le
    rw [jointMoveGroup, Subgroup.closure_le]
    rintro _ ⟨F, rfl⟩
    rcases hodd F with ⟨r, hr⟩
    have h2 : 2 ≤ Q.faceLength F := Q.two_le_faceLength F
    have hsub_even : Q.faceLength F - 1 = 2 * r := by omega
    have hs1 : Equiv.Perm.sign (Q.turnVertex F) = 1 := by
      rw [Q.sign_turnVertex F, hsub_even, pow_mul]; simp
    have hs2 : Equiv.Perm.sign (Q.turnEdge F) = 1 := by
      rw [Q.sign_turnEdge F, hsub_even, pow_mul]; simp
    exact ⟨Equiv.Perm.mem_alternatingGroup.mpr hs1, Equiv.Perm.mem_alternatingGroup.mpr hs2⟩
  · -- Case 2: Some face has even length.
    intro hnot_odd
    push Not at hnot_odd
    rcases hnot_odd with ⟨F₀, hF₀_even⟩
    rcases (Nat.not_odd_iff_even.mp hF₀_even) with ⟨r, hr⟩
    have h2 : 2 ≤ Q.faceLength F₀ := Q.two_le_faceLength F₀
    have hsub_odd : Q.faceLength F₀ - 1 = 2 * (r - 1) + 1 := by omega
    have hsV : Equiv.Perm.sign (Q.turnVertex F₀) = -1 := by
      rw [Q.sign_turnVertex F₀, hsub_odd, pow_succ, pow_mul]; simp
    have hsE : Equiv.Perm.sign (Q.turnEdge F₀) = -1 := by
      rw [Q.sign_turnEdge F₀, hsub_odd, pow_succ, pow_mul]; simp
    have hgen_mem : (Q.turnVertex F₀, Q.turnEdge F₀) ∈ jointMoveGroup Q :=
      Subgroup.subset_closure ⟨F₀, rfl⟩
    apply le_antisymm hle_eq
    rintro ⟨σ, τ⟩ hst
    change Equiv.Perm.sign σ = Equiv.Perm.sign τ at hst
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · exact hprod_le ⟨Equiv.Perm.mem_alternatingGroup.mpr h1,
        Equiv.Perm.mem_alternatingGroup.mpr (hst.symm.trans h1)⟩
    · have hprod_even : ((Q.turnVertex F₀)⁻¹ * σ, (Q.turnEdge F₀)⁻¹ * τ) ∈
          (alternatingGroup Q.Vertex).prod (alternatingGroup Q.Edge) := by
        refine ⟨Equiv.Perm.mem_alternatingGroup.mpr ?_, Equiv.Perm.mem_alternatingGroup.mpr ?_⟩
        · rw [map_mul, map_inv, hsV, h1]; decide
        · rw [map_mul, map_inv, hsE, ← hst, h1]; decide
      have hmul := Subgroup.mul_mem _ hgen_mem (hprod_le hprod_even)
      simpa using hmul

end RubikCubicMaps

