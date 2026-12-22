/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RubikCubicMaps.Basic
public import Mathlib.Tactic.FinCases

/-! # Three-Face Oriented Cubic Maps: Structure, Converse Construction, and Necessity (§7) -/

@[expose] public section

namespace RubikCubicMaps

open Classical

/-! ## Helper Properties of `IsFullCycle` and `threeFaceMatching` -/

lemma isFullCycle_inv {α : Type*} {g : Equiv.Perm α} (hg : IsFullCycle g) :
    IsFullCycle g⁻¹ := fun x y => by
  rcases hg x y with ⟨k, hk⟩
  exact ⟨-k, by simpa [inv_zpow] using hk⟩

lemma isFullCycle_sign_odd {k : ℕ} (hk : 0 < k) {g : Equiv.Perm (Fin k)} (hg : IsFullCycle g) :
    Equiv.Perm.sign g = (-1 : ℤˣ) ^ (k - 1) := by
  rw [sign_eq_neg_one_pow_sub_numOrbits, Fintype.card_fin]
  have h1 : numOrbits g = 1 := by
    unfold numOrbits
    rw [Nat.card_eq_fintype_card]
    let : Unique (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (Fin k))) :=
      { default := Quotient.mk'' ⟨0, hk⟩
        uniq := fun q => Quotient.inductionOn' q fun x =>
          Quotient.sound ((orbitRel_zpowers_iff g x ⟨0, hk⟩).mpr (hg x ⟨0, hk⟩)) }
    exact Fintype.card_unique
  rw [h1]

/-- Face index (`0, 1, 2`) of a dart in the canonical three-face model `Fin 2 × Fin 3 × Fin k`. -/
def tfFaceIdx {k : ℕ} : Fin 2 × Fin 3 × Fin k → Fin 3
  | (⟨0, _⟩, j, _) => j
  | (⟨1, _⟩, j, _) => j - 1

/-- Two-step return map `q_j = p_{j+1}⁻¹ * p_j` on `Fin k` for face `j` in the three-face model. -/
def tfReturn {k : ℕ} (a b : Equiv.Perm (Fin k)) (j : Fin 3) : Equiv.Perm (Fin k) :=
  (threeFaceMatching a b (j + 1))⁻¹ * threeFaceMatching a b j

lemma tfReturn_zero {k : ℕ} (a b : Equiv.Perm (Fin k)) : tfReturn a b 0 = a⁻¹ := by
  simp [tfReturn, threeFaceMatching]

lemma tfReturn_one {k : ℕ} (a b : Equiv.Perm (Fin k)) : tfReturn a b 1 = b⁻¹ * a := by
  simp [tfReturn, threeFaceMatching]

lemma tfReturn_two {k : ℕ} (a b : Equiv.Perm (Fin k)) : tfReturn a b 2 = b := by
  simp [tfReturn, threeFaceMatching]

lemma tfReturn_isFullCycle {k : ℕ} {a b : Equiv.Perm (Fin k)}
    (ha : IsFullCycle a) (hb : IsFullCycle b) (hba : IsFullCycle (b⁻¹ * a)) (j : Fin 3) :
    IsFullCycle (tfReturn a b j) := by
  fin_cases j
  · simpa [tfReturn, threeFaceMatching] using isFullCycle_inv ha
  · simpa [tfReturn, threeFaceMatching] using hba
  · simpa [tfReturn, threeFaceMatching] using hb

lemma tfFaceIdx_threeFaceNext {k : ℕ} (a b : Equiv.Perm (Fin k)) (d : Fin 2 × Fin 3 × Fin k) :
    tfFaceIdx (threeFaceNext a b d) = tfFaceIdx d := by
  rcases d with ⟨s, j, x⟩
  fin_cases s <;> simp [threeFaceNext, tfFaceIdx]

lemma tfFaceIdx_zpow_threeFaceNext {k : ℕ} (a b : Equiv.Perm (Fin k)) (n : ℤ)
    (d : Fin 2 × Fin 3 × Fin k) :
    tfFaceIdx ((threeFaceNext a b ^ n) d) = tfFaceIdx d := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, tfFaceIdx_threeFaceNext, ih]
  | pred m ih =>
    have h1 : threeFaceNext a b ((threeFaceNext a b ^ (-(m : ℤ) - 1)) d) =
        (threeFaceNext a b ^ (-(m : ℤ))) d := by
      calc threeFaceNext a b ((threeFaceNext a b ^ (-(m : ℤ) - 1)) d)
          = (threeFaceNext a b ^ (1 + (-(m : ℤ) - 1))) d := by rw [zpow_add, zpow_one]; rfl
        _ = (threeFaceNext a b ^ (-(m : ℤ))) d := by ring_nf
    rw [← tfFaceIdx_threeFaceNext a b, h1, ih]

lemma threeFaceNext_sq_zero {k : ℕ} (a b : Equiv.Perm (Fin k)) (j : Fin 3) (x : Fin k) :
    (threeFaceNext a b ^ (2 : ℤ)) (0, j, x) = (0, j, tfReturn a b j x) := by
  change threeFaceNext a b (threeFaceNext a b (0, j, x)) = (0, j, tfReturn a b j x)
  simp [threeFaceNext, tfReturn]

lemma threeFaceNext_zpow_two_zero {k : ℕ} (a b : Equiv.Perm (Fin k)) (n : ℤ)
    (j : Fin 3) (x : Fin k) :
    (threeFaceNext a b ^ (2 * n)) (0, j, x) = (0, j, (tfReturn a b j ^ n) x) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have hmul : (2 : ℤ) * (↑m + 1) = 2 + 2 * ↑m := by ring
    rw [hmul, zpow_add, Equiv.Perm.mul_apply, ih, threeFaceNext_sq_zero]
    congr 2
    rw [add_comm, zpow_add, zpow_one]; rfl
  | pred m ih =>
    have hmul : (2 : ℤ) * (-(↑m : ℤ)) = 2 + 2 * (-(↑m : ℤ) - 1) := by ring
    have h1 : (threeFaceNext a b ^ (2 : ℤ)) ((threeFaceNext a b ^ (2 * (-(↑m : ℤ) - 1))) (0, j, x)) =
        (0, j, (tfReturn a b j ^ (-(↑m : ℤ))) x) := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add, ← hmul, ih]
    have h2 : (threeFaceNext a b ^ (2 : ℤ)) (0, j, (tfReturn a b j ^ (-(↑m : ℤ) - 1)) x) =
        (0, j, (tfReturn a b j ^ (-(↑m : ℤ))) x) := by
      rw [threeFaceNext_sq_zero]
      congr 2
      calc tfReturn a b j ((tfReturn a b j ^ (-(↑m : ℤ) - 1)) x)
          = (tfReturn a b j ^ (1 + (-(↑m : ℤ) - 1))) x := by rw [zpow_add, zpow_one]; rfl
        _ = (tfReturn a b j ^ (-(↑m : ℤ))) x := by ring_nf
    exact (threeFaceNext a b ^ (2 : ℤ)).injective (h1.trans h2.symm)

lemma threeFaceRot_zero {k : ℕ} (a b : Equiv.Perm (Fin k)) (j : Fin 3) (x : Fin k) :
    (threeFaceNext a b * threeFaceRev k) (0, j, x) = (0, j - 1, x) := by
  change threeFaceNext a b (threeFaceRev k (0, j, x)) = (0, j - 1, x)
  simp [threeFaceRev, threeFaceNext]

lemma threeFaceRot_one {k : ℕ} (a b : Equiv.Perm (Fin k)) (j : Fin 3) (x : Fin k) :
    (threeFaceNext a b * threeFaceRev k) (1, j, x) =
      (1, j + 1, (threeFaceMatching a b (j + 1))⁻¹ (threeFaceMatching a b j x)) := by
  change threeFaceNext a b (threeFaceRev k (1, j, x)) = _
  simp [threeFaceRev, threeFaceNext]

lemma threeFaceRot_apply {k : ℕ} (a b : Equiv.Perm (Fin k)) (d : Fin 2 × Fin 3 × Fin k) :
    (threeFaceNext a b * threeFaceRev k) d =
      if d.1 = 0 then (0, d.2.1 - 1, d.2.2)
      else (1, d.2.1 + 1, (threeFaceMatching a b (d.2.1 + 1))⁻¹ (threeFaceMatching a b d.2.1 d.2.2)) := by
  rcases d with ⟨s, j, x⟩
  fin_cases s
  · simpa using threeFaceRot_zero a b j x
  · simpa using threeFaceRot_one a b j x

/-! ## Converse Construction of `OrientedCubicMap` for Three Faces -/

/-- Canonical three-face oriented cubic map `M(k, a, b)` on `Fin 2 × Fin 3 × Fin k`. -/
def mkThreeFaceMap (k : ℕ) (hk : Odd k) (a b : Equiv.Perm (Fin k))
    (ha : IsFullCycle a) (hb : IsFullCycle b) (hba : IsFullCycle (b⁻¹ * a)) :
    OrientedCubicMap (Fin 2 × Fin 3 × Fin k) where
  rev := threeFaceRev k
  faceNext := threeFaceNext a b
  nonempty := ⟨(0, 0, ⟨0, by rcases hk with ⟨m, rfl⟩; omega⟩)⟩
  rev_sq := by
    apply Equiv.ext; rintro ⟨s, j, x⟩
    change threeFaceRev k (threeFaceRev k (s, j, x)) = (s, j, x)
    fin_cases s <;> simp [threeFaceRev]
  rev_ne := fun ⟨s, j, x⟩ => by fin_cases s <;> simp [threeFaceRev]
  faceNext_ne := fun ⟨s, j, x⟩ => by fin_cases s <;> simp [threeFaceNext]
  rot_cube := by
    apply Equiv.ext; rintro ⟨s, j, x⟩
    change (threeFaceNext a b * threeFaceRev k)
      ((threeFaceNext a b * threeFaceRev k)
        ((threeFaceNext a b * threeFaceRev k) (s, j, x))) = (s, j, x)
    fin_cases s
    · change (threeFaceNext a b * threeFaceRev k)
        ((threeFaceNext a b * threeFaceRev k)
          ((threeFaceNext a b * threeFaceRev k) (0, j, x))) = (0, j, x)
      rw [threeFaceRot_zero, threeFaceRot_zero, threeFaceRot_zero]
      have hj : j - 1 - 1 - 1 = j := by fin_cases j <;> decide
      rw [hj]
    · change (threeFaceNext a b * threeFaceRev k)
        ((threeFaceNext a b * threeFaceRev k)
          ((threeFaceNext a b * threeFaceRev k) (1, j, x))) = (1, j, x)
      rw [threeFaceRot_one, threeFaceRot_one, threeFaceRot_one]
      have hj : j + 1 + 1 + 1 = j := by fin_cases j <;> decide
      simp [hj]
  rot_ne := fun ⟨s, j, x⟩ => by
    fin_cases s
    · change (threeFaceNext a b * threeFaceRev k) (0, j, x) ≠ (0, j, x)
      rw [threeFaceRot_zero]
      intro h
      have hj : j - 1 = j := congrArg (fun t => t.2.1) h
      revert hj; fin_cases j <;> decide
    · change (threeFaceNext a b * threeFaceRev k) (1, j, x) ≠ (1, j, x)
      rw [threeFaceRot_one]
      intro h
      have hj : j + 1 = j := congrArg (fun t => t.2.1) h
      revert hj; fin_cases j <;> decide
  connected := by
    set H := Subgroup.closure ({threeFaceRev k, threeFaceNext a b} :
      Set (Equiv.Perm (Fin 2 × Fin 3 × Fin k)))
    have hrev : threeFaceRev k ∈ H := Subgroup.subset_closure (by simp)
    have hfn : threeFaceNext a b ∈ H := Subgroup.subset_closure (by simp)
    have hrot : threeFaceNext a b * threeFaceRev k ∈ H := Subgroup.mul_mem _ hfn hrev
    have hstep0 : ∀ j : Fin 3, ∀ x y : Fin k,
        ∃ g ∈ H, g (0, j, x) = (0, j, y) := by
      intro j x y
      rcases tfReturn_isFullCycle ha hb hba j x y with ⟨n, hn⟩
      refine ⟨threeFaceNext a b ^ (2 * n), Subgroup.zpow_mem _ hfn _, ?_⟩
      rw [threeFaceNext_zpow_two_zero, hn]
    have hshift0 : ∀ j₁ j₂ : Fin 3, ∀ x : Fin k,
        ∃ g ∈ H, g (0, j₁, x) = (0, j₂, x) := by
      intro j₁ j₂ x
      let r := threeFaceNext a b * threeFaceRev k
      have h1 : ∀ j : Fin 3, r (0, j, x) = (0, j - 1, x) := fun j => by
        simp [r, threeFaceRot_apply]
      fin_cases j₁ <;> fin_cases j₂
      · exact ⟨1, Subgroup.one_mem _, rfl⟩
      · exact ⟨r * r, Subgroup.mul_mem _ hrot hrot, by simp [h1]; decide⟩
      · exact ⟨r, hrot, by simp [h1]; decide⟩
      · exact ⟨r, hrot, by simp [h1]⟩
      · exact ⟨1, Subgroup.one_mem _, rfl⟩
      · exact ⟨r * r, Subgroup.mul_mem _ hrot hrot, by simp [h1]; decide⟩
      · exact ⟨r * r, Subgroup.mul_mem _ hrot hrot, by simp [h1]⟩
      · exact ⟨r, hrot, by simp [h1]⟩
      · exact ⟨1, Subgroup.one_mem _, rfl⟩
    intro ⟨s₁, j₁, x₁⟩ ⟨s₂, j₂, x₂⟩
    have hto0 : ∀ s j x, ∃ g ∈ H, g (s, j, x) = (0, j, x) := by
      intro s j x
      fin_cases s
      · exact ⟨1, Subgroup.one_mem _, rfl⟩
      · exact ⟨threeFaceRev k, hrev, by simp [threeFaceRev]⟩
    rcases hto0 s₁ j₁ x₁ with ⟨g₁, hg₁, h1⟩
    rcases hshift0 j₁ j₂ x₁ with ⟨g₂, hg₂, h2⟩
    rcases hstep0 j₂ x₁ x₂ with ⟨g₃, hg₃, h3⟩
    rcases hto0 s₂ j₂ x₂ with ⟨g₄, hg₄, h4⟩
    refine ⟨g₄⁻¹ * (g₃ * (g₂ * g₁)),
      Subgroup.mul_mem _ (Subgroup.inv_mem _ hg₄)
        (Subgroup.mul_mem _ hg₃ (Subgroup.mul_mem _ hg₂ hg₁)), ?_⟩
    simp only [Equiv.Perm.mul_apply, h1, h2, h3]
    apply g₄.injective
    simp [h4]
  distinct_vertex_face := by
    intro d₁ d₂ ⟨i, hi⟩ ⟨n, hn⟩
    have hf : tfFaceIdx d₂ = tfFaceIdx d₁ := by rw [← hn, tfFaceIdx_zpow_threeFaceNext]
    rcases d₁ with ⟨s, j, x⟩
    have hrot_ne_idx : ∀ s' j' x',
        tfFaceIdx ((threeFaceNext a b * threeFaceRev k) (s', j', x')) ≠ tfFaceIdx (s', j', x') := by
      intro s' j' x'
      fin_cases s'
      · change tfFaceIdx ((threeFaceNext a b * threeFaceRev k) (0, j', x')) ≠ tfFaceIdx (0, j', x')
        rw [threeFaceRot_zero]; simp only [tfFaceIdx]; fin_cases j' <;> decide
      · change tfFaceIdx ((threeFaceNext a b * threeFaceRev k) (1, j', x')) ≠ tfFaceIdx (1, j', x')
        rw [threeFaceRot_one]; simp only [tfFaceIdx]; fin_cases j' <;> decide
    have hrot2_ne_idx : ∀ s' j' x',
        tfFaceIdx ((threeFaceNext a b * threeFaceRev k)
          ((threeFaceNext a b * threeFaceRev k) (s', j', x'))) ≠ tfFaceIdx (s', j', x') := by
      intro s' j' x'
      fin_cases s'
      · change tfFaceIdx ((threeFaceNext a b * threeFaceRev k)
          ((threeFaceNext a b * threeFaceRev k) (0, j', x'))) ≠ tfFaceIdx (0, j', x')
        rw [threeFaceRot_zero, threeFaceRot_zero]; simp only [tfFaceIdx]; fin_cases j' <;> decide
      · change tfFaceIdx ((threeFaceNext a b * threeFaceRev k)
          ((threeFaceNext a b * threeFaceRev k) (1, j', x'))) ≠ tfFaceIdx (1, j', x')
        rw [threeFaceRot_one, threeFaceRot_one]; simp only [tfFaceIdx]; fin_cases j' <;> decide
    fin_cases i
    · simpa using hi
    · have h1 : d₂ = (threeFaceNext a b * threeFaceRev k) (s, j, x) := by simpa using hi.symm
      rw [h1] at hf; exact absurd hf (hrot_ne_idx s j x)
    · have h2 : d₂ = (threeFaceNext a b * threeFaceRev k)
          ((threeFaceNext a b * threeFaceRev k) (s, j, x)) := by
        simpa [pow_succ, pow_zero] using hi.symm
      rw [h2] at hf; exact absurd hf (hrot2_ne_idx s j x)
  distinct_edge_face := by
    intro ⟨s, j, x⟩ n h
    have hf := congrArg tfFaceIdx h
    rw [tfFaceIdx_zpow_threeFaceNext] at hf
    have hne : tfFaceIdx (threeFaceRev k (s, j, x)) ≠ tfFaceIdx (s, j, x) := by
      change tfFaceIdx (1 - s, j, x) ≠ tfFaceIdx (s, j, x)
      rcases (show s = 0 ∨ s = 1 from by fin_cases s <;> simp) with rfl | rfl
      · change j - 1 ≠ j; fin_cases j <;> decide
      · change j ≠ j - 1; fin_cases j <;> decide
    exact hne hf.symm

lemma mkThreeFaceMap_faceOf_eq_iff {k : ℕ} (hk : Odd k) {a b : Equiv.Perm (Fin k)}
    (ha : IsFullCycle a) (hb : IsFullCycle b) (hba : IsFullCycle (b⁻¹ * a))
    (d₁ d₂ : Fin 2 × Fin 3 × Fin k) :
    (mkThreeFaceMap k hk a b ha hb hba).faceOf d₁ =
      (mkThreeFaceMap k hk a b ha hb hba).faceOf d₂ ↔ tfFaceIdx d₁ = tfFaceIdx d₂ := by
  let M := mkThreeFaceMap k hk a b ha hb hba
  rw [M.faceOf_eq_iff]
  constructor
  · rintro ⟨n, rfl⟩; exact (tfFaceIdx_zpow_threeFaceNext a b n d₁).symm
  · intro hf
    -- Move any dart to s = 0 on the same face via at most one step of faceNext
    have hto0 : ∀ d : Fin 2 × Fin 3 × Fin k,
        ∃ m : ℤ, ∃ x : Fin k, (threeFaceNext a b ^ m) d = (0, tfFaceIdx d, x) := by
      rintro ⟨s, j, x⟩
      fin_cases s
      · exact ⟨0, x, by simp [tfFaceIdx]⟩
      · exact ⟨1, x, by simp [threeFaceNext, tfFaceIdx]⟩
    rcases hto0 d₁ with ⟨m₁, x₁, hm₁⟩
    rcases hto0 d₂ with ⟨m₂, x₂, hm₂⟩
    rw [hf] at hm₁
    rcases tfReturn_isFullCycle ha hb hba (tfFaceIdx d₂) x₁ x₂ with ⟨n, hn⟩
    refine ⟨-m₂ + 2 * n + m₁, ?_⟩
    change (threeFaceNext a b ^ (-m₂ + 2 * n + m₁)) d₁ = d₂
    rw [zpow_add, zpow_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hm₁,
      threeFaceNext_zpow_two_zero, hn, ← hm₂, ← Equiv.Perm.mul_apply, ← zpow_add,
      neg_add_cancel, zpow_zero]; rfl

/-- The canonical bijection `Face (mkThreeFaceMap ...) ≃ Fin 3`. -/
noncomputable def mkThreeFaceMap_faceEquiv {k : ℕ} (hk : Odd k) {a b : Equiv.Perm (Fin k)}
    (ha : IsFullCycle a) (hb : IsFullCycle b) (hba : IsFullCycle (b⁻¹ * a)) :
    (mkThreeFaceMap k hk a b ha hb hba).Face ≃ Fin 3 where
  toFun := Quotient.lift tfFaceIdx (fun d₁ d₂ hrel => by
    have h := (mkThreeFaceMap_faceOf_eq_iff hk ha hb hba d₁ d₂).mp (Quotient.sound hrel)
    exact h)
  invFun j := (mkThreeFaceMap k hk a b ha hb hba).faceOf
    (0, j, ⟨0, by rcases hk with ⟨m, rfl⟩; omega⟩)
  left_inv F := Quotient.inductionOn F fun d => by
    change (mkThreeFaceMap k hk a b ha hb hba).faceOf
      (0, tfFaceIdx d, ⟨0, by rcases hk with ⟨m, rfl⟩; omega⟩) =
      (mkThreeFaceMap k hk a b ha hb hba).faceOf d
    rw [mkThreeFaceMap_faceOf_eq_iff]; rfl
  right_inv j := rfl

lemma mkThreeFaceMap_card_face {k : ℕ} (hk : Odd k) {a b : Equiv.Perm (Fin k)}
    (ha : IsFullCycle a) (hb : IsFullCycle b) (hba : IsFullCycle (b⁻¹ * a)) :
    Nat.card (mkThreeFaceMap k hk a b ha hb hba).Face = 3 := by
  rw [Nat.card_congr (mkThreeFaceMap_faceEquiv hk ha hb hba), Nat.card_fin]

/-! ## Forward Structure Theorem for Any `OrientedCubicMap` with 3 Faces (§7) -/

/-- Every oriented cubic map with 3 faces is isomorphic to `mkThreeFaceMap k hk a b`
for some odd `k` and full `k`-cycles `a`, `b`, `b⁻¹ * a`. -/
theorem exists_threeFace_model {D : Type} [Fintype D] [DecidableEq D]
    (M : OrientedCubicMap D) (hf3 : Nat.card M.Face = 3) :
    ∃ (k : ℕ) (_ : Odd k) (a b : Equiv.Perm (Fin k))
      (e : D ≃ Fin 2 × Fin 3 × Fin k),
      IsFullCycle a ∧ IsFullCycle b ∧ IsFullCycle (b⁻¹ * a) ∧
      IsThreeFaceIso M k a b e ∧
      Nat.card M.Vertex = 2 * k := by
  have hcardF : Fintype.card M.Face = 3 := by rwa [Nat.card_eq_fintype_card] at hf3
  let eF : M.Face ≃ Fin 3 := Fintype.equivFinOfCardEq hcardF
  let fIdx : D → Fin 3 := fun d => eF (M.faceOf d)
  -- At every dart d, fIdx d, fIdx (rot d), fIdx (rot (rot d)) are pairwise distinct in Fin 3.
  have hf_rot_ne : ∀ d, fIdx (M.rot d) ≠ fIdx d := by
    intro d h
    have := eF.injective h
    exact M.rot_ne d (M.distinct_vertex_face' (M.vertexOf_rot d) this)
  have hf_rot_sq_ne : ∀ d, fIdx (M.rot (M.rot d)) ≠ fIdx d := by
    intro d h
    have := eF.injective h
    have hv : M.vertexOf (M.rot (M.rot d)) = M.vertexOf d := by rw [M.vertexOf_rot, M.vertexOf_rot]
    exact M.rot_sq_ne d (M.distinct_vertex_face' hv this)
  have hf_rot_ne_sq : ∀ d, fIdx (M.rot d) ≠ fIdx (M.rot (M.rot d)) := by
    intro d h
    have := eF.injective h
    have hv : M.vertexOf (M.rot d) = M.vertexOf (M.rot (M.rot d)) := by
      rw [M.vertexOf_rot, M.vertexOf_rot, M.vertexOf_rot]
    exact M.rot_ne_rot_sq d (M.distinct_vertex_face' hv this)
  -- For any 3 pairwise distinct elements x, y, z : Fin 3, either y = x - 1 ∧ z = x + 1, or y = x + 1 ∧ z = x - 1
  have hfin3_step : ∀ x y z : Fin 3, y ≠ x → z ≠ x → y ≠ z →
      (y = x - 1 ∧ z = x + 1) ∨ (y = x + 1 ∧ z = x - 1) := by
    intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  -- Define part (0 for A: rot decreases fIdx by 1; 1 for B₀: rot increases fIdx by 1)
  let partOf : D → Fin 2 := fun d => if fIdx (M.rot d) = fIdx d - 1 then 0 else 1
  have hrot_step : ∀ d : D,
      (partOf d = 0 → fIdx (M.rot d) = fIdx d - 1 ∧ fIdx (M.rot (M.rot d)) = fIdx d + 1) ∧
      (partOf d = 1 → fIdx (M.rot d) = fIdx d + 1 ∧ fIdx (M.rot (M.rot d)) = fIdx d - 1) := by
    intro d
    rcases hfin3_step (fIdx d) (fIdx (M.rot d)) (fIdx (M.rot (M.rot d)))
      (hf_rot_ne d) (hf_rot_sq_ne d) (hf_rot_ne_sq d) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor
      · intro _; exact ⟨h1, h2⟩
      · intro hp; simp [partOf, h1] at hp
    · have hne : fIdx (M.rot d) ≠ fIdx d - 1 := by
        rw [h1]; generalize fIdx d = u; fin_cases u <;> decide
      constructor
      · intro hp; simp [partOf, hne] at hp
      · intro _; exact ⟨h1, h2⟩
  have hfin2 : ∀ u : Fin 2, u = 0 ∨ u = 1 := fun u => by fin_cases u <;> simp
  have hpart_rot : ∀ d, partOf (M.rot d) = partOf d := by
    intro d
    rcases hfin2 (partOf d) with h0 | h1
    · rcases (hrot_step d).1 h0 with ⟨ha, hb⟩
      have hc : fIdx (M.rot (M.rot d)) = fIdx (M.rot d) - 1 := by
        rw [ha, hb]; generalize fIdx d = u; fin_cases u <;> decide
      simp [partOf, hc, h0]
    · rcases (hrot_step d).2 h1 with ⟨ha, hb⟩
      have hc : fIdx (M.rot (M.rot d)) ≠ fIdx (M.rot d) - 1 := by
        rw [ha, hb]; generalize fIdx d = u; fin_cases u <;> decide
      simp [partOf, hc, h1]
  have hpart_rev : ∀ d, partOf (M.rev d) = 1 - partOf d := by
    intro d
    -- rot (rev d) = faceNext d has fIdx = fIdx d, and fIdx (rev d) = fIdx (rot d)
    have hfr : fIdx (M.rev d) = fIdx (M.rot d) := by
      dsimp [fIdx]
      have : M.faceOf (M.rot d) = M.faceOf (M.rev d) := M.faceOf_faceNext' (M.rev d)
      rw [this]
    have hfrr : fIdx (M.rot (M.rev d)) = fIdx d := by
      dsimp [fIdx]
      have : M.rot (M.rev d) = M.faceNext d := by rw [M.faceNext_eq_rot_mul_rev]; rfl
      rw [this, M.faceOf_faceNext']
    rcases hfin2 (partOf d) with h0 | h1
    · rcases (hrot_step d).1 h0 with ⟨ha, _⟩
      have hne : fIdx (M.rot (M.rev d)) ≠ fIdx (M.rev d) - 1 := by
        rw [hfrr, hfr, ha]; generalize fIdx d = u; fin_cases u <;> decide
      simp [partOf, hne, h0]
    · rcases (hrot_step d).2 h1 with ⟨ha, _⟩
      have heq : fIdx (M.rot (M.rev d)) = fIdx (M.rev d) - 1 := by
        rw [hfrr, hfr, ha]; generalize fIdx d = u; fin_cases u <;> decide
      simp [partOf, heq, h1]
  -- Define parts A and B₀ as subtypes of M.Vertex
  let partV : M.Vertex → Fin 2 := Quotient.lift partOf (fun d₁ d₂ hrel => by
    have hv : M.vertexOf d₁ = M.vertexOf d₂ := Quotient.sound hrel
    rw [M.vertexOf_eq_iff] at hv
    rcases hv with rfl | rfl | rfl
    · rfl
    · exact (hpart_rot d₁).symm
    · rw [hpart_rot, hpart_rot])
  let PartA := {v : M.Vertex // partV v = 0}
  let PartB := {v : M.Vertex // partV v = 1}
  -- Helper: unique dart at vertex v with face index j (for any v and j)
  have hex_dart_face : ∀ (v : M.Vertex) (j : Fin 3),
      ∃! d : D, M.vertexOf d = v ∧ fIdx d = j := by
    intro v j
    refine Quotient.inductionOn v fun d₀ => ?_
    change ∃! d : D, M.vertexOf d = M.vertexOf d₀ ∧ fIdx d = j
    have h3 : fIdx d₀ = j ∨ fIdx (M.rot d₀) = j ∨ fIdx (M.rot (M.rot d₀)) = j := by
      rcases hfin3_step (fIdx d₀) (fIdx (M.rot d₀)) (fIdx (M.rot (M.rot d₀)))
        (hf_rot_ne d₀) (hf_rot_sq_ne d₀) (hf_rot_ne_sq d₀) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; generalize fIdx d₀ = u; fin_cases u <;> fin_cases j <;> decide
      · rw [h1, h2]; generalize fIdx d₀ = u; fin_cases u <;> fin_cases j <;> decide
    have hex : ∃ d : D, M.vertexOf d = M.vertexOf d₀ ∧ fIdx d = j := by
      rcases h3 with h | h | h
      · exact ⟨d₀, rfl, h⟩
      · exact ⟨M.rot d₀, M.vertexOf_rot d₀, h⟩
      · exact ⟨M.rot (M.rot d₀), by rw [M.vertexOf_rot, M.vertexOf_rot], h⟩
    rcases hex with ⟨d, hdv, hdf⟩
    refine ⟨d, ⟨hdv, hdf⟩, fun d' ⟨hd'v, hd'f⟩ => ?_⟩
    exact M.distinct_vertex_face' (hd'v.trans hdv.symm) (eF.injective (hd'f.trans hdf.symm))
  -- Unique dart at v ∈ PartA with matching j (i.e. fIdx = j)
  let dartA (v : PartA) (j : Fin 3) : D := Classical.choose (hex_dart_face v.1 j)
  have hdartA_spec (v : PartA) (j : Fin 3) :
      M.vertexOf (dartA v j) = v.1 ∧ fIdx (dartA v j) = j :=
    (Classical.choose_spec (hex_dart_face v.1 j)).1
  have hdartA_part (v : PartA) (j : Fin 3) : partOf (dartA v j) = 0 := by
    have h : partV (M.vertexOf (dartA v j)) = partV v.1 := congrArg partV (hdartA_spec v j).1
    exact h.trans v.2
  -- Unique dart at v ∈ PartB with matching j (i.e. fIdx = j - 1)
  let dartB (v : PartB) (j : Fin 3) : D := Classical.choose (hex_dart_face v.1 (j - 1))
  have hdartB_spec (v : PartB) (j : Fin 3) :
      M.vertexOf (dartB v j) = v.1 ∧ fIdx (dartB v j) = j - 1 :=
    (Classical.choose_spec (hex_dart_face v.1 (j - 1))).1
  have hdartB_part (v : PartB) (j : Fin 3) : partOf (dartB v j) = 1 := by
    have h : partV (M.vertexOf (dartB v j)) = partV v.1 := congrArg partV (hdartB_spec v j).1
    exact h.trans v.2
  -- Matching bijection matchEquiv j : PartA ≃ PartB
  let matchEquiv (j : Fin 3) : PartA ≃ PartB :=
    { toFun := fun v => ⟨M.vertexOf (M.rev (dartA v j)), by
        change partOf (M.rev (dartA v j)) = 1
        rw [hpart_rev, hdartA_part]; rfl⟩
      invFun := fun w => ⟨M.vertexOf (M.rev (dartB w j)), by
        change partOf (M.rev (dartB w j)) = 0
        rw [hpart_rev, hdartB_part]; rfl⟩
      left_inv := fun v => by
        apply Subtype.ext
        dsimp only
        have huniq := (Classical.choose_spec (hex_dart_face (M.vertexOf (M.rev (dartA v j))) (j - 1))).2
        have hfr : fIdx (M.rev (dartA v j)) = j - 1 := by
          have : fIdx (M.rev (dartA v j)) = fIdx (M.rot (dartA v j)) :=
            congrArg eF (M.faceOf_faceNext' _).symm
          rw [this, ((hrot_step (dartA v j)).1 (hdartA_part v j)).1, (hdartA_spec v j).2]
        have heq : M.rev (dartA v j) = dartB ⟨M.vertexOf (M.rev (dartA v j)), by
            change partOf (M.rev (dartA v j)) = 1; rw [hpart_rev, hdartA_part]; rfl⟩ j :=
          huniq (M.rev (dartA v j)) ⟨rfl, hfr⟩
        rw [← heq, M.rev_apply_rev, (hdartA_spec v j).1]
      right_inv := fun w => by
        apply Subtype.ext
        dsimp only
        have huniq := (Classical.choose_spec (hex_dart_face (M.vertexOf (M.rev (dartB w j))) j)).2
        have hfr : fIdx (M.rev (dartB w j)) = j := by
          have : fIdx (M.rev (dartB w j)) = fIdx (M.rot (dartB w j)) :=
            congrArg eF (M.faceOf_faceNext' _).symm
          rw [this, ((hrot_step (dartB w j)).2 (hdartB_part w j)).1, (hdartB_spec w j).2]
          simp
        have heq : M.rev (dartB w j) = dartA ⟨M.vertexOf (M.rev (dartB w j)), by
            change partOf (M.rev (dartB w j)) = 0; rw [hpart_rev, hdartB_part]; rfl⟩ j :=
          huniq (M.rev (dartB w j)) ⟨rfl, hfr⟩
        rw [← heq, M.rev_apply_rev, (hdartB_spec w j).1] }
  -- Parameterize PartA ≃ Fin k and PartB ≃ Fin k via matchEquiv 0
  let k : ℕ := Fintype.card PartA
  let eA : PartA ≃ Fin k := Fintype.equivFin PartA
  let eB : PartB ≃ Fin k := (matchEquiv 0).symm.trans eA
  let pPerm (j : Fin 3) : Equiv.Perm (Fin k) := eA.symm.trans ((matchEquiv j).trans eB)
  have hp0 : pPerm 0 = 1 := by
    ext x; simp [pPerm, eB]
  let a : Equiv.Perm (Fin k) := pPerm 1
  let b : Equiv.Perm (Fin k) := pPerm 2
  have hp_eq : ∀ j : Fin 3, threeFaceMatching a b j = pPerm j := by
    intro j; fin_cases j
    · exact hp0.symm
    · rfl
    · rfl
  -- Build the dart bijection e : D ≃ Fin 2 × Fin 3 × Fin k
  let e : D ≃ Fin 2 × Fin 3 × Fin k :=
    { toFun := fun d =>
        if h0 : partOf d = 0 then
          (0, fIdx d, eA ⟨M.vertexOf d, h0⟩)
        else
          (1, fIdx d + 1, eA ⟨M.vertexOf (M.rev d), by
            change partOf (M.rev d) = 0
            rw [hpart_rev]
            rcases hfin2 (partOf d) with h | h
            · exact absurd h h0
            · rw [h]; rfl⟩)
      invFun := fun ⟨s, j, x⟩ =>
        if s = 0 then dartA (eA.symm x) j else M.rev (dartA (eA.symm x) j)
      left_inv := fun d => by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        by_cases h0 : partOf d = 0
        · simp only [h0, ↓reduceDIte, ↓reduceIte, Equiv.symm_apply_apply]
          exact ((Classical.choose_spec (hex_dart_face (M.vertexOf d) (fIdx d))).2 d ⟨rfl, rfl⟩).symm
        · simp only [h0, ↓reduceDIte, h10, ↓reduceIte, Equiv.symm_apply_apply]
          have h1 : partOf d = 1 := by
            rcases hfin2 (partOf d) with h | h
            · exact absurd h h0
            · exact h
          have hfr : fIdx (M.rev d) = fIdx d + 1 := by
            have : fIdx (M.rev d) = fIdx (M.rot d) := congrArg eF (M.faceOf_faceNext' _).symm
            rw [this, ((hrot_step d).2 h1).1]
          have huniq := (Classical.choose_spec
            (hex_dart_face (M.vertexOf (M.rev d)) (fIdx d + 1))).2 (M.rev d) ⟨rfl, hfr⟩
          change M.rev (Classical.choose (hex_dart_face (M.vertexOf (M.rev d)) (fIdx d + 1))) = d
          rw [← huniq, M.rev_apply_rev]
      right_inv := fun ⟨s, j, x⟩ => by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        rcases hfin2 s with rfl | rfl
        · simp only [↓reduceIte, hdartA_part, ↓reduceDIte]
          refine Prod.ext rfl (Prod.ext (hdartA_spec (eA.symm x) j).2 ?_)
          have hv : (⟨M.vertexOf (dartA (eA.symm x) j), hdartA_part (eA.symm x) j⟩ : PartA) =
              eA.symm x := Subtype.ext (hdartA_spec (eA.symm x) j).1
          rw [hv, Equiv.apply_symm_apply]
        · have hr1 : partOf (M.rev (dartA (eA.symm x) j)) = 1 := by
            rw [hpart_rev, hdartA_part]; rfl
          have hr0 : partOf (M.rev (dartA (eA.symm x) j)) ≠ 0 := by rw [hr1]; decide
          simp only [h10, ↓reduceIte, hr0, ↓reduceDIte]
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · have hfr : fIdx (M.rev (dartA (eA.symm x) j)) = j - 1 := by
              have : fIdx (M.rev (dartA (eA.symm x) j)) = fIdx (M.rot (dartA (eA.symm x) j)) :=
                congrArg eF (M.faceOf_faceNext' _).symm
              rw [this, ((hrot_step _).1 (hdartA_part _ _)).1, (hdartA_spec _ _).2]
            simp [hfr]
          · have hv1 : M.vertexOf (M.rev (M.rev (dartA (eA.symm x) j))) = (eA.symm x).1 := by
              rw [M.rev_apply_rev]; exact (hdartA_spec _ _).1
            have hv : (⟨M.vertexOf (M.rev (M.rev (dartA (eA.symm x) j))), by
                change partOf (M.rev (M.rev (dartA (eA.symm x) j))) = 0
                rw [M.rev_apply_rev]; exact hdartA_part _ _⟩ : PartA) = eA.symm x :=
              Subtype.ext hv1
            rw [hv, Equiv.apply_symm_apply] }
  -- Check IsThreeFaceIso M k a b e
  have hiso : IsThreeFaceIso M k a b e := by
    constructor
    · intro d
      obtain ⟨⟨s, j, x⟩, rfl⟩ := e.symm.surjective d
      rw [Equiv.apply_symm_apply]
      rcases hfin2 s with rfl | rfl
      · have : M.rev (e.symm (0, j, x)) = e.symm (1, j, x) := rfl
        rw [this, Equiv.apply_symm_apply]; rfl
      · have : M.rev (e.symm (1, j, x)) = e.symm (0, j, x) := by
          change M.rev (M.rev (dartA (eA.symm x) j)) = dartA (eA.symm x) j
          exact M.rev_apply_rev _
        rw [this, Equiv.apply_symm_apply]; rfl
    · intro d
      obtain ⟨⟨s, j, x⟩, rfl⟩ := e.symm.surjective d
      rw [Equiv.apply_symm_apply]
      rcases hfin2 s with rfl | rfl
      · -- d = dartA (eA.symm x) j. M.faceNext d = M.rot (M.rev d)
        -- Its vertex is matchEquiv j (eA.symm x) ∈ PartB, its fIdx is j = (j + 1) - 1,
        -- so M.faceNext d = dartB (matchEquiv j (eA.symm x)) (j + 1),
        -- whose rev has A-vertex = (matchEquiv (j + 1)).symm (matchEquiv j (eA.symm x))!
        set d₀ := dartA (eA.symm x) j
        have hfn_p1 : partOf (M.faceNext d₀) = 1 := by
          have : M.faceNext d₀ = M.rot (M.rev d₀) := by rw [M.faceNext_eq_rot_mul_rev]; rfl
          rw [this, hpart_rot, hpart_rev, hdartA_part]; rfl
        have hfn_ne0 : partOf (M.faceNext d₀) ≠ 0 := by rw [hfn_p1]; decide
        have hfn_f : fIdx (M.faceNext d₀) = j := by
          dsimp [fIdx]; rw [M.faceOf_faceNext']; exact (hdartA_spec _ _).2
        have hfn_v : M.vertexOf (M.faceNext d₀) = (matchEquiv j (eA.symm x)).1 := by
          rw [M.vertexOf_faceNext_eq_vertexOf_rev]; rfl
        have hfn_eq_dartB : M.faceNext d₀ = dartB (matchEquiv j (eA.symm x)) (j + 1) := by
          have huniq := (Classical.choose_spec
            (hex_dart_face (matchEquiv j (eA.symm x)).1 (j + 1 - 1))).2
          exact huniq (M.faceNext d₀) ⟨hfn_v, by simpa using hfn_f⟩
        have hrev_v1 : M.vertexOf (M.rev (M.faceNext d₀)) =
            ((matchEquiv (j + 1)).symm (matchEquiv j (eA.symm x))).1 := by
          rw [hfn_eq_dartB]; rfl
        have hrev_v : (⟨M.vertexOf (M.rev (M.faceNext d₀)), by
            change partOf (M.rev (M.faceNext d₀)) = 0; rw [hpart_rev, hfn_p1]; rfl⟩ : PartA) =
            (matchEquiv (j + 1)).symm (matchEquiv j (eA.symm x)) :=
          Subtype.ext hrev_v1
        change e (M.faceNext d₀) = (1, j + 1, (threeFaceMatching a b (j + 1))⁻¹ (threeFaceMatching a b j x))
        dsimp only [e, Equiv.coe_fn_mk]
        simp only [hfn_ne0, ↓reduceDIte, hfn_f, hrev_v]
        congr 2
        rw [hp_eq (j + 1), hp_eq j]
        change eA ((matchEquiv (j + 1)).symm (matchEquiv j (eA.symm x))) =
          ((eA.symm.trans ((matchEquiv (j + 1)).trans eB))⁻¹ *
            (eA.symm.trans ((matchEquiv j).trans eB))) x
        simp [Equiv.Perm.mul_apply, Equiv.trans_apply]
      · set d₀ := dartA (eA.symm x) j
        have hfn_eq : M.faceNext (M.rev d₀) = M.rot d₀ := rfl
        have hfn_p0 : partOf (M.rot d₀) = 0 := by rw [hpart_rot, hdartA_part]
        have hfn_f : fIdx (M.rot d₀) = j - 1 := by
          rw [((hrot_step d₀).1 (hdartA_part _ _)).1, (hdartA_spec _ _).2]
        have hfn_v1 : M.vertexOf (M.rot d₀) = (eA.symm x).1 := by
          rw [M.vertexOf_rot]; exact (hdartA_spec _ _).1
        have hfn_v : (⟨M.vertexOf (M.rot d₀), hfn_p0⟩ : PartA) = eA.symm x :=
          Subtype.ext hfn_v1
        change e (M.faceNext (M.rev d₀)) = (0, j - 1, x)
        rw [hfn_eq]
        dsimp only [e, Equiv.coe_fn_mk]
        simp only [hfn_p0, ↓reduceDIte, hfn_f, hfn_v, Equiv.apply_symm_apply]
  -- Now prove IsFullCycle for tfReturn a b j (j = 0, 1, 2) from face transitivity
  have hfull_ret : ∀ j : Fin 3, IsFullCycle (tfReturn a b j) := by
    intro j x y
    -- Both e.symm (0, j, x) and e.symm (0, j, y) have faceOf = eF.symm j!
    have hf_eq : M.faceOf (e.symm (0, j, x)) = M.faceOf (e.symm (0, j, y)) := by
      apply eF.injective
      change fIdx (dartA (eA.symm x) j) = fIdx (dartA (eA.symm y) j)
      rw [(hdartA_spec _ _).2, (hdartA_spec _ _).2]
    rcases (M.faceOf_eq_iff _ _).mp hf_eq with ⟨n, hn⟩
    -- Transport (M.faceNext ^ n) along e
    have hzpow : ∀ m : ℤ, ∀ u : D, e ((M.faceNext ^ m) u) = (threeFaceNext a b ^ m) (e u) := by
      intro m u
      induction m using Int.induction_on with
      | zero => simp
      | succ r ih =>
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hiso.2, ih, zpow_add, zpow_one]; rfl
      | pred r ih =>
        apply (threeFaceNext a b).injective
        have h1 : M.faceNext ((M.faceNext ^ (-(r : ℤ) - 1)) u) = (M.faceNext ^ (-(r : ℤ))) u := by
          calc M.faceNext ((M.faceNext ^ (-(r : ℤ) - 1)) u)
              = (M.faceNext ^ (1 + (-(r : ℤ) - 1))) u := by rw [zpow_add, zpow_one]; rfl
            _ = (M.faceNext ^ (-(r : ℤ))) u := by ring_nf
        have h2 : threeFaceNext a b ((threeFaceNext a b ^ (-(r : ℤ) - 1)) (e u)) =
            (threeFaceNext a b ^ (-(r : ℤ))) (e u) := by
          calc threeFaceNext a b ((threeFaceNext a b ^ (-(r : ℤ) - 1)) (e u))
              = (threeFaceNext a b ^ (1 + (-(r : ℤ) - 1))) (e u) := by rw [zpow_add, zpow_one]; rfl
            _ = (threeFaceNext a b ^ (-(r : ℤ))) (e u) := by ring_nf
        rw [← hiso.2, h1, ih, h2]
    have hstep := congrArg e hn
    rw [hzpow n, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hstep
    -- Since threeFaceNext flips s at every step, n must be even: n = 2 * m
    have hflip_s : ∀ m : ℤ, ∀ u : Fin 2 × Fin 3 × Fin k,
        ((threeFaceNext a b ^ m) u).1 = if m % 2 = 0 then u.1 else 1 - u.1 := by
      intro m u
      induction m using Int.induction_on with
      | zero => simp
      | succ r ih =>
        have hstep1 : ((threeFaceNext a b ^ ((r : ℤ) + 1)) u).1 =
            1 - ((threeFaceNext a b ^ (r : ℤ)) u).1 := by
          rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
          rcases (threeFaceNext a b ^ (r : ℤ)) u with ⟨s', j', x'⟩
          fin_cases s' <;> simp [threeFaceNext]
        rw [hstep1, ih]
        rcases Int.emod_two_eq_zero_or_one (r : ℤ) with hr | hr
        · have hr1 : ((r : ℤ) + 1) % 2 ≠ 0 := by omega
          simp [hr, hr1]
        · have hr1 : ((r : ℤ) + 1) % 2 = 0 := by omega
          have hr0 : (r : ℤ) % 2 ≠ 0 := by omega
          simp only [hr0, hr1, ↓reduceIte]
          rcases u with ⟨su, _, _⟩; fin_cases su <;> rfl
      | pred r ih =>
        have hstep1 : ((threeFaceNext a b ^ (-(r : ℤ))) u).1 =
            1 - ((threeFaceNext a b ^ (-(r : ℤ) - 1)) u).1 := by
          have h2 : (threeFaceNext a b ^ (-(r : ℤ))) u =
              threeFaceNext a b ((threeFaceNext a b ^ (-(r : ℤ) - 1)) u) := by
            calc (threeFaceNext a b ^ (-(r : ℤ))) u
                = (threeFaceNext a b ^ (1 + (-(r : ℤ) - 1))) u := by ring_nf
              _ = threeFaceNext a b ((threeFaceNext a b ^ (-(r : ℤ) - 1)) u) := by
                  rw [zpow_add, zpow_one]; rfl
          rw [h2]
          rcases (threeFaceNext a b ^ (-(r : ℤ) - 1)) u with ⟨s', j', x'⟩
          fin_cases s' <;> simp [threeFaceNext]
        have hs' : ((threeFaceNext a b ^ (-(r : ℤ) - 1)) u).1 =
            1 - ((threeFaceNext a b ^ (-(r : ℤ))) u).1 := by
          rw [hstep1]
          generalize ((threeFaceNext a b ^ (-(r : ℤ) - 1)) u).1 = su
          fin_cases su <;> rfl
        rw [hs', ih]
        rcases Int.emod_two_eq_zero_or_one (-(r : ℤ)) with hr | hr
        · have hr1 : (-(r : ℤ) - 1) % 2 ≠ 0 := by omega
          simp [hr, hr1]
        · have hr1 : (-(r : ℤ) - 1) % 2 = 0 := by omega
          have hr0 : (-(r : ℤ)) % 2 ≠ 0 := by omega
          simp only [hr0, hr1, ↓reduceIte]
          rcases u with ⟨su, _, _⟩; fin_cases su <;> rfl
    have hns0 := congrArg Prod.fst hstep
    rw [hflip_s n (0, j, x)] at hns0
    have hn_even : n % 2 = 0 := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hns0
      exact absurd hns0 (by decide)
    have hn2 : n = 2 * (n / 2) := by omega
    rw [hn2, threeFaceNext_zpow_two_zero] at hstep
    exact ⟨n / 2, congrArg (fun t => t.2.2) hstep⟩
  have ha : IsFullCycle a := by
    have := hfull_ret 0; rw [tfReturn_zero] at this
    simpa using isFullCycle_inv this
  have hba : IsFullCycle (b⁻¹ * a) := by
    have := hfull_ret 1; rwa [tfReturn_one] at this
  have hb : IsFullCycle b := by
    have := hfull_ret 2; rwa [tfReturn_two] at this
  have hcardV : Nat.card M.Vertex = 2 * k := by
    have hD : Nat.card D = 6 * k := by
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_fin]
      ring
    have h3V := M.card_darts_eq_three_mul_vertex
    omega
  have hk_pos : 0 < k := by
    have hpos : 0 < Nat.card M.Vertex := Nat.card_pos_iff.mpr ⟨M.nonempty_vertex, inferInstance⟩
    omega
  have hk_odd : Odd k := by
    have hprod : b * (b⁻¹ * a) * a⁻¹ = 1 := by group
    have hsign := congrArg Equiv.Perm.sign hprod
    rw [map_mul, map_mul, map_inv, map_one,
      isFullCycle_sign_odd hk_pos hb, isFullCycle_sign_odd hk_pos hba,
      isFullCycle_sign_odd hk_pos ha] at hsign
    have hinv_neg : ((-1 : ℤˣ) ^ (k - 1))⁻¹ = (-1 : ℤˣ) ^ (k - 1) := by
      rw [← inv_pow]; simp
    rw [hinv_neg, ← pow_add, ← pow_add] at hsign
    have heven : Even (k - 1 + (k - 1) + (k - 1)) := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      rcases hodd with ⟨m, hm⟩
      rw [hm, pow_add, pow_mul] at hsign
      norm_num at hsign
    rcases heven with ⟨m, hm⟩
    exact ⟨m - (k - 1), by omega⟩
  exact ⟨k, hk_odd, a, b, e, ha, hb, hba, hiso, hcardV⟩

/-! ## Explicit Face-Turn Action and Necessity on `mkThreeFaceMap` (§7) -/

/-- The `i`-th transposition `t_i = (i, i+1)` on `Fin 3`. -/
def tFin3 (i : Fin 3) : Equiv.Perm (Fin 3) := Equiv.swap i (i + 1)

lemma tFin3_zero : tFin3 0 = t0Fin3 := rfl
lemma tFin3_one : tFin3 1 = rhoFin3 ^ 2 * t0Fin3 := by
  ext x; fin_cases x <;> decide
lemma tFin3_two : tFin3 2 = rhoFin3 * t0Fin3 := by
  ext x; fin_cases x <;> decide
lemma tFin3_sign (i : Fin 3) : Equiv.Perm.sign (tFin3 i) = -1 := by
  fin_cases i <;> exact Equiv.Perm.sign_swap (by decide)
lemma rhoFin3_cube : rhoFin3 ^ 3 = 1 := by ext x; fin_cases x <;> decide
lemma t0Fin3_mul_rhoFin3 : t0Fin3 * rhoFin3 = rhoFin3 ^ 2 * t0Fin3 := by
  ext x; fin_cases x <;> decide
lemma t0Fin3_sq : t0Fin3 * t0Fin3 = 1 := by ext x; fin_cases x <;> decide

lemma mkThreeFaceMap_faceEquiv_faceOf {k : ℕ} (hk : Odd k) {a b : Equiv.Perm (Fin k)}
    (ha : IsFullCycle a) (hb : IsFullCycle b) (hba : IsFullCycle (b⁻¹ * a))
    (d : Fin 2 × Fin 3 × Fin k) :
    mkThreeFaceMap_faceEquiv hk ha hb hba ((mkThreeFaceMap k hk a b ha hb hba).faceOf d) =
      tfFaceIdx d := rfl

lemma mkThreeFaceMap_turnCorner_coords {k : ℕ} (hk : Odd k) {a b : Equiv.Perm (Fin k)}
    (ha : IsFullCycle a) (hb : IsFullCycle b) (hba : IsFullCycle (b⁻¹ * a))
    (i : Fin 3) (pt : Fin 2) (v : Fin k) (cl : Fin 3) :
    threeFaceCornerEquiv a b
      ((mkThreeFaceMap k hk a b ha hb hba).turnCorner
        ((mkThreeFaceMap_faceEquiv hk ha hb hba).symm i)
        ((threeFaceCornerEquiv a b).symm (pt, v, cl))) =
      if pt = 0 then (1, threeFaceMatching a b i v, tFin3 i cl)
      else (0, (threeFaceMatching a b (i + 1))⁻¹ v, tFin3 i cl) := by
  let M := mkThreeFaceMap k hk a b ha hb hba
  let eF := mkThreeFaceMap_faceEquiv hk ha hb hba
  let F := eF.symm i
  have hface_iff : ∀ d : Fin 2 × Fin 3 × Fin k, M.faceOf d = F ↔ tfFaceIdx d = i := by
    intro d
    constructor
    · intro h
      have h1 := congrArg eF h
      rwa [mkThreeFaceMap_faceEquiv_faceOf, Equiv.apply_symm_apply] at h1
    · intro h
      apply eF.injective
      rw [mkThreeFaceMap_faceEquiv_faceOf, Equiv.apply_symm_apply, h]
  have hfn_eq : ∀ d, M.faceNext d = threeFaceNext a b d := fun _ => rfl
  have hrot_eq : ∀ d, M.rot d =
      if d.1 = 0 then (0, d.2.1 - 1, d.2.2)
      else (1, d.2.1 + 1, (threeFaceMatching a b (d.2.1 + 1))⁻¹ (threeFaceMatching a b d.2.1 d.2.2)) :=
    threeFaceRot_apply a b
  have hfin2 : ∀ u : Fin 2, u = 0 ∨ u = 1 := fun u => by fin_cases u <;> simp
  have hfin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := fun j => by fin_cases j <;> simp
  have hneg1 : (-1 : Fin 3) = 2 := rfl
  have h1symm : (1 : Equiv.Perm (Fin k)).symm = 1 := rfl
  have hrot_symm_eq : ∀ d, M.rot.symm d =
      if d.1 = 0 then (0, d.2.1 + 1, d.2.2)
      else (1, d.2.1 - 1, (threeFaceMatching a b (d.2.1 - 1))⁻¹ (threeFaceMatching a b d.2.1 d.2.2)) := by
    intro ⟨s, j, x⟩
    apply M.rot.injective
    rw [Equiv.apply_symm_apply]
    rcases hfin2 s with rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
      simp [hrot_eq, threeFaceMatching, hneg1]
  change threeFaceCornerEquiv a b (M.turnCornerFn F ((threeFaceCornerEquiv a b).symm (pt, v, cl))) = _
  unfold OrientedCubicMap.turnCornerFn
  rcases hfin2 pt with rfl | rfl <;> rcases hfin3 i with rfl | rfl | rfl <;>
    rcases hfin3 cl with rfl | rfl | rfl <;>
    simp [threeFaceCornerEquiv, hface_iff, hrot_eq, hrot_symm_eq, hfn_eq, tfFaceIdx,
      threeFaceNext, threeFaceMatching, tFin3, hneg1, h1symm, Equiv.swap_apply_def]

lemma mkThreeFaceMap_turnSide_coords {k : ℕ} (hk : Odd k) {a b : Equiv.Perm (Fin k)}
    (ha : IsFullCycle a) (hb : IsFullCycle b) (hba : IsFullCycle (b⁻¹ * a))
    (i : Fin 3) (sb : Fin 2) (j : Fin 3) (x : Fin k) :
    (mkThreeFaceMap k hk a b ha hb hba).turnSide
        ((mkThreeFaceMap_faceEquiv hk ha hb hba).symm i) (sb, j, x) =
      (if j = i ∨ j = i + 1 then 1 - sb else sb,
       tFin3 i j,
       if j = i then tfReturn a b i x else x) := by
  let M := mkThreeFaceMap k hk a b ha hb hba
  let eF := mkThreeFaceMap_faceEquiv hk ha hb hba
  let F := eF.symm i
  have hface_iff : ∀ d : Fin 2 × Fin 3 × Fin k, M.faceOf d = F ↔ tfFaceIdx d = i := by
    intro d
    constructor
    · intro h
      have h1 := congrArg eF h
      rwa [mkThreeFaceMap_faceEquiv_faceOf, Equiv.apply_symm_apply] at h1
    · intro h
      apply eF.injective
      rw [mkThreeFaceMap_faceEquiv_faceOf, Equiv.apply_symm_apply, h]
  have hrev_eq : ∀ d, M.rev d = threeFaceRev k d := fun _ => rfl
  have hfn_eq : ∀ d, M.faceNext d = threeFaceNext a b d := fun _ => rfl
  have hfin2 : ∀ u : Fin 2, u = 0 ∨ u = 1 := fun u => by fin_cases u <;> simp
  have hfin3 : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 := fun u => by fin_cases u <;> simp
  have hneg1 : (-1 : Fin 3) = 2 := rfl
  have h1symm : (1 : Equiv.Perm (Fin k)).symm = 1 := rfl
  change M.turnSideFn F (sb, j, x) = _
  unfold OrientedCubicMap.turnSideFn
  rcases hfin2 sb with rfl | rfl <;> rcases hfin3 i with rfl | rfl | rfl <;>
    rcases hfin3 j with rfl | rfl | rfl <;>
    simp [hface_iff, hrev_eq, hfn_eq, tfFaceIdx, threeFaceRev, threeFaceNext,
      tfReturn, threeFaceMatching, tFin3, hneg1, h1symm, Equiv.swap_apply_def]

lemma threeFaceForcedPi_mul {G : Type*} [Group G] (χ : G →* Multiplicative (ZMod 3))
    (u₁ w₁ u₂ w₂ : G) (e₁ e₂ : Bool) :
    threeFaceForcedPi χ u₁ w₁ e₁ * threeFaceForcedPi χ u₂ w₂ e₂ =
      threeFaceForcedPi χ
        (if e₂ then w₁ * u₂ else u₁ * u₂)
        (if e₂ then u₁ * w₂ else w₁ * w₂)
        (xor e₁ e₂) := by
  have hpow_zmod : ∀ x y : ZMod 3,
      rhoFin3 ^ x.val * rhoFin3 ^ y.val = rhoFin3 ^ (x + y).val := by
    intro x y; fin_cases x <;> fin_cases y <;> decide
  have ht0_rho : ∀ x : ZMod 3,
      t0Fin3 * rhoFin3 ^ x.val = rhoFin3 ^ (-x).val * t0Fin3 := by
    intro x; fin_cases x <;> decide
  have ht0_sq' : t0Fin3 * t0Fin3 = 1 := t0Fin3_sq
  have hχmul : ∀ g₁ g₂ : G,
      Multiplicative.toAdd (χ (g₁ * g₂)) =
        Multiplicative.toAdd (χ g₁) + Multiplicative.toAdd (χ g₂) := fun g₁ g₂ => by
    rw [map_mul]; rfl
  cases e₁ <;> cases e₂
  · simp only [threeFaceForcedPi, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, hpow_zmod, hχmul]
    congr 2; ring
  · simp only [threeFaceForcedPi, Bool.false_eq_true, ↓reduceIte, Bool.false_xor,
      ← mul_assoc, hpow_zmod, hχmul]
    congr 3; ring
  · simp only [threeFaceForcedPi, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    calc (rhoFin3 ^ (Multiplicative.toAdd (χ u₁) - Multiplicative.toAdd (χ w₁) - 1).val * t0Fin3) *
          rhoFin3 ^ (Multiplicative.toAdd (χ w₂) - Multiplicative.toAdd (χ u₂)).val
        = rhoFin3 ^ (Multiplicative.toAdd (χ u₁) - Multiplicative.toAdd (χ w₁) - 1).val *
          (t0Fin3 * rhoFin3 ^ (Multiplicative.toAdd (χ w₂) - Multiplicative.toAdd (χ u₂)).val) := by
          group
      _ = rhoFin3 ^ (Multiplicative.toAdd (χ u₁) - Multiplicative.toAdd (χ w₁) - 1).val *
          rhoFin3 ^ (-(Multiplicative.toAdd (χ w₂) - Multiplicative.toAdd (χ u₂))).val *
          t0Fin3 := by rw [ht0_rho]; group
      _ = rhoFin3 ^ (Multiplicative.toAdd (χ (u₁ * u₂)) -
            Multiplicative.toAdd (χ (w₁ * w₂)) - 1).val * t0Fin3 := by
          rw [hpow_zmod, hχmul, hχmul]; congr 3; ring
  · simp only [threeFaceForcedPi, ↓reduceIte, Bool.xor_self, Bool.false_eq_true]
    calc (rhoFin3 ^ (Multiplicative.toAdd (χ u₁) - Multiplicative.toAdd (χ w₁) - 1).val * t0Fin3) *
          (rhoFin3 ^ (Multiplicative.toAdd (χ u₂) - Multiplicative.toAdd (χ w₂) - 1).val * t0Fin3)
        = rhoFin3 ^ (Multiplicative.toAdd (χ u₁) - Multiplicative.toAdd (χ w₁) - 1).val *
          (t0Fin3 * rhoFin3 ^ (Multiplicative.toAdd (χ u₂) - Multiplicative.toAdd (χ w₂) - 1).val) *
          t0Fin3 := by group
      _ = rhoFin3 ^ (Multiplicative.toAdd (χ u₁) - Multiplicative.toAdd (χ w₁) - 1).val *
          rhoFin3 ^ (-(Multiplicative.toAdd (χ u₂) - Multiplicative.toAdd (χ w₂) - 1)).val *
          (t0Fin3 * t0Fin3) := by rw [ht0_rho]; group
      _ = rhoFin3 ^ (Multiplicative.toAdd (χ (u₁ * w₂)) - Multiplicative.toAdd (χ (w₁ * u₂))).val := by
          rw [ht0_sq', mul_one, hpow_zmod, hχmul, hχmul]; congr 2; ring

lemma threeFaceAllowed_one {k : ℕ} (a b : Equiv.Perm (Fin k)) :
    ThreeFaceAllowed a b 1 1 := by
  refine ⟨1, 1, false, 1, fun _ => 1, fun _ => 0, by simp, ?_, by simp, by simp, ?_, ?_⟩
  · intro χ _ _
    simp [threeFaceForcedPi]
  · intro pt v cl; fin_cases pt <;> simp
  · intro sb j x; simp

lemma threeFaceAllowed_mul {k : ℕ} {a b : Equiv.Perm (Fin k)}
    {c₁ s₁ c₂ s₂ : Equiv.Perm (Fin 2 × Fin 3 × Fin k)}
    (h₁ : ThreeFaceAllowed a b c₁ s₁) (h₂ : ThreeFaceAllowed a b c₂ s₂) :
    ThreeFaceAllowed a b (c₁ * c₂) (s₁ * s₂) := by
  rcases h₁ with ⟨u₁, w₁, e₁, π₁, y₁, f₁, hsg₁, hχ₁, hab₁, hf₁, hc₁, hs₁⟩
  rcases h₂ with ⟨u₂, w₂, e₂, π₂, y₂, f₂, hsg₂, hχ₂, hab₂, hf₂, hc₂, hs₂⟩
  refine ⟨if e₂ then w₁ * u₂ else u₁ * u₂, if e₂ then u₁ * w₂ else w₁ * w₂,
    xor e₁ e₂, π₁ * π₂, fun j => y₁ (π₂ j) * y₂ j, fun j => f₁ (π₂ j) + f₂ j,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_mul, hsg₁, hsg₂]; cases e₁ <;> cases e₂ <;> simp
  · intro χ hχa hχb
    rw [hχ₁ χ hχa hχb, hχ₂ χ hχa hχb, threeFaceForcedPi_mul]
  · have hprod : (∏ i : Fin 3, Abelianization.of (y₁ (π₂ i) * y₂ i)) =
        (∏ i : Fin 3, Abelianization.of (y₁ (π₂ i))) * (∏ i : Fin 3, Abelianization.of (y₂ i)) := by
      simp [map_mul, Finset.prod_mul_distrib]
    rw [hprod, Equiv.prod_comp π₂ (fun i => Abelianization.of (y₁ i)), hab₁, hab₂]
    cases e₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, map_mul] <;> ac_rfl
  · rw [Finset.sum_add_distrib, Equiv.sum_comp π₂ f₁, hf₁, hf₂, add_zero]
  · intro pt v cl
    have hcomp : threeFaceCornerEquiv a b ((c₁ * c₂) ((threeFaceCornerEquiv a b).symm (pt, v, cl))) =
        threeFaceCornerEquiv a b (c₁ ((threeFaceCornerEquiv a b).symm
          (threeFaceCornerEquiv a b (c₂ ((threeFaceCornerEquiv a b).symm (pt, v, cl)))))) := by
      simp [Equiv.Perm.mul_apply]
    rw [hcomp, hc₂ pt v cl]
    cases e₁ <;> cases e₂ <;> fin_cases pt <;> simp [hc₁]
  · intro sb j x
    rw [Equiv.Perm.mul_apply, hs₂, hs₁]
    dsimp only
    congr 1
    have hflip : ∀ (s : Fin 2) (a1 a2 : ZMod 2),
        (if a1 = 0 then (if a2 = 0 then s else 1 - s)
          else 1 - (if a2 = 0 then s else 1 - s)) =
          if a1 + a2 = 0 then s else 1 - s := by
      intro s a1 a2; fin_cases s <;> fin_cases a1 <;> fin_cases a2 <;> decide
    exact hflip sb (f₁ (π₂ j)) (f₂ j)

lemma threeFaceAllowed_inv {k : ℕ} {a b : Equiv.Perm (Fin k)}
    {c s : Equiv.Perm (Fin 2 × Fin 3 × Fin k)}
    (h : ThreeFaceAllowed a b c s) :
    ThreeFaceAllowed a b c⁻¹ s⁻¹ := by
  let g : Equiv.Perm (Fin 2 × Fin 3 × Fin k) × Equiv.Perm (Fin 2 × Fin 3 × Fin k) := (c, s)
  have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
  have hpos : 0 < orderOf g := hfin.orderOf_pos
  have hpow : ∀ n : ℕ, ThreeFaceAllowed a b (c ^ n) (s ^ n) := by
    intro n
    induction n with
    | zero => exact threeFaceAllowed_one a b
    | succ m ih => exact threeFaceAllowed_mul ih h
  have hinv_eq : (c⁻¹, s⁻¹) = (c ^ (orderOf g - 1), s ^ (orderOf g - 1)) := by
    have hord : g ^ orderOf g = 1 := pow_orderOf_eq_one g
    have h1 : g * g ^ (orderOf g - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hpos, hord]
    have hinv : g⁻¹ = g ^ (orderOf g - 1) := inv_eq_of_mul_eq_one_right h1
    simpa [g] using hinv
  have h1 : c⁻¹ = c ^ (orderOf g - 1) := congrArg Prod.fst hinv_eq
  have h2 : s⁻¹ = s ^ (orderOf g - 1) := congrArg Prod.snd hinv_eq
  rw [h1, h2]
  exact hpow (orderOf g - 1)

lemma threeFaceAllowed_turn {k : ℕ} (hk : Odd k) {a b : Equiv.Perm (Fin k)}
    (ha : IsFullCycle a) (hb : IsFullCycle b) (hba : IsFullCycle (b⁻¹ * a))
    (F : (mkThreeFaceMap k hk a b ha hb hba).Face) :
    ThreeFaceAllowed a b
      ((mkThreeFaceMap k hk a b ha hb hba).turnCorner F)
      ((mkThreeFaceMap k hk a b ha hb hba).turnSide F) := by
  let eF := mkThreeFaceMap_faceEquiv hk ha hb hba
  obtain ⟨i, rfl⟩ := eF.symm.surjective F
  set G := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k)))
  have haG : a ∈ G := Subgroup.subset_closure (by simp)
  have hbG : b ∈ G := Subgroup.subset_closure (by simp)
  have hpG : ∀ j : Fin 3, threeFaceMatching a b j ∈ G := by
    intro j; fin_cases j
    · exact Subgroup.one_mem _
    · exact haG
    · exact hbG
  have hqG : ∀ j : Fin 3, tfReturn a b j ∈ G := fun j =>
    Subgroup.mul_mem _ (Subgroup.inv_mem _ (hpG (j + 1))) (hpG j)
  refine ⟨⟨threeFaceMatching a b i, hpG i⟩,
    ⟨(threeFaceMatching a b (i + 1))⁻¹, Subgroup.inv_mem _ (hpG (i + 1))⟩,
    true, tFin3 i,
    fun j => if j = i then ⟨tfReturn a b i, hqG i⟩ else 1,
    fun j => if j = i ∨ j = i + 1 then 1 else 0,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [tFin3_sign]
  · intro χ hχa hχb
    have hfin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := fun j => by fin_cases j <;> simp
    rcases hfin3 i with rfl | rfl | rfl
    · have h1 : Multiplicative.toAdd (χ ⟨1, hpG 0⟩) = 0 := by
        change Multiplicative.toAdd (χ 1) = 0; rw [map_one]; rfl
      have h2 : Multiplicative.toAdd (χ ⟨a⁻¹, Subgroup.inv_mem _ haG⟩) = -1 := by
        change Multiplicative.toAdd (χ (⟨a, haG⟩⁻¹)) = -1
        rw [map_inv, hχa]; rfl
      change tFin3 0 = threeFaceForcedPi χ ⟨1, hpG 0⟩ ⟨a⁻¹, Subgroup.inv_mem _ haG⟩ true
      rw [tFin3_zero, threeFaceForcedPi]
      simp only [↓reduceIte, h1, h2]; decide
    · have h1 : Multiplicative.toAdd (χ ⟨a, haG⟩) = 1 := by rw [hχa]; rfl
      have h2 : Multiplicative.toAdd (χ ⟨b⁻¹, Subgroup.inv_mem _ hbG⟩) = 1 := by
        change Multiplicative.toAdd (χ (⟨b, hbG⟩⁻¹)) = 1
        rw [map_inv, hχb]; decide
      change tFin3 1 = threeFaceForcedPi χ ⟨a, haG⟩ ⟨b⁻¹, Subgroup.inv_mem _ hbG⟩ true
      rw [tFin3_one, threeFaceForcedPi]
      simp only [↓reduceIte, h1, h2]; decide
    · have h1 : Multiplicative.toAdd (χ ⟨b, hbG⟩) = -1 := by rw [hχb]; rfl
      have h2 : Multiplicative.toAdd (χ ⟨1⁻¹, Subgroup.inv_mem _ (hpG 0)⟩) = 0 := by
        change Multiplicative.toAdd (χ (1⁻¹)) = 0; rw [inv_one, map_one]; rfl
      change tFin3 2 = threeFaceForcedPi χ ⟨b, hbG⟩ ⟨1⁻¹, Subgroup.inv_mem _ (hpG 0)⟩ true
      rw [tFin3_two, threeFaceForcedPi]
      simp only [↓reduceIte, h1, h2]; decide
  · have hprod : (∏ j : Fin 3, Abelianization.of (if j = i then (⟨tfReturn a b i, hqG i⟩ : G) else 1)) =
        Abelianization.of (⟨tfReturn a b i, hqG i⟩ : G) := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hprod]
    have hmul : (⟨tfReturn a b i, hqG i⟩ : G) =
        ⟨(threeFaceMatching a b (i + 1))⁻¹, Subgroup.inv_mem _ (hpG (i + 1))⟩ *
        ⟨threeFaceMatching a b i, hpG i⟩ := rfl
    rw [hmul, map_mul, mul_comm]
  · fin_cases i <;> decide
  · intro pt v cl
    simpa [↓reduceIte] using mkThreeFaceMap_turnCorner_coords hk ha hb hba i pt v cl
  · intro sb j x
    rw [mkThreeFaceMap_turnSide_coords hk ha hb hba i sb j x]
    by_cases h2 : j = i <;> simp [h2]

/-- Necessity of Theorem B: every element of `rubikGroup` satisfies `ThreeFaceAllowed`. -/
theorem mkThreeFaceMap_rubikGroup_le_allowed {k : ℕ} (hk : Odd k) {a b : Equiv.Perm (Fin k)}
    (ha : IsFullCycle a) (hb : IsFullCycle b) (hba : IsFullCycle (b⁻¹ * a))
    {g : Equiv.Perm (Fin 2 × Fin 3 × Fin k) × Equiv.Perm (Fin 2 × Fin 3 × Fin k)}
    (hg : g ∈ (mkThreeFaceMap k hk a b ha hb hba).rubikGroup) :
    ThreeFaceAllowed a b g.1 g.2 := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨F, rfl⟩
    exact threeFaceAllowed_turn hk ha hb hba F
  | one => exact threeFaceAllowed_one a b
  | mul _ _ _ _ ih1 ih2 => exact threeFaceAllowed_mul ih1 ih2
  | inv _ _ ih => exact threeFaceAllowed_inv ih

end RubikCubicMaps
