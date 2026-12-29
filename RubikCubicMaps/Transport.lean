/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RubikCubicMaps.Basic

/-! # Transport, Point Stabilizers, and Separating the Abelian Coordinates (§§3–4) -/

@[expose] public section

namespace RubikCubicMaps

open Classical

/-! ## Section 1: Base Joint Position Group and Alternating Group Helpers -/

/-- The candidate group of joint vertex and edge permutations on `Q` is `A_n × A_m` if all
faces have odd length and the equal-parity subgroup of `S_n × S_m` otherwise.
For a minimal base with at least four faces, `minimal_quotient_joint_image` identifies
`jointMoveGroup Q` with this group under `JonesCycleTheorem`. -/
noncomputable def baseJointGroup {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) :
    Subgroup (Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge) :=
  if ∀ F : Q.Face, Odd (Q.faceLength F) then
    (alternatingGroup Q.Vertex).prod (alternatingGroup Q.Edge)
  else
    { carrier := { p | Equiv.Perm.sign p.1 = Equiv.Perm.sign p.2 }
      one_mem' := by simp
      mul_mem' := fun ha hb => by
        change Equiv.Perm.sign _ = Equiv.Perm.sign _ at ha hb ⊢
        simp [map_mul, ha, hb]
      inv_mem' := fun ha => by
        change Equiv.Perm.sign _ = Equiv.Perm.sign _ at ha ⊢
        simp [map_inv, ha] }

lemma mem_baseJointGroup_of_all_odd {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) (hodd : ∀ F : Q.Face, Odd (Q.faceLength F))
    (p : Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge) :
    p ∈ baseJointGroup Q ↔ p.1 ∈ alternatingGroup Q.Vertex ∧ p.2 ∈ alternatingGroup Q.Edge := by
  unfold baseJointGroup
  simp only [hodd, implies_true, ↓reduceIte, Subgroup.mem_prod]

lemma mem_baseJointGroup_of_exists_even {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) (heven : ∃ F : Q.Face, Even (Q.faceLength F))
    (p : Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge) :
    p ∈ baseJointGroup Q ↔ Equiv.Perm.sign p.1 = Equiv.Perm.sign p.2 := by
  have hnot : ¬ ∀ F : Q.Face, Odd (Q.faceLength F) := by
    intro hall
    rcases heven with ⟨F, hF⟩
    exact (Nat.not_odd_iff_even.mpr hF) (hall F)
  unfold baseJointGroup
  simp only [hnot, ↓reduceIte]
  rfl

lemma alternatingGroup_prod_le_baseJointGroup {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) :
    (alternatingGroup Q.Vertex).prod (alternatingGroup Q.Edge) ≤ baseJointGroup Q := by
  intro p hp
  rw [Subgroup.mem_prod] at hp
  by_cases hodd : ∀ F : Q.Face, Odd (Q.faceLength F)
  · exact (mem_baseJointGroup_of_all_odd Q hodd p).mpr hp
  · have heven : ∃ F : Q.Face, Even (Q.faceLength F) := by
      push Not at hodd
      rcases hodd with ⟨F, hF⟩
      exact ⟨F, Nat.not_odd_iff_even.mp hF⟩
    rw [mem_baseJointGroup_of_exists_even Q heven]
    rw [Equiv.Perm.mem_alternatingGroup] at hp
    rw [hp.1, hp.2]

/-! ### Elementary Three-Cycle and Alternating Group Helpers -/

lemma perm_apply_inv {α : Type*} (g : Equiv.Perm α) (x : α) : g (g⁻¹ x) = x :=
  Equiv.apply_symm_apply g x

lemma perm_inv_apply {α : Type*} (g : Equiv.Perm α) (x : α) : g⁻¹ (g x) = x :=
  Equiv.symm_apply_apply g x

/-- The product `swap x y * swap y z` acts as the 3-cycle `x ↦ y ↦ z ↦ x` when
`x`, `y` and `z` are pairwise distinct. -/
def permThreeCycle {α : Type*} [DecidableEq α] (x y z : α) : Equiv.Perm α :=
  Equiv.swap x y * Equiv.swap y z

lemma conj_swap_eq {α : Type*} [DecidableEq α] (g : Equiv.Perm α) (x y : α) :
    g * Equiv.swap x y * g⁻¹ = Equiv.swap (g x) (g y) := by
  ext z
  simp only [Equiv.Perm.mul_apply]
  by_cases h1 : z = g x
  · subst h1; simp
  · by_cases h2 : z = g y
    · subst h2; simp
    · have h1' : g⁻¹ z ≠ x := fun h => h1 (by rw [← h, perm_apply_inv])
      have h2' : g⁻¹ z ≠ y := fun h => h2 (by rw [← h, perm_apply_inv])
      rw [Equiv.swap_apply_of_ne_of_ne h1' h2', perm_apply_inv,
        Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma conj_permThreeCycle {α : Type*} [DecidableEq α] (g : Equiv.Perm α) (x y z : α) :
    g * permThreeCycle x y z * g⁻¹ = permThreeCycle (g x) (g y) (g z) := by
  unfold permThreeCycle
  calc g * (Equiv.swap x y * Equiv.swap y z) * g⁻¹
      = (g * Equiv.swap x y * g⁻¹) * (g * Equiv.swap y z * g⁻¹) := by simp [mul_assoc]
    _ = Equiv.swap (g x) (g y) * Equiv.swap (g y) (g z) := by rw [conj_swap_eq, conj_swap_eq]

lemma permThreeCycle_apply_fst {α : Type*} [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) : permThreeCycle x y z x = y := by
  simp [permThreeCycle, Equiv.swap_apply_of_ne_of_ne hxy hxz]

lemma permThreeCycle_apply_snd {α : Type*} [DecidableEq α] {x y z : α}
    (hxz : x ≠ z) (hyz : y ≠ z) : permThreeCycle x y z y = z := by
  simp [permThreeCycle, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]

lemma permThreeCycle_apply_thd {α : Type*} [DecidableEq α] (x y z : α) :
    permThreeCycle x y z z = x := by
  simp [permThreeCycle]

lemma permThreeCycle_apply_other {α : Type*} [DecidableEq α] {x y z w : α}
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) : permThreeCycle x y z w = w := by
  simp [permThreeCycle, Equiv.swap_apply_of_ne_of_ne hwy hwz, Equiv.swap_apply_of_ne_of_ne hwx hwy]

lemma permThreeCycle_inv {α : Type*} [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (permThreeCycle x y z)⁻¹ = permThreeCycle x z y := by
  apply Equiv.Perm.ext
  intro w
  rw [Equiv.Perm.inv_eq_iff_eq]
  by_cases h1 : w = x
  · subst h1
    rw [permThreeCycle_apply_fst hxz hxy, permThreeCycle_apply_thd]
  · by_cases h2 : w = y
    · subst h2
      rw [permThreeCycle_apply_thd, permThreeCycle_apply_fst hxy hxz]
    · by_cases h3 : w = z
      · subst h3
        rw [permThreeCycle_apply_snd hxy hyz.symm, permThreeCycle_apply_snd hxz hyz]
      · rw [permThreeCycle_apply_other h1 h3 h2, permThreeCycle_apply_other h1 h2 h3]

lemma permThreeCycle_mem_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α]
    {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) :
    permThreeCycle x y z ∈ alternatingGroup α := by
  rw [Equiv.Perm.mem_alternatingGroup, permThreeCycle, map_mul,
    Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap hyz]
  simp

lemma exists_perm_map1 {α : Type*} [DecidableEq α] (x y : α) :
    ∃ g : Equiv.Perm α, g x = y :=
  ⟨Equiv.swap x y, Equiv.swap_apply_left x y⟩

lemma exists_perm_map2 {α : Type*} [DecidableEq α] {x₁ x₂ y₁ y₂ : α}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    ∃ g : Equiv.Perm α, g x₁ = y₁ ∧ g x₂ = y₂ := by
  let g₁ := Equiv.swap x₁ y₁
  let g₂ := Equiv.swap (g₁ x₂) y₂ * g₁
  refine ⟨g₂, ?_, ?_⟩
  · have h1 : g₁ x₁ = y₁ := Equiv.swap_apply_left x₁ y₁
    have h2 : g₁ x₁ ≠ g₁ x₂ := fun h => hx (g₁.injective h)
    change Equiv.swap (g₁ x₂) y₂ (g₁ x₁) = y₁
    rw [h1] at h2 ⊢
    exact Equiv.swap_apply_of_ne_of_ne h2 hy
  · change Equiv.swap (g₁ x₂) y₂ (g₁ x₂) = y₂
    exact Equiv.swap_apply_left _ _

lemma exists_perm_map3 {α : Type*} [DecidableEq α] {x₁ x₂ x₃ y₁ y₂ y₃ : α}
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) (hy23 : y₂ ≠ y₃) :
    ∃ g : Equiv.Perm α, g x₁ = y₁ ∧ g x₂ = y₂ ∧ g x₃ = y₃ := by
  rcases exists_perm_map2 hx12 hy12 with ⟨g₂, hg1, hg2⟩
  refine ⟨Equiv.swap (g₂ x₃) y₃ * g₂, ?_, ?_, ?_⟩
  · have hne : g₂ x₃ ≠ y₁ := by rw [← hg1]; exact fun h => hx13 (g₂.injective h).symm
    change Equiv.swap (g₂ x₃) y₃ (g₂ x₁) = y₁
    rw [hg1, Equiv.swap_apply_of_ne_of_ne hne.symm hy13]
  · have hne : g₂ x₃ ≠ y₂ := by rw [← hg2]; exact fun h => hx23 (g₂.injective h).symm
    change Equiv.swap (g₂ x₃) y₃ (g₂ x₂) = y₂
    rw [hg2, Equiv.swap_apply_of_ne_of_ne hne.symm hy23]
  · change Equiv.swap (g₂ x₃) y₃ (g₂ x₃) = y₃
    exact Equiv.swap_apply_left _ _

lemma exists_two_outside_pair {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) (a b : α) :
    ∃ u v : α, u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b := by
  have hle : ({a, b} : Finset α).card ≤ 2 := Finset.card_le_two
  have hS : 2 ≤ (Finset.univ \ ({a, b} : Finset α)).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  rcases Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ ({a, b} : Finset α)).card) with
    ⟨u, hu, v, hv, huv⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hu hv
  exact ⟨u, v, huv, hu.1, hu.2, hv.1, hv.2⟩

lemma exists_two_outside_triple {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 5 ≤ Fintype.card α) (a b c : α) :
    ∃ u v : α, u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c := by
  have hle : ({a, b, c} : Finset α).card ≤ 3 := Finset.card_le_three
  have hS : 2 ≤ (Finset.univ \ ({a, b, c} : Finset α)).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  rcases Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ ({a, b, c} : Finset α)).card) with
    ⟨u, hu, v, hv, huv⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hu hv
  exact ⟨u, v, huv, hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2⟩

lemma exists_alternating_map1 {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 3 ≤ Fintype.card α) (x y : α) :
    ∃ g ∈ alternatingGroup α, g x = y := by
  by_cases hxy : x = y
  · subst hxy; exact ⟨1, (alternatingGroup α).one_mem, rfl⟩
  · have hex : ∃ z : α, z ≠ x ∧ z ≠ y := by
      have hle : ({x, y} : Finset α).card ≤ 2 := Finset.card_le_two
      have hS : 0 < (Finset.univ \ ({x, y} : Finset α)).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        omega
      rcases Finset.card_pos.mp hS with ⟨z, hz⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hz
      exact ⟨z, hz.1, hz.2⟩
    rcases hex with ⟨z, hzx, hzy⟩
    exact ⟨permThreeCycle x y z, permThreeCycle_mem_alternatingGroup hxy hzy.symm,
      permThreeCycle_apply_fst hxy hzx.symm⟩

lemma exists_alternating_map2 {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) {x₁ x₂ y₁ y₂ : α} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    ∃ g ∈ alternatingGroup α, g x₁ = y₁ ∧ g x₂ = y₂ := by
  rcases exists_perm_map2 hx hy with ⟨g, hg1, hg2⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hs | hs
  · exact ⟨g, Equiv.Perm.mem_alternatingGroup.mpr hs, hg1, hg2⟩
  · rcases exists_two_outside_pair hcard y₁ y₂ with ⟨u, v, huv, huy1, huy2, hvy1, hvy2⟩
    refine ⟨Equiv.swap u v * g, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap huv, hs]; simp
    · simp [hg1, Equiv.swap_apply_of_ne_of_ne huy1.symm hvy1.symm]
    · simp [hg2, Equiv.swap_apply_of_ne_of_ne huy2.symm hvy2.symm]

lemma exists_alternating_map3 {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 5 ≤ Fintype.card α) {x₁ x₂ x₃ y₁ y₂ y₃ : α}
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) (hy23 : y₂ ≠ y₃) :
    ∃ g ∈ alternatingGroup α, g x₁ = y₁ ∧ g x₂ = y₂ ∧ g x₃ = y₃ := by
  rcases exists_perm_map3 hx12 hx13 hx23 hy12 hy13 hy23 with ⟨g, hg1, hg2, hg3⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hs | hs
  · exact ⟨g, Equiv.Perm.mem_alternatingGroup.mpr hs, hg1, hg2, hg3⟩
  · rcases exists_two_outside_triple hcard y₁ y₂ y₃ with
      ⟨u, v, huv, hu1, hu2, hu3, hv1, hv2, hv3⟩
    refine ⟨Equiv.swap u v * g, ?_, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap huv, hs]; simp
    · simp [hg1, Equiv.swap_apply_of_ne_of_ne hu1.symm hv1.symm]
    · simp [hg2, Equiv.swap_apply_of_ne_of_ne hu2.symm hv2.symm]
    · simp [hg3, Equiv.swap_apply_of_ne_of_ne hu3.symm hv3.symm]

lemma alternatingGroup_eq_bot_of_card_le_two {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α ≤ 2) : alternatingGroup α = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  rw [Equiv.Perm.mem_alternatingGroup] at hp
  rw [Subgroup.mem_bot]
  by_contra hne
  have hex : ∃ x : α, p x ≠ x := by
    by_contra hall; push Not at hall; exact hne (Equiv.Perm.ext hall)
  rcases hex with ⟨x, hx⟩
  have hpeq : p = Equiv.swap x (p x) := by
    ext y
    have hy : y = x ∨ y = p x := by
      by_contra h; push Not at h
      have h3 : ({x, p x, y} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hx.symm, Ne.symm h.1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm h.2]), Finset.card_singleton]
      have hle : 3 ≤ Fintype.card α := by
        rw [← Finset.card_univ]; linarith [Finset.card_le_card (Finset.subset_univ {x, p x, y})]
      omega
    rcases hy with rfl | rfl
    · simp
    · simp only [Equiv.swap_apply_right]
      have hpx : p (p x) = x ∨ p (p x) = p x := by
        by_contra h; push Not at h
        have h3 : ({x, p x, p (p x)} : Finset α).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hx.symm, Ne.symm h.1]),
            Finset.card_insert_of_notMem (by simp [Ne.symm h.2]), Finset.card_singleton]
        have hle : 3 ≤ Fintype.card α := by
          rw [← Finset.card_univ]
          linarith [Finset.card_le_card (Finset.subset_univ {x, p x, p (p x)})]
        omega
      rcases hpx with hpx | hpx
      · exact hpx
      · exfalso; exact hx (p.injective hpx)
  rw [hpeq, Equiv.Perm.sign_swap hx.symm] at hp
  simp at hp

lemma alternatingGroup_le_of_threeCycles {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Equiv.Perm α)}
    (hthree : ∀ x y z : α, x ≠ y → y ≠ z → x ≠ z → permThreeCycle x y z ∈ H) :
    alternatingGroup α ≤ H := by
  by_cases hle2 : Fintype.card α ≤ 2
  · rw [alternatingGroup_eq_bot_of_card_le_two hle2]; exact bot_le
  · have h3 : 2 ≤ Fintype.card α := by omega
    rcases Finset.one_lt_card.mp (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset α).card)
      with ⟨p0, _, p1, _, h01⟩
    have hswap0 : ∀ x : α, x ≠ p0 → Equiv.swap p0 x * Equiv.swap p0 p1 ∈ H := by
      intro x hx0
      by_cases hx1 : x = p1
      · subst hx1; rw [Equiv.swap_mul_self]; exact H.one_mem
      · have heq : Equiv.swap p0 x * Equiv.swap p0 p1 = permThreeCycle p0 p1 x := by
          have hconj : Equiv.swap p0 p1 * Equiv.swap p1 x * (Equiv.swap p0 p1)⁻¹ =
              Equiv.swap p0 x := by
            rw [conj_swap_eq, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
          rw [Equiv.swap_inv] at hconj
          calc Equiv.swap p0 x * Equiv.swap p0 p1
              = (Equiv.swap p0 p1 * Equiv.swap p1 x * Equiv.swap p0 p1) * Equiv.swap p0 p1 := by
                  rw [hconj]
            _ = Equiv.swap p0 p1 * Equiv.swap p1 x * (Equiv.swap p0 p1 * Equiv.swap p0 p1) := by
                  simp [mul_assoc]
            _ = permThreeCycle p0 p1 x := by rw [Equiv.swap_mul_self, mul_one]; rfl
        rw [heq]
        exact hthree p0 p1 x h01 (Ne.symm hx1) (Ne.symm hx0)
    have hswap0_inv : ∀ x : α, x ≠ p0 → Equiv.swap p0 p1 * Equiv.swap p0 x ∈ H := by
      intro x hx0
      have hinv : (Equiv.swap p0 x * Equiv.swap p0 p1)⁻¹ = Equiv.swap p0 p1 * Equiv.swap p0 x := by
        rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
      rw [← hinv]; exact H.inv_mem (hswap0 x hx0)
    have hswap_any : ∀ u v : α, u ≠ v → Equiv.swap u v * Equiv.swap p0 p1 ∈ H := by
      intro u v huv
      by_cases hu0 : u = p0
      · subst hu0; exact hswap0 v huv.symm
      · by_cases hv0 : v = p0
        · subst hv0; rw [Equiv.swap_comm]; exact hswap0 u hu0
        · have hconj : Equiv.swap p0 u * Equiv.swap p0 v * Equiv.swap p0 u = Equiv.swap u v := by
            have := conj_swap_eq (Equiv.swap p0 u) p0 v
            rw [Equiv.swap_inv, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hv0 huv.symm] at this
            exact this
          have hprod : Equiv.swap u v * Equiv.swap p0 p1 =
              (Equiv.swap p0 u * Equiv.swap p0 p1) *
              (Equiv.swap p0 p1 * Equiv.swap p0 v) *
              (Equiv.swap p0 u * Equiv.swap p0 p1) := by
            rw [← hconj]
            simp only [mul_assoc]
            rw [← mul_assoc (Equiv.swap p0 p1), Equiv.swap_mul_self, one_mul]
          rw [hprod]
          exact H.mul_mem (H.mul_mem (hswap0 u hu0) (hswap0_inv v hv0)) (hswap0 u hu0)
    have hswap_any_inv : ∀ u v : α, u ≠ v → Equiv.swap p0 p1 * Equiv.swap u v ∈ H := by
      intro u v huv
      have hinv : (Equiv.swap u v * Equiv.swap p0 p1)⁻¹ = Equiv.swap p0 p1 * Equiv.swap u v := by
        rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
      rw [← hinv]; exact H.inv_mem (hswap_any u v huv)
    have hmain : ∀ p : Equiv.Perm α,
        (Equiv.Perm.sign p = 1 → p ∈ H) ∧
        (Equiv.Perm.sign p = -1 → p * Equiv.swap p0 p1 ∈ H) := by
      intro p
      induction p using Equiv.Perm.swap_induction_on' with
      | one => exact ⟨fun _ => H.one_mem, fun h => by simp at h⟩
      | mul_swap f u v huv ih =>
        rw [map_mul, Equiv.Perm.sign_swap huv]
        constructor
        · intro hsign
          have hf : Equiv.Perm.sign f = -1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign f) with h | h
            · rw [h] at hsign; simp at hsign
            · exact h
          have heq : f * Equiv.swap u v =
              (f * Equiv.swap p0 p1) * (Equiv.swap p0 p1 * Equiv.swap u v) := by
            simp [mul_assoc, ← mul_assoc (Equiv.swap p0 p1), Equiv.swap_mul_self]
          rw [heq]; exact H.mul_mem (ih.2 hf) (hswap_any_inv u v huv)
        · intro hsign
          have hf : Equiv.Perm.sign f = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign f) with h | h
            · exact h
            · rw [h] at hsign; simp at hsign
          rw [mul_assoc]; exact H.mul_mem (ih.1 hf) (hswap_any u v huv)
    intro p hp
    exact (hmain p).1 (Equiv.Perm.mem_alternatingGroup.mp hp)

lemma alternatingGroup_le_of_normal_threeCycle {α : Type*} [Fintype α] [DecidableEq α]
    {N : Subgroup (Equiv.Perm α)}
    (hnorm : ∀ g ∈ alternatingGroup α, ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hmem : permThreeCycle x y z ∈ N) :
    alternatingGroup α ≤ N := by
  refine alternatingGroup_le_of_threeCycles fun a b c hab hbc hac => ?_
  rcases exists_perm_map3 hxy hxz hyz hab hac hbc with ⟨g, hga, hgb, hgc⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hs | hs
  · have hconj : g * permThreeCycle x y z * g⁻¹ = permThreeCycle a b c := by
      rw [conj_permThreeCycle, hga, hgb, hgc]
    rw [← hconj]
    exact hnorm g (Equiv.Perm.mem_alternatingGroup.mpr hs) _ hmem
  · let t : Equiv.Perm α := Equiv.swap y z
    have hgt : g * t ∈ alternatingGroup α := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, hs, Equiv.Perm.sign_swap hyz]; simp
    have htconj : t * (permThreeCycle x y z)⁻¹ * t⁻¹ = permThreeCycle x y z := by
      rw [permThreeCycle_inv hxy hyz hxz, conj_permThreeCycle]
      simp [t, Equiv.swap_apply_of_ne_of_ne hxy hxz]
    have hconj : (g * t) * (permThreeCycle x y z)⁻¹ * (g * t)⁻¹ = permThreeCycle a b c := by
      calc (g * t) * (permThreeCycle x y z)⁻¹ * (g * t)⁻¹
          = g * (t * (permThreeCycle x y z)⁻¹ * t⁻¹) * g⁻¹ := by simp [mul_assoc]
        _ = g * permThreeCycle x y z * g⁻¹ := by rw [htconj]
        _ = permThreeCycle a b c := by rw [conj_permThreeCycle, hga, hgb, hgc]
    rw [← hconj]
    exact hnorm (g * t) hgt _ (N.inv_mem hmem)

lemma alternatingGroup_le_of_normal_nontrivial {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 5 ≤ Fintype.card α) {N : Subgroup (Equiv.Perm α)}
    (hNle : N ≤ alternatingGroup α)
    (hnorm : ∀ g ∈ alternatingGroup α, ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    {σ₀ : Equiv.Perm α} (hσ₀ : σ₀ ∈ N) (hne₀ : σ₀ ≠ 1) :
    alternatingGroup α ≤ N := by
  have hex : ∃ n : ℕ, ∃ σ ∈ N, σ ≠ 1 ∧ σ.support.card = n := ⟨σ₀.support.card, σ₀, hσ₀, hne₀, rfl⟩
  let k := Nat.find hex
  have hk_spec : ∃ σ ∈ N, σ ≠ 1 ∧ σ.support.card = k := Nat.find_spec hex
  have hk_min : ∀ τ ∈ N, τ ≠ 1 → k ≤ τ.support.card := fun τ hτ hτne =>
    Nat.find_min' hex ⟨τ, hτ, hτne, rfl⟩
  rcases hk_spec with ⟨σ, hσN, hσne, hσcard⟩
  have hσA : Equiv.Perm.sign σ = 1 := Equiv.Perm.mem_alternatingGroup.mp (hNle hσN)
  have ha_ex : ∃ a : α, σ a ≠ a := by
    by_contra h; push Not at h; exact hσne (Equiv.Perm.ext h)
  rcases ha_ex with ⟨a, ha⟩
  set b := σ a with hb
  have hab : a ≠ b := ha.symm
  have hba_supp : b ∈ σ.support := by
    rw [Equiv.Perm.mem_support]; intro h; exact hab (σ.injective (hb.trans h.symm))
  have ha_supp : a ∈ σ.support := Equiv.Perm.mem_support.mpr ha
  have hge3 : 3 ≤ k := by
    by_contra hlt
    have hsub : σ.support ⊆ {a, b} := by
      by_contra hns
      rcases Finset.not_subset.mp hns with ⟨x, hx, hxab⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxab
      have h3 : ({a, b, x} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, Ne.symm hxab.1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hxab.2]), Finset.card_singleton]
      have hle : ({a, b, x} : Finset α) ⊆ σ.support := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact ha_supp
        · exact hba_supp
        · exact hx
      have := Finset.card_le_card hle
      omega
    have hσeq : σ = Equiv.swap a b := by
      ext x
      by_cases hxa : x = a
      · subst hxa; simp [hb]
      · by_cases hxb : x = b
        · rw [hxb, Equiv.swap_apply_right]
          have hmem : σ b ∈ ({a, b} : Finset α) := hsub (by
            rw [Equiv.Perm.mem_support]; intro h
            exact Equiv.Perm.mem_support.mp hba_supp (σ.injective h))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact h
          · exfalso; exact hab (σ.injective (hb.trans h.symm))
        · have hxns : x ∉ σ.support := fun hx => by
            have := hsub hx; simp [hxa, hxb] at this
          rw [Equiv.Perm.notMem_support.mp hxns, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    rw [hσeq, Equiv.Perm.sign_swap hab] at hσA
    simp at hσA
  by_cases hk3 : k = 3
  · have hσb_ne_a : σ b ≠ a := by
      intro hba
      have hex3 : ∃ c ∈ σ.support, c ≠ a ∧ c ≠ b := by
        have hlt : ({a, b} : Finset α).card < σ.support.card := by
          rw [Finset.card_pair hab]; omega
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨c, hc, hcab⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcab
        exact ⟨c, hc, hcab.1, hcab.2⟩
      rcases hex3 with ⟨c, hc, hca, hcb⟩
      have hsc_ne : σ c ≠ c := Equiv.Perm.mem_support.mp hc
      have hsc_a : σ c ≠ a := fun h => hcb (σ.injective (h.trans hba.symm))
      have hsc_b : σ c ≠ b := fun h => hca (σ.injective (h.trans hb))
      have hsc_supp : σ c ∈ σ.support := by
        rw [Equiv.Perm.mem_support]; intro h; exact hsc_ne (σ.injective h)
      have h4 : ({a, b, c, σ c} : Finset α).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, Ne.symm hca, Ne.symm hsc_a]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hcb, Ne.symm hsc_b]),
          Finset.card_insert_of_notMem (by simp [hsc_ne.symm]), Finset.card_singleton]
      have hle : ({a, b, c, σ c} : Finset α) ⊆ σ.support := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> assumption
      have := Finset.card_le_card hle; omega
    set c := σ b with hc_def
    have hca : c ≠ a := hσb_ne_a
    have hcb : c ≠ b := fun h => hab (σ.injective (hc_def.symm.trans (h.trans hb))).symm
    have hc_supp : c ∈ σ.support := by
      rw [Equiv.Perm.mem_support]; intro h; exact hcb (σ.injective (h.trans hc_def))
    have hsupp_eq : σ.support = {a, b, c} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
          Finset.card_insert_of_notMem (by simp [hcb.symm]), Finset.card_singleton]
        omega
    have hσeq : σ = permThreeCycle a b c := by
      ext x
      by_cases hxa : x = a
      · rw [hxa, permThreeCycle_apply_fst hab hca.symm]
      · by_cases hxb : x = b
        · rw [hxb, permThreeCycle_apply_snd hca.symm hcb.symm]
        · by_cases hxc : x = c
          · rw [hxc, permThreeCycle_apply_thd]
            have hmem : σ c ∈ σ.support := by
              rw [Equiv.Perm.mem_support]; intro h
              exact Equiv.Perm.mem_support.mp hc_supp (σ.injective h)
            rw [hsupp_eq] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h
            · exact h
            · exfalso; exact hca (σ.injective (h.trans hb))
            · exfalso; exact hcb (σ.injective (h.trans hc_def))
          · have hxns : x ∉ σ.support := by rw [hsupp_eq]; simp [hxa, hxb, hxc]
            rw [Equiv.Perm.notMem_support.mp hxns, permThreeCycle_apply_other hxa hxb hxc]
    rw [hσeq] at hσN
    exact alternatingGroup_le_of_normal_threeCycle hnorm hab hcb.symm hca.symm hσN
  · exfalso
    have hk4 : 4 ≤ k := by omega
    by_cases hba : σ b = a
    · have hex_c : ∃ c ∈ σ.support, c ≠ a ∧ c ≠ b := by
        have hlt : ({a, b} : Finset α).card < σ.support.card := by
          rw [Finset.card_pair hab]; omega
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨c, hc, hcab⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcab
        exact ⟨c, hc, hcab.1, hcab.2⟩
      rcases hex_c with ⟨c, hc, hca, hcb⟩
      set d := σ c with hd_def
      have hcd : c ≠ d := (Equiv.Perm.mem_support.mp hc).symm
      have hda : d ≠ a := fun h => hcb (σ.injective (h.trans hba.symm))
      have hdb : d ≠ b := fun h => hca (σ.injective (h.trans hb))
      have hd_supp : d ∈ σ.support := by
        rw [Equiv.Perm.mem_support]; intro h; exact hcd (σ.injective (hd_def.trans h.symm))
      have hex_e : ∃ e : α, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by
        have hle : ({a, b, c, d} : Finset α).card ≤ 4 := by
          calc ({a, b, c, d} : Finset α).card
              ≤ ({b, c, d} : Finset α).card + 1 := Finset.card_insert_le _ _
            _ ≤ 3 + 1 := by linarith [Finset.card_le_three (a := b) (b := c) (c := d)]
        have hS : 0 < (Finset.univ \ ({a, b, c, d} : Finset α)).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
        rcases Finset.card_pos.mp hS with ⟨e, he⟩
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at he
        exact ⟨e, he.1, he.2.1, he.2.2.1, he.2.2.2⟩
      rcases hex_e with ⟨e, hea, heb, hec, hed⟩
      let g : Equiv.Perm α := permThreeCycle a b e
      have hgA : g ∈ alternatingGroup α := permThreeCycle_mem_alternatingGroup hab heb.symm
      let τ : Equiv.Perm α := (g * σ * g⁻¹) * σ⁻¹
      have hτN : τ ∈ N := N.mul_mem (hnorm g hgA σ hσN) (N.inv_mem hσN)
      have hτa : τ a = e := by
        have hσinv_a : σ⁻¹ a = b := by apply σ.injective; rw [perm_apply_inv, hba]
        have hginv_b : g⁻¹ b = a := by
          apply g.injective; rw [perm_apply_inv]
          exact (permThreeCycle_apply_fst hab hea.symm).symm
        change g (σ (g⁻¹ (σ⁻¹ a))) = e
        rw [hσinv_a, hginv_b]
        exact permThreeCycle_apply_snd hea.symm heb.symm
      have hτne : τ ≠ 1 := fun h => hea (by rw [← hτa, h]; rfl)
      have hτsupp : τ.support ⊆ {a, b, e, σ e} := by
        intro x hx
        by_contra hnx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnx
        have h1 : σ⁻¹ x ≠ a := fun h => hnx.2.1 (by
          calc x = σ (σ⁻¹ x) := (perm_apply_inv σ x).symm
            _ = σ a := by rw [h]
            _ = b := hb.symm)
        have h2 : σ⁻¹ x ≠ b := fun h => hnx.1 (by
          calc x = σ (σ⁻¹ x) := (perm_apply_inv σ x).symm
            _ = σ b := by rw [h]
            _ = a := hba)
        have h3 : σ⁻¹ x ≠ e := fun h => hnx.2.2.2 (by
          calc x = σ (σ⁻¹ x) := (perm_apply_inv σ x).symm
            _ = σ e := by rw [h])
        have hginv : g⁻¹ (σ⁻¹ x) = σ⁻¹ x := by
          apply g.injective; rw [perm_apply_inv]
          exact (permThreeCycle_apply_other h1 h2 h3).symm
        have hτx : τ x = x := by
          change g (σ (g⁻¹ (σ⁻¹ x))) = x
          rw [hginv, perm_apply_inv]
          exact permThreeCycle_apply_other hnx.1 hnx.2.1 hnx.2.2.1
        exact Equiv.Perm.mem_support.mp hx hτx
      have hle_min := hk_min τ hτN hτne
      by_cases hse : σ e = e
      · have hsub3 : τ.support ⊆ {a, b, e} := by
          intro x hx; have := hτsupp hx; simp [hse] at this; simp [this]
        have hcard3 : τ.support.card ≤ 3 :=
          le_trans (Finset.card_le_card hsub3) Finset.card_le_three
        omega
      · have he_supp : e ∈ σ.support := Equiv.Perm.mem_support.mpr hse
        have h5 : ({a, b, c, d, e} : Finset α).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm, hda.symm, hea.symm]),
            Finset.card_insert_of_notMem (by simp [hcb.symm, hdb.symm, heb.symm]),
            Finset.card_insert_of_notMem (by simp [hcd, hec.symm]),
            Finset.card_insert_of_notMem (by simp [hed.symm]), Finset.card_singleton]
        have hsub5 : ({a, b, c, d, e} : Finset α) ⊆ σ.support := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption
        have hk5 : 5 ≤ k := by linarith [Finset.card_le_card hsub5]
        have hcard4 : τ.support.card ≤ 4 := by
          calc τ.support.card ≤ ({a, b, e, σ e} : Finset α).card := Finset.card_le_card hτsupp
            _ ≤ ({b, e, σ e} : Finset α).card + 1 := Finset.card_insert_le _ _
            _ ≤ 3 + 1 := by linarith [Finset.card_le_three (a := b) (b := e) (c := σ e)]
        omega
    · set c := σ b with hc_def
      have hca : c ≠ a := hba
      have hcb : c ≠ b := fun h => hab (σ.injective (hc_def.symm.trans (h.trans hb))).symm
      have hc_supp : c ∈ σ.support := by
        rw [Equiv.Perm.mem_support]; intro h; exact hcb (σ.injective (h.trans hc_def))
      by_cases hca_cyc : σ c = a
      · have hex_d : ∃ d ∈ σ.support, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
          have hlt : ({a, b, c} : Finset α).card < σ.support.card := by
            have := Finset.card_le_three (a := a) (b := b) (c := c); omega
          rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨d, hd, hdabc⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdabc
          exact ⟨d, hd, hdabc.1, hdabc.2.1, hdabc.2.2⟩
        rcases hex_d with ⟨d, hd, hda, hdb, hdc⟩
        set e := σ d with he_def
        have hde : d ≠ e := (Equiv.Perm.mem_support.mp hd).symm
        have hea : e ≠ a := fun h => hdc (σ.injective (h.trans hca_cyc.symm))
        have heb : e ≠ b := fun h => hda (σ.injective (h.trans hb))
        have hec : e ≠ c := fun h => hdb (σ.injective (h.trans hc_def))
        have he_supp : e ∈ σ.support := by
          rw [Equiv.Perm.mem_support]; intro h; exact hde (σ.injective (he_def.trans h.symm))
        have hk6 : 6 ≤ k := by
          by_contra hlt6
          have hsub5 : ({a, b, c, d, e} : Finset α) ⊆ σ.support := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption
          have hcard5 : ({a, b, c, d, e} : Finset α).card = 5 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm, hda.symm, hea.symm]),
              Finset.card_insert_of_notMem (by simp [hcb.symm, hdb.symm, heb.symm]),
              Finset.card_insert_of_notMem (by simp [hdc.symm, hec.symm]),
              Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]
          have hsupp5 : σ.support = {a, b, c, d, e} :=
            (Finset.eq_of_subset_of_card_le hsub5 (by omega)).symm
          have hse : σ e = d := by
            have hmem : σ e ∈ σ.support := by
              rw [Equiv.Perm.mem_support]; intro h
              exact Equiv.Perm.mem_support.mp he_supp (σ.injective h)
            rw [hsupp5] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h | h | h
            · exfalso; exact hec (σ.injective (h.trans hca_cyc.symm))
            · exfalso; exact hea (σ.injective (h.trans hb))
            · exfalso; exact heb (σ.injective (h.trans hc_def))
            · exact h
            · exfalso; exact hde (σ.injective (he_def.trans h.symm))
          have hσeq : σ = permThreeCycle a b c * Equiv.swap d e := by
            ext x
            by_cases hxa : x = a
            · rw [hxa, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hda.symm hea.symm,
                permThreeCycle_apply_fst hab hca.symm]
            · by_cases hxb : x = b
              · rw [hxb, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hdb.symm heb.symm,
                  permThreeCycle_apply_snd hca.symm hcb.symm]
              · by_cases hxc : x = c
                · rw [hxc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hdc.symm hec.symm,
                    permThreeCycle_apply_thd, hca_cyc]
                · by_cases hxd : x = d
                  · rw [hxd, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                      permThreeCycle_apply_other hea heb hec]
                  · by_cases hxe : x = e
                    · rw [hxe, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
                        permThreeCycle_apply_other hda hdb hdc, hse]
                    · have hxns : x ∉ σ.support := by
                        rw [hsupp5]; simp [hxa, hxb, hxc, hxd, hxe]
                      rw [Equiv.Perm.notMem_support.mp hxns, Equiv.Perm.mul_apply,
                        Equiv.swap_apply_of_ne_of_ne hxd hxe,
                        permThreeCycle_apply_other hxa hxb hxc]
          rw [hσeq, map_mul,
            Equiv.Perm.mem_alternatingGroup.mp (permThreeCycle_mem_alternatingGroup hab hcb.symm),
            Equiv.Perm.sign_swap hde] at hσA
          simp at hσA
        let g : Equiv.Perm α := permThreeCycle a b d
        have hgA : g ∈ alternatingGroup α := permThreeCycle_mem_alternatingGroup hab hdb.symm
        let τ : Equiv.Perm α := (g * σ * g⁻¹) * σ⁻¹
        have hτN : τ ∈ N := N.mul_mem (hnorm g hgA σ hσN) (N.inv_mem hσN)
        have hτc : τ c = d := by
          have hσinv_c : σ⁻¹ c = b := by apply σ.injective; rw [perm_apply_inv]
          have hginv_b : g⁻¹ b = a := by
            apply g.injective; rw [perm_apply_inv]
            exact (permThreeCycle_apply_fst hab hda.symm).symm
          change g (σ (g⁻¹ (σ⁻¹ c))) = d
          rw [hσinv_c, hginv_b]
          exact permThreeCycle_apply_snd hda.symm hdb.symm
        have hτne : τ ≠ 1 := fun h => hdc (by rw [← hτc, h]; rfl)
        have hτsupp : τ.support ⊆ {a, b, c, d, e} := by
          intro x hx
          by_contra hnx
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnx
          have h1 : σ⁻¹ x ≠ a := fun h => hnx.2.1 (by
            calc x = σ (σ⁻¹ x) := (perm_apply_inv σ x).symm
              _ = σ a := by rw [h]
              _ = b := hb.symm)
          have h2 : σ⁻¹ x ≠ b := fun h => hnx.2.2.1 (by
            calc x = σ (σ⁻¹ x) := (perm_apply_inv σ x).symm
              _ = σ b := by rw [h]
              _ = c := hc_def.symm)
          have h3 : σ⁻¹ x ≠ d := fun h => hnx.2.2.2.2 (by
            calc x = σ (σ⁻¹ x) := (perm_apply_inv σ x).symm
              _ = σ d := by rw [h]
              _ = e := he_def.symm)
          have hginv : g⁻¹ (σ⁻¹ x) = σ⁻¹ x := by
            apply g.injective; rw [perm_apply_inv]
            exact (permThreeCycle_apply_other h1 h2 h3).symm
          have hτx : τ x = x := by
            change g (σ (g⁻¹ (σ⁻¹ x))) = x
            rw [hginv, perm_apply_inv]
            exact permThreeCycle_apply_other hnx.1 hnx.2.1 hnx.2.2.2.1
          exact Equiv.Perm.mem_support.mp hx hτx
        have hle_min := hk_min τ hτN hτne
        have hcard5 : τ.support.card ≤ 5 := by
          calc τ.support.card ≤ ({a, b, c, d, e} : Finset α).card := Finset.card_le_card hτsupp
            _ ≤ ({b, c, d, e} : Finset α).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({c, d, e} : Finset α).card + 1 + 1 := by linarith [Finset.card_insert_le b {c, d, e}]
            _ ≤ 3 + 1 + 1 := by linarith [Finset.card_le_three (a := c) (b := d) (c := e)]
        omega
      · set d := σ c with hd_def
        have hda : d ≠ a := hca_cyc
        have hdb : d ≠ b := fun h => hca (σ.injective (h.trans hb))
        have hdc : d ≠ c := fun h => hcb (σ.injective (h.trans hc_def))
        have hd_supp : d ∈ σ.support := by
          rw [Equiv.Perm.mem_support]; intro h; exact hdc (σ.injective (h.trans hd_def))
        have hk5 : 5 ≤ k := by
          by_contra hlt5
          have hsub4 : ({a, b, c, d} : Finset α) ⊆ σ.support := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl <;> assumption
          have hcard4 : ({a, b, c, d} : Finset α).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm, hda.symm]),
              Finset.card_insert_of_notMem (by simp [hcb.symm, hdb.symm]),
              Finset.card_insert_of_notMem (by simp [hdc.symm]), Finset.card_singleton]
          have hsupp4 : σ.support = {a, b, c, d} :=
            (Finset.eq_of_subset_of_card_le hsub4 (by omega)).symm
          have hsd : σ d = a := by
            have hmem : σ d ∈ σ.support := by
              rw [Equiv.Perm.mem_support]; intro h
              exact Equiv.Perm.mem_support.mp hd_supp (σ.injective h)
            rw [hsupp4] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h | h
            · exact h
            · exfalso; exact hda (σ.injective (h.trans hb))
            · exfalso; exact hdb (σ.injective (h.trans hc_def))
            · exfalso; exact hdc (σ.injective (h.trans hd_def))
          have hσeq : σ = permThreeCycle a b c * Equiv.swap c d := by
            ext x
            by_cases hxa : x = a
            · rw [hxa, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hca.symm hda.symm,
                permThreeCycle_apply_fst hab hca.symm]
            · by_cases hxb : x = b
              · rw [hxb, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hcb.symm hdb.symm,
                  permThreeCycle_apply_snd hca.symm hcb.symm]
              · by_cases hxc : x = c
                · rw [hxc, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                    permThreeCycle_apply_other hda hdb hdc]
                · by_cases hxd : x = d
                  · rw [hxd, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
                      permThreeCycle_apply_thd, hsd]
                  · have hxns : x ∉ σ.support := by rw [hsupp4]; simp [hxa, hxb, hxc, hxd]
                    rw [Equiv.Perm.notMem_support.mp hxns, Equiv.Perm.mul_apply,
                      Equiv.swap_apply_of_ne_of_ne hxc hxd,
                      permThreeCycle_apply_other hxa hxb hxc]
          rw [hσeq, map_mul,
            Equiv.Perm.mem_alternatingGroup.mp (permThreeCycle_mem_alternatingGroup hab hcb.symm),
            Equiv.Perm.sign_swap hdc.symm] at hσA
          simp at hσA
        by_cases hk6 : 6 ≤ k
        · have hex_e : ∃ e : α, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by
            have hle : ({a, b, c, d} : Finset α).card ≤ 4 := by
              calc ({a, b, c, d} : Finset α).card
                  ≤ ({b, c, d} : Finset α).card + 1 := Finset.card_insert_le _ _
                _ ≤ 3 + 1 := by linarith [Finset.card_le_three (a := b) (b := c) (c := d)]
            have hS : 0 < (Finset.univ \ ({a, b, c, d} : Finset α)).card := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
            rcases Finset.card_pos.mp hS with ⟨e, he⟩
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
              Finset.mem_singleton, true_and, not_or] at he
            exact ⟨e, he.1, he.2.1, he.2.2.1, he.2.2.2⟩
          rcases hex_e with ⟨e, hea, heb, hec, _⟩
          let g : Equiv.Perm α := permThreeCycle a b e
          have hgA : g ∈ alternatingGroup α := permThreeCycle_mem_alternatingGroup hab heb.symm
          let τ : Equiv.Perm α := (g * σ * g⁻¹) * σ⁻¹
          have hτN : τ ∈ N := N.mul_mem (hnorm g hgA σ hσN) (N.inv_mem hσN)
          have hτc : τ c = e := by
            have hσinv_c : σ⁻¹ c = b := by apply σ.injective; rw [perm_apply_inv]
            have hginv_b : g⁻¹ b = a := by
              apply g.injective; rw [perm_apply_inv]
              exact (permThreeCycle_apply_fst hab hea.symm).symm
            change g (σ (g⁻¹ (σ⁻¹ c))) = e
            rw [hσinv_c, hginv_b]
            exact permThreeCycle_apply_snd hea.symm heb.symm
          have hτne : τ ≠ 1 := fun h => hec (by rw [← hτc, h]; rfl)
          have hτsupp : τ.support ⊆ {a, b, c, e, σ e} := by
            intro x hx
            by_contra hnx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnx
            have h1 : σ⁻¹ x ≠ a := fun h => hnx.2.1 (by
              calc x = σ (σ⁻¹ x) := (perm_apply_inv σ x).symm
                _ = σ a := by rw [h]
                _ = b := hb.symm)
            have h2 : σ⁻¹ x ≠ b := fun h => hnx.2.2.1 (by
              calc x = σ (σ⁻¹ x) := (perm_apply_inv σ x).symm
                _ = σ b := by rw [h]
                _ = c := hc_def.symm)
            have h3 : σ⁻¹ x ≠ e := fun h => hnx.2.2.2.2 (by
              calc x = σ (σ⁻¹ x) := (perm_apply_inv σ x).symm
                _ = σ e := by rw [h])
            have hginv : g⁻¹ (σ⁻¹ x) = σ⁻¹ x := by
              apply g.injective; rw [perm_apply_inv]
              exact (permThreeCycle_apply_other h1 h2 h3).symm
            have hτx : τ x = x := by
              change g (σ (g⁻¹ (σ⁻¹ x))) = x
              rw [hginv, perm_apply_inv]
              exact permThreeCycle_apply_other hnx.1 hnx.2.1 hnx.2.2.2.1
            exact Equiv.Perm.mem_support.mp hx hτx
          have hle_min := hk_min τ hτN hτne
          have hcard5 : τ.support.card ≤ 5 := by
            calc τ.support.card ≤ ({a, b, c, e, σ e} : Finset α).card := Finset.card_le_card hτsupp
              _ ≤ ({b, c, e, σ e} : Finset α).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({c, e, σ e} : Finset α).card + 1 + 1 := by
                    linarith [Finset.card_insert_le b {c, e, σ e}]
              _ ≤ 3 + 1 + 1 := by linarith [Finset.card_le_three (a := c) (b := e) (c := σ e)]
          omega
        · have hk_eq5 : k = 5 := by omega
          have hex_e : ∃ e ∈ σ.support, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by
            have hlt : ({a, b, c, d} : Finset α).card < σ.support.card := by
              have hle : ({a, b, c, d} : Finset α).card ≤ 4 := by
                calc ({a, b, c, d} : Finset α).card
                    ≤ ({b, c, d} : Finset α).card + 1 := Finset.card_insert_le _ _
                  _ ≤ 3 + 1 := by linarith [Finset.card_le_three (a := b) (b := c) (c := d)]
              omega
            rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨e, he, heabcd⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at heabcd
            exact ⟨e, he, heabcd.1, heabcd.2.1, heabcd.2.2.1, heabcd.2.2.2⟩
          rcases hex_e with ⟨e, he_supp, hea, heb, hec, hed⟩
          have hsupp5 : σ.support = {a, b, c, d, e} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro u hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption
            · rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm, hda.symm, hea.symm]),
                Finset.card_insert_of_notMem (by simp [hcb.symm, hdb.symm, heb.symm]),
                Finset.card_insert_of_notMem (by simp [hdc.symm, hec.symm]),
                Finset.card_insert_of_notMem (by simp [hed.symm]), Finset.card_singleton]
              omega
          have hsd : σ d = e := by
            have hmem : σ d ∈ σ.support := by
              rw [Equiv.Perm.mem_support]; intro h
              exact Equiv.Perm.mem_support.mp hd_supp (σ.injective h)
            rw [hsupp5] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h | h | h
            · exfalso
              have hse_mem : σ e ∈ σ.support := by
                rw [Equiv.Perm.mem_support]; intro h1; exact Equiv.Perm.mem_support.mp he_supp (σ.injective h1)
              rw [hsupp5] at hse_mem
              simp only [Finset.mem_insert, Finset.mem_singleton] at hse_mem
              rcases hse_mem with h1 | h1 | h1 | h1 | h1
              · exact hed (σ.injective (h1.trans h.symm))
              · exact hea (σ.injective (h1.trans hb))
              · exact heb (σ.injective (h1.trans hc_def))
              · exact hec (σ.injective (h1.trans hd_def))
              · exact Equiv.Perm.mem_support.mp he_supp h1
            · exfalso; exact hda (σ.injective (h.trans hb))
            · exfalso; exact hdb (σ.injective (h.trans hc_def))
            · exfalso; exact hdc (σ.injective (h.trans hd_def))
            · exact h
          have hse : σ e = a := by
            have hmem : σ e ∈ σ.support := by
              rw [Equiv.Perm.mem_support]; intro h1; exact Equiv.Perm.mem_support.mp he_supp (σ.injective h1)
            rw [hsupp5] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h | h | h
            · exact h
            · exfalso; exact hea (σ.injective (h.trans hb))
            · exfalso; exact heb (σ.injective (h.trans hc_def))
            · exfalso; exact hec (σ.injective (h.trans hd_def))
            · exfalso; exact Equiv.Perm.mem_support.mp he_supp h
          let g : Equiv.Perm α := permThreeCycle a b c
          have hgA : g ∈ alternatingGroup α := permThreeCycle_mem_alternatingGroup hab hcb.symm
          let τ : Equiv.Perm α := (g * σ * g⁻¹) * σ⁻¹
          have hτN : τ ∈ N := N.mul_mem (hnorm g hgA σ hσN) (N.inv_mem hσN)
          have hτa : τ a = b := by
            have hσinv_a : σ⁻¹ a = e := by apply σ.injective; rw [perm_apply_inv, hse]
            have hginv_e : g⁻¹ e = e := by
              apply g.injective; rw [perm_apply_inv]
              exact (permThreeCycle_apply_other hea heb hec).symm
            change g (σ (g⁻¹ (σ⁻¹ a))) = b
            rw [hσinv_a, hginv_e, hse]
            exact permThreeCycle_apply_fst hab hca.symm
          have hτne : τ ≠ 1 := fun h => hab.symm (by rw [← hτa, h]; rfl)
          have hτsupp : τ.support ⊆ {a, b, d} := by
            intro x hx
            by_contra hnx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnx
            have hτx : τ x = x := by
              by_cases hxc : x = c
              · rw [hxc]
                have hσinv_c : σ⁻¹ c = b := by apply σ.injective; rw [perm_apply_inv]
                have hginv_b : g⁻¹ b = a := by
                  apply g.injective; rw [perm_apply_inv]
                  exact (permThreeCycle_apply_fst hab hca.symm).symm
                change g (σ (g⁻¹ (σ⁻¹ c))) = c
                rw [hσinv_c, hginv_b]
                exact permThreeCycle_apply_snd hca.symm hcb.symm
              · by_cases hxe : x = e
                · rw [hxe]
                  have hσinv_e : σ⁻¹ e = d := by apply σ.injective; rw [perm_apply_inv, hsd]
                  have hginv_d : g⁻¹ d = d := by
                    apply g.injective; rw [perm_apply_inv]
                    exact (permThreeCycle_apply_other hda hdb hdc).symm
                  change g (σ (g⁻¹ (σ⁻¹ e))) = e
                  rw [hσinv_e, hginv_d, hsd]
                  exact permThreeCycle_apply_other hea heb hec
                · have hxns : x ∉ σ.support := by rw [hsupp5]; simp [hnx.1, hnx.2.1, hxc, hnx.2.2, hxe]
                  have hσx : σ x = x := Equiv.Perm.notMem_support.mp hxns
                  have hσinv_x : σ⁻¹ x = x := by apply σ.injective; rw [perm_apply_inv, hσx]
                  have hginv_x : g⁻¹ x = x := by
                    apply g.injective; rw [perm_apply_inv]
                    exact (permThreeCycle_apply_other hnx.1 hnx.2.1 hxc).symm
                  change g (σ (g⁻¹ (σ⁻¹ x))) = x
                  rw [hσinv_x, hginv_x, hσx]
                  exact permThreeCycle_apply_other hnx.1 hnx.2.1 hxc
            exact Equiv.Perm.mem_support.mp hx hτx
          have hle_min := hk_min τ hτN hτne
          have hcard3 : τ.support.card ≤ 3 :=
            le_trans (Finset.card_le_card hτsupp) Finset.card_le_three
          omega

lemma exists_commutator_ne_one_of_ne_one {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) {σ : Equiv.Perm α} (hne : σ ≠ 1) :
    ∃ a ∈ alternatingGroup α, σ * a * σ⁻¹ * a⁻¹ ≠ 1 := by
  have hex : ∃ x : α, σ x ≠ x := by
    by_contra h; push Not at h; exact hne (Equiv.Perm.ext h)
  rcases hex with ⟨x, hx⟩
  rcases exists_two_outside_pair hcard x (σ x) with ⟨u, v, huv, hux, husx, hvx, hvsx⟩
  let a : Equiv.Perm α := permThreeCycle x u v
  refine ⟨a, permThreeCycle_mem_alternatingGroup hux.symm huv, ?_⟩
  intro heq
  have hcomm : σ * a = a * σ := by
    have h1 := congrArg (· * (a * σ)) heq
    simpa [mul_assoc] using h1
  have hact := congrArg (fun p : Equiv.Perm α => p x) hcomm
  simp only [Equiv.Perm.mul_apply] at hact
  rw [permThreeCycle_apply_fst hux.symm hvx.symm,
    permThreeCycle_apply_other hx husx.symm hvsx.symm] at hact
  exact hux (σ.injective hact)

lemma exists_commutator_threeCycle_card4 {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 4) {σ : Equiv.Perm α} (hodd : Equiv.Perm.sign σ = -1) :
    ∃ (c : Equiv.Perm α) (x y z : α),
      c ∈ alternatingGroup α ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      σ * c * σ⁻¹ * c⁻¹ = permThreeCycle x y z := by
  have hne : σ ≠ 1 := fun h => by rw [h, map_one] at hodd; simp at hodd
  have hex : ∃ a : α, σ a ≠ a := by
    by_contra h; push Not at h; exact hne (Equiv.Perm.ext h)
  rcases hex with ⟨a, ha⟩
  set b := σ a
  have hab : a ≠ b := ha.symm
  rcases exists_two_outside_pair (by omega : 4 ≤ Fintype.card α) a b with
    ⟨c, d, hcd, hca, hcb, hda, hdb⟩
  have huniv : ∀ x : α, x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x
    by_contra h; push Not at h
    have h5 : ({a, b, c, d, x} : Finset α).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm, hda.symm, Ne.symm h.1]),
        Finset.card_insert_of_notMem (by simp [hcb.symm, hdb.symm, Ne.symm h.2.1]),
        Finset.card_insert_of_notMem (by simp [hcd, Ne.symm h.2.2.1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm h.2.2.2]), Finset.card_singleton]
    have hle : 5 ≤ Fintype.card α := by
      rw [← Finset.card_univ]; linarith [Finset.card_le_card (Finset.subset_univ {a, b, c, d, x})]
    omega
  by_cases hba : σ b = a
  · have hsc : σ c = c := by
      rcases huniv (σ c) with h | h | h | h
      · exfalso; exact hcb (σ.injective (h.trans hba.symm))
      · exfalso; exact hca (σ.injective h)
      · exact h
      · exfalso
        have hsd : σ d = c := by
          rcases huniv (σ d) with h1 | h1 | h1 | h1
          · exfalso; exact hdb (σ.injective (h1.trans hba.symm))
          · exfalso; exact hda (σ.injective h1)
          · exact h1
          · exfalso; exact hcd (σ.injective (h.trans h1.symm))
        have hσeq : σ = Equiv.swap a b * Equiv.swap c d := by
          ext x
          rcases huniv x with rfl | rfl | rfl | rfl
          · simp [Equiv.swap_apply_of_ne_of_ne hca.symm hda.symm, b]
          · simp [Equiv.swap_apply_of_ne_of_ne hcb.symm hdb.symm, hba]
          · simp [Equiv.swap_apply_of_ne_of_ne hda hdb, h]
          · simp [Equiv.swap_apply_of_ne_of_ne hca hcb, hsd]
        rw [hσeq, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd] at hodd
        simp at hodd
    let t := permThreeCycle a b c
    have hba_eq : σ a = b := rfl
    refine ⟨t, a, b, c, permThreeCycle_mem_alternatingGroup hab hcb.symm, hab, hcb.symm, hca.symm, ?_⟩
    rw [conj_permThreeCycle, hba_eq, hba, hsc, permThreeCycle_inv hab hcb.symm hca.symm]
    ext x
    rcases huniv x with hx | hx | hx | hx
    · rw [hx]; simp only [Equiv.Perm.mul_apply]
      rw [permThreeCycle_apply_fst hca.symm hab, permThreeCycle_apply_thd,
        permThreeCycle_apply_fst hab hca.symm]
    · rw [hx]; simp only [Equiv.Perm.mul_apply]
      rw [permThreeCycle_apply_thd, permThreeCycle_apply_snd hcb.symm hca.symm,
        permThreeCycle_apply_snd hca.symm hcb.symm]
    · rw [hx]; simp only [Equiv.Perm.mul_apply]
      rw [permThreeCycle_apply_snd hab hcb, permThreeCycle_apply_fst hab.symm hcb.symm,
        permThreeCycle_apply_thd]
    · rw [hx]; simp only [Equiv.Perm.mul_apply]
      rw [permThreeCycle_apply_other hda hcd.symm hdb, permThreeCycle_apply_other hdb hda hcd.symm,
        permThreeCycle_apply_other hda hdb hcd.symm]
  · have hsb : σ b = c ∨ σ b = d := by
      rcases huniv (σ b) with h | h | h | h
      · exact absurd h hba
      · exact absurd (σ.injective h) hab.symm
      · exact Or.inl h
      · exact Or.inr h
    have h4cyc : ∀ (u v : α), u ≠ v → u ≠ a → u ≠ b → v ≠ a → v ≠ b →
        (∀ x : α, x = a ∨ x = b ∨ x = u ∨ x = v) → σ b = u →
        ∃ (t : Equiv.Perm α) (x y z : α),
          t ∈ alternatingGroup α ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
          σ * t * σ⁻¹ * t⁻¹ = permThreeCycle x y z := by
      intro u v huv hua hub hva hvb hall hbu
      have hsu : σ u = v := by
        rcases hall (σ u) with h | h | h | h
        · exfalso
          have hsv : σ v = v := by
            rcases hall (σ v) with h1 | h1 | h1 | h1
            · exfalso; exact huv (σ.injective (h.trans h1.symm))
            · exfalso; exact hva (σ.injective h1)
            · exfalso; exact hvb (σ.injective (h1.trans hbu.symm))
            · exact h1
          have hσeq : σ = permThreeCycle a b u := by
            ext x
            rcases hall x with hx | hx | hx | hx
            · rw [hx, permThreeCycle_apply_fst hab hua.symm]
            · rw [hx, hbu, permThreeCycle_apply_snd hua.symm hub.symm]
            · rw [hx, h, permThreeCycle_apply_thd]
            · rw [hx, hsv, permThreeCycle_apply_other hva hvb huv.symm]
          rw [hσeq, Equiv.Perm.mem_alternatingGroup.mp (permThreeCycle_mem_alternatingGroup hab hub.symm)] at hodd
          simp at hodd
        · exfalso; exact hua (σ.injective h)
        · exfalso; exact hub (σ.injective (h.trans hbu.symm))
        · exact h
      let t := permThreeCycle a b u
      have hba_eq : σ a = b := rfl
      refine ⟨t, a, v, b, permThreeCycle_mem_alternatingGroup hab hub.symm, hva.symm, hvb, hab, ?_⟩
      rw [conj_permThreeCycle, hba_eq, hbu, hsu, permThreeCycle_inv hab hub.symm hua.symm]
      ext x
      rcases hall x with hx | hx | hx | hx
      · rw [hx]; simp only [Equiv.Perm.mul_apply]
        rw [permThreeCycle_apply_fst hua.symm hab, permThreeCycle_apply_snd hvb.symm huv,
          permThreeCycle_apply_fst hva.symm hab]
      · rw [hx]; simp only [Equiv.Perm.mul_apply]
        rw [permThreeCycle_apply_thd, permThreeCycle_apply_other hab hua.symm hva.symm,
          permThreeCycle_apply_thd]
      · rw [hx]; simp only [Equiv.Perm.mul_apply]
        rw [permThreeCycle_apply_snd hab hub, permThreeCycle_apply_fst hub.symm hvb.symm,
          permThreeCycle_apply_other hua huv hub]
      · rw [hx]; simp only [Equiv.Perm.mul_apply]
        rw [permThreeCycle_apply_other hva huv.symm hvb, permThreeCycle_apply_thd,
          permThreeCycle_apply_snd hab hvb]
    rcases hsb with hbc | hbd
    · exact h4cyc c d hcd hca hcb hda hdb huniv hbc
    · exact h4cyc d c hcd.symm hda hdb hca hcb (fun x => by
        rcases huniv x with h | h | h | h <;> tauto) hbd

lemma exists_commutator_threeCycle_card3 {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 3) {σ : Equiv.Perm α} (hodd : Equiv.Perm.sign σ = -1) :
    ∃ (c : Equiv.Perm α) (x y z : α),
      c ∈ alternatingGroup α ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      σ * c * σ⁻¹ * c⁻¹ = permThreeCycle x y z := by
  have hne : σ ≠ 1 := fun h => by rw [h, map_one] at hodd; simp at hodd
  have hex : ∃ a : α, σ a ≠ a := by
    by_contra h; push Not at h; exact hne (Equiv.Perm.ext h)
  rcases hex with ⟨a, ha⟩
  set b := σ a with hb
  have hab : a ≠ b := ha.symm
  have hex_c : ∃ c : α, c ≠ a ∧ c ≠ b := by
    have hS : 0 < (Finset.univ \ ({a, b} : Finset α)).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hab]; omega
    rcases Finset.card_pos.mp hS with ⟨c, hc⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hc
    exact ⟨c, hc.1, hc.2⟩
  rcases hex_c with ⟨c, hca, hcb⟩
  have huniv : ∀ x : α, x = a ∨ x = b ∨ x = c := by
    intro x
    by_contra h; push Not at h
    have h4 : ({a, b, c, x} : Finset α).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm, Ne.symm h.1]),
        Finset.card_insert_of_notMem (by simp [hcb.symm, Ne.symm h.2.1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm h.2.2]), Finset.card_singleton]
    have hle : 4 ≤ Fintype.card α := by
      rw [← Finset.card_univ]; linarith [Finset.card_le_card (Finset.subset_univ {a, b, c, x})]
    omega
  have hba : σ b = a := by
    rcases huniv (σ b) with h | h | h
    · exact h
    · exfalso; exact hab (σ.injective (hb.trans h.symm))
    · exfalso
      have hsc : σ c = a := by
        rcases huniv (σ c) with h1 | h1 | h1
        · exact h1
        · exfalso; exact hca (σ.injective (h1.trans hb))
        · exfalso; exact hcb (σ.injective (h1.trans h.symm))
      have hσeq : σ = permThreeCycle a b c := by
        ext x
        rcases huniv x with hx | hx | hx
        · rw [hx, permThreeCycle_apply_fst hab hca.symm]
        · rw [hx, h, permThreeCycle_apply_snd hca.symm hcb.symm]
        · rw [hx, hsc, permThreeCycle_apply_thd]
      rw [hσeq, Equiv.Perm.mem_alternatingGroup.mp (permThreeCycle_mem_alternatingGroup hab hcb.symm)] at hodd
      simp at hodd
  have hsc : σ c = c := by
    rcases huniv (σ c) with h | h | h
    · exfalso; exact hcb (σ.injective (h.trans hba.symm))
    · exfalso; exact hca (σ.injective (h.trans hb))
    · exact h
  let t := permThreeCycle a b c
  have hba_eq : σ a = b := rfl
  refine ⟨t, a, b, c, permThreeCycle_mem_alternatingGroup hab hcb.symm, hab, hcb.symm, hca.symm, ?_⟩
  rw [conj_permThreeCycle, hba_eq, hba, hsc, permThreeCycle_inv hab hcb.symm hca.symm]
  ext x
  rcases huniv x with hx | hx | hx
  · rw [hx]; simp only [Equiv.Perm.mul_apply]
    rw [permThreeCycle_apply_fst hca.symm hab, permThreeCycle_apply_thd,
      permThreeCycle_apply_fst hab hca.symm]
  · rw [hx]; simp only [Equiv.Perm.mul_apply]
    rw [permThreeCycle_apply_thd, permThreeCycle_apply_snd hcb.symm hca.symm,
      permThreeCycle_apply_snd hca.symm hcb.symm]
  · rw [hx]; simp only [Equiv.Perm.mul_apply]
    rw [permThreeCycle_apply_snd hab hcb, permThreeCycle_apply_fst hab.symm hcb.symm,
      permThreeCycle_apply_thd]

lemma commutator_alternatingGroup_eq_top {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 5 ≤ Fintype.card α) :
    commutator (alternatingGroup α) = ⊤ := by
  let H : Subgroup (Equiv.Perm α) := (commutator (alternatingGroup α)).map (alternatingGroup α).subtype
  have hHle : H ≤ alternatingGroup α := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  have hnorm : ∀ g ∈ alternatingGroup α, ∀ n ∈ H, g * n * g⁻¹ ∈ H := by
    rintro g hg _ ⟨x, hx, rfl⟩
    refine ⟨⟨g, hg⟩ * x * ⟨g, hg⟩⁻¹, ?_, rfl⟩
    exact Subgroup.Normal.conj_mem (inferInstance : (commutator (alternatingGroup α)).Normal) x hx ⟨g, hg⟩
  have hex : ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    rcases Finset.one_lt_card.mp (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset α).card)
      with ⟨a, _, b, _, hab⟩
    rcases exists_two_outside_pair (by omega) a b with ⟨c, d, hcd, hca, hcb, hda, hdb⟩
    exact ⟨a, b, c, d, hab, hca.symm, hda.symm, hcb.symm, hdb.symm, hcd⟩
  rcases hex with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩
  let σ : alternatingGroup α := ⟨permThreeCycle a b c, permThreeCycle_mem_alternatingGroup hab hbc⟩
  let τ : alternatingGroup α := ⟨permThreeCycle a b d, permThreeCycle_mem_alternatingGroup hab hbd⟩
  have hmem : (σ * τ * σ⁻¹ * τ⁻¹ : alternatingGroup α).1 ∈ H :=
    ⟨σ * τ * σ⁻¹ * τ⁻¹, Subgroup.commutator_mem_commutator (Subgroup.mem_top σ) (Subgroup.mem_top τ), rfl⟩
  have hne : (σ * τ * σ⁻¹ * τ⁻¹ : alternatingGroup α).1 ≠ 1 := by
    intro h
    have h1 := congrArg (fun p : Equiv.Perm α => p c) h
    have hcomm : σ.1 * τ.1 = τ.1 * σ.1 := by
      have h2 := congrArg (· * (τ.1 * σ.1)) h
      simpa [mul_assoc] using h2
    have hact := congrArg (fun p : Equiv.Perm α => p c) hcomm
    simp only [Equiv.Perm.mul_apply, σ, τ] at hact
    rw [permThreeCycle_apply_other hac.symm hbc.symm hcd,
      permThreeCycle_apply_thd, permThreeCycle_apply_fst hab had] at hact
    exact hab hact
  have htop : alternatingGroup α ≤ H :=
    alternatingGroup_le_of_normal_nontrivial hcard hHle hnorm hmem hne
  rw [eq_top_iff]
  intro g _
  rcases htop g.2 with ⟨x, hx, hval⟩
  have : x = g := Subtype.ext hval
  rwa [← this]

/-! ## Section 2: Covering Maps, `CoveringTransportData`, and Spanning-Tree Coordinates -/

section CoveringBasic

variable {D DQ : Type} [Fintype D] [DecidableEq D] [Fintype DQ] [DecidableEq DQ]
variable {M : OrientedCubicMap D} {Q : OrientedCubicMap DQ} {π : D → DQ} {d : ℕ}

lemma IsMapCovering.rot (hcov : IsMapCovering M Q π d) (x : D) :
    π (M.rot x) = Q.rot (π x) := by
  change π (M.faceNext (M.rev x)) = Q.faceNext (Q.rev (π x))
  rw [hcov.2.2.1, hcov.2.1]

lemma IsMapCovering.rot_symm (hcov : IsMapCovering M Q π d) (x : D) :
    π (M.rot.symm x) = Q.rot.symm (π x) := by
  rw [M.rot_symm_eq_sq, Q.rot_symm_eq_sq, hcov.rot, hcov.rot]

lemma IsMapCovering.faceNext_symm (hcov : IsMapCovering M Q π d) (x : D) :
    π (M.faceNext.symm x) = Q.faceNext.symm (π x) := by
  apply Q.faceNext.injective
  rw [Equiv.apply_symm_apply, ← hcov.2.2.1, Equiv.apply_symm_apply]

lemma IsMapCovering.zpow_faceNext (hcov : IsMapCovering M Q π d) (k : ℤ) (x : D) :
    π ((M.faceNext ^ k) x) = (Q.faceNext ^ k) (π x) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hcov.2.2.1, ih, zpow_add, zpow_one]; rfl
  | pred n ih =>
    apply Q.faceNext.injective
    have h1 : M.faceNext ((M.faceNext ^ (-(n : ℤ) - 1)) x) = (M.faceNext ^ (-(n : ℤ))) x := by
      calc M.faceNext ((M.faceNext ^ (-(n : ℤ) - 1)) x)
          = (M.faceNext ^ (1 + (-(n : ℤ) - 1))) x := by rw [zpow_add, zpow_one]; rfl
        _ = (M.faceNext ^ (-(n : ℤ))) x := by ring_nf
    have h2 : Q.faceNext ((Q.faceNext ^ (-(n : ℤ) - 1)) (π x)) = (Q.faceNext ^ (-(n : ℤ))) (π x) := by
      calc Q.faceNext ((Q.faceNext ^ (-(n : ℤ) - 1)) (π x))
          = (Q.faceNext ^ (1 + (-(n : ℤ) - 1))) (π x) := by rw [zpow_add, zpow_one]; rfl
        _ = (Q.faceNext ^ (-(n : ℤ))) (π x) := by ring_nf
    rw [← hcov.2.2.1, h1, ih, h2]

lemma IsMapCovering.surjective (hcov : IsMapCovering M Q π d) : Function.Surjective π := by
  intro y
  have hpos : 0 < (Finset.univ.filter fun x : D => π x = y).card := by
    rw [hcov.2.2.2.1 y]; exact hcov.1
  rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact ⟨x, hx⟩

lemma IsMapCovering.card_darts (hcov : IsMapCovering M Q π d) :
    Nat.card D = d * Nat.card DQ := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h := Finset.card_eq_sum_card_fiberwise (f := π) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ] at h
  rw [h]
  simp only [hcov.2.2.2.1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

lemma IsMapCovering.card_vertex (hcov : IsMapCovering M Q π d) :
    Nat.card M.Vertex = d * Nat.card Q.Vertex := by
  have h1 := M.card_darts_eq_three_mul_vertex
  have h2 := Q.card_darts_eq_three_mul_vertex
  have h3 := hcov.card_darts
  have hmul : 3 * Nat.card M.Vertex = 3 * (d * Nat.card Q.Vertex) := by
    calc 3 * Nat.card M.Vertex = Nat.card D := h1.symm
      _ = d * Nat.card DQ := h3
      _ = d * (3 * Nat.card Q.Vertex) := by rw [h2]
      _ = 3 * (d * Nat.card Q.Vertex) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) hmul

lemma IsMapCovering.card_edge (hcov : IsMapCovering M Q π d) :
    Nat.card M.Edge = d * Nat.card Q.Edge := by
  have h1 := M.card_darts_eq_two_mul_edge
  have h2 := Q.card_darts_eq_two_mul_edge
  have h3 := hcov.card_darts
  have hmul : 2 * Nat.card M.Edge = 2 * (d * Nat.card Q.Edge) := by
    calc 2 * Nat.card M.Edge = Nat.card D := h1.symm
      _ = d * Nat.card DQ := h3
      _ = d * (2 * Nat.card Q.Edge) := by rw [h2]
      _ = 2 * (d * Nat.card Q.Edge) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hmul

/-- Vertex projection `M.Vertex → Q.Vertex` induced by a covering map. -/
def IsMapCovering.projV (hcov : IsMapCovering M Q π d) : M.Vertex → Q.Vertex :=
  Quotient.map' π fun x₁ x₂ hrel => by
    have hv : M.vertexOf x₁ = M.vertexOf x₂ := Quotient.sound hrel
    rw [M.vertexOf_eq_iff] at hv
    refine Quotient.exact ?_
    change Q.vertexOf (π x₁) = Q.vertexOf (π x₂)
    rw [Q.vertexOf_eq_iff]
    rcases hv with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hcov.rot x₁))
    · exact Or.inr (Or.inr (by rw [hcov.rot, hcov.rot]))

/-- Edge projection `M.Edge → Q.Edge` induced by a covering map. -/
def IsMapCovering.projE (hcov : IsMapCovering M Q π d) : M.Edge → Q.Edge :=
  Quotient.map' π fun x₁ x₂ hrel => by
    have he : M.edgeOf x₁ = M.edgeOf x₂ := Quotient.sound hrel
    rw [M.edgeOf_eq_iff] at he
    refine Quotient.exact ?_
    change Q.edgeOf (π x₁) = Q.edgeOf (π x₂)
    rw [Q.edgeOf_eq_iff]
    rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (hcov.2.1 x₁)

/-- Face projection `M.Face → Q.Face` induced by a covering map. -/
def IsMapCovering.projF (hcov : IsMapCovering M Q π d) : M.Face → Q.Face :=
  Quotient.map' π fun x₁ x₂ hrel => by
    have hf : M.faceOf x₁ = M.faceOf x₂ := Quotient.sound hrel
    rw [M.faceOf_eq_iff] at hf
    refine Quotient.exact ?_
    change Q.faceOf (π x₁) = Q.faceOf (π x₂)
    rw [Q.faceOf_eq_iff]
    rcases hf with ⟨k, rfl⟩
    exact ⟨k, (hcov.zpow_faceNext k x₁).symm⟩

lemma IsMapCovering.projF_surjective (hcov : IsMapCovering M Q π d) :
    Function.Surjective hcov.projF := by
  intro F
  refine Quotient.inductionOn F fun y => ?_
  rcases hcov.surjective y with ⟨x, rfl⟩
  exact ⟨M.faceOf x, rfl⟩

/-- Induced face bijection `M.Face ≃ Q.Face` of a face-preserving covering map. -/
noncomputable def IsMapCovering.faceEquiv (hcov : IsMapCovering M Q π d) : M.Face ≃ Q.Face :=
  Equiv.ofBijective hcov.projF
    ((Fintype.bijective_iff_surjective_and_card hcov.projF).mpr
      ⟨hcov.projF_surjective, by
        have hc := hcov.2.2.2.2
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
        exact hc.symm⟩)

lemma IsMapCovering.faceEquiv_faceOf (hcov : IsMapCovering M Q π d) (x : D) :
    hcov.faceEquiv (M.faceOf x) = Q.faceOf (π x) := rfl

lemma IsMapCovering.faceOf_eq_iff (hcov : IsMapCovering M Q π d) (x : D) (F : M.Face) :
    M.faceOf x = F ↔ Q.faceOf (π x) = hcov.faceEquiv F := by
  rw [← hcov.faceEquiv_faceOf x]
  exact hcov.faceEquiv.injective.eq_iff.symm

lemma IsMapCovering.turnCorner (hcov : IsMapCovering M Q π d) (F : M.Face) (x : D) :
    π (M.turnCorner F x) = Q.turnCorner (hcov.faceEquiv F) (π x) := by
  change π (M.turnCornerFn F x) = Q.turnCornerFn (hcov.faceEquiv F) (π x)
  unfold OrientedCubicMap.turnCornerFn
  have h0 := hcov.faceOf_eq_iff x F
  have h1 : M.faceOf (M.rot.symm x) = F ↔ Q.faceOf (Q.rot.symm (π x)) = hcov.faceEquiv F := by
    rw [← hcov.rot_symm]; exact hcov.faceOf_eq_iff _ F
  have h2 : M.faceOf (M.rot x) = F ↔ Q.faceOf (Q.rot (π x)) = hcov.faceEquiv F := by
    rw [← hcov.rot]; exact hcov.faceOf_eq_iff _ F
  by_cases c0 : M.faceOf x = F
  · simp only [c0, h0.mp c0, ↓reduceIte, hcov.2.2.1]
  · by_cases c1 : M.faceOf (M.rot.symm x) = F
    · simp only [c0, c1, h0.not.mp c0, h1.mp c1, ↓reduceIte, hcov.rot, hcov.2.2.1, hcov.rot_symm]
    · by_cases c2 : M.faceOf (M.rot x) = F
      · simp only [c0, c1, c2, h0.not.mp c0, h1.not.mp c1, h2.mp c2, ↓reduceIte,
          hcov.rot_symm, hcov.2.2.1, hcov.rot]
      · simp only [c0, c1, c2, h0.not.mp c0, h1.not.mp c1, h2.not.mp c2, ↓reduceIte]

lemma IsMapCovering.turnSide (hcov : IsMapCovering M Q π d) (F : M.Face) (x : D) :
    π (M.turnSide F x) = Q.turnSide (hcov.faceEquiv F) (π x) := by
  change π (M.turnSideFn F x) = Q.turnSideFn (hcov.faceEquiv F) (π x)
  unfold OrientedCubicMap.turnSideFn
  have h0 := hcov.faceOf_eq_iff x F
  have h1 : M.faceOf (M.rev x) = F ↔ Q.faceOf (Q.rev (π x)) = hcov.faceEquiv F := by
    rw [← hcov.2.1]; exact hcov.faceOf_eq_iff _ F
  by_cases c0 : M.faceOf x = F
  · simp only [c0, h0.mp c0, ↓reduceIte, hcov.2.2.1]
  · by_cases c1 : M.faceOf (M.rev x) = F
    · simp only [c0, c1, h0.not.mp c0, h1.mp c1, ↓reduceIte, hcov.2.1, hcov.2.2.1]
    · simp only [c0, c1, h0.not.mp c0, h1.not.mp c1, ↓reduceIte]

/-- Fiber bijection between darts over `q` and vertices over `Q.vertexOf q`. -/
noncomputable def IsMapCovering.fiberDartToVertex (hcov : IsMapCovering M Q π d) (q : DQ) :
    { x : D // π x = q } ≃ { V : M.Vertex // hcov.projV V = Q.vertexOf q } := by
  refine Equiv.ofBijective (fun x => ⟨M.vertexOf x.1, by change Q.vertexOf (π x.1) = _; rw [x.2]⟩)
    ⟨?_, ?_⟩
  · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
    apply Subtype.ext
    have hv : M.vertexOf x₁ = M.vertexOf x₂ := congrArg Subtype.val heq
    rw [M.vertexOf_eq_iff] at hv
    rcases hv with rfl | rfl | rfl
    · rfl
    · exfalso
      have hne : Q.rot q ≠ q := Q.rot_ne q
      exact hne (by
        calc Q.rot q = Q.rot (π x₁) := by rw [hx₁]
          _ = π (M.rot x₁) := (hcov.rot x₁).symm
          _ = q := hx₂)
    · exfalso
      exact Q.rot_sq_ne q (by
        calc Q.rot (Q.rot q) = Q.rot (Q.rot (π x₁)) := by rw [hx₁]
          _ = π (M.rot (M.rot x₁)) := by rw [hcov.rot, hcov.rot]
          _ = q := hx₂)
  · rintro ⟨V, hV⟩
    refine Quotient.inductionOn V (fun x hV => ?_) hV
    have hq : Q.vertexOf (π x) = Q.vertexOf q := hV
    rw [eq_comm, Q.vertexOf_eq_iff] at hq
    rcases hq with h | h | h
    · exact ⟨⟨x, h⟩, Subtype.ext rfl⟩
    · refine ⟨⟨M.rot (M.rot x), ?_⟩, Subtype.ext ?_⟩
      · rw [hcov.rot, hcov.rot, h, Q.rot_apply_rot_apply_rot]
      · dsimp only; rw [M.vertexOf_rot, M.vertexOf_rot]; rfl
    · refine ⟨⟨M.rot x, ?_⟩, Subtype.ext ?_⟩
      · rw [hcov.rot, h, Q.rot_apply_rot_apply_rot]
      · dsimp only; exact M.vertexOf_rot x

/-- Fiber bijection between darts over `q` and edges over `Q.edgeOf q`. -/
noncomputable def IsMapCovering.fiberDartToEdge (hcov : IsMapCovering M Q π d) (q : DQ) :
    { x : D // π x = q } ≃ { E : M.Edge // hcov.projE E = Q.edgeOf q } := by
  refine Equiv.ofBijective (fun x => ⟨M.edgeOf x.1, by change Q.edgeOf (π x.1) = _; rw [x.2]⟩)
    ⟨?_, ?_⟩
  · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
    apply Subtype.ext
    have he : M.edgeOf x₁ = M.edgeOf x₂ := congrArg Subtype.val heq
    rw [M.edgeOf_eq_iff] at he
    rcases he with rfl | rfl
    · rfl
    · exfalso
      exact Q.rev_ne q (by
        calc Q.rev q = Q.rev (π x₁) := by rw [hx₁]
          _ = π (M.rev x₁) := (hcov.2.1 x₁).symm
          _ = q := hx₂)
  · rintro ⟨E, hE⟩
    refine Quotient.inductionOn E (fun x hE => ?_) hE
    have hq : Q.edgeOf (π x) = Q.edgeOf q := hE
    rw [eq_comm, Q.edgeOf_eq_iff] at hq
    rcases hq with h | h
    · exact ⟨⟨x, h⟩, Subtype.ext rfl⟩
    · refine ⟨⟨M.rev x, ?_⟩, ?_⟩
      · rw [hcov.2.1, h, Q.rev_apply_rev]
      · exact Subtype.ext (by dsimp only; exact M.edgeOf_rev x)

end CoveringBasic

/-- Bundled spanning-tree sheet coordinates and half-edge monodromy data for a covering map
`π : M → Q` of degree `d`. -/
structure CoveringTransportData {D DQ : Type} [Fintype D] [DecidableEq D]
    [Fintype DQ] [DecidableEq DQ]
    (M : OrientedCubicMap D) (Q : OrientedCubicMap DQ) (π : D → DQ) (d : ℕ) where
  hcov : IsMapCovering M Q π d
  T_sub : Finset DQ
  eC : D ≃ Q.Vertex × Fin d × ZMod 3
  eS : D ≃ Q.Edge × Fin d × ZMod 2
  hEdge : DQ → Equiv.Perm (Fin d)
  compat : IsCompatibleCoords M Q π d eC eS
  sheet_rel : ∀ x : D, (eS x).2.1 = hEdge (π x) (eC x).2.1
  tree_conn : (subdividedSubgraph Q T_sub).Connected
  tree_card : T_sub.card + 1 = Nat.card Q.Vertex + Nat.card Q.Edge
  tree_triv : ∀ q ∈ T_sub, hEdge q = 1
  card_V : Nat.card M.Vertex = d * Nat.card Q.Vertex
  card_E : Nat.card M.Edge = d * Nat.card Q.Edge

private lemma subdividedSubgraph_univ_connected {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    (Q : OrientedCubicMap DQ) : (subdividedSubgraph Q Finset.univ).Connected := by
  let G := subdividedSubgraph Q Finset.univ
  have hadj : ∀ q : DQ, G.Adj (Sum.inl (Q.vertexOf q)) (Sum.inr (Q.edgeOf q)) :=
    fun q => ⟨q, Finset.mem_univ q, Or.inl ⟨rfl, rfl⟩⟩
  have hrev_reach : ∀ q : DQ, G.Reachable (Sum.inl (Q.vertexOf q)) (Sum.inl (Q.vertexOf (Q.rev q))) := by
    intro q
    have h1 : G.Reachable (Sum.inl (Q.vertexOf q)) (Sum.inr (Q.edgeOf q)) := (hadj q).reachable
    have h2 : G.Reachable (Sum.inl (Q.vertexOf (Q.rev q))) (Sum.inr (Q.edgeOf q)) := by
      rw [← Q.edgeOf_rev q]; exact (hadj (Q.rev q)).reachable
    exact h1.trans h2.symm
  have hfn_reach : ∀ q : DQ, G.Reachable (Sum.inl (Q.vertexOf q)) (Sum.inl (Q.vertexOf (Q.faceNext q))) := by
    intro q
    rw [Q.vertexOf_faceNext_eq_vertexOf_rev]
    exact hrev_reach q
  have hgen : ∀ g ∈ Subgroup.closure ({Q.rev, Q.faceNext} : Set (Equiv.Perm DQ)),
      ∀ q : DQ, G.Reachable (Sum.inl (Q.vertexOf q)) (Sum.inl (Q.vertexOf (g q))) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem a ha =>
      rcases ha with rfl | rfl
      · exact hrev_reach
      · exact hfn_reach
    | one => intro q; exact SimpleGraph.Reachable.refl _
    | mul a b _ _ iha ihb => intro q; exact (ihb q).trans (iha (b q))
    | inv a _ iha =>
      intro q
      have h := iha (a⁻¹ q)
      simpa using h.symm
  have hvv : ∀ v₁ v₂ : Q.Vertex, G.Reachable (Sum.inl v₁) (Sum.inl v₂) := by
    intro v₁ v₂
    refine Quotient.inductionOn₂ v₁ v₂ fun q₁ q₂ => ?_
    rcases Q.connected q₁ q₂ with ⟨g, hg, rfl⟩
    exact hgen g hg q₁
  have hpre : G.Preconnected := by
    intro u v
    cases u with
    | inl v₁ =>
      cases v with
      | inl v₂ => exact hvv v₁ v₂
      | inr e₂ =>
        refine Quotient.inductionOn e₂ fun q₂ => ?_
        exact (hvv v₁ (Q.vertexOf q₂)).trans (hadj q₂).reachable
    | inr e₁ =>
      refine Quotient.inductionOn e₁ fun q₁ => ?_
      have h1 : G.Reachable (Sum.inr (Q.edgeOf q₁)) (Sum.inl (Q.vertexOf q₁)) := (hadj q₁).reachable.symm
      cases v with
      | inl v₂ => exact h1.trans (hvv (Q.vertexOf q₁) v₂)
      | inr e₂ =>
        refine Quotient.inductionOn e₂ fun q₂ => ?_
        exact h1.trans ((hvv (Q.vertexOf q₁) (Q.vertexOf q₂)).trans (hadj q₂).reachable)
  have hne : Nonempty (Q.Vertex ⊕ Q.Edge) := ⟨Sum.inl Q.nonempty_vertex.some⟩
  exact ⟨hpre⟩

private lemma walk_exists_cut_edge {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {u v : V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a b : V, a ∈ S ∧ b ∉ S ∧ G.Adj a b := by
  induction p with
  | nil => exact absurd hu hv
  | @cons x y z hxy rest ih =>
    by_cases hy : y ∈ S
    · exact ih hy hv
    · exact ⟨x, y, hu, hy, hxy⟩

private lemma subdividedSubgraph_reachable_mono {DQ : Type} [Fintype DQ] [DecidableEq DQ]
    {Q : OrientedCubicMap DQ} {T₁ T₂ : Finset DQ} (hsub : T₁ ⊆ T₂)
    {u v : Q.Vertex ⊕ Q.Edge} (hr : (subdividedSubgraph Q T₁).Reachable u v) :
    (subdividedSubgraph Q T₂).Reachable u v := by
  rcases hr with ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    rcases hab with ⟨q, hq, h⟩
    exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ⟨q, hsub hq, h⟩) ih

/-- Existence of spanning-tree sheet transport coordinates for every degree-`d` covering map
`π : M → Q`. -/
theorem exists_covering_transport {D DQ : Type} [Fintype D] [DecidableEq D]
    [Fintype DQ] [DecidableEq DQ]
    (M : OrientedCubicMap D) (Q : OrientedCubicMap DQ) (π : D → DQ) (d : ℕ)
    (hcov : IsMapCovering M Q π d) :
    Nonempty (CoveringTransportData M Q π d) := by
  let B := Q.Vertex ⊕ Q.Edge
  let BM := M.Vertex ⊕ M.Edge
  let projB : BM → B := Sum.map hcov.projV hcov.projE
  let Fiber (b : B) := { u : BM // projB u = b }
  -- Canonical fiber transport along a dart `q` between `Sum.inl (Q.vertexOf q)` and `Sum.inr (Q.edgeOf q)`.
  let hfiberV_equiv : ∀ v : Q.Vertex, Fiber (Sum.inl v) ≃ { V : M.Vertex // hcov.projV V = v } := fun v =>
    { toFun := fun u => match hu : u.1 with
        | Sum.inl V => ⟨V, by have h := u.2; simp [projB, hu] at h; exact Sum.inl.inj h⟩
        | Sum.inr E => False.elim (by have h := u.2; simp [projB, hu] at h)
      invFun := fun V => ⟨Sum.inl V.1, by simp [projB, V.2]⟩
      left_inv := fun ⟨u, hu⟩ => by cases u with
        | inl V => rfl
        | inr E => simp [projB] at hu
      right_inv := fun ⟨V, _⟩ => rfl }
  let hfiberE_equiv : ∀ e : Q.Edge, Fiber (Sum.inr e) ≃ { E : M.Edge // hcov.projE E = e } := fun e =>
    { toFun := fun u => match hu : u.1 with
        | Sum.inl V => False.elim (by have h := u.2; simp [projB, hu] at h)
        | Sum.inr E => ⟨E, by have h := u.2; simp [projB, hu] at h; exact Sum.inr.inj h⟩
      invFun := fun E => ⟨Sum.inr E.1, by simp [projB, E.2]⟩
      left_inv := fun ⟨u, hu⟩ => by cases u with
        | inl V => simp [projB] at hu
        | inr E => rfl
      right_inv := fun ⟨E, _⟩ => rfl }
  let edgeTrans (q : DQ) : Fiber (Sum.inl (Q.vertexOf q)) ≃ Fiber (Sum.inr (Q.edgeOf q)) :=
    ((hfiberV_equiv (Q.vertexOf q)).trans (hcov.fiberDartToVertex q).symm).trans
      ((hcov.fiberDartToEdge q).trans (hfiberE_equiv (Q.edgeOf q)).symm)
  have hedgeTrans_apply : ∀ (q : DQ) (x : D) (hx : π x = q),
      edgeTrans q ⟨Sum.inl (M.vertexOf x), by change Sum.inl (Q.vertexOf (π x)) = _; rw [hx]⟩ =
        ⟨Sum.inr (M.edgeOf x), by change Sum.inr (Q.edgeOf (π x)) = _; rw [hx]⟩ := by
    intro q x hx
    have h1 : (hcov.fiberDartToVertex q) ⟨x, hx⟩ =
        ⟨M.vertexOf x, by change Q.vertexOf (π x) = _; rw [hx]⟩ :=
      Equiv.ofBijective_apply _ _ _
    have h2 : (hcov.fiberDartToVertex q).symm ⟨M.vertexOf x, by change Q.vertexOf (π x) = _; rw [hx]⟩ =
        ⟨x, hx⟩ := by rw [← h1, Equiv.symm_apply_apply]
    have h3 : (hcov.fiberDartToEdge q) ⟨x, hx⟩ =
        ⟨M.edgeOf x, by change Q.edgeOf (π x) = _; rw [hx]⟩ :=
      Equiv.ofBijective_apply _ _ _
    have hv : (hfiberV_equiv (Q.vertexOf q))
        ⟨Sum.inl (M.vertexOf x), by change Sum.inl (Q.vertexOf (π x)) = _; rw [hx]⟩ =
        ⟨M.vertexOf x, by change Q.vertexOf (π x) = _; rw [hx]⟩ := rfl
    change (hfiberE_equiv (Q.edgeOf q)).symm
        ((hcov.fiberDartToEdge q) ((hcov.fiberDartToVertex q).symm
          ((hfiberV_equiv (Q.vertexOf q)) ⟨Sum.inl (M.vertexOf x), _⟩))) = _
    rw [hv, h2, h3]; rfl
  -- Prim's invariant on `(S, T, lbl)`.
  let State (S : Finset B) : Prop :=
    ∃ (T : Finset DQ) (lbl : (b : B) → b ∈ S → Fiber b ≃ Fin d),
      T.card + 1 = S.card ∧
      (∀ q ∈ T, Sum.inl (Q.vertexOf q) ∈ S ∧ Sum.inr (Q.edgeOf q) ∈ S) ∧
      (∀ u ∈ S, ∀ v ∈ S, (subdividedSubgraph Q T).Reachable u v) ∧
      (∀ q ∈ T, ∀ (hv : Sum.inl (Q.vertexOf q) ∈ S) (he : Sum.inr (Q.edgeOf q) ∈ S)
        (x : D) (hx : π x = q),
        lbl (Sum.inr (Q.edgeOf q)) he ⟨Sum.inr (M.edgeOf x), by change Sum.inr (Q.edgeOf (π x)) = _; rw [hx]⟩ =
        lbl (Sum.inl (Q.vertexOf q)) hv ⟨Sum.inl (M.vertexOf x), by change Sum.inl (Q.vertexOf (π x)) = _; rw [hx]⟩)
  have hgrow : ∀ (n : ℕ) (S : Finset B), S.Nonempty → (Finset.univ \ S).card ≤ n → State S →
      State Finset.univ := by
    intro n
    induction n with
    | zero =>
      intro S _ hle hSt
      have hemp : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp (by omega)
      have heq : S = Finset.univ := by
        ext b
        simp only [Finset.mem_univ, iff_true]
        by_contra hb
        have : b ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩
        rw [hemp] at this; exact Finset.notMem_empty b this
      rwa [heq] at hSt
    | succ n ih =>
      intro S hSne hle hSt
      by_cases hall : S = Finset.univ
      · rwa [hall] at hSt
      · have hex_out : ∃ v : B, v ∉ S := by
          by_contra h; push Not at h
          exact hall (Finset.eq_univ_of_forall h)
        rcases hSne with ⟨u₀, hu₀⟩
        rcases hex_out with ⟨v₀, hv₀⟩
        rcases (subdividedSubgraph_univ_connected Q).preconnected u₀ v₀ with ⟨w⟩
        rcases walk_exists_cut_edge w hu₀ hv₀ with ⟨a, b, haS, hbS, hab⟩
        rcases hab with ⟨q, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · -- `a = Sum.inl (Q.vertexOf q) ∈ S`, `b = Sum.inr (Q.edgeOf q) ∉ S`
          rcases hSt with ⟨T, lbl, hcard, hends, hreach, htriv⟩
          have hqT : q ∉ T := fun hq => hbS (hends q hq).2
          let S' := insert (Sum.inr (Q.edgeOf q)) S
          let T' := insert q T
          let lbl' : (x : B) → x ∈ S' → Fiber x ≃ Fin d := fun x hx =>
            if hxS : x ∈ S then lbl x hxS
            else
              have hxe : x = Sum.inr (Q.edgeOf q) := by
                rcases Finset.mem_insert.mp hx with h | h
                · exact h
                · exact absurd h hxS
              hxe ▸ ((edgeTrans q).symm.trans (lbl (Sum.inl (Q.vertexOf q)) haS))
          have hSt' : State S' := by
            refine ⟨T', lbl', ?_, ?_, ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hqT, Finset.card_insert_of_notMem hbS]; omega
            · intro q' hq'
              rcases Finset.mem_insert.mp hq' with rfl | hq'
              · exact ⟨Finset.mem_insert_of_mem haS, Finset.mem_insert_self _ _⟩
              · exact ⟨Finset.mem_insert_of_mem (hends q' hq').1, Finset.mem_insert_of_mem (hends q' hq').2⟩
            · have hsub : T ⊆ T' := Finset.subset_insert q T
              have hstep : (subdividedSubgraph Q T').Reachable
                  (Sum.inl (Q.vertexOf q)) (Sum.inr (Q.edgeOf q)) :=
                SimpleGraph.Adj.reachable ⟨q, Finset.mem_insert_self q T, Or.inl ⟨rfl, rfl⟩⟩
              intro x hx y hy
              rcases Finset.mem_insert.mp hx with rfl | hxS <;>
                rcases Finset.mem_insert.mp hy with rfl | hyS
              · exact SimpleGraph.Reachable.refl _
              · exact hstep.symm.trans (subdividedSubgraph_reachable_mono hsub (hreach _ haS _ hyS))
              · exact (subdividedSubgraph_reachable_mono hsub (hreach _ hxS _ haS)).trans hstep
              · exact subdividedSubgraph_reachable_mono hsub (hreach _ hxS _ hyS)
            · intro q' hq' hv' he' x hx
              rcases Finset.mem_insert.mp hq' with hqeq | hq'
              · subst hqeq
                simp only [lbl', haS, hbS, ↓reduceDIte]
                have h := hedgeTrans_apply q' x hx
                have hsym : (edgeTrans q').symm
                    ⟨Sum.inr (M.edgeOf x), by change Sum.inr (Q.edgeOf (π x)) = _; rw [hx]⟩ =
                    ⟨Sum.inl (M.vertexOf x), by change Sum.inl (Q.vertexOf (π x)) = _; rw [hx]⟩ := by
                  rw [← h, Equiv.symm_apply_apply]
                simp only [Equiv.trans_apply, hsym]
              · have hvS : Sum.inl (Q.vertexOf q') ∈ S := (hends q' hq').1
                have heS : Sum.inr (Q.edgeOf q') ∈ S := (hends q' hq').2
                simp only [lbl', hvS, heS, ↓reduceDIte]
                exact htriv q' hq' hvS heS x hx
          have hdec : (Finset.univ \ S').card ≤ n := by
            have h1 : Finset.univ \ S' = (Finset.univ \ S).erase (Sum.inr (Q.edgeOf q)) := by
              ext x
              simp only [S', Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_erase, true_and, not_or]
            rw [h1, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbS⟩)]
            omega
          exact ih S' ⟨Sum.inr (Q.edgeOf q), Finset.mem_insert_self _ _⟩ hdec hSt'
        · -- `a = Sum.inr (Q.edgeOf q) ∈ S`, `b = Sum.inl (Q.vertexOf q) ∉ S`
          rcases hSt with ⟨T, lbl, hcard, hends, hreach, htriv⟩
          have hqT : q ∉ T := fun hq => hbS (hends q hq).1
          let S' := insert (Sum.inl (Q.vertexOf q)) S
          let T' := insert q T
          let lbl' : (x : B) → x ∈ S' → Fiber x ≃ Fin d := fun x hx =>
            if hxS : x ∈ S then lbl x hxS
            else
              have hxe : x = Sum.inl (Q.vertexOf q) := by
                rcases Finset.mem_insert.mp hx with h | h
                · exact h
                · exact absurd h hxS
              hxe ▸ ((edgeTrans q).trans (lbl (Sum.inr (Q.edgeOf q)) haS))
          have hSt' : State S' := by
            refine ⟨T', lbl', ?_, ?_, ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hqT, Finset.card_insert_of_notMem hbS]; omega
            · intro q' hq'
              rcases Finset.mem_insert.mp hq' with rfl | hq'
              · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem haS⟩
              · exact ⟨Finset.mem_insert_of_mem (hends q' hq').1, Finset.mem_insert_of_mem (hends q' hq').2⟩
            · have hsub : T ⊆ T' := Finset.subset_insert q T
              have hstep : (subdividedSubgraph Q T').Reachable
                  (Sum.inr (Q.edgeOf q)) (Sum.inl (Q.vertexOf q)) :=
                SimpleGraph.Adj.reachable ⟨q, Finset.mem_insert_self q T, Or.inr ⟨rfl, rfl⟩⟩
              intro x hx y hy
              rcases Finset.mem_insert.mp hx with rfl | hxS <;>
                rcases Finset.mem_insert.mp hy with rfl | hyS
              · exact SimpleGraph.Reachable.refl _
              · exact hstep.symm.trans (subdividedSubgraph_reachable_mono hsub (hreach _ haS _ hyS))
              · exact (subdividedSubgraph_reachable_mono hsub (hreach _ hxS _ haS)).trans hstep
              · exact subdividedSubgraph_reachable_mono hsub (hreach _ hxS _ hyS)
            · intro q' hq' hv' he' x hx
              rcases Finset.mem_insert.mp hq' with hqeq | hq'
              · subst hqeq
                simp only [lbl', haS, hbS, ↓reduceDIte, Equiv.trans_apply]
                have h := hedgeTrans_apply q' x hx
                rw [h]
              · have hvS : Sum.inl (Q.vertexOf q') ∈ S := (hends q' hq').1
                have heS : Sum.inr (Q.edgeOf q') ∈ S := (hends q' hq').2
                simp only [lbl', hvS, heS, ↓reduceDIte]
                exact htriv q' hq' hvS heS x hx
          have hdec : (Finset.univ \ S').card ≤ n := by
            have h1 : Finset.univ \ S' = (Finset.univ \ S).erase (Sum.inl (Q.vertexOf q)) := by
              ext x
              simp only [S', Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_erase, true_and, not_or]
            rw [h1, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbS⟩)]
            omega
          exact ih S' ⟨Sum.inl (Q.vertexOf q), Finset.mem_insert_self _ _⟩ hdec hSt'
  -- Base case for Prim's algorithm
  rcases Q.nonempty with ⟨q₀⟩
  let r₀ : B := Sum.inl (Q.vertexOf q₀)
  have hr₀_card : Fintype.card (Fiber r₀) = Fintype.card (Fin d) := by
    rw [Fintype.card_fin]
    have h1 := Fintype.card_congr ((hfiberV_equiv (Q.vertexOf q₀)).trans (hcov.fiberDartToVertex q₀).symm)
    rw [h1, Fintype.card_subtype]
    exact hcov.2.2.2.1 q₀
  have hbase : State {r₀} := by
    refine ⟨∅, fun b hb => (Finset.mem_singleton.mp hb) ▸ Fintype.equivOfCardEq hr₀_card,
      by simp, fun _ h => by simp at h, ?_, fun _ h => by simp at h⟩
    intro u hu v hv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
  have hfull : State Finset.univ :=
    hgrow (Fintype.card B) {r₀} ⟨r₀, Finset.mem_singleton_self r₀⟩
      (by rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.sdiff_subset)) hbase
  rcases hfull with ⟨T_sub, lbl, hTcard, _, hTreach, hTtriv⟩
  -- Define sheet projections `sV` and `sE`
  let sV : M.Vertex → Fin d := fun V =>
    lbl (Sum.inl (hcov.projV V)) (Finset.mem_univ _) ⟨Sum.inl V, rfl⟩
  let sE : M.Edge → Fin d := fun E =>
    lbl (Sum.inr (hcov.projE E)) (Finset.mem_univ _) ⟨Sum.inr E, rfl⟩
  -- Define canonical local labels `zC : DQ → ZMod 3` and `zS : DQ → ZMod 2`
  let zC : DQ → ZMod 3 := fun q =>
    if q = Quotient.out (Q.vertexOf q) then 0
    else if q = Q.rot (Quotient.out (Q.vertexOf q)) then 1
    else 2
  have hzC_val : ∀ v : Q.Vertex,
      let r := Quotient.out v
      zC r = 0 ∧ zC (Q.rot r) = 1 ∧ zC (Q.rot (Q.rot r)) = 2 := by
    intro v
    set r := Quotient.out v with hr_def
    have hv0 : Q.vertexOf r = v := Quotient.out_eq v
    have hv1 : Q.vertexOf (Q.rot r) = v := by rw [Q.vertexOf_rot, hv0]
    have hv2 : Q.vertexOf (Q.rot (Q.rot r)) = v := by rw [Q.vertexOf_rot, hv1]
    have h1 : Q.rot r ≠ r := Q.rot_ne r
    have h2 : Q.rot (Q.rot r) ≠ r := Q.rot_sq_ne r
    have h3 : Q.rot (Q.rot r) ≠ Q.rot r := (Q.rot_ne_rot_sq r).symm
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [zC]; rw [hv0, ← hr_def]; simp
    · dsimp only [zC]; rw [hv1, ← hr_def]; simp only [h1, ↓reduceIte]
    · dsimp only [zC]; rw [hv2, ← hr_def]; simp only [h2, h3, ↓reduceIte]
  have hzC_rot : ∀ q : DQ, zC (Q.rot q) = zC q + 1 := by
    intro q
    set v := Q.vertexOf q
    set r := Quotient.out v
    have hvals := hzC_val v
    have hrel : Q.vertexOf r = Q.vertexOf q := Quotient.out_eq v
    rw [Q.vertexOf_eq_iff] at hrel
    rcases hrel with hq | hq | hq
    · rw [hq, hvals.1, hvals.2.1]; decide
    · rw [hq, hvals.2.1, hvals.2.2]; decide
    · rw [hq, Q.rot_apply_rot_apply_rot, hvals.1, hvals.2.2]; decide
  have hzC_inj : ∀ q₁ q₂ : DQ, Q.vertexOf q₁ = Q.vertexOf q₂ → zC q₁ = zC q₂ → q₁ = q₂ := by
    intro q₁ q₂ hv hz
    set v := Q.vertexOf q₁
    set r := Quotient.out v
    have hvals := hzC_val v
    have h1 : Q.vertexOf r = Q.vertexOf q₁ := Quotient.out_eq v
    have h2 : Q.vertexOf r = Q.vertexOf q₂ := h1.trans hv
    rw [Q.vertexOf_eq_iff] at h1 h2
    have h01 : (0 : ZMod 3) ≠ 1 := by decide
    have h02 : (0 : ZMod 3) ≠ 2 := by decide
    have h12 : (1 : ZMod 3) ≠ 2 := by decide
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    · rw [h1, h2]
    · rw [h1, h2, hvals.1, hvals.2.1] at hz; exact absurd hz h01
    · rw [h1, h2, hvals.1, hvals.2.2] at hz; exact absurd hz h02
    · rw [h1, h2, hvals.1, hvals.2.1] at hz; exact absurd hz.symm h01
    · rw [h1, h2]
    · rw [h1, h2, hvals.2.1, hvals.2.2] at hz; exact absurd hz h12
    · rw [h1, h2, hvals.1, hvals.2.2] at hz; exact absurd hz.symm h02
    · rw [h1, h2, hvals.2.1, hvals.2.2] at hz; exact absurd hz.symm h12
    · rw [h1, h2]
  let zS : DQ → ZMod 2 := fun q =>
    if q = Quotient.out (Q.edgeOf q) then 0 else 1
  have hzS_val : ∀ e : Q.Edge,
      let r := Quotient.out e
      zS r = 0 ∧ zS (Q.rev r) = 1 := by
    intro e
    set r := Quotient.out e with hr_def
    have he0 : Q.edgeOf r = e := Quotient.out_eq e
    have he1 : Q.edgeOf (Q.rev r) = e := by rw [Q.edgeOf_rev, he0]
    refine ⟨?_, ?_⟩
    · dsimp only [zS]; rw [he0, ← hr_def]; simp
    · dsimp only [zS]; rw [he1, ← hr_def]; simp only [Q.rev_ne r, ↓reduceIte]
  have hzS_rev : ∀ q : DQ, zS (Q.rev q) = zS q + 1 := by
    intro q
    set e := Q.edgeOf q
    set r := Quotient.out e
    have hvals := hzS_val e
    have hrel : Q.edgeOf r = Q.edgeOf q := Quotient.out_eq e
    rw [Q.edgeOf_eq_iff] at hrel
    rcases hrel with hq | hq
    · rw [hq, hvals.1, hvals.2]; decide
    · rw [hq, Q.rev_apply_rev, hvals.1, hvals.2]; decide
  have hzS_inj : ∀ q₁ q₂ : DQ, Q.edgeOf q₁ = Q.edgeOf q₂ → zS q₁ = zS q₂ → q₁ = q₂ := by
    intro q₁ q₂ he hz
    set e := Q.edgeOf q₁
    set r := Quotient.out e
    have hvals := hzS_val e
    have h1 : Q.edgeOf r = Q.edgeOf q₁ := Quotient.out_eq e
    have h2 : Q.edgeOf r = Q.edgeOf q₂ := h1.trans he
    rw [Q.edgeOf_eq_iff] at h1 h2
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2]
    · rw [h1, h2, hvals.1, hvals.2] at hz; exact absurd hz h01
    · rw [h1, h2, hvals.1, hvals.2] at hz; exact absurd hz.symm h01
    · rw [h1, h2]
  -- Build `eC` and `eS`
  have hsV_inj : ∀ {V₁ V₂ : M.Vertex}, hcov.projV V₁ = hcov.projV V₂ → sV V₁ = sV V₂ → V₁ = V₂ := by
    intro V₁ V₂ hpv hs
    have hgen : ∀ (v₁ v₂ : Q.Vertex), v₁ = v₂ →
        ∀ (h1 : hcov.projV V₁ = v₁) (h2 : hcov.projV V₂ = v₂),
        lbl (Sum.inl v₁) (Finset.mem_univ _) ⟨Sum.inl V₁, by simp [projB, h1]⟩ =
        lbl (Sum.inl v₂) (Finset.mem_univ _) ⟨Sum.inl V₂, by simp [projB, h2]⟩ → V₁ = V₂ := by
      rintro v₁ _ rfl h1 h2 heq
      exact Sum.inl.inj (congrArg Subtype.val ((lbl (Sum.inl v₁) (Finset.mem_univ _)).injective heq))
    exact hgen (hcov.projV V₁) (hcov.projV V₂) hpv rfl rfl hs
  have hsE_inj : ∀ {E₁ E₂ : M.Edge}, hcov.projE E₁ = hcov.projE E₂ → sE E₁ = sE E₂ → E₁ = E₂ := by
    intro E₁ E₂ hpe hs
    have hgen : ∀ (e₁ e₂ : Q.Edge), e₁ = e₂ →
        ∀ (h1 : hcov.projE E₁ = e₁) (h2 : hcov.projE E₂ = e₂),
        lbl (Sum.inr e₁) (Finset.mem_univ _) ⟨Sum.inr E₁, by simp [projB, h1]⟩ =
        lbl (Sum.inr e₂) (Finset.mem_univ _) ⟨Sum.inr E₂, by simp [projB, h2]⟩ → E₁ = E₂ := by
      rintro e₁ _ rfl h1 h2 heq
      exact Sum.inr.inj (congrArg Subtype.val ((lbl (Sum.inr e₁) (Finset.mem_univ _)).injective heq))
    exact hgen (hcov.projE E₁) (hcov.projE E₂) hpe rfl rfl hs
  let fC : D → Q.Vertex × Fin d × ZMod 3 := fun x =>
    (Q.vertexOf (π x), sV (M.vertexOf x), zC (π x))
  have hfC_inj : Function.Injective fC := by
    intro x₁ x₂ h
    have h1 : Q.vertexOf (π x₁) = Q.vertexOf (π x₂) := congrArg Prod.fst h
    have h2 : sV (M.vertexOf x₁) = sV (M.vertexOf x₂) := congrArg (fun t => t.2.1) h
    have h3 : zC (π x₁) = zC (π x₂) := congrArg (fun t => t.2.2) h
    have hπ : π x₁ = π x₂ := hzC_inj (π x₁) (π x₂) h1 h3
    have hVeq : M.vertexOf x₁ = M.vertexOf x₂ := hsV_inj h1 h2
    have hbij := (hcov.fiberDartToVertex (π x₁)).injective
    have heq : (⟨x₁, rfl⟩ : { x : D // π x = π x₁ }) = ⟨x₂, hπ.symm⟩ :=
      hbij (Subtype.ext hVeq)
    exact congrArg Subtype.val heq
  have hcardC : Fintype.card D = Fintype.card (Q.Vertex × Fin d × ZMod 3) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    have hd := hcov.card_darts
    have hq := Q.card_darts_eq_three_mul_vertex
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hd hq
    rw [hd, hq]; ring
  let eC : D ≃ Q.Vertex × Fin d × ZMod 3 :=
    Equiv.ofBijective fC ((Fintype.bijective_iff_injective_and_card fC).mpr ⟨hfC_inj, hcardC⟩)
  let fS : D → Q.Edge × Fin d × ZMod 2 := fun x =>
    (Q.edgeOf (π x), sE (M.edgeOf x), zS (π x))
  have hfS_inj : Function.Injective fS := by
    intro x₁ x₂ h
    have h1 : Q.edgeOf (π x₁) = Q.edgeOf (π x₂) := congrArg Prod.fst h
    have h2 : sE (M.edgeOf x₁) = sE (M.edgeOf x₂) := congrArg (fun t => t.2.1) h
    have h3 : zS (π x₁) = zS (π x₂) := congrArg (fun t => t.2.2) h
    have hπ : π x₁ = π x₂ := hzS_inj (π x₁) (π x₂) h1 h3
    have hEeq : M.edgeOf x₁ = M.edgeOf x₂ := hsE_inj h1 h2
    have hbij := (hcov.fiberDartToEdge (π x₁)).injective
    have heq : (⟨x₁, rfl⟩ : { x : D // π x = π x₁ }) = ⟨x₂, hπ.symm⟩ :=
      hbij (Subtype.ext hEeq)
    exact congrArg Subtype.val heq
  have hcardS : Fintype.card D = Fintype.card (Q.Edge × Fin d × ZMod 2) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    have hd := hcov.card_darts
    have hq := Q.card_darts_eq_two_mul_edge
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hd hq
    rw [hd, hq]; ring
  let eS : D ≃ Q.Edge × Fin d × ZMod 2 :=
    Equiv.ofBijective fS ((Fintype.bijective_iff_injective_and_card fS).mpr ⟨hfS_inj, hcardS⟩)
  -- Build `hEdge`
  let hEdge : DQ → Equiv.Perm (Fin d) := fun q =>
    ((lbl (Sum.inl (Q.vertexOf q)) (Finset.mem_univ _)).symm.trans (edgeTrans q)).trans
      (lbl (Sum.inr (Q.edgeOf q)) (Finset.mem_univ _))
  have hsheet_rel : ∀ x : D, (eS x).2.1 = hEdge (π x) (eC x).2.1 := by
    intro x
    change sE (M.edgeOf x) = hEdge (π x) (sV (M.vertexOf x))
    dsimp [hEdge, sV, sE]
    have h1 : (lbl (Sum.inl (Q.vertexOf (π x))) (Finset.mem_univ _)).symm
        (lbl (Sum.inl (Q.vertexOf (π x))) (Finset.mem_univ _) ⟨Sum.inl (M.vertexOf x), rfl⟩) =
        ⟨Sum.inl (M.vertexOf x), rfl⟩ := Equiv.symm_apply_apply _ _
    change lbl (Sum.inr (Q.edgeOf (π x))) (Finset.mem_univ _) ⟨Sum.inr (M.edgeOf x), rfl⟩ =
      lbl (Sum.inr (Q.edgeOf (π x))) (Finset.mem_univ _)
        (edgeTrans (π x)
          ((lbl (Sum.inl (Q.vertexOf (π x))) (Finset.mem_univ _)).symm
            (lbl (Sum.inl (Q.vertexOf (π x))) (Finset.mem_univ _) ⟨Sum.inl (M.vertexOf x), rfl⟩)))
    rw [h1, hedgeTrans_apply (π x) x rfl]
  have htree_triv : ∀ q ∈ T_sub, hEdge q = 1 := by
    intro q hq
    apply Equiv.Perm.ext
    intro u
    obtain ⟨a, ha⟩ := (lbl (Sum.inl (Q.vertexOf q)) (Finset.mem_univ _)).surjective u
    rw [← ha]
    obtain ⟨⟨x, hx⟩, hxa⟩ := (hcov.fiberDartToVertex q).surjective (hfiberV_equiv (Q.vertexOf q) a)
    have ha_eq : a = ⟨Sum.inl (M.vertexOf x), by change Sum.inl (Q.vertexOf (π x)) = _; rw [hx]⟩ := by
      apply (hfiberV_equiv (Q.vertexOf q)).injective
      rw [← hxa]
      exact Equiv.ofBijective_apply _ _ _
    subst ha_eq
    subst hx
    have htr := hTtriv (π x) hq (Finset.mem_univ _) (Finset.mem_univ _) x rfl
    have hstep : hEdge (π x) (eC x).2.1 = (eS x).2.1 := (hsheet_rel x).symm
    change hEdge (π x) (sV (M.vertexOf x)) = sE (M.edgeOf x) at hstep
    exact hstep.trans htr
  have htree_conn : (subdividedSubgraph Q T_sub).Connected := by
    have : Nonempty B := ⟨r₀⟩
    exact ⟨fun u v => hTreach u (Finset.mem_univ u) v (Finset.mem_univ v)⟩
  have htree_card : T_sub.card + 1 = Nat.card Q.Vertex + Nat.card Q.Edge := by
    rw [hTcard, Finset.card_univ, Fintype.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcompat : IsCompatibleCoords M Q π d eC eS := by
    refine ⟨fun _ => rfl, ?_, ?_, fun _ => rfl, ?_, ?_⟩
    · intro x
      refine ⟨?_, ?_, ?_⟩
      · change Q.vertexOf (π (M.rot x)) = Q.vertexOf (π x)
        rw [hcov.rot, Q.vertexOf_rot]
      · change sV (M.vertexOf (M.rot x)) = sV (M.vertexOf x)
        rw [M.vertexOf_rot]
      · change zC (π (M.rot x)) = zC (π x) + 1
        rw [hcov.rot, hzC_rot]
    · intro x₁ x₂ hπ
      change zC (π x₁) = zC (π x₂)
      rw [hπ]
    · intro x
      refine ⟨?_, ?_, ?_⟩
      · change Q.edgeOf (π (M.rev x)) = Q.edgeOf (π x)
        rw [hcov.2.1, Q.edgeOf_rev]
      · change sE (M.edgeOf (M.rev x)) = sE (M.edgeOf x)
        rw [M.edgeOf_rev]
      · change zS (π (M.rev x)) = zS (π x) + 1
        rw [hcov.2.1, hzS_rev]
    · intro x₁ x₂ hπ
      change zS (π x₁) = zS (π x₂)
      rw [hπ]
  exact ⟨{
    hcov := hcov
    T_sub := T_sub
    eC := eC
    eS := eS
    hEdge := hEdge
    compat := hcompat
    sheet_rel := hsheet_rel
    tree_conn := htree_conn
    tree_card := htree_card
    tree_triv := htree_triv
    card_V := hcov.card_vertex
    card_E := hcov.card_edge
  }⟩

/-! ## Section 3: Coordinate Action, Cocycle Laws, Necessity, and Kernel Homomorphisms -/

namespace CoveringTransportData

variable {D DQ : Type} [Fintype D] [DecidableEq D] [Fintype DQ] [DecidableEq DQ]
variable {M : OrientedCubicMap D} {Q : OrientedCubicMap DQ} {π : D → DQ} {d : ℕ}
variable (td : CoveringTransportData M Q π d)

/-- Monodromy group `G = ⟨hEdge q : q ∈ DQ⟩ ≤ Perm(Fin d)`. -/
abbrev G : Subgroup (Equiv.Perm (Fin d)) := Subgroup.closure (Set.range td.hEdge)

/-- Common corner label `zC(q) ∈ ZMod 3` of every lift of a base dart `q`. -/
noncomputable def zC (q : DQ) : ZMod 3 :=
  (td.eC (td.hcov.surjective q).choose).2.2

/-- Common side label `zS(q) ∈ ZMod 2` of every lift of a base dart `q`. -/
noncomputable def zS (q : DQ) : ZMod 2 :=
  (td.eS (td.hcov.surjective q).choose).2.2

lemma eC_snd_snd (x : D) : (td.eC x).2.2 = td.zC (π x) :=
  td.compat.2.2.1 x (td.hcov.surjective (π x)).choose
    ((td.hcov.surjective (π x)).choose_spec.symm)

lemma eS_snd_snd (x : D) : (td.eS x).2.2 = td.zS (π x) :=
  td.compat.2.2.2.2.2 x (td.hcov.surjective (π x)).choose
    ((td.hcov.surjective (π x)).choose_spec.symm)

lemma zC_rot (q : DQ) : td.zC (Q.rot q) = td.zC q + 1 := by
  rcases td.hcov.surjective q with ⟨x, rfl⟩
  rw [← td.hcov.rot, ← td.eC_snd_snd, ← td.eC_snd_snd]
  exact (td.compat.2.1 x).2.2

lemma zC_rot_symm (q : DQ) : td.zC (Q.rot.symm q) = td.zC q - 1 := by
  have h := td.zC_rot (Q.rot.symm q)
  rw [Equiv.apply_symm_apply] at h
  calc td.zC (Q.rot.symm q) = (td.zC (Q.rot.symm q) + 1) - 1 := by ring
    _ = td.zC q - 1 := by rw [h]

lemma zC_faceNext (q : DQ) : td.zC (Q.faceNext q) = td.zC (Q.rev q) + 1 := by
  have h : Q.faceNext q = Q.rot (Q.rev q) := by rw [Q.faceNext_eq_rot_mul_rev]; rfl
  rw [h, td.zC_rot]

lemma zS_rev (q : DQ) : td.zS (Q.rev q) = td.zS q + 1 := by
  rcases td.hcov.surjective q with ⟨x, rfl⟩
  rw [← td.hcov.2.1, ← td.eS_snd_snd, ← td.eS_snd_snd]
  exact (td.compat.2.2.2.2.1 x).2.2

lemma eC_rot_symm (x : D) :
    (td.eC (M.rot.symm x)).1 = (td.eC x).1 ∧
    (td.eC (M.rot.symm x)).2.1 = (td.eC x).2.1 ∧
    (td.eC (M.rot.symm x)).2.2 = (td.eC x).2.2 - 1 := by
  have h := td.compat.2.1 (M.rot.symm x)
  rw [Equiv.apply_symm_apply] at h
  refine ⟨h.1.symm, h.2.1.symm, ?_⟩
  rw [h.2.2]; ring

/-- Half-edge sheet transport `(hEdge (rev q))⁻¹ * hEdge q ∈ G` along a vertex step `q`. -/
noncomputable def hStepV (q : DQ) : td.G :=
  ⟨(td.hEdge (Q.rev q))⁻¹ * td.hEdge q,
    Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨Q.rev q, rfl⟩))
      (Subgroup.subset_closure ⟨q, rfl⟩)⟩

/-- Half-edge sheet transport `hEdge (faceNext q) * (hEdge (rev q))⁻¹ ∈ G` along an edge step `q`. -/
noncomputable def hStepE (q : DQ) : td.G :=
  ⟨td.hEdge (Q.faceNext q) * (td.hEdge (Q.rev q))⁻¹,
    Subgroup.mul_mem _ (Subgroup.subset_closure ⟨Q.faceNext q, rfl⟩)
      (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨Q.rev q, rfl⟩))⟩

lemma eC_faceNext_sheet (x : D) :
    (td.eC (M.faceNext x)).2.1 = (td.hStepV (π x)).1 (td.eC x).2.1 := by
  have hfn : M.faceNext x = M.rot (M.rev x) := by rw [M.faceNext_eq_rot_mul_rev]; rfl
  rw [hfn, (td.compat.2.1 (M.rev x)).2.1]
  have h1 := td.sheet_rel x
  have h2 := td.sheet_rel (M.rev x)
  rw [td.hcov.2.1 x, (td.compat.2.2.2.2.1 x).2.1, h1] at h2
  change (td.eC (M.rev x)).2.1 = (td.hEdge (Q.rev (π x)))⁻¹ (td.hEdge (π x) (td.eC x).2.1)
  apply (td.hEdge (Q.rev (π x))).injective
  rw [perm_apply_inv, ← h2]

lemma eS_faceNext_sheet (x : D) :
    (td.eS (M.faceNext x)).2.1 = (td.hStepE (π x)).1 (td.eS x).2.1 := by
  have hfn : M.faceNext x = M.rot (M.rev x) := by rw [M.faceNext_eq_rot_mul_rev]; rfl
  have h1 := td.sheet_rel (M.faceNext x)
  rw [td.hcov.2.2.1 x, hfn, (td.compat.2.1 (M.rev x)).2.1] at h1
  have h2 := td.sheet_rel (M.rev x)
  rw [td.hcov.2.1 x, (td.compat.2.2.2.2.1 x).2.1] at h2
  have h3 : (td.eC (M.rev x)).2.1 = (td.hEdge (Q.rev (π x)))⁻¹ (td.eS x).2.1 := by
    apply (td.hEdge (Q.rev (π x))).injective
    rw [perm_apply_inv, ← h2]
  rw [hfn, h1, h3]; rfl

/-- Local vertex transport of a single face turn `F` at base vertex `i`. -/
noncomputable def faceTurnLocalV (F : M.Face) (i : Q.Vertex) :
    td.G × Multiplicative (ZMod 3) :=
  if h : ∃ q : DQ, Q.vertexOf q = i ∧ Q.faceOf q = td.hcov.faceEquiv F then
    (td.hStepV h.choose, Multiplicative.ofAdd (td.zC (Q.faceNext h.choose) - td.zC h.choose))
  else 1

/-- Local edge transport of a single face turn `F` at base edge `j`. -/
noncomputable def faceTurnLocalE (F : M.Face) (j : Q.Edge) :
    td.G × Multiplicative (ZMod 2) :=
  if h : ∃ q : DQ, Q.edgeOf q = j ∧ Q.faceOf q = td.hcov.faceEquiv F then
    (td.hStepE h.choose, Multiplicative.ofAdd (td.zS (Q.faceNext h.choose) - td.zS h.choose))
  else 1

lemma faceTurnLocalV_eq_of_dart (F : M.Face) {q : DQ} (hq : Q.faceOf q = td.hcov.faceEquiv F) :
    td.faceTurnLocalV F (Q.vertexOf q) =
      (td.hStepV q, Multiplicative.ofAdd (td.zC (Q.faceNext q) - td.zC q)) := by
  unfold faceTurnLocalV
  have hex : ∃ q' : DQ, Q.vertexOf q' = Q.vertexOf q ∧ Q.faceOf q' = td.hcov.faceEquiv F :=
    ⟨q, rfl, hq⟩
  simp only [hex, ↓reduceDIte]
  have huniq : hex.choose = q :=
    Q.distinct_vertex_face' hex.choose_spec.1 (hex.choose_spec.2.trans hq.symm)
  rw [huniq]

lemma faceTurnLocalV_eq_one_of_not_on_face (F : M.Face) {i : Q.Vertex}
    (h : ¬ ∃ q : DQ, Q.vertexOf q = i ∧ Q.faceOf q = td.hcov.faceEquiv F) :
    td.faceTurnLocalV F i = 1 := by
  unfold faceTurnLocalV
  simp only [h, ↓reduceDIte]

lemma faceTurnLocalE_eq_of_dart (F : M.Face) {q : DQ} (hq : Q.faceOf q = td.hcov.faceEquiv F) :
    td.faceTurnLocalE F (Q.edgeOf q) =
      (td.hStepE q, Multiplicative.ofAdd (td.zS (Q.faceNext q) - td.zS q)) := by
  unfold faceTurnLocalE
  have hex : ∃ q' : DQ, Q.edgeOf q' = Q.edgeOf q ∧ Q.faceOf q' = td.hcov.faceEquiv F :=
    ⟨q, rfl, hq⟩
  simp only [hex, ↓reduceDIte]
  have huniq : hex.choose = q := by
    have he := hex.choose_spec.1
    rw [Q.edgeOf_eq_iff] at he
    rcases he with h1 | h1
    · exact h1.symm
    · exfalso
      have hf : Q.faceOf (Q.rev hex.choose) = Q.faceOf hex.choose := by
        rw [← h1, hq, hex.choose_spec.2]
      exact Q.distinct_edge_face' hex.choose hf
  rw [huniq]

lemma faceTurnLocalE_eq_one_of_not_on_face (F : M.Face) {j : Q.Edge}
    (h : ¬ ∃ q : DQ, Q.edgeOf q = j ∧ Q.faceOf q = td.hcov.faceEquiv F) :
    td.faceTurnLocalE F j = 1 := by
  unfold faceTurnLocalE
  simp only [h, ↓reduceDIte]

lemma faceTurn_actionC (F : M.Face) (i : Q.Vertex) (u : Fin d) (z : ZMod 3) :
    td.eC (M.turnCorner F (td.eC.symm (i, u, z))) =
      (Q.turnVertex (td.hcov.faceEquiv F) i,
       (td.faceTurnLocalV F i).1.1 u,
       z + Multiplicative.toAdd (td.faceTurnLocalV F i).2) := by
  set x := td.eC.symm (i, u, z)
  have hx : td.eC x = (i, u, z) := Equiv.apply_symm_apply td.eC _
  have hi : Q.vertexOf (π x) = i := by rw [← td.compat.1 x, hx]
  have hu : (td.eC x).2.1 = u := by rw [hx]
  have hz : td.zC (π x) = z := by rw [← td.eC_snd_snd, hx]
  change td.eC (M.turnCornerFn F x) = _
  unfold OrientedCubicMap.turnCornerFn
  by_cases c0 : M.faceOf x = F
  · have hq : Q.faceOf (π x) = td.hcov.faceEquiv F := (td.hcov.faceOf_eq_iff x F).mp c0
    simp only [c0, ↓reduceIte]
    rw [← hi, td.faceTurnLocalV_eq_of_dart F hq, Q.turnVertex_apply_of_faceOf hq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [td.compat.1, td.hcov.2.2.1]
    · rw [td.eC_faceNext_sheet, hu]
    · rw [td.eC_snd_snd, td.hcov.2.2.1, toAdd_ofAdd, ← hz]; ring
  · by_cases c1 : M.faceOf (M.rot.symm x) = F
    · have hq : Q.faceOf (π (M.rot.symm x)) = td.hcov.faceEquiv F :=
        (td.hcov.faceOf_eq_iff _ F).mp c1
      have hi1 : Q.vertexOf (π (M.rot.symm x)) = i := by
        rw [td.hcov.rot_symm, Q.vertexOf_rot_symm, hi]
      simp only [c0, c1, ↓reduceIte]
      rw [← hi1, td.faceTurnLocalV_eq_of_dart F hq, Q.turnVertex_apply_of_faceOf hq]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [td.compat.1, td.hcov.rot, Q.vertexOf_rot, td.hcov.2.2.1]
      · rw [(td.compat.2.1 _).2.1, td.eC_faceNext_sheet, (td.eC_rot_symm x).2.1, hu]
      · rw [(td.compat.2.1 _).2.2, td.eC_snd_snd, td.hcov.2.2.1, toAdd_ofAdd,
          td.hcov.rot_symm, td.zC_rot_symm, ← hz]; ring
    · by_cases c2 : M.faceOf (M.rot x) = F
      · have hq : Q.faceOf (π (M.rot x)) = td.hcov.faceEquiv F :=
          (td.hcov.faceOf_eq_iff _ F).mp c2
        have hi2 : Q.vertexOf (π (M.rot x)) = i := by
          rw [td.hcov.rot, Q.vertexOf_rot, hi]
        simp only [c0, c1, c2, ↓reduceIte]
        rw [← hi2, td.faceTurnLocalV_eq_of_dart F hq, Q.turnVertex_apply_of_faceOf hq]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rw [td.compat.1, td.hcov.rot_symm, Q.vertexOf_rot_symm, td.hcov.2.2.1]
        · rw [(td.eC_rot_symm _).2.1, td.eC_faceNext_sheet, (td.compat.2.1 x).2.1, hu]
        · rw [(td.eC_rot_symm _).2.2, td.eC_snd_snd, td.hcov.2.2.1, toAdd_ofAdd,
            td.hcov.rot, td.zC_rot, ← hz]; ring
      · simp only [c0, c1, c2, ↓reduceIte]
        have hnone : ¬ ∃ q : DQ, Q.vertexOf q = i ∧ Q.faceOf q = td.hcov.faceEquiv F := by
          rintro ⟨q, hqv, hqf⟩
          rw [← hi, eq_comm, Q.vertexOf_eq_iff] at hqv
          rcases hqv with rfl | rfl | rfl
          · exact c0 ((td.hcov.faceOf_eq_iff x F).mpr hqf)
          · exact c2 ((td.hcov.faceOf_eq_iff (M.rot x) F).mpr (by rw [td.hcov.rot]; exact hqf))
          · exact c1 ((td.hcov.faceOf_eq_iff (M.rot.symm x) F).mpr
              (by rw [td.hcov.rot_symm, Q.rot_symm_eq_sq]; exact hqf))
        have hfix : Q.turnVertex (td.hcov.faceEquiv F) i = i := by
          rw [← hi]
          exact Q.turnVertex_apply_of_not_on_face
            (fun h => c0 ((td.hcov.faceOf_eq_iff x F).mpr h))
            (fun h => c1 ((td.hcov.faceOf_eq_iff (M.rot.symm x) F).mpr (by rw [td.hcov.rot_symm]; exact h)))
            (fun h => c2 ((td.hcov.faceOf_eq_iff (M.rot x) F).mpr (by rw [td.hcov.rot]; exact h)))
        rw [td.faceTurnLocalV_eq_one_of_not_on_face F hnone, hfix, hx]
        simp

lemma faceTurn_actionS (F : M.Face) (j : Q.Edge) (u : Fin d) (w : ZMod 2) :
    td.eS (M.turnSide F (td.eS.symm (j, u, w))) =
      (Q.turnEdge (td.hcov.faceEquiv F) j,
       (td.faceTurnLocalE F j).1.1 u,
       w + Multiplicative.toAdd (td.faceTurnLocalE F j).2) := by
  set x := td.eS.symm (j, u, w)
  have hx : td.eS x = (j, u, w) := Equiv.apply_symm_apply td.eS _
  have hj : Q.edgeOf (π x) = j := by rw [← td.compat.2.2.2.1 x, hx]
  have hu : (td.eS x).2.1 = u := by rw [hx]
  have hw : td.zS (π x) = w := by rw [← td.eS_snd_snd, hx]
  change td.eS (M.turnSideFn F x) = _
  unfold OrientedCubicMap.turnSideFn
  by_cases c0 : M.faceOf x = F
  · have hq : Q.faceOf (π x) = td.hcov.faceEquiv F := (td.hcov.faceOf_eq_iff x F).mp c0
    simp only [c0, ↓reduceIte]
    rw [← hj, td.faceTurnLocalE_eq_of_dart F hq, Q.turnEdge_apply_of_faceOf hq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [td.compat.2.2.2.1, td.hcov.2.2.1]
    · rw [td.eS_faceNext_sheet, hu]
    · rw [td.eS_snd_snd, td.hcov.2.2.1, toAdd_ofAdd, ← hw]; ring
  · by_cases c1 : M.faceOf (M.rev x) = F
    · have hq : Q.faceOf (π (M.rev x)) = td.hcov.faceEquiv F :=
        (td.hcov.faceOf_eq_iff _ F).mp c1
      have hj1 : Q.edgeOf (π (M.rev x)) = j := by rw [td.hcov.2.1, Q.edgeOf_rev, hj]
      simp only [c0, c1, ↓reduceIte]
      rw [← hj1, td.faceTurnLocalE_eq_of_dart F hq, Q.turnEdge_apply_of_faceOf hq]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [td.compat.2.2.2.1, td.hcov.2.1, Q.edgeOf_rev, td.hcov.2.2.1]
      · rw [(td.compat.2.2.2.2.1 _).2.1, td.eS_faceNext_sheet, (td.compat.2.2.2.2.1 x).2.1, hu]
      · rw [(td.compat.2.2.2.2.1 _).2.2, td.eS_snd_snd, td.hcov.2.2.1, toAdd_ofAdd,
          td.hcov.2.1, td.zS_rev, ← hw]
        have hneg : (-1 : ZMod 2) = 1 := by decide
        calc td.zS (Q.faceNext (Q.rev (π x))) + 1
            = td.zS (Q.faceNext (Q.rev (π x))) + (-1) := by rw [hneg]
          _ = td.zS (π x) + (td.zS (Q.faceNext (Q.rev (π x))) - (td.zS (π x) + 1)) := by ring
    · simp only [c0, c1, ↓reduceIte]
      have hnone : ¬ ∃ q : DQ, Q.edgeOf q = j ∧ Q.faceOf q = td.hcov.faceEquiv F := by
        rintro ⟨q, hqe, hqf⟩
        rw [← hj, eq_comm, Q.edgeOf_eq_iff] at hqe
        rcases hqe with rfl | rfl
        · exact c0 ((td.hcov.faceOf_eq_iff x F).mpr hqf)
        · exact c1 ((td.hcov.faceOf_eq_iff (M.rev x) F).mpr (by rw [td.hcov.2.1]; exact hqf))
      have hfix : Q.turnEdge (td.hcov.faceEquiv F) j = j := by
        rw [← hj]
        exact Q.turnEdge_apply_of_not_on_face
          (fun h => c0 ((td.hcov.faceOf_eq_iff x F).mpr h))
          (fun h => c1 ((td.hcov.faceOf_eq_iff (M.rev x) F).mpr (by rw [td.hcov.2.1]; exact h)))
      rw [td.faceTurnLocalE_eq_one_of_not_on_face F hnone, hfix, hx]
      simp

lemma faceTurnLocalV_sum_twist (F : M.Face) :
    ∑ i : Q.Vertex, Multiplicative.toAdd (td.faceTurnLocalV F i).2 = 0 := by
  let F' := td.hcov.faceEquiv F
  let S : Finset DQ := Finset.univ.filter fun q : DQ => Q.faceOf q = F'
  let V_F : Finset Q.Vertex := S.image Q.vertexOf
  have hzero : ∀ i ∈ (Finset.univ : Finset Q.Vertex), i ∉ V_F →
      Multiplicative.toAdd (td.faceTurnLocalV F i).2 = 0 := by
    intro i _ hi
    have hnone : ¬ ∃ q : DQ, Q.vertexOf q = i ∧ Q.faceOf q = F' := by
      rintro ⟨q, rfl, hqf⟩
      exact hi (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqf⟩, rfl⟩)
    rw [td.faceTurnLocalV_eq_one_of_not_on_face F hnone]; simp
  rw [← Finset.sum_subset (Finset.subset_univ V_F) hzero]
  have hinj : Set.InjOn Q.vertexOf (S : Set DQ) := by
    intro q₁ hq₁ q₂ hq₂ hv
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
    exact Q.distinct_vertex_face' hv (hq₁.trans hq₂.symm)
  rw [Finset.sum_image hinj]
  have hterm : ∀ q ∈ S,
      Multiplicative.toAdd (td.faceTurnLocalV F (Q.vertexOf q)).2 =
        td.zC (Q.faceNext q) - td.zC q := by
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [td.faceTurnLocalV_eq_of_dart F hq, toAdd_ofAdd]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hperm : ∑ q ∈ S, td.zC (Q.faceNext q) = ∑ q ∈ S, td.zC q := by
    refine Finset.sum_bij (fun q _ => Q.faceNext q) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro q hq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [Q.faceOf_faceNext', hq]
    · intro q₁ _ q₂ _ h; exact Q.faceNext.injective h
    · intro q hq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨Q.faceNext.symm q,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Q.faceOf_faceNext_symm', hq]⟩,
        Equiv.apply_symm_apply _ _⟩
  rw [hperm, sub_self]

lemma faceTurnLocalE_sum_flip (F : M.Face) :
    ∑ j : Q.Edge, Multiplicative.toAdd (td.faceTurnLocalE F j).2 = 0 := by
  let F' := td.hcov.faceEquiv F
  let S : Finset DQ := Finset.univ.filter fun q : DQ => Q.faceOf q = F'
  let E_F : Finset Q.Edge := S.image Q.edgeOf
  have hzero : ∀ j ∈ (Finset.univ : Finset Q.Edge), j ∉ E_F →
      Multiplicative.toAdd (td.faceTurnLocalE F j).2 = 0 := by
    intro j _ hj
    have hnone : ¬ ∃ q : DQ, Q.edgeOf q = j ∧ Q.faceOf q = F' := by
      rintro ⟨q, rfl, hqf⟩
      exact hj (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqf⟩, rfl⟩)
    rw [td.faceTurnLocalE_eq_one_of_not_on_face F hnone]; simp
  rw [← Finset.sum_subset (Finset.subset_univ E_F) hzero]
  have hinj : Set.InjOn Q.edgeOf (S : Set DQ) := by
    intro q₁ hq₁ q₂ hq₂ he
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
    rw [Q.edgeOf_eq_iff] at he
    rcases he with rfl | rfl
    · rfl
    · exact absurd (hq₂.trans hq₁.symm) (Q.distinct_edge_face' q₁)
  rw [Finset.sum_image hinj]
  have hterm : ∀ q ∈ S,
      Multiplicative.toAdd (td.faceTurnLocalE F (Q.edgeOf q)).2 =
        td.zS (Q.faceNext q) - td.zS q := by
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [td.faceTurnLocalE_eq_of_dart F hq, toAdd_ofAdd]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hperm : ∑ q ∈ S, td.zS (Q.faceNext q) = ∑ q ∈ S, td.zS q := by
    refine Finset.sum_bij (fun q _ => Q.faceNext q) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro q hq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [Q.faceOf_faceNext', hq]
    · intro q₁ _ q₂ _ h; exact Q.faceNext.injective h
    · intro q hq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨Q.faceNext.symm q,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Q.faceOf_faceNext_symm', hq]⟩,
        Equiv.apply_symm_apply _ _⟩
  rw [hperm, sub_self]

lemma faceTurnLocalV_prod_sheet (F : M.Face) :
    (∏ i : Q.Vertex, Abelianization.of (td.faceTurnLocalV F i).1) =
      ∏ q ∈ Finset.univ.filter (fun q : DQ => Q.faceOf q = td.hcov.faceEquiv F),
        Abelianization.of (td.hStepV q) := by
  let F' := td.hcov.faceEquiv F
  let S : Finset DQ := Finset.univ.filter fun q : DQ => Q.faceOf q = F'
  let V_F : Finset Q.Vertex := S.image Q.vertexOf
  have hone : ∀ i ∈ (Finset.univ : Finset Q.Vertex), i ∉ V_F →
      Abelianization.of (td.faceTurnLocalV F i).1 = 1 := by
    intro i _ hi
    have hnone : ¬ ∃ q : DQ, Q.vertexOf q = i ∧ Q.faceOf q = F' := by
      rintro ⟨q, rfl, hqf⟩
      exact hi (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqf⟩, rfl⟩)
    rw [td.faceTurnLocalV_eq_one_of_not_on_face F hnone]; simp
  rw [← Finset.prod_subset (Finset.subset_univ V_F) hone]
  have hinj : Set.InjOn Q.vertexOf (S : Set DQ) := by
    intro q₁ hq₁ q₂ hq₂ hv
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
    exact Q.distinct_vertex_face' hv (hq₁.trans hq₂.symm)
  rw [Finset.prod_image hinj]
  refine Finset.prod_congr rfl fun q hq => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  rw [td.faceTurnLocalV_eq_of_dart F hq]

lemma faceTurnLocalE_prod_sheet (F : M.Face) :
    (∏ j : Q.Edge, Abelianization.of (td.faceTurnLocalE F j).1) =
      ∏ q ∈ Finset.univ.filter (fun q : DQ => Q.faceOf q = td.hcov.faceEquiv F),
        Abelianization.of (td.hStepV q) := by
  let F' := td.hcov.faceEquiv F
  let S : Finset DQ := Finset.univ.filter fun q : DQ => Q.faceOf q = F'
  let E_F : Finset Q.Edge := S.image Q.edgeOf
  have hone : ∀ j ∈ (Finset.univ : Finset Q.Edge), j ∉ E_F →
      Abelianization.of (td.faceTurnLocalE F j).1 = 1 := by
    intro j _ hj
    have hnone : ¬ ∃ q : DQ, Q.edgeOf q = j ∧ Q.faceOf q = F' := by
      rintro ⟨q, rfl, hqf⟩
      exact hj (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqf⟩, rfl⟩)
    rw [td.faceTurnLocalE_eq_one_of_not_on_face F hnone]; simp
  rw [← Finset.prod_subset (Finset.subset_univ E_F) hone]
  have hinj : Set.InjOn Q.edgeOf (S : Set DQ) := by
    intro q₁ hq₁ q₂ hq₂ he
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
    rw [Q.edgeOf_eq_iff] at he
    rcases he with rfl | rfl
    · rfl
    · exact absurd (hq₂.trans hq₁.symm) (Q.distinct_edge_face' q₁)
  rw [Finset.prod_image hinj]
  have hterm : ∀ q ∈ S,
      Abelianization.of (td.faceTurnLocalE F (Q.edgeOf q)).1 =
        Abelianization.of (⟨td.hEdge (Q.faceNext q), Subgroup.subset_closure ⟨_, rfl⟩⟩ : td.G) *
        (Abelianization.of (⟨td.hEdge (Q.rev q), Subgroup.subset_closure ⟨_, rfl⟩⟩ : td.G))⁻¹ := by
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [td.faceTurnLocalE_eq_of_dart F hq, ← map_inv, ← map_mul]
    rfl
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  have hperm :
      (∏ q ∈ S, Abelianization.of (⟨td.hEdge (Q.faceNext q), Subgroup.subset_closure ⟨_, rfl⟩⟩ : td.G)) =
      (∏ q ∈ S, Abelianization.of (⟨td.hEdge q, Subgroup.subset_closure ⟨_, rfl⟩⟩ : td.G)) := by
    refine Finset.prod_bij (fun q _ => Q.faceNext q) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro q hq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [Q.faceOf_faceNext', hq]
    · intro q₁ _ q₂ _ h; exact Q.faceNext.injective h
    · intro q hq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨Q.faceNext.symm q,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Q.faceOf_faceNext_symm', hq]⟩,
        Equiv.apply_symm_apply _ _⟩
  rw [hperm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [mul_comm, ← map_inv, ← map_mul]
  rfl

lemma signMod2_turnVertex (F' : Q.Face) :
    signMod2 (Q.turnVertex F') = Multiplicative.ofAdd (((Q.faceLength F' - 1 : ℕ) : ZMod 2)) := by
  unfold signMod2
  rw [Q.sign_turnVertex F']
  congr 1
  rcases Nat.even_or_odd (Q.faceLength F' - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hpow : (-1 : ℤˣ) ^ (Q.faceLength F' - 1) = 1 := by
      rw [hk, ← two_mul, pow_mul]; simp
    simp only [hpow, ↓reduceIte]
    rw [hk, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]
  · have hpow : (-1 : ℤˣ) ^ (Q.faceLength F' - 1) = -1 := by
      rw [hk, pow_add, pow_mul]; simp
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [hpow, hne, ↓reduceIte]
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]

/-- Every element of `M.rubikGroup` acts via base permutations and local transport satisfying
all five necessity constraints. -/
theorem rubikGroup_exists_transport_and_necessity (g : M.rubikGroup) :
    ∃ (σ : Equiv.Perm Q.Vertex) (τ : Equiv.Perm Q.Edge)
      (lV : Q.Vertex → td.G × Multiplicative (ZMod 3))
      (lE : Q.Edge → td.G × Multiplicative (ZMod 2)),
      (∀ i u z, td.eC (g.1.1 (td.eC.symm (i, u, z))) = (σ i, (lV i).1.1 u, z + Multiplicative.toAdd (lV i).2)) ∧
      (∀ j u w, td.eS (g.1.2 (td.eS.symm (j, u, w))) = (τ j, (lE j).1.1 u, w + Multiplicative.toAdd (lE j).2)) ∧
      (∑ i : Q.Vertex, Multiplicative.toAdd (lV i).2 = 0) ∧
      (∑ j : Q.Edge, Multiplicative.toAdd (lE j).2 = 0) ∧
      Equiv.Perm.sign σ = Equiv.Perm.sign τ ∧
      (∏ i : Q.Vertex, Abelianization.of (lV i).1) = (∏ j : Q.Edge, Abelianization.of (lE j).1) ∧
      ((∏ i : Q.Vertex, Abelianization.of (lV i).1), signMod2 σ) ∈
        faceClassParitySubgroup Q td.hEdge := by
  rcases g with ⟨g, hg⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨F, rfl⟩
    refine ⟨Q.turnVertex (td.hcov.faceEquiv F), Q.turnEdge (td.hcov.faceEquiv F),
      td.faceTurnLocalV F, td.faceTurnLocalE F,
      td.faceTurn_actionC F, td.faceTurn_actionS F,
      td.faceTurnLocalV_sum_twist F, td.faceTurnLocalE_sum_flip F, ?_, ?_, ?_⟩
    · rw [Q.sign_turnVertex, Q.sign_turnEdge]
    · rw [td.faceTurnLocalV_prod_sheet, td.faceTurnLocalE_prod_sheet]
    · rw [td.faceTurnLocalV_prod_sheet, signMod2_turnVertex]
      exact Subgroup.subset_closure ⟨td.hcov.faceEquiv F, rfl⟩
  | one =>
    refine ⟨1, 1, 1, 1, fun _ _ _ => by simp, fun _ _ _ => by simp,
      by simp, by simp, by simp, by simp, ?_⟩
    have h1 : signMod2 (1 : Equiv.Perm Q.Vertex) = 1 := by simp [signMod2]
    rw [h1]
    simp only [Pi.one_apply, Prod.fst_one, map_one, Finset.prod_const_one]
    exact (faceClassParitySubgroup Q td.hEdge).one_mem
  | mul x y _ _ ihx ihy =>
    rcases ihx with ⟨σ₁, τ₁, lV₁, lE₁, hC₁, hS₁, htw₁, hfl₁, hsg₁, hab₁, hT₁⟩
    rcases ihy with ⟨σ₂, τ₂, lV₂, lE₂, hC₂, hS₂, htw₂, hfl₂, hsg₂, hab₂, hT₂⟩
    refine ⟨σ₁ * σ₂, τ₁ * τ₂,
      fun i => lV₁ (σ₂ i) * lV₂ i,
      fun j => lE₁ (τ₂ j) * lE₂ j,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i u z
      change td.eC (x.1 (y.1 (td.eC.symm (i, u, z)))) = _
      have hy2 := hC₂ i u z
      have hy2' : y.1 (td.eC.symm (i, u, z)) =
          td.eC.symm (σ₂ i, (lV₂ i).1.1 u, z + Multiplicative.toAdd (lV₂ i).2) := by
        rw [← hy2, Equiv.symm_apply_apply]
      rw [hy2', hC₁]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only [Prod.snd_mul, toAdd_mul]
      ring
    · intro j u w
      change td.eS (x.2 (y.2 (td.eS.symm (j, u, w)))) = _
      have hy2 := hS₂ j u w
      have hy2' : y.2 (td.eS.symm (j, u, w)) =
          td.eS.symm (τ₂ j, (lE₂ j).1.1 u, w + Multiplicative.toAdd (lE₂ j).2) := by
        rw [← hy2, Equiv.symm_apply_apply]
      rw [hy2', hS₁]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only [Prod.snd_mul, toAdd_mul]
      ring
    · simp only [Prod.snd_mul, toAdd_mul, Finset.sum_add_distrib]
      rw [Equiv.sum_comp σ₂ (fun i => Multiplicative.toAdd (lV₁ i).2), htw₁, htw₂, add_zero]
    · simp only [Prod.snd_mul, toAdd_mul, Finset.sum_add_distrib]
      rw [Equiv.sum_comp τ₂ (fun j => Multiplicative.toAdd (lE₁ j).2), hfl₁, hfl₂, add_zero]
    · rw [map_mul, map_mul, hsg₁, hsg₂]
    · simp only [Prod.fst_mul, map_mul, Finset.prod_mul_distrib]
      rw [Equiv.prod_comp σ₂ (fun i => Abelianization.of (lV₁ i).1),
        Equiv.prod_comp τ₂ (fun j => Abelianization.of (lE₁ j).1), hab₁, hab₂]
    · simp only [Prod.fst_mul, map_mul, Finset.prod_mul_distrib]
      rw [Equiv.prod_comp σ₂ (fun i => Abelianization.of (lV₁ i).1), signMod2_mul]
      exact (faceClassParitySubgroup Q td.hEdge).mul_mem hT₁ hT₂
  | inv x _ ihx =>
    rcases ihx with ⟨σ, τ, lV, lE, hC, hS, htw, hfl, hsg, hab, hT⟩
    refine ⟨σ⁻¹, τ⁻¹,
      fun i => (lV (σ⁻¹ i))⁻¹,
      fun j => (lE (τ⁻¹ j))⁻¹,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i u z
      apply td.eC.symm.injective
      rw [Equiv.symm_apply_apply]
      apply x.1.injective
      change x.1 (x.1⁻¹ (td.eC.symm (i, u, z))) =
        x.1 (td.eC.symm (σ⁻¹ i, ((lV (σ⁻¹ i))⁻¹).1.1 u, z + Multiplicative.toAdd ((lV (σ⁻¹ i))⁻¹).2))
      rw [perm_apply_inv]
      apply td.eC.injective
      rw [hC, Equiv.apply_symm_apply]
      refine Prod.ext (by simp) (Prod.ext ?_ ?_)
      · change u = ((lV (σ⁻¹ i)).1 * (lV (σ⁻¹ i)).1⁻¹).1 u; simp
      · simp
    · intro j u w
      apply td.eS.symm.injective
      rw [Equiv.symm_apply_apply]
      apply x.2.injective
      change x.2 (x.2⁻¹ (td.eS.symm (j, u, w))) =
        x.2 (td.eS.symm (τ⁻¹ j, ((lE (τ⁻¹ j))⁻¹).1.1 u, w + Multiplicative.toAdd ((lE (τ⁻¹ j))⁻¹).2))
      rw [perm_apply_inv]
      apply td.eS.injective
      rw [hS, Equiv.apply_symm_apply]
      refine Prod.ext (by simp) (Prod.ext ?_ ?_)
      · change u = ((lE (τ⁻¹ j)).1 * (lE (τ⁻¹ j)).1⁻¹).1 u; simp
      · simp only [Prod.snd_inv, toAdd_inv]
        have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
        have hneg : ∀ a : ZMod 2, -a = a := by decide
        rw [hneg, add_assoc, h2, add_zero]
    · simp only [Prod.snd_inv, toAdd_inv, Finset.sum_neg_distrib]
      rw [Equiv.sum_comp σ⁻¹ (fun i => Multiplicative.toAdd (lV i).2), htw, neg_zero]
    · simp only [Prod.snd_inv, toAdd_inv, Finset.sum_neg_distrib]
      rw [Equiv.sum_comp τ⁻¹ (fun j => Multiplicative.toAdd (lE j).2), hfl, neg_zero]
    · rw [map_inv, map_inv, hsg]
    · simp only [Prod.fst_inv, map_inv, Finset.prod_inv_distrib]
      rw [Equiv.prod_comp σ⁻¹ (fun i => Abelianization.of (lV i).1),
        Equiv.prod_comp τ⁻¹ (fun j => Abelianization.of (lE j).1), hab]
    · simp only [Prod.fst_inv, map_inv, Finset.prod_inv_distrib]
      rw [Equiv.prod_comp σ⁻¹ (fun i => Abelianization.of (lV i).1)]
      have hsinv : signMod2 σ⁻¹ = (signMod2 σ)⁻¹ := map_inv (signMod2Hom Q.Vertex) σ
      rw [hsinv]
      exact (faceClassParitySubgroup Q td.hEdge).inv_mem hT

private lemma transport_unique (g : M.rubikGroup)
    {σ₁ σ₂ : Equiv.Perm Q.Vertex} {τ₁ τ₂ : Equiv.Perm Q.Edge}
    {lV₁ lV₂ : Q.Vertex → td.G × Multiplicative (ZMod 3)}
    {lE₁ lE₂ : Q.Edge → td.G × Multiplicative (ZMod 2)}
    (hC₁ : ∀ i u z, td.eC (g.1.1 (td.eC.symm (i, u, z))) = (σ₁ i, (lV₁ i).1.1 u, z + Multiplicative.toAdd (lV₁ i).2))
    (hC₂ : ∀ i u z, td.eC (g.1.1 (td.eC.symm (i, u, z))) = (σ₂ i, (lV₂ i).1.1 u, z + Multiplicative.toAdd (lV₂ i).2))
    (hS₁ : ∀ j u w, td.eS (g.1.2 (td.eS.symm (j, u, w))) = (τ₁ j, (lE₁ j).1.1 u, w + Multiplicative.toAdd (lE₁ j).2))
    (hS₂ : ∀ j u w, td.eS (g.1.2 (td.eS.symm (j, u, w))) = (τ₂ j, (lE₂ j).1.1 u, w + Multiplicative.toAdd (lE₂ j).2)) :
    σ₁ = σ₂ ∧ τ₁ = τ₂ ∧ lV₁ = lV₂ ∧ lE₁ = lE₂ := by
  let u₀ : Fin d := ⟨0, td.hcov.1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; have h := (hC₁ i u₀ 0).symm.trans (hC₂ i u₀ 0); exact congrArg Prod.fst h
  · ext j; have h := (hS₁ j u₀ 0).symm.trans (hS₂ j u₀ 0); exact congrArg Prod.fst h
  · funext i
    refine Prod.ext (Subtype.ext (Equiv.Perm.ext fun u => ?_)) ?_
    · have h := (hC₁ i u 0).symm.trans (hC₂ i u 0); exact congrArg (fun t => t.2.1) h
    · have h := (hC₁ i u₀ 0).symm.trans (hC₂ i u₀ 0)
      have hz : Multiplicative.toAdd (lV₁ i).2 = Multiplicative.toAdd (lV₂ i).2 := by
        simpa using congrArg (fun t => t.2.2) h
      exact Multiplicative.toAdd.injective hz
  · funext j
    refine Prod.ext (Subtype.ext (Equiv.Perm.ext fun u => ?_)) ?_
    · have h := (hS₁ j u 0).symm.trans (hS₂ j u 0); exact congrArg (fun t => t.2.1) h
    · have h := (hS₁ j u₀ 0).symm.trans (hS₂ j u₀ 0)
      have hw : Multiplicative.toAdd (lE₁ j).2 = Multiplicative.toAdd (lE₂ j).2 := by
        simpa using congrArg (fun t => t.2.2) h
      exact Multiplicative.toAdd.injective hw

/-- Local vertex transport `l_g(i) ∈ G × C_3` of a move `g ∈ M.rubikGroup` at base vertex `i`. -/
noncomputable def localV (g : M.rubikGroup) (i : Q.Vertex) :
    td.G × Multiplicative (ZMod 3) :=
  (td.rubikGroup_exists_transport_and_necessity g).choose_spec.choose_spec.choose i

/-- Local edge transport `l_g(j) ∈ G × C_2` of a move `g ∈ M.rubikGroup` at base edge `j`. -/
noncomputable def localE (g : M.rubikGroup) (j : Q.Edge) :
    td.G × Multiplicative (ZMod 2) :=
  (td.rubikGroup_exists_transport_and_necessity g).choose_spec.choose_spec.choose_spec.choose j

/-- Underlying base-position function `M.rubikGroup → Perm(V(Q)) × Perm(E(Q))`. -/
noncomputable def basePosFun (g : M.rubikGroup) : Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge :=
  ((td.rubikGroup_exists_transport_and_necessity g).choose,
   (td.rubikGroup_exists_transport_and_necessity g).choose_spec.choose)

lemma actionC_aux (g : M.rubikGroup) (i : Q.Vertex) (u : Fin d) (z : ZMod 3) :
    td.eC (g.1.1 (td.eC.symm (i, u, z))) =
      ((td.basePosFun g).1 i, (td.localV g i).1.1 u, z + Multiplicative.toAdd (td.localV g i).2) :=
  (td.rubikGroup_exists_transport_and_necessity g).choose_spec.choose_spec.choose_spec.choose_spec.1 i u z

lemma actionS_aux (g : M.rubikGroup) (j : Q.Edge) (u : Fin d) (w : ZMod 2) :
    td.eS (g.1.2 (td.eS.symm (j, u, w))) =
      ((td.basePosFun g).2 j, (td.localE g j).1.1 u, w + Multiplicative.toAdd (td.localE g j).2) :=
  (td.rubikGroup_exists_transport_and_necessity g).choose_spec.choose_spec.choose_spec.choose_spec.2.1 j u w

/-- Base-position projection `M.rubikGroup →* Perm(V(Q)) × Perm(E(Q))`. -/
noncomputable def basePos : M.rubikGroup →* Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge where
  toFun := td.basePosFun
  map_one' := by
    have hu := td.transport_unique 1 (σ₂ := 1) (τ₂ := 1) (lV₂ := 1) (lE₂ := 1)
      (td.actionC_aux 1) (fun _ _ _ => by simp)
      (td.actionS_aux 1) (fun _ _ _ => by simp)
    exact Prod.ext hu.1 hu.2.1
  map_mul' g₁ g₂ := by
    have hCmul : ∀ i u z, td.eC ((g₁ * g₂).1.1 (td.eC.symm (i, u, z))) =
        (((td.basePosFun g₁).1 * (td.basePosFun g₂).1) i,
         ((td.localV g₁ ((td.basePosFun g₂).1 i) * td.localV g₂ i).1).1 u,
         z + Multiplicative.toAdd (td.localV g₁ ((td.basePosFun g₂).1 i) * td.localV g₂ i).2) := by
      intro i u z
      change td.eC (g₁.1.1 (g₂.1.1 (td.eC.symm (i, u, z)))) = _
      have h2 := td.actionC_aux g₂ i u z
      have h2' : g₂.1.1 (td.eC.symm (i, u, z)) =
          td.eC.symm ((td.basePosFun g₂).1 i, (td.localV g₂ i).1.1 u, z + Multiplicative.toAdd (td.localV g₂ i).2) := by
        rw [← h2, Equiv.symm_apply_apply]
      rw [h2', td.actionC_aux g₁]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only [Prod.snd_mul, toAdd_mul]
      ring
    have hSmul : ∀ j u w, td.eS ((g₁ * g₂).1.2 (td.eS.symm (j, u, w))) =
        (((td.basePosFun g₁).2 * (td.basePosFun g₂).2) j,
         ((td.localE g₁ ((td.basePosFun g₂).2 j) * td.localE g₂ j).1).1 u,
         w + Multiplicative.toAdd (td.localE g₁ ((td.basePosFun g₂).2 j) * td.localE g₂ j).2) := by
      intro j u w
      change td.eS (g₁.1.2 (g₂.1.2 (td.eS.symm (j, u, w)))) = _
      have h2 := td.actionS_aux g₂ j u w
      have h2' : g₂.1.2 (td.eS.symm (j, u, w)) =
          td.eS.symm ((td.basePosFun g₂).2 j, (td.localE g₂ j).1.1 u, w + Multiplicative.toAdd (td.localE g₂ j).2) := by
        rw [← h2, Equiv.symm_apply_apply]
      rw [h2', td.actionS_aux g₁]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only [Prod.snd_mul, toAdd_mul]
      ring
    have hu := td.transport_unique (g₁ * g₂) (td.actionC_aux (g₁ * g₂)) hCmul
      (td.actionS_aux (g₁ * g₂)) hSmul
    exact Prod.ext hu.1 hu.2.1

theorem actionC (g : M.rubikGroup) (i : Q.Vertex) (u : Fin d) (z : ZMod 3) :
    td.eC (g.1.1 (td.eC.symm (i, u, z))) =
      ((td.basePos g).1 i, (td.localV g i).1.1 u, z + Multiplicative.toAdd (td.localV g i).2) :=
  td.actionC_aux g i u z

theorem actionS (g : M.rubikGroup) (j : Q.Edge) (u : Fin d) (w : ZMod 2) :
    td.eS (g.1.2 (td.eS.symm (j, u, w))) =
      ((td.basePos g).2 j, (td.localE g j).1.1 u, w + Multiplicative.toAdd (td.localE g j).2) :=
  td.actionS_aux g j u w

theorem localV_one (i : Q.Vertex) : td.localV 1 i = 1 := by
  have hu := td.transport_unique 1 (σ₂ := 1) (τ₂ := 1) (lV₂ := 1) (lE₂ := 1)
    (td.actionC 1) (fun _ _ _ => by simp)
    (td.actionS 1) (fun _ _ _ => by simp)
  exact congrFun hu.2.2.1 i

theorem localE_one (j : Q.Edge) : td.localE 1 j = 1 := by
  have hu := td.transport_unique 1 (σ₂ := 1) (τ₂ := 1) (lV₂ := 1) (lE₂ := 1)
    (td.actionC 1) (fun _ _ _ => by simp)
    (td.actionS 1) (fun _ _ _ => by simp)
  exact congrFun hu.2.2.2 j

theorem localV_mul (g₁ g₂ : M.rubikGroup) (i : Q.Vertex) :
    td.localV (g₁ * g₂) i = td.localV g₁ ((td.basePos g₂).1 i) * td.localV g₂ i := by
  have hCmul : ∀ i' u z, td.eC ((g₁ * g₂).1.1 (td.eC.symm (i', u, z))) =
      (((td.basePos g₁).1 * (td.basePos g₂).1) i',
       ((td.localV g₁ ((td.basePos g₂).1 i') * td.localV g₂ i').1).1 u,
       z + Multiplicative.toAdd (td.localV g₁ ((td.basePos g₂).1 i') * td.localV g₂ i').2) := by
    intro i' u z
    change td.eC (g₁.1.1 (g₂.1.1 (td.eC.symm (i', u, z)))) = _
    have h2 := td.actionC g₂ i' u z
    have h2' : g₂.1.1 (td.eC.symm (i', u, z)) =
        td.eC.symm ((td.basePos g₂).1 i', (td.localV g₂ i').1.1 u, z + Multiplicative.toAdd (td.localV g₂ i').2) := by
      rw [← h2, Equiv.symm_apply_apply]
    rw [h2', td.actionC g₁]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Prod.snd_mul, toAdd_mul]
    ring
  have hSmul : ∀ j u w, td.eS ((g₁ * g₂).1.2 (td.eS.symm (j, u, w))) =
      (((td.basePos g₁).2 * (td.basePos g₂).2) j,
       ((td.localE g₁ ((td.basePos g₂).2 j) * td.localE g₂ j).1).1 u,
       w + Multiplicative.toAdd (td.localE g₁ ((td.basePos g₂).2 j) * td.localE g₂ j).2) := by
    intro j u w
    change td.eS (g₁.1.2 (g₂.1.2 (td.eS.symm (j, u, w)))) = _
    have h2 := td.actionS g₂ j u w
    have h2' : g₂.1.2 (td.eS.symm (j, u, w)) =
        td.eS.symm ((td.basePos g₂).2 j, (td.localE g₂ j).1.1 u, w + Multiplicative.toAdd (td.localE g₂ j).2) := by
      rw [← h2, Equiv.symm_apply_apply]
    rw [h2', td.actionS g₁]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Prod.snd_mul, toAdd_mul]
    ring
  have hu := td.transport_unique (g₁ * g₂) (td.actionC (g₁ * g₂)) hCmul
    (td.actionS (g₁ * g₂)) hSmul
  exact congrFun hu.2.2.1 i

theorem localE_mul (g₁ g₂ : M.rubikGroup) (j : Q.Edge) :
    td.localE (g₁ * g₂) j = td.localE g₁ ((td.basePos g₂).2 j) * td.localE g₂ j := by
  have hCmul : ∀ i' u z, td.eC ((g₁ * g₂).1.1 (td.eC.symm (i', u, z))) =
      (((td.basePos g₁).1 * (td.basePos g₂).1) i',
       ((td.localV g₁ ((td.basePos g₂).1 i') * td.localV g₂ i').1).1 u,
       z + Multiplicative.toAdd (td.localV g₁ ((td.basePos g₂).1 i') * td.localV g₂ i').2) := by
    intro i' u z
    change td.eC (g₁.1.1 (g₂.1.1 (td.eC.symm (i', u, z)))) = _
    have h2 := td.actionC g₂ i' u z
    have h2' : g₂.1.1 (td.eC.symm (i', u, z)) =
        td.eC.symm ((td.basePos g₂).1 i', (td.localV g₂ i').1.1 u, z + Multiplicative.toAdd (td.localV g₂ i').2) := by
      rw [← h2, Equiv.symm_apply_apply]
    rw [h2', td.actionC g₁]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Prod.snd_mul, toAdd_mul]
    ring
  have hSmul : ∀ j' u w, td.eS ((g₁ * g₂).1.2 (td.eS.symm (j', u, w))) =
      (((td.basePos g₁).2 * (td.basePos g₂).2) j',
       ((td.localE g₁ ((td.basePos g₂).2 j') * td.localE g₂ j').1).1 u,
       w + Multiplicative.toAdd (td.localE g₁ ((td.basePos g₂).2 j') * td.localE g₂ j').2) := by
    intro j' u w
    change td.eS (g₁.1.2 (g₂.1.2 (td.eS.symm (j', u, w)))) = _
    have h2 := td.actionS g₂ j' u w
    have h2' : g₂.1.2 (td.eS.symm (j', u, w)) =
        td.eS.symm ((td.basePos g₂).2 j', (td.localE g₂ j').1.1 u, w + Multiplicative.toAdd (td.localE g₂ j').2) := by
      rw [← h2, Equiv.symm_apply_apply]
    rw [h2', td.actionS g₁]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Prod.snd_mul, toAdd_mul]
    ring
  have hu := td.transport_unique (g₁ * g₂) (td.actionC (g₁ * g₂)) hCmul
    (td.actionS (g₁ * g₂)) hSmul
  exact congrFun hu.2.2.2 j

theorem localV_inv (g : M.rubikGroup) (i : Q.Vertex) :
    td.localV g⁻¹ i = (td.localV g ((td.basePos g).1⁻¹ i))⁻¹ := by
  have h := td.localV_mul g g⁻¹ i
  rw [mul_inv_cancel, td.localV_one, map_inv] at h
  change 1 = td.localV g ((td.basePos g).1⁻¹ i) * td.localV g⁻¹ i at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem localE_inv (g : M.rubikGroup) (j : Q.Edge) :
    td.localE g⁻¹ j = (td.localE g ((td.basePos g).2⁻¹ j))⁻¹ := by
  have h := td.localE_mul g g⁻¹ j
  rw [mul_inv_cancel, td.localE_one, map_inv] at h
  change 1 = td.localE g ((td.basePos g).2⁻¹ j) * td.localE g⁻¹ j at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- Face turn bundled as an element of `M.rubikGroup`. -/
noncomputable def faceTurnGen (F : M.Face) : M.rubikGroup :=
  let _ := td
  ⟨M.faceTurn F, Subgroup.subset_closure ⟨F, rfl⟩⟩

theorem basePos_faceTurn (F : M.Face) :
    td.basePos (td.faceTurnGen F) =
      (Q.turnVertex (td.hcov.faceEquiv F), Q.turnEdge (td.hcov.faceEquiv F)) := by
  have hu := td.transport_unique (td.faceTurnGen F)
    (td.actionC (td.faceTurnGen F)) (td.faceTurn_actionC F)
    (td.actionS (td.faceTurnGen F)) (td.faceTurn_actionS F)
  exact Prod.ext hu.1 hu.2.1

theorem localV_faceTurn (F : M.Face) (i : Q.Vertex) :
    td.localV (td.faceTurnGen F) i = td.faceTurnLocalV F i := by
  have hu := td.transport_unique (td.faceTurnGen F)
    (td.actionC (td.faceTurnGen F)) (td.faceTurn_actionC F)
    (td.actionS (td.faceTurnGen F)) (td.faceTurn_actionS F)
  exact congrFun hu.2.2.1 i

theorem localE_faceTurn (F : M.Face) (j : Q.Edge) :
    td.localE (td.faceTurnGen F) j = td.faceTurnLocalE F j := by
  have hu := td.transport_unique (td.faceTurnGen F)
    (td.actionC (td.faceTurnGen F)) (td.faceTurn_actionC F)
    (td.actionS (td.faceTurnGen F)) (td.faceTurn_actionS F)
  exact congrFun hu.2.2.2 j

theorem faceTurn_localV_of_fixed (F : M.Face) {i : Q.Vertex}
    (hfix : Q.turnVertex (td.hcov.faceEquiv F) i = i) :
    td.localV (td.faceTurnGen F) i = 1 := by
  rw [td.localV_faceTurn]
  refine td.faceTurnLocalV_eq_one_of_not_on_face F ?_
  rintro ⟨q, rfl, hqf⟩
  rw [Q.turnVertex_apply_of_faceOf hqf, Q.vertexOf_faceNext_eq_vertexOf_rev] at hfix
  exact Q.vertexOf_rev_ne q hfix

theorem faceTurn_localE_of_fixed (F : M.Face) {j : Q.Edge}
    (hfix : Q.turnEdge (td.hcov.faceEquiv F) j = j) :
    td.localE (td.faceTurnGen F) j = 1 := by
  rw [td.localE_faceTurn]
  refine td.faceTurnLocalE_eq_one_of_not_on_face F ?_
  rintro ⟨q, rfl, hqf⟩
  rw [Q.turnEdge_apply_of_faceOf hqf, eq_comm, Q.edgeOf_eq_iff] at hfix
  rcases hfix with h | h
  · exact Q.faceNext_ne q h
  · exact Q.distinct_edge_face' q (by rw [← h, Q.faceOf_faceNext'])

theorem faceTurn_localV_of_dart (F : M.Face) {q : DQ} (hq : Q.faceOf q = td.hcov.faceEquiv F) :
    td.localV (td.faceTurnGen F) (Q.vertexOf q) =
      (td.hStepV q, Multiplicative.ofAdd (td.zC (Q.faceNext q) - td.zC q)) := by
  rw [td.localV_faceTurn, td.faceTurnLocalV_eq_of_dart F hq]

theorem faceTurn_localE_of_dart (F : M.Face) {q : DQ} (hq : Q.faceOf q = td.hcov.faceEquiv F) :
    td.localE (td.faceTurnGen F) (Q.edgeOf q) =
      (td.hStepE q, Multiplicative.ofAdd (td.zS (Q.faceNext q) - td.zS q)) := by
  rw [td.localE_faceTurn, td.faceTurnLocalE_eq_of_dart F hq]

theorem faceTurn_sheetSum (F : M.Face) :
    (∏ i : Q.Vertex, Abelianization.of (td.localV (td.faceTurnGen F) i).1) =
      ∏ q ∈ Finset.univ.filter (fun q : DQ => Q.faceOf q = td.hcov.faceEquiv F),
        Abelianization.of (td.hStepV q) := by
  simp only [td.localV_faceTurn]
  exact td.faceTurnLocalV_prod_sheet F

/-- Necessity theorem: every element of `M.rubikGroup` satisfies all five transport constraints. -/
theorem necessity (g : M.rubikGroup) :
    (∑ i : Q.Vertex, Multiplicative.toAdd (td.localV g i).2 = 0) ∧
    (∑ j : Q.Edge, Multiplicative.toAdd (td.localE g j).2 = 0) ∧
    Equiv.Perm.sign (td.basePos g).1 = Equiv.Perm.sign (td.basePos g).2 ∧
    (∏ i : Q.Vertex, Abelianization.of (td.localV g i).1) =
      (∏ j : Q.Edge, Abelianization.of (td.localE g j).1) ∧
    ((∏ i : Q.Vertex, Abelianization.of (td.localV g i).1), signMod2 (td.basePos g).1) ∈
      faceClassParitySubgroup Q td.hEdge :=
  (td.rubikGroup_exists_transport_and_necessity g).choose_spec.choose_spec.choose_spec.choose_spec.2.2

/-- Total abelianized sheet sum homomorphism `M.rubikGroup →* Abelianization td.G`. -/
noncomputable def sheetSum : M.rubikGroup →* Abelianization td.G where
  toFun g := ∏ i : Q.Vertex, Abelianization.of (td.localV g i).1
  map_one' := by simp [td.localV_one]
  map_mul' g₁ g₂ := by
    simp only [td.localV_mul, Prod.fst_mul, map_mul, Finset.prod_mul_distrib]
    rw [Equiv.prod_comp (td.basePos g₂).1 (fun i => Abelianization.of (td.localV g₁ i).1)]

/-- Combined sheet-sum and base-parity homomorphism `M.rubikGroup →* B × C_2`. -/
noncomputable def sheetParityHom :
    M.rubikGroup →* Abelianization td.G × Multiplicative (ZMod 2) where
  toFun g := (td.sheetSum g, signMod2 (td.basePos g).1)
  map_one' := by
    refine Prod.ext (map_one td.sheetSum) ?_
    simp [signMod2]
  map_mul' g₁ g₂ := by
    refine Prod.ext (map_mul td.sheetSum g₁ g₂) ?_
    simp [signMod2_mul]

lemma sheetParityHom_range :
    td.sheetParityHom.range = faceClassParitySubgroup Q td.hEdge := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact (td.necessity g).2.2.2.2
  · unfold faceClassParitySubgroup
    rw [Subgroup.closure_le]
    rintro _ ⟨F', rfl⟩
    refine ⟨td.faceTurnGen (td.hcov.faceEquiv.symm F'), ?_⟩
    refine Prod.ext ?_ ?_
    · change (∏ i : Q.Vertex, Abelianization.of (td.localV (td.faceTurnGen _) i).1) = _
      rw [td.faceTurn_sheetSum, Equiv.apply_symm_apply]; rfl
    · change signMod2 (td.basePos (td.faceTurnGen _)).1 = _
      rw [td.basePos_faceTurn, Equiv.apply_symm_apply, signMod2_turnVertex]

/-- Kernel `K = ker(basePos : R → P)` fixing all base vertices and edges. -/
noncomputable abbrev K : Subgroup M.rubikGroup := td.basePos.ker

/-- Local coordinate homomorphism on the base kernel `K`. -/
noncomputable def kCoord :
    td.K →* (Q.Vertex → td.G × Multiplicative (ZMod 3)) ×
            (Q.Edge → td.G × Multiplicative (ZMod 2)) where
  toFun k := (td.localV k.1, td.localE k.1)
  map_one' := Prod.ext (funext td.localV_one) (funext td.localE_one)
  map_mul' k₁ k₂ := by
    have h1 : (td.basePos k₂.1).1 = 1 := congrArg Prod.fst k₂.2
    have h2 : (td.basePos k₂.1).2 = 1 := congrArg Prod.snd k₂.2
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · change td.localV (k₁.1 * k₂.1) i = td.localV k₁.1 i * td.localV k₂.1 i
      rw [td.localV_mul, h1]; rfl
    · change td.localE (k₁.1 * k₂.1) j = td.localE k₁.1 j * td.localE k₂.1 j
      rw [td.localE_mul, h2]; rfl

theorem kCoord_injective : Function.Injective td.kCoord := by
  intro k₁ k₂ h
  have hV : td.localV k₁.1 = td.localV k₂.1 := congrArg Prod.fst h
  have hE : td.localE k₁.1 = td.localE k₂.1 := congrArg Prod.snd h
  have hP1 : td.basePos k₁.1 = 1 := k₁.2
  have hP2 : td.basePos k₂.1 = 1 := k₂.2
  apply Subtype.ext; apply Subtype.ext
  refine Prod.ext (Equiv.Perm.ext fun x => ?_) (Equiv.Perm.ext fun x => ?_)
  · apply td.eC.injective
    obtain ⟨⟨i, u, z⟩, rfl⟩ := td.eC.symm.surjective x
    rw [td.actionC k₁.1, td.actionC k₂.1, hP1, hP2, hV]
  · apply td.eS.injective
    obtain ⟨⟨j, u, w⟩, rfl⟩ := td.eS.symm.surjective x
    rw [td.actionS k₁.1, td.actionS k₂.1, hP1, hP2, hE]

/-- Coordinatewise abelianized homomorphism `kAb` on the base kernel `K`. -/
noncomputable def kAb :
    td.K →* (Q.Vertex → Abelianization td.G × Multiplicative (ZMod 3)) ×
            (Q.Edge → Abelianization td.G × Multiplicative (ZMod 2)) where
  toFun k := (fun i => (Abelianization.of (td.localV k.1 i).1, (td.localV k.1 i).2),
              fun j => (Abelianization.of (td.localE k.1 j).1, (td.localE k.1 j).2))
  map_one' := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp [td.localV_one]
    · simp [td.localE_one]
  map_mul' k₁ k₂ := by
    have h1 : (td.basePos k₂.1).1 = 1 := congrArg Prod.fst k₂.2
    have h2 : (td.basePos k₂.1).2 = 1 := congrArg Prod.snd k₂.2
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · change (Abelianization.of (td.localV (k₁.1 * k₂.1) i).1, (td.localV (k₁.1 * k₂.1) i).2) = _
      rw [td.localV_mul, h1]
      simp [map_mul]
    · change (Abelianization.of (td.localE (k₁.1 * k₂.1) j).1, (td.localE (k₁.1 * k₂.1) j).2) = _
      rw [td.localE_mul, h2]
      simp [map_mul]

lemma conj_mem_K (g : M.rubikGroup) (k : td.K) : g * k.1 * g⁻¹ ∈ td.K := by
  change td.basePos (g * k.1 * g⁻¹) = 1
  have hk : td.basePos k.1 = 1 := k.2
  simp [map_mul, map_inv, hk]

theorem kCoord_conj (g : M.rubikGroup) (k : td.K) :
    (∀ i : Q.Vertex,
      (td.kCoord ⟨g * k.1 * g⁻¹, td.conj_mem_K g k⟩).1 i =
        td.localV g ((td.basePos g).1⁻¹ i) *
        (td.kCoord k).1 ((td.basePos g).1⁻¹ i) *
        (td.localV g ((td.basePos g).1⁻¹ i))⁻¹) ∧
    (∀ j : Q.Edge,
      (td.kCoord ⟨g * k.1 * g⁻¹, td.conj_mem_K g k⟩).2 j =
        td.localE g ((td.basePos g).2⁻¹ j) *
        (td.kCoord k).2 ((td.basePos g).2⁻¹ j) *
        (td.localE g ((td.basePos g).2⁻¹ j))⁻¹) := by
  have hk1 : (td.basePos k.1).1 = 1 := congrArg Prod.fst k.2
  have hk2 : (td.basePos k.1).2 = 1 := congrArg Prod.snd k.2
  constructor
  · intro i
    change td.localV (g * k.1 * g⁻¹) i = _
    rw [td.localV_mul (g * k.1) g⁻¹ i, td.localV_mul g k.1 ((td.basePos g⁻¹).1 i),
      td.localV_inv g i]
    have hinv : (td.basePos g⁻¹).1 = (td.basePos g).1⁻¹ := by rw [map_inv]; rfl
    rw [hinv, hk1]; rfl
  · intro j
    change td.localE (g * k.1 * g⁻¹) j = _
    rw [td.localE_mul (g * k.1) g⁻¹ j, td.localE_mul g k.1 ((td.basePos g⁻¹).2 j),
      td.localE_inv g j]
    have hinv : (td.basePos g⁻¹).2 = (td.basePos g).2⁻¹ := by rw [map_inv]; rfl
    rw [hinv, hk2]; rfl

theorem kAb_conj (g : M.rubikGroup) (k : td.K) :
    td.kAb ⟨g * k.1 * g⁻¹, td.conj_mem_K g k⟩ =
      (fun i => (td.kAb k).1 ((td.basePos g).1⁻¹ i),
       fun j => (td.kAb k).2 ((td.basePos g).2⁻¹ j)) := by
  have hc := td.kCoord_conj g k
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · have hi := hc.1 i
    change (Abelianization.of (td.localV (g * k.1 * g⁻¹) i).1,
            (td.localV (g * k.1 * g⁻¹) i).2) = _
    change td.localV (g * k.1 * g⁻¹) i = _ at hi
    rw [hi]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul, Prod.fst_inv, map_mul, map_inv]
      rw [mul_right_comm, mul_inv_cancel, one_mul]; rfl
    · simp only [Prod.snd_mul, Prod.snd_inv]
      rw [mul_right_comm, mul_inv_cancel, one_mul]; rfl
  · have hj := hc.2 j
    change (Abelianization.of (td.localE (g * k.1 * g⁻¹) j).1,
            (td.localE (g * k.1 * g⁻¹) j).2) = _
    change td.localE (g * k.1 * g⁻¹) j = _ at hj
    rw [hj]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul, Prod.fst_inv, map_mul, map_inv]
      rw [mul_right_comm, mul_inv_cancel, one_mul]; rfl
    · simp only [Prod.snd_mul, Prod.snd_inv]
      rw [mul_right_comm, mul_inv_cancel, one_mul]; rfl

/-! ## Section 4: Local Stabilizer Surjectivity and Kernel Slot Surjectivity (§3) -/

/-- Two-step return walk along a dart `q` (`F = faceOf q`, then `J = faceOf (rev q)`):
fixes `Q.vertexOf q` with trivial sheet transport and constant pure twist `2 = -1 ∈ ZMod 3`. -/
theorem twoStepReturn_vertex_twist (q : DQ) :
    let F := td.hcov.faceEquiv.symm (Q.faceOf q)
    let J := td.hcov.faceEquiv.symm (Q.faceOf (Q.rev q))
    let w := td.faceTurnGen J * td.faceTurnGen F
    (td.basePos w).1 (Q.vertexOf q) = Q.vertexOf q ∧
    td.localV w (Q.vertexOf q) = (1, Multiplicative.ofAdd (2 : ZMod 3)) := by
  intro F J w
  have hF : td.hcov.faceEquiv F = Q.faceOf q := Equiv.apply_symm_apply _ _
  have hJ : td.hcov.faceEquiv J = Q.faceOf (Q.rev q) := Equiv.apply_symm_apply _ _
  have hposF : (td.basePos (td.faceTurnGen F)).1 (Q.vertexOf q) = Q.vertexOf (Q.rev q) := by
    rw [td.basePos_faceTurn, hF, Q.turnVertex_apply_of_faceOf rfl, Q.vertexOf_faceNext_eq_vertexOf_rev]
  have hposJ : (td.basePos (td.faceTurnGen J)).1 (Q.vertexOf (Q.rev q)) = Q.vertexOf q := by
    rw [td.basePos_faceTurn, hJ, Q.turnVertex_apply_of_faceOf rfl,
      Q.vertexOf_faceNext_eq_vertexOf_rev, Q.rev_apply_rev]
  constructor
  · change (td.basePos (td.faceTurnGen J * td.faceTurnGen F)).1 (Q.vertexOf q) = Q.vertexOf q
    rw [map_mul]
    change (td.basePos (td.faceTurnGen J)).1 ((td.basePos (td.faceTurnGen F)).1 (Q.vertexOf q)) = _
    rw [hposF, hposJ]
  · rw [td.localV_mul, hposF, td.faceTurn_localV_of_dart F hF.symm,
      td.faceTurn_localV_of_dart J hJ.symm]
    refine Prod.ext (Subtype.ext ?_) ?_
    · change ((td.hEdge (Q.rev (Q.rev q)))⁻¹ * td.hEdge (Q.rev q)) *
        ((td.hEdge (Q.rev q))⁻¹ * td.hEdge q) = 1
      rw [Q.rev_apply_rev, mul_assoc, ← mul_assoc (td.hEdge (Q.rev q)), mul_inv_cancel,
        one_mul, inv_mul_cancel]
    · change Multiplicative.ofAdd (td.zC (Q.faceNext (Q.rev q)) - td.zC (Q.rev q)) *
        Multiplicative.ofAdd (td.zC (Q.faceNext q) - td.zC q) = Multiplicative.ofAdd (2 : ZMod 3)
      rw [← ofAdd_add, td.zC_faceNext (Q.rev q), Q.rev_apply_rev, td.zC_faceNext q]
      congr 1; ring

private lemma edgeStep_rot (r : DQ) :
    let g := td.faceTurnGen (td.hcov.faceEquiv.symm (Q.faceOf (Q.rev r)))
    (td.basePos g).2 (Q.edgeOf r) = Q.edgeOf (Q.rot r) ∧
    (td.localE g (Q.edgeOf r)).1.1 = td.hEdge (Q.rot r) * (td.hEdge r)⁻¹ ∧
    Multiplicative.toAdd (td.localE g (Q.edgeOf r)).2 = td.zS (Q.rot r) - td.zS r + 1 := by
  intro g
  have hF : td.hcov.faceEquiv (td.hcov.faceEquiv.symm (Q.faceOf (Q.rev r))) = Q.faceOf (Q.rev r) :=
    Equiv.apply_symm_apply _ _
  have hfn : Q.faceNext (Q.rev r) = Q.rot r := by
    rw [Q.faceNext_eq_rot_mul_rev]; change Q.rot (Q.rev (Q.rev r)) = Q.rot r; rw [Q.rev_apply_rev]
  have hrev_edge : Q.edgeOf (Q.rev r) = Q.edgeOf r := Q.edgeOf_rev r
  refine ⟨?_, ?_, ?_⟩
  · rw [td.basePos_faceTurn, hF, ← hrev_edge, Q.turnEdge_apply_of_faceOf rfl, hfn]
  · rw [← hrev_edge, td.faceTurn_localE_of_dart _ hF.symm]
    change td.hEdge (Q.faceNext (Q.rev r)) * (td.hEdge (Q.rev (Q.rev r)))⁻¹ = _
    rw [hfn, Q.rev_apply_rev]
  · rw [← hrev_edge, td.faceTurn_localE_of_dart _ hF.symm, toAdd_ofAdd, hfn, td.zS_rev]
    have hneg : (-1 : ZMod 2) = 1 := by decide
    calc td.zS (Q.rot r) - (td.zS r + 1)
        = td.zS (Q.rot r) - td.zS r + (-1) := by ring
      _ = td.zS (Q.rot r) - td.zS r + 1 := by rw [hneg]

/-- Three-step triangle return around a vertex: fixes `Q.edgeOf q` with trivial sheet transport
and pure flip `1 ∈ ZMod 2`. -/
theorem threeStepReturn_edge_flip (q : DQ) :
    let q1 := Q.rot q
    let q2 := Q.rot q1
    let g0 := td.faceTurnGen (td.hcov.faceEquiv.symm (Q.faceOf (Q.rev q)))
    let g1 := td.faceTurnGen (td.hcov.faceEquiv.symm (Q.faceOf (Q.rev q1)))
    let g2 := td.faceTurnGen (td.hcov.faceEquiv.symm (Q.faceOf (Q.rev q2)))
    let w := g2 * (g1 * g0)
    (td.basePos w).2 (Q.edgeOf q) = Q.edgeOf q ∧
    td.localE w (Q.edgeOf q) = (1, Multiplicative.ofAdd (1 : ZMod 2)) := by
  intro q1 q2 g0 g1 g2 w
  have h0 := td.edgeStep_rot q
  have h1 := td.edgeStep_rot q1
  have h2 := td.edgeStep_rot q2
  have hrot3 : Q.rot q2 = q := Q.rot_apply_rot_apply_rot q
  have hpos01 : (td.basePos (g1 * g0)).2 (Q.edgeOf q) = Q.edgeOf q2 := by
    rw [map_mul]
    change (td.basePos g1).2 ((td.basePos g0).2 (Q.edgeOf q)) = Q.edgeOf q2
    rw [h0.1, h1.1]
  constructor
  · change (td.basePos (g2 * (g1 * g0))).2 (Q.edgeOf q) = Q.edgeOf q
    rw [map_mul]
    change (td.basePos g2).2 ((td.basePos (g1 * g0)).2 (Q.edgeOf q)) = Q.edgeOf q
    rw [hpos01, h2.1, hrot3]
  · rw [td.localE_mul g2 (g1 * g0) (Q.edgeOf q), hpos01,
      td.localE_mul g1 g0 (Q.edgeOf q), h0.1]
    refine Prod.ext (Subtype.ext ?_) ?_
    · change (td.localE g2 (Q.edgeOf q2)).1.1 *
        ((td.localE g1 (Q.edgeOf q1)).1.1 * (td.localE g0 (Q.edgeOf q)).1.1) = 1
      rw [h2.2.1, h1.2.1, h0.2.1, hrot3]
      calc (td.hEdge q * (td.hEdge q2)⁻¹) *
            ((td.hEdge q2 * (td.hEdge q1)⁻¹) * (td.hEdge q1 * (td.hEdge q)⁻¹))
          = td.hEdge q * ((td.hEdge q2)⁻¹ * td.hEdge q2) *
            ((td.hEdge q1)⁻¹ * td.hEdge q1) * (td.hEdge q)⁻¹ := by simp [mul_assoc]
        _ = 1 := by simp
    · apply Multiplicative.toAdd.injective
      simp only [Prod.snd_mul, toAdd_mul, toAdd_ofAdd]
      change Multiplicative.toAdd (td.localE g2 (Q.edgeOf q2)).2 +
        (Multiplicative.toAdd (td.localE g1 (Q.edgeOf q1)).2 +
          Multiplicative.toAdd (td.localE g0 (Q.edgeOf q)).2) = 1
      rw [h2.2.2, h1.2.2, h0.2.2, hrot3]
      have h3 : (1 : ZMod 2) + (1 + 1) = 1 := by decide
      calc (td.zS q - td.zS q2 + 1) + ((td.zS q2 - td.zS q1 + 1) + (td.zS q1 - td.zS q + 1))
          = (1 : ZMod 2) + (1 + 1) := by ring
        _ = 1 := h3

private lemma exists_edge_step_same_vertex {r₁ r₂ : DQ} (hv : Q.vertexOf r₁ = Q.vertexOf r₂) :
    ∃ g : M.rubikGroup,
      (td.basePos g).2 (Q.edgeOf r₁) = Q.edgeOf r₂ ∧
      (td.localE g (Q.edgeOf r₁)).1.1 = td.hEdge r₂ * (td.hEdge r₁)⁻¹ := by
  rw [Q.vertexOf_eq_iff] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨1, by simp, by simp [td.localE_one]⟩
  · have h := td.edgeStep_rot r₁
    exact ⟨_, h.1, h.2.1⟩
  · have h := td.edgeStep_rot (Q.rot (Q.rot r₁))
    set g := td.faceTurnGen (td.hcov.faceEquiv.symm (Q.faceOf (Q.rev (Q.rot (Q.rot r₁)))))
    have hrot3 : Q.rot (Q.rot (Q.rot r₁)) = r₁ := Q.rot_apply_rot_apply_rot r₁
    have hpos : (td.basePos g).2 (Q.edgeOf (Q.rot (Q.rot r₁))) = Q.edgeOf r₁ := by
      simpa [hrot3] using h.1
    have hinv_pos : (td.basePos g⁻¹).2 (Q.edgeOf r₁) = Q.edgeOf (Q.rot (Q.rot r₁)) := by
      rw [map_inv]
      change (td.basePos g).2⁻¹ (Q.edgeOf r₁) = Q.edgeOf (Q.rot (Q.rot r₁))
      apply (td.basePos g).2.injective
      rw [perm_apply_inv, hpos]
    refine ⟨g⁻¹, hinv_pos, ?_⟩
    rw [td.localE_inv]
    have hinv_eq : (td.basePos g).2⁻¹ (Q.edgeOf r₁) = Q.edgeOf (Q.rot (Q.rot r₁)) := by
      simpa [map_inv] using hinv_pos
    rw [hinv_eq]
    change ((td.localE g (Q.edgeOf (Q.rot (Q.rot r₁)))).1.1)⁻¹ = _
    rw [h.2.1, hrot3, mul_inv_rev, inv_inv]

/-- Any two base vertices are joined by a move with trivial sheet transport at the source vertex. -/
theorem treeWalk_vertex_sheet_one (v₁ v₂ : Q.Vertex) :
    ∃ g : M.rubikGroup, (td.basePos g).1 v₁ = v₂ ∧ (td.localV g v₁).1 = 1 := by
  have hstep2 : ∀ (u₁ u₂ : Q.Vertex) (e : Q.Edge),
      (subdividedSubgraph Q td.T_sub).Adj (Sum.inl u₁) (Sum.inr e) →
      (subdividedSubgraph Q td.T_sub).Adj (Sum.inr e) (Sum.inl u₂) →
      ∃ g : M.rubikGroup, (td.basePos g).1 u₁ = u₂ ∧ (td.localV g u₁).1 = 1 := by
    rintro u₁ u₂ e ⟨t₁, ht₁, h1 | h1⟩ ⟨t₂, ht₂, h2 | h2⟩
    · cases h2.1
    · rcases h1 with ⟨hu₁, he₁⟩
      rcases h2 with ⟨hu₂, he₂⟩
      have hu₁' : u₁ = Q.vertexOf t₁ := Sum.inl.inj hu₁
      have hu₂' : u₂ = Q.vertexOf t₂ := Sum.inl.inj hu₂
      have he_eq : Q.edgeOf t₁ = Q.edgeOf t₂ := (Sum.inr.inj he₁).symm.trans (Sum.inr.inj he₂)
      rw [hu₁', hu₂']
      rw [Q.edgeOf_eq_iff] at he_eq
      rcases he_eq with rfl | rfl
      · exact ⟨1, by simp, by simp [td.localV_one]⟩
      · let F := td.hcov.faceEquiv.symm (Q.faceOf t₁)
        have hF : td.hcov.faceEquiv F = Q.faceOf t₁ := Equiv.apply_symm_apply _ _
        refine ⟨td.faceTurnGen F, ?_, ?_⟩
        · rw [td.basePos_faceTurn, hF, Q.turnVertex_apply_of_faceOf rfl,
            Q.vertexOf_faceNext_eq_vertexOf_rev]
        · rw [td.faceTurn_localV_of_dart F hF.symm]
          apply Subtype.ext
          change (td.hEdge (Q.rev t₁))⁻¹ * td.hEdge t₁ = 1
          rw [td.tree_triv t₁ ht₁, td.tree_triv (Q.rev t₁) ht₂]; simp
    · cases h1.1
    · cases h1.1
  have hwalk : ∀ (n : ℕ) (u₁ u₂ : Q.Vertex)
      (w : (subdividedSubgraph Q td.T_sub).Walk (Sum.inl u₁) (Sum.inl u₂)),
      w.length ≤ n →
      ∃ g : M.rubikGroup, (td.basePos g).1 u₁ = u₂ ∧ (td.localV g u₁).1 = 1 := by
    intro n
    induction n with
    | zero =>
      intro u₁ u₂ w hlen
      cases w with
      | nil => exact ⟨1, by simp, by simp [td.localV_one]⟩
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro u₁ u₂ w hlen
      cases w with
      | nil => exact ⟨1, by simp, by simp [td.localV_one]⟩
      | @cons _ mid _ h1 rest =>
        cases mid with
        | inl v =>
          rcases h1 with ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> cases h
        | inr e =>
          cases rest with
          | @cons _ next _ h2 rest' =>
            cases next with
            | inr e' =>
              rcases h2 with ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> cases h
            | inl v' =>
              rcases hstep2 u₁ v' e h1 h2 with ⟨g₁, hg₁pos, hg₁sh⟩
              have hlen' : rest'.length ≤ n := by simp at hlen; omega
              rcases ih v' u₂ rest' hlen' with ⟨g₂, hg₂pos, hg₂sh⟩
              refine ⟨g₂ * g₁, ?_, ?_⟩
              · rw [map_mul]
                change (td.basePos g₂).1 ((td.basePos g₁).1 u₁) = u₂
                rw [hg₁pos, hg₂pos]
              · rw [td.localV_mul, hg₁pos]
                change (td.localV g₂ v').1 * (td.localV g₁ u₁).1 = 1
                rw [hg₂sh, hg₁sh, mul_one]
  rcases td.tree_conn.preconnected (Sum.inl v₁) (Sum.inl v₂) with ⟨w⟩
  exact hwalk w.length v₁ v₂ w le_rfl

/-- Any two base edges are joined by a move with trivial sheet transport at the source edge. -/
theorem treeWalk_edge_sheet_one (e₁ e₂ : Q.Edge) :
    ∃ g : M.rubikGroup, (td.basePos g).2 e₁ = e₂ ∧ (td.localE g e₁).1 = 1 := by
  have hstep2 : ∀ (f₁ f₂ : Q.Edge) (v : Q.Vertex),
      (subdividedSubgraph Q td.T_sub).Adj (Sum.inr f₁) (Sum.inl v) →
      (subdividedSubgraph Q td.T_sub).Adj (Sum.inl v) (Sum.inr f₂) →
      ∃ g : M.rubikGroup, (td.basePos g).2 f₁ = f₂ ∧ (td.localE g f₁).1 = 1 := by
    rintro f₁ f₂ v ⟨t₁, ht₁, h1 | h1⟩ ⟨t₂, ht₂, h2 | h2⟩
    · cases h1.1
    · cases h1.1
    · rcases h1 with ⟨hv₁, hf₁⟩
      rcases h2 with ⟨hv₂, hf₂⟩
      have hf₁' : f₁ = Q.edgeOf t₁ := Sum.inr.inj hf₁
      have hf₂' : f₂ = Q.edgeOf t₂ := Sum.inr.inj hf₂
      have hv_eq : Q.vertexOf t₁ = Q.vertexOf t₂ := (Sum.inl.inj hv₁).symm.trans (Sum.inl.inj hv₂)
      rw [hf₁', hf₂']
      rcases td.exists_edge_step_same_vertex hv_eq with ⟨g, hgpos, hgsh⟩
      refine ⟨g, hgpos, Subtype.ext ?_⟩
      rw [hgsh, td.tree_triv t₁ ht₁, td.tree_triv t₂ ht₂]; simp
    · cases h2.1
  have hwalk : ∀ (n : ℕ) (f₁ f₂ : Q.Edge)
      (w : (subdividedSubgraph Q td.T_sub).Walk (Sum.inr f₁) (Sum.inr f₂)),
      w.length ≤ n →
      ∃ g : M.rubikGroup, (td.basePos g).2 f₁ = f₂ ∧ (td.localE g f₁).1 = 1 := by
    intro n
    induction n with
    | zero =>
      intro f₁ f₂ w hlen
      cases w with
      | nil => exact ⟨1, by simp, by simp [td.localE_one]⟩
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro f₁ f₂ w hlen
      cases w with
      | nil => exact ⟨1, by simp, by simp [td.localE_one]⟩
      | @cons _ mid _ h1 rest =>
        cases mid with
        | inr e =>
          rcases h1 with ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> cases h
        | inl v =>
          cases rest with
          | @cons _ next _ h2 rest' =>
            cases next with
            | inl v' =>
              rcases h2 with ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> cases h
            | inr f' =>
              rcases hstep2 f₁ f' v h1 h2 with ⟨g₁, hg₁pos, hg₁sh⟩
              have hlen' : rest'.length ≤ n := by simp at hlen; omega
              rcases ih f' f₂ rest' hlen' with ⟨g₂, hg₂pos, hg₂sh⟩
              refine ⟨g₂ * g₁, ?_, ?_⟩
              · rw [map_mul]
                change (td.basePos g₂).2 ((td.basePos g₁).2 f₁) = f₂
                rw [hg₁pos, hg₂pos]
              · rw [td.localE_mul, hg₁pos]
                change (td.localE g₂ f').1 * (td.localE g₁ f₁).1 = 1
                rw [hg₂sh, hg₁sh, mul_one]
  rcases td.tree_conn.preconnected (Sum.inr e₁) (Sum.inr e₂) with ⟨w⟩
  exact hwalk w.length e₁ e₂ w le_rfl

/-- Surjectivity of the local vertex stabilizer action at any base vertex `i`. -/
theorem localV_stab_surj (i : Q.Vertex) :
    ∀ a : td.G × Multiplicative (ZMod 3),
      ∃ g : M.rubikGroup, (td.basePos g).1 i = i ∧ td.localV g i = a := by
  let S : Subgroup (td.G × Multiplicative (ZMod 3)) :=
    { carrier := { a | ∃ g : M.rubikGroup, (td.basePos g).1 i = i ∧ td.localV g i = a }
      one_mem' := ⟨1, by simp, td.localV_one i⟩
      mul_mem' := by
        rintro a b ⟨g₁, h1p, h1l⟩ ⟨g₂, h2p, h2l⟩
        refine ⟨g₁ * g₂, ?_, ?_⟩
        · rw [map_mul]; change (td.basePos g₁).1 ((td.basePos g₂).1 i) = i; rw [h2p, h1p]
        · rw [td.localV_mul, h2p, h1l, h2l]
      inv_mem' := by
        rintro a ⟨g, hgp, hgl⟩
        have hpinv : (td.basePos g).1⁻¹ i = i := by
          apply (td.basePos g).1.injective; rw [perm_apply_inv, hgp]
        refine ⟨g⁻¹, ?_, ?_⟩
        · rw [map_inv]; exact hpinv
        · rw [td.localV_inv, hpinv, hgl] }
  have hpure_twist : ∀ c : Multiplicative (ZMod 3), ((1 : td.G), c) ∈ S := by
    set q₀ := Quotient.out i
    have hq₀ : Q.vertexOf q₀ = i := Quotient.out_eq i
    have hret := td.twoStepReturn_vertex_twist q₀
    rw [hq₀] at hret
    have h2 : ((1 : td.G), Multiplicative.ofAdd (2 : ZMod 3)) ∈ S := ⟨_, hret.1, hret.2⟩
    have h1 : ((1 : td.G), Multiplicative.ofAdd (1 : ZMod 3)) ∈ S := by
      have hm := S.mul_mem h2 h2
      have h22 : (2 : ZMod 3) + 2 = 1 := by decide
      simpa only [Prod.mk_mul_mk, mul_one, ← ofAdd_add, h22] using hm
    intro c
    obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective c
    rcases z with ⟨v, hv⟩
    interval_cases v
    · exact S.one_mem
    · exact h1
    · exact h2
  have hgen_sheet : ∀ q : DQ, (⟨td.hEdge q, Subgroup.subset_closure ⟨q, rfl⟩⟩, (1 : Multiplicative (ZMod 3))) ∈ S := by
    intro q
    have hex_t : ∃ t ∈ td.T_sub, Q.edgeOf t = Q.edgeOf q := by
      rcases td.tree_conn.preconnected (Sum.inr (Q.edgeOf q)) (Sum.inl (Q.vertexOf q)) with ⟨w⟩
      cases w with
      | @cons _ _ _ hadj _ =>
        rcases hadj with ⟨t, ht, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · cases h1
        · exact ⟨t, ht, (Sum.inr.inj h2).symm⟩
    rcases hex_t with ⟨t, ht, he_eq⟩
    rw [eq_comm, Q.edgeOf_eq_iff] at he_eq
    rcases he_eq with rfl | hrev
    · have h1 : (⟨td.hEdge t, Subgroup.subset_closure ⟨t, rfl⟩⟩ : td.G) = 1 :=
        Subtype.ext (td.tree_triv t ht)
      rw [h1]; exact S.one_mem
    · have hrev_triv : td.hEdge (Q.rev q) = 1 := by rw [← hrev]; exact td.tree_triv t ht
      rcases td.treeWalk_vertex_sheet_one i (Q.vertexOf q) with ⟨w₁, hw₁p, hw₁s⟩
      rcases td.treeWalk_vertex_sheet_one (Q.vertexOf (Q.rev q)) i with ⟨w₂, hw₂p, hw₂s⟩
      let F := td.hcov.faceEquiv.symm (Q.faceOf q)
      have hF : td.hcov.faceEquiv F = Q.faceOf q := Equiv.apply_symm_apply _ _
      let gq := td.faceTurnGen F
      have hgqp : (td.basePos gq).1 (Q.vertexOf q) = Q.vertexOf (Q.rev q) := by
        rw [td.basePos_faceTurn, hF, Q.turnVertex_apply_of_faceOf rfl,
          Q.vertexOf_faceNext_eq_vertexOf_rev]
      have hgqs : (td.localV gq (Q.vertexOf q)).1 = ⟨td.hEdge q, Subgroup.subset_closure ⟨q, rfl⟩⟩ := by
        rw [td.faceTurn_localV_of_dart F hF.symm]
        apply Subtype.ext
        change (td.hEdge (Q.rev q))⁻¹ * td.hEdge q = td.hEdge q
        rw [hrev_triv]; simp
      let g := w₂ * (gq * w₁)
      have hgp : (td.basePos g).1 i = i := by
        simp only [g, map_mul]
        change (td.basePos w₂).1 ((td.basePos gq).1 ((td.basePos w₁).1 i)) = i
        rw [hw₁p, hgqp, hw₂p]
      have hgs : (td.localV g i).1 = ⟨td.hEdge q, Subgroup.subset_closure ⟨q, rfl⟩⟩ := by
        have hp1 : (td.basePos (gq * w₁)).1 i = Q.vertexOf (Q.rev q) := by
          rw [map_mul]; change (td.basePos gq).1 ((td.basePos w₁).1 i) = _; rw [hw₁p, hgqp]
        rw [td.localV_mul w₂ (gq * w₁) i, hp1, td.localV_mul gq w₁ i, hw₁p]
        change (td.localV w₂ (Q.vertexOf (Q.rev q))).1 *
          ((td.localV gq (Q.vertexOf q)).1 * (td.localV w₁ i).1) = _
        rw [hw₂s, hgqs, hw₁s, one_mul, mul_one]
      have hgmem : td.localV g i ∈ S := ⟨g, hgp, rfl⟩
      have hcancel : ((1 : td.G), (td.localV g i).2⁻¹) ∈ S := hpure_twist _
      have hmul := S.mul_mem hgmem hcancel
      have heq : td.localV g i * ((1 : td.G), (td.localV g i).2⁻¹) =
          (⟨td.hEdge q, Subgroup.subset_closure ⟨q, rfl⟩⟩, (1 : Multiplicative (ZMod 3))) := by
        refine Prod.ext ?_ ?_
        · simp [hgs]
        · simp
      rwa [heq] at hmul
  have hall_sheet : ∀ h : td.G, (h, (1 : Multiplicative (ZMod 3))) ∈ S := by
    rintro ⟨h, hh⟩
    induction hh using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨q, rfl⟩
      exact hgen_sheet q
    | one => exact S.one_mem
    | mul x y hx hy ihx ihy =>
      have heq : ((⟨x, hx⟩ : td.G), (1 : Multiplicative (ZMod 3))) * (⟨y, hy⟩, 1) =
          (⟨x * y, Subgroup.mul_mem _ hx hy⟩, 1) := Prod.ext (Subtype.ext rfl) (mul_one 1)
      exact heq ▸ S.mul_mem ihx ihy
    | inv x hx ihx =>
      have heq : ((⟨x, hx⟩ : td.G), (1 : Multiplicative (ZMod 3)))⁻¹ =
          (⟨x⁻¹, Subgroup.inv_mem _ hx⟩, 1) := Prod.ext (Subtype.ext rfl) inv_one
      exact heq ▸ S.inv_mem ihx
  intro ⟨h, c⟩
  have hm := S.mul_mem (hall_sheet h) (hpure_twist c)
  have heq : (h, (1 : Multiplicative (ZMod 3))) * ((1 : td.G), c) = (h, c) := by
    simp
  rw [heq] at hm
  exact hm

/-- Surjectivity of the local edge stabilizer action at any base edge `j`. -/
theorem localE_stab_surj (j : Q.Edge) :
    ∀ b : td.G × Multiplicative (ZMod 2),
      ∃ g : M.rubikGroup, (td.basePos g).2 j = j ∧ td.localE g j = b := by
  let S : Subgroup (td.G × Multiplicative (ZMod 2)) :=
    { carrier := { b | ∃ g : M.rubikGroup, (td.basePos g).2 j = j ∧ td.localE g j = b }
      one_mem' := ⟨1, by simp, td.localE_one j⟩
      mul_mem' := by
        rintro a b ⟨g₁, h1p, h1l⟩ ⟨g₂, h2p, h2l⟩
        refine ⟨g₁ * g₂, ?_, ?_⟩
        · rw [map_mul]; change (td.basePos g₁).2 ((td.basePos g₂).2 j) = j; rw [h2p, h1p]
        · rw [td.localE_mul, h2p, h1l, h2l]
      inv_mem' := by
        rintro a ⟨g, hgp, hgl⟩
        have hpinv : (td.basePos g).2⁻¹ j = j := by
          apply (td.basePos g).2.injective; rw [perm_apply_inv, hgp]
        refine ⟨g⁻¹, ?_, ?_⟩
        · rw [map_inv]; exact hpinv
        · rw [td.localE_inv, hpinv, hgl] }
  have hpure_flip : ∀ c : Multiplicative (ZMod 2), ((1 : td.G), c) ∈ S := by
    set q₀ := Quotient.out j
    have hq₀ : Q.edgeOf q₀ = j := Quotient.out_eq j
    have hret := td.threeStepReturn_edge_flip q₀
    rw [hq₀] at hret
    have h1 : ((1 : td.G), Multiplicative.ofAdd (1 : ZMod 2)) ∈ S := ⟨_, hret.1, hret.2⟩
    intro c
    obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective c
    rcases z with ⟨v, hv⟩
    interval_cases v
    · exact S.one_mem
    · exact h1
  have hgen_sheet : ∀ q : DQ, (⟨td.hEdge q, Subgroup.subset_closure ⟨q, rfl⟩⟩, (1 : Multiplicative (ZMod 2))) ∈ S := by
    intro q
    have hex_t : ∃ t ∈ td.T_sub, Q.vertexOf t = Q.vertexOf q := by
      rcases td.tree_conn.preconnected (Sum.inl (Q.vertexOf q)) (Sum.inr (Q.edgeOf q)) with ⟨w⟩
      cases w with
      | @cons _ _ _ hadj _ =>
        rcases hadj with ⟨t, ht, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact ⟨t, ht, (Sum.inl.inj h1).symm⟩
        · cases h2
    rcases hex_t with ⟨t, ht, hv_eq⟩
    rcases td.exists_edge_step_same_vertex hv_eq with ⟨gq, hgqp, hgqs⟩
    rcases td.treeWalk_edge_sheet_one j (Q.edgeOf t) with ⟨w₁, hw₁p, hw₁s⟩
    rcases td.treeWalk_edge_sheet_one (Q.edgeOf q) j with ⟨w₂, hw₂p, hw₂s⟩
    have hgqs' : (td.localE gq (Q.edgeOf t)).1 = ⟨td.hEdge q, Subgroup.subset_closure ⟨q, rfl⟩⟩ := by
      apply Subtype.ext
      rw [hgqs, td.tree_triv t ht]; simp
    let g := w₂ * (gq * w₁)
    have hgp : (td.basePos g).2 j = j := by
      simp only [g, map_mul]
      change (td.basePos w₂).2 ((td.basePos gq).2 ((td.basePos w₁).2 j)) = j
      rw [hw₁p, hgqp, hw₂p]
    have hgs : (td.localE g j).1 = ⟨td.hEdge q, Subgroup.subset_closure ⟨q, rfl⟩⟩ := by
      have hp1 : (td.basePos (gq * w₁)).2 j = Q.edgeOf q := by
        rw [map_mul]; change (td.basePos gq).2 ((td.basePos w₁).2 j) = _; rw [hw₁p, hgqp]
      rw [td.localE_mul w₂ (gq * w₁) j, hp1, td.localE_mul gq w₁ j, hw₁p]
      change (td.localE w₂ (Q.edgeOf q)).1 *
        ((td.localE gq (Q.edgeOf t)).1 * (td.localE w₁ j).1) = _
      rw [hw₂s, hgqs', hw₁s, one_mul, mul_one]
    have hgmem : td.localE g j ∈ S := ⟨g, hgp, rfl⟩
    have hcancel : ((1 : td.G), (td.localE g j).2⁻¹) ∈ S := hpure_flip _
    have hmul := S.mul_mem hgmem hcancel
    have heq : td.localE g j * ((1 : td.G), (td.localE g j).2⁻¹) =
        (⟨td.hEdge q, Subgroup.subset_closure ⟨q, rfl⟩⟩, (1 : Multiplicative (ZMod 2))) := by
      refine Prod.ext ?_ ?_
      · simp [hgs]
      · simp
    rwa [heq] at hmul
  have hall_sheet : ∀ h : td.G, (h, (1 : Multiplicative (ZMod 2))) ∈ S := by
    rintro ⟨h, hh⟩
    induction hh using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨q, rfl⟩
      exact hgen_sheet q
    | one => exact S.one_mem
    | mul x y hx hy ihx ihy =>
      have heq : ((⟨x, hx⟩ : td.G), (1 : Multiplicative (ZMod 2))) * (⟨y, hy⟩, 1) =
          (⟨x * y, Subgroup.mul_mem _ hx hy⟩, 1) := Prod.ext (Subtype.ext rfl) (mul_one 1)
      exact heq ▸ S.mul_mem ihx ihy
    | inv x hx ihx =>
      have heq : ((⟨x, hx⟩ : td.G), (1 : Multiplicative (ZMod 2)))⁻¹ =
          (⟨x⁻¹, Subgroup.inv_mem _ hx⟩, 1) := Prod.ext (Subtype.ext rfl) inv_one
      exact heq ▸ S.inv_mem ihx
  intro ⟨h, c⟩
  have hm := S.mul_mem (hall_sheet h) (hpure_flip c)
  have heq : (h, (1 : Multiplicative (ZMod 2))) * ((1 : td.G), c) = (h, c) := by
    simp
  rw [heq] at hm
  exact hm

end CoveringTransportData

/-! ### Base Map Combinatorics and Stabilizer Generation in `baseJointGroup Q` -/

section BaseStabilizers

variable {DQ : Type} [Fintype DQ] [DecidableEq DQ] (Q : OrientedCubicMap DQ)

lemma faceLength_le_card_vertex (F : Q.Face) : Q.faceLength F ≤ Nat.card Q.Vertex := by
  rw [← Q.card_support_turnVertex F, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact Finset.card_le_card (Finset.subset_univ _)

lemma faceLength_add_two_le_card_edge (h4 : 4 ≤ Nat.card Q.Vertex) (F : Q.Face) :
    Q.faceLength F + 2 ≤ Nat.card Q.Edge := by
  have hle := faceLength_le_card_vertex Q F
  have h32 := Q.three_mul_vertex_eq_two_mul_edge
  omega

lemma exists_nonHamiltonian_face (hf4 : 4 ≤ Nat.card Q.Face) :
    ∃ F : Q.Face, Q.faceLength F < Nat.card Q.Vertex := by
  by_contra h
  push Not at h
  have hsum : Nat.card Q.Face * Nat.card Q.Vertex ≤ ∑ F : Q.Face, Q.faceLength F := by
    calc Nat.card Q.Face * Nat.card Q.Vertex
        = ∑ _ : Q.Face, Nat.card Q.Vertex := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ ∑ F : Q.Face, Q.faceLength F := Finset.sum_le_sum fun F _ => h F
  rw [Q.sum_faceLength, Q.card_darts_eq_three_mul_vertex] at hsum
  have hvpos : 0 < Nat.card Q.Vertex := Nat.card_pos_iff.mpr ⟨Q.nonempty_vertex, inferInstance⟩
  have hle3 : Nat.card Q.Face ≤ 3 := by
    have := Nat.le_of_mul_le_mul_right (by linarith : Nat.card Q.Face * Nat.card Q.Vertex ≤ 3 * Nat.card Q.Vertex) hvpos
    exact this
  omega

lemma exists_even_face_miss_two (hf4 : 4 ≤ Nat.card Q.Face)
    (heven : ∃ F : Q.Face, Even (Q.faceLength F)) :
    ∃ F₀ : Q.Face, Even (Q.faceLength F₀) ∧ Q.faceLength F₀ + 2 ≤ Nat.card Q.Vertex := by
  rcases heven with ⟨F₁, hF₁ev⟩
  have hVev := Q.even_card_vertex
  by_cases hlt : Q.faceLength F₁ < Nat.card Q.Vertex
  · rcases hF₁ev with ⟨a, ha⟩
    rcases hVev with ⟨b, hb⟩
    exact ⟨F₁, ⟨a, ha⟩, by omega⟩
  · have hham : Q.faceLength F₁ = Nat.card Q.Vertex :=
      le_antisymm (faceLength_le_card_vertex Q F₁) (by omega)
    rcases exists_nonHamiltonian_face Q hf4 with ⟨F₂, hF₂lt⟩
    have hne : F₁ ≠ F₂ := fun h => by rw [h] at hham; omega
    have hF₁_all : ∀ v : Q.Vertex, ∃ q : DQ, Q.vertexOf q = v ∧ Q.faceOf q = F₁ := by
      intro v
      have hsupp_eq : (Q.turnVertex F₁).support = Finset.univ := by
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        rw [Q.card_support_turnVertex F₁, hham, Finset.card_univ, Nat.card_eq_fintype_card]
      have hmov : Q.turnVertex F₁ v ≠ v := by
        rw [← Equiv.Perm.mem_support, hsupp_eq]; exact Finset.mem_univ v
      refine Quotient.inductionOn v (fun d hmov => ?_) hmov
      have hon : Q.faceOf d = F₁ ∨ Q.faceOf (Q.rot.symm d) = F₁ ∨ Q.faceOf (Q.rot d) = F₁ := by
        by_contra h; push Not at h
        exact hmov (Q.turnVertex_apply_of_not_on_face h.1 h.2.1 h.2.2)
      rcases hon with h | h | h
      · exact ⟨d, rfl, h⟩
      · exact ⟨Q.rot.symm d, Q.vertexOf_rot_symm d, h⟩
      · exact ⟨Q.rot d, Q.vertexOf_rot d, h⟩
    have halt : ∀ q : DQ, Q.faceOf q = F₂ →
        (Q.faceOf (Q.rev (Q.faceNext q)) = F₁ ↔ Q.faceOf (Q.rev q) ≠ F₁) := by
      intro q hq
      have hfn_rev : ∀ r : DQ, Q.faceOf (Q.rev r) = Q.faceOf (Q.rot r) := by
        intro r
        have h : Q.faceNext (Q.rev r) = Q.rot r := by
          rw [Q.faceNext_eq_rot_mul_rev]; change Q.rot (Q.rev (Q.rev r)) = _; rw [Q.rev_apply_rev]
        rw [← Q.faceOf_faceNext' (Q.rev r), h]
      set q1 := Q.faceNext q
      have hq1_face : Q.faceOf q1 = F₂ := by rw [Q.faceOf_faceNext', hq]
      have hv_eq : Q.vertexOf (Q.rev q) = Q.vertexOf q1 :=
        (Q.vertexOf_faceNext_eq_vertexOf_rev q).symm
      have hrot_rev : Q.rot (Q.rev q) = q1 := by
        dsimp only [q1]; rw [Q.faceNext_eq_rot_mul_rev]; rfl
      have hv_rot : Q.vertexOf (Q.rot q1) = Q.vertexOf q1 := Q.vertexOf_rot q1
      have hne_pair : Q.faceOf (Q.rev q) ≠ Q.faceOf (Q.rot q1) := by
        intro heq
        have hd_eq : Q.rev q = Q.rot q1 :=
          Q.distinct_vertex_face' (hv_eq.trans hv_rot.symm) heq
        have h1 : Q.rot (Q.rev q) = Q.rot (Q.rot q1) := congrArg Q.rot hd_eq
        rw [hrot_rev] at h1
        exact Q.rot_sq_ne q1 h1.symm
      rcases hF₁_all (Q.vertexOf q1) with ⟨r, hrv, hrf⟩
      rw [eq_comm, Q.vertexOf_eq_iff] at hrv
      have hrev_eq : Q.rot (Q.rot q1) = Q.rev q := by
        rw [← hrot_rev, Q.rot_apply_rot_apply_rot]
      have h3faces : Q.faceOf (Q.rev q) = F₁ ∨ Q.faceOf (Q.rot q1) = F₁ := by
        rcases hrv with rfl | rfl | rfl
        · exact absurd (hq1_face.symm.trans hrf) hne.symm
        · exact Or.inr hrf
        · rw [hrev_eq] at hrf; exact Or.inl hrf
      rw [hfn_rev q1]
      constructor
      · intro h1 h2; exact hne_pair (h2.trans h1.symm)
      · intro h2
        rcases h3faces with h | h
        · exact absurd h h2
        · exact h
    let S : Finset DQ := Finset.univ.filter fun q : DQ => Q.faceOf q = F₂
    let S₁ : Finset DQ := S.filter fun q : DQ => Q.faceOf (Q.rev q) = F₁
    let S₂ : Finset DQ := S.filter fun q : DQ => Q.faceOf (Q.rev q) ≠ F₁
    have hcard_eq : S₁.card = S₂.card := by
      refine Finset.card_bij (fun q _ => Q.faceNext q) ?_ ?_ ?_
      · intro q hq
        simp only [S₁, S₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        refine ⟨by rw [Q.faceOf_faceNext', hq.1], ?_⟩
        intro h1; exact (halt q hq.1).mp h1 hq.2
      · intro q₁ _ q₂ _ h; exact Q.faceNext.injective h
      · intro q hq
        simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hprev_f : Q.faceOf (Q.faceNext.symm q) = F₂ := by rw [Q.faceOf_faceNext_symm', hq.1]
        refine ⟨Q.faceNext.symm q, ?_, Equiv.apply_symm_apply _ _⟩
        simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hprev_f, ?_⟩
        by_contra hnot
        have := (halt (Q.faceNext.symm q) hprev_f).mpr hnot
        rw [Equiv.apply_symm_apply] at this
        exact hq.2 this
    have hF₂ev : Even (Q.faceLength F₂) := by
      have hunion : S = S₁ ∪ S₂ := by
        ext q; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        simp only [S₁, S₂, Finset.mem_filter] at h1 h2
        exact h2.2 h1.2
      have hlen : Q.faceLength F₂ = S₁.card + S₁.card := by
        change S.card = S₁.card + S₁.card
        rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
      exact ⟨S₁.card, hlen⟩
    rcases hF₂ev with ⟨a, ha⟩
    rcases hVev with ⟨b, hb⟩
    exact ⟨F₂, ⟨a, ha⟩, by omega⟩

lemma all_odd_four_or_eight (h4 : 4 ≤ Nat.card Q.Vertex)
    (hodd : ∀ F : Q.Face, Odd (Q.faceLength F)) :
    Nat.card Q.Vertex = 4 ∨ 8 ≤ Nat.card Q.Vertex := by
  have hVev := Q.even_card_vertex
  by_contra h
  push Not at h
  have h6 : Nat.card Q.Vertex = 6 := by rcases hVev with ⟨k, hk⟩; omega
  have hE9 : Nat.card Q.Edge = 9 := by have := Q.three_mul_vertex_eq_two_mul_edge; omega
  have hD18 : Nat.card DQ = 18 := by have := Q.card_darts_eq_three_mul_vertex; omega
  have hpar := Q.euler_parity
  rw [h6, hE9] at hpar
  have hFodd : Nat.card Q.Face % 2 = 1 := by rcases hpar with ⟨k, hk⟩; omega
  have hsum_mod : (∑ F : Q.Face, Q.faceLength F) % 2 = (∑ _ : Q.Face, (1 : ℕ)) % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun F _ => ?_
    rcases hodd F with ⟨k, hk⟩; omega
  rw [Q.sum_faceLength, hD18, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, hFodd] at hsum_mod
  omega

lemma all_odd_eight_exists_face_miss_three (hf4 : 4 ≤ Nat.card Q.Face)
    (h8 : 8 ≤ Nat.card Q.Vertex) (hodd : ∀ F : Q.Face, Odd (Q.faceLength F)) :
    ∃ F₀ : Q.Face, Q.faceLength F₀ + 3 ≤ Nat.card Q.Vertex := by
  have hne : (Finset.univ : Finset Q.Face).Nonempty := ⟨Q.nonempty_face.some, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ Q.faceLength hne with ⟨F₀, _, hmin⟩
  have hsum : Nat.card Q.Face * Q.faceLength F₀ ≤ 3 * Nat.card Q.Vertex := by
    calc Nat.card Q.Face * Q.faceLength F₀
        = ∑ _ : Q.Face, Q.faceLength F₀ := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ ∑ F : Q.Face, Q.faceLength F := Finset.sum_le_sum fun F _ => hmin F (Finset.mem_univ F)
      _ = 3 * Nat.card Q.Vertex := by rw [Q.sum_faceLength, Q.card_darts_eq_three_mul_vertex]
  have h4le : 4 * Q.faceLength F₀ ≤ 3 * Nat.card Q.Vertex := by
    calc 4 * Q.faceLength F₀ ≤ Nat.card Q.Face * Q.faceLength F₀ := Nat.mul_le_mul_right _ hf4
      _ ≤ 3 * Nat.card Q.Vertex := hsum
  have hVev := Q.even_card_vertex
  rcases hodd F₀ with ⟨a, ha⟩
  rcases hVev with ⟨b, hb⟩
  exact ⟨F₀, by omega⟩

lemma all_odd_four_props (hV4 : Nat.card Q.Vertex = 4)
    (hodd : ∀ F : Q.Face, Odd (Q.faceLength F)) :
    Nat.card Q.Edge = 6 ∧ Nat.card Q.Face = 4 ∧ ∀ F : Q.Face, Q.faceLength F = 3 := by
  have hE6 : Nat.card Q.Edge = 6 := by have := Q.three_mul_vertex_eq_two_mul_edge; omega
  have hD12 : Nat.card DQ = 12 := by have := Q.card_darts_eq_three_mul_vertex; omega
  have hlen3 : ∀ F : Q.Face, Q.faceLength F = 3 := by
    intro F
    have h2 := Q.two_le_faceLength F
    have h4 := faceLength_le_card_vertex Q F
    rcases hodd F with ⟨k, hk⟩
    omega
  have hF4 : Nat.card Q.Face = 4 := by
    have hsum := Q.sum_faceLength
    rw [hD12] at hsum
    have h3 : ∑ F : Q.Face, Q.faceLength F = 3 * Nat.card Q.Face := by
      simp only [hlen3, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Nat.card_eq_fintype_card, mul_comm]
    omega
  exact ⟨hE6, hF4, hlen3⟩

/-! ### Restriction of Stabilizer Permutations and Normal Generation -/

/-- Subgroup of permutations fixing every element where `¬ P`. -/
def permFixing {α : Type*} (P : α → Prop) : Subgroup (Equiv.Perm α) where
  carrier := { σ | ∀ x, ¬ P x → σ x = x }
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} ha hb x hx => by
    change a (b x) = x; rw [hb x hx, ha x hx]
  inv_mem' := fun {a} ha x hx => by
    apply a.injective; rw [perm_apply_inv, ha x hx]

/-- Restriction isomorphism from permutations fixing `¬ P` to permutations of `{ x // P x }`. -/
noncomputable def permRestrictEquiv {α : Type*} [DecidableEq α] (P : α → Prop) :
    permFixing P ≃* Equiv.Perm { x : α // P x } where
  toFun σ :=
    { toFun := fun x => ⟨σ.1 x.1, by
        by_contra h
        have hfix := σ.2 (σ.1 x.1) h
        have heq := σ.1.injective hfix
        exact h (heq.symm ▸ x.2)⟩
      invFun := fun x => ⟨σ.1⁻¹ x.1, by
        by_contra h
        have hfix := σ.2 (σ.1⁻¹ x.1) h
        rw [perm_apply_inv] at hfix
        exact h (hfix ▸ x.2)⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (perm_inv_apply σ.1 x)
      right_inv := fun ⟨x, _⟩ => Subtype.ext (perm_apply_inv σ.1 x) }
  invFun τ :=
    ⟨{ toFun := fun x => if hx : P x then (τ ⟨x, hx⟩).1 else x
       invFun := fun x => if hx : P x then (τ⁻¹ ⟨x, hx⟩).1 else x
       left_inv := fun x => by
         by_cases hx : P x
         · simp only [hx, ↓reduceDIte]
           have hp : P (τ ⟨x, hx⟩).1 := (τ ⟨x, hx⟩).2
           simp only [hp, ↓reduceDIte, Subtype.coe_eta]
           exact congrArg Subtype.val (perm_inv_apply τ ⟨x, hx⟩)
         · simp only [hx, ↓reduceDIte]
       right_inv := fun x => by
         by_cases hx : P x
         · simp only [hx, ↓reduceDIte]
           have hp : P (τ⁻¹ ⟨x, hx⟩).1 := (τ⁻¹ ⟨x, hx⟩).2
           simp only [hp, ↓reduceDIte, Subtype.coe_eta]
           exact congrArg Subtype.val (perm_apply_inv τ ⟨x, hx⟩)
         · simp only [hx, ↓reduceDIte] },
     fun x hx => by
       change (if hx' : P x then (τ ⟨x, hx'⟩).1 else x) = x
       simp only [hx, ↓reduceDIte]⟩
  left_inv σ := by
    apply Subtype.ext; apply Equiv.Perm.ext; intro x
    change (if hx : P x then σ.1 x else x) = σ.1 x
    by_cases hx : P x
    · simp only [hx, ↓reduceDIte]
    · simp only [hx, ↓reduceDIte]; exact (σ.2 x hx).symm
  right_inv τ := by
    apply Equiv.Perm.ext; rintro ⟨x, hx⟩
    apply Subtype.ext
    change (if hx' : P x then (τ ⟨x, hx'⟩).1 else x) = (τ ⟨x, hx⟩).1
    simp only [hx, ↓reduceDIte]
  map_mul' _ _ := by
    apply Equiv.Perm.ext; rintro ⟨x, hx⟩; rfl

lemma sign_permRestrictEquiv_symm {α : Type*} [Fintype α] [DecidableEq α] (P : α → Prop)
    [Fintype { x : α // P x }] (τ : Equiv.Perm { x : α // P x }) :
    Equiv.Perm.sign ((permRestrictEquiv P).symm τ).1 = Equiv.Perm.sign τ := by
  induction τ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap f a b hab ih =>
    have hmul : ((permRestrictEquiv P).symm (f * Equiv.swap a b)).1 =
        ((permRestrictEquiv P).symm f).1 * ((permRestrictEquiv P).symm (Equiv.swap a b)).1 := by
      rw [map_mul]; rfl
    have hswap : ((permRestrictEquiv P).symm (Equiv.swap a b)).1 = Equiv.swap a.1 b.1 := by
      apply Equiv.Perm.ext; intro x
      change (if hx : P x then (Equiv.swap a b ⟨x, hx⟩).1 else x) = Equiv.swap a.1 b.1 x
      by_cases hx : P x
      · simp only [hx, ↓reduceDIte]
        by_cases hxa : x = a.1
        · have heq : (⟨x, hx⟩ : { x : α // P x }) = a := Subtype.ext hxa
          rw [heq, Equiv.swap_apply_left, hxa, Equiv.swap_apply_left]
        · by_cases hxb : x = b.1
          · have heq : (⟨x, hx⟩ : { x : α // P x }) = b := Subtype.ext hxb
            rw [heq, Equiv.swap_apply_right, hxb, Equiv.swap_apply_right]
          · have h1 : (⟨x, hx⟩ : { x : α // P x }) ≠ a := fun h => hxa (congrArg Subtype.val h)
            have h2 : (⟨x, hx⟩ : { x : α // P x }) ≠ b := fun h => hxb (congrArg Subtype.val h)
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      · simp only [hx, ↓reduceDIte]
        have h1 : x ≠ a.1 := fun h => hx (h ▸ a.2)
        have h2 : x ≠ b.1 := fun h => hx (h ▸ b.2)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hab1 : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    rw [hmul, map_mul, map_mul, ih, hswap, Equiv.Perm.sign_swap hab1, Equiv.Perm.sign_swap hab]

lemma sign_permRestrictEquiv {α : Type*} [Fintype α] [DecidableEq α] (P : α → Prop)
    [Fintype { x : α // P x }] (σ : permFixing P) :
    Equiv.Perm.sign (permRestrictEquiv P σ) = Equiv.Perm.sign σ.1 := by
  have h := sign_permRestrictEquiv_symm P (permRestrictEquiv P σ)
  rw [(permRestrictEquiv P).symm_apply_apply] at h
  exact h.symm

/-- Equal-parity subgroup of `Perm U × Perm W`. -/
def equalParitySubgroup (U W : Type*) [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] :
    Subgroup (Equiv.Perm U × Equiv.Perm W) where
  carrier := { p | Equiv.Perm.sign p.1 = Equiv.Perm.sign p.2 }
  one_mem' := by simp
  mul_mem' := fun ha hb => by
    change Equiv.Perm.sign _ = Equiv.Perm.sign _ at ha hb ⊢
    simp [map_mul, ha, hb]
  inv_mem' := fun ha => by
    change Equiv.Perm.sign _ = Equiv.Perm.sign _ at ha ⊢
    simp [map_inv, ha]

private lemma equalParity_factor_alt {U W : Type*} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W]
    (hU2 : 2 ≤ Fintype.card U)
    {N : Subgroup (Equiv.Perm U × Equiv.Perm W)}
    (hnorm : ∀ p ∈ equalParitySubgroup U W, ∀ n ∈ N, p * n * p⁻¹ ∈ N)
    {σ₀ : Equiv.Perm U} {τ₀ : Equiv.Perm W}
    (hmem₀ : (σ₀, τ₀) ∈ N) (hodd : Equiv.Perm.sign σ₀ = -1) :
    ∀ a ∈ alternatingGroup U, (a, (1 : Equiv.Perm W)) ∈ N := by
  let M : Subgroup (Equiv.Perm U) :=
    { carrier := { a | a ∈ alternatingGroup U ∧ (a, (1 : Equiv.Perm W)) ∈ N }
      one_mem' := ⟨(alternatingGroup U).one_mem, N.one_mem⟩
      mul_mem' := fun ha hb => ⟨(alternatingGroup U).mul_mem ha.1 hb.1, by
        simpa using N.mul_mem ha.2 hb.2⟩
      inv_mem' := fun ha => ⟨(alternatingGroup U).inv_mem ha.1, by
        simpa using N.inv_mem ha.2⟩ }
  have hMnorm : ∀ g ∈ alternatingGroup U, ∀ n ∈ M, g * n * g⁻¹ ∈ M := by
    intro g hg n hn
    refine ⟨(alternatingGroup U).mul_mem ((alternatingGroup U).mul_mem hg hn.1)
      ((alternatingGroup U).inv_mem hg), ?_⟩
    have hgE : (g, (1 : Equiv.Perm W)) ∈ equalParitySubgroup U W := by
      change Equiv.Perm.sign g = Equiv.Perm.sign (1 : Equiv.Perm W)
      rw [Equiv.Perm.mem_alternatingGroup.mp hg, map_one]
    have hconj := hnorm (g, 1) hgE (n, 1) hn.2
    simpa using hconj
  have hMcomm : ∀ a ∈ alternatingGroup U, σ₀ * a * σ₀⁻¹ * a⁻¹ ∈ M := by
    intro a ha
    have haE : (a, (1 : Equiv.Perm W)) ∈ equalParitySubgroup U W := by
      change Equiv.Perm.sign a = Equiv.Perm.sign (1 : Equiv.Perm W)
      rw [Equiv.Perm.mem_alternatingGroup.mp ha, map_one]
    have hcomm : (σ₀, τ₀) * ((a, 1) * (σ₀, τ₀)⁻¹ * (a, 1)⁻¹) ∈ N :=
      N.mul_mem hmem₀ (hnorm (a, 1) haE _ (N.inv_mem hmem₀))
    have heq : (σ₀, τ₀) * ((a, (1 : Equiv.Perm W)) * (σ₀, τ₀)⁻¹ * (a, 1)⁻¹) =
        (σ₀ * a * σ₀⁻¹ * a⁻¹, 1) := by
      refine Prod.ext (by simp [mul_assoc]) (by simp)
    rw [heq] at hcomm
    refine ⟨?_, hcomm⟩
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_mul, map_inv, map_inv,
      Equiv.Perm.mem_alternatingGroup.mp ha, hodd]
    simp
  have hAltLe : alternatingGroup U ≤ M := by
    by_cases h2 : Fintype.card U = 2
    · rw [alternatingGroup_eq_bot_of_card_le_two (by omega)]; exact bot_le
    · by_cases h3 : Fintype.card U = 3
      · rcases exists_commutator_threeCycle_card3 h3 hodd with
          ⟨c, x, y, z, hcA, hxy, hyz, hxz, hceq⟩
        have hmem := hMcomm c hcA
        rw [hceq] at hmem
        exact alternatingGroup_le_of_normal_threeCycle hMnorm hxy hyz hxz hmem
      · by_cases h4 : Fintype.card U = 4
        · rcases exists_commutator_threeCycle_card4 h4 hodd with
            ⟨c, x, y, z, hcA, hxy, hyz, hxz, hceq⟩
          have hmem := hMcomm c hcA
          rw [hceq] at hmem
          exact alternatingGroup_le_of_normal_threeCycle hMnorm hxy hyz hxz hmem
        · have h5 : 5 ≤ Fintype.card U := by omega
          have hσne : σ₀ ≠ 1 := fun h => by rw [h, map_one] at hodd; simp at hodd
          rcases exists_commutator_ne_one_of_ne_one (by omega) hσne with ⟨a, haA, hne⟩
          have hMle : M ≤ alternatingGroup U := fun _ h => h.1
          exact alternatingGroup_le_of_normal_nontrivial h5 hMle hMnorm
            (hMcomm a haA) hne
  intro a ha
  exact (hAltLe ha).2

lemma equalParity_normal_eq_top_of_odd_pair {U W : Type*} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W]
    (hU2 : 2 ≤ Fintype.card U) (hW2 : 2 ≤ Fintype.card W)
    {N : Subgroup (Equiv.Perm U × Equiv.Perm W)}
    (hNle : N ≤ equalParitySubgroup U W)
    (hnorm : ∀ p ∈ equalParitySubgroup U W, ∀ n ∈ N, p * n * p⁻¹ ∈ N)
    {σ₀ : Equiv.Perm U} {τ₀ : Equiv.Perm W}
    (hmem₀ : (σ₀, τ₀) ∈ N) (hodd : Equiv.Perm.sign σ₀ = -1) :
    N = equalParitySubgroup U W := by
  have hoddW : Equiv.Perm.sign τ₀ = -1 := by
    have heq : Equiv.Perm.sign σ₀ = Equiv.Perm.sign τ₀ := hNle hmem₀
    rw [← heq, hodd]
  have hU : ∀ a ∈ alternatingGroup U, (a, (1 : Equiv.Perm W)) ∈ N :=
    equalParity_factor_alt hU2 hnorm hmem₀ hodd
  have hW : ∀ b ∈ alternatingGroup W, ((1 : Equiv.Perm U), b) ∈ N := by
    let swapProd : (Equiv.Perm U × Equiv.Perm W) ≃* (Equiv.Perm W × Equiv.Perm U) :=
      MulEquiv.prodComm
    let N' : Subgroup (Equiv.Perm W × Equiv.Perm U) := N.map swapProd.toMonoidHom
    have hN'norm : ∀ p ∈ equalParitySubgroup W U, ∀ n ∈ N', p * n * p⁻¹ ∈ N' := by
      rintro ⟨w₁, u₁⟩ hp _ ⟨⟨u₂, w₂⟩, hmem, rfl⟩
      refine ⟨(u₁, w₁) * (u₂, w₂) * (u₁, w₁)⁻¹, hnorm (u₁, w₁) hp.symm (u₂, w₂) hmem, rfl⟩
    have hmem₀' : (τ₀, σ₀) ∈ N' := ⟨(σ₀, τ₀), hmem₀, rfl⟩
    have hres := equalParity_factor_alt hW2 hN'norm hmem₀' hoddW
    intro b hb
    rcases hres b hb with ⟨⟨u, w⟩, hmem, heq⟩
    have hu : u = 1 := congrArg Prod.snd heq
    have hw : w = b := congrArg Prod.fst heq
    subst hu; subst hw; exact hmem
  apply le_antisymm hNle
  rintro ⟨σ, τ⟩ hp
  have hsg : Equiv.Perm.sign σ = Equiv.Perm.sign τ := hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · have h2 : Equiv.Perm.sign τ = 1 := hsg.symm.trans h1
    have hprod := N.mul_mem (hU σ (Equiv.Perm.mem_alternatingGroup.mpr h1))
      (hW τ (Equiv.Perm.mem_alternatingGroup.mpr h2))
    simpa using hprod
  · have h2 : Equiv.Perm.sign τ = -1 := hsg.symm.trans h1
    have h1' : σ₀⁻¹ * σ ∈ alternatingGroup U := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hodd, h1]; simp
    have h2' : τ₀⁻¹ * τ ∈ alternatingGroup W := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hoddW, h2]; simp
    have hprod := N.mul_mem hmem₀ (N.mul_mem (hU _ h1') (hW _ h2'))
    have heq : (σ₀, τ₀) * ((σ₀⁻¹ * σ, (1 : Equiv.Perm W)) * ((1 : Equiv.Perm U), τ₀⁻¹ * τ)) = (σ, τ) := by
      refine Prod.ext (by simp [← mul_assoc]) (by simp [← mul_assoc])
    rwa [heq] at hprod

lemma altProd_second_factor_le {U W : Type*} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W]
    (hW5 : 5 ≤ Fintype.card W)
    {N : Subgroup (Equiv.Perm U × Equiv.Perm W)}
    (hNle : N ≤ (alternatingGroup U).prod (alternatingGroup W))
    (hnorm : ∀ p ∈ (alternatingGroup U).prod (alternatingGroup W), ∀ n ∈ N, p * n * p⁻¹ ∈ N)
    {σ₀ : Equiv.Perm U} {τ₀ : Equiv.Perm W}
    (hmem₀ : (σ₀, τ₀) ∈ N) (hτne : τ₀ ≠ 1) :
    ∀ b ∈ alternatingGroup W, ((1 : Equiv.Perm U), b) ∈ N := by
  let M : Subgroup (Equiv.Perm W) :=
    { carrier := { b | b ∈ alternatingGroup W ∧ ((1 : Equiv.Perm U), b) ∈ N }
      one_mem' := ⟨(alternatingGroup W).one_mem, N.one_mem⟩
      mul_mem' := fun ha hb => ⟨(alternatingGroup W).mul_mem ha.1 hb.1, by
        simpa using N.mul_mem ha.2 hb.2⟩
      inv_mem' := fun ha => ⟨(alternatingGroup W).inv_mem ha.1, by
        simpa using N.inv_mem ha.2⟩ }
  have hMnorm : ∀ g ∈ alternatingGroup W, ∀ n ∈ M, g * n * g⁻¹ ∈ M := by
    intro g hg n hn
    refine ⟨(alternatingGroup W).mul_mem ((alternatingGroup W).mul_mem hg hn.1)
      ((alternatingGroup W).inv_mem hg), ?_⟩
    have hgP : ((1 : Equiv.Perm U), g) ∈ (alternatingGroup U).prod (alternatingGroup W) :=
      Subgroup.mem_prod.mpr ⟨(alternatingGroup U).one_mem, hg⟩
    simpa using hnorm (1, g) hgP (1, n) hn.2
  rcases exists_commutator_ne_one_of_ne_one (by omega) hτne with ⟨b, hbA, hne⟩
  have hbP : ((1 : Equiv.Perm U), b) ∈ (alternatingGroup U).prod (alternatingGroup W) :=
    Subgroup.mem_prod.mpr ⟨(alternatingGroup U).one_mem, hbA⟩
  have hcomm : (σ₀, τ₀) * (((1 : Equiv.Perm U), b) * (σ₀, τ₀)⁻¹ * ((1 : Equiv.Perm U), b)⁻¹) ∈ N :=
    N.mul_mem hmem₀ (hnorm (1, b) hbP _ (N.inv_mem hmem₀))
  have heq : (σ₀, τ₀) * (((1 : Equiv.Perm U), b) * (σ₀, τ₀)⁻¹ * ((1 : Equiv.Perm U), b)⁻¹) =
      (1, τ₀ * b * τ₀⁻¹ * b⁻¹) := by
    refine Prod.ext (by simp) (by simp [mul_assoc])
  rw [heq] at hcomm
  have hτ₀A : τ₀ ∈ alternatingGroup W := (Subgroup.mem_prod.mp (hNle hmem₀)).2
  have hMmem : τ₀ * b * τ₀⁻¹ * b⁻¹ ∈ M :=
    ⟨(alternatingGroup W).mul_mem
      ((alternatingGroup W).mul_mem ((alternatingGroup W).mul_mem hτ₀A hbA)
        ((alternatingGroup W).inv_mem hτ₀A))
      ((alternatingGroup W).inv_mem hbA), hcomm⟩
  have hMle : M ≤ alternatingGroup W := fun _ h => h.1
  have htop := alternatingGroup_le_of_normal_nontrivial hW5 hMle hMnorm hMmem hne
  intro x hx
  exact (htop hx).2

lemma altProd_first_factor_le {U W : Type*} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W]
    (hU5 : 5 ≤ Fintype.card U)
    {N : Subgroup (Equiv.Perm U × Equiv.Perm W)}
    (hNle : N ≤ (alternatingGroup U).prod (alternatingGroup W))
    (hnorm : ∀ p ∈ (alternatingGroup U).prod (alternatingGroup W), ∀ n ∈ N, p * n * p⁻¹ ∈ N)
    {σ₀ : Equiv.Perm U} {τ₀ : Equiv.Perm W}
    (hmem₀ : (σ₀, τ₀) ∈ N) (hσne : σ₀ ≠ 1) :
    ∀ a ∈ alternatingGroup U, (a, (1 : Equiv.Perm W)) ∈ N := by
  let swapProd : (Equiv.Perm U × Equiv.Perm W) ≃* (Equiv.Perm W × Equiv.Perm U) :=
    MulEquiv.prodComm
  let N' : Subgroup (Equiv.Perm W × Equiv.Perm U) := N.map swapProd.toMonoidHom
  have hN'le : N' ≤ (alternatingGroup W).prod (alternatingGroup U) := by
    rintro _ ⟨⟨u, w⟩, hmem, rfl⟩
    have hp := Subgroup.mem_prod.mp (hNle hmem)
    exact Subgroup.mem_prod.mpr ⟨hp.2, hp.1⟩
  have hN'norm : ∀ p ∈ (alternatingGroup W).prod (alternatingGroup U), ∀ n ∈ N', p * n * p⁻¹ ∈ N' := by
    rintro ⟨w₁, u₁⟩ hp _ ⟨⟨u₂, w₂⟩, hmem, rfl⟩
    have hp' := Subgroup.mem_prod.mp hp
    refine ⟨(u₁, w₁) * (u₂, w₂) * (u₁, w₁)⁻¹,
      hnorm (u₁, w₁) (Subgroup.mem_prod.mpr ⟨hp'.2, hp'.1⟩) (u₂, w₂) hmem, rfl⟩
  have hres := altProd_second_factor_le hU5 hN'le hN'norm ⟨(σ₀, τ₀), hmem₀, rfl⟩ hσne
  intro a ha
  rcases hres a ha with ⟨⟨u, w⟩, hmem, heq⟩
  have hu : u = a := congrArg Prod.snd heq
  have hw : w = 1 := congrArg Prod.fst heq
  subst hu; subst hw; exact hmem

private lemma permThreeCycle_of_isCycle_card3 {α : Type*} [Fintype α] [DecidableEq α]
    {p : Equiv.Perm α} (hcyc : p.IsCycle) (hcard : p.support.card = 3) :
    ∃ x y z : α, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ p = permThreeCycle x y z := by
  rcases hcyc with ⟨x, hpx, hsame⟩
  set y := p x with hy_def
  have hxy : x ≠ y := hpx.symm
  have hx_supp : x ∈ p.support := Equiv.Perm.mem_support.mpr hpx
  have hy_supp : y ∈ p.support := by
    rw [Equiv.Perm.mem_support]; intro h; exact hxy (p.injective (hy_def.trans h.symm))
  have hlt : ({x, y} : Finset α).card < p.support.card := by rw [Finset.card_pair hxy]; omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨z, hz_supp, hzxy⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzxy
  have hxz : x ≠ z := Ne.symm hzxy.1
  have hyz : y ≠ z := Ne.symm hzxy.2
  have hsupp : p.support = {x, y, z} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]; omega
  have hpy : p y = z := by
    have hmem : p y ∈ p.support := by
      rw [Equiv.Perm.mem_support]; intro h; exact Equiv.Perm.mem_support.mp hy_supp (p.injective h)
    rw [hsupp] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exfalso
      have hz_sc : p.SameCycle x z := hsame (Equiv.Perm.mem_support.mp hz_supp)
      rcases sameCycle_exists_nat_pow hz_sc with ⟨n, hn⟩
      have hpow : ∀ m : ℕ, (p ^ m) x = x ∨ (p ^ m) x = y := by
        intro m
        induction m with
        | zero => exact Or.inl rfl
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with hm | hm
          · rw [hm]; exact Or.inr rfl
          · rw [hm, h]; exact Or.inl rfl
      rcases hpow n with h1 | h1
      · exact hzxy.1 (hn.symm.trans h1)
      · exact hzxy.2 (hn.symm.trans h1)
    · exfalso; exact hxy (p.injective (hy_def.trans h.symm))
    · exact h
  have hpz : p z = x := by
    have hmem : p z ∈ p.support := by
      rw [Equiv.Perm.mem_support]; intro h; exact Equiv.Perm.mem_support.mp hz_supp (p.injective h)
    rw [hsupp] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact h
    · exfalso; exact hzxy.1 (p.injective (h.trans hy_def))
    · exfalso; exact hzxy.2 (p.injective (h.trans hpy.symm))
  refine ⟨x, y, z, hxy, hyz, hxz, ?_⟩
  ext w
  by_cases hwx : w = x
  · rw [hwx, permThreeCycle_apply_fst hxy hxz]
  · by_cases hwy : w = y
    · rw [hwy, hpy, permThreeCycle_apply_snd hxz hyz]
    · by_cases hwz : w = z
      · rw [hwz, hpz, permThreeCycle_apply_thd]
      · have hwns : w ∉ p.support := by rw [hsupp]; simp [hwx, hwy, hwz]
        rw [Equiv.Perm.notMem_support.mp hwns, permThreeCycle_apply_other hwx hwy hwz]

/-- Pointwise stabilizer in `baseJointGroup Q` fixing a vertex predicate `PV` and edge predicate `PE`
(i.e. moving only points where `PV`/`PE` hold). -/
noncomputable def baseStab (PV : Q.Vertex → Prop) (PE : Q.Edge → Prop) :
    Subgroup (Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge) :=
  baseJointGroup Q ⊓
    { carrier := { p | (∀ i, ¬ PV i → p.1 i = i) ∧ (∀ j, ¬ PE j → p.2 j = j) }
      one_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      mul_mem' := fun {a b} ha hb =>
        ⟨fun i hi => by change a.1 (b.1 i) = i; rw [hb.1 i hi, ha.1 i hi],
         fun j hj => by change a.2 (b.2 j) = j; rw [hb.2 j hj, ha.2 j hj]⟩
      inv_mem' := fun {a} ha =>
        ⟨fun i hi => by apply a.1.injective; rw [Prod.fst_inv, perm_apply_inv, ha.1 i hi],
         fun j hj => by apply a.2.injective; rw [Prod.snd_inv, perm_apply_inv, ha.2 j hj]⟩ }

/-- Subgroup of `baseStab Q PV PE` generated by all `baseJointGroup Q`-conjugates of face turns
that lie in `baseStab Q PV PE` (i.e. miss the fixed slots). -/
noncomputable def baseAvoid (PV : Q.Vertex → Prop) (PE : Q.Edge → Prop) :
    Subgroup (Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge) :=
  Subgroup.closure
    { x | x ∈ baseStab Q PV PE ∧
      ∃ (p : Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge) (F : Q.Face),
        p ∈ baseJointGroup Q ∧ x = p * (Q.turnVertex F, Q.turnEdge F) * p⁻¹ }

lemma baseAvoid_le_baseStab (PV : Q.Vertex → Prop) (PE : Q.Edge → Prop) :
    baseAvoid Q PV PE ≤ baseStab Q PV PE := by
  rw [baseAvoid, Subgroup.closure_le]
  intro x hx; exact hx.1

lemma baseAvoid_normal_in_baseStab (PV : Q.Vertex → Prop) (PE : Q.Edge → Prop)
    {p : Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge} (hp : p ∈ baseStab Q PV PE)
    {n : Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge} (hn : n ∈ baseAvoid Q PV PE) :
    p * n * p⁻¹ ∈ baseAvoid Q PV PE := by
  induction hn using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨hxS, q, F, hqP, rfl⟩
    refine Subgroup.subset_closure ⟨?_, p * q, F, (baseJointGroup Q).mul_mem hp.1 hqP, ?_⟩
    · exact (baseStab Q PV PE).mul_mem ((baseStab Q PV PE).mul_mem hp hxS)
        ((baseStab Q PV PE).inv_mem hp)
    · simp [mul_assoc]
  | one => simp
  | mul x y _ _ ihx ihy =>
    have heq : p * (x * y) * p⁻¹ = (p * x * p⁻¹) * (p * y * p⁻¹) := by simp [mul_assoc]
    rw [heq]; exact (baseAvoid Q PV PE).mul_mem ihx ihy
  | inv x _ ihx =>
    have heq : p * x⁻¹ * p⁻¹ = (p * x * p⁻¹)⁻¹ := by simp [mul_assoc]
    rw [heq]; exact (baseAvoid Q PV PE).inv_mem ihx

private lemma exists_conj_turn_avoid_V1 (h4 : 4 ≤ Nat.card Q.Vertex)
    (F : Q.Face) (hmiss : Q.faceLength F + 1 ≤ Nat.card Q.Vertex) (i : Q.Vertex) :
    ∃ p ∈ baseJointGroup Q,
      (p * (Q.turnVertex F, Q.turnEdge F) * p⁻¹) ∈ baseStab Q (fun v => v ≠ i) (fun _ => True) ∧
      p.2 = 1 := by
  have hfix : 0 < (Finset.univ.filter fun v : Q.Vertex => Q.turnVertex F v = v).card := by
    rw [Q.card_fixed_turnVertex F]; omega
  rcases Finset.card_pos.mp hfix with ⟨v₀, hv₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₀
  have hcardV : 3 ≤ Fintype.card Q.Vertex := by rw [← Nat.card_eq_fintype_card]; omega
  rcases exists_alternating_map1 hcardV v₀ i with ⟨g, hgA, hgv⟩
  have hgP : (g, (1 : Equiv.Perm Q.Edge)) ∈ baseJointGroup Q :=
    alternatingGroup_prod_le_baseJointGroup Q (Subgroup.mem_prod.mpr ⟨hgA, (alternatingGroup Q.Edge).one_mem⟩)
  have hFP : (Q.turnVertex F, Q.turnEdge F) ∈ baseJointGroup Q := by
    by_cases hodd : ∀ F' : Q.Face, Odd (Q.faceLength F')
    · rw [mem_baseJointGroup_of_all_odd Q hodd]
      rcases hodd F with ⟨k, hk⟩
      have hev : Q.faceLength F - 1 = 2 * k := by omega
      constructor <;> rw [Equiv.Perm.mem_alternatingGroup]
      · rw [Q.sign_turnVertex F, hev, pow_mul]; simp
      · rw [Q.sign_turnEdge F, hev, pow_mul]; simp
    · have hev : ∃ F' : Q.Face, Even (Q.faceLength F') := by
        push Not at hodd; rcases hodd with ⟨F', hF'⟩; exact ⟨F', Nat.not_odd_iff_even.mp hF'⟩
      rw [mem_baseJointGroup_of_exists_even Q hev, Q.sign_turnVertex F, Q.sign_turnEdge F]
  refine ⟨(g, 1), hgP, ⟨(baseJointGroup Q).mul_mem ((baseJointGroup Q).mul_mem hgP hFP)
    ((baseJointGroup Q).inv_mem hgP), ?_, fun _ h => absurd trivial h⟩, rfl⟩
  intro x hx
  have hxi : x = i := by push Not at hx; exact hx
  rw [hxi]
  change g (Q.turnVertex F (g⁻¹ i)) = i
  have hinv : g⁻¹ i = v₀ := by apply g.injective; rw [perm_apply_inv, hgv]
  rw [hinv, hv₀, hgv]

private lemma exists_conj_turn_avoid_V2 (h4 : 4 ≤ Nat.card Q.Vertex)
    (F : Q.Face) (hmiss : Q.faceLength F + 2 ≤ Nat.card Q.Vertex)
    {i₁ i₂ : Q.Vertex} (hne : i₁ ≠ i₂) :
    ∃ p ∈ baseJointGroup Q,
      (p * (Q.turnVertex F, Q.turnEdge F) * p⁻¹) ∈
        baseStab Q (fun v => v ≠ i₁ ∧ v ≠ i₂) (fun _ => True) ∧
      p.2 = 1 := by
  have hfix : 1 < (Finset.univ.filter fun v : Q.Vertex => Q.turnVertex F v = v).card := by
    rw [Q.card_fixed_turnVertex F]; omega
  rcases Finset.one_lt_card.mp hfix with ⟨v₁, hv₁, v₂, hv₂, hvne⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
  have hcardV : 4 ≤ Fintype.card Q.Vertex := by rw [← Nat.card_eq_fintype_card]; omega
  rcases exists_alternating_map2 hcardV hvne hne with ⟨g, hgA, hg1, hg2⟩
  have hgP : (g, (1 : Equiv.Perm Q.Edge)) ∈ baseJointGroup Q :=
    alternatingGroup_prod_le_baseJointGroup Q (Subgroup.mem_prod.mpr ⟨hgA, (alternatingGroup Q.Edge).one_mem⟩)
  have hFP : (Q.turnVertex F, Q.turnEdge F) ∈ baseJointGroup Q := by
    by_cases hodd : ∀ F' : Q.Face, Odd (Q.faceLength F')
    · rw [mem_baseJointGroup_of_all_odd Q hodd]
      rcases hodd F with ⟨k, hk⟩
      have hev : Q.faceLength F - 1 = 2 * k := by omega
      constructor <;> rw [Equiv.Perm.mem_alternatingGroup]
      · rw [Q.sign_turnVertex F, hev, pow_mul]; simp
      · rw [Q.sign_turnEdge F, hev, pow_mul]; simp
    · have hev : ∃ F' : Q.Face, Even (Q.faceLength F') := by
        push Not at hodd; rcases hodd with ⟨F', hF'⟩; exact ⟨F', Nat.not_odd_iff_even.mp hF'⟩
      rw [mem_baseJointGroup_of_exists_even Q hev, Q.sign_turnVertex F, Q.sign_turnEdge F]
  refine ⟨(g, 1), hgP, ⟨(baseJointGroup Q).mul_mem ((baseJointGroup Q).mul_mem hgP hFP)
    ((baseJointGroup Q).inv_mem hgP), ?_, fun _ h => absurd trivial h⟩, rfl⟩
  intro x hx
  have h12 : x = i₁ ∨ x = i₂ := by tauto
  rcases h12 with h | h
  · rw [h]
    change g (Q.turnVertex F (g⁻¹ i₁)) = i₁
    have hinv : g⁻¹ i₁ = v₁ := by apply g.injective; rw [perm_apply_inv, hg1]
    rw [hinv, hv₁, hg1]
  · rw [h]
    change g (Q.turnVertex F (g⁻¹ i₂)) = i₂
    have hinv : g⁻¹ i₂ = v₂ := by apply g.injective; rw [perm_apply_inv, hg2]
    rw [hinv, hv₂, hg2]

private lemma exists_conj_turn_avoid_E1 (h4 : 4 ≤ Nat.card Q.Vertex)
    (F : Q.Face) (j : Q.Edge) :
    ∃ p ∈ baseJointGroup Q,
      (p * (Q.turnVertex F, Q.turnEdge F) * p⁻¹) ∈ baseStab Q (fun _ => True) (fun e => e ≠ j) ∧
      p.1 = 1 := by
  have hmiss := faceLength_add_two_le_card_edge Q h4 F
  have hfix : 0 < (Finset.univ.filter fun e : Q.Edge => Q.turnEdge F e = e).card := by
    rw [Q.card_fixed_turnEdge F]; omega
  rcases Finset.card_pos.mp hfix with ⟨e₀, he₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₀
  have hcardE : 3 ≤ Fintype.card Q.Edge := by
    have := Q.three_mul_vertex_eq_two_mul_edge; rw [← Nat.card_eq_fintype_card]; omega
  rcases exists_alternating_map1 hcardE e₀ j with ⟨g, hgA, hge⟩
  have hgP : ((1 : Equiv.Perm Q.Vertex), g) ∈ baseJointGroup Q :=
    alternatingGroup_prod_le_baseJointGroup Q (Subgroup.mem_prod.mpr ⟨(alternatingGroup Q.Vertex).one_mem, hgA⟩)
  have hFP : (Q.turnVertex F, Q.turnEdge F) ∈ baseJointGroup Q := by
    by_cases hodd : ∀ F' : Q.Face, Odd (Q.faceLength F')
    · rw [mem_baseJointGroup_of_all_odd Q hodd]
      rcases hodd F with ⟨k, hk⟩
      have hev : Q.faceLength F - 1 = 2 * k := by omega
      constructor <;> rw [Equiv.Perm.mem_alternatingGroup]
      · rw [Q.sign_turnVertex F, hev, pow_mul]; simp
      · rw [Q.sign_turnEdge F, hev, pow_mul]; simp
    · have hev : ∃ F' : Q.Face, Even (Q.faceLength F') := by
        push Not at hodd; rcases hodd with ⟨F', hF'⟩; exact ⟨F', Nat.not_odd_iff_even.mp hF'⟩
      rw [mem_baseJointGroup_of_exists_even Q hev, Q.sign_turnVertex F, Q.sign_turnEdge F]
  refine ⟨(1, g), hgP, ⟨(baseJointGroup Q).mul_mem ((baseJointGroup Q).mul_mem hgP hFP)
    ((baseJointGroup Q).inv_mem hgP), fun _ h => absurd trivial h, ?_⟩, rfl⟩
  intro x hx
  have hxj : x = j := by push Not at hx; exact hx
  rw [hxj]
  change g (Q.turnEdge F (g⁻¹ j)) = j
  have hinv : g⁻¹ j = e₀ := by apply g.injective; rw [perm_apply_inv, hge]
  rw [hinv, he₀, hge]

private lemma exists_conj_turn_avoid_E2 (h4 : 4 ≤ Nat.card Q.Vertex)
    (F : Q.Face) {j₁ j₂ : Q.Edge} (hne : j₁ ≠ j₂) :
    ∃ p ∈ baseJointGroup Q,
      (p * (Q.turnVertex F, Q.turnEdge F) * p⁻¹) ∈
        baseStab Q (fun _ => True) (fun e => e ≠ j₁ ∧ e ≠ j₂) ∧
      p.1 = 1 := by
  have hmiss := faceLength_add_two_le_card_edge Q h4 F
  have hfix : 1 < (Finset.univ.filter fun e : Q.Edge => Q.turnEdge F e = e).card := by
    rw [Q.card_fixed_turnEdge F]; omega
  rcases Finset.one_lt_card.mp hfix with ⟨e₁, he₁, e₂, he₂, hene⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
  have hcardE : 4 ≤ Fintype.card Q.Edge := by
    have := Q.three_mul_vertex_eq_two_mul_edge; rw [← Nat.card_eq_fintype_card]; omega
  rcases exists_alternating_map2 hcardE hene hne with ⟨g, hgA, hg1, hg2⟩
  have hgP : ((1 : Equiv.Perm Q.Vertex), g) ∈ baseJointGroup Q :=
    alternatingGroup_prod_le_baseJointGroup Q (Subgroup.mem_prod.mpr ⟨(alternatingGroup Q.Vertex).one_mem, hgA⟩)
  have hFP : (Q.turnVertex F, Q.turnEdge F) ∈ baseJointGroup Q := by
    by_cases hodd : ∀ F' : Q.Face, Odd (Q.faceLength F')
    · rw [mem_baseJointGroup_of_all_odd Q hodd]
      rcases hodd F with ⟨k, hk⟩
      have hev : Q.faceLength F - 1 = 2 * k := by omega
      constructor <;> rw [Equiv.Perm.mem_alternatingGroup]
      · rw [Q.sign_turnVertex F, hev, pow_mul]; simp
      · rw [Q.sign_turnEdge F, hev, pow_mul]; simp
    · have hev : ∃ F' : Q.Face, Even (Q.faceLength F') := by
        push Not at hodd; rcases hodd with ⟨F', hF'⟩; exact ⟨F', Nat.not_odd_iff_even.mp hF'⟩
      rw [mem_baseJointGroup_of_exists_even Q hev, Q.sign_turnVertex F, Q.sign_turnEdge F]
  refine ⟨(1, g), hgP, ⟨(baseJointGroup Q).mul_mem ((baseJointGroup Q).mul_mem hgP hFP)
    ((baseJointGroup Q).inv_mem hgP), fun _ h => absurd trivial h, ?_⟩, rfl⟩
  intro x hx
  have h12 : x = j₁ ∨ x = j₂ := by tauto
  rcases h12 with h | h
  · rw [h]
    change g (Q.turnEdge F (g⁻¹ j₁)) = j₁
    have hinv : g⁻¹ j₁ = e₁ := by apply g.injective; rw [perm_apply_inv, hg1]
    rw [hinv, he₁, hg1]
  · rw [h]
    change g (Q.turnEdge F (g⁻¹ j₂)) = j₂
    have hinv : g⁻¹ j₂ = e₂ := by apply g.injective; rw [perm_apply_inv, hg2]
    rw [hinv, he₂, hg2]

/-- For the even-face case of stabilizer generation, restrict to the vertices satisfying
`PV` and the edges satisfying `PE`. This lets us apply the normal generation argument
to the equal-parity subgroup of the product of the two permutation groups. -/
private lemma baseAvoid_eq_baseStab_of_even_conj (PV : Q.Vertex → Prop) (PE : Q.Edge → Prop)
    (heven : ∃ F : Q.Face, Even (Q.faceLength F))
    (hU2 : 2 ≤ Nat.card { v : Q.Vertex // PV v })
    (hW2 : 2 ≤ Nat.card { e : Q.Edge // PE e })
    {F₀ : Q.Face} (hF₀ev : Even (Q.faceLength F₀))
    {p : Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge} (hpP : p ∈ baseJointGroup Q)
    (hmemS : p * (Q.turnVertex F₀, Q.turnEdge F₀) * p⁻¹ ∈ baseStab Q PV PE) :
    baseAvoid Q PV PE = baseStab Q PV PE := by
  let U := { v : Q.Vertex // PV v }
  let W := { e : Q.Edge // PE e }
  have hU2' : 2 ≤ Fintype.card U := by rwa [← Nat.card_eq_fintype_card]
  have hW2' : 2 ≤ Fintype.card W := by rwa [← Nat.card_eq_fintype_card]
  let rV := permRestrictEquiv PV
  let rE := permRestrictEquiv PE
  let lift : Equiv.Perm U × Equiv.Perm W →* Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge :=
    { toFun := fun q => ((rV.symm q.1).1, (rE.symm q.2).1)
      map_one' := by simp
      map_mul' := fun a b => Prod.ext (by simp only [Prod.fst_mul, map_mul]; rfl) (by simp only [Prod.snd_mul, map_mul]; rfl) }
  let N : Subgroup (Equiv.Perm U × Equiv.Perm W) := (baseAvoid Q PV PE).comap lift
  have hlift_mem_stab : ∀ q ∈ equalParitySubgroup U W, lift q ∈ baseStab Q PV PE := by
    rintro ⟨σ, τ⟩ hq
    refine ⟨?_, (rV.symm σ).2, (rE.symm τ).2⟩
    change lift (σ, τ) ∈ baseJointGroup Q
    rw [mem_baseJointGroup_of_exists_even Q heven]
    change Equiv.Perm.sign (rV.symm σ).1 = Equiv.Perm.sign (rE.symm τ).1
    rw [sign_permRestrictEquiv_symm, sign_permRestrictEquiv_symm]
    exact hq
  have hNle : N ≤ equalParitySubgroup U W := by
    rintro ⟨σ, τ⟩ hq
    have hs : lift (σ, τ) ∈ baseStab Q PV PE := baseAvoid_le_baseStab Q PV PE hq
    have hp := (mem_baseJointGroup_of_exists_even Q heven _).mp hs.1
    change Equiv.Perm.sign (rV.symm σ).1 = Equiv.Perm.sign (rE.symm τ).1 at hp
    rw [sign_permRestrictEquiv_symm, sign_permRestrictEquiv_symm] at hp
    exact hp
  have hNnorm : ∀ q ∈ equalParitySubgroup U W, ∀ n ∈ N, q * n * q⁻¹ ∈ N := by
    intro q hq n hn
    change lift (q * n * q⁻¹) ∈ baseAvoid Q PV PE
    rw [map_mul, map_mul, map_inv]
    exact baseAvoid_normal_in_baseStab Q PV PE (hlift_mem_stab q hq) hn
  set x := p * (Q.turnVertex F₀, Q.turnEdge F₀) * p⁻¹
  have hxA : x ∈ baseAvoid Q PV PE := Subgroup.subset_closure ⟨hmemS, p, F₀, hpP, rfl⟩
  let σ₀ : Equiv.Perm U := rV ⟨x.1, hmemS.2.1⟩
  let τ₀ : Equiv.Perm W := rE ⟨x.2, hmemS.2.2⟩
  have hlift_x : lift (σ₀, τ₀) = x :=
    Prod.ext (congrArg Subtype.val (rV.symm_apply_apply ⟨x.1, hmemS.2.1⟩))
      (congrArg Subtype.val (rE.symm_apply_apply ⟨x.2, hmemS.2.2⟩))
  have hmem₀ : (σ₀, τ₀) ∈ N := Subgroup.mem_comap.mpr (hlift_x.symm ▸ hxA)
  have hodd : Equiv.Perm.sign σ₀ = -1 := by
    dsimp only [σ₀, rV]
    rw [sign_permRestrictEquiv]
    change Equiv.Perm.sign (p.1 * Q.turnVertex F₀ * p.1⁻¹) = -1
    rw [map_mul, map_mul, map_inv, mul_comm (Equiv.Perm.sign p.1), mul_assoc, mul_inv_cancel,
      mul_one, Q.sign_turnVertex F₀]
    rcases hF₀ev with ⟨k, hk⟩
    have hpos := Q.two_le_faceLength F₀
    have hsub : Q.faceLength F₀ - 1 = 2 * (k - 1) + 1 := by omega
    rw [hsub, pow_add, pow_mul]; simp
  have hNeq := equalParity_normal_eq_top_of_odd_pair hU2' hW2' hNle hNnorm hmem₀ hodd
  apply le_antisymm (baseAvoid_le_baseStab Q PV PE)
  intro y hy
  let yU : Equiv.Perm U := rV ⟨y.1, hy.2.1⟩
  let yW : Equiv.Perm W := rE ⟨y.2, hy.2.2⟩
  have hlift_y : lift (yU, yW) = y :=
    Prod.ext (congrArg Subtype.val (rV.symm_apply_apply ⟨y.1, hy.2.1⟩))
      (congrArg Subtype.val (rE.symm_apply_apply ⟨y.2, hy.2.2⟩))
  have hyE : (yU, yW) ∈ equalParitySubgroup U W := by
    change Equiv.Perm.sign yU = Equiv.Perm.sign yW
    dsimp only [yU, yW, rV, rE]
    rw [sign_permRestrictEquiv, sign_permRestrictEquiv]
    exact (mem_baseJointGroup_of_exists_even Q heven y).mp hy.1
  rw [← hNeq] at hyE
  have : lift (yU, yW) ∈ baseAvoid Q PV PE := hyE
  rwa [hlift_y] at this

private lemma baseAvoid_eq_baseStab_of_alt_simple (PV : Q.Vertex → Prop) (PE : Q.Edge → Prop)
    (hodd : ∀ F : Q.Face, Odd (Q.faceLength F))
    (hU5 : 5 ≤ Nat.card { v : Q.Vertex // PV v })
    (hW5 : 5 ≤ Nat.card { e : Q.Edge // PE e })
    {F₀ : Q.Face}
    {p : Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge} (hpP : p ∈ baseJointGroup Q)
    (hmemS : p * (Q.turnVertex F₀, Q.turnEdge F₀) * p⁻¹ ∈ baseStab Q PV PE) :
    baseAvoid Q PV PE = baseStab Q PV PE := by
  let U := { v : Q.Vertex // PV v }
  let W := { e : Q.Edge // PE e }
  have hU5' : 5 ≤ Fintype.card U := by rwa [← Nat.card_eq_fintype_card]
  have hW5' : 5 ≤ Fintype.card W := by rwa [← Nat.card_eq_fintype_card]
  let rV := permRestrictEquiv PV
  let rE := permRestrictEquiv PE
  let lift : Equiv.Perm U × Equiv.Perm W →* Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge :=
    { toFun := fun q => ((rV.symm q.1).1, (rE.symm q.2).1)
      map_one' := by simp
      map_mul' := fun a b => Prod.ext (by simp only [Prod.fst_mul, map_mul]; rfl) (by simp only [Prod.snd_mul, map_mul]; rfl) }
  let N : Subgroup (Equiv.Perm U × Equiv.Perm W) := (baseAvoid Q PV PE).comap lift
  have hlift_mem_stab : ∀ q ∈ (alternatingGroup U).prod (alternatingGroup W), lift q ∈ baseStab Q PV PE := by
    rintro ⟨σ, τ⟩ hq
    rw [Subgroup.mem_prod] at hq
    refine ⟨?_, (rV.symm σ).2, (rE.symm τ).2⟩
    change lift (σ, τ) ∈ baseJointGroup Q
    rw [mem_baseJointGroup_of_all_odd Q hodd]
    exact ⟨Equiv.Perm.mem_alternatingGroup.mpr (by change Equiv.Perm.sign (rV.symm σ).1 = 1; rw [sign_permRestrictEquiv_symm]; exact Equiv.Perm.mem_alternatingGroup.mp hq.1),
      Equiv.Perm.mem_alternatingGroup.mpr (by change Equiv.Perm.sign (rE.symm τ).1 = 1; rw [sign_permRestrictEquiv_symm]; exact Equiv.Perm.mem_alternatingGroup.mp hq.2)⟩
  have hNle : N ≤ (alternatingGroup U).prod (alternatingGroup W) := by
    rintro ⟨σ, τ⟩ hq
    have hs : lift (σ, τ) ∈ baseStab Q PV PE := baseAvoid_le_baseStab Q PV PE hq
    have hp := (mem_baseJointGroup_of_all_odd Q hodd _).mp hs.1
    refine Subgroup.mem_prod.mpr ⟨?_, ?_⟩
    · change Equiv.Perm.sign σ = 1
      rw [← sign_permRestrictEquiv_symm PV σ]
      exact Equiv.Perm.mem_alternatingGroup.mp hp.1
    · change Equiv.Perm.sign τ = 1
      rw [← sign_permRestrictEquiv_symm PE τ]
      exact Equiv.Perm.mem_alternatingGroup.mp hp.2
  have hNnorm : ∀ q ∈ (alternatingGroup U).prod (alternatingGroup W), ∀ n ∈ N, q * n * q⁻¹ ∈ N := by
    intro q hq n hn
    change lift (q * n * q⁻¹) ∈ baseAvoid Q PV PE
    rw [map_mul, map_mul, map_inv]
    exact baseAvoid_normal_in_baseStab Q PV PE (hlift_mem_stab q hq) hn
  set x := p * (Q.turnVertex F₀, Q.turnEdge F₀) * p⁻¹
  have hxA : x ∈ baseAvoid Q PV PE := Subgroup.subset_closure ⟨hmemS, p, F₀, hpP, rfl⟩
  let σ₀ : Equiv.Perm U := rV ⟨x.1, hmemS.2.1⟩
  let τ₀ : Equiv.Perm W := rE ⟨x.2, hmemS.2.2⟩
  have hlift_x : lift (σ₀, τ₀) = x :=
    Prod.ext (congrArg Subtype.val (rV.symm_apply_apply ⟨x.1, hmemS.2.1⟩))
      (congrArg Subtype.val (rE.symm_apply_apply ⟨x.2, hmemS.2.2⟩))
  have hmem₀ : (σ₀, τ₀) ∈ N := Subgroup.mem_comap.mpr (hlift_x.symm ▸ hxA)
  have hσne : σ₀ ≠ 1 := by
    intro h
    have hx1 : x.1 = 1 := by
      have h1 : (rV.symm σ₀).1 = x.1 := congrArg Prod.fst hlift_x
      rw [h, map_one] at h1; exact h1.symm
    have htv : Q.turnVertex F₀ = 1 := by
      have : p.1 * Q.turnVertex F₀ * p.1⁻¹ = 1 := hx1
      have h1 := congrArg (fun q => p.1⁻¹ * q * p.1) this
      simpa [mul_assoc] using h1
    have hcard := Q.card_support_turnVertex F₀
    rw [htv, Equiv.Perm.support_one, Finset.card_empty] at hcard
    have := Q.two_le_faceLength F₀; omega
  have hτne : τ₀ ≠ 1 := by
    intro h
    have hx2 : x.2 = 1 := by
      have h2 : (rE.symm τ₀).1 = x.2 := congrArg Prod.snd hlift_x
      rw [h, map_one] at h2; exact h2.symm
    have hte : Q.turnEdge F₀ = 1 := by
      have : p.2 * Q.turnEdge F₀ * p.2⁻¹ = 1 := hx2
      have h1 := congrArg (fun q => p.2⁻¹ * q * p.2) this
      simpa [mul_assoc] using h1
    have hcard := Q.card_support_turnEdge F₀
    rw [hte, Equiv.Perm.support_one, Finset.card_empty] at hcard
    have := Q.two_le_faceLength F₀; omega
  have hU := altProd_first_factor_le hU5' hNle hNnorm hmem₀ hσne
  have hW := altProd_second_factor_le hW5' hNle hNnorm hmem₀ hτne
  apply le_antisymm (baseAvoid_le_baseStab Q PV PE)
  intro y hy
  let yU : Equiv.Perm U := rV ⟨y.1, hy.2.1⟩
  let yW : Equiv.Perm W := rE ⟨y.2, hy.2.2⟩
  have hlift_y : lift (yU, yW) = y :=
    Prod.ext (congrArg Subtype.val (rV.symm_apply_apply ⟨y.1, hy.2.1⟩))
      (congrArg Subtype.val (rE.symm_apply_apply ⟨y.2, hy.2.2⟩))
  have hyP := (mem_baseJointGroup_of_all_odd Q hodd y).mp hy.1
  have hyU : yU ∈ alternatingGroup U := by
    rw [Equiv.Perm.mem_alternatingGroup]
    dsimp only [yU, rV]
    rw [sign_permRestrictEquiv]
    exact Equiv.Perm.mem_alternatingGroup.mp hyP.1
  have hyW : yW ∈ alternatingGroup W := by
    rw [Equiv.Perm.mem_alternatingGroup]
    dsimp only [yW, rE]
    rw [sign_permRestrictEquiv]
    exact Equiv.Perm.mem_alternatingGroup.mp hyP.2
  have hyN : (yU, yW) ∈ N := by
    have := N.mul_mem (hU yU hyU) (hW yW hyW)
    simpa using this
  have : lift (yU, yW) ∈ baseAvoid Q PV PE := hyN
  rwa [hlift_y] at this

lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Nat.card { x : α // x ≠ a } + 1 = Nat.card α := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have h1 : Fintype.card { x : α // x = a } = 1 := Fintype.card_unique
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  omega

lemma card_subtype_ne_pair {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b) :
    Nat.card { x : α // x ≠ a ∧ x ≠ b } + 2 = Nat.card α := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have heq : Fintype.card { x : α // x ≠ a ∧ x ≠ b } = (Finset.univ \ ({a, b} : Finset α)).card := by
    rw [Fintype.card_subtype]
    congr 1; ext x; simp [not_or]
  rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hab]
  have hle : 2 ≤ Fintype.card α := by
    rw [← Finset.card_univ, ← Finset.card_pair hab]
    exact Finset.card_le_card (Finset.subset_univ _)
  omega

lemma card_subtype_true {α : Type*} [Fintype α] :
    Nat.card { _x : α // True } = Nat.card α := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]; simp

/-- Stabilizer fact (1 vertex): conjugated turns missing `i` generate the full stabilizer of `i` in `P`. -/
theorem baseAvoid_V1_eq_baseStab (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (i : Q.Vertex) :
    baseAvoid Q (fun v => v ≠ i) (fun _ => True) = baseStab Q (fun v => v ≠ i) (fun _ => True) := by
  have hcardV : Nat.card { v : Q.Vertex // v ≠ i } + 1 = Nat.card Q.Vertex := card_subtype_ne i
  have hcardE : Nat.card { e : Q.Edge // True } = Nat.card Q.Edge := card_subtype_true
  have hE6 : 6 ≤ Nat.card Q.Edge := by have := Q.three_mul_vertex_eq_two_mul_edge; omega
  by_cases hodd : ∀ F : Q.Face, Odd (Q.faceLength F)
  · rcases all_odd_four_or_eight Q h4 hodd with hV4 | hV8
    · -- `n = 4` all-odd: `P_stab ≃ A_3 × A_6`
      rcases all_odd_four_props Q hV4 hodd with ⟨hE_eq6, _, hlen3⟩
      rcases Q.nonempty_face with ⟨F₀⟩
      rcases exists_conj_turn_avoid_V1 Q h4 F₀ (by rw [hlen3 F₀, hV4]) i with ⟨p, hpP, hmemS, hp2⟩
      let U := { v : Q.Vertex // v ≠ i }
      let W := { e : Q.Edge // True }
      have hcardU_eq : Fintype.card U = 3 := by rw [← Nat.card_eq_fintype_card]; dsimp only [U]; omega
      have hcardW_eq : Fintype.card W = 6 := by rw [← Nat.card_eq_fintype_card]; dsimp only [W]; omega
      let rV := permRestrictEquiv (fun v : Q.Vertex => v ≠ i)
      let rE := permRestrictEquiv (fun _ : Q.Edge => True)
      let lift : Equiv.Perm U × Equiv.Perm W →* Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge :=
        { toFun := fun q => ((rV.symm q.1).1, (rE.symm q.2).1)
          map_one' := by simp
          map_mul' := fun a b => Prod.ext (by simp only [Prod.fst_mul, map_mul]; rfl) (by simp only [Prod.snd_mul, map_mul]; rfl) }
      let N : Subgroup (Equiv.Perm U × Equiv.Perm W) :=
        (baseAvoid Q (fun v => v ≠ i) (fun _ => True)).comap lift
      have hlift_mem_stab : ∀ q ∈ (alternatingGroup U).prod (alternatingGroup W),
          lift q ∈ baseStab Q (fun v => v ≠ i) (fun _ => True) := by
        rintro ⟨σ, τ⟩ hq
        rw [Subgroup.mem_prod] at hq
        refine ⟨?_, (rV.symm σ).2, (rE.symm τ).2⟩
        change lift (σ, τ) ∈ baseJointGroup Q
        rw [mem_baseJointGroup_of_all_odd Q hodd]
        exact ⟨Equiv.Perm.mem_alternatingGroup.mpr (by change Equiv.Perm.sign (rV.symm σ).1 = 1; rw [sign_permRestrictEquiv_symm]; exact Equiv.Perm.mem_alternatingGroup.mp hq.1),
          Equiv.Perm.mem_alternatingGroup.mpr (by change Equiv.Perm.sign (rE.symm τ).1 = 1; rw [sign_permRestrictEquiv_symm]; exact Equiv.Perm.mem_alternatingGroup.mp hq.2)⟩
      have hNle : N ≤ (alternatingGroup U).prod (alternatingGroup W) := by
        rintro ⟨σ, τ⟩ hq
        have hs := baseAvoid_le_baseStab Q _ _ hq
        have hp := (mem_baseJointGroup_of_all_odd Q hodd _).mp hs.1
        refine Subgroup.mem_prod.mpr ⟨?_, ?_⟩
        · change Equiv.Perm.sign σ = 1
          rw [← sign_permRestrictEquiv_symm _ σ]
          exact Equiv.Perm.mem_alternatingGroup.mp hp.1
        · change Equiv.Perm.sign τ = 1
          rw [← sign_permRestrictEquiv_symm _ τ]
          exact Equiv.Perm.mem_alternatingGroup.mp hp.2
      have hNnorm : ∀ q ∈ (alternatingGroup U).prod (alternatingGroup W), ∀ n ∈ N, q * n * q⁻¹ ∈ N := by
        intro q hq n hn
        change lift (q * n * q⁻¹) ∈ baseAvoid Q _ _
        rw [map_mul, map_mul, map_inv]
        exact baseAvoid_normal_in_baseStab Q _ _ (hlift_mem_stab q hq) hn
      set x := p * (Q.turnVertex F₀, Q.turnEdge F₀) * p⁻¹
      have hxA : x ∈ baseAvoid Q (fun v => v ≠ i) (fun _ => True) :=
        Subgroup.subset_closure ⟨hmemS, p, F₀, hpP, rfl⟩
      let σ₀ : Equiv.Perm U := rV ⟨x.1, hmemS.2.1⟩
      let τ₀ : Equiv.Perm W := rE ⟨x.2, hmemS.2.2⟩
      have hlift_x : lift (σ₀, τ₀) = x :=
        Prod.ext (congrArg Subtype.val (rV.symm_apply_apply ⟨x.1, hmemS.2.1⟩))
          (congrArg Subtype.val (rE.symm_apply_apply ⟨x.2, hmemS.2.2⟩))
      have hmem₀ : (σ₀, τ₀) ∈ N := Subgroup.mem_comap.mpr (hlift_x.symm ▸ hxA)
      have hτne : τ₀ ≠ 1 := by
        intro h
        have hx2 : x.2 = 1 := by
          have h2 : (rE.symm τ₀).1 = x.2 := congrArg Prod.snd hlift_x
          rw [h, map_one] at h2; exact h2.symm
        have hte : Q.turnEdge F₀ = 1 := by
          have : p.2 * Q.turnEdge F₀ * p.2⁻¹ = 1 := hx2
          simpa [hp2] using this
        have hc := Q.card_support_turnEdge F₀
        rw [hte, Equiv.Perm.support_one, Finset.card_empty, hlen3 F₀] at hc; omega
      have hW : ∀ b ∈ alternatingGroup W, ((1 : Equiv.Perm U), b) ∈ N :=
        altProd_second_factor_le (by omega) hNle hNnorm hmem₀ hτne
      have hσ₀_mem : (σ₀, (1 : Equiv.Perm W)) ∈ N := by
        have hτA : τ₀ ∈ alternatingGroup W := (Subgroup.mem_prod.mp (hNle hmem₀)).2
        have hm := N.mul_mem hmem₀ (hW τ₀⁻¹ ((alternatingGroup W).inv_mem hτA))
        simpa using hm
      -- `σ₀` is a 3-cycle on `U` (`card U = 3`)
      have hσ₀_ne : σ₀ ≠ 1 := by
        intro h
        have hx1 : x.1 = 1 := by
          have h1 : (rV.symm σ₀).1 = x.1 := congrArg Prod.fst hlift_x
          rw [h, map_one] at h1; exact h1.symm
        have htv : Q.turnVertex F₀ = 1 := by
          have : p.1 * Q.turnVertex F₀ * p.1⁻¹ = 1 := hx1
          have h1 := congrArg (fun q => p.1⁻¹ * q * p.1) this
          simpa [mul_assoc] using h1
        have hc := Q.card_support_turnVertex F₀
        rw [htv, Equiv.Perm.support_one, Finset.card_empty, hlen3 F₀] at hc; omega
      have hU : ∀ a ∈ alternatingGroup U, (a, (1 : Equiv.Perm W)) ∈ N := by
        have hA3 : alternatingGroup U ≤ { a | a ∈ alternatingGroup U ∧ (a, (1 : Equiv.Perm W)) ∈ N } := by
          let M : Subgroup (Equiv.Perm U) :=
            { carrier := { a | a ∈ alternatingGroup U ∧ (a, (1 : Equiv.Perm W)) ∈ N }
              one_mem' := ⟨(alternatingGroup U).one_mem, N.one_mem⟩
              mul_mem' := fun ha hb => ⟨(alternatingGroup U).mul_mem ha.1 hb.1, by simpa using N.mul_mem ha.2 hb.2⟩
              inv_mem' := fun ha => ⟨(alternatingGroup U).inv_mem ha.1, by simpa using N.inv_mem ha.2⟩ }
          have hMnorm : ∀ g ∈ alternatingGroup U, ∀ n ∈ M, g * n * g⁻¹ ∈ M := by
            intro g hg n hn
            refine ⟨(alternatingGroup U).mul_mem ((alternatingGroup U).mul_mem hg hn.1)
              ((alternatingGroup U).inv_mem hg), ?_⟩
            simpa using hNnorm (g, 1) (Subgroup.mem_prod.mpr ⟨hg, (alternatingGroup W).one_mem⟩) (n, 1) hn.2
          have hσA : σ₀ ∈ alternatingGroup U := (Subgroup.mem_prod.mp (hNle hmem₀)).1
          have hex_a : ∃ a : U, σ₀ a ≠ a := by
            by_contra h; push Not at h; exact hσ₀_ne (Equiv.Perm.ext h)
          rcases hex_a with ⟨a, ha⟩
          set b := σ₀ a with hb
          have hab : a ≠ b := ha.symm
          have hS : 0 < (Finset.univ \ ({a, b} : Finset U)).card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hab]; omega
          rcases Finset.card_pos.mp hS with ⟨c, hc⟩
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or] at hc
          have hac : a ≠ c := Ne.symm hc.1
          have hbc : b ≠ c := Ne.symm hc.2
          have huniv : ∀ u : U, u = a ∨ u = b ∨ u = c := by
            intro u
            by_contra h; push Not at h
            have h4u : ({a, b, c, u} : Finset U).card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [hab, hac, Ne.symm h.1]),
                Finset.card_insert_of_notMem (by simp [hbc, Ne.symm h.2.1]),
                Finset.card_insert_of_notMem (by simp [Ne.symm h.2.2]), Finset.card_singleton]
            have : 4 ≤ Fintype.card U := by
              rw [← Finset.card_univ]; linarith [Finset.card_le_card (Finset.subset_univ {a, b, c, u})]
            omega
          have hsb : σ₀ b = c := by
            rcases huniv (σ₀ b) with h | h | h
            · exfalso
              have hsc : σ₀ c = c := by
                rcases huniv (σ₀ c) with h1 | h1 | h1
                · exfalso; exact hc.2 (σ₀.injective (h1.trans h.symm))
                · exfalso; exact hc.1 (σ₀.injective (h1.trans hb))
                · exact h1
              have hswap : σ₀ = Equiv.swap a b := by
                ext u; rcases huniv u with hu | hu | hu
                · rw [hu, Equiv.swap_apply_left]
                · rw [hu, h, Equiv.swap_apply_right]
                · rw [hu, hsc, Equiv.swap_apply_of_ne_of_ne hc.1 hc.2]
              have hsg := Equiv.Perm.mem_alternatingGroup.mp hσA
              rw [hswap, Equiv.Perm.sign_swap hab] at hsg; simp at hsg
            · exfalso; exact hab (σ₀.injective (hb.trans h.symm))
            · exact h
          have hsc : σ₀ c = a := by
            rcases huniv (σ₀ c) with h | h | h
            · exact h
            · exfalso; exact hc.1 (σ₀.injective (h.trans hb))
            · exfalso; exact hc.2 (σ₀.injective (h.trans hsb.symm))
          have hσeq : σ₀ = permThreeCycle a b c := by
            ext u; rcases huniv u with hu | hu | hu
            · rw [hu, permThreeCycle_apply_fst hab hac]
            · rw [hu, hsb, permThreeCycle_apply_snd hac hbc]
            · rw [hu, hsc, permThreeCycle_apply_thd]
          have hmem : permThreeCycle a b c ∈ M := hσeq ▸ ⟨hσA, hσ₀_mem⟩
          exact alternatingGroup_le_of_normal_threeCycle hMnorm hab hbc hac hmem
        intro a ha; exact (hA3 ha).2
      apply le_antisymm (baseAvoid_le_baseStab Q _ _)
      intro y hy
      let yU : Equiv.Perm U := rV ⟨y.1, hy.2.1⟩
      let yW : Equiv.Perm W := rE ⟨y.2, hy.2.2⟩
      have hlift_y : lift (yU, yW) = y :=
        Prod.ext (congrArg Subtype.val (rV.symm_apply_apply ⟨y.1, hy.2.1⟩))
          (congrArg Subtype.val (rE.symm_apply_apply ⟨y.2, hy.2.2⟩))
      have hyP := (mem_baseJointGroup_of_all_odd Q hodd y).mp hy.1
      have hyU : yU ∈ alternatingGroup U := by
        rw [Equiv.Perm.mem_alternatingGroup]
        dsimp only [yU, rV]
        rw [sign_permRestrictEquiv]
        exact Equiv.Perm.mem_alternatingGroup.mp hyP.1
      have hyW : yW ∈ alternatingGroup W := by
        rw [Equiv.Perm.mem_alternatingGroup]
        dsimp only [yW, rE]
        rw [sign_permRestrictEquiv]
        exact Equiv.Perm.mem_alternatingGroup.mp hyP.2
      have hyN : (yU, yW) ∈ N := by simpa using N.mul_mem (hU yU hyU) (hW yW hyW)
      have : lift (yU, yW) ∈ baseAvoid Q _ _ := hyN
      rwa [hlift_y] at this
    · -- `n ≥ 8` all-odd: both factors simple (`≥ 7` and `≥ 12`)
      rcases all_odd_eight_exists_face_miss_three Q hf4 hV8 hodd with ⟨F₀, hmiss⟩
      rcases exists_conj_turn_avoid_V1 Q h4 F₀ (by omega) i with ⟨p, hpP, hmemS, _⟩
      exact baseAvoid_eq_baseStab_of_alt_simple Q _ _ hodd (by omega) (by omega) hpP hmemS
  · have heven : ∃ F : Q.Face, Even (Q.faceLength F) := by
      push Not at hodd; rcases hodd with ⟨F, hF⟩; exact ⟨F, Nat.not_odd_iff_even.mp hF⟩
    rcases exists_even_face_miss_two Q hf4 heven with ⟨F₀, hF₀ev, hmiss⟩
    rcases exists_conj_turn_avoid_V1 Q h4 F₀ (by omega) i with ⟨p, hpP, hmemS, _⟩
    exact baseAvoid_eq_baseStab_of_even_conj Q _ _ heven (by omega) (by omega) hF₀ev hpP hmemS

/-- Stabilizer fact (1 edge): conjugated turns missing `j` generate the full stabilizer of `j` in `P`. -/
theorem baseAvoid_E1_eq_baseStab (h4 : 4 ≤ Nat.card Q.Vertex)
    (j : Q.Edge) :
    baseAvoid Q (fun _ => True) (fun e => e ≠ j) = baseStab Q (fun _ => True) (fun e => e ≠ j) := by
  have hcardV : Nat.card { v : Q.Vertex // True } = Nat.card Q.Vertex := card_subtype_true
  have hcardE : Nat.card { e : Q.Edge // e ≠ j } + 1 = Nat.card Q.Edge := card_subtype_ne j
  have hE6 : 6 ≤ Nat.card Q.Edge := by have := Q.three_mul_vertex_eq_two_mul_edge; omega
  by_cases hodd : ∀ F : Q.Face, Odd (Q.faceLength F)
  · rcases all_odd_four_or_eight Q h4 hodd with hV4 | hV8
    · -- `n = 4` all-odd: `P_stab ≃ A_4 × A_5`
      rcases all_odd_four_props Q hV4 hodd with ⟨hE_eq6, _, hlen3⟩
      rcases Q.nonempty_face with ⟨F₀⟩
      rcases exists_conj_turn_avoid_E1 Q h4 F₀ j with ⟨p, hpP, hmemS, hp1⟩
      let U := { v : Q.Vertex // True }
      let W := { e : Q.Edge // e ≠ j }
      have hcardW_eq : Fintype.card W = 5 := by rw [← Nat.card_eq_fintype_card]; dsimp only [W]; omega
      let rV := permRestrictEquiv (fun _ : Q.Vertex => True)
      let rE := permRestrictEquiv (fun e : Q.Edge => e ≠ j)
      let lift : Equiv.Perm U × Equiv.Perm W →* Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge :=
        { toFun := fun q => ((rV.symm q.1).1, (rE.symm q.2).1)
          map_one' := by simp
          map_mul' := fun a b => Prod.ext (by simp only [Prod.fst_mul, map_mul]; rfl) (by simp only [Prod.snd_mul, map_mul]; rfl) }
      let N : Subgroup (Equiv.Perm U × Equiv.Perm W) :=
        (baseAvoid Q (fun _ => True) (fun e => e ≠ j)).comap lift
      have hlift_mem_stab : ∀ q ∈ (alternatingGroup U).prod (alternatingGroup W),
          lift q ∈ baseStab Q (fun _ => True) (fun e => e ≠ j) := by
        rintro ⟨σ, τ⟩ hq
        rw [Subgroup.mem_prod] at hq
        refine ⟨?_, (rV.symm σ).2, (rE.symm τ).2⟩
        change lift (σ, τ) ∈ baseJointGroup Q
        rw [mem_baseJointGroup_of_all_odd Q hodd]
        exact ⟨Equiv.Perm.mem_alternatingGroup.mpr (by change Equiv.Perm.sign (rV.symm σ).1 = 1; rw [sign_permRestrictEquiv_symm]; exact Equiv.Perm.mem_alternatingGroup.mp hq.1),
          Equiv.Perm.mem_alternatingGroup.mpr (by change Equiv.Perm.sign (rE.symm τ).1 = 1; rw [sign_permRestrictEquiv_symm]; exact Equiv.Perm.mem_alternatingGroup.mp hq.2)⟩
      have hNle : N ≤ (alternatingGroup U).prod (alternatingGroup W) := by
        rintro ⟨σ, τ⟩ hq
        have hs := baseAvoid_le_baseStab Q _ _ hq
        have hp := (mem_baseJointGroup_of_all_odd Q hodd _).mp hs.1
        refine Subgroup.mem_prod.mpr ⟨?_, ?_⟩
        · change Equiv.Perm.sign σ = 1
          rw [← sign_permRestrictEquiv_symm _ σ]
          exact Equiv.Perm.mem_alternatingGroup.mp hp.1
        · change Equiv.Perm.sign τ = 1
          rw [← sign_permRestrictEquiv_symm _ τ]
          exact Equiv.Perm.mem_alternatingGroup.mp hp.2
      have hNnorm : ∀ q ∈ (alternatingGroup U).prod (alternatingGroup W), ∀ n ∈ N, q * n * q⁻¹ ∈ N := by
        intro q hq n hn
        change lift (q * n * q⁻¹) ∈ baseAvoid Q _ _
        rw [map_mul, map_mul, map_inv]
        exact baseAvoid_normal_in_baseStab Q _ _ (hlift_mem_stab q hq) hn
      set x := p * (Q.turnVertex F₀, Q.turnEdge F₀) * p⁻¹
      have hxA : x ∈ baseAvoid Q (fun _ => True) (fun e => e ≠ j) :=
        Subgroup.subset_closure ⟨hmemS, p, F₀, hpP, rfl⟩
      let σ₀ : Equiv.Perm U := rV ⟨x.1, hmemS.2.1⟩
      let τ₀ : Equiv.Perm W := rE ⟨x.2, hmemS.2.2⟩
      have hlift_x : lift (σ₀, τ₀) = x :=
        Prod.ext (congrArg Subtype.val (rV.symm_apply_apply ⟨x.1, hmemS.2.1⟩))
          (congrArg Subtype.val (rE.symm_apply_apply ⟨x.2, hmemS.2.2⟩))
      have hmem₀ : (σ₀, τ₀) ∈ N := Subgroup.mem_comap.mpr (hlift_x.symm ▸ hxA)
      have hτne : τ₀ ≠ 1 := by
        intro h
        have hx2 : x.2 = 1 := by
          have h2 : (rE.symm τ₀).1 = x.2 := congrArg Prod.snd hlift_x
          rw [h, map_one] at h2; exact h2.symm
        have hte : Q.turnEdge F₀ = 1 := by
          have : p.2 * Q.turnEdge F₀ * p.2⁻¹ = 1 := hx2
          have h1 := congrArg (fun q => p.2⁻¹ * q * p.2) this
          simpa [mul_assoc] using h1
        have hc := Q.card_support_turnEdge F₀
        rw [hte, Equiv.Perm.support_one, Finset.card_empty, hlen3 F₀] at hc; omega
      have hW : ∀ b ∈ alternatingGroup W, ((1 : Equiv.Perm U), b) ∈ N :=
        altProd_second_factor_le (by omega) hNle hNnorm hmem₀ hτne
      have hσ₀_mem : (σ₀, (1 : Equiv.Perm W)) ∈ N := by
        have hτA : τ₀ ∈ alternatingGroup W := (Subgroup.mem_prod.mp (hNle hmem₀)).2
        simpa using N.mul_mem hmem₀ (hW τ₀⁻¹ ((alternatingGroup W).inv_mem hτA))
      -- `x.1 = Q.turnVertex F₀` is a 3-cycle on `Q.Vertex`, so `σ₀` is a 3-cycle on `U`!
      have hx1_eq : x.1 = Q.turnVertex F₀ := by
        change p.1 * Q.turnVertex F₀ * p.1⁻¹ = Q.turnVertex F₀; simp [hp1]
      rcases permThreeCycle_of_isCycle_card3 (Q.turnVertex_isCycle F₀)
        (by rw [Q.card_support_turnVertex F₀, hlen3 F₀]) with ⟨a, b, c, hab, hbc, hac, hcyc⟩
      let au : U := ⟨a, trivial⟩
      let bu : U := ⟨b, trivial⟩
      let cu : U := ⟨c, trivial⟩
      have habU : au ≠ bu := fun h => hab (congrArg Subtype.val h)
      have hbcU : bu ≠ cu := fun h => hbc (congrArg Subtype.val h)
      have hacU : au ≠ cu := fun h => hac (congrArg Subtype.val h)
      have hσeq : σ₀ = permThreeCycle au bu cu := by
        apply Equiv.Perm.ext; rintro ⟨v, hv⟩; apply Subtype.ext
        change x.1 v = (permThreeCycle au bu cu ⟨v, hv⟩).1
        rw [hx1_eq, hcyc]
        by_cases h1 : v = a
        · have heq : (⟨v, hv⟩ : U) = au := Subtype.ext h1
          rw [heq, h1, permThreeCycle_apply_fst hab hac, permThreeCycle_apply_fst habU hacU]
        · by_cases h2 : v = b
          · have heq : (⟨v, hv⟩ : U) = bu := Subtype.ext h2
            rw [heq, h2, permThreeCycle_apply_snd hac hbc, permThreeCycle_apply_snd hacU hbcU]
          · by_cases h3 : v = c
            · have heq : (⟨v, hv⟩ : U) = cu := Subtype.ext h3
              rw [heq, h3, permThreeCycle_apply_thd, permThreeCycle_apply_thd]
            · rw [permThreeCycle_apply_other h1 h2 h3,
                permThreeCycle_apply_other (fun h => h1 (congrArg Subtype.val h))
                  (fun h => h2 (congrArg Subtype.val h)) (fun h => h3 (congrArg Subtype.val h))]
      have hU : ∀ u ∈ alternatingGroup U, (u, (1 : Equiv.Perm W)) ∈ N := by
        let M : Subgroup (Equiv.Perm U) :=
          { carrier := { u | u ∈ alternatingGroup U ∧ (u, (1 : Equiv.Perm W)) ∈ N }
            one_mem' := ⟨(alternatingGroup U).one_mem, N.one_mem⟩
            mul_mem' := fun ha hb => ⟨(alternatingGroup U).mul_mem ha.1 hb.1, by simpa using N.mul_mem ha.2 hb.2⟩
            inv_mem' := fun ha => ⟨(alternatingGroup U).inv_mem ha.1, by simpa using N.inv_mem ha.2⟩ }
        have hMnorm : ∀ g ∈ alternatingGroup U, ∀ n ∈ M, g * n * g⁻¹ ∈ M := by
          intro g hg n hn
          refine ⟨(alternatingGroup U).mul_mem ((alternatingGroup U).mul_mem hg hn.1)
            ((alternatingGroup U).inv_mem hg), ?_⟩
          simpa using hNnorm (g, 1) (Subgroup.mem_prod.mpr ⟨hg, (alternatingGroup W).one_mem⟩) (n, 1) hn.2
        have hmem : permThreeCycle au bu cu ∈ M :=
          ⟨permThreeCycle_mem_alternatingGroup habU hbcU, hσeq ▸ hσ₀_mem⟩
        have htop := alternatingGroup_le_of_normal_threeCycle hMnorm habU hbcU hacU hmem
        intro u hu; exact (htop hu).2
      apply le_antisymm (baseAvoid_le_baseStab Q _ _)
      intro y hy
      let yU : Equiv.Perm U := rV ⟨y.1, hy.2.1⟩
      let yW : Equiv.Perm W := rE ⟨y.2, hy.2.2⟩
      have hlift_y : lift (yU, yW) = y :=
        Prod.ext (congrArg Subtype.val (rV.symm_apply_apply ⟨y.1, hy.2.1⟩))
          (congrArg Subtype.val (rE.symm_apply_apply ⟨y.2, hy.2.2⟩))
      have hyP := (mem_baseJointGroup_of_all_odd Q hodd y).mp hy.1
      have hyU : yU ∈ alternatingGroup U := by
        rw [Equiv.Perm.mem_alternatingGroup]
        dsimp only [yU, rV]
        rw [sign_permRestrictEquiv]
        exact Equiv.Perm.mem_alternatingGroup.mp hyP.1
      have hyW : yW ∈ alternatingGroup W := by
        rw [Equiv.Perm.mem_alternatingGroup]
        dsimp only [yW, rE]
        rw [sign_permRestrictEquiv]
        exact Equiv.Perm.mem_alternatingGroup.mp hyP.2
      have hyN : (yU, yW) ∈ N := by simpa using N.mul_mem (hU yU hyU) (hW yW hyW)
      have : lift (yU, yW) ∈ baseAvoid Q _ _ := hyN
      rwa [hlift_y] at this
    · -- `n ≥ 8` all-odd: `|U| ≥ 8`, `|W| ≥ 11`
      rcases Q.nonempty_face with ⟨F₀⟩
      rcases exists_conj_turn_avoid_E1 Q h4 F₀ j with ⟨p, hpP, hmemS, _⟩
      exact baseAvoid_eq_baseStab_of_alt_simple Q _ _ hodd (by omega) (by omega) hpP hmemS
  · have heven : ∃ F : Q.Face, Even (Q.faceLength F) := by
      push Not at hodd; rcases hodd with ⟨F, hF⟩; exact ⟨F, Nat.not_odd_iff_even.mp hF⟩
    rcases heven with ⟨F₀, hF₀ev⟩
    rcases exists_conj_turn_avoid_E1 Q h4 F₀ j with ⟨p, hpP, hmemS, _⟩
    exact baseAvoid_eq_baseStab_of_even_conj Q _ _ ⟨F₀, hF₀ev⟩ (by omega) (by omega) hF₀ev hpP hmemS

/-- Stabilizer fact (2 distinct edges): conjugated turns missing `{j₁, j₂}` generate the full
pointwise stabilizer of `{j₁, j₂}` in `P`, including the tightened `n = 4` all-odd case. -/
theorem baseAvoid_E2_eq_baseStab (h4 : 4 ≤ Nat.card Q.Vertex)
    {j₁ j₂ : Q.Edge} (hne : j₁ ≠ j₂) :
    baseAvoid Q (fun _ => True) (fun e => e ≠ j₁ ∧ e ≠ j₂) =
      baseStab Q (fun _ => True) (fun e => e ≠ j₁ ∧ e ≠ j₂) := by
  have hcardV : Nat.card { v : Q.Vertex // True } = Nat.card Q.Vertex := card_subtype_true
  have hcardE : Nat.card { e : Q.Edge // e ≠ j₁ ∧ e ≠ j₂ } + 2 = Nat.card Q.Edge := card_subtype_ne_pair hne
  have hE6 : 6 ≤ Nat.card Q.Edge := by have := Q.three_mul_vertex_eq_two_mul_edge; omega
  by_cases hodd : ∀ F : Q.Face, Odd (Q.faceLength F)
  · rcases all_odd_four_or_eight Q h4 hodd with hV4 | hV8
    · -- Tightened `n = 4` all-odd case: `P_stab ≃ A_4 × A_4`.
      -- Conjugate the triangular turn by `(1, swap a b * swap j₁ j₂) ∈ A_4 × A_6 = P`
      -- to invert the edge 3-cycle alone while still fixing `{j₁, j₂}`!
      rcases all_odd_four_props Q hV4 hodd with ⟨hE_eq6, _, hlen3⟩
      rcases Q.nonempty_face with ⟨F₀⟩
      rcases exists_conj_turn_avoid_E2 Q h4 F₀ hne with ⟨p, hpP, hmemS, hp1⟩
      let U := { v : Q.Vertex // True }
      let W := { e : Q.Edge // e ≠ j₁ ∧ e ≠ j₂ }
      let rV := permRestrictEquiv (fun _ : Q.Vertex => True)
      let rE := permRestrictEquiv (fun e : Q.Edge => e ≠ j₁ ∧ e ≠ j₂)
      let lift : Equiv.Perm U × Equiv.Perm W →* Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge :=
        { toFun := fun q => ((rV.symm q.1).1, (rE.symm q.2).1)
          map_one' := by simp
          map_mul' := fun a b => Prod.ext (by simp only [Prod.fst_mul, map_mul]; rfl) (by simp only [Prod.snd_mul, map_mul]; rfl) }
      let N : Subgroup (Equiv.Perm U × Equiv.Perm W) :=
        (baseAvoid Q (fun _ => True) (fun e => e ≠ j₁ ∧ e ≠ j₂)).comap lift
      have hlift_mem_stab : ∀ q ∈ (alternatingGroup U).prod (alternatingGroup W),
          lift q ∈ baseStab Q (fun _ => True) (fun e => e ≠ j₁ ∧ e ≠ j₂) := by
        rintro ⟨σ, τ⟩ hq
        rw [Subgroup.mem_prod] at hq
        refine ⟨?_, (rV.symm σ).2, (rE.symm τ).2⟩
        change lift (σ, τ) ∈ baseJointGroup Q
        rw [mem_baseJointGroup_of_all_odd Q hodd]
        exact ⟨Equiv.Perm.mem_alternatingGroup.mpr (by change Equiv.Perm.sign (rV.symm σ).1 = 1; rw [sign_permRestrictEquiv_symm]; exact Equiv.Perm.mem_alternatingGroup.mp hq.1),
          Equiv.Perm.mem_alternatingGroup.mpr (by change Equiv.Perm.sign (rE.symm τ).1 = 1; rw [sign_permRestrictEquiv_symm]; exact Equiv.Perm.mem_alternatingGroup.mp hq.2)⟩
      have hNle : N ≤ (alternatingGroup U).prod (alternatingGroup W) := by
        rintro ⟨σ, τ⟩ hq
        have hs := baseAvoid_le_baseStab Q _ _ hq
        have hp := (mem_baseJointGroup_of_all_odd Q hodd _).mp hs.1
        refine Subgroup.mem_prod.mpr ⟨?_, ?_⟩
        · change Equiv.Perm.sign σ = 1
          rw [← sign_permRestrictEquiv_symm _ σ]
          exact Equiv.Perm.mem_alternatingGroup.mp hp.1
        · change Equiv.Perm.sign τ = 1
          rw [← sign_permRestrictEquiv_symm _ τ]
          exact Equiv.Perm.mem_alternatingGroup.mp hp.2
      have hNnorm : ∀ q ∈ (alternatingGroup U).prod (alternatingGroup W), ∀ n ∈ N, q * n * q⁻¹ ∈ N := by
        intro q hq n hn
        change lift (q * n * q⁻¹) ∈ baseAvoid Q _ _
        rw [map_mul, map_mul, map_inv]
        exact baseAvoid_normal_in_baseStab Q _ _ (hlift_mem_stab q hq) hn
      set x := p * (Q.turnVertex F₀, Q.turnEdge F₀) * p⁻¹
      have hxA : x ∈ baseAvoid Q (fun _ => True) (fun e => e ≠ j₁ ∧ e ≠ j₂) :=
        Subgroup.subset_closure ⟨hmemS, p, F₀, hpP, rfl⟩
      -- Express `x.2 = p.2 * Q.turnEdge F₀ * p.2⁻¹` as an explicit 3-cycle `permThreeCycle a b c`
      rcases permThreeCycle_of_isCycle_card3 (Q.turnEdge_isCycle F₀)
        (by rw [Q.card_support_turnEdge F₀, hlen3 F₀]) with ⟨a₀, b₀, c₀, ha₀b₀, hb₀c₀, ha₀c₀, hte_cyc⟩
      set a := p.2 a₀; set b := p.2 b₀; set c := p.2 c₀
      have hab : a ≠ b := fun h => ha₀b₀ (p.2.injective h)
      have hbc : b ≠ c := fun h => hb₀c₀ (p.2.injective h)
      have hac : a ≠ c := fun h => ha₀c₀ (p.2.injective h)
      have hx2_eq : x.2 = permThreeCycle a b c := by
        change p.2 * Q.turnEdge F₀ * p.2⁻¹ = _
        rw [hte_cyc, conj_permThreeCycle]
      have ha_ne1 : a ≠ j₁ := fun h => by
        have hfix := hmemS.2.2 j₁ (by simp)
        rw [hx2_eq, ← h, permThreeCycle_apply_fst hab hac] at hfix; exact hab hfix.symm
      have ha_ne2 : a ≠ j₂ := fun h => by
        have hfix := hmemS.2.2 j₂ (by simp)
        rw [hx2_eq, ← h, permThreeCycle_apply_fst hab hac] at hfix; exact hab hfix.symm
      have hb_ne1 : b ≠ j₁ := fun h => by
        have hfix := hmemS.2.2 j₁ (by simp)
        rw [hx2_eq, ← h, permThreeCycle_apply_snd hac hbc] at hfix; exact hbc hfix.symm
      have hb_ne2 : b ≠ j₂ := fun h => by
        have hfix := hmemS.2.2 j₂ (by simp)
        rw [hx2_eq, ← h, permThreeCycle_apply_snd hac hbc] at hfix; exact hbc hfix.symm
      have hc_ne1 : c ≠ j₁ := fun h => by
        have hfix := hmemS.2.2 j₁ (by simp)
        rw [hx2_eq, ← h, permThreeCycle_apply_thd] at hfix; exact hac hfix
      have hc_ne2 : c ≠ j₂ := fun h => by
        have hfix := hmemS.2.2 j₂ (by simp)
        rw [hx2_eq, ← h, permThreeCycle_apply_thd] at hfix; exact hac hfix
      -- Conjugate `x` by `q = (1, swap b c * swap j₁ j₂) ∈ A_4 × A_6 = P`
      let q2 : Equiv.Perm Q.Edge := Equiv.swap b c * Equiv.swap j₁ j₂
      have hq2A : q2 ∈ alternatingGroup Q.Edge := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hbc, Equiv.Perm.sign_swap hne]
        simp
      have hqP : ((1 : Equiv.Perm Q.Vertex), q2) ∈ baseJointGroup Q :=
        alternatingGroup_prod_le_baseJointGroup Q
          (Subgroup.mem_prod.mpr ⟨(alternatingGroup Q.Vertex).one_mem, hq2A⟩)
      have hq2_conj : q2 * x.2 * q2⁻¹ = x.2⁻¹ := by
        rw [hx2_eq, conj_permThreeCycle, permThreeCycle_inv hab hbc hac]
        have ha' : q2 a = a := by
          simp [q2, Equiv.swap_apply_of_ne_of_ne ha_ne1 ha_ne2, Equiv.swap_apply_of_ne_of_ne hab hac]
        have hb' : q2 b = c := by
          simp [q2, Equiv.swap_apply_of_ne_of_ne hb_ne1 hb_ne2]
        have hc' : q2 c = b := by
          simp [q2, Equiv.swap_apply_of_ne_of_ne hc_ne1 hc_ne2]
        rw [ha', hb', hc']
      set x' := ((1 : Equiv.Perm Q.Vertex), q2) * x * ((1 : Equiv.Perm Q.Vertex), q2)⁻¹
      have hx'_eq : x' = (x.1, x.2⁻¹) := Prod.ext (by simp [x']) hq2_conj
      have hx'S : x' ∈ baseStab Q (fun _ => True) (fun e => e ≠ j₁ ∧ e ≠ j₂) := by
        refine ⟨(baseJointGroup Q).mul_mem ((baseJointGroup Q).mul_mem hqP hmemS.1)
          ((baseJointGroup Q).inv_mem hqP), fun _ h => absurd trivial h, ?_⟩
        intro e he
        rw [hx'_eq]
        change x.2⁻¹ e = e
        apply x.2.injective; rw [perm_apply_inv, hmemS.2.2 e he]
      have hx'A : x' ∈ baseAvoid Q (fun _ => True) (fun e => e ≠ j₁ ∧ e ≠ j₂) := by
        refine Subgroup.subset_closure ⟨hx'S, ((1 : Equiv.Perm Q.Vertex), q2) * p, F₀,
          (baseJointGroup Q).mul_mem hqP hpP, ?_⟩
        simp [x', x, mul_assoc]
      -- Isolate `(1, x.2⁻¹) = (x' * x⁻¹)⁻¹` (wait: `x * x'⁻¹ = (1, x.2 * x.2) = (1, x.2⁻¹)`!)
      have hx2_cube : x.2 * x.2 = x.2⁻¹ := by
        rw [hx2_eq, permThreeCycle_inv hab hbc hac]
        ext e
        by_cases h1 : e = a
        · rw [h1]; simp only [Equiv.Perm.mul_apply]
          rw [permThreeCycle_apply_fst hab hac, permThreeCycle_apply_snd hac hbc,
            permThreeCycle_apply_fst hac hab]
        · by_cases h2 : e = b
          · rw [h2]; simp only [Equiv.Perm.mul_apply]
            rw [permThreeCycle_apply_snd hac hbc, permThreeCycle_apply_thd,
              permThreeCycle_apply_thd]
          · by_cases h3 : e = c
            · rw [h3]; simp only [Equiv.Perm.mul_apply]
              rw [permThreeCycle_apply_thd, permThreeCycle_apply_fst hab hac,
                permThreeCycle_apply_snd hab hbc.symm]
            · simp only [Equiv.Perm.mul_apply]
              rw [permThreeCycle_apply_other h1 h2 h3, permThreeCycle_apply_other h1 h2 h3,
                permThreeCycle_apply_other h1 h3 h2]
      have hsec : ((1 : Equiv.Perm Q.Vertex), x.2⁻¹) ∈
          baseAvoid Q (fun _ => True) (fun e => e ≠ j₁ ∧ e ≠ j₂) := by
        have hm := (baseAvoid Q _ _).mul_mem hxA ((baseAvoid Q _ _).inv_mem hx'A)
        have heq : x * x'⁻¹ = (1, x.2⁻¹) := by
          rw [hx'_eq]; refine Prod.ext (by simp) ?_
          change x.2 * (x.2⁻¹)⁻¹ = x.2⁻¹
          rw [inv_inv, hx2_cube]
        rwa [heq] at hm
      -- Lift both `(1, τ₀⁻¹)` and `(σ₀, 1)` into `N`
      let σ₀ : Equiv.Perm U := rV ⟨x.1, hmemS.2.1⟩
      let τ₀ : Equiv.Perm W := rE ⟨x.2, hmemS.2.2⟩
      have hlift_x : lift (σ₀, τ₀) = x :=
        Prod.ext (congrArg Subtype.val (rV.symm_apply_apply ⟨x.1, hmemS.2.1⟩))
          (congrArg Subtype.val (rE.symm_apply_apply ⟨x.2, hmemS.2.2⟩))
      have hmem₀ : (σ₀, τ₀) ∈ N := Subgroup.mem_comap.mpr (hlift_x.symm ▸ hxA)
      have hτ₀_mem : ((1 : Equiv.Perm U), τ₀) ∈ N := by
        have hlift_inv : lift ((1 : Equiv.Perm U), τ₀⁻¹) = (1, x.2⁻¹) := by
          refine Prod.ext (by simp [lift]) ?_
          change (rE.symm τ₀⁻¹).1 = x.2⁻¹
          rw [map_inv]
          have := congrArg Prod.snd hlift_x
          change (rE.symm τ₀).1 = x.2 at this
          rw [← this]; rfl
        have hinv_mem : ((1 : Equiv.Perm U), τ₀⁻¹) ∈ N :=
          Subgroup.mem_comap.mpr (hlift_inv.symm ▸ hsec)
        simpa using N.inv_mem hinv_mem
      have hσ₀_mem : (σ₀, (1 : Equiv.Perm W)) ∈ N := by
        simpa using N.mul_mem hmem₀ (N.inv_mem hτ₀_mem)
      -- Both `σ₀` (on `U`) and `τ₀` (on `W`) are 3-cycles, so normal closure gives `A_U × A_W`!
      have hW : ∀ w ∈ alternatingGroup W, ((1 : Equiv.Perm U), w) ∈ N := by
        let M : Subgroup (Equiv.Perm W) :=
          { carrier := { w | w ∈ alternatingGroup W ∧ ((1 : Equiv.Perm U), w) ∈ N }
            one_mem' := ⟨(alternatingGroup W).one_mem, N.one_mem⟩
            mul_mem' := fun ha hb => ⟨(alternatingGroup W).mul_mem ha.1 hb.1, by simpa using N.mul_mem ha.2 hb.2⟩
            inv_mem' := fun ha => ⟨(alternatingGroup W).inv_mem ha.1, by simpa using N.inv_mem ha.2⟩ }
        have hMnorm : ∀ g ∈ alternatingGroup W, ∀ n ∈ M, g * n * g⁻¹ ∈ M := by
          intro g hg n hn
          refine ⟨(alternatingGroup W).mul_mem ((alternatingGroup W).mul_mem hg hn.1)
            ((alternatingGroup W).inv_mem hg), ?_⟩
          simpa using hNnorm (1, g) (Subgroup.mem_prod.mpr ⟨(alternatingGroup U).one_mem, hg⟩) (1, n) hn.2
        let aw : W := ⟨a, ha_ne1, ha_ne2⟩
        let bw : W := ⟨b, hb_ne1, hb_ne2⟩
        let cw : W := ⟨c, hc_ne1, hc_ne2⟩
        have habW : aw ≠ bw := fun h => hab (congrArg Subtype.val h)
        have hbcW : bw ≠ cw := fun h => hbc (congrArg Subtype.val h)
        have hacW : aw ≠ cw := fun h => hac (congrArg Subtype.val h)
        have hτeq : τ₀ = permThreeCycle aw bw cw := by
          apply Equiv.Perm.ext; rintro ⟨e, he⟩; apply Subtype.ext
          change x.2 e = (permThreeCycle aw bw cw ⟨e, he⟩).1
          rw [hx2_eq]
          by_cases h1 : e = a
          · have heq : (⟨e, he⟩ : W) = aw := Subtype.ext h1
            rw [heq, h1, permThreeCycle_apply_fst hab hac, permThreeCycle_apply_fst habW hacW]
          · by_cases h2 : e = b
            · have heq : (⟨e, he⟩ : W) = bw := Subtype.ext h2
              rw [heq, h2, permThreeCycle_apply_snd hac hbc, permThreeCycle_apply_snd hacW hbcW]
            · by_cases h3 : e = c
              · have heq : (⟨e, he⟩ : W) = cw := Subtype.ext h3
                rw [heq, h3, permThreeCycle_apply_thd, permThreeCycle_apply_thd]
              · rw [permThreeCycle_apply_other h1 h2 h3,
                  permThreeCycle_apply_other (fun h => h1 (congrArg Subtype.val h))
                    (fun h => h2 (congrArg Subtype.val h)) (fun h => h3 (congrArg Subtype.val h))]
        have hmem : permThreeCycle aw bw cw ∈ M :=
          ⟨permThreeCycle_mem_alternatingGroup habW hbcW, hτeq ▸ hτ₀_mem⟩
        have htop := alternatingGroup_le_of_normal_threeCycle hMnorm habW hbcW hacW hmem
        intro w hw; exact (htop hw).2
      have hU : ∀ u ∈ alternatingGroup U, (u, (1 : Equiv.Perm W)) ∈ N := by
        let M : Subgroup (Equiv.Perm U) :=
          { carrier := { u | u ∈ alternatingGroup U ∧ (u, (1 : Equiv.Perm W)) ∈ N }
            one_mem' := ⟨(alternatingGroup U).one_mem, N.one_mem⟩
            mul_mem' := fun ha hb => ⟨(alternatingGroup U).mul_mem ha.1 hb.1, by simpa using N.mul_mem ha.2 hb.2⟩
            inv_mem' := fun ha => ⟨(alternatingGroup U).inv_mem ha.1, by simpa using N.inv_mem ha.2⟩ }
        have hMnorm : ∀ g ∈ alternatingGroup U, ∀ n ∈ M, g * n * g⁻¹ ∈ M := by
          intro g hg n hn
          refine ⟨(alternatingGroup U).mul_mem ((alternatingGroup U).mul_mem hg hn.1)
            ((alternatingGroup U).inv_mem hg), ?_⟩
          simpa using hNnorm (g, 1) (Subgroup.mem_prod.mpr ⟨hg, (alternatingGroup W).one_mem⟩) (n, 1) hn.2
        have hx1_eq : x.1 = Q.turnVertex F₀ := by
          change p.1 * Q.turnVertex F₀ * p.1⁻¹ = Q.turnVertex F₀; simp [hp1]
        rcases permThreeCycle_of_isCycle_card3 (Q.turnVertex_isCycle F₀)
          (by rw [Q.card_support_turnVertex F₀, hlen3 F₀]) with ⟨va, vb, vc, hvab, hvbc, hvac, hvcyc⟩
        let vau : U := ⟨va, trivial⟩
        let vbu : U := ⟨vb, trivial⟩
        let vcu : U := ⟨vc, trivial⟩
        have hvabU : vau ≠ vbu := fun h => hvab (congrArg Subtype.val h)
        have hvbcU : vbu ≠ vcu := fun h => hvbc (congrArg Subtype.val h)
        have hvacU : vau ≠ vcu := fun h => hvac (congrArg Subtype.val h)
        have hσeq : σ₀ = permThreeCycle vau vbu vcu := by
          apply Equiv.Perm.ext; rintro ⟨v, hv⟩; apply Subtype.ext
          change x.1 v = (permThreeCycle vau vbu vcu ⟨v, hv⟩).1
          rw [hx1_eq, hvcyc]
          by_cases h1 : v = va
          · have heq : (⟨v, hv⟩ : U) = vau := Subtype.ext h1
            rw [heq, h1, permThreeCycle_apply_fst hvab hvac, permThreeCycle_apply_fst hvabU hvacU]
          · by_cases h2 : v = vb
            · have heq : (⟨v, hv⟩ : U) = vbu := Subtype.ext h2
              rw [heq, h2, permThreeCycle_apply_snd hvac hvbc, permThreeCycle_apply_snd hvacU hvbcU]
            · by_cases h3 : v = vc
              · have heq : (⟨v, hv⟩ : U) = vcu := Subtype.ext h3
                rw [heq, h3, permThreeCycle_apply_thd, permThreeCycle_apply_thd]
              · rw [permThreeCycle_apply_other h1 h2 h3,
                  permThreeCycle_apply_other (fun h => h1 (congrArg Subtype.val h))
                    (fun h => h2 (congrArg Subtype.val h)) (fun h => h3 (congrArg Subtype.val h))]
        have hmem : permThreeCycle vau vbu vcu ∈ M :=
          ⟨permThreeCycle_mem_alternatingGroup hvabU hvbcU, hσeq ▸ hσ₀_mem⟩
        have htop := alternatingGroup_le_of_normal_threeCycle hMnorm hvabU hvbcU hvacU hmem
        intro u hu; exact (htop hu).2
      apply le_antisymm (baseAvoid_le_baseStab Q _ _)
      intro y hy
      let yU : Equiv.Perm U := rV ⟨y.1, hy.2.1⟩
      let yW : Equiv.Perm W := rE ⟨y.2, hy.2.2⟩
      have hlift_y : lift (yU, yW) = y :=
        Prod.ext (congrArg Subtype.val (rV.symm_apply_apply ⟨y.1, hy.2.1⟩))
          (congrArg Subtype.val (rE.symm_apply_apply ⟨y.2, hy.2.2⟩))
      have hyP := (mem_baseJointGroup_of_all_odd Q hodd y).mp hy.1
      have hyU : yU ∈ alternatingGroup U := by
        rw [Equiv.Perm.mem_alternatingGroup]
        dsimp only [yU, rV]
        rw [sign_permRestrictEquiv]
        exact Equiv.Perm.mem_alternatingGroup.mp hyP.1
      have hyW : yW ∈ alternatingGroup W := by
        rw [Equiv.Perm.mem_alternatingGroup]
        dsimp only [yW, rE]
        rw [sign_permRestrictEquiv]
        exact Equiv.Perm.mem_alternatingGroup.mp hyP.2
      have hyN : (yU, yW) ∈ N := by simpa using N.mul_mem (hU yU hyU) (hW yW hyW)
      have : lift (yU, yW) ∈ baseAvoid Q _ _ := hyN
      rwa [hlift_y] at this
    · -- `n ≥ 8` all-odd: `|U| ≥ 8`, `|W| ≥ 10`
      have := Q.three_mul_vertex_eq_two_mul_edge
      rcases Q.nonempty_face with ⟨F₀⟩
      rcases exists_conj_turn_avoid_E2 Q h4 F₀ hne with ⟨p, hpP, hmemS, _⟩
      exact baseAvoid_eq_baseStab_of_alt_simple Q _ _ hodd (by omega) (by omega) hpP hmemS
  · have heven : ∃ F : Q.Face, Even (Q.faceLength F) := by
      push Not at hodd; rcases hodd with ⟨F, hF⟩; exact ⟨F, Nat.not_odd_iff_even.mp hF⟩
    rcases heven with ⟨F₀, hF₀ev⟩
    rcases exists_conj_turn_avoid_E2 Q h4 F₀ hne with ⟨p, hpP, hmemS, _⟩
    exact baseAvoid_eq_baseStab_of_even_conj Q _ _ ⟨F₀, hF₀ev⟩ (by omega) (by omega) hF₀ev hpP hmemS

/-- Stabilizer fact (2 distinct vertices): any homomorphism from `baseStab Q (v ≠ i₁ ∧ v ≠ i₂) True`
into an abelian group vanishing on `baseAvoid` is trivial. -/
theorem baseStab_V2_ab_hom_eq_one (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    {i₁ i₂ : Q.Vertex} (hne : i₁ ≠ i₂)
    {A : Type*} [CommGroup A]
    (χ : baseStab Q (fun v => v ≠ i₁ ∧ v ≠ i₂) (fun _ => True) →* A)
    (hkill : ∀ x : baseStab Q (fun v => v ≠ i₁ ∧ v ≠ i₂) (fun _ => True),
      x.1 ∈ baseAvoid Q (fun v => v ≠ i₁ ∧ v ≠ i₂) (fun _ => True) → χ x = 1) :
    ∀ x, χ x = 1 := by
  have hcardV : Nat.card { v : Q.Vertex // v ≠ i₁ ∧ v ≠ i₂ } + 2 = Nat.card Q.Vertex :=
    card_subtype_ne_pair hne
  have hcardE : Nat.card { e : Q.Edge // True } = Nat.card Q.Edge := card_subtype_true
  have hE6 : 6 ≤ Nat.card Q.Edge := by have := Q.three_mul_vertex_eq_two_mul_edge; omega
  by_cases hodd : ∀ F : Q.Face, Odd (Q.faceLength F)
  · rcases all_odd_four_or_eight Q h4 hodd with hV4 | hV8
    · -- `n = 4` all-odd: `baseStab ≃ {1} × A_6`, and `A_6` is perfect!
      let rV := permRestrictEquiv (fun v : Q.Vertex => v ≠ i₁ ∧ v ≠ i₂)
      have hcardU_le2 : Fintype.card { v : Q.Vertex // v ≠ i₁ ∧ v ≠ i₂ } ≤ 2 := by
        rw [← Nat.card_eq_fintype_card]; omega
      have hfirst_one : ∀ x : baseStab Q (fun v => v ≠ i₁ ∧ v ≠ i₂) (fun _ => True), x.1.1 = 1 := by
        intro x
        have hA : rV ⟨x.1.1, x.2.2.1⟩ ∈ alternatingGroup { v : Q.Vertex // v ≠ i₁ ∧ v ≠ i₂ } := by
          rw [Equiv.Perm.mem_alternatingGroup]
          dsimp only [rV]
          rw [sign_permRestrictEquiv]
          exact Equiv.Perm.mem_alternatingGroup.mp ((mem_baseJointGroup_of_all_odd Q hodd _).mp x.2.1).1
        rw [alternatingGroup_eq_bot_of_card_le_two hcardU_le2, Subgroup.mem_bot] at hA
        have := congrArg (fun p => (rV.symm p).1) hA
        rw [rV.symm_apply_apply] at this
        simpa using this
      let embed : alternatingGroup Q.Edge →* baseStab Q (fun v => v ≠ i₁ ∧ v ≠ i₂) (fun _ => True) :=
        { toFun := fun b => ⟨(1, b.1),
            ⟨(mem_baseJointGroup_of_all_odd Q hodd _).mpr ⟨(alternatingGroup Q.Vertex).one_mem, b.2⟩,
             fun _ _ => rfl, fun _ h => absurd trivial h⟩⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hcomm_kill : commutator (alternatingGroup Q.Edge) ≤ (χ.comp embed).ker := by
        rw [commutator, Subgroup.commutator_le]
        intro a _ b _
        rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
        rw [mul_assoc ((χ.comp embed) a), mul_comm ((χ.comp embed) b), ← mul_assoc ((χ.comp embed) a),
          mul_inv_cancel, one_mul, mul_inv_cancel]
      have htop : commutator (alternatingGroup Q.Edge) = ⊤ :=
        commutator_alternatingGroup_eq_top (by rw [← Nat.card_eq_fintype_card]; omega)
      rw [htop, top_le_iff] at hcomm_kill
      intro x
      have hx2 : x.1.2 ∈ alternatingGroup Q.Edge :=
        ((mem_baseJointGroup_of_all_odd Q hodd _).mp x.2.1).2
      have hxeq : x = embed ⟨x.1.2, hx2⟩ := Subtype.ext (Prod.ext (hfirst_one x) rfl)
      rw [hxeq]
      have hmem : (⟨x.1.2, hx2⟩ : alternatingGroup Q.Edge) ∈ (χ.comp embed).ker := by
        rw [hcomm_kill]; exact Subgroup.mem_top _
      exact hmem
    · -- `n ≥ 8` all-odd: `baseAvoid = baseStab`!
      rcases all_odd_eight_exists_face_miss_three Q hf4 hV8 hodd with ⟨F₀, hmiss⟩
      rcases exists_conj_turn_avoid_V2 Q h4 F₀ (by omega) hne with ⟨p, hpP, hmemS, _⟩
      have heq := baseAvoid_eq_baseStab_of_alt_simple Q _ _ hodd (by omega) (by omega) hpP hmemS
      intro x; exact hkill x (heq.symm ▸ x.2)
  · -- Even face exists: `baseAvoid = baseStab`!
    have heven : ∃ F : Q.Face, Even (Q.faceLength F) := by
      push Not at hodd; rcases hodd with ⟨F, hF⟩; exact ⟨F, Nat.not_odd_iff_even.mp hF⟩
    rcases exists_even_face_miss_two Q hf4 heven with ⟨F₀, hF₀ev, hmiss⟩
    rcases exists_conj_turn_avoid_V2 Q h4 F₀ hmiss hne with ⟨p, hpP, hmemS, _⟩
    have heq := baseAvoid_eq_baseStab_of_even_conj Q _ _ heven (by omega) (by omega) hF₀ev hpP hmemS
    intro x; exact hkill x (heq.symm ▸ x.2)

end BaseStabilizers

/-! ### Kernel Slot Surjectivity (`kernel_slotV_surj`, `kernel_slotE_surj`) and Two-Slot Hom Vanishing -/

namespace CoveringTransportData

variable {D DQ : Type} [Fintype D] [DecidableEq D] [Fintype DQ] [DecidableEq DQ]
variable {M : OrientedCubicMap D} {Q : OrientedCubicMap DQ} {π : D → DQ} {d : ℕ}
variable (td : CoveringTransportData M Q π d)

private lemma localV_conj_turn_eq_one_of_fixed (h : M.rubikGroup) (F : M.Face) (i : Q.Vertex)
    (hfix : ((td.basePos h).1 * Q.turnVertex (td.hcov.faceEquiv F) * (td.basePos h).1⁻¹) i = i) :
    td.localV (h * td.faceTurnGen F * h⁻¹) i = 1 := by
  set i₀ := (td.basePos h).1⁻¹ i
  have hFfix : Q.turnVertex (td.hcov.faceEquiv F) i₀ = i₀ := by
    apply (td.basePos h).1.injective
    have : (td.basePos h).1 (Q.turnVertex (td.hcov.faceEquiv F) i₀) = i := hfix
    rw [this, perm_apply_inv]
  have hF1 : td.localV (td.faceTurnGen F) i₀ = 1 := td.faceTurn_localV_of_fixed F hFfix
  have hp1 : (td.basePos h⁻¹).1 i = i₀ := by rw [map_inv]; rfl
  have hp2 : (td.basePos (td.faceTurnGen F * h⁻¹)).1 i = i₀ := by
    rw [map_mul]; change (td.basePos (td.faceTurnGen F)).1 ((td.basePos h⁻¹).1 i) = i₀
    rw [hp1, td.basePos_faceTurn]; exact hFfix
  rw [mul_assoc, td.localV_mul h (td.faceTurnGen F * h⁻¹) i, hp2,
    td.localV_mul (td.faceTurnGen F) h⁻¹ i, hp1, hF1, one_mul, td.localV_inv h i]
  exact mul_inv_cancel _

private lemma localE_conj_turn_eq_one_of_fixed (h : M.rubikGroup) (F : M.Face) (j : Q.Edge)
    (hfix : ((td.basePos h).2 * Q.turnEdge (td.hcov.faceEquiv F) * (td.basePos h).2⁻¹) j = j) :
    td.localE (h * td.faceTurnGen F * h⁻¹) j = 1 := by
  set j₀ := (td.basePos h).2⁻¹ j
  have hFfix : Q.turnEdge (td.hcov.faceEquiv F) j₀ = j₀ := by
    apply (td.basePos h).2.injective
    have : (td.basePos h).2 (Q.turnEdge (td.hcov.faceEquiv F) j₀) = j := hfix
    rw [this, perm_apply_inv]
  have hF1 : td.localE (td.faceTurnGen F) j₀ = 1 := td.faceTurn_localE_of_fixed F hFfix
  have hp1 : (td.basePos h⁻¹).2 j = j₀ := by rw [map_inv]; rfl
  have hp2 : (td.basePos (td.faceTurnGen F * h⁻¹)).2 j = j₀ := by
    rw [map_mul]; change (td.basePos (td.faceTurnGen F)).2 ((td.basePos h⁻¹).2 j) = j₀
    rw [hp1, td.basePos_faceTurn]; exact hFfix
  rw [mul_assoc, td.localE_mul h (td.faceTurnGen F * h⁻¹) j, hp2,
    td.localE_mul (td.faceTurnGen F) h⁻¹ j, hp1, hF1, one_mul, td.localE_inv h j]
  exact mul_inv_cancel _

/-- Surjectivity of the kernel `K` onto the full local group `G × C_3` at every base vertex `i`. -/
theorem kernel_slotV_surj (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q) (i : Q.Vertex) :
    Function.Surjective (fun k : td.K => (td.kCoord k).1 i) := by
  let Si : Subgroup M.rubikGroup :=
    { carrier := { g | (td.basePos g).1 i = i }
      one_mem' := by simp
      mul_mem' := fun ha hb => by
        change (td.basePos _).1 i = i at ha hb ⊢
        rw [map_mul]; change (td.basePos _).1 ((td.basePos _).1 i) = i; rw [hb, ha]
      inv_mem' := fun ha => by
        change (td.basePos _).1 i = i at ha ⊢
        rw [map_inv]; change (td.basePos _).1⁻¹ i = i
        apply (td.basePos _).1.injective; rw [perm_apply_inv, ha] }
  let φ : Si →* td.G × Multiplicative (ZMod 3) :=
    { toFun := fun g => td.localV g.1 i
      map_one' := td.localV_one i
      map_mul' := fun g₁ g₂ => by
        change td.localV (g₁.1 * g₂.1) i = td.localV g₁.1 i * td.localV g₂.1 i
        rw [td.localV_mul, g₂.2] }
  have hφ_surj : Function.Surjective φ := by
    intro a
    rcases td.localV_stab_surj i a with ⟨g, hgp, hgl⟩
    exact ⟨⟨g, hgp⟩, hgl⟩
  let H : Subgroup (td.G × Multiplicative (ZMod 3)) :=
    { carrier := { a | ∃ k : td.K, (td.kCoord k).1 i = a }
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
        exact ⟨k₁ * k₂, by simp [map_mul]⟩
      inv_mem' := by
        rintro _ ⟨k, rfl⟩
        exact ⟨k⁻¹, by simp [map_inv]⟩ }
  have hHnorm : H.Normal := by
    refine ⟨fun a ha b => ?_⟩
    rcases ha with ⟨k, rfl⟩
    rcases hφ_surj b with ⟨g, rfl⟩
    refine ⟨⟨g.1 * k.1 * g.1⁻¹, td.conj_mem_K g.1 k⟩, ?_⟩
    have hc := (td.kCoord_conj g.1 k).1 i
    have hginv : (td.basePos g.1).1⁻¹ i = i := by
      apply (td.basePos g.1).1.injective; rw [perm_apply_inv, g.2]
    rw [hginv] at hc
    exact hc
  let ψ : Si →* (td.G × Multiplicative (ZMod 3)) ⧸ H := (QuotientGroup.mk' H).comp φ
  have hψ_ker : ∀ g₁ g₂ : Si, td.basePos g₁.1 = td.basePos g₂.1 → ψ g₁ = ψ g₂ := by
    intro g₁ g₂ heq
    have hK : g₁.1⁻¹ * g₂.1 ∈ td.K := by
      change td.basePos (g₁.1⁻¹ * g₂.1) = 1
      rw [map_mul, map_inv, heq, inv_mul_cancel]
    have hmemH : φ (g₁⁻¹ * g₂) ∈ H := ⟨⟨g₁.1⁻¹ * g₂.1, hK⟩, rfl⟩
    have h1 : ψ (g₁⁻¹ * g₂) = 1 := (QuotientGroup.eq_one_iff _).mpr hmemH
    rw [map_mul, map_inv] at h1
    exact (eq_of_inv_mul_eq_one h1)
  have hbase_mem : ∀ p ∈ baseStab Q (fun v => v ≠ i) (fun _ => True),
      ∃ g : Si, td.basePos g.1 = p := by
    intro p hp
    have hpR : p ∈ td.basePos.range := hP.symm ▸ hp.1
    rcases hpR with ⟨g, hgp⟩
    have hgi : (td.basePos g).1 i = i := by rw [hgp]; exact hp.2.1 i (by simp)
    exact ⟨⟨g, hgi⟩, hgp⟩
  let factor : baseStab Q (fun v => v ≠ i) (fun _ => True) →* (td.G × Multiplicative (ZMod 3)) ⧸ H :=
    { toFun := fun p => ψ (hbase_mem p.1 p.2).choose
      map_one' := by
        have h := hψ_ker (hbase_mem 1 (baseStab Q _ _).one_mem).choose 1
          (by rw [(hbase_mem 1 (baseStab Q _ _).one_mem).choose_spec]; exact (map_one td.basePos).symm)
        rw [h, map_one]
      map_mul' := fun p₁ p₂ => by
        have h := hψ_ker (hbase_mem (p₁ * p₂).1 (p₁ * p₂).2).choose
          ((hbase_mem p₁.1 p₁.2).choose * (hbase_mem p₂.1 p₂.2).choose)
          (by
            rw [(hbase_mem (p₁ * p₂).1 (p₁ * p₂).2).choose_spec]
            change p₁.1 * p₂.1 = td.basePos ((hbase_mem p₁.1 p₁.2).choose.1 * (hbase_mem p₂.1 p₂.2).choose.1)
            rw [map_mul, (hbase_mem p₁.1 p₁.2).choose_spec, (hbase_mem p₂.1 p₂.2).choose_spec])
        rw [h, map_mul] }
  have hfactor_avoid : ∀ p : baseStab Q (fun v => v ≠ i) (fun _ => True),
      p.1 ∈ baseAvoid Q (fun v => v ≠ i) (fun _ => True) → factor p = 1 := by
    intro p hp
    have hle : baseAvoid Q (fun v => v ≠ i) (fun _ => True) ≤
        { x | ∃ h : x ∈ baseStab Q (fun v => v ≠ i) (fun _ => True), factor ⟨x, h⟩ = 1 } := by
      let Ksub : Subgroup (Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge) :=
        { carrier := { x | ∃ h : x ∈ baseStab Q (fun v => v ≠ i) (fun _ => True), factor ⟨x, h⟩ = 1 }
          one_mem' := ⟨(baseStab Q _ _).one_mem, map_one factor⟩
          mul_mem' := by
            rintro x y ⟨hx, hfx⟩ ⟨hy, hfy⟩
            refine ⟨(baseStab Q _ _).mul_mem hx hy, ?_⟩
            change factor (⟨x, hx⟩ * ⟨y, hy⟩) = 1
            rw [map_mul, hfx, hfy, mul_one]
          inv_mem' := by
            rintro x ⟨hx, hfx⟩
            refine ⟨(baseStab Q _ _).inv_mem hx, ?_⟩
            change factor (⟨x, hx⟩⁻¹) = 1
            rw [map_inv, hfx, inv_one] }
      change baseAvoid Q _ _ ≤ Ksub
      rw [baseAvoid, Subgroup.closure_le]
      rintro x ⟨hxS, q, F', hqP, rfl⟩
      refine ⟨hxS, ?_⟩
      rcases (hP.symm ▸ hqP : q ∈ td.basePos.range) with ⟨h, hh⟩
      let F := td.hcov.faceEquiv.symm F'
      have hF : td.hcov.faceEquiv F = F' := Equiv.apply_symm_apply _ _
      let gconj : M.rubikGroup := h * td.faceTurnGen F * h⁻¹
      have hgpos : td.basePos gconj = q * (Q.turnVertex F', Q.turnEdge F') * q⁻¹ := by
        simp only [gconj, map_mul, map_inv, hh, td.basePos_faceTurn, hF]
      have hgi : (td.basePos gconj).1 i = i := by rw [hgpos]; exact hxS.2.1 i (by simp)
      have hfix : ((td.basePos h).1 * Q.turnVertex (td.hcov.faceEquiv F) * (td.basePos h).1⁻¹) i = i := by
        simpa [hh, hF] using hxS.2.1 i (by simp)
      have hloc : td.localV gconj i = 1 := td.localV_conj_turn_eq_one_of_fixed h F i hfix
      have hsame := hψ_ker (hbase_mem _ hxS).choose ⟨gconj, hgi⟩
        (by rw [(hbase_mem _ hxS).choose_spec, hgpos])
      change ψ (hbase_mem _ hxS).choose = 1
      rw [hsame]
      change QuotientGroup.mk' H (td.localV gconj i) = 1
      rw [hloc, map_one]
    rcases hle hp with ⟨_, h1⟩
    exact h1
  have hEqTop := baseAvoid_V1_eq_baseStab Q h4 hf4 i
  intro a
  rcases hφ_surj a with ⟨g, rfl⟩
  have hgpS : td.basePos g.1 ∈ baseStab Q (fun v => v ≠ i) (fun _ => True) :=
    ⟨hP ▸ ⟨g.1, rfl⟩, fun x hx => by
      have hxi : x = i := by push Not at hx; exact hx
      rw [hxi]; exact g.2, fun _ h => absurd trivial h⟩
  have h1 : factor ⟨td.basePos g.1, hgpS⟩ = 1 := hfactor_avoid _ (hEqTop.symm ▸ hgpS)
  have h2 : ψ g = 1 := by
    have hsame := hψ_ker g (hbase_mem _ hgpS).choose (by rw [(hbase_mem _ hgpS).choose_spec])
    rw [hsame]; exact h1
  have hmemH : φ g ∈ H := (QuotientGroup.eq_one_iff _).mp h2
  exact hmemH

/-- Surjectivity of the kernel `K` onto the full local group `G × C_2` at every base edge `j`. -/
theorem kernel_slotE_surj (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q) (j : Q.Edge) :
    Function.Surjective (fun k : td.K => (td.kCoord k).2 j) := by
  let Sj : Subgroup M.rubikGroup :=
    { carrier := { g | (td.basePos g).2 j = j }
      one_mem' := by simp
      mul_mem' := fun ha hb => by
        change (td.basePos _).2 j = j at ha hb ⊢
        rw [map_mul]; change (td.basePos _).2 ((td.basePos _).2 j) = j; rw [hb, ha]
      inv_mem' := fun ha => by
        change (td.basePos _).2 j = j at ha ⊢
        rw [map_inv]; change (td.basePos _).2⁻¹ j = j
        apply (td.basePos _).2.injective; rw [perm_apply_inv, ha] }
  let φ : Sj →* td.G × Multiplicative (ZMod 2) :=
    { toFun := fun g => td.localE g.1 j
      map_one' := td.localE_one j
      map_mul' := fun g₁ g₂ => by
        change td.localE (g₁.1 * g₂.1) j = td.localE g₁.1 j * td.localE g₂.1 j
        rw [td.localE_mul, g₂.2] }
  have hφ_surj : Function.Surjective φ := by
    intro b
    rcases td.localE_stab_surj j b with ⟨g, hgp, hgl⟩
    exact ⟨⟨g, hgp⟩, hgl⟩
  let H : Subgroup (td.G × Multiplicative (ZMod 2)) :=
    { carrier := { b | ∃ k : td.K, (td.kCoord k).2 j = b }
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
        exact ⟨k₁ * k₂, by simp [map_mul]⟩
      inv_mem' := by
        rintro _ ⟨k, rfl⟩
        exact ⟨k⁻¹, by simp [map_inv]⟩ }
  have hHnorm : H.Normal := by
    refine ⟨fun a ha b => ?_⟩
    rcases ha with ⟨k, rfl⟩
    rcases hφ_surj b with ⟨g, rfl⟩
    refine ⟨⟨g.1 * k.1 * g.1⁻¹, td.conj_mem_K g.1 k⟩, ?_⟩
    have hc := (td.kCoord_conj g.1 k).2 j
    have hginv : (td.basePos g.1).2⁻¹ j = j := by
      apply (td.basePos g.1).2.injective; rw [perm_apply_inv, g.2]
    rw [hginv] at hc
    exact hc
  let ψ : Sj →* (td.G × Multiplicative (ZMod 2)) ⧸ H := (QuotientGroup.mk' H).comp φ
  have hψ_ker : ∀ g₁ g₂ : Sj, td.basePos g₁.1 = td.basePos g₂.1 → ψ g₁ = ψ g₂ := by
    intro g₁ g₂ heq
    have hK : g₁.1⁻¹ * g₂.1 ∈ td.K := by
      change td.basePos (g₁.1⁻¹ * g₂.1) = 1
      rw [map_mul, map_inv, heq, inv_mul_cancel]
    have hmemH : φ (g₁⁻¹ * g₂) ∈ H := ⟨⟨g₁.1⁻¹ * g₂.1, hK⟩, rfl⟩
    have h1 : ψ (g₁⁻¹ * g₂) = 1 := (QuotientGroup.eq_one_iff _).mpr hmemH
    rw [map_mul, map_inv] at h1
    exact eq_of_inv_mul_eq_one h1
  have hbase_mem : ∀ p ∈ baseStab Q (fun _ => True) (fun e => e ≠ j),
      ∃ g : Sj, td.basePos g.1 = p := by
    intro p hp
    have hpR : p ∈ td.basePos.range := hP.symm ▸ hp.1
    rcases hpR with ⟨g, hgp⟩
    have hgj : (td.basePos g).2 j = j := by rw [hgp]; exact hp.2.2 j (by simp)
    exact ⟨⟨g, hgj⟩, hgp⟩
  let factor : baseStab Q (fun _ => True) (fun e => e ≠ j) →* (td.G × Multiplicative (ZMod 2)) ⧸ H :=
    { toFun := fun p => ψ (hbase_mem p.1 p.2).choose
      map_one' := by
        have h := hψ_ker (hbase_mem 1 (baseStab Q _ _).one_mem).choose 1
          (by rw [(hbase_mem 1 (baseStab Q _ _).one_mem).choose_spec]; exact (map_one td.basePos).symm)
        rw [h, map_one]
      map_mul' := fun p₁ p₂ => by
        have h := hψ_ker (hbase_mem (p₁ * p₂).1 (p₁ * p₂).2).choose
          ((hbase_mem p₁.1 p₁.2).choose * (hbase_mem p₂.1 p₂.2).choose)
          (by
            rw [(hbase_mem (p₁ * p₂).1 (p₁ * p₂).2).choose_spec]
            change p₁.1 * p₂.1 = td.basePos ((hbase_mem p₁.1 p₁.2).choose.1 * (hbase_mem p₂.1 p₂.2).choose.1)
            rw [map_mul, (hbase_mem p₁.1 p₁.2).choose_spec, (hbase_mem p₂.1 p₂.2).choose_spec])
        rw [h, map_mul] }
  have hfactor_avoid : ∀ p : baseStab Q (fun _ => True) (fun e => e ≠ j),
      p.1 ∈ baseAvoid Q (fun _ => True) (fun e => e ≠ j) → factor p = 1 := by
    intro p hp
    let Ksub : Subgroup (Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge) :=
      { carrier := { x | ∃ h : x ∈ baseStab Q (fun _ => True) (fun e => e ≠ j), factor ⟨x, h⟩ = 1 }
        one_mem' := ⟨(baseStab Q _ _).one_mem, map_one factor⟩
        mul_mem' := by
          rintro x y ⟨hx, hfx⟩ ⟨hy, hfy⟩
          refine ⟨(baseStab Q _ _).mul_mem hx hy, ?_⟩
          change factor (⟨x, hx⟩ * ⟨y, hy⟩) = 1
          rw [map_mul, hfx, hfy, mul_one]
        inv_mem' := by
          rintro x ⟨hx, hfx⟩
          refine ⟨(baseStab Q _ _).inv_mem hx, ?_⟩
          change factor (⟨x, hx⟩⁻¹) = 1
          rw [map_inv, hfx, inv_one] }
    have hle : baseAvoid Q (fun _ => True) (fun e => e ≠ j) ≤ Ksub := by
      rw [baseAvoid, Subgroup.closure_le]
      rintro x ⟨hxS, q, F', hqP, rfl⟩
      refine ⟨hxS, ?_⟩
      rcases (hP.symm ▸ hqP : q ∈ td.basePos.range) with ⟨h, hh⟩
      let F := td.hcov.faceEquiv.symm F'
      have hF : td.hcov.faceEquiv F = F' := Equiv.apply_symm_apply _ _
      let gconj : M.rubikGroup := h * td.faceTurnGen F * h⁻¹
      have hgpos : td.basePos gconj = q * (Q.turnVertex F', Q.turnEdge F') * q⁻¹ := by
        simp only [gconj, map_mul, map_inv, hh, td.basePos_faceTurn, hF]
      have hgj : (td.basePos gconj).2 j = j := by rw [hgpos]; exact hxS.2.2 j (by simp)
      have hfix : ((td.basePos h).2 * Q.turnEdge (td.hcov.faceEquiv F) * (td.basePos h).2⁻¹) j = j := by
        simpa [hh, hF] using hxS.2.2 j (by simp)
      have hloc : td.localE gconj j = 1 := td.localE_conj_turn_eq_one_of_fixed h F j hfix
      have hsame := hψ_ker (hbase_mem _ hxS).choose ⟨gconj, hgj⟩
        (by rw [(hbase_mem _ hxS).choose_spec, hgpos])
      change ψ (hbase_mem _ hxS).choose = 1
      rw [hsame]
      change QuotientGroup.mk' H (td.localE gconj j) = 1
      rw [hloc, map_one]
    rcases hle hp with ⟨_, h1⟩
    exact h1
  let _ := hf4
  have hEqTop := baseAvoid_E1_eq_baseStab Q h4 j
  intro b
  rcases hφ_surj b with ⟨g, rfl⟩
  have hgpS : td.basePos g.1 ∈ baseStab Q (fun _ => True) (fun e => e ≠ j) :=
    ⟨hP ▸ ⟨g.1, rfl⟩, fun _ h => absurd trivial h, fun x hx => by
      have hxj : x = j := by push Not at hx; exact hx
      rw [hxj]; exact g.2⟩
  have h1 : factor ⟨td.basePos g.1, hgpS⟩ = 1 := hfactor_avoid _ (hEqTop.symm ▸ hgpS)
  have h2 : ψ g = 1 := by
    have hsame := hψ_ker g (hbase_mem _ hgpS).choose (by rw [(hbase_mem _ hgpS).choose_spec])
    rw [hsame]; exact h1
  exact (QuotientGroup.eq_one_iff _).mp h2

/-! ## Section 5: Separating the Abelian Coordinates (§4) -/

/-- Coordinatewise abelianization projection on local vertex transport `G × C_3 →* B × C_3`. -/
noncomputable def abVHom :
    td.G × Multiplicative (ZMod 3) →* Abelianization td.G × Multiplicative (ZMod 3) where
  toFun x := (Abelianization.of x.1, x.2)
  map_one' := Prod.ext (map_one Abelianization.of) rfl
  map_mul' _ _ := Prod.ext (map_mul Abelianization.of _ _) rfl

/-- Coordinatewise abelianization projection on local edge transport `G × C_2 →* B × C_2`. -/
noncomputable def abEHom :
    td.G × Multiplicative (ZMod 2) →* Abelianization td.G × Multiplicative (ZMod 2) where
  toFun x := (Abelianization.of x.1, x.2)
  map_one' := Prod.ext (map_one Abelianization.of) rfl
  map_mul' _ _ := Prod.ext (map_mul Abelianization.of _ _) rfl

/-- Conjugation by `baseJointGroup Q` permutes coordinates in `td.kAb.range`. -/
lemma kAb_conj_of_mem_baseJointGroup (hP : td.basePos.range = baseJointGroup Q)
    {σ : Equiv.Perm Q.Vertex} {τ : Equiv.Perm Q.Edge}
    (hp : (σ, τ) ∈ baseJointGroup Q)
    {v : Q.Vertex → Abelianization td.G × Multiplicative (ZMod 3)}
    {e : Q.Edge → Abelianization td.G × Multiplicative (ZMod 2)}
    (hmem : (v, e) ∈ td.kAb.range) :
    (fun i => v (σ⁻¹ i), fun j => e (τ⁻¹ j)) ∈ td.kAb.range := by
  rcases (hP.symm ▸ hp : (σ, τ) ∈ td.basePos.range) with ⟨g, hg⟩
  rcases hmem with ⟨k, hk⟩
  refine ⟨⟨g * k.1 * g⁻¹, td.conj_mem_K g k⟩, ?_⟩
  rw [td.kAb_conj g k, hk, hg]

/-- Any homomorphism from the pointwise stabilizer of two distinct vertices in `M.rubikGroup`
into an abelian group vanishing on `K` and on conjugated face turns fixing both vertices is trivial. -/
private lemma stabV2_ab_hom_eq_one (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q) {i₁ i₂ : Q.Vertex} (hne : i₁ ≠ i₂)
    {A : Type*} [CommGroup A] (f : M.rubikGroup → A)
    (hmul : ∀ g₁ g₂ : M.rubikGroup,
      (td.basePos g₁).1 i₁ = i₁ → (td.basePos g₁).1 i₂ = i₂ →
      (td.basePos g₂).1 i₁ = i₁ → (td.basePos g₂).1 i₂ = i₂ →
      f (g₁ * g₂) = f g₁ * f g₂)
    (hK : ∀ k : td.K, f k.1 = 1)
    (hconj : ∀ (h : M.rubikGroup) (F : M.Face),
      (td.basePos (h * td.faceTurnGen F * h⁻¹)).1 i₁ = i₁ →
      (td.basePos (h * td.faceTurnGen F * h⁻¹)).1 i₂ = i₂ →
      f (h * td.faceTurnGen F * h⁻¹) = 1) :
    ∀ g : M.rubikGroup, (td.basePos g).1 i₁ = i₁ → (td.basePos g).1 i₂ = i₂ → f g = 1 := by
  let S : Subgroup M.rubikGroup :=
    { carrier := { g | (td.basePos g).1 i₁ = i₁ ∧ (td.basePos g).1 i₂ = i₂ }
      one_mem' := by simp
      mul_mem' := fun ha hb => by
        change (td.basePos _).1 i₁ = i₁ ∧ (td.basePos _).1 i₂ = i₂ at ha hb ⊢
        rw [map_mul]
        exact ⟨by change (td.basePos _).1 ((td.basePos _).1 i₁) = i₁; rw [hb.1, ha.1],
               by change (td.basePos _).1 ((td.basePos _).1 i₂) = i₂; rw [hb.2, ha.2]⟩
      inv_mem' := fun ha => by
        change (td.basePos _).1 i₁ = i₁ ∧ (td.basePos _).1 i₂ = i₂ at ha ⊢
        rw [map_inv]
        exact ⟨by change (td.basePos _).1⁻¹ i₁ = i₁; apply (td.basePos _).1.injective; rw [perm_apply_inv, ha.1],
               by change (td.basePos _).1⁻¹ i₂ = i₂; apply (td.basePos _).1.injective; rw [perm_apply_inv, ha.2]⟩ }
  let φ : S →* A :=
    { toFun := fun g => f g.1
      map_one' := hK 1
      map_mul' := fun g₁ g₂ => hmul g₁.1 g₂.1 g₁.2.1 g₁.2.2 g₂.2.1 g₂.2.2 }
  have hφ_ker : ∀ g₁ g₂ : S, td.basePos g₁.1 = td.basePos g₂.1 → φ g₁ = φ g₂ := by
    intro g₁ g₂ heq
    have hKmem : g₁.1⁻¹ * g₂.1 ∈ td.K := by
      change td.basePos (g₁.1⁻¹ * g₂.1) = 1
      rw [map_mul, map_inv, heq, inv_mul_cancel]
    have h1 : φ (g₁⁻¹ * g₂) = 1 := hK ⟨g₁.1⁻¹ * g₂.1, hKmem⟩
    rw [map_mul, map_inv] at h1
    exact eq_of_inv_mul_eq_one h1
  have hbase_mem : ∀ p ∈ baseStab Q (fun v => v ≠ i₁ ∧ v ≠ i₂) (fun _ => True),
      ∃ g : S, td.basePos g.1 = p := by
    intro p hp
    rcases (hP.symm ▸ hp.1 : p ∈ td.basePos.range) with ⟨g, hgp⟩
    have hg1 : (td.basePos g).1 i₁ = i₁ := by rw [hgp]; exact hp.2.1 i₁ (by simp)
    have hg2 : (td.basePos g).1 i₂ = i₂ := by rw [hgp]; exact hp.2.1 i₂ (by simp)
    exact ⟨⟨g, hg1, hg2⟩, hgp⟩
  let χ : baseStab Q (fun v => v ≠ i₁ ∧ v ≠ i₂) (fun _ => True) →* A :=
    { toFun := fun p => φ (hbase_mem p.1 p.2).choose
      map_one' := by
        have h := hφ_ker (hbase_mem 1 (baseStab Q _ _).one_mem).choose 1
          (by rw [(hbase_mem 1 (baseStab Q _ _).one_mem).choose_spec]; exact (map_one td.basePos).symm)
        rw [h, map_one]
      map_mul' := fun p₁ p₂ => by
        have h := hφ_ker (hbase_mem (p₁ * p₂).1 (p₁ * p₂).2).choose
          ((hbase_mem p₁.1 p₁.2).choose * (hbase_mem p₂.1 p₂.2).choose)
          (by
            rw [(hbase_mem (p₁ * p₂).1 (p₁ * p₂).2).choose_spec]
            change p₁.1 * p₂.1 = td.basePos ((hbase_mem p₁.1 p₁.2).choose.1 * (hbase_mem p₂.1 p₂.2).choose.1)
            rw [map_mul, (hbase_mem p₁.1 p₁.2).choose_spec, (hbase_mem p₂.1 p₂.2).choose_spec])
        rw [h, map_mul] }
  have hkill : ∀ x : baseStab Q (fun v => v ≠ i₁ ∧ v ≠ i₂) (fun _ => True),
      x.1 ∈ baseAvoid Q (fun v => v ≠ i₁ ∧ v ≠ i₂) (fun _ => True) → χ x = 1 := by
    intro x hx
    let Ksub : Subgroup (Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge) :=
      { carrier := { y | ∃ h : y ∈ baseStab Q (fun v => v ≠ i₁ ∧ v ≠ i₂) (fun _ => True), χ ⟨y, h⟩ = 1 }
        one_mem' := ⟨(baseStab Q _ _).one_mem, map_one χ⟩
        mul_mem' := by
          rintro y₁ y₂ ⟨h1, hc1⟩ ⟨h2, hc2⟩
          refine ⟨(baseStab Q _ _).mul_mem h1 h2, ?_⟩
          change χ (⟨y₁, h1⟩ * ⟨y₂, h2⟩) = 1
          rw [map_mul, hc1, hc2, mul_one]
        inv_mem' := by
          rintro y ⟨hy, hcy⟩
          refine ⟨(baseStab Q _ _).inv_mem hy, ?_⟩
          change χ (⟨y, hy⟩⁻¹) = 1
          rw [map_inv, hcy, inv_one] }
    have hle : baseAvoid Q (fun v => v ≠ i₁ ∧ v ≠ i₂) (fun _ => True) ≤ Ksub := by
      rw [baseAvoid, Subgroup.closure_le]
      rintro y ⟨hyS, q, F', hqP, rfl⟩
      refine ⟨hyS, ?_⟩
      rcases (hP.symm ▸ hqP : q ∈ td.basePos.range) with ⟨h, hh⟩
      let F := td.hcov.faceEquiv.symm F'
      have hF : td.hcov.faceEquiv F = F' := Equiv.apply_symm_apply _ _
      let gconj : M.rubikGroup := h * td.faceTurnGen F * h⁻¹
      have hgpos : td.basePos gconj = q * (Q.turnVertex F', Q.turnEdge F') * q⁻¹ := by
        simp only [gconj, map_mul, map_inv, hh, td.basePos_faceTurn, hF]
      have hg1 : (td.basePos gconj).1 i₁ = i₁ := by rw [hgpos]; exact hyS.2.1 i₁ (by simp)
      have hg2 : (td.basePos gconj).1 i₂ = i₂ := by rw [hgpos]; exact hyS.2.1 i₂ (by simp)
      have hsame := hφ_ker (hbase_mem _ hyS).choose ⟨gconj, hg1, hg2⟩
        (by rw [(hbase_mem _ hyS).choose_spec, hgpos])
      change φ (hbase_mem _ hyS).choose = 1
      rw [hsame]
      exact hconj h F hg1 hg2
    rcases hle hx with ⟨_, h1⟩
    exact h1
  have hall := baseStab_V2_ab_hom_eq_one Q h4 hf4 hne χ hkill
  intro g hg1 hg2
  have hgpS : td.basePos g ∈ baseStab Q (fun v => v ≠ i₁ ∧ v ≠ i₂) (fun _ => True) :=
    ⟨hP ▸ ⟨g, rfl⟩, fun v hv => by
      have h12 : v = i₁ ∨ v = i₂ := by tauto
      rcases h12 with rfl | rfl
      · exact hg1
      · exact hg2, fun _ h => absurd trivial h⟩
  have hsame := hφ_ker ⟨g, hg1, hg2⟩ (hbase_mem _ hgpS).choose
    (by rw [(hbase_mem _ hgpS).choose_spec])
  change φ ⟨g, hg1, hg2⟩ = 1
  rw [hsame]
  exact hall ⟨td.basePos g, hgpS⟩

/-- Any homomorphism from the pointwise stabilizer of two distinct edges in `M.rubikGroup`
into an abelian group vanishing on `K` and on conjugated face turns fixing both edges is trivial. -/
private lemma stabE2_ab_hom_eq_one (h4 : 4 ≤ Nat.card Q.Vertex)
    (hP : td.basePos.range = baseJointGroup Q) {j₁ j₂ : Q.Edge} (hne : j₁ ≠ j₂)
    {A : Type*} [CommGroup A] (f : M.rubikGroup → A)
    (hmul : ∀ g₁ g₂ : M.rubikGroup,
      (td.basePos g₁).2 j₁ = j₁ → (td.basePos g₁).2 j₂ = j₂ →
      (td.basePos g₂).2 j₁ = j₁ → (td.basePos g₂).2 j₂ = j₂ →
      f (g₁ * g₂) = f g₁ * f g₂)
    (hK : ∀ k : td.K, f k.1 = 1)
    (hconj : ∀ (h : M.rubikGroup) (F : M.Face),
      (td.basePos (h * td.faceTurnGen F * h⁻¹)).2 j₁ = j₁ →
      (td.basePos (h * td.faceTurnGen F * h⁻¹)).2 j₂ = j₂ →
      f (h * td.faceTurnGen F * h⁻¹) = 1) :
    ∀ g : M.rubikGroup, (td.basePos g).2 j₁ = j₁ → (td.basePos g).2 j₂ = j₂ → f g = 1 := by
  let S : Subgroup M.rubikGroup :=
    { carrier := { g | (td.basePos g).2 j₁ = j₁ ∧ (td.basePos g).2 j₂ = j₂ }
      one_mem' := by simp
      mul_mem' := fun ha hb => by
        change (td.basePos _).2 j₁ = j₁ ∧ (td.basePos _).2 j₂ = j₂ at ha hb ⊢
        rw [map_mul]
        exact ⟨by change (td.basePos _).2 ((td.basePos _).2 j₁) = j₁; rw [hb.1, ha.1],
               by change (td.basePos _).2 ((td.basePos _).2 j₂) = j₂; rw [hb.2, ha.2]⟩
      inv_mem' := fun ha => by
        change (td.basePos _).2 j₁ = j₁ ∧ (td.basePos _).2 j₂ = j₂ at ha ⊢
        rw [map_inv]
        exact ⟨by change (td.basePos _).2⁻¹ j₁ = j₁; apply (td.basePos _).2.injective; rw [perm_apply_inv, ha.1],
               by change (td.basePos _).2⁻¹ j₂ = j₂; apply (td.basePos _).2.injective; rw [perm_apply_inv, ha.2]⟩ }
  let φ : S →* A :=
    { toFun := fun g => f g.1
      map_one' := hK 1
      map_mul' := fun g₁ g₂ => hmul g₁.1 g₂.1 g₁.2.1 g₁.2.2 g₂.2.1 g₂.2.2 }
  have hφ_ker : ∀ g₁ g₂ : S, td.basePos g₁.1 = td.basePos g₂.1 → φ g₁ = φ g₂ := by
    intro g₁ g₂ heq
    have hKmem : g₁.1⁻¹ * g₂.1 ∈ td.K := by
      change td.basePos (g₁.1⁻¹ * g₂.1) = 1
      rw [map_mul, map_inv, heq, inv_mul_cancel]
    have h1 : φ (g₁⁻¹ * g₂) = 1 := hK ⟨g₁.1⁻¹ * g₂.1, hKmem⟩
    rw [map_mul, map_inv] at h1
    exact eq_of_inv_mul_eq_one h1
  have hbase_mem : ∀ p ∈ baseStab Q (fun _ => True) (fun e => e ≠ j₁ ∧ e ≠ j₂),
      ∃ g : S, td.basePos g.1 = p := by
    intro p hp
    rcases (hP.symm ▸ hp.1 : p ∈ td.basePos.range) with ⟨g, hgp⟩
    have hg1 : (td.basePos g).2 j₁ = j₁ := by rw [hgp]; exact hp.2.2 j₁ (by simp)
    have hg2 : (td.basePos g).2 j₂ = j₂ := by rw [hgp]; exact hp.2.2 j₂ (by simp)
    exact ⟨⟨g, hg1, hg2⟩, hgp⟩
  let χ : baseStab Q (fun _ => True) (fun e => e ≠ j₁ ∧ e ≠ j₂) →* A :=
    { toFun := fun p => φ (hbase_mem p.1 p.2).choose
      map_one' := by
        have h := hφ_ker (hbase_mem 1 (baseStab Q _ _).one_mem).choose 1
          (by rw [(hbase_mem 1 (baseStab Q _ _).one_mem).choose_spec]; exact (map_one td.basePos).symm)
        rw [h, map_one]
      map_mul' := fun p₁ p₂ => by
        have h := hφ_ker (hbase_mem (p₁ * p₂).1 (p₁ * p₂).2).choose
          ((hbase_mem p₁.1 p₁.2).choose * (hbase_mem p₂.1 p₂.2).choose)
          (by
            rw [(hbase_mem (p₁ * p₂).1 (p₁ * p₂).2).choose_spec]
            change p₁.1 * p₂.1 = td.basePos ((hbase_mem p₁.1 p₁.2).choose.1 * (hbase_mem p₂.1 p₂.2).choose.1)
            rw [map_mul, (hbase_mem p₁.1 p₁.2).choose_spec, (hbase_mem p₂.1 p₂.2).choose_spec])
        rw [h, map_mul] }
  let Ksub : Subgroup (Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge) :=
    { carrier := { y | ∃ h : y ∈ baseStab Q (fun _ => True) (fun e => e ≠ j₁ ∧ e ≠ j₂), χ ⟨y, h⟩ = 1 }
      one_mem' := ⟨(baseStab Q _ _).one_mem, map_one χ⟩
      mul_mem' := by
        rintro y₁ y₂ ⟨h1, hc1⟩ ⟨h2, hc2⟩
        refine ⟨(baseStab Q _ _).mul_mem h1 h2, ?_⟩
        change χ (⟨y₁, h1⟩ * ⟨y₂, h2⟩) = 1
        rw [map_mul, hc1, hc2, mul_one]
      inv_mem' := by
        rintro y ⟨hy, hcy⟩
        refine ⟨(baseStab Q _ _).inv_mem hy, ?_⟩
        change χ (⟨y, hy⟩⁻¹) = 1
        rw [map_inv, hcy, inv_one] }
  have hle : baseAvoid Q (fun _ => True) (fun e => e ≠ j₁ ∧ e ≠ j₂) ≤ Ksub := by
    rw [baseAvoid, Subgroup.closure_le]
    rintro y ⟨hyS, q, F', hqP, rfl⟩
    refine ⟨hyS, ?_⟩
    rcases (hP.symm ▸ hqP : q ∈ td.basePos.range) with ⟨h, hh⟩
    let F := td.hcov.faceEquiv.symm F'
    have hF : td.hcov.faceEquiv F = F' := Equiv.apply_symm_apply _ _
    let gconj : M.rubikGroup := h * td.faceTurnGen F * h⁻¹
    have hgpos : td.basePos gconj = q * (Q.turnVertex F', Q.turnEdge F') * q⁻¹ := by
      simp only [gconj, map_mul, map_inv, hh, td.basePos_faceTurn, hF]
    have hg1 : (td.basePos gconj).2 j₁ = j₁ := by rw [hgpos]; exact hyS.2.2 j₁ (by simp)
    have hg2 : (td.basePos gconj).2 j₂ = j₂ := by rw [hgpos]; exact hyS.2.2 j₂ (by simp)
    have hsame := hφ_ker (hbase_mem _ hyS).choose ⟨gconj, hg1, hg2⟩
      (by rw [(hbase_mem _ hyS).choose_spec, hgpos])
    change φ (hbase_mem _ hyS).choose = 1
    rw [hsame]
    exact hconj h F hg1 hg2
  have hEqTop := baseAvoid_E2_eq_baseStab Q h4 hne
  intro g hg1 hg2
  have hgpS : td.basePos g ∈ baseStab Q (fun _ => True) (fun e => e ≠ j₁ ∧ e ≠ j₂) :=
    ⟨hP ▸ ⟨g, rfl⟩, fun _ h => absurd trivial h, fun e he => by
      have h12 : e = j₁ ∨ e = j₂ := by tauto
      rcases h12 with rfl | rfl
      · exact hg1
      · exact hg2⟩
  have hsame := hφ_ker ⟨g, hg1, hg2⟩ (hbase_mem _ hgpS).choose
    (by rw [(hbase_mem _ hgpS).choose_spec])
  change φ ⟨g, hg1, hg2⟩ = 1
  rw [hsame]
  rcases hle (hEqTop.symm ▸ hgpS) with ⟨_, h1⟩
  exact h1

/-- Abstract coboundary descent for a 3-transitive cocycle into an abelian group `D` whose
ratios vanish on all 2-point stabilizers: produces a gauge `t : ι → D` and homomorphism
`c : Γ →* D` such that `b g i * t i * (t (act g i))⁻¹ = c g` for all `g, i`. -/
private lemma coboundary_hom {Γ ι D : Type*} [Group Γ] [Fintype ι] [DecidableEq ι] [CommGroup D]
    (hcard3 : 3 ≤ Fintype.card ι)
    (act : Γ →* Equiv.Perm ι) (b : Γ → ι → D)
    (hb_mul : ∀ g₁ g₂ i, b (g₁ * g₂) i = b g₁ (act g₂ i) * b g₂ i)
    (hstab2 : ∀ {x y : ι}, x ≠ y → ∀ g : Γ, act g x = x → act g y = y → b g x * (b g y)⁻¹ = 1)
    (htrans3 : ∀ {x₁ x₂ x₃ y₁ y₂ y₃ : ι},
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      ∃ g : Γ, act g x₁ = y₁ ∧ act g x₂ = y₂ ∧ act g x₃ = y₃) :
    ∃ (t : ι → D) (c : Γ →* D), ∀ g i, b g i * t i * (t (act g i))⁻¹ = c g := by
  have hex3 : ∃ p₀ p₁ p₂ : ι, p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ := by
    rcases Finset.one_lt_card.mp (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset ι).card)
      with ⟨p₀, _, p₁, _, h01⟩
    have hS : 0 < (Finset.univ \ ({p₀, p₁} : Finset ι)).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair h01]; omega
    rcases Finset.card_pos.mp hS with ⟨p₂, hp₂⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hp₂
    exact ⟨p₀, p₁, p₂, h01, Ne.symm hp₂.1, Ne.symm hp₂.2⟩
  rcases hex3 with ⟨p₀, p₁, p₂, h01, h02, h12⟩
  have htrans2 : ∀ {x y : ι}, x ≠ y → ∃ g : Γ, act g p₀ = x ∧ act g p₁ = y := by
    intro x y hxy
    have hS : 0 < (Finset.univ \ ({x, y} : Finset ι)).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hxy]; omega
    rcases Finset.card_pos.mp hS with ⟨z, hz⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hz
    rcases htrans3 h01 h02 h12 hxy (Ne.symm hz.1) (Ne.symm hz.2) with ⟨g, hg1, hg2, _⟩
    exact ⟨g, hg1, hg2⟩
  have hwell : ∀ {x y : ι} (g₁ g₂ : Γ),
      act g₁ p₀ = x → act g₁ p₁ = y → act g₂ p₀ = x → act g₂ p₁ = y →
      b g₁ p₀ * (b g₁ p₁)⁻¹ = b g₂ p₀ * (b g₂ p₁)⁻¹ := by
    intro x y g₁ g₂ h10 h11 h20 h21
    let h : Γ := g₂⁻¹ * g₁
    have hh0 : act h p₀ = p₀ := by
      simp only [h, map_mul, map_inv, Equiv.Perm.mul_apply, h10]
      apply (act g₂).injective; rw [perm_apply_inv, h20]
    have hh1 : act h p₁ = p₁ := by
      simp only [h, map_mul, map_inv, Equiv.Perm.mul_apply, h11]
      apply (act g₂).injective; rw [perm_apply_inv, h21]
    have hr : b h p₀ * (b h p₁)⁻¹ = 1 := hstab2 h01 h hh0 hh1
    have hg1 : g₁ = g₂ * h := by simp [h]
    rw [hg1, hb_mul g₂ h p₀, hb_mul g₂ h p₁, hh0, hh1, mul_inv]
    calc b g₂ p₀ * b h p₀ * ((b g₂ p₁)⁻¹ * (b h p₁)⁻¹)
        = (b g₂ p₀ * (b g₂ p₁)⁻¹) * (b h p₀ * (b h p₁)⁻¹) := by
            simp only [mul_assoc]; rw [mul_left_comm (b h p₀)]
      _ = b g₂ p₀ * (b g₂ p₁)⁻¹ := by rw [hr, mul_one]
  let d : ι → ι → D := fun x y =>
    if h : x ≠ y then b (htrans2 h).choose p₀ * (b (htrans2 h).choose p₁)⁻¹ else 1
  have hd_eval : ∀ {x y : ι} (h : x ≠ y) (g : Γ),
      act g p₀ = x → act g p₁ = y → d x y = b g p₀ * (b g p₁)⁻¹ := by
    intro x y h g hg0 hg1
    dsimp only [d]
    split_ifs
    exact hwell _ g (htrans2 h).choose_spec.1 (htrans2 h).choose_spec.2 hg0 hg1
  have hd_act : ∀ (u : Γ) {x y : ι} (_ : x ≠ y),
      d (act u x) (act u y) = (b u x * (b u y)⁻¹) * d x y := by
    intro u x y hxy
    have hxy' : act u x ≠ act u y := fun h => hxy ((act u).injective h)
    rcases htrans2 hxy with ⟨g, hg0, hg1⟩
    have h0 : act (u * g) p₀ = act u x := by simp [map_mul, hg0]
    have h1 : act (u * g) p₁ = act u y := by simp [map_mul, hg1]
    rw [hd_eval hxy' (u * g) h0 h1, hd_eval hxy g hg0 hg1, hb_mul u g p₀, hb_mul u g p₁,
      hg0, hg1, mul_inv]
    simp only [mul_assoc]
    rw [mul_left_comm (b g p₀)]
  let K₀ : D := d p₀ p₁ * d p₁ p₂ * (d p₀ p₂)⁻¹
  have hd_triple : ∀ {x y z : ι}, x ≠ y → x ≠ z → y ≠ z → d x y * d y z * (d x z)⁻¹ = K₀ := by
    intro x y z hxy hxz hyz
    rcases htrans3 h01 h02 h12 hxy hxz hyz with ⟨u, hu0, hu1, hu2⟩
    rw [← hu0, ← hu1, ← hu2, hd_act u h01, hd_act u h12, hd_act u h02]
    set a0 := b u p₀; set a1 := b u p₁; set a2 := b u p₂
    set d01 := d p₀ p₁; set d12 := d p₁ p₂; set d02 := d p₀ p₂
    calc a0 * a1⁻¹ * d01 * (a1 * a2⁻¹ * d12) * (a0 * a2⁻¹ * d02)⁻¹
        = (a0 * a0⁻¹) * (a1⁻¹ * a1) * (a2⁻¹ * a2) * (d01 * d12 * d02⁻¹) := by
            simp only [mul_inv, inv_inv]
            ac_rfl
      _ = K₀ := by simp [K₀, d01, d12, d02]
  let d' : ι → ι → D := fun x y => if x ≠ y then d x y * K₀⁻¹ else 1
  have hd'_ne : ∀ {x y : ι}, x ≠ y → d' x y = d x y * K₀⁻¹ := fun h => by
    dsimp only [d']; split_ifs; rfl
  have hd'_self : ∀ x : ι, d' x x = 1 := fun x => by simp [d']
  have hd'_cocycle_ne : ∀ {x y z : ι}, x ≠ y → x ≠ z → y ≠ z → d' x y * d' y z = d' x z := by
    intro x y z hxy hxz hyz
    rw [hd'_ne hxy, hd'_ne hyz, hd'_ne hxz]
    have htr := hd_triple hxy hxz hyz
    have hprod : d x y * d y z = K₀ * d x z := by
      calc d x y * d y z = (d x y * d y z * (d x z)⁻¹) * d x z := by rw [inv_mul_cancel_right]
        _ = K₀ * d x z := by rw [htr]
    calc d x y * K₀⁻¹ * (d y z * K₀⁻¹)
        = (d x y * d y z) * K₀⁻¹ * K₀⁻¹ := by ac_rfl
      _ = (K₀ * d x z) * K₀⁻¹ * K₀⁻¹ := by rw [hprod]
      _ = (K₀ * K₀⁻¹) * (d x z * K₀⁻¹) := by ac_rfl
      _ = d x z * K₀⁻¹ := by rw [mul_inv_cancel, one_mul]
  have hd'_anti : ∀ x y : ι, d' y x = (d' x y)⁻¹ := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp [hd'_self]
    · have hS : 0 < (Finset.univ \ ({x, y} : Finset ι)).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hxy]; omega
      rcases Finset.card_pos.mp hS with ⟨z, hz⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hz
      have h1 := hd'_cocycle_ne hxy (Ne.symm hz.1) (Ne.symm hz.2)
      have h2 := hd'_cocycle_ne (Ne.symm hxy) (Ne.symm hz.2) (Ne.symm hz.1)
      have hprod : d' x y * d' y x * (d' y z * d' x z) = d' y z * d' x z := by
        calc d' x y * d' y x * (d' y z * d' x z)
            = (d' x y * d' y z) * (d' y x * d' x z) := by ac_rfl
          _ = d' x z * d' y z := by rw [h1, h2]
          _ = d' y z * d' x z := mul_comm _ _
      have hmul1 : d' x y * d' y x = 1 := by simpa using hprod
      exact eq_inv_of_mul_eq_one_right hmul1
  have hd'_cocycle : ∀ x y z : ι, d' x y * d' y z = d' x z := by
    intro x y z
    by_cases hxy : x = y
    · subst hxy; simp [hd'_self]
    · by_cases hyz : y = z
      · subst hyz; simp [hd'_self]
      · by_cases hxz : x = z
        · subst hxz; rw [hd'_anti x y, mul_inv_cancel, hd'_self]
        · exact hd'_cocycle_ne hxy hxz hyz
  let t : ι → D := fun x => d' x p₀
  have hd'_eq_t : ∀ x y : ι, d' x y = t x * (t y)⁻¹ := by
    intro x y
    change d' x y = d' x p₀ * (d' y p₀)⁻¹
    rw [hd'_anti p₀ y, inv_inv, hd'_cocycle]
  have hconst : ∀ (u : Γ) (x y : ι),
      b u x * t x * (t (act u x))⁻¹ = b u y * t y * (t (act u y))⁻¹ := by
    intro u x y
    by_cases hxy : x = y
    · subst hxy; rfl
    · have hxy' : act u x ≠ act u y := fun h => hxy ((act u).injective h)
      have heq : d' (act u x) (act u y) = (b u x * (b u y)⁻¹) * d' x y := by
        rw [hd'_ne hxy', hd'_ne hxy, hd_act u hxy, mul_assoc]
      rw [hd'_eq_t, hd'_eq_t] at heq
      have h1 := congrArg (fun v => v * (t (act u y) * (t (act u x))⁻¹ * b u y * t y)) heq
      have hL : t (act u x) * (t (act u y))⁻¹ * (t (act u y) * (t (act u x))⁻¹ * b u y * t y) =
          b u y * t y * (t (act u y))⁻¹ * t (act u y) := by
        calc t (act u x) * (t (act u y))⁻¹ * (t (act u y) * (t (act u x))⁻¹ * b u y * t y)
            = (t (act u x) * (t (act u x))⁻¹) * ((t (act u y))⁻¹ * t (act u y)) * (b u y * t y) := by ac_rfl
          _ = b u y * t y := by simp
          _ = b u y * t y * ((t (act u y))⁻¹ * t (act u y)) := by simp
          _ = b u y * t y * (t (act u y))⁻¹ * t (act u y) := by simp [mul_assoc]
      have hR : b u x * (b u y)⁻¹ * (t x * (t y)⁻¹) *
            (t (act u y) * (t (act u x))⁻¹ * b u y * t y) =
          b u x * t x * (t (act u x))⁻¹ * t (act u y) := by
        calc b u x * (b u y)⁻¹ * (t x * (t y)⁻¹) *
              (t (act u y) * (t (act u x))⁻¹ * b u y * t y)
            = ((b u y)⁻¹ * b u y) * ((t y)⁻¹ * t y) *
              (b u x * t x * (t (act u x))⁻¹ * t (act u y)) := by ac_rfl
          _ = b u x * t x * (t (act u x))⁻¹ * t (act u y) := by simp
      rw [hL, hR] at h1
      exact (mul_right_cancel h1).symm
  let c : Γ →* D :=
    { toFun := fun u => b u p₀ * t p₀ * (t (act u p₀))⁻¹
      map_one' := by
        have h1sq : b 1 p₀ = b 1 p₀ * b 1 p₀ := by
          have := hb_mul 1 1 p₀; simpa using this
        have hb1 : b 1 p₀ = 1 := by
          have := congrArg (· * (b 1 p₀)⁻¹) h1sq
          simpa [mul_assoc] using this.symm
        simp [hb1]
      map_mul' := fun u₁ u₂ => by
        rw [hconst u₁ p₀ (act u₂ p₀), hb_mul u₁ u₂ p₀, map_mul, Equiv.Perm.mul_apply]
        calc b u₁ (act u₂ p₀) * b u₂ p₀ * t p₀ * (t (act u₁ (act u₂ p₀)))⁻¹
            = (b u₁ (act u₂ p₀) * t (act u₂ p₀) * (t (act u₁ (act u₂ p₀)))⁻¹) *
              (b u₂ p₀ * t p₀ * (t (act u₂ p₀))⁻¹) * ((t (act u₂ p₀))⁻¹ * t (act u₂ p₀))⁻¹ := by
                simp only [inv_mul_cancel, inv_one, mul_one]
                have : (t (act u₂ p₀)) * (t (act u₂ p₀))⁻¹ = 1 := mul_inv_cancel _
                calc b u₁ (act u₂ p₀) * b u₂ p₀ * t p₀ * (t (act u₁ (act u₂ p₀)))⁻¹
                    = b u₁ (act u₂ p₀) * b u₂ p₀ * t p₀ * (t (act u₁ (act u₂ p₀)))⁻¹ *
                      (t (act u₂ p₀) * (t (act u₂ p₀))⁻¹) := by rw [this, mul_one]
                  _ = b u₁ (act u₂ p₀) * t (act u₂ p₀) * (t (act u₁ (act u₂ p₀)))⁻¹ *
                      (b u₂ p₀ * t p₀ * (t (act u₂ p₀))⁻¹) := by ac_rfl
          _ = (b u₁ (act u₂ p₀) * t (act u₂ p₀) * (t (act u₁ (act u₂ p₀)))⁻¹) *
              (b u₂ p₀ * t p₀ * (t (act u₂ p₀))⁻¹) := by simp }
  exact ⟨t, c, fun u i => hconst u i p₀⟩

private lemma abelianization_of_surjective {G : Type*} [Group G] (a : Abelianization G) :
    ∃ g : G, Abelianization.of g = a := by
  obtain ⟨g, hg⟩ := Quotient.exists_rep (s := QuotientGroup.leftRel (commutator G)) a
  exact ⟨g, hg⟩

private lemma zmod3_cases (u : ZMod 3) : u = 0 ∨ u = 1 ∨ u = 2 := by
  rcases u with ⟨val, hval⟩
  match val, hval with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)

private lemma zmod3_eq_zero_or_pm {s : ZMod 3} (hs : s ≠ 0) (u : ZMod 3) :
    u = 0 ∨ u = s ∨ u = -s := by
  rcases zmod3_cases s with rfl | rfl | rfl
  · exact absurd rfl hs
  · rcases zmod3_cases u with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by decide))
  · rcases zmod3_cases u with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (by decide))
    · exact Or.inr (Or.inl rfl)

/-- Subgroup of `B × C_2` generated by all edge-slot differences `(kAb k).2 j₁ * ((kAb k).2 j₂)⁻¹`. -/
private noncomputable def diffE :
    Subgroup (Abelianization td.G × Multiplicative (ZMod 2)) :=
  Subgroup.closure
    { x | ∃ (k : td.K) (j₁ j₂ : Q.Edge), x = (td.kAb k).2 j₁ * ((td.kAb k).2 j₂)⁻¹ }

/-- Subgroup of `B × C_3` generated by all vertex-slot differences `(kAb k).1 i₁ * ((kAb k).1 i₂)⁻¹`. -/
private noncomputable def diffV :
    Subgroup (Abelianization td.G × Multiplicative (ZMod 3)) :=
  Subgroup.closure
    { x | ∃ (k : td.K) (i₁ i₂ : Q.Vertex), x = (td.kAb k).1 i₁ * ((td.kAb k).1 i₂)⁻¹ }

/-- Edge coordinate differences of `K` generate the entire abelianized edge local group `B × C_2`. -/
private lemma diffE_eq_top (h4 : 4 ≤ Nat.card Q.Vertex)
    (hP : td.basePos.range = baseJointGroup Q) :
    td.diffE = ⊤ := by
  let D := (Abelianization td.G × Multiplicative (ZMod 2)) ⧸ td.diffE
  let qE := QuotientGroup.mk' td.diffE
  let act : M.rubikGroup →* Equiv.Perm Q.Edge := (MonoidHom.snd _ _).comp td.basePos
  let b : M.rubikGroup → Q.Edge → D := fun g j => qE (td.abEHom (td.localE g j))
  have hE6 : 6 ≤ Fintype.card Q.Edge := by
    have := Q.three_mul_vertex_eq_two_mul_edge; rw [← Nat.card_eq_fintype_card]; omega
  have hb_mul : ∀ g₁ g₂ j, b (g₁ * g₂) j = b g₁ (act g₂ j) * b g₂ j := fun g₁ g₂ j => by
    simp only [b, act, td.localE_mul, map_mul]; rfl
  have hstab2 : ∀ {j₁ j₂ : Q.Edge}, j₁ ≠ j₂ → ∀ g : M.rubikGroup,
      act g j₁ = j₁ → act g j₂ = j₂ → b g j₁ * (b g j₂)⁻¹ = 1 := by
    intro j₁ j₂ hne
    refine td.stabE2_ab_hom_eq_one h4 hP hne (fun g => b g j₁ * (b g j₂)⁻¹) ?_ ?_ ?_
    · intro g₁ g₂ _ _ h21 h22
      rw [hb_mul g₁ g₂ j₁, hb_mul g₁ g₂ j₂]
      change b g₁ ((td.basePos g₂).2 j₁) * b g₂ j₁ * (b g₁ ((td.basePos g₂).2 j₂) * b g₂ j₂)⁻¹ = _
      rw [h21, h22, mul_inv]; ac_rfl
    · intro k
      change qE ((td.kAb k).2 j₁) * (qE ((td.kAb k).2 j₂))⁻¹ = 1
      rw [← map_inv, ← map_mul]
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨k, j₁, j₂, rfl⟩)
    · intro h F hg1 hg2
      have hfix1 : ((td.basePos h).2 * Q.turnEdge (td.hcov.faceEquiv F) * (td.basePos h).2⁻¹) j₁ = j₁ := by
        simpa [map_mul, map_inv, td.basePos_faceTurn] using hg1
      have hfix2 : ((td.basePos h).2 * Q.turnEdge (td.hcov.faceEquiv F) * (td.basePos h).2⁻¹) j₂ = j₂ := by
        simpa [map_mul, map_inv, td.basePos_faceTurn] using hg2
      simp only [b, td.localE_conj_turn_eq_one_of_fixed h F j₁ hfix1,
        td.localE_conj_turn_eq_one_of_fixed h F j₂ hfix2, map_one, inv_one, mul_one]
  have htrans3 : ∀ {x₁ x₂ x₃ y₁ y₂ y₃ : Q.Edge},
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      ∃ g : M.rubikGroup, act g x₁ = y₁ ∧ act g x₂ = y₂ ∧ act g x₃ = y₃ := by
    intro x₁ x₂ x₃ y₁ y₂ y₃ hx12 hx13 hx23 hy12 hy13 hy23
    rcases exists_alternating_map3 (by omega) hx12 hx13 hx23 hy12 hy13 hy23 with ⟨τ, hτA, h1, h2, h3⟩
    have hpP : ((1 : Equiv.Perm Q.Vertex), τ) ∈ baseJointGroup Q :=
      alternatingGroup_prod_le_baseJointGroup Q
        (Subgroup.mem_prod.mpr ⟨(alternatingGroup Q.Vertex).one_mem, hτA⟩)
    rcases (hP.symm ▸ hpP : (1, τ) ∈ td.basePos.range) with ⟨g, hg⟩
    exact ⟨g, by change (td.basePos g).2 x₁ = y₁; rw [hg]; exact h1,
      by change (td.basePos g).2 x₂ = y₂; rw [hg]; exact h2,
      by change (td.basePos g).2 x₃ = y₃; rw [hg]; exact h3⟩
  rcases coboundary_hom (by omega) act b hb_mul hstab2 htrans3 with ⟨t, c, hc⟩
  have hc_face : ∀ F : M.Face, c (td.faceTurnGen F) = 1 := by
    intro F
    have hmiss := faceLength_add_two_le_card_edge Q h4 (td.hcov.faceEquiv F)
    have hfix_pos : 0 < (Finset.univ.filter fun e : Q.Edge => Q.turnEdge (td.hcov.faceEquiv F) e = e).card := by
      rw [Q.card_fixed_turnEdge]; omega
    rcases Finset.card_pos.mp hfix_pos with ⟨j, hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have h1 := hc (td.faceTurnGen F) j
    have hact : act (td.faceTurnGen F) j = j := by
      change (td.basePos (td.faceTurnGen F)).2 j = j
      rw [td.basePos_faceTurn]; exact hj
    rw [hact, mul_assoc, mul_inv_cancel, mul_one] at h1
    rw [← h1]
    simp only [b, td.faceTurn_localE_of_fixed F hj, map_one]
  have hc_one : ∀ g : M.rubikGroup, c g = 1 := by
    rintro ⟨g, hg⟩
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨F, rfl⟩
      exact hc_face F
    | one => exact map_one c
    | mul x y hx hy ihx ihy =>
      change c (⟨x, hx⟩ * ⟨y, hy⟩) = 1
      rw [map_mul, ihx, ihy, mul_one]
    | inv x hx ihx =>
      change c (⟨x, hx⟩⁻¹) = 1
      rw [map_inv, ihx, inv_one]
  rw [eq_top_iff]
  rintro ⟨a, z⟩ _
  rcases abelianization_of_surjective a with ⟨h, rfl⟩
  rcases Q.nonempty_edge with ⟨j₀⟩
  rcases td.localE_stab_surj j₀ (h, z) with ⟨g, hgp, hgl⟩
  have h1 := hc g j₀
  have hact : act g j₀ = j₀ := hgp
  rw [hact, mul_assoc, mul_inv_cancel, mul_one, hc_one g] at h1
  have hq1 : qE (Abelianization.of h, z) = 1 := by
    change qE (td.abEHom (td.localE g j₀)) = 1 at h1
    rw [hgl] at h1
    exact h1
  exact (QuotientGroup.eq_one_iff _).mp hq1

/-- Vertex coordinate differences of `K` generate `B × C_3` whenever `Q` is not an all-odd 4-vertex map. -/
private lemma diffV_eq_top_of_not_tetra (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q)
    (hnt : ¬ ((∀ F : Q.Face, Odd (Q.faceLength F)) ∧ Nat.card Q.Vertex = 4)) :
    td.diffV = ⊤ := by
  let D := (Abelianization td.G × Multiplicative (ZMod 3)) ⧸ td.diffV
  let qV := QuotientGroup.mk' td.diffV
  let act : M.rubikGroup →* Equiv.Perm Q.Vertex := (MonoidHom.fst _ _).comp td.basePos
  let b : M.rubikGroup → Q.Vertex → D := fun g i => qV (td.abVHom (td.localV g i))
  have hV4 : 4 ≤ Fintype.card Q.Vertex := by rw [← Nat.card_eq_fintype_card]; exact h4
  have hE6 : 6 ≤ Fintype.card Q.Edge := by
    have := Q.three_mul_vertex_eq_two_mul_edge; rw [← Nat.card_eq_fintype_card]; omega
  have hb_mul : ∀ g₁ g₂ i, b (g₁ * g₂) i = b g₁ (act g₂ i) * b g₂ i := fun g₁ g₂ i => by
    simp only [b, act, td.localV_mul, map_mul]; rfl
  have hstab2 : ∀ {i₁ i₂ : Q.Vertex}, i₁ ≠ i₂ → ∀ g : M.rubikGroup,
      act g i₁ = i₁ → act g i₂ = i₂ → b g i₁ * (b g i₂)⁻¹ = 1 := by
    intro i₁ i₂ hne
    refine td.stabV2_ab_hom_eq_one h4 hf4 hP hne (fun g => b g i₁ * (b g i₂)⁻¹) ?_ ?_ ?_
    · intro g₁ g₂ _ _ h21 h22
      rw [hb_mul g₁ g₂ i₁, hb_mul g₁ g₂ i₂]
      change b g₁ ((td.basePos g₂).1 i₁) * b g₂ i₁ * (b g₁ ((td.basePos g₂).1 i₂) * b g₂ i₂)⁻¹ = _
      rw [h21, h22, mul_inv]; ac_rfl
    · intro k
      change qV ((td.kAb k).1 i₁) * (qV ((td.kAb k).1 i₂))⁻¹ = 1
      rw [← map_inv, ← map_mul]
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨k, i₁, i₂, rfl⟩)
    · intro h F hg1 hg2
      have hfix1 : ((td.basePos h).1 * Q.turnVertex (td.hcov.faceEquiv F) * (td.basePos h).1⁻¹) i₁ = i₁ := by
        simpa [map_mul, map_inv, td.basePos_faceTurn] using hg1
      have hfix2 : ((td.basePos h).1 * Q.turnVertex (td.hcov.faceEquiv F) * (td.basePos h).1⁻¹) i₂ = i₂ := by
        simpa [map_mul, map_inv, td.basePos_faceTurn] using hg2
      simp only [b, td.localV_conj_turn_eq_one_of_fixed h F i₁ hfix1,
        td.localV_conj_turn_eq_one_of_fixed h F i₂ hfix2, map_one, inv_one, mul_one]
  have htrans3 : ∀ {x₁ x₂ x₃ y₁ y₂ y₃ : Q.Vertex},
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      ∃ g : M.rubikGroup, act g x₁ = y₁ ∧ act g x₂ = y₂ ∧ act g x₃ = y₃ := by
    intro x₁ x₂ x₃ y₁ y₂ y₃ hx12 hx13 hx23 hy12 hy13 hy23
    by_cases hodd : ∀ F : Q.Face, Odd (Q.faceLength F)
    · have hV8 : 8 ≤ Nat.card Q.Vertex := by
        rcases all_odd_four_or_eight Q h4 hodd with h4' | h8'
        · exact absurd ⟨hodd, h4'⟩ hnt
        · exact h8'
      have hV5 : 5 ≤ Fintype.card Q.Vertex := by rw [← Nat.card_eq_fintype_card]; omega
      rcases exists_alternating_map3 hV5 hx12 hx13 hx23 hy12 hy13 hy23 with ⟨σ, hσA, h1, h2, h3⟩
      have hpP : (σ, (1 : Equiv.Perm Q.Edge)) ∈ baseJointGroup Q :=
        alternatingGroup_prod_le_baseJointGroup Q
          (Subgroup.mem_prod.mpr ⟨hσA, (alternatingGroup Q.Edge).one_mem⟩)
      rcases (hP.symm ▸ hpP : (σ, 1) ∈ td.basePos.range) with ⟨g, hg⟩
      exact ⟨g, by change (td.basePos g).1 x₁ = y₁; rw [hg]; exact h1,
        by change (td.basePos g).1 x₂ = y₂; rw [hg]; exact h2,
        by change (td.basePos g).1 x₃ = y₃; rw [hg]; exact h3⟩
    · have heven : ∃ F : Q.Face, Even (Q.faceLength F) := by
        push Not at hodd; rcases hodd with ⟨F, hF⟩; exact ⟨F, Nat.not_odd_iff_even.mp hF⟩
      rcases exists_perm_map3 hx12 hx13 hx23 hy12 hy13 hy23 with ⟨σ, h1, h2, h3⟩
      rcases Finset.one_lt_card.mp (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset Q.Edge).card)
        with ⟨e₁, _, e₂, _, hene⟩
      let τ : Equiv.Perm Q.Edge := if Equiv.Perm.sign σ = 1 then 1 else Equiv.swap e₁ e₂
      have hpP : (σ, τ) ∈ baseJointGroup Q := by
        rw [mem_baseJointGroup_of_exists_even Q heven]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
        · simp [τ, hs]
        · simp [τ, hs, Equiv.Perm.sign_swap hene]
      rcases (hP.symm ▸ hpP : (σ, τ) ∈ td.basePos.range) with ⟨g, hg⟩
      exact ⟨g, by change (td.basePos g).1 x₁ = y₁; rw [hg]; exact h1,
        by change (td.basePos g).1 x₂ = y₂; rw [hg]; exact h2,
        by change (td.basePos g).1 x₃ = y₃; rw [hg]; exact h3⟩
  rcases coboundary_hom (by omega) act b hb_mul hstab2 htrans3 with ⟨t, c, hc⟩
  let cF : Q.Face → D := fun F' => c (td.faceTurnGen (td.hcov.faceEquiv.symm F'))
  let u₀ : D := qV (1, Multiplicative.ofAdd (2 : ZMod 3))
  have hpair : ∀ q : DQ, cF (Q.faceOf (Q.rev q)) * cF (Q.faceOf q) = u₀ := by
    intro q
    have hret := td.twoStepReturn_vertex_twist q
    dsimp only at hret
    set F := td.hcov.faceEquiv.symm (Q.faceOf q)
    set J := td.hcov.faceEquiv.symm (Q.faceOf (Q.rev q))
    set w := td.faceTurnGen J * td.faceTurnGen F
    have h1 := hc w (Q.vertexOf q)
    have hact : act w (Q.vertexOf q) = Q.vertexOf q := hret.1
    rw [hact, mul_assoc, mul_inv_cancel, mul_one] at h1
    rw [show cF (Q.faceOf (Q.rev q)) * cF (Q.faceOf q) = c w by simp [cF, w, F, J, map_mul], ← h1]
    change qV (Abelianization.of (td.localV w (Q.vertexOf q)).1, (td.localV w (Q.vertexOf q)).2) = u₀
    rw [hret.2, map_one]
  have hface_rev_rot : ∀ q : DQ, Q.faceOf (Q.rev q) = Q.faceOf (Q.rot q) := by
    intro q
    have h : Q.faceNext (Q.rev q) = Q.rot q := by
      rw [Q.faceNext_eq_rot_mul_rev]; change Q.rot (Q.rev (Q.rev q)) = _; rw [Q.rev_apply_rev]
    rw [← Q.faceOf_faceNext' (Q.rev q), h]
  have hcF_rev : ∀ q : DQ, cF (Q.faceOf (Q.rev q)) = cF (Q.faceOf q) := by
    intro q
    have h1 := hpair q
    have h2 := hpair (Q.rot q)
    have h3 := hpair (Q.rot (Q.rot q))
    rw [hface_rev_rot q] at h1
    rw [hface_rev_rot (Q.rot q)] at h2
    rw [hface_rev_rot (Q.rot (Q.rot q)), Q.rot_apply_rot_apply_rot] at h3
    have heq13 : cF (Q.faceOf q) = cF (Q.faceOf (Q.rot (Q.rot q))) := by
      have h := h1.trans h2.symm
      rw [mul_comm (cF (Q.faceOf (Q.rot (Q.rot q))))] at h
      exact mul_left_cancel h
    have heq21 : cF (Q.faceOf (Q.rot q)) = cF (Q.faceOf q) := by
      have h := h2.trans h3.symm
      rw [heq13] at h
      exact (mul_left_cancel h).trans heq13.symm
    rw [hface_rev_rot q, heq21]
  have hcF_const : ∀ F₁ F₂ : Q.Face, cF F₁ = cF F₂ := by
    let Hinv : Subgroup (Equiv.Perm DQ) :=
      { carrier := { g | ∀ q : DQ, cF (Q.faceOf (g q)) = cF (Q.faceOf q) }
        one_mem' := fun _ => rfl
        mul_mem' := fun {a b} ha hb q => by change cF (Q.faceOf (a (b q))) = _; rw [ha, hb]
        inv_mem' := fun {a} ha q => by
          have := ha (a⁻¹ q); rw [perm_apply_inv] at this; exact this.symm }
    have hle : Subgroup.closure ({Q.rev, Q.faceNext} : Set (Equiv.Perm DQ)) ≤ Hinv := by
      rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact hcF_rev
      · intro q; rw [Q.faceOf_faceNext']
    intro F₁ F₂
    rcases Q.connected (Quotient.out F₁) (Quotient.out F₂) with ⟨g, hg, hgd⟩
    have h1 := hle hg (Quotient.out F₁)
    have hq1 : Q.faceOf (Quotient.out F₁) = F₁ := Quotient.out_eq F₁
    have hq2 : Q.faceOf (Quotient.out F₂) = F₂ := Quotient.out_eq F₂
    rw [hgd, hq1, hq2] at h1
    exact h1.symm
  rcases exists_nonHamiltonian_face Q hf4 with ⟨F₀', hF₀'lt⟩
  have hcF₀ : cF F₀' = 1 := by
    have hfix_pos : 0 < (Finset.univ.filter fun v : Q.Vertex => Q.turnVertex F₀' v = v).card := by
      rw [Q.card_fixed_turnVertex]; omega
    rcases Finset.card_pos.mp hfix_pos with ⟨i₀, hi₀⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
    let F₀ := td.hcov.faceEquiv.symm F₀'
    have hF₀ : td.hcov.faceEquiv F₀ = F₀' := Equiv.apply_symm_apply _ _
    have h1 := hc (td.faceTurnGen F₀) i₀
    have hact : act (td.faceTurnGen F₀) i₀ = i₀ := by
      change (td.basePos (td.faceTurnGen F₀)).1 i₀ = i₀
      rw [td.basePos_faceTurn, hF₀]; exact hi₀
    rw [hact, mul_assoc, mul_inv_cancel, mul_one] at h1
    change c (td.faceTurnGen F₀) = 1
    rw [← h1]
    have hfix' : Q.turnVertex (td.hcov.faceEquiv F₀) i₀ = i₀ := by rw [hF₀]; exact hi₀
    simp only [b, td.faceTurn_localV_of_fixed F₀ hfix', map_one]
  have hc_face : ∀ F : M.Face, c (td.faceTurnGen F) = 1 := by
    intro F
    have heq : F = td.hcov.faceEquiv.symm (td.hcov.faceEquiv F) := (Equiv.symm_apply_apply _ _).symm
    rw [heq]
    exact (hcF_const (td.hcov.faceEquiv F) F₀').trans hcF₀
  have hc_one : ∀ g : M.rubikGroup, c g = 1 := by
    rintro ⟨g, hg⟩
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨F, rfl⟩
      exact hc_face F
    | one => exact map_one c
    | mul x y hx hy ihx ihy =>
      change c (⟨x, hx⟩ * ⟨y, hy⟩) = 1
      rw [map_mul, ihx, ihy, mul_one]
    | inv x hx ihx =>
      change c (⟨x, hx⟩⁻¹) = 1
      rw [map_inv, ihx, inv_one]
  rw [eq_top_iff]
  rintro ⟨a, z⟩ _
  rcases abelianization_of_surjective a with ⟨h, rfl⟩
  rcases Q.nonempty_vertex with ⟨i₀⟩
  rcases td.localV_stab_surj i₀ (h, z) with ⟨g, hgp, hgl⟩
  have h1 := hc g i₀
  have hact : act g i₀ = i₀ := hgp
  rw [hact, mul_assoc, mul_inv_cancel, mul_one, hc_one g] at h1
  have hq1 : qV (Abelianization.of h, z) = 1 := by
    change qV (td.abVHom (td.localV g i₀)) = 1 at h1
    rw [hgl] at h1
    exact h1
  exact (QuotientGroup.eq_one_iff _).mp hq1

/-! ### Four-Vertex All-Triangle (`K_4`) Geometry and Cohomology Helpers -/

private lemma all_odd_four_face_darts (Q : OrientedCubicMap DQ) (hV4 : Nat.card Q.Vertex = 4)
    (hodd : ∀ F : Q.Face, Odd (Q.faceLength F)) (q : DQ) :
    Q.faceNext (Q.faceNext (Q.faceNext q)) = q ∧
    q ≠ Q.faceNext q ∧ Q.faceNext q ≠ Q.faceNext (Q.faceNext q) ∧
    q ≠ Q.faceNext (Q.faceNext q) ∧
    Finset.univ.filter (fun r : DQ => Q.faceOf r = Q.faceOf q) =
      {q, Q.faceNext q, Q.faceNext (Q.faceNext q)} := by
  have hlen3 := (all_odd_four_props Q hV4 hodd).2.2 (Q.faceOf q)
  set q₁ := Q.faceNext q
  set q₂ := Q.faceNext q₁
  have h01 : q ≠ q₁ := (Q.faceNext_ne q).symm
  have h12 : q₁ ≠ q₂ := (Q.faceNext_ne q₁).symm
  have h02 : q ≠ q₂ := by
    intro heq
    have hsq : Q.faceNext q₁ = q := heq.symm
    have hpow : ∀ k : ℤ, (Q.faceNext ^ k) q = q ∨ (Q.faceNext ^ k) q = q₁ := by
      intro k
      induction k using Int.induction_on with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        rcases ih with h | h
        · rw [h]; exact Or.inr rfl
        · rw [h, hsq]; exact Or.inl rfl
      | pred n ih =>
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
        rcases ih with h | h
        · rw [h]; right; apply Q.faceNext.injective; rw [perm_apply_inv, hsq]
        · rw [h]; left; apply Q.faceNext.injective; rw [perm_apply_inv]
    have hsub : Finset.univ.filter (fun r : DQ => Q.faceOf r = Q.faceOf q) ⊆ {q, q₁} := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases (Q.faceOf_eq_iff q r).mp hr.symm with ⟨k, hk⟩
      rcases hpow k with h | h
      · rw [← hk, h]; simp
      · rw [← hk, h]; simp
    have hle : Q.faceLength (Q.faceOf q) ≤ 2 :=
      (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  have hsub : ({q, q₁, q₂} : Finset DQ) ⊆ Finset.univ.filter (fun r : DQ => Q.faceOf r = Q.faceOf q) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hr with rfl | rfl | rfl
    · rfl
    · exact Q.faceOf_faceNext' q
    · rw [Q.faceOf_faceNext', Q.faceOf_faceNext']
  have hcard3 : ({q, q₁, q₂} : Finset DQ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hfilt : Finset.univ.filter (fun r : DQ => Q.faceOf r = Q.faceOf q) = {q, q₁, q₂} :=
    (Finset.eq_of_subset_of_card_le hsub (by change Q.faceLength (Q.faceOf q) ≤ _; omega)).symm
  have hcube : Q.faceNext q₂ = q := by
    have hmem : Q.faceNext q₂ ∈ Finset.univ.filter (fun r : DQ => Q.faceOf r = Q.faceOf q) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Q.faceOf_faceNext', Q.faceOf_faceNext', Q.faceOf_faceNext']
    rw [hfilt] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact h
    · exfalso; exact h02 (Q.faceNext.injective h.symm)
    · exfalso; exact Q.faceNext_ne q₂ h
  exact ⟨hcube, h01, h12, h02, hfilt⟩

private lemma all_odd_four_no_parallel_edges (Q : OrientedCubicMap DQ) (hV4 : Nat.card Q.Vertex = 4)
    (hodd : ∀ F : Q.Face, Odd (Q.faceLength F)) {q₁ q₂ : DQ}
    (hv1 : Q.vertexOf q₁ = Q.vertexOf q₂)
    (hv2 : Q.vertexOf (Q.rev q₁) = Q.vertexOf (Q.rev q₂)) : q₁ = q₂ := by
  have hcase : ∀ {a b : DQ}, b = Q.rot a →
      Q.vertexOf (Q.rev a) = Q.vertexOf (Q.rev b) → False := by
    intro a b hb hrev
    have hfn : Q.faceNext (Q.rev a) = b := by
      rw [Q.faceNext_eq_rot_mul_rev]; change Q.rot (Q.rev (Q.rev a)) = b; rw [Q.rev_apply_rev, hb]
    have hface : Q.faceOf (Q.rev a) = Q.faceOf b := by rw [← hfn, Q.faceOf_faceNext']
    have hv_eq : Q.vertexOf (Q.faceNext b) = Q.vertexOf (Q.rev a) := by
      rw [Q.vertexOf_faceNext_eq_vertexOf_rev, hrev.symm]
    have hf_eq : Q.faceOf (Q.faceNext b) = Q.faceOf (Q.rev a) := by
      rw [Q.faceOf_faceNext', hface.symm]
    have hsq : Q.faceNext b = Q.rev a := Q.distinct_vertex_face' hv_eq hf_eq
    have hfd := all_odd_four_face_darts Q hV4 hodd (Q.rev a)
    rw [hfn, hsq] at hfd
    exact hfd.2.2.2.1 rfl
  rw [Q.vertexOf_eq_iff] at hv1
  rcases hv1 with h | h | h
  · exact h.symm
  · exact False.elim (hcase h hv2)
  · have hrot : q₁ = Q.rot q₂ := by rw [h, Q.rot_apply_rot_apply_rot]
    exact False.elim (hcase hrot hv2.symm)

private lemma all_odd_four_exists_dart_between (Q : OrientedCubicMap DQ) (hV4 : Nat.card Q.Vertex = 4)
    (hodd : ∀ F : Q.Face, Odd (Q.faceLength F)) {u v : Q.Vertex} (huv : u ≠ v) :
    ∃ q : DQ, Q.vertexOf q = u ∧ Q.vertexOf (Q.rev q) = v := by
  set q₀ := Quotient.out u
  set q₁ := Q.rot q₀
  set q₂ := Q.rot q₁
  have hv₀ : Q.vertexOf q₀ = u := Quotient.out_eq u
  have hv₁ : Q.vertexOf q₁ = u := (Q.vertexOf_rot q₀).trans hv₀
  have hv₂ : Q.vertexOf q₂ = u := (Q.vertexOf_rot q₁).trans hv₁
  set w₀ := Q.vertexOf (Q.rev q₀)
  set w₁ := Q.vertexOf (Q.rev q₁)
  set w₂ := Q.vertexOf (Q.rev q₂)
  have hu0 : u ≠ w₀ := fun h => Q.vertexOf_rev_ne q₀ (h.symm.trans hv₀.symm)
  have hu1 : u ≠ w₁ := fun h => Q.vertexOf_rev_ne q₁ (h.symm.trans hv₁.symm)
  have hu2 : u ≠ w₂ := fun h => Q.vertexOf_rev_ne q₂ (h.symm.trans hv₂.symm)
  have h01 : w₀ ≠ w₁ := fun h => Q.rot_ne q₀ (all_odd_four_no_parallel_edges Q hV4 hodd (hv₀.trans hv₁.symm) h).symm
  have h12 : w₁ ≠ w₂ := fun h => Q.rot_ne q₁ (all_odd_four_no_parallel_edges Q hV4 hodd (hv₁.trans hv₂.symm) h).symm
  have h02 : w₀ ≠ w₂ := fun h => Q.rot_sq_ne q₀ (all_odd_four_no_parallel_edges Q hV4 hodd (hv₀.trans hv₂.symm) h).symm
  have hcard4 : ({u, w₀, w₁, w₂} : Finset Q.Vertex).card = Fintype.card Q.Vertex := by
    rw [← Nat.card_eq_fintype_card, hV4,
      Finset.card_insert_of_notMem (by simp [hu0, hu1, hu2]),
      Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have huniv : ({u, w₀, w₁, w₂} : Finset Q.Vertex) = Finset.univ :=
    Finset.eq_univ_of_card _ hcard4
  have hvmem : v ∈ ({u, w₀, w₁, w₂} : Finset Q.Vertex) := by rw [huniv]; exact Finset.mem_univ v
  simp only [Finset.mem_insert, Finset.mem_singleton] at hvmem
  rcases hvmem with rfl | rfl | rfl | rfl
  · exact absurd rfl huv
  · exact ⟨q₀, hv₀, rfl⟩
  · exact ⟨q₁, hv₁, rfl⟩
  · exact ⟨q₂, hv₂, rfl⟩

/-- Use the four triangular face relations on the tetrahedral base to generate the
abelianized monodromy group from the face products. -/
private lemma all_odd_four_face_h_generates (hV4 : Nat.card Q.Vertex = 4)
    (hodd : ∀ F : Q.Face, Odd (Q.faceLength F)) :
    Subgroup.closure (Set.range fun F' : Q.Face =>
      ∏ q ∈ Finset.univ.filter (fun q : DQ => Q.faceOf q = F'),
        Abelianization.of (td.hStepV q)) = ⊤ := by
  let H : Subgroup (Abelianization td.G) :=
    Subgroup.closure (Set.range fun F' : Q.Face =>
      ∏ q ∈ Finset.univ.filter (fun q : DQ => Q.faceOf q = F'),
        Abelianization.of (td.hStepV q))
  let Qab := Abelianization td.G ⧸ H
  let πq := QuotientGroup.mk' H
  let α : DQ → Qab := fun q =>
    πq (Abelianization.of (⟨td.hEdge q, Subgroup.subset_closure ⟨q, rfl⟩⟩ : td.G))
  let β : DQ → Qab := fun q => (α (Q.rev q))⁻¹ * α q
  have hβ_eq : ∀ q : DQ, β q = πq (Abelianization.of (td.hStepV q)) := by
    intro q
    simp only [β, α, ← map_inv, ← map_mul]
    rfl
  have hβ_rev : ∀ q : DQ, β (Q.rev q) = (β q)⁻¹ := by
    intro q
    simp only [β, Q.rev_apply_rev, mul_inv]
    rw [inv_inv, mul_comm]
  have hβ_tri : ∀ q : DQ, β q * β (Q.faceNext q) * β (Q.faceNext (Q.faceNext q)) = 1 := by
    intro q
    rcases all_odd_four_face_darts Q hV4 hodd q with ⟨_, h01, h12, h02, hfilt⟩
    have hmem : (∏ r ∈ Finset.univ.filter (fun r : DQ => Q.faceOf r = Q.faceOf q),
        Abelianization.of (td.hStepV r)) ∈ H := Subgroup.subset_closure ⟨Q.faceOf q, rfl⟩
    have h1 : πq (∏ r ∈ Finset.univ.filter (fun r : DQ => Q.faceOf r = Q.faceOf q),
        Abelianization.of (td.hStepV r)) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
    rw [hfilt, Finset.prod_insert (by simp [h01, h02]),
      Finset.prod_insert (by simp [h12]), Finset.prod_singleton, map_mul, map_mul,
      ← hβ_eq, ← hβ_eq, ← hβ_eq, ← mul_assoc] at h1
    exact h1
  rcases Q.nonempty_vertex with ⟨v₀⟩
  let ψ : Q.Vertex → Qab := fun v =>
    if h : v = v₀ then 1 else β (all_odd_four_exists_dart_between Q hV4 hodd (Ne.symm h)).choose
  have hψ_v₀ : ψ v₀ = 1 := by simp [ψ]
  have hψ_out : ∀ {q : DQ}, Q.vertexOf q = v₀ → ψ (Q.vertexOf (Q.rev q)) = β q := by
    intro q hq
    have hne : Q.vertexOf (Q.rev q) ≠ v₀ := fun h => Q.vertexOf_rev_ne q (h.trans hq.symm)
    simp only [ψ, hne, ↓reduceDIte]
    have hspec := (all_odd_four_exists_dart_between Q hV4 hodd (Ne.symm hne)).choose_spec
    have heq := all_odd_four_no_parallel_edges Q hV4 hodd (hspec.1.trans hq.symm) hspec.2
    rw [heq]
  have hψ_in : ∀ {q : DQ}, Q.vertexOf (Q.rev q) = v₀ → ψ (Q.vertexOf q) = (β q)⁻¹ := by
    intro q hq
    have h1 := hψ_out (q := Q.rev q) hq
    rw [Q.rev_apply_rev, hβ_rev] at h1
    exact h1
  have hβ_cob : ∀ q : DQ, β q = ψ (Q.vertexOf (Q.rev q)) * (ψ (Q.vertexOf q))⁻¹ := by
    intro q
    set u := Q.vertexOf q
    set w := Q.vertexOf (Q.rev q)
    have huw : u ≠ w := fun h => Q.vertexOf_rev_ne q h.symm
    by_cases hu0 : u = v₀
    · rw [hu0, hψ_v₀, inv_one, mul_one]; exact (hψ_out hu0).symm
    · by_cases hw0 : w = v₀
      · rw [hw0, hψ_v₀, one_mul, hψ_in hw0, inv_inv]
      · set r₁ := Q.faceNext q
        set r₂ := Q.rot (Q.rot (Q.rev q))
        have hr₁_eq : r₁ = Q.rot (Q.rev q) := by
          dsimp only [r₁]; rw [Q.faceNext_eq_rot_mul_rev]; rfl
        have hvr₁ : Q.vertexOf r₁ = w := by rw [hr₁_eq, Q.vertexOf_rot]
        have hvr₂ : Q.vertexOf r₂ = w := by dsimp only [r₂]; rw [Q.vertexOf_rot, Q.vertexOf_rot]
        set x₁ := Q.vertexOf (Q.rev r₁)
        set x₂ := Q.vertexOf (Q.rev r₂)
        have hwx₁ : w ≠ x₁ := fun h => Q.vertexOf_rev_ne r₁ (h.symm.trans hvr₁.symm)
        have hwx₂ : w ≠ x₂ := fun h => Q.vertexOf_rev_ne r₂ (h.symm.trans hvr₂.symm)
        have hux₁ : u ≠ x₁ := fun h => by
          have heq := all_odd_four_no_parallel_edges Q hV4 hodd hvr₁
            (by rw [Q.rev_apply_rev]; exact h.symm)
          exact Q.rot_ne (Q.rev q) (hr₁_eq.symm.trans heq)
        have hux₂ : u ≠ x₂ := fun h => by
          have heq := all_odd_four_no_parallel_edges Q hV4 hodd hvr₂
            (by rw [Q.rev_apply_rev]; exact h.symm)
          exact Q.rot_sq_ne (Q.rev q) heq
        have hx₁₂ : x₁ ≠ x₂ := fun h => by
          have heq := all_odd_four_no_parallel_edges Q hV4 hodd (hvr₁.trans hvr₂.symm) h
          have hr₂' : Q.rot r₁ = r₂ := by rw [hr₁_eq]
          exact Q.rot_ne r₁ (hr₂'.trans heq.symm)
        have hcard4 : ({w, u, x₁, x₂} : Finset Q.Vertex).card = Fintype.card Q.Vertex := by
          rw [← Nat.card_eq_fintype_card, hV4,
            Finset.card_insert_of_notMem (by simp [huw.symm, hwx₁, hwx₂]),
            Finset.card_insert_of_notMem (by simp [hux₁, hux₂]),
            Finset.card_insert_of_notMem (by simp [hx₁₂]), Finset.card_singleton]
        have hv₀_mem : v₀ ∈ ({w, u, x₁, x₂} : Finset Q.Vertex) := by
          rw [Finset.eq_univ_of_card _ hcard4]; exact Finset.mem_univ v₀
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv₀_mem
        rcases hv₀_mem with h | h | h | h
        · exact absurd h.symm hw0
        · exact absurd h.symm hu0
        · -- `x₁ = v₀`: use triangle `q, r₁, Q.faceNext r₁`
          have htri := hβ_tri q
          have hr₁_in : Q.vertexOf (Q.rev r₁) = v₀ := h.symm
          have hr₃_out : Q.vertexOf (Q.faceNext r₁) = v₀ := by
            rw [Q.vertexOf_faceNext_eq_vertexOf_rev, hr₁_in]
          have hr₃_in : Q.vertexOf (Q.rev (Q.faceNext r₁)) = u := by
            rw [← Q.vertexOf_faceNext_eq_vertexOf_rev, (all_odd_four_face_darts Q hV4 hodd q).1]
          have hβr₁ : β r₁ = (ψ w)⁻¹ := by
            have := hψ_in hr₁_in; rw [hvr₁] at this; rw [this, inv_inv]
          have hβr₃ : β (Q.faceNext r₁) = ψ u := by
            have := hψ_out hr₃_out; rw [hr₃_in] at this; exact this.symm
          change β q * β r₁ * β (Q.faceNext r₁) = 1 at htri
          rw [hβr₁, hβr₃] at htri
          calc β q = β q * ((ψ w)⁻¹ * ψ w) * (ψ u * (ψ u)⁻¹) := by simp
            _ = (β q * (ψ w)⁻¹ * ψ u) * (ψ w * (ψ u)⁻¹) := by ac_rfl
            _ = ψ w * (ψ u)⁻¹ := by rw [htri, one_mul]
        · -- `x₂ = v₀`: use triangle `Q.rev q, s₁, s₂` where `s₂ = Q.rev r₂`
          have htri := hβ_tri (Q.rev q)
          set s₁ := Q.faceNext (Q.rev q)
          set s₂ := Q.faceNext s₁
          have hs₂_eq : s₂ = Q.rev r₂ := by
            have hfn : Q.faceNext s₂ = Q.rev q := (all_odd_four_face_darts Q hV4 hodd (Q.rev q)).1
            have hrot : Q.rot (Q.rev s₂) = Q.rev q := by
              rw [Q.faceNext_eq_rot_mul_rev] at hfn; exact hfn
            have hrev : Q.rev s₂ = r₂ := by
              dsimp only [r₂]; rw [← hrot, Q.rot_apply_rot_apply_rot]
            rw [← hrev, Q.rev_apply_rev]
          have hs₂_out : Q.vertexOf s₂ = v₀ := by rw [hs₂_eq]; exact h.symm
          have hs₂_in : Q.vertexOf (Q.rev s₂) = w := by rw [hs₂_eq, Q.rev_apply_rev]; exact hvr₂
          have hs₁_out : Q.vertexOf s₁ = u := by
            dsimp only [s₁]; rw [Q.vertexOf_faceNext_eq_vertexOf_rev, Q.rev_apply_rev]
          have hs₁_in : Q.vertexOf (Q.rev s₁) = v₀ := by
            rw [← Q.vertexOf_faceNext_eq_vertexOf_rev]; exact hs₂_out
          have hβs₁ : β s₁ = (ψ u)⁻¹ := by
            have := hψ_in hs₁_in; rw [hs₁_out] at this; rw [this, inv_inv]
          have hβs₂ : β s₂ = ψ w := by
            have := hψ_out hs₂_out; rw [hs₂_in] at this; exact this.symm
          change β (Q.rev q) * β s₁ * β s₂ = 1 at htri
          rw [hβ_rev, hβs₁, hβs₂] at htri
          calc β q = β q * (ψ u * (ψ u)⁻¹) * ((ψ w)⁻¹ * ψ w) := by simp
            _ = ((β q)⁻¹ * (ψ u)⁻¹ * ψ w)⁻¹ * (ψ w * (ψ u)⁻¹) := by
                simp only [mul_inv, inv_inv]; ac_rfl
            _ = ψ w * (ψ u)⁻¹ := by rw [htri, inv_one, one_mul]
  let Φ : Q.Vertex ⊕ Q.Edge → Qab := fun x =>
    match x with
    | Sum.inl v => ψ v
    | Sum.inr e => α (Quotient.out e) * ψ (Q.vertexOf (Quotient.out e))
  have hΦ_edge : ∀ q : DQ, Φ (Sum.inr (Q.edgeOf q)) = α q * ψ (Q.vertexOf q) := by
    intro q
    have hinv : α (Q.rev q) * ψ (Q.vertexOf (Q.rev q)) = α q * ψ (Q.vertexOf q) := by
      have hc := hβ_cob q
      have hψw : ψ (Q.vertexOf (Q.rev q)) = β q * ψ (Q.vertexOf q) := by
        rw [hc, mul_assoc, inv_mul_cancel, mul_one]
      rw [hψw]; dsimp only [β]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    have heq : Q.edgeOf q = Q.edgeOf (Quotient.out (Q.edgeOf q)) := (Quotient.out_eq _).symm
    rw [Q.edgeOf_eq_iff] at heq
    change α (Quotient.out (Q.edgeOf q)) * ψ (Q.vertexOf (Quotient.out (Q.edgeOf q))) =
      α q * ψ (Q.vertexOf q)
    rcases heq with h | h
    · rw [h]
    · rw [h, hinv]
  have hΦ_adj : ∀ {x y : Q.Vertex ⊕ Q.Edge},
      (subdividedSubgraph Q td.T_sub).Adj x y → Φ x = Φ y := by
    rintro x y ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [hΦ_edge t]
      have hα1 : α t = 1 := by
        have ht1 : (⟨td.hEdge t, Subgroup.subset_closure ⟨t, rfl⟩⟩ : td.G) = 1 :=
          Subtype.ext (td.tree_triv t ht)
        simp only [α, ht1, map_one]
      simp [Φ, hα1]
    · rw [hΦ_edge t]
      have hα1 : α t = 1 := by
        have ht1 : (⟨td.hEdge t, Subgroup.subset_closure ⟨t, rfl⟩⟩ : td.G) = 1 :=
          Subtype.ext (td.tree_triv t ht)
        simp only [α, ht1, map_one]
      simp [Φ, hα1]
  have hΦ_const : ∀ x y : Q.Vertex ⊕ Q.Edge, Φ x = Φ y := by
    intro x y
    rcases td.tree_conn.preconnected x y with ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hΦ_adj hadj).trans ih
  have hα_one : ∀ q : DQ, α q = 1 := by
    intro q
    have h := hΦ_const (Sum.inr (Q.edgeOf q)) (Sum.inl (Q.vertexOf q))
    rw [hΦ_edge q] at h
    change α q * ψ (Q.vertexOf q) = ψ (Q.vertexOf q) at h
    exact mul_right_cancel (h.trans (one_mul _).symm)
  rw [eq_top_iff]
  intro x hx
  clear hx
  rcases abelianization_of_surjective x with ⟨⟨g, hg⟩, rfl⟩
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨q, rfl⟩
    exact (QuotientGroup.eq_one_iff _).mp (hα_one q)
  | one =>
    have heq : (⟨1, Subgroup.one_mem _⟩ : td.G) = 1 := rfl
    rw [heq, map_one]; exact H.one_mem
  | mul y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
    have heq : (⟨y₁ * y₂, Subgroup.mul_mem _ hy₁ hy₂⟩ : td.G) = ⟨y₁, hy₁⟩ * ⟨y₂, hy₂⟩ := rfl
    rw [heq, map_mul]; exact H.mul_mem ih₁ ih₂
  | inv y hy ihy =>
    have heq : (⟨y⁻¹, Subgroup.inv_mem _ hy⟩ : td.G) = (⟨y, hy⟩ : td.G)⁻¹ := rfl
    rw [heq, map_inv]; exact H.inv_mem ihy

/-- Cubing a triangular face turn yields an element of `K` whose abelianized action is
`(h_{F'}, 1)` on the 3 moved vertices and 3 moved edges of `F'` and `1` elsewhere. -/
private lemma faceTurn_cube_kAb (hV4 : Nat.card Q.Vertex = 4)
    (hodd : ∀ F : Q.Face, Odd (Q.faceLength F)) (F' : Q.Face) :
    let hF : Abelianization td.G :=
      ∏ q ∈ Finset.univ.filter (fun q : DQ => Q.faceOf q = F'), Abelianization.of (td.hStepV q)
    ((fun i : Q.Vertex => if Q.turnVertex F' i ≠ i then (hF, (1 : Multiplicative (ZMod 3))) else 1),
     (fun j : Q.Edge => if Q.turnEdge F' j ≠ j then (hF, (1 : Multiplicative (ZMod 2))) else 1)) ∈
      td.kAb.range := by
  intro hF
  have hlen3 := (all_odd_four_props Q hV4 hodd).2.2 F'
  let F := td.hcov.faceEquiv.symm F'
  have hFeq : td.hcov.faceEquiv F = F' := Equiv.apply_symm_apply _ _
  let g := td.faceTurnGen F
  have hpos : td.basePos g = (Q.turnVertex F', Q.turnEdge F') := by
    rw [td.basePos_faceTurn, hFeq]
  rcases permThreeCycle_of_isCycle_card3 (Q.turnVertex_isCycle F')
    (by rw [Q.card_support_turnVertex F', hlen3]) with ⟨va, vb, vc, hvab, hvbc, hvac, hvcyc⟩
  rcases permThreeCycle_of_isCycle_card3 (Q.turnEdge_isCycle F')
    (by rw [Q.card_support_turnEdge F', hlen3]) with ⟨ea, eb, ec, heab, hebc, heac, hecyc⟩
  have hcube_perm : ∀ {α : Type} [DecidableEq α] {x y z : α},
      x ≠ y → y ≠ z → x ≠ z → permThreeCycle x y z ^ 3 = 1 := by
    intro α _ x y z hxy hyz hxz
    ext w
    rw [pow_succ, pow_succ, pow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    by_cases h1 : w = x
    · rw [h1, permThreeCycle_apply_fst hxy hxz, permThreeCycle_apply_snd hxz hyz,
        permThreeCycle_apply_thd]; rfl
    · by_cases h2 : w = y
      · rw [h2, permThreeCycle_apply_snd hxz hyz, permThreeCycle_apply_thd,
          permThreeCycle_apply_fst hxy hxz]; rfl
      · by_cases h3 : w = z
        · rw [h3, permThreeCycle_apply_thd, permThreeCycle_apply_fst hxy hxz,
            permThreeCycle_apply_snd hxz hyz]; rfl
        · rw [permThreeCycle_apply_other h1 h2 h3, permThreeCycle_apply_other h1 h2 h3,
            permThreeCycle_apply_other h1 h2 h3]; rfl
  have hg3K : g ^ 3 ∈ td.K := by
    change td.basePos (g ^ 3) = 1
    rw [map_pow, hpos]
    refine Prod.ext ?_ ?_
    · change Q.turnVertex F' ^ 3 = 1; rw [hvcyc]; exact hcube_perm hvab hvbc hvac
    · change Q.turnEdge F' ^ 3 = 1; rw [hecyc]; exact hcube_perm heab hebc heac
  have hprodV : ∏ i : Q.Vertex, td.abVHom (td.localV g i) = (hF, 1) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_prod, abVHom, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [td.faceTurn_sheetSum F, hFeq]
    · apply Multiplicative.toAdd.injective
      simp only [Prod.snd_prod, abVHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_prod, toAdd_one]
      exact (td.necessity g).1
  have hprodE : ∏ j : Q.Edge, td.abEHom (td.localE g j) = (hF, 1) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_prod, abEHom, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← (td.necessity g).2.2.2.1, td.faceTurn_sheetSum F, hFeq]
    · apply Multiplicative.toAdd.injective
      simp only [Prod.snd_prod, abEHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_prod, toAdd_one]
      exact (td.necessity g).2.1
  have hprodV3 : td.abVHom (td.localV g va) * td.abVHom (td.localV g vb) * td.abVHom (td.localV g vc) = (hF, 1) := by
    rw [← hprodV]
    have hsub : ({va, vb, vc} : Finset Q.Vertex) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub (fun i _ hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hfix : Q.turnVertex (td.hcov.faceEquiv F) i = i := by
        rw [hFeq, hvcyc]; exact permThreeCycle_apply_other hi.1 hi.2.1 hi.2.2
      rw [td.faceTurn_localV_of_fixed F hfix, map_one])]
    rw [Finset.prod_insert (by simp [hvab, hvac]),
      Finset.prod_insert (by simp [hvbc]), Finset.prod_singleton, mul_assoc]
  have hprodE3 : td.abEHom (td.localE g ea) * td.abEHom (td.localE g eb) * td.abEHom (td.localE g ec) = (hF, 1) := by
    rw [← hprodE]
    have hsub : ({ea, eb, ec} : Finset Q.Edge) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub (fun j _ hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hfix : Q.turnEdge (td.hcov.faceEquiv F) j = j := by
        rw [hFeq, hecyc]; exact permThreeCycle_apply_other hj.1 hj.2.1 hj.2.2
      rw [td.faceTurn_localE_of_fixed F hfix, map_one])]
    rw [Finset.prod_insert (by simp [heab, heac]),
      Finset.prod_insert (by simp [hebc]), Finset.prod_singleton, mul_assoc]
  have hpow3V : ∀ i : Q.Vertex,
      td.abVHom (td.localV (g ^ 3) i) =
        td.abVHom (td.localV g (Q.turnVertex F' (Q.turnVertex F' i))) *
        td.abVHom (td.localV g (Q.turnVertex F' i)) *
        td.abVHom (td.localV g i) := by
    intro i
    rw [show g ^ 3 = g * (g * g) by rw [pow_succ, pow_succ, pow_one, mul_assoc]]
    rw [td.localV_mul g (g * g) i, td.localV_mul g g i, map_mul td.basePos g g, hpos,
      map_mul, map_mul]
    change td.abVHom (td.localV g (Q.turnVertex F' (Q.turnVertex F' i))) *
        (td.abVHom (td.localV g (Q.turnVertex F' i)) * td.abVHom (td.localV g i)) = _
    rw [mul_assoc]
  have hpow3E : ∀ j : Q.Edge,
      td.abEHom (td.localE (g ^ 3) j) =
        td.abEHom (td.localE g (Q.turnEdge F' (Q.turnEdge F' j))) *
        td.abEHom (td.localE g (Q.turnEdge F' j)) *
        td.abEHom (td.localE g j) := by
    intro j
    rw [show g ^ 3 = g * (g * g) by rw [pow_succ, pow_succ, pow_one, mul_assoc]]
    rw [td.localE_mul g (g * g) j, td.localE_mul g g j, map_mul td.basePos g g, hpos,
      map_mul, map_mul]
    change td.abEHom (td.localE g (Q.turnEdge F' (Q.turnEdge F' j))) *
        (td.abEHom (td.localE g (Q.turnEdge F' j)) * td.abEHom (td.localE g j)) = _
    rw [mul_assoc]
  refine ⟨⟨g ^ 3, hg3K⟩, Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
  · change td.abVHom (td.localV (g ^ 3) i) = _
    dsimp only
    rw [hpow3V i]
    by_cases h1 : i = va
    · rw [h1]
      have hne : Q.turnVertex F' va ≠ va := by rw [hvcyc, permThreeCycle_apply_fst hvab hvac]; exact hvab.symm
      split_ifs
      rw [hvcyc, permThreeCycle_apply_fst hvab hvac, permThreeCycle_apply_snd hvac hvbc, ← hprodV3]
      rw [mul_comm (td.abVHom (td.localV g vc) * _), mul_comm (td.abVHom (td.localV g vc)), ← mul_assoc]
    · by_cases h2 : i = vb
      · rw [h2]
        have hne : Q.turnVertex F' vb ≠ vb := by rw [hvcyc, permThreeCycle_apply_snd hvac hvbc]; exact hvbc.symm
        split_ifs
        rw [hvcyc, permThreeCycle_apply_snd hvac hvbc, permThreeCycle_apply_thd, ← hprodV3]
        rw [mul_assoc, mul_comm (td.abVHom (td.localV g vc)), ← mul_assoc]
      · by_cases h3 : i = vc
        · rw [h3]
          have hne : Q.turnVertex F' vc ≠ vc := by rw [hvcyc, permThreeCycle_apply_thd]; exact hvac
          split_ifs
          rw [hvcyc, permThreeCycle_apply_thd, permThreeCycle_apply_fst hvab hvac, ← hprodV3]
          rw [mul_comm (td.abVHom (td.localV g vb))]
        · have hfix : Q.turnVertex F' i = i := by rw [hvcyc]; exact permThreeCycle_apply_other h1 h2 h3
          simp only [hfix, ne_eq, not_true_eq_false, ↓reduceIte]
          have hfix' : Q.turnVertex (td.hcov.faceEquiv F) i = i := by rw [hFeq]; exact hfix
          rw [td.faceTurn_localV_of_fixed F hfix', map_one, mul_one, mul_one]
  · change td.abEHom (td.localE (g ^ 3) j) = _
    dsimp only
    rw [hpow3E j]
    by_cases h1 : j = ea
    · rw [h1]
      have hne : Q.turnEdge F' ea ≠ ea := by rw [hecyc, permThreeCycle_apply_fst heab heac]; exact heab.symm
      split_ifs
      rw [hecyc, permThreeCycle_apply_fst heab heac, permThreeCycle_apply_snd heac hebc, ← hprodE3]
      rw [mul_comm (td.abEHom (td.localE g ec) * _), mul_comm (td.abEHom (td.localE g ec)), ← mul_assoc]
    · by_cases h2 : j = eb
      · rw [h2]
        have hne : Q.turnEdge F' eb ≠ eb := by rw [hecyc, permThreeCycle_apply_snd heac hebc]; exact hebc.symm
        split_ifs
        rw [hecyc, permThreeCycle_apply_snd heac hebc, permThreeCycle_apply_thd, ← hprodE3]
        rw [mul_assoc, mul_comm (td.abEHom (td.localE g ec)), ← mul_assoc]
      · by_cases h3 : j = ec
        · rw [h3]
          have hne : Q.turnEdge F' ec ≠ ec := by rw [hecyc, permThreeCycle_apply_thd]; exact heac
          split_ifs
          rw [hecyc, permThreeCycle_apply_thd, permThreeCycle_apply_fst heab heac, ← hprodE3]
          rw [mul_comm (td.abEHom (td.localE g eb))]
        · have hfix : Q.turnEdge F' j = j := by rw [hecyc]; exact permThreeCycle_apply_other h1 h2 h3
          simp only [hfix, ne_eq, not_true_eq_false, ↓reduceIte]
          have hfix' : Q.turnEdge (td.hcov.faceEquiv F) j = j := by rw [hFeq]; exact hfix
          rw [td.faceTurn_localE_of_fixed F hfix', map_one, mul_one, mul_one]

/-! ### Main §4 Separation Theorems (`kAb_pair_diff_E`, `kAb_pair_diff_V`, `kAb_mem_range_of_prod_eq_one`, `kAb_range_iff`) -/

/-- Every pure edge pair difference `(1, pairE j₁ j₂ b)` lies in `td.kAb.range`. -/
theorem kAb_pair_diff_E (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q)
    (j₁ j₂ : Q.Edge) (hne : j₁ ≠ j₂)
    (b : Abelianization td.G × Multiplicative (ZMod 2)) :
    (1, (fun j => if j = j₁ then b else if j = j₂ then b⁻¹ else 1)) ∈ td.kAb.range := by
  let _ := hf4
  have hE6 : 6 ≤ Fintype.card Q.Edge := by
    have := Q.three_mul_vertex_eq_two_mul_edge; rw [← Nat.card_eq_fintype_card]; omega
  let PE : Subgroup (Abelianization td.G × Multiplicative (ZMod 2)) :=
    { carrier := { x | (1, (fun j => if j = j₁ then x else if j = j₂ then x⁻¹ else 1)) ∈ td.kAb.range }
      one_mem' := by
        change (1, fun j => if j = j₁ then 1 else if j = j₂ then 1⁻¹ else 1) ∈ td.kAb.range
        have h1 : (1 : (Q.Vertex → Abelianization td.G × Multiplicative (ZMod 3)) ×
            (Q.Edge → Abelianization td.G × Multiplicative (ZMod 2))) =
            (1, fun j => if j = j₁ then 1 else if j = j₂ then 1⁻¹ else 1) := by
          refine Prod.ext rfl (funext fun j => ?_)
          by_cases h1 : j = j₁
          · simp only [h1, ↓reduceIte]; rfl
          · simp only [h1, ↓reduceIte]
            by_cases h2 : j = j₂
            · simp only [h2, ↓reduceIte, inv_one]; rfl
            · simp only [h2, ↓reduceIte]; rfl
        exact h1 ▸ td.kAb.range.one_mem
      mul_mem' := fun {x y} hx hy => by
        change (1, fun j => if j = j₁ then x * y else if j = j₂ then (x * y)⁻¹ else 1) ∈ td.kAb.range
        have hm := td.kAb.range.mul_mem hx hy
        have heq : ((1 : Q.Vertex → Abelianization td.G × Multiplicative (ZMod 3)),
              fun j => if j = j₁ then x else if j = j₂ then x⁻¹ else 1) *
            (1, fun j => if j = j₁ then y else if j = j₂ then y⁻¹ else 1) =
            (1, fun j => if j = j₁ then x * y else if j = j₂ then (x * y)⁻¹ else 1) := by
          refine Prod.ext (mul_one 1) (funext fun j => ?_)
          change (if j = j₁ then x else if j = j₂ then x⁻¹ else 1) *
              (if j = j₁ then y else if j = j₂ then y⁻¹ else 1) = _
          by_cases h1 : j = j₁
          · simp only [h1, ↓reduceIte]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : j = j₂
            · simp only [h2, ↓reduceIte, mul_inv]
            · simp only [h2, ↓reduceIte, mul_one]
        exact heq ▸ hm
      inv_mem' := fun {x} hx => by
        change (1, fun j => if j = j₁ then x⁻¹ else if j = j₂ then (x⁻¹)⁻¹ else 1) ∈ td.kAb.range
        have hi := td.kAb.range.inv_mem hx
        have heq : ((1, fun j => if j = j₁ then x else if j = j₂ then x⁻¹ else 1) :
            (Q.Vertex → Abelianization td.G × Multiplicative (ZMod 3)) ×
            (Q.Edge → Abelianization td.G × Multiplicative (ZMod 2)))⁻¹ =
            (1, fun j => if j = j₁ then x⁻¹ else if j = j₂ then (x⁻¹)⁻¹ else 1) := by
          refine Prod.ext inv_one (funext fun j => ?_)
          change (if j = j₁ then x else if j = j₂ then x⁻¹ else 1)⁻¹ = _
          by_cases h1 : j = j₁
          · simp only [h1, ↓reduceIte]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : j = j₂
            · simp only [h2, ↓reduceIte]
            · simp only [h2, ↓reduceIte, inv_one]
        exact heq ▸ hi }
  have hle : td.diffE ≤ PE := by
    rw [diffE, Subgroup.closure_le]
    rintro _ ⟨k, x, y, rfl⟩
    by_cases hxy : x = y
    · subst hxy; rw [mul_inv_cancel]; exact PE.one_mem
    · rcases exists_two_outside_pair (by omega) x y with ⟨z, _, _, hzx, hzy, _, _⟩
      rcases exists_two_outside_triple (by omega) x y z with ⟨u', w', huw', hu'x, hu'y, hu'z, hw'x, hw'y, hw'z⟩
      -- Use 3-cycle `τ₁ = (y x z)` then 3-cycle `τ₂ = (x u' w')`
      let τ₁ : Equiv.Perm Q.Edge := permThreeCycle y x z
      have hτ₁P : ((1 : Equiv.Perm Q.Vertex), τ₁) ∈ baseJointGroup Q :=
        alternatingGroup_prod_le_baseJointGroup Q
          (Subgroup.mem_prod.mpr ⟨(alternatingGroup Q.Vertex).one_mem,
            permThreeCycle_mem_alternatingGroup (Ne.symm hxy) hzx.symm⟩)
      have hk_mem : td.kAb k ∈ td.kAb.range := ⟨k, rfl⟩
      have hk1_mem := td.kAb.range.mul_mem hk_mem
        (td.kAb.range.inv_mem (td.kAb_conj_of_mem_baseJointGroup hP hτ₁P hk_mem))
      let v₁ := (td.kAb k * (fun i => (td.kAb k).1 ((1 : Equiv.Perm Q.Vertex)⁻¹ i),
        fun j => (td.kAb k).2 (τ₁⁻¹ j))⁻¹).1
      let e₁ := (td.kAb k * (fun i => (td.kAb k).1 ((1 : Equiv.Perm Q.Vertex)⁻¹ i),
        fun j => (td.kAb k).2 (τ₁⁻¹ j))⁻¹).2
      have hk1_pair : (v₁, e₁) ∈ td.kAb.range := hk1_mem
      have hv₁_eq : v₁ = 1 := funext fun i => by simp [v₁]
      have hτ₁_inv_x : τ₁⁻¹ x = y := by
        apply τ₁.injective; rw [perm_apply_inv]; exact (permThreeCycle_apply_fst (Ne.symm hxy) hzy.symm).symm
      have he₁_x : e₁ x = (td.kAb k).2 x * ((td.kAb k).2 y)⁻¹ := by
        change (td.kAb k).2 x * ((td.kAb k).2 (τ₁⁻¹ x))⁻¹ = _
        rw [hτ₁_inv_x]
      have he₁_other : ∀ q : Q.Edge, q ≠ x → q ≠ y → q ≠ z → e₁ q = 1 := by
        intro q hqx hqy hqz
        have hfix : τ₁⁻¹ q = q := by
          apply τ₁.injective; rw [perm_apply_inv]
          exact (permThreeCycle_apply_other hqy hqx hqz).symm
        change (td.kAb k).2 q * ((td.kAb k).2 (τ₁⁻¹ q))⁻¹ = 1
        rw [hfix, mul_inv_cancel]
      have he₁_u' : e₁ u' = 1 := he₁_other u' hu'x hu'y hu'z
      have he₁_w' : e₁ w' = 1 := he₁_other w' hw'x hw'y hw'z
      let τ₂ : Equiv.Perm Q.Edge := permThreeCycle x u' w'
      have hτ₂P : ((1 : Equiv.Perm Q.Vertex), τ₂) ∈ baseJointGroup Q :=
        alternatingGroup_prod_le_baseJointGroup Q
          (Subgroup.mem_prod.mpr ⟨(alternatingGroup Q.Vertex).one_mem,
            permThreeCycle_mem_alternatingGroup hu'x.symm huw'⟩)
      have hk2_mem := td.kAb.range.mul_mem hk1_pair
        (td.kAb.range.inv_mem (td.kAb_conj_of_mem_baseJointGroup hP hτ₂P hk1_pair))
      have hτ₂_inv_x : τ₂⁻¹ x = w' := by
        apply τ₂.injective; rw [perm_apply_inv]; exact (permThreeCycle_apply_thd x u' w').symm
      have hτ₂_inv_u' : τ₂⁻¹ u' = x := by
        apply τ₂.injective; rw [perm_apply_inv]; exact (permThreeCycle_apply_fst hu'x.symm hw'x.symm).symm
      have hτ₂_inv_w' : τ₂⁻¹ w' = u' := by
        apply τ₂.injective; rw [perm_apply_inv]; exact (permThreeCycle_apply_snd hw'x.symm huw').symm
      set d0 := (td.kAb k).2 x * ((td.kAb k).2 y)⁻¹
      have hpair_xu' : (1, fun j : Q.Edge => if j = x then d0 else if j = u' then d0⁻¹ else 1) ∈ td.kAb.range := by
        have heq : (v₁, e₁) * (fun i => v₁ ((1 : Equiv.Perm Q.Vertex)⁻¹ i), fun j => e₁ (τ₂⁻¹ j))⁻¹ =
            (1, fun j : Q.Edge => if j = x then d0 else if j = u' then d0⁻¹ else 1) := by
          refine Prod.ext (funext fun i => by simp [hv₁_eq]) (funext fun j => ?_)
          change e₁ j * (e₁ (τ₂⁻¹ j))⁻¹ = _
          by_cases h1 : j = x
          · rw [h1]; simp only [↓reduceIte, hτ₂_inv_x, he₁_w', inv_one, mul_one, he₁_x, d0]
          · by_cases h2 : j = u'
            · rw [h2]; simp only [hu'x, ↓reduceIte, hτ₂_inv_u', he₁_u', one_mul, he₁_x, d0]
            · by_cases h3 : j = w'
              · rw [h3]; simp only [hw'x, huw'.symm, ↓reduceIte, hτ₂_inv_w', he₁_w', he₁_u', inv_one, mul_one]
              · have hfix : τ₂⁻¹ j = j := by
                  apply τ₂.injective; rw [perm_apply_inv]
                  exact (permThreeCycle_apply_other h1 h2 h3).symm
                simp only [h1, h2, ↓reduceIte, hfix, mul_inv_cancel]
        exact heq ▸ hk2_mem
      rcases exists_alternating_map2 (by omega) hu'x.symm hne with ⟨τ₃, hτ₃A, hτ₃x, hτ₃u'⟩
      have hτ₃P : ((1 : Equiv.Perm Q.Vertex), τ₃) ∈ baseJointGroup Q :=
        alternatingGroup_prod_le_baseJointGroup Q
          (Subgroup.mem_prod.mpr ⟨(alternatingGroup Q.Vertex).one_mem, hτ₃A⟩)
      have hfin := td.kAb_conj_of_mem_baseJointGroup hP hτ₃P hpair_xu'
      have hfin_eq : (fun _ : Q.Vertex => (1 : Abelianization td.G × Multiplicative (ZMod 3)),
          fun j : Q.Edge => if τ₃⁻¹ j = x then d0 else if τ₃⁻¹ j = u' then d0⁻¹ else 1) =
          (1, fun j : Q.Edge => if j = j₁ then d0 else if j = j₂ then d0⁻¹ else 1) := by
        refine Prod.ext rfl (funext fun j => ?_)
        have hiff1 : τ₃⁻¹ j = x ↔ j = j₁ := by
          constructor
          · intro h; rw [← hτ₃x, ← h, perm_apply_inv]
          · intro h; apply τ₃.injective; rw [perm_apply_inv, h, hτ₃x]
        have hiff2 : τ₃⁻¹ j = u' ↔ j = j₂ := by
          constructor
          · intro h; rw [← hτ₃u', ← h, perm_apply_inv]
          · intro h; apply τ₃.injective; rw [perm_apply_inv, h, hτ₃u']
        simp only [hiff1, hiff2]
      change (1, fun j : Q.Edge => if j = j₁ then d0 else if j = j₂ then d0⁻¹ else 1) ∈ td.kAb.range
      exact hfin_eq ▸ hfin
  rw [td.diffE_eq_top h4 hP, top_le_iff] at hle
  have : b ∈ PE := by rw [hle]; exact Subgroup.mem_top b
  exact this

/-- Subgroup of `B × C_3` realized as pure vertex pair differences at `(i₁, i₂)`. -/
private noncomputable def pairVSubgroup (i₁ i₂ : Q.Vertex) :
    Subgroup (Abelianization td.G × Multiplicative (ZMod 3)) where
  carrier := { x | ((fun i => if i = i₁ then x else if i = i₂ then x⁻¹ else 1), 1) ∈ td.kAb.range }
  one_mem' := by
    change ((fun i => if i = i₁ then 1 else if i = i₂ then 1⁻¹ else 1), 1) ∈ td.kAb.range
    have h1 : (1 : (Q.Vertex → Abelianization td.G × Multiplicative (ZMod 3)) ×
        (Q.Edge → Abelianization td.G × Multiplicative (ZMod 2))) =
        ((fun i => if i = i₁ then 1 else if i = i₂ then 1⁻¹ else 1), 1) := by
      refine Prod.ext (funext fun i => ?_) rfl
      by_cases h1 : i = i₁
      · simp only [h1, ↓reduceIte]; rfl
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i = i₂
        · simp only [h2, ↓reduceIte, inv_one]; rfl
        · simp only [h2, ↓reduceIte]; rfl
    exact h1 ▸ td.kAb.range.one_mem
  mul_mem' := fun {x y} hx hy => by
    change ((fun i => if i = i₁ then x * y else if i = i₂ then (x * y)⁻¹ else 1), 1) ∈ td.kAb.range
    have hm := td.kAb.range.mul_mem hx hy
    have heq : ((fun i => if i = i₁ then x else if i = i₂ then x⁻¹ else 1),
          (1 : Q.Edge → Abelianization td.G × Multiplicative (ZMod 2))) *
        ((fun i => if i = i₁ then y else if i = i₂ then y⁻¹ else 1), 1) =
        ((fun i => if i = i₁ then x * y else if i = i₂ then (x * y)⁻¹ else 1), 1) := by
      refine Prod.ext (funext fun i => ?_) (mul_one 1)
      change (if i = i₁ then x else if i = i₂ then x⁻¹ else 1) *
          (if i = i₁ then y else if i = i₂ then y⁻¹ else 1) = _
      by_cases h1 : i = i₁
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i = i₂
        · simp only [h2, ↓reduceIte, mul_inv]
        · simp only [h2, ↓reduceIte, mul_one]
    exact heq ▸ hm
  inv_mem' := fun {x} hx => by
    change ((fun i => if i = i₁ then x⁻¹ else if i = i₂ then (x⁻¹)⁻¹ else 1), 1) ∈ td.kAb.range
    have hi := td.kAb.range.inv_mem hx
    have heq : (((fun i => if i = i₁ then x else if i = i₂ then x⁻¹ else 1), 1) :
        (Q.Vertex → Abelianization td.G × Multiplicative (ZMod 3)) ×
        (Q.Edge → Abelianization td.G × Multiplicative (ZMod 2)))⁻¹ =
        ((fun i => if i = i₁ then x⁻¹ else if i = i₂ then (x⁻¹)⁻¹ else 1), 1) := by
      refine Prod.ext (funext fun i => ?_) inv_one
      change (if i = i₁ then x else if i = i₂ then x⁻¹ else 1)⁻¹ = _
      by_cases h1 : i = i₁
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i = i₂
        · simp only [h2, ↓reduceIte]
        · simp only [h2, ↓reduceIte, inv_one]
    exact heq ▸ hi

private lemma mem_pairVSubgroup_of_conj (h4 : 4 ≤ Nat.card Q.Vertex)
    (hP : td.basePos.range = baseJointGroup Q) {i₁ i₂ x y : Q.Vertex} (hne : i₁ ≠ i₂)
    (hxy : x ≠ y) (val : Abelianization td.G × Multiplicative (ZMod 3))
    (hmem : ((fun i => if i = x then val else if i = y then val⁻¹ else 1), 1) ∈ td.kAb.range) :
    val ∈ td.pairVSubgroup i₁ i₂ := by
  have hV4 : 4 ≤ Fintype.card Q.Vertex := by rw [← Nat.card_eq_fintype_card]; exact h4
  rcases exists_alternating_map2 hV4 hxy hne with ⟨σ, hσA, hσx, hσy⟩
  have hσP : (σ, (1 : Equiv.Perm Q.Edge)) ∈ baseJointGroup Q :=
    alternatingGroup_prod_le_baseJointGroup Q
      (Subgroup.mem_prod.mpr ⟨hσA, (alternatingGroup Q.Edge).one_mem⟩)
  have hfin := td.kAb_conj_of_mem_baseJointGroup hP hσP hmem
  have hfin_eq : (fun i : Q.Vertex => if σ⁻¹ i = x then val else if σ⁻¹ i = y then val⁻¹ else 1,
      fun _ : Q.Edge => (1 : Abelianization td.G × Multiplicative (ZMod 2))) =
      ((fun i : Q.Vertex => if i = i₁ then val else if i = i₂ then val⁻¹ else 1), 1) := by
    refine Prod.ext (funext fun i => ?_) rfl
    have hiff1 : σ⁻¹ i = x ↔ i = i₁ := by
      constructor
      · intro h; rw [← hσx, ← h, perm_apply_inv]
      · intro h; apply σ.injective; rw [perm_apply_inv, h, hσx]
    have hiff2 : σ⁻¹ i = y ↔ i = i₂ := by
      constructor
      · intro h; rw [← hσy, ← h, perm_apply_inv]
      · intro h; apply σ.injective; rw [perm_apply_inv, h, hσy]
    simp only [hiff1, hiff2]
  change ((fun i : Q.Vertex => if i = i₁ then val else if i = i₂ then val⁻¹ else 1), 1) ∈ td.kAb.range
  exact hfin_eq ▸ hfin

private lemma kAb_pair_diff_V_ge5 (h5 : 5 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q) {i₁ i₂ : Q.Vertex} (hne : i₁ ≠ i₂)
    (a : Abelianization td.G × Multiplicative (ZMod 3)) :
    a ∈ td.pairVSubgroup i₁ i₂ := by
  have h4 : 4 ≤ Nat.card Q.Vertex := by omega
  have hV5 : 5 ≤ Fintype.card Q.Vertex := by rw [← Nat.card_eq_fintype_card]; exact h5
  have hnt : ¬ ((∀ F : Q.Face, Odd (Q.faceLength F)) ∧ Nat.card Q.Vertex = 4) := by omega
  have hle : td.diffV ≤ td.pairVSubgroup i₁ i₂ := by
    rw [diffV, Subgroup.closure_le]
    rintro _ ⟨k, x, y, rfl⟩
    by_cases hxy : x = y
    · subst hxy; rw [mul_inv_cancel]; exact (td.pairVSubgroup i₁ i₂).one_mem
    · rcases exists_two_outside_pair (by omega) x y with ⟨z, _, _, hzx, hzy, _, _⟩
      rcases exists_two_outside_triple hV5 x y z with ⟨u', w', huw', hu'x, hu'y, hu'z, hw'x, hw'y, hw'z⟩
      let σ₁ : Equiv.Perm Q.Vertex := permThreeCycle y x z
      have hσ₁P : (σ₁, (1 : Equiv.Perm Q.Edge)) ∈ baseJointGroup Q :=
        alternatingGroup_prod_le_baseJointGroup Q
          (Subgroup.mem_prod.mpr ⟨permThreeCycle_mem_alternatingGroup (Ne.symm hxy) hzx.symm,
            (alternatingGroup Q.Edge).one_mem⟩)
      have hk_mem : td.kAb k ∈ td.kAb.range := ⟨k, rfl⟩
      have hk1_mem := td.kAb.range.mul_mem hk_mem
        (td.kAb.range.inv_mem (td.kAb_conj_of_mem_baseJointGroup hP hσ₁P hk_mem))
      let v₁ := (td.kAb k * (fun i => (td.kAb k).1 (σ₁⁻¹ i),
        fun j => (td.kAb k).2 ((1 : Equiv.Perm Q.Edge)⁻¹ j))⁻¹).1
      let e₁ := (td.kAb k * (fun i => (td.kAb k).1 (σ₁⁻¹ i),
        fun j => (td.kAb k).2 ((1 : Equiv.Perm Q.Edge)⁻¹ j))⁻¹).2
      have hk1_pair : (v₁, e₁) ∈ td.kAb.range := hk1_mem
      have he₁_eq : e₁ = 1 := funext fun j => by simp [e₁]
      have hσ₁_inv_x : σ₁⁻¹ x = y := by
        apply σ₁.injective; rw [perm_apply_inv]; exact (permThreeCycle_apply_fst (Ne.symm hxy) hzy.symm).symm
      have hv₁_x : v₁ x = (td.kAb k).1 x * ((td.kAb k).1 y)⁻¹ := by
        change (td.kAb k).1 x * ((td.kAb k).1 (σ₁⁻¹ x))⁻¹ = _
        rw [hσ₁_inv_x]
      have hv₁_other : ∀ q : Q.Vertex, q ≠ x → q ≠ y → q ≠ z → v₁ q = 1 := by
        intro q hqx hqy hqz
        have hfix : σ₁⁻¹ q = q := by
          apply σ₁.injective; rw [perm_apply_inv]
          exact (permThreeCycle_apply_other hqy hqx hqz).symm
        change (td.kAb k).1 q * ((td.kAb k).1 (σ₁⁻¹ q))⁻¹ = 1
        rw [hfix, mul_inv_cancel]
      have hv₁_u' : v₁ u' = 1 := hv₁_other u' hu'x hu'y hu'z
      have hv₁_w' : v₁ w' = 1 := hv₁_other w' hw'x hw'y hw'z
      let σ₂ : Equiv.Perm Q.Vertex := permThreeCycle x u' w'
      have hσ₂P : (σ₂, (1 : Equiv.Perm Q.Edge)) ∈ baseJointGroup Q :=
        alternatingGroup_prod_le_baseJointGroup Q
          (Subgroup.mem_prod.mpr ⟨permThreeCycle_mem_alternatingGroup hu'x.symm huw',
            (alternatingGroup Q.Edge).one_mem⟩)
      have hk2_mem := td.kAb.range.mul_mem hk1_pair
        (td.kAb.range.inv_mem (td.kAb_conj_of_mem_baseJointGroup hP hσ₂P hk1_pair))
      have hσ₂_inv_x : σ₂⁻¹ x = w' := by
        apply σ₂.injective; rw [perm_apply_inv]; exact (permThreeCycle_apply_thd x u' w').symm
      have hσ₂_inv_u' : σ₂⁻¹ u' = x := by
        apply σ₂.injective; rw [perm_apply_inv]; exact (permThreeCycle_apply_fst hu'x.symm hw'x.symm).symm
      have hσ₂_inv_w' : σ₂⁻¹ w' = u' := by
        apply σ₂.injective; rw [perm_apply_inv]; exact (permThreeCycle_apply_snd hw'x.symm huw').symm
      set d0 := (td.kAb k).1 x * ((td.kAb k).1 y)⁻¹
      have hpair_xu' : ((fun i : Q.Vertex => if i = x then d0 else if i = u' then d0⁻¹ else 1), 1) ∈
          td.kAb.range := by
        have heq : (v₁, e₁) * (fun i => v₁ (σ₂⁻¹ i), fun j => e₁ ((1 : Equiv.Perm Q.Edge)⁻¹ j))⁻¹ =
            ((fun i : Q.Vertex => if i = x then d0 else if i = u' then d0⁻¹ else 1), 1) := by
          refine Prod.ext (funext fun i => ?_) (funext fun j => by simp [he₁_eq])
          change v₁ i * (v₁ (σ₂⁻¹ i))⁻¹ = _
          by_cases h1 : i = x
          · rw [h1]; simp only [↓reduceIte, hσ₂_inv_x, hv₁_w', inv_one, mul_one, hv₁_x, d0]
          · by_cases h2 : i = u'
            · rw [h2]; simp only [hu'x, ↓reduceIte, hσ₂_inv_u', hv₁_u', one_mul, hv₁_x, d0]
            · by_cases h3 : i = w'
              · rw [h3]; simp only [hw'x, huw'.symm, ↓reduceIte, hσ₂_inv_w', hv₁_w', hv₁_u', inv_one, mul_one]
              · have hfix : σ₂⁻¹ i = i := by
                  apply σ₂.injective; rw [perm_apply_inv]
                  exact (permThreeCycle_apply_other h1 h2 h3).symm
                simp only [h1, h2, ↓reduceIte, hfix, mul_inv_cancel]
        exact heq ▸ hk2_mem
      exact td.mem_pairVSubgroup_of_conj h4 hP hne hu'x.symm d0 hpair_xu'
  rw [td.diffV_eq_top_of_not_tetra h4 hf4 hP hnt, top_le_iff] at hle
  have : a ∈ td.pairVSubgroup i₁ i₂ := by rw [hle]; exact Subgroup.mem_top a
  exact this

private lemma kAb_pair_diff_V_tetra_sheet (hVeq4 : Nat.card Q.Vertex = 4)
    (hodd : ∀ F : Q.Face, Odd (Q.faceLength F)) (hP : td.basePos.range = baseJointGroup Q)
    {i₁ i₂ : Q.Vertex} (hne : i₁ ≠ i₂) (b : Abelianization td.G) :
    (b, (1 : Multiplicative (ZMod 3))) ∈ td.pairVSubgroup i₁ i₂ := by
  have h4 : 4 ≤ Nat.card Q.Vertex := by omega
  have hV4 : 4 ≤ Fintype.card Q.Vertex := by rw [← Nat.card_eq_fintype_card]; exact h4
  let Hsheet : Subgroup (Abelianization td.G) :=
    { carrier := { x | (x, (1 : Multiplicative (ZMod 3))) ∈ td.pairVSubgroup i₁ i₂ }
      one_mem' := (td.pairVSubgroup i₁ i₂).one_mem
      mul_mem' := fun {x y} hx hy => by
        change (x * y, (1 : Multiplicative (ZMod 3))) ∈ td.pairVSubgroup i₁ i₂
        exact (show ((x, (1 : Multiplicative (ZMod 3))) * (y, 1)) = (x * y, 1) from
          Prod.ext rfl (mul_one 1)) ▸ (td.pairVSubgroup i₁ i₂).mul_mem hx hy
      inv_mem' := fun {x} hx => by
        change (x⁻¹, (1 : Multiplicative (ZMod 3))) ∈ td.pairVSubgroup i₁ i₂
        exact (show ((x, (1 : Multiplicative (ZMod 3)))⁻¹) = (x⁻¹, 1) from
          Prod.ext rfl inv_one) ▸ (td.pairVSubgroup i₁ i₂).inv_mem hx }
  have hle : Subgroup.closure (Set.range fun F' : Q.Face =>
      ∏ q ∈ Finset.univ.filter (fun q : DQ => Q.faceOf q = F'),
        Abelianization.of (td.hStepV q)) ≤ Hsheet := by
    rw [Subgroup.closure_le]
    rintro _ ⟨F', rfl⟩
    set hF := ∏ q ∈ Finset.univ.filter (fun q : DQ => Q.faceOf q = F'),
      Abelianization.of (td.hStepV q)
    have hcube := td.faceTurn_cube_kAb hVeq4 hodd F'
    have hlen3 := (all_odd_four_props Q hVeq4 hodd).2.2 F'
    have hfix_pos : 0 < (Finset.univ.filter fun v : Q.Vertex => Q.turnVertex F' v = v).card := by
      rw [Q.card_fixed_turnVertex]; omega
    rcases Finset.card_pos.mp hfix_pos with ⟨v₀, hv₀⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₀
    have hmove_iff : ∀ v : Q.Vertex, Q.turnVertex F' v ≠ v ↔ v ≠ v₀ := by
      intro v
      constructor
      · intro hmv h; rw [h] at hmv; exact hmv hv₀
      · intro hne' hfix
        have hcard_fix : (Finset.univ.filter fun w : Q.Vertex => Q.turnVertex F' w = w).card = 1 := by
          rw [Q.card_fixed_turnVertex]; omega
        have hsub2 : ({v, v₀} : Finset Q.Vertex) ⊆
            Finset.univ.filter (fun w : Q.Vertex => Q.turnVertex F' w = w) := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hw with rfl | rfl <;> assumption
        have := Finset.card_le_card hsub2
        rw [Finset.card_pair hne', hcard_fix] at this; omega
    rcases exists_two_outside_pair hV4 v₀ v₀ with ⟨v₁, v₂, hv12, hv10, _, hv20, _⟩
    let σ : Equiv.Perm Q.Vertex := permThreeCycle v₀ v₁ v₂
    have hσP : (σ, (1 : Equiv.Perm Q.Edge)) ∈ baseJointGroup Q :=
      alternatingGroup_prod_le_baseJointGroup Q
        (Subgroup.mem_prod.mpr ⟨permThreeCycle_mem_alternatingGroup hv10.symm hv12,
          (alternatingGroup Q.Edge).one_mem⟩)
    have hdiff := td.kAb.range.mul_mem hcube
      (td.kAb.range.inv_mem (td.kAb_conj_of_mem_baseJointGroup hP hσP hcube))
    have hσinv_0 : σ⁻¹ v₀ = v₂ := by
      apply σ.injective; rw [perm_apply_inv]; exact (permThreeCycle_apply_thd v₀ v₁ v₂).symm
    have hσinv_1 : σ⁻¹ v₁ = v₀ := by
      apply σ.injective; rw [perm_apply_inv]; exact (permThreeCycle_apply_fst hv10.symm hv20.symm).symm
    have hpair : ((fun i : Q.Vertex => if i = v₁ then (hF, (1 : Multiplicative (ZMod 3)))
        else if i = v₀ then ((hF, (1 : Multiplicative (ZMod 3))) : Abelianization td.G × Multiplicative (ZMod 3))⁻¹
        else 1), 1) ∈ td.kAb.range := by
      have heq : ((fun i : Q.Vertex => if Q.turnVertex F' i ≠ i then (hF, (1 : Multiplicative (ZMod 3))) else 1),
          (fun j : Q.Edge => if Q.turnEdge F' j ≠ j then (hF, (1 : Multiplicative (ZMod 2))) else 1)) *
          ((fun i : Q.Vertex => if Q.turnVertex F' (σ⁻¹ i) ≠ σ⁻¹ i then (hF, (1 : Multiplicative (ZMod 3))) else 1),
          (fun j : Q.Edge => if Q.turnEdge F' ((1 : Equiv.Perm Q.Edge)⁻¹ j) ≠ (1 : Equiv.Perm Q.Edge)⁻¹ j
            then (hF, (1 : Multiplicative (ZMod 2))) else 1))⁻¹ =
          ((fun i : Q.Vertex => if i = v₁ then (hF, (1 : Multiplicative (ZMod 3)))
            else if i = v₀ then ((hF, (1 : Multiplicative (ZMod 3))) : Abelianization td.G × Multiplicative (ZMod 3))⁻¹
            else 1), 1) := by
        refine Prod.ext (funext fun i => ?_) (funext fun j => by simp)
        change (if Q.turnVertex F' i ≠ i then (hF, (1 : Multiplicative (ZMod 3))) else 1) *
            (if Q.turnVertex F' (σ⁻¹ i) ≠ σ⁻¹ i then (hF, (1 : Multiplicative (ZMod 3))) else 1)⁻¹ = _
        simp only [hmove_iff]
        by_cases h1 : i = v₁
        · rw [h1, hσinv_1]
          simp only [ne_eq, hv10, not_false_eq_true, not_true_eq_false, ↓reduceIte, inv_one, mul_one]
        · by_cases h0 : i = v₀
          · rw [h0, hσinv_0]
            simp only [ne_eq, hv10.symm, hv20, not_false_eq_true, not_true_eq_false, ↓reduceIte, one_mul]
          · have hne0 : σ⁻¹ i ≠ v₀ := fun h => h1 (by rw [← hσinv_1] at h; exact σ⁻¹.injective h)
            simp only [ne_eq, h1, h0, hne0, not_false_eq_true, ↓reduceIte, mul_inv_cancel]
      exact heq ▸ hdiff
    exact td.mem_pairVSubgroup_of_conj h4 hP hne hv10 (hF, 1) hpair
  rw [td.all_odd_four_face_h_generates hVeq4 hodd, top_le_iff] at hle
  have : b ∈ Hsheet := by rw [hle]; exact Subgroup.mem_top b
  exact this

private lemma kAb_pair_diff_V_tetra_sheet_zero_sum (hVeq4 : Nat.card Q.Vertex = 4)
    (hodd : ∀ F : Q.Face, Odd (Q.faceLength F)) (hP : td.basePos.range = baseJointGroup Q)
    (b : Q.Vertex → Abelianization td.G) (hb1 : ∏ i : Q.Vertex, b i = 1) :
    ((fun i : Q.Vertex => (b i, (1 : Multiplicative (ZMod 3)))), 1) ∈ td.kAb.range := by
  rcases Q.nonempty_vertex with ⟨i₀⟩
  have hprod_mem : (∏ x ∈ Finset.univ.erase i₀,
      ((fun i : Q.Vertex => if i = x then (b x, (1 : Multiplicative (ZMod 3)))
        else if i = i₀ then ((b x, (1 : Multiplicative (ZMod 3))) :
          Abelianization td.G × Multiplicative (ZMod 3))⁻¹ else 1),
       (1 : Q.Edge → Abelianization td.G × Multiplicative (ZMod 2)))) ∈ td.kAb.range :=
    Subgroup.prod_mem _ fun x hx =>
      td.kAb_pair_diff_V_tetra_sheet hVeq4 hodd hP (Finset.ne_of_mem_erase hx) (b x)
  have hprod_eq : (∏ x ∈ Finset.univ.erase i₀,
      ((fun i : Q.Vertex => if i = x then (b x, (1 : Multiplicative (ZMod 3)))
        else if i = i₀ then ((b x, (1 : Multiplicative (ZMod 3))) :
          Abelianization td.G × Multiplicative (ZMod 3))⁻¹ else 1),
       (1 : Q.Edge → Abelianization td.G × Multiplicative (ZMod 2)))) =
      ((fun i : Q.Vertex => (b i, (1 : Multiplicative (ZMod 3)))), 1) := by
    refine Prod.ext (funext fun i => ?_) (by rw [Prod.snd_prod, Finset.prod_const_one])
    rw [Prod.fst_prod, Finset.prod_apply]
    by_cases hi : i = i₀
    · rw [hi]
      have hterm : ∀ x ∈ Finset.univ.erase i₀,
          (if i₀ = x then (b x, (1 : Multiplicative (ZMod 3)))
            else if i₀ = i₀ then ((b x, (1 : Multiplicative (ZMod 3))) :
              Abelianization td.G × Multiplicative (ZMod 3))⁻¹ else 1) =
          ((b x)⁻¹, 1) := fun x hx => by
        have hne' : i₀ ≠ x := (Finset.ne_of_mem_erase hx).symm
        simp only [hne', ↓reduceIte, Prod.inv_mk, inv_one]
      rw [Finset.prod_congr rfl hterm]
      refine Prod.ext ?_ (by rw [Prod.snd_prod, Finset.prod_const_one])
      rw [Prod.fst_prod, Finset.prod_inv_distrib]
      have hmul : b i₀ * ∏ x ∈ Finset.univ.erase i₀, b x = 1 := by
        rw [Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i₀), hb1]
      exact (eq_inv_of_mul_eq_one_left hmul).symm
    · rw [Finset.prod_eq_single i]
      · simp only [↓reduceIte]
      · intro x _ hxi
        have hne' : i ≠ x := hxi.symm
        simp only [hne', hi, ↓reduceIte]
      · intro hni; exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) hni
  exact hprod_eq ▸ hprod_mem

private lemma kAb_pair_diff_V_tetra_twist (hVeq4 : Nat.card Q.Vertex = 4) (hf4 : 4 ≤ Nat.card Q.Face)
    (hodd : ∀ F : Q.Face, Odd (Q.faceLength F)) (hP : td.basePos.range = baseJointGroup Q)
    {i₁ i₂ : Q.Vertex} (hne : i₁ ≠ i₂) (z : Multiplicative (ZMod 3)) :
    ((1 : Abelianization td.G), z) ∈ td.pairVSubgroup i₁ i₂ := by
  have h4 : 4 ≤ Nat.card Q.Vertex := by omega
  have hV4 : 4 ≤ Fintype.card Q.Vertex := by rw [← Nat.card_eq_fintype_card]; exact h4
  rcases td.kernel_slotV_surj h4 hf4 hP i₁ (1, Multiplicative.ofAdd (1 : ZMod 3)) with ⟨k₀, hk₀⟩
  let v₀ := (td.kAb k₀).1
  let e₀ := (td.kAb k₀).2
  have hk₀_pair : (v₀, e₀) ∈ td.kAb.range := ⟨k₀, rfl⟩
  have hv₀_i₁ : Multiplicative.toAdd (v₀ i₁).2 = (1 : ZMod 3) := by
    change Multiplicative.toAdd (td.localV k₀.1 i₁).2 = 1
    change td.localV k₀.1 i₁ = _ at hk₀
    rw [hk₀]; simp
  have hsum₀ : ∑ i : Q.Vertex, Multiplicative.toAdd (v₀ i).2 = 0 := (td.necessity k₀.1).1
  have hnonconst : ∃ u₁ u₂ : Q.Vertex, u₁ ≠ u₂ ∧
      Multiplicative.toAdd (v₀ u₁).2 ≠ Multiplicative.toAdd (v₀ u₂).2 := by
    by_contra h
    push Not at h
    have hall : ∀ i : Q.Vertex, Multiplicative.toAdd (v₀ i).2 = (1 : ZMod 3) := by
      intro i
      by_cases hi : i = i₁
      · rw [hi, hv₀_i₁]
      · rw [h i i₁ hi, hv₀_i₁]
    simp only [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, hVeq4] at hsum₀
    exact absurd hsum₀ (by decide)
  rcases hnonconst with ⟨u₁, u₂, hu12, htu12⟩
  rcases exists_two_outside_pair hV4 u₁ u₂ with ⟨u₃, _, _, hu31, hu32, _, _⟩
  let σ₀ : Equiv.Perm Q.Vertex := permThreeCycle u₁ u₂ u₃
  have hσ₀P : (σ₀, (1 : Equiv.Perm Q.Edge)) ∈ baseJointGroup Q :=
    alternatingGroup_prod_le_baseJointGroup Q
      (Subgroup.mem_prod.mpr ⟨permThreeCycle_mem_alternatingGroup hu12 hu32.symm,
        (alternatingGroup Q.Edge).one_mem⟩)
  have hv₁_mem := td.kAb.range.mul_mem hk₀_pair
    (td.kAb.range.inv_mem (td.kAb_conj_of_mem_baseJointGroup hP hσ₀P hk₀_pair))
  let v₁ : Q.Vertex → Abelianization td.G × Multiplicative (ZMod 3) :=
    fun i => v₀ i * (v₀ (σ₀⁻¹ i))⁻¹
  have hv₁_range : (v₁, 1) ∈ td.kAb.range := by
    have heq : (v₀, e₀) * (fun i => v₀ (σ₀⁻¹ i),
        fun j => e₀ ((1 : Equiv.Perm Q.Edge)⁻¹ j))⁻¹ = (v₁, 1) :=
      Prod.ext (funext fun i => rfl) (funext fun j => by simp)
    exact heq ▸ hv₁_mem
  have hv₁_sheet_prod : ∏ i : Q.Vertex, (v₁ i).1⁻¹ = 1 := by
    rw [Finset.prod_inv_distrib, inv_eq_one]
    simp only [v₁, Prod.fst_mul, Prod.fst_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    rw [Equiv.prod_comp σ₀⁻¹ (fun i => (v₀ i).1), mul_inv_cancel]
  have hv₂_mem := td.kAb.range.mul_mem hv₁_range
    (td.kAb_pair_diff_V_tetra_sheet_zero_sum hVeq4 hodd hP (fun i => (v₁ i).1⁻¹) hv₁_sheet_prod)
  let t : Q.Vertex → ZMod 3 := fun i => Multiplicative.toAdd (v₁ i).2
  have hv₂_range : ((fun i : Q.Vertex => ((1 : Abelianization td.G), Multiplicative.ofAdd (t i))), 1) ∈
      td.kAb.range := by
    have heq : (v₁, (1 : Q.Edge → Abelianization td.G × Multiplicative (ZMod 2))) *
        ((fun i => ((v₁ i).1⁻¹, (1 : Multiplicative (ZMod 3)))), 1) =
        ((fun i => ((1 : Abelianization td.G), Multiplicative.ofAdd (t i))), 1) := by
      refine Prod.ext (funext fun i => ?_) (mul_one 1)
      refine Prod.ext (mul_inv_cancel (v₁ i).1) ?_
      simp [t]
    exact heq ▸ hv₂_mem
  have ht_sum : ∑ i : Q.Vertex, t i = 0 := by
    simp only [t, v₁, Prod.snd_mul, Prod.snd_inv, toAdd_mul, toAdd_inv,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [Equiv.sum_comp σ₀⁻¹ (fun i => Multiplicative.toAdd (v₀ i).2), add_neg_cancel]
  have ht_u₂ : t u₂ ≠ 0 := by
    have hσ₀_inv : σ₀⁻¹ u₂ = u₁ := by
      apply σ₀.injective; rw [perm_apply_inv]
      exact (permThreeCycle_apply_fst hu12 hu31.symm).symm
    simp only [t, v₁, hσ₀_inv, Prod.snd_mul, Prod.snd_inv, toAdd_mul, toAdd_inv, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr htu12.symm
  have hex_pair_nz : ∃ p q : Q.Vertex, p ≠ q ∧ t p + t q ≠ 0 := by
    by_contra h
    push Not at h
    rcases exists_two_outside_pair hV4 u₂ u₂ with ⟨x, y, hxy, hxu, _, hyu, _⟩
    have h1 := h u₂ x hxu.symm
    have h2 := h u₂ y hyu.symm
    have h3 := h x y hxy
    have h2t : (2 : ZMod 3) * t u₂ = 0 := by
      calc (2 : ZMod 3) * t u₂ = (t u₂ + t x) + (t u₂ + t y) - (t x + t y) := by ring
        _ = 0 := by rw [h1, h2, h3]; ring
    have ht0 : t u₂ = 0 := by
      have := congrArg ((2 : ZMod 3) * ·) h2t
      have h22 : (2 : ZMod 3) * 2 = 1 := by decide
      rw [← mul_assoc, h22, one_mul, mul_zero] at this
      exact this
    exact ht_u₂ ht0
  rcases hex_pair_nz with ⟨pa, pb, hpab, hs_ne⟩
  rcases exists_two_outside_pair hV4 pa pb with ⟨pc, pd, hpcd, hpca, hpcb, hpda, hpdb⟩
  have huniv4 : ∀ v : Q.Vertex, v = pa ∨ v = pb ∨ v = pc ∨ v = pd := by
    intro v
    have hcard : ({pa, pb, pc, pd} : Finset Q.Vertex).card = Fintype.card Q.Vertex := by
      rw [← Nat.card_eq_fintype_card, hVeq4,
        Finset.card_insert_of_notMem (by simp [hpab, hpca.symm, hpda.symm]),
        Finset.card_insert_of_notMem (by simp [hpcb.symm, hpdb.symm]),
        Finset.card_insert_of_notMem (by simp [hpcd]), Finset.card_singleton]
    have hmem : v ∈ ({pa, pb, pc, pd} : Finset Q.Vertex) := by
      rw [Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem
  set s : ZMod 3 := t pa + t pb
  have hcd_sum : t pc + t pd = -s := by
    have hcard : ({pa, pb, pc, pd} : Finset Q.Vertex) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [← Nat.card_eq_fintype_card, hVeq4,
        Finset.card_insert_of_notMem (by simp [hpab, hpca.symm, hpda.symm]),
        Finset.card_insert_of_notMem (by simp [hpcb.symm, hpdb.symm]),
        Finset.card_insert_of_notMem (by simp [hpcd]), Finset.card_singleton]
    rw [← hcard, Finset.sum_insert (by simp [hpab, hpca.symm, hpda.symm]),
      Finset.sum_insert (by simp [hpcb.symm, hpdb.symm]),
      Finset.sum_insert (by simp [hpcd]), Finset.sum_singleton] at ht_sum
    calc t pc + t pd = (t pa + (t pb + (t pc + t pd))) - (t pa + t pb) := by ring
      _ = -s := by rw [ht_sum]; ring
  let τ₁ : Equiv.Perm Q.Vertex := Equiv.swap pa pb * Equiv.swap pc pd
  have hτ₁P : (τ₁, (1 : Equiv.Perm Q.Edge)) ∈ baseJointGroup Q :=
    alternatingGroup_prod_le_baseJointGroup Q
      (Subgroup.mem_prod.mpr ⟨by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hpab,
          Equiv.Perm.sign_swap hpcd]; simp,
        (alternatingGroup Q.Edge).one_mem⟩)
  have hτ₁a : τ₁ pa = pb := by
    change Equiv.swap pa pb (Equiv.swap pc pd pa) = pb
    rw [Equiv.swap_apply_of_ne_of_ne hpca.symm hpda.symm, Equiv.swap_apply_left]
  have hτ₁b : τ₁ pb = pa := by
    change Equiv.swap pa pb (Equiv.swap pc pd pb) = pa
    rw [Equiv.swap_apply_of_ne_of_ne hpcb.symm hpdb.symm, Equiv.swap_apply_right]
  have hτ₁c : τ₁ pc = pd := by
    change Equiv.swap pa pb (Equiv.swap pc pd pc) = pd
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hpda hpdb]
  have hτ₁d : τ₁ pd = pc := by
    change Equiv.swap pa pb (Equiv.swap pc pd pd) = pc
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hpca hpcb]
  have hτ₁_inv : τ₁⁻¹ = τ₁ := by
    apply Equiv.Perm.ext; intro v
    apply τ₁.injective; rw [perm_apply_inv]
    rcases huniv4 v with hv | hv | hv | hv
    · rw [hv, hτ₁a, hτ₁b]
    · rw [hv, hτ₁b, hτ₁a]
    · rw [hv, hτ₁c, hτ₁d]
    · rw [hv, hτ₁d, hτ₁c]
  have hv₃_mem := td.kAb.range.mul_mem hv₂_range
    (td.kAb_conj_of_mem_baseJointGroup hP hτ₁P hv₂_range)
  let t₃ : Q.Vertex → ZMod 3 := fun i => if i = pa ∨ i = pb then s else -s
  have hv₃_range : ((fun i : Q.Vertex => ((1 : Abelianization td.G), Multiplicative.ofAdd (t₃ i))), 1) ∈
      td.kAb.range := by
    have heq : ((fun i : Q.Vertex => ((1 : Abelianization td.G), Multiplicative.ofAdd (t i))),
        (1 : Q.Edge → Abelianization td.G × Multiplicative (ZMod 2))) *
        ((fun i : Q.Vertex => ((1 : Abelianization td.G), Multiplicative.ofAdd (t (τ₁⁻¹ i)))), 1) =
        ((fun i : Q.Vertex => ((1 : Abelianization td.G), Multiplicative.ofAdd (t₃ i))), 1) := by
      refine Prod.ext (funext fun i => ?_) (mul_one 1)
      refine Prod.ext (mul_one 1) ?_
      change Multiplicative.ofAdd (t i) * Multiplicative.ofAdd (t (τ₁⁻¹ i)) = Multiplicative.ofAdd (t₃ i)
      rw [← ofAdd_add, hτ₁_inv]
      congr 1
      rcases huniv4 i with hi | hi | hi | hi
      · rw [hi, hτ₁a]; simp only [t₃, true_or, ↓reduceIte, s]
      · rw [hi, hτ₁b]; simp only [t₃, or_true, ↓reduceIte, s]; exact add_comm _ _
      · rw [hi, hτ₁c]; simp only [t₃, hpca, hpcb, or_self, ↓reduceIte]; exact hcd_sum
      · rw [hi, hτ₁d]; simp only [t₃, hpda, hpdb, or_self, ↓reduceIte]; rw [add_comm]; exact hcd_sum
    exact heq ▸ hv₃_mem
  let γ₂ : Equiv.Perm Q.Vertex := permThreeCycle pb pc pd
  have hγ₂P : (γ₂, (1 : Equiv.Perm Q.Edge)) ∈ baseJointGroup Q :=
    alternatingGroup_prod_le_baseJointGroup Q
      (Subgroup.mem_prod.mpr ⟨permThreeCycle_mem_alternatingGroup hpcb.symm hpcd,
        (alternatingGroup Q.Edge).one_mem⟩)
  have hv₄_mem := td.kAb.range.mul_mem hv₃_range
    (td.kAb.range.inv_mem (td.kAb_conj_of_mem_baseJointGroup hP hγ₂P hv₃_range))
  have hγ₂_a : γ₂⁻¹ pa = pa := by
    apply γ₂.injective; rw [perm_apply_inv]
    exact (permThreeCycle_apply_other hpab hpca.symm hpda.symm).symm
  have hγ₂_b : γ₂⁻¹ pb = pd := by
    apply γ₂.injective; rw [perm_apply_inv]; exact (permThreeCycle_apply_thd pb pc pd).symm
  have hγ₂_c : γ₂⁻¹ pc = pb := by
    apply γ₂.injective; rw [perm_apply_inv]
    exact (permThreeCycle_apply_fst hpcb.symm hpdb.symm).symm
  have hγ₂_d : γ₂⁻¹ pd = pc := by
    apply γ₂.injective; rw [perm_apply_inv]
    exact (permThreeCycle_apply_snd hpdb.symm hpcd).symm
  have h2s : s + s = -s := by
    have h3 : (3 : ZMod 3) = 0 := by decide
    calc s + s = (3 : ZMod 3) * s - s := by ring
      _ = -s := by rw [h3]; ring
  have hpair_cb : ((fun i : Q.Vertex =>
      if i = pc then ((1 : Abelianization td.G), Multiplicative.ofAdd s)
      else if i = pb then (((1 : Abelianization td.G), Multiplicative.ofAdd s) :
        Abelianization td.G × Multiplicative (ZMod 3))⁻¹
      else 1), 1) ∈ td.kAb.range := by
    have heq : ((fun i : Q.Vertex => ((1 : Abelianization td.G), Multiplicative.ofAdd (t₃ i))),
        (1 : Q.Edge → Abelianization td.G × Multiplicative (ZMod 2))) *
        ((fun i : Q.Vertex => ((1 : Abelianization td.G), Multiplicative.ofAdd (t₃ (γ₂⁻¹ i)))), 1)⁻¹ =
        ((fun i : Q.Vertex =>
          if i = pc then ((1 : Abelianization td.G), Multiplicative.ofAdd s)
          else if i = pb then (((1 : Abelianization td.G), Multiplicative.ofAdd s) :
            Abelianization td.G × Multiplicative (ZMod 3))⁻¹
          else 1), 1) := by
      refine Prod.ext (funext fun i => ?_) (by simp)
      change ((1 : Abelianization td.G), Multiplicative.ofAdd (t₃ i)) *
          ((1 : Abelianization td.G), Multiplicative.ofAdd (t₃ (γ₂⁻¹ i)))⁻¹ = _
      rcases huniv4 i with hi | hi | hi | hi
      · rw [hi]; simp only [hpca.symm, hpab, ↓reduceIte, hγ₂_a, mul_inv_cancel]
      · rw [hi]; simp only [hpcb.symm, ↓reduceIte, hγ₂_b, t₃, or_true, hpda, hpdb, or_self]
        refine Prod.ext (by simp) ?_
        change Multiplicative.ofAdd s * (Multiplicative.ofAdd (-s))⁻¹ = (Multiplicative.ofAdd s)⁻¹
        rw [← ofAdd_neg, ← ofAdd_add, neg_neg, h2s, ofAdd_neg]
      · rw [hi]; simp only [↓reduceIte, hγ₂_c, t₃, hpca, hpcb, or_self, or_true]
        refine Prod.ext (by simp) ?_
        change Multiplicative.ofAdd (-s) * (Multiplicative.ofAdd s)⁻¹ = Multiplicative.ofAdd s
        rw [← ofAdd_neg, ← ofAdd_add]
        congr 1
        calc -s + -s = -(s + s) := by ring
          _ = s := by rw [h2s, neg_neg]
      · rw [hi]; simp only [hpcd.symm, ↓reduceIte, hγ₂_d, t₃, hpda, hpdb, hpca, hpcb, or_self,
          mul_inv_cancel]
    exact heq ▸ hv₄_mem
  have hs_mem : ((1 : Abelianization td.G), Multiplicative.ofAdd s) ∈ td.pairVSubgroup i₁ i₂ :=
    td.mem_pairVSubgroup_of_conj h4 hP hne hpcb ((1 : Abelianization td.G), Multiplicative.ofAdd s) hpair_cb
  obtain ⟨u, rfl⟩ := Multiplicative.ofAdd.surjective z
  rcases zmod3_eq_zero_or_pm hs_ne u with rfl | rfl | rfl
  · exact (td.pairVSubgroup i₁ i₂).one_mem
  · exact hs_mem
  · have hi := (td.pairVSubgroup i₁ i₂).inv_mem hs_mem
    have heq : (((1 : Abelianization td.G), Multiplicative.ofAdd s) :
        Abelianization td.G × Multiplicative (ZMod 3))⁻¹ =
        ((1 : Abelianization td.G), Multiplicative.ofAdd (-s)) :=
      Prod.ext inv_one (ofAdd_neg s).symm
    exact heq ▸ hi

private lemma kAb_pair_diff_V_even4 (hVeq4 : Nat.card Q.Vertex = 4) (hf4 : 4 ≤ Nat.card Q.Face)
    (heven : ∃ F : Q.Face, Even (Q.faceLength F)) (hP : td.basePos.range = baseJointGroup Q)
    {i₁ i₂ : Q.Vertex} (hne : i₁ ≠ i₂) (a : Abelianization td.G × Multiplicative (ZMod 3)) :
    a ∈ td.pairVSubgroup i₁ i₂ := by
  have h4 : 4 ≤ Nat.card Q.Vertex := by omega
  have hV4 : 4 ≤ Fintype.card Q.Vertex := by rw [← Nat.card_eq_fintype_card]; exact h4
  have hE6 : 6 ≤ Fintype.card Q.Edge := by
    have := Q.three_mul_vertex_eq_two_mul_edge; rw [← Nat.card_eq_fintype_card]; omega
  have hnt : ¬ ((∀ F : Q.Face, Odd (Q.faceLength F)) ∧ Nat.card Q.Vertex = 4) :=
    fun h => by rcases heven with ⟨F, hF⟩; exact (Nat.not_odd_iff_even.mpr hF) (h.1 F)
  have hle : td.diffV ≤ td.pairVSubgroup i₁ i₂ := by
    rw [diffV, Subgroup.closure_le]
    rintro _ ⟨k, x, y, rfl⟩
    by_cases hxy : x = y
    · subst hxy; rw [mul_inv_cancel]; exact (td.pairVSubgroup i₁ i₂).one_mem
    · rcases exists_two_outside_pair hV4 x y with ⟨z, u, hzu, hzx, hzy, hux, huy⟩
      rcases Finset.one_lt_card.mp (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset Q.Edge).card)
        with ⟨e₁, _, e₂, _, he12⟩
      have hswapP : (Equiv.swap x y, Equiv.swap e₁ e₂) ∈ baseJointGroup Q := by
        rw [mem_baseJointGroup_of_exists_even Q heven, Equiv.Perm.sign_swap hxy,
          Equiv.Perm.sign_swap he12]
      have hk_mem : td.kAb k ∈ td.kAb.range := ⟨k, rfl⟩
      have hk1_mem := td.kAb.range.mul_mem hk_mem
        (td.kAb.range.inv_mem (td.kAb_conj_of_mem_baseJointGroup hP hswapP hk_mem))
      let v₁ := (td.kAb k * (fun i => (td.kAb k).1 ((Equiv.swap x y)⁻¹ i),
        fun j => (td.kAb k).2 ((Equiv.swap e₁ e₂)⁻¹ j))⁻¹).1
      let e₁' := (td.kAb k * (fun i => (td.kAb k).1 ((Equiv.swap x y)⁻¹ i),
        fun j => (td.kAb k).2 ((Equiv.swap e₁ e₂)⁻¹ j))⁻¹).2
      have hk1_pair : (v₁, e₁') ∈ td.kAb.range := hk1_mem
      set d0 := (td.kAb k).1 x * ((td.kAb k).1 y)⁻¹
      have hv₁_x : v₁ x = d0 := by
        change (td.kAb k).1 x * ((td.kAb k).1 ((Equiv.swap x y)⁻¹ x))⁻¹ = _
        rw [Equiv.swap_inv, Equiv.swap_apply_left]
      have hv₁_y : v₁ y = d0⁻¹ := by
        change (td.kAb k).1 y * ((td.kAb k).1 ((Equiv.swap x y)⁻¹ y))⁻¹ = _
        rw [Equiv.swap_inv, Equiv.swap_apply_right, mul_inv, inv_inv, mul_comm]
      have hv₁_other : ∀ w : Q.Vertex, w ≠ x → w ≠ y → v₁ w = 1 := by
        intro w hwx hwy
        change (td.kAb k).1 w * ((td.kAb k).1 ((Equiv.swap x y)⁻¹ w))⁻¹ = 1
        rw [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hwx hwy, mul_inv_cancel]
      let σ₂ : Equiv.Perm Q.Vertex := permThreeCycle y z u
      have hσ₂P : (σ₂, (1 : Equiv.Perm Q.Edge)) ∈ baseJointGroup Q :=
        alternatingGroup_prod_le_baseJointGroup Q
          (Subgroup.mem_prod.mpr ⟨permThreeCycle_mem_alternatingGroup hzy.symm hzu,
            (alternatingGroup Q.Edge).one_mem⟩)
      have hk2_mem := td.kAb.range.mul_mem hk1_pair
        (td.kAb.range.inv_mem (td.kAb_conj_of_mem_baseJointGroup hP hσ₂P hk1_pair))
      have hσ₂_x : σ₂⁻¹ x = x := by
        apply σ₂.injective; rw [perm_apply_inv]
        exact (permThreeCycle_apply_other hxy hzx.symm hux.symm).symm
      have hσ₂_y : σ₂⁻¹ y = u := by
        apply σ₂.injective; rw [perm_apply_inv]; exact (permThreeCycle_apply_thd y z u).symm
      have hσ₂_z : σ₂⁻¹ z = y := by
        apply σ₂.injective; rw [perm_apply_inv]; exact (permThreeCycle_apply_fst hzy.symm huy.symm).symm
      have hσ₂_u : σ₂⁻¹ u = z := by
        apply σ₂.injective; rw [perm_apply_inv]; exact (permThreeCycle_apply_snd huy.symm hzu).symm
      have huniv4 : ∀ w : Q.Vertex, w = x ∨ w = y ∨ w = z ∨ w = u := by
        intro w
        have hcard : ({x, y, z, u} : Finset Q.Vertex).card = Fintype.card Q.Vertex := by
          rw [← Nat.card_eq_fintype_card, hVeq4,
            Finset.card_insert_of_notMem (by simp [hxy, hzx.symm, hux.symm]),
            Finset.card_insert_of_notMem (by simp [hzy.symm, huy.symm]),
            Finset.card_insert_of_notMem (by simp [hzu]), Finset.card_singleton]
        have hmem : w ∈ ({x, y, z, u} : Finset Q.Vertex) := by
          rw [Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ w
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem
      have hpair_zy : ((fun i : Q.Vertex => if i = z then d0 else if i = y then d0⁻¹ else 1), 1) ∈
          td.kAb.range := by
        have heq : (v₁, e₁') * (fun i => v₁ (σ₂⁻¹ i), fun j => e₁' ((1 : Equiv.Perm Q.Edge)⁻¹ j))⁻¹ =
            ((fun i : Q.Vertex => if i = z then d0 else if i = y then d0⁻¹ else 1), 1) := by
          refine Prod.ext (funext fun i => ?_) (funext fun j => by simp)
          change v₁ i * (v₁ (σ₂⁻¹ i))⁻¹ = _
          rcases huniv4 i with hi | hi | hi | hi
          · rw [hi]; simp only [hzx.symm, hxy, ↓reduceIte, hσ₂_x, mul_inv_cancel]
          · rw [hi]; simp only [hzy.symm, ↓reduceIte, hσ₂_y, hv₁_y, hv₁_other u hux huy, inv_one, mul_one]
          · rw [hi]; simp only [↓reduceIte, hσ₂_z, hv₁_other z hzx hzy, hv₁_y, inv_inv, one_mul]
          · rw [hi]; simp only [hzu.symm, huy, ↓reduceIte, hσ₂_u, hv₁_other u hux huy, hv₁_other z hzx hzy, inv_one, mul_one]
        exact heq ▸ hk2_mem
      exact td.mem_pairVSubgroup_of_conj h4 hP hne hzy d0 hpair_zy
  rw [td.diffV_eq_top_of_not_tetra h4 hf4 hP hnt, top_le_iff] at hle
  have : a ∈ td.pairVSubgroup i₁ i₂ := by rw [hle]; exact Subgroup.mem_top a
  exact this

/-- Every pure vertex pair difference `(pairV i₁ i₂ a, 1)` lies in `td.kAb.range`. -/
theorem kAb_pair_diff_V (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q)
    (i₁ i₂ : Q.Vertex) (hne : i₁ ≠ i₂)
    (a : Abelianization td.G × Multiplicative (ZMod 3)) :
    ((fun i => if i = i₁ then a else if i = i₂ then a⁻¹ else 1), 1) ∈ td.kAb.range := by
  change a ∈ td.pairVSubgroup i₁ i₂
  by_cases h5 : 5 ≤ Nat.card Q.Vertex
  · exact td.kAb_pair_diff_V_ge5 h5 hf4 hP hne a
  · have hVeq4 : Nat.card Q.Vertex = 4 := by omega
    by_cases hodd : ∀ F : Q.Face, Odd (Q.faceLength F)
    · rcases a with ⟨b, z⟩
      have hm := (td.pairVSubgroup i₁ i₂).mul_mem
        (td.kAb_pair_diff_V_tetra_sheet hVeq4 hodd hP hne b)
        (td.kAb_pair_diff_V_tetra_twist hVeq4 hf4 hodd hP hne z)
      have heq : (b, (1 : Multiplicative (ZMod 3))) * ((1 : Abelianization td.G), z) = (b, z) :=
        Prod.ext (mul_one b) (one_mul z)
      exact heq ▸ hm
    · have heven : ∃ F : Q.Face, Even (Q.faceLength F) := by
        push Not at hodd; rcases hodd with ⟨F, hF⟩; exact ⟨F, Nat.not_odd_iff_even.mp hF⟩
      exact td.kAb_pair_diff_V_even4 hVeq4 hf4 heven hP hne a

/-- Any vertex/edge abelianized tuple with product `1` on vertices and product `1` on edges
lies in `td.kAb.range`. -/
theorem kAb_mem_range_of_prod_eq_one (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q)
    (v : Q.Vertex → Abelianization td.G × Multiplicative (ZMod 3))
    (e : Q.Edge → Abelianization td.G × Multiplicative (ZMod 2))
    (hv : ∏ i : Q.Vertex, v i = 1) (he : ∏ j : Q.Edge, e j = 1) :
    (v, e) ∈ td.kAb.range := by
  rcases Q.nonempty_vertex with ⟨i₀⟩
  rcases Q.nonempty_edge with ⟨j₀⟩
  have hv_mem : (v, (1 : Q.Edge → Abelianization td.G × Multiplicative (ZMod 2))) ∈ td.kAb.range := by
    have hprod : (∏ x ∈ Finset.univ.erase i₀,
        ((fun i : Q.Vertex => if i = x then v x else if i = i₀ then (v x)⁻¹ else 1),
         (1 : Q.Edge → Abelianization td.G × Multiplicative (ZMod 2)))) ∈ td.kAb.range :=
      Subgroup.prod_mem _ fun x hx =>
        td.kAb_pair_diff_V h4 hf4 hP x i₀ (Finset.ne_of_mem_erase hx) (v x)
    have hprod_eq : (∏ x ∈ Finset.univ.erase i₀,
        ((fun i : Q.Vertex => if i = x then v x else if i = i₀ then (v x)⁻¹ else 1),
         (1 : Q.Edge → Abelianization td.G × Multiplicative (ZMod 2)))) = (v, 1) := by
      refine Prod.ext (funext fun i => ?_) (by rw [Prod.snd_prod, Finset.prod_const_one])
      rw [Prod.fst_prod, Finset.prod_apply]
      by_cases hi : i = i₀
      · rw [hi]
        have hterm : ∀ x ∈ Finset.univ.erase i₀,
            (if i₀ = x then v x else if i₀ = i₀ then (v x)⁻¹ else 1) = (v x)⁻¹ := fun x hx => by
          have hne' : i₀ ≠ x := (Finset.ne_of_mem_erase hx).symm
          simp only [hne', ↓reduceIte]
        rw [Finset.prod_congr rfl hterm, Finset.prod_inv_distrib]
        have hmul : v i₀ * ∏ x ∈ Finset.univ.erase i₀, v x = 1 := by
          rw [Finset.mul_prod_erase Finset.univ v (Finset.mem_univ i₀), hv]
        exact (eq_inv_of_mul_eq_one_left hmul).symm
      · rw [Finset.prod_eq_single i]
        · simp only [↓reduceIte]
        · intro x _ hxi; simp only [hxi.symm, hi, ↓reduceIte]
        · intro hni; exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) hni
    exact hprod_eq ▸ hprod
  have he_mem : ((1 : Q.Vertex → Abelianization td.G × Multiplicative (ZMod 3)), e) ∈ td.kAb.range := by
    have hprod : (∏ y ∈ Finset.univ.erase j₀,
        ((1 : Q.Vertex → Abelianization td.G × Multiplicative (ZMod 3)),
         (fun j : Q.Edge => if j = y then e y else if j = j₀ then (e y)⁻¹ else 1))) ∈ td.kAb.range :=
      Subgroup.prod_mem _ fun y hy =>
        td.kAb_pair_diff_E h4 hf4 hP y j₀ (Finset.ne_of_mem_erase hy) (e y)
    have hprod_eq : (∏ y ∈ Finset.univ.erase j₀,
        ((1 : Q.Vertex → Abelianization td.G × Multiplicative (ZMod 3)),
         (fun j : Q.Edge => if j = y then e y else if j = j₀ then (e y)⁻¹ else 1))) = (1, e) := by
      refine Prod.ext (by rw [Prod.fst_prod, Finset.prod_const_one]) (funext fun j => ?_)
      rw [Prod.snd_prod, Finset.prod_apply]
      by_cases hj : j = j₀
      · rw [hj]
        have hterm : ∀ y ∈ Finset.univ.erase j₀,
            (if j₀ = y then e y else if j₀ = j₀ then (e y)⁻¹ else 1) = (e y)⁻¹ := fun y hy => by
          have hne' : j₀ ≠ y := (Finset.ne_of_mem_erase hy).symm
          simp only [hne', ↓reduceIte]
        rw [Finset.prod_congr rfl hterm, Finset.prod_inv_distrib]
        have hmul : e j₀ * ∏ y ∈ Finset.univ.erase j₀, e y = 1 := by
          rw [Finset.mul_prod_erase Finset.univ e (Finset.mem_univ j₀), he]
        exact (eq_inv_of_mul_eq_one_left hmul).symm
      · rw [Finset.prod_eq_single j]
        · simp only [↓reduceIte]
        · intro y _ hyj; simp only [hyj.symm, hj, ↓reduceIte]
        · intro hnj; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hnj
    exact hprod_eq ▸ hprod
  have hmul := td.kAb.range.mul_mem hv_mem he_mem
  have heq : (v, (1 : Q.Edge → Abelianization td.G × Multiplicative (ZMod 2))) *
      ((1 : Q.Vertex → Abelianization td.G × Multiplicative (ZMod 3)), e) = (v, e) :=
    Prod.ext (mul_one v) (one_mul e)
  exact heq ▸ hmul

/-- For a tetrahedral base, a product of the four corresponding face turns of `M`
induces a 3-cycle on `Q.Vertex` with trivial abelianized sheet sum. This supplies the
extra generator needed for the `A₄` factor. -/
private lemma all_odd_four_four_turns_prod (hVeq4 : Nat.card Q.Vertex = 4)
    (hodd : ∀ F : Q.Face, Odd (Q.faceLength F)) :
    ∃ (v₁ v₂ v₃ : Q.Vertex) (g : M.rubikGroup),
      v₁ ≠ v₂ ∧ v₂ ≠ v₃ ∧ v₁ ≠ v₃ ∧
      (td.basePos g).1 = permThreeCycle v₁ v₂ v₃ ∧ td.sheetSum g = 1 := by
  have hVcard4 : Fintype.card Q.Vertex = 4 := by rw [← Nat.card_eq_fintype_card]; exact hVeq4
  rcases Q.nonempty_vertex with ⟨v₀⟩
  set d₁ := Quotient.out v₀
  set d₂ := Q.rot d₁
  set d₃ := Q.rot d₂
  have hd₁_v : Q.vertexOf d₁ = v₀ := Quotient.out_eq v₀
  have hd₂_v : Q.vertexOf d₂ = v₀ := (Q.vertexOf_rot d₁).trans hd₁_v
  have hd₃_v : Q.vertexOf d₃ = v₀ := (Q.vertexOf_rot d₂).trans hd₂_v
  set v₁ := Q.vertexOf (Q.rev d₁)
  set v₂ := Q.vertexOf (Q.rev d₂)
  set v₃ := Q.vertexOf (Q.rev d₃)
  have h01 : v₀ ≠ v₁ := fun h => Q.vertexOf_rev_ne d₁ (h.symm.trans hd₁_v.symm)
  have h02 : v₀ ≠ v₂ := fun h => Q.vertexOf_rev_ne d₂ (h.symm.trans hd₂_v.symm)
  have h03 : v₀ ≠ v₃ := fun h => Q.vertexOf_rev_ne d₃ (h.symm.trans hd₃_v.symm)
  have h12 : v₁ ≠ v₂ := fun h => Q.rot_ne d₁
    (all_odd_four_no_parallel_edges Q hVeq4 hodd (hd₁_v.trans hd₂_v.symm) h).symm
  have h23 : v₂ ≠ v₃ := fun h => Q.rot_ne d₂
    (all_odd_four_no_parallel_edges Q hVeq4 hodd (hd₂_v.trans hd₃_v.symm) h).symm
  have h13 : v₁ ≠ v₃ := fun h => Q.rot_sq_ne d₁
    (all_odd_four_no_parallel_edges Q hVeq4 hodd (hd₁_v.trans hd₃_v.symm) h).symm
  have huniv4 : ∀ v : Q.Vertex, v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ := by
    intro v
    have hcard : ({v₀, v₁, v₂, v₃} : Finset Q.Vertex).card = Fintype.card Q.Vertex := by
      rw [hVcard4,
        Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hmem : v ∈ ({v₀, v₁, v₂, v₃} : Finset Q.Vertex) := by
      rw [Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem
  set F₁' := Q.faceOf d₁
  set F₂' := Q.faceOf d₂
  set F₃' := Q.faceOf d₃
  have hF12 : F₁' ≠ F₂' := fun h => Q.rot_ne d₁ (Q.distinct_vertex_face' (hd₁_v.trans hd₂_v.symm) h).symm
  have hF23 : F₂' ≠ F₃' := fun h => Q.rot_ne d₂ (Q.distinct_vertex_face' (hd₂_v.trans hd₃_v.symm) h).symm
  have hF13 : F₁' ≠ F₃' := fun h => Q.rot_sq_ne d₁ (Q.distinct_vertex_face' (hd₁_v.trans hd₃_v.symm) h).symm
  have hF4_card : Nat.card Q.Face = 4 := (all_odd_four_props Q hVeq4 hodd).2.1
  have hS4 : 0 < (Finset.univ \ ({F₁', F₂', F₃'} : Finset Q.Face)).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ← Nat.card_eq_fintype_card, hF4_card,
      Finset.card_insert_of_notMem (by simp [hF12, hF13]),
      Finset.card_insert_of_notMem (by simp [hF23]), Finset.card_singleton]; omega
  rcases Finset.card_pos.mp hS4 with ⟨F₄', hF₄'⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hF₄'
  have hF14 : F₁' ≠ F₄' := Ne.symm hF₄'.1
  have hF24 : F₂' ≠ F₄' := Ne.symm hF₄'.2.1
  have hF34 : F₃' ≠ F₄' := Ne.symm hF₄'.2.2
  have hfn_rev : ∀ r : DQ, Q.faceNext (Q.rev r) = Q.rot r := by
    intro r; rw [Q.faceNext_eq_rot_mul_rev]; change Q.rot (Q.rev (Q.rev r)) = _; rw [Q.rev_apply_rev]
  have htv1 : Q.turnVertex F₁' = permThreeCycle v₀ v₁ v₃ := by
    have h0 : Q.turnVertex F₁' v₀ = v₁ := by
      rw [← hd₁_v, Q.turnVertex_apply_of_faceOf rfl, Q.vertexOf_faceNext_eq_vertexOf_rev]
    have h3 : Q.turnVertex F₁' v₃ = v₀ := by
      have hf : Q.faceOf (Q.rev d₃) = F₁' := by
        rw [← Q.faceOf_faceNext' (Q.rev d₃), hfn_rev, show Q.rot d₃ = d₁ from Q.rot_apply_rot_apply_rot d₁]
      rw [Q.turnVertex_apply_of_faceOf hf, hfn_rev, show Q.rot d₃ = d₁ from Q.rot_apply_rot_apply_rot d₁, hd₁_v]
    have h2 : Q.turnVertex F₁' v₂ = v₂ := by
      have hc3 : (Q.turnVertex F₁').support.card = 3 := by
        rw [Q.card_support_turnVertex, (all_odd_four_props Q hVeq4 hodd).2.2 F₁']
      by_contra hmv
      have h1mv : Q.turnVertex F₁' v₁ ≠ v₁ := fun h => h01 ((Q.turnVertex F₁').injective (h0.trans h.symm))
      have h4s : ({v₀, v₁, v₂, v₃} : Finset Q.Vertex) ⊆ (Q.turnVertex F₁').support := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact Equiv.Perm.mem_support.mpr (by rw [h0]; exact h01.symm)
        · exact Equiv.Perm.mem_support.mpr h1mv
        · exact Equiv.Perm.mem_support.mpr hmv
        · exact Equiv.Perm.mem_support.mpr (by rw [h3]; exact h03)
      have hcard := Finset.card_le_card h4s
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton] at hcard
      omega
    have h1 : Q.turnVertex F₁' v₁ = v₃ := by
      rcases huniv4 (Q.turnVertex F₁' v₁) with h | h | h | h
      · exfalso; exact h13 ((Q.turnVertex F₁').injective (h.trans h3.symm))
      · exfalso; exact h01 ((Q.turnVertex F₁').injective (h0.trans h.symm))
      · exfalso; exact h12 ((Q.turnVertex F₁').injective (h.trans h2.symm))
      · exact h
    ext v; rcases huniv4 v with hv | hv | hv | hv
    · rw [hv, h0, permThreeCycle_apply_fst h01 h03]
    · rw [hv, h1, permThreeCycle_apply_snd h03 h13]
    · rw [hv, h2, permThreeCycle_apply_other h02.symm h12.symm h23]
    · rw [hv, h3, permThreeCycle_apply_thd]
  have htv2 : Q.turnVertex F₂' = permThreeCycle v₀ v₂ v₁ := by
    have h0 : Q.turnVertex F₂' v₀ = v₂ := by
      rw [← hd₂_v, Q.turnVertex_apply_of_faceOf rfl, Q.vertexOf_faceNext_eq_vertexOf_rev]
    have h1 : Q.turnVertex F₂' v₁ = v₀ := by
      have hf : Q.faceOf (Q.rev d₁) = F₂' := by
        rw [← Q.faceOf_faceNext' (Q.rev d₁), hfn_rev]
      rw [Q.turnVertex_apply_of_faceOf hf, hfn_rev, hd₂_v]
    have h3 : Q.turnVertex F₂' v₃ = v₃ := by
      have hc3 : (Q.turnVertex F₂').support.card = 3 := by
        rw [Q.card_support_turnVertex, (all_odd_four_props Q hVeq4 hodd).2.2 F₂']
      by_contra hmv
      have h2mv : Q.turnVertex F₂' v₂ ≠ v₂ := fun h => h02 ((Q.turnVertex F₂').injective (h0.trans h.symm))
      have h4s : ({v₀, v₁, v₂, v₃} : Finset Q.Vertex) ⊆ (Q.turnVertex F₂').support := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact Equiv.Perm.mem_support.mpr (by rw [h0]; exact h02.symm)
        · exact Equiv.Perm.mem_support.mpr (by rw [h1]; exact h01)
        · exact Equiv.Perm.mem_support.mpr h2mv
        · exact Equiv.Perm.mem_support.mpr hmv
      have hcard := Finset.card_le_card h4s
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton] at hcard
      omega
    have h2 : Q.turnVertex F₂' v₂ = v₁ := by
      rcases huniv4 (Q.turnVertex F₂' v₂) with h | h | h | h
      · exfalso; exact h12.symm ((Q.turnVertex F₂').injective (h.trans h1.symm))
      · exact h
      · exfalso; exact h02 ((Q.turnVertex F₂').injective (h0.trans h.symm))
      · exfalso; exact h23 ((Q.turnVertex F₂').injective (h.trans h3.symm))
    ext v; rcases huniv4 v with hv | hv | hv | hv
    · rw [hv, h0, permThreeCycle_apply_fst h02 h01]
    · rw [hv, h1, permThreeCycle_apply_thd]
    · rw [hv, h2, permThreeCycle_apply_snd h01 h12.symm]
    · rw [hv, h3, permThreeCycle_apply_other h03.symm h23.symm h13.symm]
  have htv3 : Q.turnVertex F₃' = permThreeCycle v₀ v₃ v₂ := by
    have h0 : Q.turnVertex F₃' v₀ = v₃ := by
      rw [← hd₃_v, Q.turnVertex_apply_of_faceOf rfl, Q.vertexOf_faceNext_eq_vertexOf_rev]
    have h2 : Q.turnVertex F₃' v₂ = v₀ := by
      have hf : Q.faceOf (Q.rev d₂) = F₃' := by
        rw [← Q.faceOf_faceNext' (Q.rev d₂), hfn_rev]
      rw [Q.turnVertex_apply_of_faceOf hf, hfn_rev, hd₃_v]
    have h1 : Q.turnVertex F₃' v₁ = v₁ := by
      have hc3 : (Q.turnVertex F₃').support.card = 3 := by
        rw [Q.card_support_turnVertex, (all_odd_four_props Q hVeq4 hodd).2.2 F₃']
      by_contra hmv
      have h3mv : Q.turnVertex F₃' v₃ ≠ v₃ := fun h => h03 ((Q.turnVertex F₃').injective (h0.trans h.symm))
      have h4s : ({v₀, v₁, v₂, v₃} : Finset Q.Vertex) ⊆ (Q.turnVertex F₃').support := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact Equiv.Perm.mem_support.mpr (by rw [h0]; exact h03.symm)
        · exact Equiv.Perm.mem_support.mpr hmv
        · exact Equiv.Perm.mem_support.mpr (by rw [h2]; exact h02)
        · exact Equiv.Perm.mem_support.mpr h3mv
      have hcard := Finset.card_le_card h4s
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton] at hcard
      omega
    have h3 : Q.turnVertex F₃' v₃ = v₂ := by
      rcases huniv4 (Q.turnVertex F₃' v₃) with h | h | h | h
      · exfalso; exact h23.symm ((Q.turnVertex F₃').injective (h.trans h2.symm))
      · exfalso; exact h13.symm ((Q.turnVertex F₃').injective (h.trans h1.symm))
      · exact h
      · exfalso; exact h03 ((Q.turnVertex F₃').injective (h0.trans h.symm))
    ext v; rcases huniv4 v with hv | hv | hv | hv
    · rw [hv, h0, permThreeCycle_apply_fst h03 h02]
    · rw [hv, h1, permThreeCycle_apply_other h01.symm h13 h12]
    · rw [hv, h2, permThreeCycle_apply_thd]
    · rw [hv, h3, permThreeCycle_apply_snd h02 h23.symm]
  have htv4 : Q.turnVertex F₄' = permThreeCycle v₁ v₂ v₃ := by
    have h0 : Q.turnVertex F₄' v₀ = v₀ := by
      rw [← hd₁_v]
      exact Q.turnVertex_apply_of_not_on_face hF14
        (by rw [Q.rot_symm_eq_sq]; exact hF34) hF24
    have hrev_d1fn : Q.faceOf (Q.rev (Q.faceNext d₁)) = F₄' := by
      set r := Q.rev (Q.faceNext d₁)
      have hrv_r : Q.vertexOf r = v₃ := by
        have h1 : Q.vertexOf (Q.faceNext d₁) = v₁ := Q.vertexOf_faceNext_eq_vertexOf_rev d₁
        have h2 : Q.turnVertex F₁' v₁ = v₃ := by rw [htv1, permThreeCycle_apply_snd h03 h13]
        have h3 : Q.turnVertex F₁' (Q.vertexOf (Q.faceNext d₁)) = Q.vertexOf (Q.faceNext (Q.faceNext d₁)) :=
          Q.turnVertex_apply_of_faceOf (Q.faceOf_faceNext' d₁)
        rw [h1, h2, Q.vertexOf_faceNext_eq_vertexOf_rev] at h3
        exact h3.symm
      have hrv_rr : Q.vertexOf (Q.rev r) = v₁ := by
        dsimp only [r]; rw [Q.rev_apply_rev, Q.vertexOf_faceNext_eq_vertexOf_rev]
      have hnot1 : Q.faceOf r ≠ F₁' := by
        dsimp only [r]; intro h
        exact Q.distinct_edge_face' (Q.faceNext d₁) (h.trans (Q.faceOf_faceNext' d₁).symm)
      have hnot2 : Q.faceOf r ≠ F₂' := by
        intro h
        have hmv := Q.turnVertex_apply_of_faceOf h
        rw [hrv_r, Q.vertexOf_faceNext_eq_vertexOf_rev, hrv_rr, htv2,
          permThreeCycle_apply_other h03.symm h23.symm h13.symm] at hmv
        exact h13 hmv.symm
      have hnot3 : Q.faceOf r ≠ F₃' := by
        intro h
        have hmv := Q.turnVertex_apply_of_faceOf h
        rw [hrv_r, Q.vertexOf_faceNext_eq_vertexOf_rev, hrv_rr, htv3,
          permThreeCycle_apply_snd h02 h23.symm] at hmv
        exact h12 hmv.symm
      have hcard : ({F₁', F₂', F₃', F₄'} : Finset Q.Face).card = Fintype.card Q.Face := by
        rw [← Nat.card_eq_fintype_card, hF4_card,
          Finset.card_insert_of_notMem (by simp [hF12, hF13, hF14]),
          Finset.card_insert_of_notMem (by simp [hF23, hF24]),
          Finset.card_insert_of_notMem (by simp [hF34]), Finset.card_singleton]
      have hmem : Q.faceOf r ∈ ({F₁', F₂', F₃', F₄'} : Finset Q.Face) := by
        rw [Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h
      · exact absurd h hnot1
      · exact absurd h hnot2
      · exact absurd h hnot3
      · exact h
    have h3 : Q.turnVertex F₄' v₃ = v₁ := by
      have hrv_r : Q.vertexOf (Q.rev (Q.faceNext d₁)) = v₃ := by
        have h1 : Q.vertexOf (Q.faceNext d₁) = v₁ := Q.vertexOf_faceNext_eq_vertexOf_rev d₁
        have h2 : Q.turnVertex F₁' v₁ = v₃ := by rw [htv1, permThreeCycle_apply_snd h03 h13]
        have h3 : Q.turnVertex F₁' (Q.vertexOf (Q.faceNext d₁)) = Q.vertexOf (Q.faceNext (Q.faceNext d₁)) :=
          Q.turnVertex_apply_of_faceOf (Q.faceOf_faceNext' d₁)
        rw [h1, h2, Q.vertexOf_faceNext_eq_vertexOf_rev] at h3
        exact h3.symm
      rw [← hrv_r, Q.turnVertex_apply_of_faceOf hrev_d1fn,
        Q.vertexOf_faceNext_eq_vertexOf_rev, Q.rev_apply_rev, Q.vertexOf_faceNext_eq_vertexOf_rev]
    have h1 : Q.turnVertex F₄' v₁ = v₂ := by
      have hc3 : (Q.turnVertex F₄').support.card = 3 := by
        rw [Q.card_support_turnVertex, (all_odd_four_props Q hVeq4 hodd).2.2 F₄']
      have h1ne : Q.turnVertex F₄' v₁ ≠ v₁ := by
        intro hfix
        have hsub : (Q.turnVertex F₄').support ⊆ {v₂, v₃} := by
          intro v hv
          rcases huniv4 v with rfl | rfl | rfl | rfl
          · exact absurd h0 (Equiv.Perm.mem_support.mp hv)
          · exact absurd hfix (Equiv.Perm.mem_support.mp hv)
          · simp
          · simp
        have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
      rcases huniv4 (Q.turnVertex F₄' v₁) with h | h | h | h
      · exfalso; exact h01.symm ((Q.turnVertex F₄').injective (h.trans h0.symm))
      · exact absurd h h1ne
      · exact h
      · exfalso
        have h2fix : Q.turnVertex F₄' v₂ = v₂ := by
          rcases huniv4 (Q.turnVertex F₄' v₂) with h' | h' | h' | h'
          · exfalso; exact h02.symm ((Q.turnVertex F₄').injective (h'.trans h0.symm))
          · exfalso; exact h23 ((Q.turnVertex F₄').injective (h'.trans h3.symm))
          · exact h'
          · exfalso; exact h12.symm ((Q.turnVertex F₄').injective (h'.trans h.symm))
        have hsub : (Q.turnVertex F₄').support ⊆ {v₁, v₃} := by
          intro v hv
          rcases huniv4 v with rfl | rfl | rfl | rfl
          · exact absurd h0 (Equiv.Perm.mem_support.mp hv)
          · simp
          · exact absurd h2fix (Equiv.Perm.mem_support.mp hv)
          · simp
        have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
    have h2 : Q.turnVertex F₄' v₂ = v₃ := by
      rcases huniv4 (Q.turnVertex F₄' v₂) with h | h | h | h
      · exfalso; exact h02.symm ((Q.turnVertex F₄').injective (h.trans h0.symm))
      · exfalso; exact h23 ((Q.turnVertex F₄').injective (h.trans h3.symm))
      · exfalso; exact h12.symm ((Q.turnVertex F₄').injective (h.trans h1.symm))
      · exact h
    ext v; rcases huniv4 v with hv | hv | hv | hv
    · rw [hv, h0, permThreeCycle_apply_other h01 h02 h03]
    · rw [hv, h1, permThreeCycle_apply_fst h12 h13]
    · rw [hv, h2, permThreeCycle_apply_snd h13 h23]
    · rw [hv, h3, permThreeCycle_apply_thd]
  let g₁ := td.faceTurnGen (td.hcov.faceEquiv.symm F₁')
  let g₂ := td.faceTurnGen (td.hcov.faceEquiv.symm F₂')
  let g₃ := td.faceTurnGen (td.hcov.faceEquiv.symm F₃')
  let g₄ := td.faceTurnGen (td.hcov.faceEquiv.symm F₄')
  let g_all := g₁ * g₂ * g₃ * g₄
  have hpos_all1 : (td.basePos g_all).1 = permThreeCycle v₁ v₂ v₃ := by
    simp only [g_all, g₁, g₂, g₃, g₄, map_mul, td.basePos_faceTurn, Equiv.apply_symm_apply]
    change Q.turnVertex F₁' * Q.turnVertex F₂' * Q.turnVertex F₃' * Q.turnVertex F₄' = _
    rw [htv1, htv2, htv3, htv4]
    ext v
    simp only [Equiv.Perm.mul_apply]
    rcases huniv4 v with hv | hv | hv | hv
    · rw [hv, permThreeCycle_apply_other h01 h02 h03, permThreeCycle_apply_fst h03 h02,
        permThreeCycle_apply_other h03.symm h23.symm h13.symm, permThreeCycle_apply_thd]
    · rw [hv, permThreeCycle_apply_fst h12 h13, permThreeCycle_apply_thd,
        permThreeCycle_apply_fst h02 h01, permThreeCycle_apply_other h02.symm h12.symm h23]
    · rw [hv, permThreeCycle_apply_snd h13 h23, permThreeCycle_apply_snd h02 h23.symm,
        permThreeCycle_apply_snd h01 h12.symm, permThreeCycle_apply_snd h03 h13]
    · rw [hv, permThreeCycle_apply_thd, permThreeCycle_apply_other h01.symm h13 h12,
        permThreeCycle_apply_thd, permThreeCycle_apply_fst h01 h03]
  have hsheet_all : td.sheetSum g_all = 1 := by
    simp only [g_all, g₁, g₂, g₃, g₄, map_mul]
    have hsf : ∀ F' : Q.Face, td.sheetSum (td.faceTurnGen (td.hcov.faceEquiv.symm F')) =
        ∏ q ∈ Finset.univ.filter (fun q : DQ => Q.faceOf q = F'),
          Abelianization.of (td.hStepV q) := fun F' => by
      change (∏ i : Q.Vertex, Abelianization.of (td.localV _ i).1) = _
      rw [td.faceTurn_sheetSum, Equiv.apply_symm_apply]
    rw [hsf F₁', hsf F₂', hsf F₃', hsf F₄']
    have hcard : ({F₁', F₂', F₃', F₄'} : Finset Q.Face) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [← Nat.card_eq_fintype_card, hF4_card,
        Finset.card_insert_of_notMem (by simp [hF12, hF13, hF14]),
        Finset.card_insert_of_notMem (by simp [hF23, hF24]),
        Finset.card_insert_of_notMem (by simp [hF34]), Finset.card_singleton]
    have hprod_all : (∏ q ∈ Finset.univ.filter (fun q : DQ => Q.faceOf q = F₁'),
          Abelianization.of (td.hStepV q)) *
        (∏ q ∈ Finset.univ.filter (fun q : DQ => Q.faceOf q = F₂'),
          Abelianization.of (td.hStepV q)) *
        (∏ q ∈ Finset.univ.filter (fun q : DQ => Q.faceOf q = F₃'),
          Abelianization.of (td.hStepV q)) *
        (∏ q ∈ Finset.univ.filter (fun q : DQ => Q.faceOf q = F₄'),
          Abelianization.of (td.hStepV q)) =
        ∏ q : DQ, Abelianization.of (td.hStepV q) := by
      have hpart := (Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset DQ))
        (t := (Finset.univ : Finset Q.Face)) (g := Q.faceOf)
        (f := fun q : DQ => Abelianization.of (td.hStepV q))
        (fun _ _ => Finset.mem_univ _)).symm
      rw [hpart, ← hcard, Finset.prod_insert (by simp [hF12, hF13, hF14]),
        Finset.prod_insert (by simp [hF23, hF24]),
        Finset.prod_insert (by simp [hF34]), Finset.prod_singleton]
      ac_rfl
    rw [hprod_all]
    have hterm : ∀ q : DQ, Abelianization.of (td.hStepV q) =
        (Abelianization.of (⟨td.hEdge (Q.rev q), Subgroup.subset_closure ⟨_, rfl⟩⟩ : td.G))⁻¹ *
        Abelianization.of (⟨td.hEdge q, Subgroup.subset_closure ⟨_, rfl⟩⟩ : td.G) := by
      intro q
      rw [← map_inv, ← map_mul]; rfl
    rw [Finset.prod_congr rfl (fun q _ => hterm q), Finset.prod_mul_distrib,
      Finset.prod_inv_distrib,
      Equiv.prod_comp Q.rev (fun q => Abelianization.of (⟨td.hEdge q, Subgroup.subset_closure ⟨_, rfl⟩⟩ : td.G)),
      inv_mul_cancel]
  exact ⟨v₁, v₂, v₃, g_all, h12, h23, h13, hpos_all1, hsheet_all⟩

/-- Every even base permutation pair `(σ, τ) ∈ A_V × A_E` lifts to an element of `M.rubikGroup`
with trivial total abelianized sheet sum (`sheetSum g = 1`). -/
theorem exists_lift_even_sheetSum_one (h4 : 4 ≤ Nat.card Q.Vertex)
    (hP : td.basePos.range = baseJointGroup Q)
    {p : Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge}
    (hp : p ∈ (alternatingGroup Q.Vertex).prod (alternatingGroup Q.Edge)) :
    ∃ g : M.rubikGroup, td.basePos g = p ∧ td.sheetSum g = 1 := by
  let H : Subgroup (Equiv.Perm Q.Vertex × Equiv.Perm Q.Edge) :=
    { carrier := { q | ∃ g : M.rubikGroup, td.basePos g = q ∧ td.sheetSum g = 1 }
      one_mem' := ⟨1, map_one td.basePos, map_one td.sheetSum⟩
      mul_mem' := by
        rintro _ _ ⟨g₁, rfl, h1⟩ ⟨g₂, rfl, h2⟩
        exact ⟨g₁ * g₂, map_mul td.basePos g₁ g₂, by rw [map_mul, h1, h2, mul_one]⟩
      inv_mem' := by
        rintro _ ⟨g, rfl, h1⟩
        exact ⟨g⁻¹, map_inv td.basePos g, by rw [map_inv, h1, inv_one]⟩ }
  have hHcomm : ∀ q₁ ∈ baseJointGroup Q, ∀ q₂ ∈ baseJointGroup Q,
      q₁ * q₂ * q₁⁻¹ * q₂⁻¹ ∈ H := by
    intro q₁ hq₁ q₂ hq₂
    rcases (hP.symm ▸ hq₁ : q₁ ∈ td.basePos.range) with ⟨g₁, rfl⟩
    rcases (hP.symm ▸ hq₂ : q₂ ∈ td.basePos.range) with ⟨g₂, rfl⟩
    refine ⟨g₁ * g₂ * g₁⁻¹ * g₂⁻¹, by simp [map_mul, map_inv], ?_⟩
    simp only [map_mul, map_inv]
    rw [mul_assoc (td.sheetSum g₁), mul_comm (td.sheetSum g₂), ← mul_assoc (td.sheetSum g₁),
      mul_inv_cancel, one_mul, mul_inv_cancel]
  have hHnorm : ∀ q ∈ baseJointGroup Q, ∀ n ∈ H, q * n * q⁻¹ ∈ H := by
    intro q hq n hn
    rcases (hP.symm ▸ hq : q ∈ td.basePos.range) with ⟨g, rfl⟩
    rcases hn with ⟨k, rfl, hk⟩
    exact ⟨g * k * g⁻¹, by simp [map_mul, map_inv], by simp [map_mul, map_inv, hk]⟩
  have hE6 : 6 ≤ Fintype.card Q.Edge := by
    have := Q.three_mul_vertex_eq_two_mul_edge; rw [← Nat.card_eq_fintype_card]; omega
  -- Second factor `{1} × A_E ≤ H` always (since `|E| ≥ 6 ≥ 5`, `A_E` is perfect)
  have hE_le : ∀ τ ∈ alternatingGroup Q.Edge, ((1 : Equiv.Perm Q.Vertex), τ) ∈ H := by
    let HE : Subgroup (alternatingGroup Q.Edge) :=
      { carrier := { b | ((1 : Equiv.Perm Q.Vertex), b.1) ∈ H }
        one_mem' := H.one_mem
        mul_mem' := fun ha hb => by simpa using H.mul_mem ha hb
        inv_mem' := fun ha => by simpa using H.inv_mem ha }
    have hcomm_le : commutator (alternatingGroup Q.Edge) ≤ HE := by
      rw [commutator, Subgroup.commutator_le]
      intro a _ b _
      change ((1 : Equiv.Perm Q.Vertex), a.1 * b.1 * a.1⁻¹ * b.1⁻¹) ∈ H
      have haP : ((1 : Equiv.Perm Q.Vertex), a.1) ∈ baseJointGroup Q :=
        alternatingGroup_prod_le_baseJointGroup Q
          (Subgroup.mem_prod.mpr ⟨(alternatingGroup Q.Vertex).one_mem, a.2⟩)
      have hbP : ((1 : Equiv.Perm Q.Vertex), b.1) ∈ baseJointGroup Q :=
        alternatingGroup_prod_le_baseJointGroup Q
          (Subgroup.mem_prod.mpr ⟨(alternatingGroup Q.Vertex).one_mem, b.2⟩)
      simpa using hHcomm (1, a.1) haP (1, b.1) hbP
    rw [commutator_alternatingGroup_eq_top (by omega), top_le_iff] at hcomm_le
    intro τ hτ
    have hmem : (⟨τ, hτ⟩ : alternatingGroup Q.Edge) ∈ HE := by rw [hcomm_le]; exact Subgroup.mem_top _
    exact hmem
  -- First factor `A_V × {1} ≤ H`
  have hV_le : ∀ σ ∈ alternatingGroup Q.Vertex, (σ, (1 : Equiv.Perm Q.Edge)) ∈ H := by
    let HV : Subgroup (Equiv.Perm Q.Vertex) :=
      { carrier := { a | (a, (1 : Equiv.Perm Q.Edge)) ∈ H }
        one_mem' := H.one_mem
        mul_mem' := fun ha hb => by simpa using H.mul_mem ha hb
        inv_mem' := fun ha => by simpa using H.inv_mem ha }
    have hHVnorm : ∀ g ∈ alternatingGroup Q.Vertex, ∀ n ∈ HV, g * n * g⁻¹ ∈ HV := by
      intro g hg n hn
      have hgP : (g, (1 : Equiv.Perm Q.Edge)) ∈ baseJointGroup Q :=
        alternatingGroup_prod_le_baseJointGroup Q
          (Subgroup.mem_prod.mpr ⟨hg, (alternatingGroup Q.Edge).one_mem⟩)
      change (g * n * g⁻¹, (1 : Equiv.Perm Q.Edge)) ∈ H
      simpa using hHnorm (g, 1) hgP (n, 1) hn
    by_cases h5 : 5 ≤ Nat.card Q.Vertex
    · have hV5 : 5 ≤ Fintype.card Q.Vertex := by rw [← Nat.card_eq_fintype_card]; exact h5
      let HVA : Subgroup (alternatingGroup Q.Vertex) :=
        { carrier := { a | a.1 ∈ HV }
          one_mem' := HV.one_mem
          mul_mem' := fun ha hb => HV.mul_mem ha hb
          inv_mem' := fun ha => HV.inv_mem ha }
      have hcomm_le : commutator (alternatingGroup Q.Vertex) ≤ HVA := by
        rw [commutator, Subgroup.commutator_le]
        intro a _ b _
        change (a.1 * b.1 * a.1⁻¹ * b.1⁻¹, (1 : Equiv.Perm Q.Edge)) ∈ H
        have haP : (a.1, (1 : Equiv.Perm Q.Edge)) ∈ baseJointGroup Q :=
          alternatingGroup_prod_le_baseJointGroup Q
            (Subgroup.mem_prod.mpr ⟨a.2, (alternatingGroup Q.Edge).one_mem⟩)
        have hbP : (b.1, (1 : Equiv.Perm Q.Edge)) ∈ baseJointGroup Q :=
          alternatingGroup_prod_le_baseJointGroup Q
            (Subgroup.mem_prod.mpr ⟨b.2, (alternatingGroup Q.Edge).one_mem⟩)
        simpa using hHcomm (a.1, 1) haP (b.1, 1) hbP
      rw [commutator_alternatingGroup_eq_top hV5, top_le_iff] at hcomm_le
      intro σ hσ
      have hmem : (⟨σ, hσ⟩ : alternatingGroup Q.Vertex) ∈ HVA := by rw [hcomm_le]; exact Subgroup.mem_top _
      exact hmem
    · have hVeq4 : Nat.card Q.Vertex = 4 := by omega
      have hVcard4 : Fintype.card Q.Vertex = 4 := by rw [← Nat.card_eq_fintype_card]; exact hVeq4
      by_cases hodd : ∀ F : Q.Face, Odd (Q.faceLength F)
      · rcases td.all_odd_four_four_turns_prod hVeq4 hodd with
          ⟨v₁, v₂, v₃, g_all, h12, h23, h13, hpos_all1, hsheet_all⟩
        have hall_H : td.basePos g_all ∈ H := ⟨g_all, rfl, hsheet_all⟩
        have hτ2A : (td.basePos g_all).2 ∈ alternatingGroup Q.Edge := by
          have hmemP : td.basePos g_all ∈ baseJointGroup Q := hP ▸ ⟨g_all, rfl⟩
          exact ((mem_baseJointGroup_of_all_odd Q hodd _).mp hmemP).2
        have hcyc_H : permThreeCycle v₁ v₂ v₃ ∈ HV := by
          have hm := H.mul_mem hall_H (hE_le (td.basePos g_all).2⁻¹ ((alternatingGroup Q.Edge).inv_mem hτ2A))
          have heq : td.basePos g_all * (1, (td.basePos g_all).2⁻¹) = (permThreeCycle v₁ v₂ v₃, 1) := by
            refine Prod.ext (by simp [hpos_all1]) (by simp)
          rwa [heq] at hm
        exact alternatingGroup_le_of_normal_threeCycle hHVnorm h12 h23 h13 hcyc_H
      · -- `n = 4` with even face: commute an odd pair with `A_4` to get a 3-cycle!
        have heven : ∃ F : Q.Face, Even (Q.faceLength F) := by
          push Not at hodd; rcases hodd with ⟨F, hF⟩; exact ⟨F, Nat.not_odd_iff_even.mp hF⟩
        rcases Finset.one_lt_card.mp (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset Q.Edge).card)
          with ⟨ea, _, eb, _, heab⟩
        rcases Finset.one_lt_card.mp (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset Q.Vertex).card)
          with ⟨va, _, vb, _, hvab⟩
        let σ₀ : Equiv.Perm Q.Vertex := Equiv.swap va vb
        let τ₀ : Equiv.Perm Q.Edge := Equiv.swap ea eb
        have hodd_sign : Equiv.Perm.sign σ₀ = -1 := Equiv.Perm.sign_swap hvab
        have hp₀ : (σ₀, τ₀) ∈ baseJointGroup Q := by
          rw [mem_baseJointGroup_of_exists_even Q heven, hodd_sign, Equiv.Perm.sign_swap heab]
        rcases exists_commutator_threeCycle_card4 hVcard4 hodd_sign with
          ⟨c, x, y, z, hcA, hxy, hyz, hxz, hceq⟩
        have hcP : (c, (1 : Equiv.Perm Q.Edge)) ∈ baseJointGroup Q :=
          alternatingGroup_prod_le_baseJointGroup Q
            (Subgroup.mem_prod.mpr ⟨hcA, (alternatingGroup Q.Edge).one_mem⟩)
        have hcomm := hHcomm (σ₀, τ₀) hp₀ (c, 1) hcP
        have heq : (σ₀, τ₀) * (c, (1 : Equiv.Perm Q.Edge)) * (σ₀, τ₀)⁻¹ * (c, 1)⁻¹ =
            (permThreeCycle x y z, 1) := by
          refine Prod.ext (by simpa [mul_assoc] using hceq) (by simp)
        rw [heq] at hcomm
        exact alternatingGroup_le_of_normal_threeCycle hHVnorm hxy hyz hxz hcomm
  rw [Subgroup.mem_prod] at hp
  have hm := H.mul_mem (hV_le p.1 hp.1) (hE_le p.2 hp.2)
  have heq : (p.1, (1 : Equiv.Perm Q.Edge)) * ((1 : Equiv.Perm Q.Vertex), p.2) = p :=
    Prod.ext (mul_one p.1) (one_mul p.2)
  rwa [heq] at hm

/-- Exact characterization of the abelianized kernel image `td.kAb.range`:
a tuple `(v, e)` lies in `td.kAb.range` iff its twist sum vanishes, its flip sum vanishes,
its vertex and edge sheet sums agree, and `(sheetSum, 1) ∈ faceClassParitySubgroup Q td.hEdge`. -/
theorem kAb_range_iff (h4 : 4 ≤ Nat.card Q.Vertex) (hf4 : 4 ≤ Nat.card Q.Face)
    (hP : td.basePos.range = baseJointGroup Q)
    (v : Q.Vertex → Abelianization td.G × Multiplicative (ZMod 3))
    (e : Q.Edge → Abelianization td.G × Multiplicative (ZMod 2)) :
    (v, e) ∈ td.kAb.range ↔
      (∏ i : Q.Vertex, (v i).2 = 1) ∧
      (∏ j : Q.Edge, (e j).2 = 1) ∧
      (∏ i : Q.Vertex, (v i).1 = ∏ j : Q.Edge, (e j).1) ∧
      ((∏ i : Q.Vertex, (v i).1), (1 : Multiplicative (ZMod 2))) ∈
        faceClassParitySubgroup Q td.hEdge := by
  constructor
  · rintro ⟨k, hk⟩
    have hv_eq : ∀ i, v i = (Abelianization.of (td.localV k.1 i).1, (td.localV k.1 i).2) := fun i =>
      (congrFun (congrArg Prod.fst hk) i).symm
    have he_eq : ∀ j, e j = (Abelianization.of (td.localE k.1 j).1, (td.localE k.1 j).2) := fun j =>
      (congrFun (congrArg Prod.snd hk) j).symm
    have hnec := td.necessity k.1
    have hk1 : (td.basePos k.1).1 = 1 := congrArg Prod.fst k.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Multiplicative.toAdd.injective
      simp only [hv_eq, toAdd_prod, toAdd_one]
      exact hnec.1
    · apply Multiplicative.toAdd.injective
      simp only [he_eq, toAdd_prod, toAdd_one]
      exact hnec.2.1
    · simp only [hv_eq, he_eq]
      exact hnec.2.2.2.1
    · simp only [hv_eq]
      have hsg : signMod2 (td.basePos k.1).1 = 1 := by rw [hk1]; simp [signMod2]
      rw [← hsg]
      exact hnec.2.2.2.2
  · rintro ⟨hv2, he2, hsh_eq, hface⟩
    set s := ∏ i : Q.Vertex, (v i).1
    have hs_range : (s, (1 : Multiplicative (ZMod 2))) ∈ td.sheetParityHom.range := by
      rw [td.sheetParityHom_range]; exact hface
    rcases hs_range with ⟨g₀, hg₀⟩
    have hg₀_sh : td.sheetSum g₀ = s := congrArg Prod.fst hg₀
    have hg₀_par : signMod2 (td.basePos g₀).1 = 1 := congrArg Prod.snd hg₀
    have hg₀_sg1 : Equiv.Perm.sign (td.basePos g₀).1 = 1 := by
      unfold signMod2 at hg₀_par
      rcases Int.units_eq_one_or (Equiv.Perm.sign (td.basePos g₀).1) with h | h
      · exact h
      · rw [h] at hg₀_par
        simp only [show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte] at hg₀_par
        have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by
          intro h1
          have := congrArg Multiplicative.toAdd h1
          simp only [toAdd_ofAdd, toAdd_one] at this
          exact absurd this (by decide)
        exact absurd hg₀_par hne
    have hg₀_sg2 : Equiv.Perm.sign (td.basePos g₀).2 = 1 :=
      (td.necessity g₀).2.2.1.symm.trans hg₀_sg1
    have hinv_even : (td.basePos g₀)⁻¹ ∈ (alternatingGroup Q.Vertex).prod (alternatingGroup Q.Edge) := by
      rw [Subgroup.mem_prod]
      exact ⟨(alternatingGroup Q.Vertex).inv_mem (Equiv.Perm.mem_alternatingGroup.mpr hg₀_sg1),
        (alternatingGroup Q.Edge).inv_mem (Equiv.Perm.mem_alternatingGroup.mpr hg₀_sg2)⟩
    rcases td.exists_lift_even_sheetSum_one h4 hP hinv_even with ⟨g₁, hg₁pos, hg₁sh⟩
    have hk₀K : g₁ * g₀ ∈ td.K := by
      change td.basePos (g₁ * g₀) = 1
      rw [map_mul, hg₁pos, inv_mul_cancel]
    let k₀ : td.K := ⟨g₁ * g₀, hk₀K⟩
    have hk₀_sh : td.sheetSum k₀.1 = s := by
      change td.sheetSum (g₁ * g₀) = s
      rw [map_mul, hg₁sh, hg₀_sh, one_mul]
    set v' : Q.Vertex → Abelianization td.G × Multiplicative (ZMod 3) := fun i => v i * ((td.kAb k₀).1 i)⁻¹
    set e' : Q.Edge → Abelianization td.G × Multiplicative (ZMod 2) := fun j => e j * ((td.kAb k₀).2 j)⁻¹
    have hv'1 : ∏ i : Q.Vertex, v' i = 1 := by
      refine Prod.ext ?_ ?_
      · simp only [v', Prod.fst_prod, Prod.fst_mul, Prod.fst_inv, Finset.prod_mul_distrib,
          Finset.prod_inv_distrib]
        change s * (td.sheetSum k₀.1)⁻¹ = 1
        rw [hk₀_sh, mul_inv_cancel]
      · simp only [v', Prod.snd_prod, Prod.snd_mul, Prod.snd_inv, Finset.prod_mul_distrib,
          Finset.prod_inv_distrib]
        have hk₀_tw : ∏ i : Q.Vertex, ((td.kAb k₀).1 i).2 = 1 := by
          apply Multiplicative.toAdd.injective
          simp only [toAdd_prod, toAdd_one]
          exact (td.necessity k₀.1).1
        rw [hv2, hk₀_tw, inv_one, mul_one]; rfl
    have he'1 : ∏ j : Q.Edge, e' j = 1 := by
      refine Prod.ext ?_ ?_
      · simp only [e', Prod.fst_prod, Prod.fst_mul, Prod.fst_inv, Finset.prod_mul_distrib,
          Finset.prod_inv_distrib]
        have hk₀_esh : ∏ j : Q.Edge, ((td.kAb k₀).2 j).1 = s := by
          rw [← hk₀_sh]
          exact (td.necessity k₀.1).2.2.2.1.symm
        rw [← hsh_eq, hk₀_esh, mul_inv_cancel]; rfl
      · simp only [e', Prod.snd_prod, Prod.snd_mul, Prod.snd_inv, Finset.prod_mul_distrib,
          Finset.prod_inv_distrib]
        have hk₀_fl : ∏ j : Q.Edge, ((td.kAb k₀).2 j).2 = 1 := by
          apply Multiplicative.toAdd.injective
          simp only [toAdd_prod, toAdd_one]
          exact (td.necessity k₀.1).2.1
        rw [he2, hk₀_fl, inv_one, mul_one]; rfl
    have hmem' := td.kAb_mem_range_of_prod_eq_one h4 hf4 hP v' e' hv'1 he'1
    have hmul := td.kAb.range.mul_mem hmem' ⟨k₀, rfl⟩
    have heq : (v', e') * td.kAb k₀ = (v, e) := by
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · change v i * ((td.kAb k₀).1 i)⁻¹ * (td.kAb k₀).1 i = v i
        rw [inv_mul_cancel_right]
      · change e j * ((td.kAb k₀).2 j)⁻¹ * (td.kAb k₀).2 j = e j
        rw [inv_mul_cancel_right]
    rwa [heq] at hmul

end CoveringTransportData

end RubikCubicMaps
