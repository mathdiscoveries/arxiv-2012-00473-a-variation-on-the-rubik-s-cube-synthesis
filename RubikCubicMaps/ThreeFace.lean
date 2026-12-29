/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RubikCubicMaps.ThreeFaceModel

/-! # Three-Face Oriented Cubic Maps: Sufficiency, Kernels, and Theorem B (§§7–8) -/

@[expose] public section

namespace RubikCubicMaps

open Classical

/-! ## Elementary Group-Theory Helpers -/

lemma isFullCycle_pow_card {k : ℕ} (hk : 0 < k) {g : Equiv.Perm (Fin k)} (hg : IsFullCycle g) :
    g ^ k = 1 := by
  let x₀ : Fin k := ⟨0, hk⟩
  have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
  let d : ℕ := orderOf g
  have hd_pos : 0 < d := hfin.orderOf_pos
  have hgd : g ^ d = 1 := pow_orderOf_eq_one g
  let f : Fin d → Fin k := fun i => (g ^ i.val) x₀
  have hsurj : Function.Surjective f := by
    intro y
    rcases hg x₀ y with ⟨n, hn⟩
    let r : ℕ := (n % (d : ℤ)).toNat
    have hr_lt : r < d := by
      have h1 : 0 ≤ n % (d : ℤ) := Int.emod_nonneg n (by omega)
      have h2 : n % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos n (by omega)
      omega
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    have hdiv : n = (d : ℤ) * (n / (d : ℤ)) + (r : ℤ) := by
      have h1 := Int.mul_ediv_add_emod n (d : ℤ)
      have h2 : 0 ≤ n % (d : ℤ) := Int.emod_nonneg n (by omega)
      have h3 : (r : ℤ) = n % (d : ℤ) := Int.toNat_of_nonneg h2
      omega
    have hpow : g ^ n = g ^ r := by
      rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hgd, one_zpow, one_mul, zpow_natCast]
    change (g ^ r) x₀ = y
    rw [← hpow]; exact hn
  have hinj : Function.Injective f := by
    have haux : ∀ i j : Fin d, i.val < j.val → f i = f j → False := by
      intro i j hlt hij
      let m := j.val - i.val
      have hm_pos : 0 < m := by omega
      have hm_lt : m < d := by omega
      have hfix0 : (g ^ m) x₀ = x₀ := by
        apply (g ^ i.val).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i.val + m = j.val by omega]
        exact hij.symm
      have hgm_one : g ^ m = 1 := by
        apply Equiv.ext; intro y
        rcases hsurj y with ⟨t, rfl⟩
        change (g ^ m) ((g ^ t.val) x₀) = (g ^ t.val) x₀
        rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hfix0]
      have hle : d ≤ m := Nat.le_of_dvd hm_pos (orderOf_dvd_of_pow_eq_one hgm_one)
      omega
    intro i j hij
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact absurd hij (haux i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (haux j i h)
  have hcard : d = k := by
    have he := Equiv.ofBijective f ⟨hinj, hsurj⟩
    simpa using Fintype.card_congr he
  exact (congrArg (fun n : ℕ => g ^ n) hcard).symm.trans hgd

lemma ab_lift_of {G A : Type*} [Group G] [CommGroup A] (f : G →* A) (g : G) :
    Abelianization.lift f (Abelianization.of g) = f g :=
  congrArg (fun h : G →* A => h g) (Abelianization.lift.symm_apply_apply f)

lemma perm_apply_inv_self {α : Type*} (p : Equiv.Perm α) (x : α) : p (p⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl

lemma mem_normal_of_abelian_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hcomm : ∀ a b : G ⧸ N, a * b = b * a) {g : G} (hg : Abelianization.of g = 1) :
    g ∈ N := by
  let : CommGroup (G ⧸ N) := { (inferInstance : Group (G ⧸ N)) with mul_comm := hcomm }
  have h1 : Abelianization.lift (QuotientGroup.mk' N) (Abelianization.of g) = 1 := by
    rw [hg, map_one]
  rw [ab_lift_of] at h1
  exact (QuotientGroup.eq_one_iff g).mp h1

lemma ab_of_commutator_eq_one {G : Type*} [Group G] (x y : G) :
    Abelianization.of (x * y * x⁻¹ * y⁻¹) = 1 := by
  simp only [map_mul, map_inv]
  rw [mul_comm (Abelianization.of x) (Abelianization.of y)]
  group

lemma mem_normal_of_two_gen_comm {G : Type*} [Group G] (x y : G)
    (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (N : Subgroup G) [N.Normal] (hmem : x * y * x⁻¹ * y⁻¹ ∈ N)
    {g : G} (hg : Abelianization.of g = 1) :
    g ∈ N := by
  let q := QuotientGroup.mk' N
  have hxy : q x * q y = q y * q x := by
    have hq : q (x * y * x⁻¹ * y⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
    simp only [map_mul, map_inv] at hq
    calc q x * q y = (q x * q y * (q x)⁻¹ * (q y)⁻¹) * (q y * q x) := by group
      _ = q y * q x := by rw [hq, one_mul]
  have hcomm_gen : ∀ u : G, q u * q x = q x * q u ∧ q u * q y = q y * q u := by
    intro u
    have hu : u ∈ Subgroup.closure ({x, y} : Set G) := by rw [hgen]; trivial
    induction hu using Subgroup.closure_induction with
    | mem z hz =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨rfl, hxy⟩
      · exact ⟨hxy.symm, rfl⟩
    | one => simp
    | mul a b _ _ iha ihb =>
      constructor
      · rw [map_mul, mul_assoc, ihb.1, ← mul_assoc, iha.1, mul_assoc]
      · rw [map_mul, mul_assoc, ihb.2, ← mul_assoc, iha.2, mul_assoc]
    | inv a _ iha =>
      constructor
      · rw [map_inv]
        apply mul_left_cancel (a := q a); apply mul_right_cancel (b := q a)
        calc q a * ((q a)⁻¹ * q x) * q a = q x * q a := by group
          _ = q a * q x := iha.1.symm
          _ = q a * (q x * (q a)⁻¹) * q a := by group
      · rw [map_inv]
        apply mul_left_cancel (a := q a); apply mul_right_cancel (b := q a)
        calc q a * ((q a)⁻¹ * q y) * q a = q y * q a := by group
          _ = q a * q y := iha.2.symm
          _ = q a * (q y * (q a)⁻¹) * q a := by group
  have hcomm_all : ∀ a b : G ⧸ N, a * b = b * a := by
    intro qa qb
    rcases QuotientGroup.mk_surjective qa with ⟨u, rfl⟩
    rcases QuotientGroup.mk_surjective qb with ⟨v, rfl⟩
    have hv : v ∈ Subgroup.closure ({x, y} : Set G) := by rw [hgen]; trivial
    change q u * q v = q v * q u
    induction hv using Subgroup.closure_induction with
    | mem z hz =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact (hcomm_gen u).1
      · exact (hcomm_gen u).2
    | one => simp
    | mul a b _ _ iha ihb =>
      rw [map_mul, ← mul_assoc, iha, mul_assoc, ihb, ← mul_assoc]
    | inv a _ iha =>
      rw [map_inv]
      apply mul_left_cancel (a := q a); apply mul_right_cancel (b := q a)
      calc q a * (q u * (q a)⁻¹) * q a = q a * q u := by group
        _ = q u * q a := iha.symm
        _ = q a * ((q a)⁻¹ * q u) * q a := by group
  exact mem_normal_of_abelian_quotient N hcomm_all hg

/-- Self-contained center subgroup of a group `Y`. -/
def centralSubgroup (Y : Type*) [Group Y] : Subgroup Y where
  carrier := {z | ∀ y : Y, y * z = z * y}
  mul_mem' ha hb y := by rw [← mul_assoc, ha y, mul_assoc, hb y, ← mul_assoc]
  one_mem' y := by simp
  inv_mem' := fun {a} ha y => by
    apply mul_left_cancel (a := a); apply mul_right_cancel (b := a)
    calc a * (y * a⁻¹) * a = a * y := by group
      _ = y * a := (ha y).symm
      _ = a * (a⁻¹ * y) * a := by group

/-! ## Uniqueness of Three-Face Coordinates and Projection Homomorphisms -/

section ThreeFaceSufficiency

variable {k : ℕ} (hk : Odd k) {a b : Equiv.Perm (Fin k)}
  (ha : IsFullCycle a) (hb : IsFullCycle b) (hba : IsFullCycle (b⁻¹ * a))

/-- Convenience abbreviation for the canonical three-face map `M(k, a, b)`. -/
abbrev tfMap := mkThreeFaceMap k hk a b ha hb hba

/-- Convenience abbreviation for the monodromy subgroup `G = ⟨a, b⟩ ≤ S_k`. -/
abbrev tfG (a b : Equiv.Perm (Fin k)) : Subgroup (Equiv.Perm (Fin k)) :=
  Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k)))

/-- Unpacked coordinate data witnessing `ThreeFaceAllowed a b c s`. -/
structure TFData (a b : Equiv.Perm (Fin k)) where
  u : tfG a b
  w : tfG a b
  exch : Bool
  π : Equiv.Perm (Fin 3)
  y : Fin 3 → tfG a b
  flip : Fin 3 → ZMod 2

/-- Predicate that `d : TFData a b` realizes the pair `(c, s)` and satisfies all Theorem B constraints. -/
def TFData.Realizes {a b : Equiv.Perm (Fin k)} (d : TFData a b)
    (c s : Equiv.Perm (Fin 2 × Fin 3 × Fin k)) : Prop :=
  (Equiv.Perm.sign d.π = if d.exch then -1 else 1) ∧
  (∀ χ : tfG a b →* Multiplicative (ZMod 3),
    χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 →
    χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1) →
    d.π = threeFaceForcedPi χ d.u d.w d.exch) ∧
  (∏ i : Fin 3, Abelianization.of (d.y i)) = Abelianization.of d.u * Abelianization.of d.w ∧
  (∑ i : Fin 3, d.flip i = 0) ∧
  (∀ (pt : Fin 2) (v : Fin k) (cl : Fin 3),
    threeFaceCornerEquiv a b (c ((threeFaceCornerEquiv a b).symm (pt, v, cl))) =
      if d.exch then
        if pt = 0 then (1, d.u.1 v, d.π cl) else (0, d.w.1 v, d.π cl)
      else
        if pt = 0 then (0, d.u.1 v, d.π cl) else (1, d.w.1 v, d.π cl)) ∧
  (∀ (sb : Fin 2) (j : Fin 3) (x : Fin k),
    s (sb, j, x) = (if d.flip j = 0 then sb else 1 - sb, d.π j, (d.y j).1 x))

lemma odd_pos {n : ℕ} (hn : Odd n) : 0 < n := by rcases hn with ⟨m, rfl⟩; omega

lemma TFData.unique (hk_pos : 0 < k) {c s : Equiv.Perm (Fin 2 × Fin 3 × Fin k)}
    {d₁ d₂ : TFData a b} (h₁ : d₁.Realizes c s) (h₂ : d₂.Realizes c s) :
    d₁ = d₂ := by
  let v₀ : Fin k := ⟨0, hk_pos⟩
  have hexch : d₁.exch = d₂.exch := by
    have h := (h₁.2.2.2.2.1 0 v₀ 0).symm.trans (h₂.2.2.2.2.1 0 v₀ 0)
    have hp := congrArg Prod.fst h
    cases hd1 : d₁.exch <;> cases hd2 : d₂.exch <;> simp [hd1, hd2] at hp ⊢
  have hu : d₁.u = d₂.u := by
    apply Subtype.ext; apply Equiv.ext; intro v
    have h := (h₁.2.2.2.2.1 0 v 0).symm.trans (h₂.2.2.2.2.1 0 v 0)
    have hv := congrArg (fun t => t.2.1) h
    cases hd1 : d₁.exch <;> simp [hd1, ← hexch] at hv <;> exact hv
  have hw : d₁.w = d₂.w := by
    apply Subtype.ext; apply Equiv.ext; intro v
    have h := (h₁.2.2.2.2.1 1 v 0).symm.trans (h₂.2.2.2.2.1 1 v 0)
    have hv := congrArg (fun t => t.2.1) h
    cases hd1 : d₁.exch <;> simp [hd1, ← hexch] at hv <;> exact hv
  have hπ : d₁.π = d₂.π := by
    apply Equiv.ext; intro cl
    have h := (h₁.2.2.2.2.1 0 v₀ cl).symm.trans (h₂.2.2.2.2.1 0 v₀ cl)
    have hc := congrArg (fun t => t.2.2) h
    cases hd1 : d₁.exch <;> simp [hd1, ← hexch] at hc <;> exact hc
  have hy : d₁.y = d₂.y := by
    funext j; apply Subtype.ext; apply Equiv.ext; intro x
    have h := (h₁.2.2.2.2.2 0 j x).symm.trans (h₂.2.2.2.2.2 0 j x)
    exact congrArg (fun t => t.2.2) h
  have hflip : d₁.flip = d₂.flip := by
    funext j
    have h := congrArg Prod.fst ((h₁.2.2.2.2.2 0 j v₀).symm.trans (h₂.2.2.2.2.2 0 j v₀))
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hz (d₁.flip j) with hf1 | hf1 <;> rcases hz (d₂.flip j) with hf2 | hf2
    · rw [hf1, hf2]
    · simp [hf1, hf2] at h
    · simp [hf1, hf2] at h
    · rw [hf1, hf2]
  cases d₁; cases d₂
  simp only [TFData.mk.injEq] at *
  exact ⟨hu, hw, hexch, hπ, hy, hflip⟩

lemma TFData.eq_perm_of_realizes {c₁ s₁ c₂ s₂ : Equiv.Perm (Fin 2 × Fin 3 × Fin k)}
    {d : TFData a b} (h₁ : d.Realizes c₁ s₁) (h₂ : d.Realizes c₂ s₂) :
    c₁ = c₂ ∧ s₁ = s₂ := by
  constructor
  · apply Equiv.ext; intro x
    obtain ⟨⟨pt, v, cl⟩, rfl⟩ := (threeFaceCornerEquiv a b).symm.surjective x
    apply (threeFaceCornerEquiv a b).injective
    exact (h₁.2.2.2.2.1 pt v cl).trans (h₂.2.2.2.2.1 pt v cl).symm
  · apply Equiv.ext; rintro ⟨sb, j, x⟩
    exact (h₁.2.2.2.2.2 sb j x).trans (h₂.2.2.2.2.2 sb j x).symm

/-- Multiplication of `TFData` matching right-to-left composition. -/
def TFData.mul {a b : Equiv.Perm (Fin k)} (d₁ d₂ : TFData a b) : TFData a b where
  u := if d₂.exch then d₁.w * d₂.u else d₁.u * d₂.u
  w := if d₂.exch then d₁.u * d₂.w else d₁.w * d₂.w
  exch := xor d₁.exch d₂.exch
  π := d₁.π * d₂.π
  y j := d₁.y (d₂.π j) * d₂.y j
  flip j := d₁.flip (d₂.π j) + d₂.flip j

lemma TFData.realizes_one :
    (⟨1, 1, false, 1, fun _ => 1, fun _ => 0⟩ : TFData a b).Realizes 1 1 := by
  refine ⟨by simp, ?_, by simp, by simp, ?_, ?_⟩
  · intro χ _ _; simp [threeFaceForcedPi]
  · intro pt v cl; fin_cases pt <;> simp
  · intro sb j x; simp

lemma TFData.realizes_mul {c₁ s₁ c₂ s₂ : Equiv.Perm (Fin 2 × Fin 3 × Fin k)}
    {d₁ d₂ : TFData a b} (h₁ : d₁.Realizes c₁ s₁) (h₂ : d₂.Realizes c₂ s₂) :
    (d₁.mul d₂).Realizes (c₁ * c₂) (s₁ * s₂) := by
  rcases d₁ with ⟨u₁, w₁, e₁, π₁, y₁, f₁⟩
  rcases d₂ with ⟨u₂, w₂, e₂, π₂, y₂, f₂⟩
  dsimp only [TFData.Realizes] at h₁ h₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [TFData.mul]; rw [map_mul, h₁.1, h₂.1]; cases e₁ <;> cases e₂ <;> simp
  · intro χ hχa hχb
    dsimp only [TFData.mul]
    rw [h₁.2.1 χ hχa hχb, h₂.2.1 χ hχa hχb, threeFaceForcedPi_mul]
  · dsimp only [TFData.mul]
    have hprod : (∏ i : Fin 3, Abelianization.of (y₁ (π₂ i) * y₂ i)) =
        (∏ i : Fin 3, Abelianization.of (y₁ (π₂ i))) *
          (∏ i : Fin 3, Abelianization.of (y₂ i)) := by
      simp [map_mul, Finset.prod_mul_distrib]
    rw [hprod, Equiv.prod_comp π₂ (fun i => Abelianization.of (y₁ i)), h₁.2.2.1, h₂.2.2.1]
    cases e₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, map_mul] <;> ac_rfl
  · dsimp only [TFData.mul]
    rw [Finset.sum_add_distrib, Equiv.sum_comp π₂ f₁, h₁.2.2.2.1, h₂.2.2.2.1, add_zero]
  · intro pt v cl
    dsimp only [TFData.mul]
    have hcomp : threeFaceCornerEquiv a b ((c₁ * c₂) ((threeFaceCornerEquiv a b).symm (pt, v, cl))) =
        threeFaceCornerEquiv a b (c₁ ((threeFaceCornerEquiv a b).symm
          (threeFaceCornerEquiv a b (c₂ ((threeFaceCornerEquiv a b).symm (pt, v, cl)))))) := by
      simp [Equiv.Perm.mul_apply]
    rw [hcomp, h₂.2.2.2.2.1 pt v cl]
    cases e₁ <;> cases e₂ <;> fin_cases pt <;> simp [h₁.2.2.2.2.1]
  · intro sb j x
    dsimp only [TFData.mul]
    rw [Equiv.Perm.mul_apply, h₂.2.2.2.2.2, h₁.2.2.2.2.2]
    congr 1
    have hflip : ∀ (s : Fin 2) (a1 a2 : ZMod 2),
        (if a1 = 0 then (if a2 = 0 then s else 1 - s)
          else 1 - (if a2 = 0 then s else 1 - s)) =
          if a1 + a2 = 0 then s else 1 - s := by
      intro s a1 a2; fin_cases s <;> fin_cases a1 <;> fin_cases a2 <;> decide
    exact hflip sb (f₁ (π₂ j)) (f₂ j)

lemma tfDataOf_exists (g : (tfMap hk ha hb hba).rubikGroup) :
    ∃ d : TFData a b, d.Realizes g.1.1 g.1.2 := by
  rcases mkThreeFaceMap_rubikGroup_le_allowed hk ha hb hba g.2 with
    ⟨u, w, exch, π, y, flip, h1, h2, h3, h4, h5, h6⟩
  exact ⟨⟨u, w, exch, π, y, flip⟩, h1, h2, h3, h4, h5, h6⟩

/-- Extract the unique `TFData` for any element `g ∈ (tfMap ...).rubikGroup`. -/
noncomputable def tfDataOf (g : (tfMap hk ha hb hba).rubikGroup) : TFData a b :=
  Classical.choose (tfDataOf_exists hk ha hb hba g)

lemma tfDataOf_realizes (g : (tfMap hk ha hb hba).rubikGroup) :
    (tfDataOf hk ha hb hba g).Realizes g.1.1 g.1.2 :=
  Classical.choose_spec (tfDataOf_exists hk ha hb hba g)

lemma tfDataOf_eq_of_realizes (g : (tfMap hk ha hb hba).rubikGroup)
    {d : TFData a b} (hd : d.Realizes g.1.1 g.1.2) :
    tfDataOf hk ha hb hba g = d :=
  TFData.unique (odd_pos hk) (tfDataOf_realizes hk ha hb hba g) hd

lemma tfDataOf_one :
    tfDataOf hk ha hb hba 1 = ⟨1, 1, false, 1, fun _ => 1, fun _ => 0⟩ :=
  tfDataOf_eq_of_realizes hk ha hb hba 1 TFData.realizes_one

lemma tfDataOf_mul (g₁ g₂ : (tfMap hk ha hb hba).rubikGroup) :
    tfDataOf hk ha hb hba (g₁ * g₂) =
      (tfDataOf hk ha hb hba g₁).mul (tfDataOf hk ha hb hba g₂) :=
  tfDataOf_eq_of_realizes hk ha hb hba (g₁ * g₂)
    (TFData.realizes_mul (tfDataOf_realizes hk ha hb hba g₁) (tfDataOf_realizes hk ha hb hba g₂))

/-- The `i`-th face-turn generator `r_i ∈ (tfMap ...).rubikGroup`. -/
noncomputable def tfGen (i : Fin 3) : (tfMap hk ha hb hba).rubikGroup :=
  ⟨(tfMap hk ha hb hba).faceTurn ((mkThreeFaceMap_faceEquiv hk ha hb hba).symm i),
    Subgroup.subset_closure ⟨(mkThreeFaceMap_faceEquiv hk ha hb hba).symm i, rfl⟩⟩

lemma tfMatching_mem (j : Fin 3) : threeFaceMatching a b j ∈ tfG a b := by
  have hfin3 : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hfin3 with rfl | rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.subset_closure (by simp [threeFaceMatching])
  · exact Subgroup.subset_closure (by simp [threeFaceMatching])

lemma tfReturn_mem (j : Fin 3) : tfReturn a b j ∈ tfG a b :=
  Subgroup.mul_mem _ (Subgroup.inv_mem _ (tfMatching_mem (j + 1))) (tfMatching_mem j)

lemma tfDataOf_tfGen (i : Fin 3) :
    tfDataOf hk ha hb hba (tfGen hk ha hb hba i) =
      ⟨⟨threeFaceMatching a b i, tfMatching_mem i⟩,
       ⟨(threeFaceMatching a b (i + 1))⁻¹, Subgroup.inv_mem _ (tfMatching_mem (i + 1))⟩,
       true, tFin3 i,
       fun j => if j = i then ⟨tfReturn a b i, tfReturn_mem i⟩ else 1,
       fun j => if j = i ∨ j = i + 1 then 1 else 0⟩ := by
  apply tfDataOf_eq_of_realizes
  have hfin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := fun j => by fin_cases j <;> simp
  refine ⟨by simp [tFin3_sign], ?_, ?_, ?_, ?_, ?_⟩
  · intro χ hχa hχb
    rcases hfin3 i with rfl | rfl | rfl
    · have h1 : Multiplicative.toAdd (χ ⟨1, tfMatching_mem 0⟩) = 0 := by
        change Multiplicative.toAdd (χ 1) = 0; rw [map_one]; rfl
      have h2 : Multiplicative.toAdd (χ ⟨a⁻¹, Subgroup.inv_mem _ (tfMatching_mem 1)⟩) = -1 := by
        change Multiplicative.toAdd (χ (⟨a, tfMatching_mem 1⟩⁻¹)) = -1; rw [map_inv, hχa]; rfl
      change tFin3 0 = threeFaceForcedPi χ ⟨1, tfMatching_mem 0⟩
        ⟨a⁻¹, Subgroup.inv_mem _ (tfMatching_mem 1)⟩ true
      rw [tFin3_zero, threeFaceForcedPi]; simp only [↓reduceIte, h1, h2]; decide
    · have h1 : Multiplicative.toAdd (χ ⟨a, tfMatching_mem 1⟩) = 1 := by rw [hχa]; rfl
      have h2 : Multiplicative.toAdd (χ ⟨b⁻¹, Subgroup.inv_mem _ (tfMatching_mem 2)⟩) = 1 := by
        change Multiplicative.toAdd (χ (⟨b, tfMatching_mem 2⟩⁻¹)) = 1; rw [map_inv, hχb]; decide
      change tFin3 1 = threeFaceForcedPi χ ⟨a, tfMatching_mem 1⟩
        ⟨b⁻¹, Subgroup.inv_mem _ (tfMatching_mem 2)⟩ true
      rw [tFin3_one, threeFaceForcedPi]; simp only [↓reduceIte, h1, h2]; decide
    · have h1 : Multiplicative.toAdd (χ ⟨b, tfMatching_mem 2⟩) = -1 := by rw [hχb]; rfl
      have h2 : Multiplicative.toAdd (χ ⟨1⁻¹, Subgroup.inv_mem _ (tfMatching_mem 0)⟩) = 0 := by
        change Multiplicative.toAdd (χ (1⁻¹)) = 0; rw [inv_one, map_one]; rfl
      change tFin3 2 = threeFaceForcedPi χ ⟨b, tfMatching_mem 2⟩
        ⟨1⁻¹, Subgroup.inv_mem _ (tfMatching_mem 0)⟩ true
      rw [tFin3_two, threeFaceForcedPi]; simp only [↓reduceIte, h1, h2]; decide
  · dsimp only
    have hprod : (∏ j : Fin 3, Abelianization.of (if j = i then
        (⟨tfReturn a b i, tfReturn_mem i⟩ : tfG a b) else 1)) =
        Abelianization.of (⟨tfReturn a b i, tfReturn_mem i⟩ : tfG a b) := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hprod]
    have hmul : (⟨tfReturn a b i, tfReturn_mem i⟩ : tfG a b) =
        ⟨(threeFaceMatching a b (i + 1))⁻¹, Subgroup.inv_mem _ (tfMatching_mem (i + 1))⟩ *
        ⟨threeFaceMatching a b i, tfMatching_mem i⟩ := rfl
    rw [hmul, map_mul, mul_comm]
  · dsimp only; rcases hfin3 i with rfl | rfl | rfl <;> decide
  · intro pt v cl
    dsimp only
    change threeFaceCornerEquiv a b
      ((mkThreeFaceMap k hk a b ha hb hba).turnCorner
        ((mkThreeFaceMap_faceEquiv hk ha hb hba).symm i)
        ((threeFaceCornerEquiv a b).symm (pt, v, cl))) = _
    simpa [↓reduceIte] using mkThreeFaceMap_turnCorner_coords hk ha hb hba i pt v cl
  · intro sb j x
    dsimp only
    change (mkThreeFaceMap k hk a b ha hb hba).turnSide
      ((mkThreeFaceMap_faceEquiv hk ha hb hba).symm i) (sb, j, x) = _
    rw [mkThreeFaceMap_turnSide_coords hk ha hb hba i sb j x]
    by_cases h2 : j = i <;> simp [h2]

/-- Target-coordinate vertex element in `(Fin 2 → G) ⋊ S₂`. -/
def mkVertEl {G : Type*} [Group G] (u w : G) (exch : Bool) :
    (Fin 2 → G) ⋊[permActFull (Fin 2) G] Equiv.Perm (Fin 2) :=
  if exch then ⟨fun i => if i = 0 then w else u, Equiv.swap 0 1⟩
  else ⟨fun i => if i = 0 then u else w, 1⟩

lemma mkVertEl_inj {G : Type*} [Group G] {u₁ w₁ u₂ w₂ : G} {e₁ e₂ : Bool}
    (h : mkVertEl u₁ w₁ e₁ = mkVertEl u₂ w₂ e₂) :
    u₁ = u₂ ∧ w₁ = w₂ ∧ e₁ = e₂ := by
  have he : e₁ = e₂ := by
    have hr := congrArg SemidirectProduct.right h
    cases e₁ <;> cases e₂
    · rfl
    · simp only [mkVertEl, Bool.false_eq_true, ↓reduceIte] at hr
      have := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) hr; simp at this
    · simp only [mkVertEl, Bool.false_eq_true, ↓reduceIte] at hr
      have := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) hr; simp at this
    · rfl
  subst he
  have hl := congrArg SemidirectProduct.left h
  cases e₁
  · simp only [mkVertEl, Bool.false_eq_true, ↓reduceIte] at hl
    exact ⟨by simpa using congrFun hl 0, by simpa using congrFun hl 1, rfl⟩
  · simp only [mkVertEl, ↓reduceIte] at hl
    exact ⟨by simpa using congrFun hl 1, by simpa using congrFun hl 0, rfl⟩

lemma mkVertEl_one {G : Type*} [Group G] :
    mkVertEl (1 : G) 1 false = 1 := by
  apply SemidirectProduct.ext
  · funext i; fin_cases i <;> rfl
  · rfl

lemma mkVertEl_mul {G : Type*} [Group G] (u₁ w₁ u₂ w₂ : G) (e₁ e₂ : Bool) :
    mkVertEl u₁ w₁ e₁ * mkVertEl u₂ w₂ e₂ =
      mkVertEl (if e₂ then w₁ * u₂ else u₁ * u₂) (if e₂ then u₁ * w₂ else w₁ * w₂) (xor e₁ e₂) := by
  have hsw : Equiv.swap (0 : Fin 2) 1 * Equiv.swap 0 1 = 1 := by decide
  have hsw_inv : (Equiv.swap (0 : Fin 2) 1)⁻¹ = Equiv.swap 0 1 := by decide
  cases e₁ <;> cases e₂
  · apply SemidirectProduct.ext
    · funext i; fin_cases i <;> rfl
    · simp [mkVertEl]
  · apply SemidirectProduct.ext
    · funext i; fin_cases i <;> rfl
    · simp [mkVertEl]
  · apply SemidirectProduct.ext
    · funext i
      change (if i = 0 then w₁ else u₁) *
        (if (Equiv.swap (0 : Fin 2) 1)⁻¹ i = 0 then u₂ else w₂) = _
      rw [hsw_inv]
      dsimp only [mkVertEl]
      fin_cases i <;> simp
    · simp [mkVertEl]
  · apply SemidirectProduct.ext
    · funext i
      change (if i = 0 then w₁ else u₁) *
        (if (Equiv.swap (0 : Fin 2) 1)⁻¹ i = 0 then w₂ else u₂) = _
      rw [hsw_inv]
      dsimp only [mkVertEl]
      fin_cases i <;> simp
    · simp [mkVertEl]

/-- Homomorphism `tfVertHom : R → (Fin 2 → G) ⋊ S₂` recording the vertex action in target coordinates. -/
noncomputable def tfVertHom :
    (tfMap hk ha hb hba).rubikGroup →*
      ((Fin 2 → tfG a b) ⋊[permActFull (Fin 2) (tfG a b)] Equiv.Perm (Fin 2)) where
  toFun g :=
    let d := tfDataOf hk ha hb hba g
    mkVertEl d.u d.w d.exch
  map_one' := by simp only [tfDataOf_one, mkVertEl_one]
  map_mul' g₁ g₂ := by
    simp only [tfDataOf_mul, TFData.mul, ← mkVertEl_mul]

lemma tfVertHom_eq_mkVertEl (g : (tfMap hk ha hb hba).rubikGroup) :
    tfVertHom hk ha hb hba g =
      mkVertEl (tfDataOf hk ha hb hba g).u (tfDataOf hk ha hb hba g).w
        (tfDataOf hk ha hb hba g).exch := rfl

lemma tfVertHom_eq_iff (g : (tfMap hk ha hb hba).rubikGroup)
    (u w : tfG a b) (exch : Bool) :
    tfVertHom hk ha hb hba g = mkVertEl u w exch ↔
      (tfDataOf hk ha hb hba g).u = u ∧ (tfDataOf hk ha hb hba g).w = w ∧
      (tfDataOf hk ha hb hba g).exch = exch := by
  constructor
  · intro h; exact mkVertEl_inj h
  · rintro ⟨hu, hw, he⟩; rw [tfVertHom_eq_mkVertEl, hu, hw, he]

lemma tfVertHom_eq_one_iff (g : (tfMap hk ha hb hba).rubikGroup) :
    tfVertHom hk ha hb hba g = 1 ↔
      (tfDataOf hk ha hb hba g).u = 1 ∧ (tfDataOf hk ha hb hba g).w = 1 ∧
      (tfDataOf hk ha hb hba g).exch = false := by
  rw [← mkVertEl_one, tfVertHom_eq_iff]

/-- Homomorphism `tfPiHom : R → S₃` recording the common corner-label & matching permutation `π`. -/
noncomputable def tfPiHom : (tfMap hk ha hb hba).rubikGroup →* Equiv.Perm (Fin 3) where
  toFun g := (tfDataOf hk ha hb hba g).π
  map_one' := by simp [tfDataOf_one]
  map_mul' g₁ g₂ := by simp [tfDataOf_mul, TFData.mul]

lemma tfPiHom_tfGen (i : Fin 3) : tfPiHom hk ha hb hba (tfGen hk ha hb hba i) = tFin3 i := by
  change (tfDataOf hk ha hb hba (tfGen hk ha hb hba i)).π = tFin3 i
  rw [tfDataOf_tfGen]

/-! ## §7: Exact Vertex Action `R_V ≅ G² ⋊ S₂` and Corner Kernel `H₃ ≅ C_δ` -/

lemma tfGen_01_data :
    let g := tfGen hk ha hb hba 0 * tfGen hk ha hb hba 1
    let d := tfDataOf hk ha hb hba g
    d.u = 1 ∧ d.w = ⟨b⁻¹, Subgroup.inv_mem _ (tfMatching_mem 2)⟩ ∧
      d.exch = false ∧ d.π = rhoFin3 := by
  dsimp only
  rw [tfDataOf_mul, tfDataOf_tfGen, tfDataOf_tfGen]
  dsimp only [TFData.mul]
  refine ⟨?_, ?_, rfl, rfl⟩
  · apply Subtype.ext; change a⁻¹ * a = 1; exact inv_mul_cancel a
  · apply Subtype.ext; change (1 : Equiv.Perm (Fin k)) * b⁻¹ = b⁻¹; exact one_mul _

lemma tfGen_12_data :
    let g := tfGen hk ha hb hba 1 * tfGen hk ha hb hba 2
    let d := tfDataOf hk ha hb hba g
    d.u = 1 ∧ d.w = ⟨a, tfMatching_mem 1⟩ ∧
      d.exch = false ∧ d.π = rhoFin3 := by
  dsimp only
  rw [tfDataOf_mul, tfDataOf_tfGen, tfDataOf_tfGen]
  dsimp only [TFData.mul]
  refine ⟨?_, ?_, rfl, ?_⟩
  · apply Subtype.ext; change b⁻¹ * b = 1; exact inv_mul_cancel b
  · apply Subtype.ext; change a * (1 : Equiv.Perm (Fin k))⁻¹ = a; simp
  · decide

lemma tfVertHom_surjective : Function.Surjective (tfVertHom hk ha hb hba) := by
  set G := tfG a b
  have hmk1_mem : ∀ w : G, mkVertEl (1 : G) w false ∈ (tfVertHom hk ha hb hba).range := by
    intro ⟨x, hx⟩
    induction hx using Subgroup.closure_induction with
    | mem z hz =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz
      · subst z
        refine ⟨tfGen hk ha hb hba 1 * tfGen hk ha hb hba 2, ?_⟩
        rcases tfGen_12_data hk ha hb hba with ⟨hu, hw, he, _⟩
        exact (tfVertHom_eq_iff hk ha hb hba _ _ _ _).mpr ⟨hu, hw, he⟩
      · subst z
        refine ⟨(tfGen hk ha hb hba 0 * tfGen hk ha hb hba 1)⁻¹, ?_⟩
        rw [map_inv]
        rcases tfGen_01_data hk ha hb hba with ⟨hu, hw, he, _⟩
        have h01 : tfVertHom hk ha hb hba (tfGen hk ha hb hba 0 * tfGen hk ha hb hba 1) =
            mkVertEl (1 : G) ⟨b⁻¹, Subgroup.inv_mem _ (tfMatching_mem 2)⟩ false :=
          (tfVertHom_eq_iff hk ha hb hba _ _ _ _).mpr ⟨hu, hw, he⟩
        rw [h01]
        apply inv_eq_of_mul_eq_one_right
        rw [mkVertEl_mul]
        have hb1 : (⟨b⁻¹, Subgroup.inv_mem _ (tfMatching_mem 2)⟩ : G) *
            ⟨b, Subgroup.subset_closure (by simp)⟩ = 1 := by
          apply Subtype.ext; exact inv_mul_cancel b
        simpa [hb1] using (mkVertEl_one (G := G))
    | one =>
      refine ⟨1, ?_⟩
      change tfVertHom hk ha hb hba 1 = mkVertEl (1 : G) 1 false
      rw [map_one, mkVertEl_one]
    | mul x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
      have hmul : mkVertEl (1 : G) (⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩) false =
          mkVertEl (1 : G) ⟨x₁, hx₁⟩ false * mkVertEl (1 : G) ⟨x₂, hx₂⟩ false := by
        rw [mkVertEl_mul]; simp
      rw [show (⟨x₁ * x₂, Subgroup.mul_mem _ hx₁ hx₂⟩ : G) = ⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩ from rfl, hmul]
      exact Subgroup.mul_mem _ ih₁ ih₂
    | inv x hx ih =>
      have hinv : mkVertEl (1 : G) (⟨x, hx⟩⁻¹) false = (mkVertEl (1 : G) ⟨x, hx⟩ false)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [mkVertEl_mul]; simpa using (mkVertEl_one (G := G))
      rw [show (⟨x⁻¹, Subgroup.inv_mem _ hx⟩ : G) = ⟨x, hx⟩⁻¹ from rfl, hinv]
      exact Subgroup.inv_mem _ ih
  let aG : G := ⟨a, tfMatching_mem 1⟩
  have hr0 : tfVertHom hk ha hb hba (tfGen hk ha hb hba 0) = mkVertEl (1 : G) aG⁻¹ true := by
    rw [tfVertHom_eq_mkVertEl, tfDataOf_tfGen]
    congr 1
  have hr0_inv : (mkVertEl (1 : G) aG⁻¹ true)⁻¹ = mkVertEl aG (1 : G) true := by
    apply inv_eq_of_mul_eq_one_right
    rw [mkVertEl_mul]; simpa using (mkVertEl_one (G := G))
  have hmk0_mem : ∀ u : G, mkVertEl u (1 : G) false ∈ (tfVertHom hk ha hb hba).range := by
    intro u
    rcases hmk1_mem (aG * u * aG⁻¹) with ⟨g, hg⟩
    refine ⟨tfGen hk ha hb hba 0 * g * (tfGen hk ha hb hba 0)⁻¹, ?_⟩
    rw [map_mul, map_mul, map_inv, hr0, hg, hr0_inv, mkVertEl_mul, mkVertEl_mul]
    simp [mul_assoc]
  rintro ⟨f, σ⟩
  have hσ_cases : σ = 1 ∨ σ = Equiv.swap 0 1 := by
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
    rcases hfin2 (σ 0) with h0 | h0 <;> rcases hfin2 (σ 1) with h1 | h1
    · exfalso; exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    · left; apply Equiv.ext; intro x; rcases hfin2 x with rfl | rfl <;> [exact h0; exact h1]
    · right; apply Equiv.ext; intro x; rcases hfin2 x with rfl | rfl <;>
        [simpa using h0; simpa using h1]
    · exfalso; exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  have hpair : ∀ u w : G, mkVertEl u w false ∈ (tfVertHom hk ha hb hba).range := by
    intro u w
    have hm : mkVertEl u w false = mkVertEl u 1 false * mkVertEl 1 w false := by
      rw [mkVertEl_mul]; simp
    rw [hm]; exact Subgroup.mul_mem _ (hmk0_mem u) (hmk1_mem w)
  rcases hσ_cases with rfl | rfl
  · have hf : (⟨f, 1⟩ : (Fin 2 → G) ⋊[permActFull (Fin 2) G] Equiv.Perm (Fin 2)) =
        mkVertEl (f 0) (f 1) false := by
      apply SemidirectProduct.ext
      · funext i; fin_cases i <;> rfl
      · rfl
    rw [hf]; exact hpair (f 0) (f 1)
  · have hf : (⟨f, Equiv.swap 0 1⟩ : (Fin 2 → G) ⋊[permActFull (Fin 2) G] Equiv.Perm (Fin 2)) =
        mkVertEl (f 0 * aG) (f 1) false * tfVertHom hk ha hb hba (tfGen hk ha hb hba 0) := by
      rw [hr0, mkVertEl_mul]
      apply SemidirectProduct.ext
      · funext i; fin_cases i <;> simp [mkVertEl, mul_assoc]
      · rfl
    rw [hf]
    exact Subgroup.mul_mem _ (hpair (f 0 * aG) (f 1)) ⟨tfGen hk ha hb hba 0, rfl⟩

lemma tfMap_vertexOf_eq_iff (d₁ d₂ : Fin 2 × Fin 3 × Fin k) :
    (tfMap hk ha hb hba).vertexOf d₁ = (tfMap hk ha hb hba).vertexOf d₂ ↔
      (threeFaceCornerEquiv a b d₁).1 = (threeFaceCornerEquiv a b d₂).1 ∧
      (threeFaceCornerEquiv a b d₁).2.1 = (threeFaceCornerEquiv a b d₂).2.1 := by
  let M := tfMap hk ha hb hba
  rw [M.vertexOf_eq_iff]
  have hrot_c : ∀ d, threeFaceCornerEquiv a b (M.rot d) =
      ((threeFaceCornerEquiv a b d).1, (threeFaceCornerEquiv a b d).2.1,
        (threeFaceCornerEquiv a b d).2.2 + if (threeFaceCornerEquiv a b d).1 = 0 then (-1 : Fin 3) else 1) := by
    rintro ⟨s, j, x⟩
    have hfin2 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    rcases hfin2 with rfl | rfl
    · change threeFaceCornerEquiv a b ((threeFaceNext a b * threeFaceRev k) (0, j, x)) = _
      rw [threeFaceRot_zero]; simp [threeFaceCornerEquiv, sub_eq_add_neg]
    · change threeFaceCornerEquiv a b ((threeFaceNext a b * threeFaceRev k) (1, j, x)) = _
      rw [threeFaceRot_one]; simp [threeFaceCornerEquiv]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · rw [hrot_c]; exact ⟨rfl, rfl⟩
    · rw [hrot_c, hrot_c]; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    set t₁ := threeFaceCornerEquiv a b d₁
    set t₂ := threeFaceCornerEquiv a b d₂
    have hrot_sq_c : threeFaceCornerEquiv a b (M.rot (M.rot d₁)) =
        (t₁.1, t₁.2.1, t₁.2.2 + (if t₁.1 = 0 then (-1 : Fin 3) else 1) +
          (if t₁.1 = 0 then (-1 : Fin 3) else 1)) := by
      rw [hrot_c, hrot_c]
    have hfin2 : ∀ s : Fin 2, s = 0 ∨ s = 1 := fun s => by fin_cases s <;> simp
    have hstep_all : t₂.2.2 = t₁.2.2 ∨
        t₂.2.2 = t₁.2.2 + (if t₁.1 = 0 then (-1 : Fin 3) else 1) ∨
        t₂.2.2 = t₁.2.2 + (if t₁.1 = 0 then (-1 : Fin 3) else 1) +
          (if t₁.1 = 0 then (-1 : Fin 3) else 1) := by
      rcases hfin2 t₁.1 with hs | hs
      · rw [hs]; simp only [↓reduceIte]
        generalize t₁.2.2 = c1; generalize t₂.2.2 = c2
        fin_cases c1 <;> fin_cases c2 <;> decide
      · rw [hs]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        generalize t₁.2.2 = c1; generalize t₂.2.2 = c2
        fin_cases c1 <;> fin_cases c2 <;> decide
    rcases hstep_all with hc | hc | hc
    · left; apply (threeFaceCornerEquiv a b).injective
      exact Prod.ext h1.symm (Prod.ext h2.symm hc)
    · right; left; apply (threeFaceCornerEquiv a b).injective
      rw [hrot_c]; exact Prod.ext h1.symm (Prod.ext h2.symm hc)
    · right; right; apply (threeFaceCornerEquiv a b).injective
      rw [hrot_sq_c]; exact Prod.ext h1.symm (Prod.ext h2.symm hc)

lemma tfMap_projV_ker_eq :
    (tfMap hk ha hb hba).projV.ker = (tfVertHom hk ha hb hba).ker := by
  ext g
  simp only [MonoidHom.mem_ker, tfVertHom_eq_one_iff]
  have hreal := tfDataOf_realizes hk ha hb hba g
  constructor
  · intro hV
    have hfix : ∀ pt v,
        (threeFaceCornerEquiv a b (g.1.1 ((threeFaceCornerEquiv a b).symm (pt, v, 0)))).1 = pt ∧
        (threeFaceCornerEquiv a b (g.1.1 ((threeFaceCornerEquiv a b).symm (pt, v, 0)))).2.1 = v := by
      intro pt v
      have hq := congrArg (fun p : Equiv.Perm (tfMap hk ha hb hba).Vertex =>
        p ((tfMap hk ha hb hba).vertexOf ((threeFaceCornerEquiv a b).symm (pt, v, 0)))) hV
      change (tfMap hk ha hb hba).vertexOf
        (g.1.1 ((threeFaceCornerEquiv a b).symm (pt, v, 0))) =
        (tfMap hk ha hb hba).vertexOf ((threeFaceCornerEquiv a b).symm (pt, v, 0)) at hq
      rw [tfMap_vertexOf_eq_iff, Equiv.apply_symm_apply] at hq
      exact hq
    let v₀ : Fin k := ⟨0, odd_pos hk⟩
    have hexch : (tfDataOf hk ha hb hba g).exch = false := by
      have h0 := (hfix 0 v₀).1
      rw [hreal.2.2.2.2.1 0 v₀ 0] at h0
      cases hd : (tfDataOf hk ha hb hba g).exch <;> simp [hd] at h0 ⊢
    have hu : (tfDataOf hk ha hb hba g).u = 1 := by
      apply Subtype.ext; apply Equiv.ext; intro v
      have h0 := (hfix 0 v).2
      rw [hreal.2.2.2.2.1 0 v 0, hexch] at h0
      simpa using h0
    have hw : (tfDataOf hk ha hb hba g).w = 1 := by
      apply Subtype.ext; apply Equiv.ext; intro v
      have h1 := (hfix 1 v).2
      rw [hreal.2.2.2.2.1 1 v 0, hexch] at h1
      simpa using h1
    exact ⟨hu, hw, hexch⟩
  · rintro ⟨hu, hw, hexch⟩
    ext q
    refine Quotient.inductionOn q fun x => ?_
    change (tfMap hk ha hb hba).vertexOf (g.1.1 x) = (tfMap hk ha hb hba).vertexOf x
    rw [tfMap_vertexOf_eq_iff]
    obtain ⟨⟨pt, v, cl⟩, rfl⟩ := (threeFaceCornerEquiv a b).symm.surjective x
    rw [hreal.2.2.2.2.1 pt v cl, Equiv.apply_symm_apply, hexch, hu, hw]
    rcases (show pt = 0 ∨ pt = 1 from by fin_cases pt <;> simp) with rfl | rfl <;> simp

/-- Exact vertex group isomorphism `M₀.R_V ≃* (Fin 2 → G) ⋊ S₂`. -/
noncomputable def tfMap_rVEquiv :
    (tfMap hk ha hb hba).R_V ≃*
      ((Fin 2 → tfG a b) ⋊[permActFull (Fin 2) (tfG a b)] Equiv.Perm (Fin 2)) :=
  (QuotientGroup.quotientKerEquivRange (tfMap hk ha hb hba).projV).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (tfMap_projV_ker_eq hk ha hb hba)).trans
      (QuotientGroup.quotientKerEquivOfSurjective (tfVertHom hk ha hb hba)
        (tfVertHom_surjective hk ha hb hba)))

/-- The isomorphism `Multiplicative (ZMod 3) ≃* alternatingGroup (Fin 3)` sends each
exponent to the corresponding power of `rhoFin3`. -/
def rhoZMod3Equiv : Multiplicative (ZMod 3) ≃* alternatingGroup (Fin 3) where
  toFun z := ⟨rhoFin3 ^ (Multiplicative.toAdd z).val, by
    rw [Equiv.Perm.mem_alternatingGroup, map_pow]
    have hsg : Equiv.Perm.sign rhoFin3 = 1 := by decide
    rw [hsg, one_pow]⟩
  invFun σ :=
    if σ.1 = 1 then Multiplicative.ofAdd 0
    else if σ.1 = rhoFin3 then Multiplicative.ofAdd 1
    else Multiplicative.ofAdd 2
  left_inv z := by
    have h3 : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := fun t => by
      fin_cases t
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases h3 (Multiplicative.toAdd z) with h | h | h
    · have hz : z = Multiplicative.ofAdd 0 := Multiplicative.toAdd.injective h
      subst hz; decide
    · have hz : z = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h
      subst hz; decide
    · have hz : z = Multiplicative.ofAdd 2 := Multiplicative.toAdd.injective h
      subst hz; decide
  right_inv σ := by
    have h3 : σ.1 = 1 ∨ σ.1 = rhoFin3 ∨ σ.1 = rhoFin3 ^ 2 := by
      have hsg := Equiv.Perm.mem_alternatingGroup.mp σ.2
      have hall : ∀ p : Equiv.Perm (Fin 3),
          Equiv.Perm.sign p = 1 → p = 1 ∨ p = rhoFin3 ∨ p = rhoFin3 ^ 2 := by decide
      exact hall σ.1 hsg
    apply Subtype.ext
    rcases h3 with h | h | h
    · simp [h]
    · have hne : rhoFin3 ≠ 1 := by decide
      simp [h, hne]; decide
    · have hne1 : rhoFin3 ^ 2 ≠ 1 := by decide
      have hne2 : rhoFin3 ^ 2 ≠ rhoFin3 := by decide
      simp [h, hne1, hne2]; decide
  map_mul' z₁ z₂ := by
    apply Subtype.ext
    change rhoFin3 ^ (Multiplicative.toAdd z₁ + Multiplicative.toAdd z₂).val =
      rhoFin3 ^ (Multiplicative.toAdd z₁).val * rhoFin3 ^ (Multiplicative.toAdd z₂).val
    generalize Multiplicative.toAdd z₁ = x; generalize Multiplicative.toAdd z₂ = y
    fin_cases x <;> fin_cases y <;> decide

/-- Exact corner kernel isomorphism `M₀.H₃ ≃* Multiplicative (ZMod δ)`. -/
lemma tfMap_h3_iso :
    let G := tfG a b
    let δ : ℕ :=
      if ∃ χ : G →* Multiplicative (ZMod 3),
        χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 ∧
        χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1)
      then 1 else 3
    Nonempty ((tfMap hk ha hb hba).H₃ ≃* Multiplicative (ZMod δ)) ∧
    ((∃ χ : G →* Multiplicative (ZMod 3),
        χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 ∧
        χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1)) ↔
      ∀ g ∈ (tfVertHom hk ha hb hba).ker, tfPiHom hk ha hb hba g = 1) := by
  set M := tfMap hk ha hb hba
  set G := tfG a b
  have hpi_of_kerV : ∀ g ∈ (tfVertHom hk ha hb hba).ker,
      tfPiHom hk ha hb hba g ∈ alternatingGroup (Fin 3) := by
    intro g hg
    rcases (tfVertHom_eq_one_iff hk ha hb hba g).mp hg with ⟨_, _, he⟩
    rw [Equiv.Perm.mem_alternatingGroup]
    change Equiv.Perm.sign (tfDataOf hk ha hb hba g).π = 1
    rw [(tfDataOf_realizes hk ha hb hba g).1, he]; rfl
  have hpi_eq_iff : ∀ g₁ g₂ : M.rubikGroup,
      g₁ ∈ (tfVertHom hk ha hb hba).ker → g₂ ∈ (tfVertHom hk ha hb hba).ker →
      (g₁.1.1 = g₂.1.1 ↔ tfPiHom hk ha hb hba g₁ = tfPiHom hk ha hb hba g₂) := by
    intro g₁ g₂ h1 h2
    rcases (tfVertHom_eq_one_iff hk ha hb hba g₁).mp h1 with ⟨hu1, hw1, he1⟩
    rcases (tfVertHom_eq_one_iff hk ha hb hba g₂).mp h2 with ⟨hu2, hw2, he2⟩
    have hr1 := tfDataOf_realizes hk ha hb hba g₁
    have hr2 := tfDataOf_realizes hk ha hb hba g₂
    constructor
    · intro hc
      apply Equiv.ext; intro cl
      let v₀ : Fin k := ⟨0, odd_pos hk⟩
      have h := congrArg (fun p => (threeFaceCornerEquiv a b
        (p ((threeFaceCornerEquiv a b).symm (0, v₀, cl)))).2.2) hc
      rw [hr1.2.2.2.2.1 0 v₀ cl, hr2.2.2.2.2.1 0 v₀ cl, he1, he2] at h
      change (tfDataOf hk ha hb hba g₁).π cl = (tfDataOf hk ha hb hba g₂).π cl
      simpa using h
    · intro hπ
      apply Equiv.ext; intro x
      obtain ⟨⟨pt, v, cl⟩, rfl⟩ := (threeFaceCornerEquiv a b).symm.surjective x
      apply (threeFaceCornerEquiv a b).injective
      rw [hr1.2.2.2.2.1 pt v cl, hr2.2.2.2.2.1 pt v cl, he1, he2, hu1, hu2, hw1, hw2]
      change (if pt = 0 then (0, v, tfPiHom hk ha hb hba g₁ cl)
        else (1, v, tfPiHom hk ha hb hba g₁ cl)) =
        if pt = 0 then (0, v, tfPiHom hk ha hb hba g₂ cl)
        else (1, v, tfPiHom hk ha hb hba g₂ cl)
      rw [hπ]
  have hχ_iff :
      (∃ χ : G →* Multiplicative (ZMod 3),
        χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 ∧
        χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1)) ↔
      ∀ g ∈ (tfVertHom hk ha hb hba).ker, tfPiHom hk ha hb hba g = 1 := by
    constructor
    · rintro ⟨χ, hχa, hχb⟩ g hg
      rcases (tfVertHom_eq_one_iff hk ha hb hba g).mp hg with ⟨hu, hw, he⟩
      change (tfDataOf hk ha hb hba g).π = 1
      rw [(tfDataOf_realizes hk ha hb hba g).2.1 χ hχa hχb, he, hu, hw]; simp [threeFaceForcedPi]
    · intro htriv
      have hker_le : (tfVertHom hk ha hb hba).ker ≤ (tfPiHom hk ha hb hba).ker :=
        fun g hg => htriv g hg
      let eQ := QuotientGroup.quotientKerEquivOfSurjective (tfVertHom hk ha hb hba)
        (tfVertHom_surjective hk ha hb hba)
      let ψ : ((Fin 2 → G) ⋊[permActFull (Fin 2) G] Equiv.Perm (Fin 2)) →* Equiv.Perm (Fin 3) :=
        (QuotientGroup.lift (tfVertHom hk ha hb hba).ker (tfPiHom hk ha hb hba) hker_le).comp
          eQ.symm.toMonoidHom
      have hψ_comp : ∀ g, ψ (tfVertHom hk ha hb hba g) = tfPiHom hk ha hb hba g := by
        intro g
        have hq : eQ.symm (tfVertHom hk ha hb hba g) =
            QuotientGroup.mk' (tfVertHom hk ha hb hba).ker g :=
          eQ.injective (by rw [MulEquiv.apply_symm_apply]; rfl)
        dsimp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        rw [hq]; rfl
      have hψ_even : ∀ w : G, ψ (mkVertEl 1 w false) ∈ alternatingGroup (Fin 3) := by
        intro w
        rcases tfVertHom_surjective hk ha hb hba (mkVertEl 1 w false) with ⟨g, hg⟩
        rw [← hg, hψ_comp]
        rcases (tfVertHom_eq_iff hk ha hb hba g 1 w false).mp hg with ⟨_, _, he⟩
        rw [Equiv.Perm.mem_alternatingGroup]
        change Equiv.Perm.sign (tfDataOf hk ha hb hba g).π = 1
        rw [(tfDataOf_realizes hk ha hb hba g).1, he]; rfl
      let χA : G →* alternatingGroup (Fin 3) :=
        { toFun := fun w => ⟨ψ (mkVertEl 1 w false), hψ_even w⟩
          map_one' := by apply Subtype.ext; change ψ (mkVertEl 1 1 false) = 1; rw [mkVertEl_one, map_one]
          map_mul' := fun w₁ w₂ => by
            apply Subtype.ext
            change ψ (mkVertEl 1 (w₁ * w₂) false) = ψ (mkVertEl 1 w₁ false) * ψ (mkVertEl 1 w₂ false)
            rw [← map_mul, mkVertEl_mul]; simp }
      let χ : G →* Multiplicative (ZMod 3) := rhoZMod3Equiv.symm.toMonoidHom.comp χA
      refine ⟨χ, ?_, ?_⟩
      · apply rhoZMod3Equiv.injective
        rw [show rhoZMod3Equiv (χ ⟨a, Subgroup.subset_closure (by simp)⟩) =
          χA ⟨a, Subgroup.subset_closure (by simp)⟩ from Equiv.apply_symm_apply _ _]
        apply Subtype.ext
        rcases tfGen_12_data hk ha hb hba with ⟨hu, hw, he, hπ⟩
        have h12 : tfVertHom hk ha hb hba (tfGen hk ha hb hba 1 * tfGen hk ha hb hba 2) =
            mkVertEl 1 ⟨a, tfMatching_mem 1⟩ false :=
          (tfVertHom_eq_iff hk ha hb hba _ _ _ _).mpr ⟨hu, hw, he⟩
        change ψ (mkVertEl 1 ⟨a, tfMatching_mem 1⟩ false) = rhoFin3 ^ (1 : ZMod 3).val
        rw [← h12, hψ_comp]; change (tfDataOf hk ha hb hba _).π = _; rw [hπ]; decide
      · apply rhoZMod3Equiv.injective
        rw [show rhoZMod3Equiv (χ ⟨b, Subgroup.subset_closure (by simp)⟩) =
          χA ⟨b, Subgroup.subset_closure (by simp)⟩ from Equiv.apply_symm_apply _ _]
        have hinv : χA ⟨b⁻¹, Subgroup.inv_mem _ (tfMatching_mem 2)⟩ =
            rhoZMod3Equiv (Multiplicative.ofAdd 1) := by
          apply Subtype.ext
          rcases tfGen_01_data hk ha hb hba with ⟨hu, hw, he, hπ⟩
          have h01 : tfVertHom hk ha hb hba (tfGen hk ha hb hba 0 * tfGen hk ha hb hba 1) =
              mkVertEl 1 ⟨b⁻¹, Subgroup.inv_mem _ (tfMatching_mem 2)⟩ false :=
            (tfVertHom_eq_iff hk ha hb hba _ _ _ _).mpr ⟨hu, hw, he⟩
          change ψ (mkVertEl 1 ⟨b⁻¹, Subgroup.inv_mem _ (tfMatching_mem 2)⟩ false) =
            rhoFin3 ^ (1 : ZMod 3).val
          rw [← h01, hψ_comp]; change (tfDataOf hk ha hb hba _).π = _; rw [hπ]; decide
        have hb_inv : (⟨b, Subgroup.subset_closure (by simp)⟩ : G) =
            (⟨b⁻¹, Subgroup.inv_mem _ (tfMatching_mem 2)⟩ : G)⁻¹ := by
          apply Subtype.ext; change b = (b⁻¹)⁻¹; simp
        rw [hb_inv, map_inv, hinv, ← map_inv]; rfl
  have hex_pre : ∀ x : M.H₃, ∃ g : M.rubikGroup,
      g ∈ (tfVertHom hk ha hb hba).ker ∧ M.projC g = x.1.1 := by
    rintro ⟨⟨c, ⟨g, hg⟩⟩, hker⟩
    refine ⟨g, ?_, hg⟩
    rw [← tfMap_projV_ker_eq]
    have h1 : (M.projC_to_V ⟨c, ⟨g, hg⟩⟩).1 = 1 := congrArg Subtype.val hker
    have h2 : M.projV g = (M.projC_to_V ⟨c, ⟨g, hg⟩⟩).1 := by
      ext q; refine Quotient.inductionOn' q fun d => ?_
      change Quotient.mk'' (g.1.1 d) = Quotient.mk'' (c d)
      have hc : g.1.1 = c := hg
      rw [hc]
    exact h2.trans h1
  let Φ : M.H₃ →* alternatingGroup (Fin 3) :=
    { toFun := fun x =>
        ⟨tfPiHom hk ha hb hba (Classical.choose (hex_pre x)),
          hpi_of_kerV _ (Classical.choose_spec (hex_pre x)).1⟩
      map_one' := by
        apply Subtype.ext
        have hsp := Classical.choose_spec (hex_pre 1)
        have h1 : (Classical.choose (hex_pre 1)).1.1 = (1 : M.rubikGroup).1.1 := hsp.2
        exact (hpi_eq_iff _ 1 hsp.1 (Subgroup.one_mem _)).mp h1 |>.trans (map_one _)
      map_mul' := fun x y => by
        apply Subtype.ext
        have hx := Classical.choose_spec (hex_pre x)
        have hy := Classical.choose_spec (hex_pre y)
        have hxy := Classical.choose_spec (hex_pre (x * y))
        have hmul : (Classical.choose (hex_pre (x * y))).1.1 =
            (Classical.choose (hex_pre x) * Classical.choose (hex_pre y)).1.1 := by
          change M.projC (Classical.choose (hex_pre (x * y))) =
            M.projC (Classical.choose (hex_pre x)) * M.projC (Classical.choose (hex_pre y))
          rw [hxy.2, hx.2, hy.2]; rfl
        have hpi := (hpi_eq_iff _ _ hxy.1 (Subgroup.mul_mem _ hx.1 hy.1)).mp hmul
        exact hpi.trans (map_mul _ _ _) }
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    have hx := Classical.choose_spec (hex_pre x)
    have hy := Classical.choose_spec (hex_pre y)
    have hpi : tfPiHom hk ha hb hba (Classical.choose (hex_pre x)) =
        tfPiHom hk ha hb hba (Classical.choose (hex_pre y)) := congrArg Subtype.val hxy
    have hc : (Classical.choose (hex_pre x)).1.1 = (Classical.choose (hex_pre y)).1.1 :=
      (hpi_eq_iff _ _ hx.1 hy.1).mpr hpi
    apply Subtype.ext; apply Subtype.ext
    exact hx.2.symm.trans (hc.trans hy.2)
  refine ⟨?_, hχ_iff⟩
  by_cases hχ : ∃ χ : G →* Multiplicative (ZMod 3),
      χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 ∧
      χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1)
  · have hδ : (if ∃ χ : G →* Multiplicative (ZMod 3),
        χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 ∧
        χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1)
        then 1 else 3) = 1 := by simp only [hχ, ↓reduceIte]
    have htriv : ∀ x : M.H₃, x = 1 := by
      intro x
      apply hΦ_inj; rw [map_one]; apply Subtype.ext
      exact hχ_iff.mp hχ _ (Classical.choose_spec (hex_pre x)).1
    have h1 : Nonempty (M.H₃ ≃* Multiplicative (ZMod 1)) := ⟨{
      toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun x => (htriv x).symm
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => (mul_one (1 : Multiplicative (ZMod 1))).symm }⟩
    exact (congrArg (fun n => Nonempty (M.H₃ ≃* Multiplicative (ZMod n))) hδ).mpr h1
  · have hδ : (if ∃ χ : G →* Multiplicative (ZMod 3),
        χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 ∧
        χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1)
        then 1 else 3) = 3 := by simp only [hχ, ↓reduceIte]
    have hne : ∃ g ∈ (tfVertHom hk ha hb hba).ker, tfPiHom hk ha hb hba g ≠ 1 := by
      by_contra hall; push Not at hall; exact hχ (hχ_iff.mpr hall)
    rcases hne with ⟨g₀, hg₀, hpi₀⟩
    have hx₀ : ⟨M.projC g₀, ⟨g₀, rfl⟩⟩ ∈ M.H₃ := by
      rw [← tfMap_projV_ker_eq] at hg₀
      apply Subtype.ext
      have h2 : (M.projC_to_V ⟨M.projC g₀, ⟨g₀, rfl⟩⟩).1 = M.projV g₀ := by
        ext q; exact Quotient.inductionOn' q fun _ => rfl
      exact h2.trans hg₀
    have hΦx₀ : Φ ⟨⟨M.projC g₀, ⟨g₀, rfl⟩⟩, hx₀⟩ ≠ 1 := by
      intro h1
      have hsp := Classical.choose_spec (hex_pre ⟨⟨M.projC g₀, ⟨g₀, rfl⟩⟩, hx₀⟩)
      have hpi_eq := (hpi_eq_iff _ _ hsp.1 hg₀).mp hsp.2
      exact hpi₀ (hpi_eq.symm.trans (congrArg Subtype.val h1))
    have hcard_alt : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [← Nat.card_congr rhoZMod3Equiv.toEquiv, Nat.card_eq_fintype_card,
        Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    have hdvd : Nat.card Φ.range ∣ 3 := by
      have hsub := Subgroup.card_subgroup_dvd_card Φ.range
      rw [hcard_alt] at hsub
      exact hsub
    have hgt1 : 1 < Nat.card Φ.range := by
      have h1 : (1 : Φ.range) ≠ ⟨Φ ⟨⟨M.projC g₀, ⟨g₀, rfl⟩⟩, hx₀⟩, ⟨_, rfl⟩⟩ := fun h =>
        hΦx₀ (congrArg Subtype.val h).symm
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff.mpr ⟨1, _, h1⟩
    have hcard_range : Nat.card Φ.range = 3 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h <;> omega
    have hΦ_surj : Function.Surjective Φ := by
      intro y
      have htop : Φ.range = ⊤ := Subgroup.eq_top_of_card_eq Φ.range (hcard_range.trans hcard_alt.symm)
      have hy : y ∈ Φ.range := by rw [htop]; trivial
      exact hy
    have h3 : Nonempty (M.H₃ ≃* Multiplicative (ZMod 3)) :=
      ⟨(MulEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).trans rhoZMod3Equiv.symm⟩
    exact (congrArg (fun n => Nonempty (M.H₃ ≃* Multiplicative (ZMod n))) hδ).mpr h3

/-! ## §8: Edge and Side Freedom on `J = ker(tfPiHom)` -/

/-- The subgroup `J = ker(tfPiHom)` of moves fixing matching names and corner labels. -/
noncomputable def tfJ : Subgroup (tfMap hk ha hb hba).rubikGroup :=
  (tfPiHom hk ha hb hba).ker

lemma tfJ_exch_false (g : tfJ hk ha hb hba) : (tfDataOf hk ha hb hba g.1).exch = false := by
  have hpi : (tfDataOf hk ha hb hba g.1).π = 1 := g.2
  have hsg := (tfDataOf_realizes hk ha hb hba g.1).1
  rw [hpi, map_one] at hsg
  cases he : (tfDataOf hk ha hb hba g.1).exch
  · rfl
  · simp [he] at hsg

/-- Vertex projection `J → G × G` on `J = ker(tfPiHom)`. -/
noncomputable def tfJVert : tfJ hk ha hb hba →* tfG a b × tfG a b where
  toFun g := ((tfDataOf hk ha hb hba g.1).u, (tfDataOf hk ha hb hba g.1).w)
  map_one' := by simp [tfDataOf_one]
  map_mul' g₁ g₂ := by
    have he₂ := tfJ_exch_false hk ha hb hba g₂
    simp only [Subgroup.coe_mul, tfDataOf_mul, TFData.mul, he₂, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- Edge-and-side projection `J → (Fin 3 → G) × ZeroSum (Fin 3) 2` on `J = ker(tfPiHom)`. -/
noncomputable def tfJEdge :
    tfJ hk ha hb hba →* (Fin 3 → tfG a b) × ZeroSum (Fin 3) 2 where
  toFun g :=
    ((tfDataOf hk ha hb hba g.1).y,
      ⟨fun j => Multiplicative.ofAdd ((tfDataOf hk ha hb hba g.1).flip j), by
        change ∑ j : Fin 3, (tfDataOf hk ha hb hba g.1).flip j = 0
        exact (tfDataOf_realizes hk ha hb hba g.1).2.2.2.1⟩)
  map_one' := by
    apply Prod.ext
    · funext j; simp [tfDataOf_one]
    · apply Subtype.ext; funext j; simp [tfDataOf_one]
  map_mul' g₁ g₂ := by
    have hπ₂ : (tfDataOf hk ha hb hba g₂.1).π = 1 := g₂.2
    apply Prod.ext
    · funext j; simp [tfDataOf_mul, TFData.mul, hπ₂]
    · apply Subtype.ext; funext j
      change Multiplicative.ofAdd ((tfDataOf hk ha hb hba (g₁.1 * g₂.1)).flip j) =
        Multiplicative.ofAdd ((tfDataOf hk ha hb hba g₁.1).flip j) *
        Multiplicative.ofAdd ((tfDataOf hk ha hb hba g₂.1).flip j)
      rw [tfDataOf_mul]; simp [TFData.mul, hπ₂, ofAdd_add]

lemma tfJ_conj_mem (r : (tfMap hk ha hb hba).rubikGroup) (g : tfJ hk ha hb hba) :
    r * g.1 * r⁻¹ ∈ tfJ hk ha hb hba := by
  change tfPiHom hk ha hb hba (r * g.1 * r⁻¹) = 1
  rw [map_mul, map_mul, map_inv, g.2, mul_one, mul_inv_cancel]

lemma tfJ_conj_data (r : (tfMap hk ha hb hba).rubikGroup) (g : tfJ hk ha hb hba) :
    let dr := tfDataOf hk ha hb hba r
    let dg := tfDataOf hk ha hb hba g.1
    let dc := tfDataOf hk ha hb hba (r * g.1 * r⁻¹)
    (∀ j : Fin 3, dc.y (dr.π j) = dr.y j * dg.y j * (dr.y j)⁻¹) ∧
    (∀ j : Fin 3, dc.flip (dr.π j) = dg.flip j) := by
  suffices ∀ c : (tfMap hk ha hb hba).rubikGroup, c * r = r * g.1 →
      (∀ j : Fin 3, (tfDataOf hk ha hb hba c).y ((tfDataOf hk ha hb hba r).π j) =
        (tfDataOf hk ha hb hba r).y j * (tfDataOf hk ha hb hba g.1).y j *
          ((tfDataOf hk ha hb hba r).y j)⁻¹) ∧
      (∀ j : Fin 3, (tfDataOf hk ha hb hba c).flip ((tfDataOf hk ha hb hba r).π j) =
        (tfDataOf hk ha hb hba g.1).flip j) by
    exact this (r * g.1 * r⁻¹) (by group)
  intro c hmul
  have hdata := congrArg (tfDataOf hk ha hb hba) hmul
  rw [tfDataOf_mul, tfDataOf_mul] at hdata
  set dr := tfDataOf hk ha hb hba r
  set dg := tfDataOf hk ha hb hba g.1
  set dc := tfDataOf hk ha hb hba c
  have hπg : dg.π = 1 := g.2
  have hy_eq : ∀ j : Fin 3, dc.y (dr.π j) * dr.y j = dr.y j * dg.y j := fun j => by
    have h := congrFun (congrArg TFData.y hdata) j
    simpa [TFData.mul, hπg] using h
  have hf_eq : ∀ j : Fin 3, dc.flip (dr.π j) + dr.flip j = dr.flip j + dg.flip j := fun j => by
    have h := congrFun (congrArg TFData.flip hdata) j
    simpa [TFData.mul, hπg] using h
  refine ⟨fun j => eq_mul_inv_of_mul_eq (hy_eq j), fun j => ?_⟩
  have h := hf_eq j
  rw [add_comm (dr.flip j)] at h
  exact add_right_cancel h

lemma tfJ_sq_mem (i : Fin 3) : tfGen hk ha hb hba i ^ 2 ∈ tfJ hk ha hb hba := by
  change tfPiHom hk ha hb hba (tfGen hk ha hb hba i ^ 2) = 1
  rw [map_pow, tfPiHom_tfGen]
  fin_cases i <;> decide

lemma tfJ_sq_edge (i : Fin 3) :
    tfJEdge hk ha hb hba ⟨tfGen hk ha hb hba i ^ 2, tfJ_sq_mem hk ha hb hba i⟩ =
      (fun j => if j = i ∨ j = i + 1 then ⟨tfReturn a b i, tfReturn_mem i⟩ else 1, 1) := by
  have hsq : tfGen hk ha hb hba i ^ 2 = tfGen hk ha hb hba i * tfGen hk ha hb hba i := pow_two _
  have hdata : tfDataOf hk ha hb hba (tfGen hk ha hb hba i ^ 2) =
      (tfDataOf hk ha hb hba (tfGen hk ha hb hba i)).mul
        (tfDataOf hk ha hb hba (tfGen hk ha hb hba i)) := by
    rw [hsq, tfDataOf_mul]
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
  apply Prod.ext
  · funext j
    change (tfDataOf hk ha hb hba (tfGen hk ha hb hba i ^ 2)).y j = _
    rw [hdata, tfDataOf_tfGen]
    dsimp only [TFData.mul]
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
      simp [tFin3, Equiv.swap_apply_def]
  · apply Subtype.ext; funext j
    change Multiplicative.ofAdd ((tfDataOf hk ha hb hba (tfGen hk ha hb hba i ^ 2)).flip j) =
      Multiplicative.ofAdd 0
    rw [hdata, tfDataOf_tfGen]
    dsimp only [TFData.mul]
    congr 1
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
      decide

lemma tfG_eq_closure_q0_q1 :
    Subgroup.closure ({(⟨tfReturn a b 0, tfReturn_mem 0⟩ : tfG a b),
      ⟨tfReturn a b 1, tfReturn_mem 1⟩} : Set (tfG a b)) = ⊤ := by
  set H := Subgroup.closure ({(⟨tfReturn a b 0, tfReturn_mem 0⟩ : tfG a b),
    ⟨tfReturn a b 1, tfReturn_mem 1⟩} : Set (tfG a b))
  have hq0 : (⟨a⁻¹, Subgroup.inv_mem _ (tfMatching_mem 1)⟩ : tfG a b) ∈ H :=
    Subgroup.subset_closure (by simp [tfReturn_zero])
  have haH : (⟨a, tfMatching_mem 1⟩ : tfG a b) ∈ H := by
    have : (⟨a, tfMatching_mem 1⟩ : tfG a b) =
        (⟨a⁻¹, Subgroup.inv_mem _ (tfMatching_mem 1)⟩ : tfG a b)⁻¹ := by
      apply Subtype.ext; simp
    rw [this]; exact Subgroup.inv_mem _ hq0
  have hq1 : (⟨b⁻¹ * a, Subgroup.mul_mem _ (Subgroup.inv_mem _ (tfMatching_mem 2))
      (tfMatching_mem 1)⟩ : tfG a b) ∈ H :=
    Subgroup.subset_closure (by simp [tfReturn_one])
  have hbH : (⟨b, tfMatching_mem 2⟩ : tfG a b) ∈ H := by
    have : (⟨b, tfMatching_mem 2⟩ : tfG a b) =
        ⟨a, tfMatching_mem 1⟩ *
          (⟨b⁻¹ * a, Subgroup.mul_mem _ (Subgroup.inv_mem _ (tfMatching_mem 2))
            (tfMatching_mem 1)⟩ : tfG a b)⁻¹ := by
      apply Subtype.ext; change b = a * (b⁻¹ * a)⁻¹; group
    rw [this]; exact Subgroup.mul_mem _ haH (Subgroup.inv_mem _ hq1)
  have hmem : ∀ (x : Equiv.Perm (Fin k)) (hx : x ∈ tfG a b), (⟨x, hx⟩ : tfG a b) ∈ H := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem z hz =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz
      · subst z; exact haH
      · subst z; exact hbH
    | one => exact Subgroup.one_mem _
    | mul x₁ x₂ hx₁ hx₂ ih₁ ih₂ => exact Subgroup.mul_mem _ ih₁ ih₂
    | inv x hx ih => exact Subgroup.inv_mem _ ih
  exact eq_top_iff.mpr fun ⟨x, hx⟩ _ => hmem x hx

include hk ha hb in
lemma tfG_ab_pow_k (g : tfG a b) : (Abelianization.of g) ^ k = 1 := by
  rcases g with ⟨x, hx⟩
  induction hx using Subgroup.closure_induction with
  | mem z hz =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz
    · subst z
      rw [← map_pow]
      have ha_k : (⟨a, tfMatching_mem 1⟩ : tfG a b) ^ k = 1 := by
        apply Subtype.ext; exact isFullCycle_pow_card (odd_pos hk) ha
      rw [ha_k, map_one]
    · subst z
      rw [← map_pow]
      have hb_k : (⟨b, tfMatching_mem 2⟩ : tfG a b) ^ k = 1 := by
        apply Subtype.ext; exact isFullCycle_pow_card (odd_pos hk) hb
      rw [hb_k, map_one]
  | one => rw [show (⟨1, Subgroup.one_mem _⟩ : tfG a b) = 1 from rfl, map_one, one_pow]
  | mul x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
    change (Abelianization.of ((⟨x₁, hx₁⟩ : tfG a b) * ⟨x₂, hx₂⟩)) ^ k = 1
    rw [map_mul, mul_pow, ih₁, ih₂, one_mul]
  | inv x hx ih =>
    change (Abelianization.of ((⟨x, hx⟩ : tfG a b)⁻¹)) ^ k = 1
    rw [map_inv, inv_pow, ih, inv_one]

/-- §8 part 1: `tfJEdge : J → (Fin 3 → G) × ZeroSum (Fin 3) 2` is surjective. -/
lemma tfJEdge_surjective : Function.Surjective (tfJEdge hk ha hb hba) := by
  set G := tfG a b
  set Rng := (tfJEdge hk ha hb hba).range
  let q0 : G := ⟨tfReturn a b 0, tfReturn_mem 0⟩
  let q1 : G := ⟨tfReturn a b 1, tfReturn_mem 1⟩
  let s0 : tfJ hk ha hb hba := ⟨tfGen hk ha hb hba 0 ^ 2, tfJ_sq_mem hk ha hb hba 0⟩
  let s1 : tfJ hk ha hb hba := ⟨tfGen hk ha hb hba 1 ^ 2, tfJ_sq_mem hk ha hb hba 1⟩
  have hs0 := tfJ_sq_edge hk ha hb hba 0
  have hs1 := tfJ_sq_edge hk ha hb hba 1
  -- Step 1: (1, g, 1) with flip = 1 is in Rng for all g with Abelianization.of g = 1
  have hsingle1_comm : ∀ g : G, Abelianization.of g = 1 →
      ((fun j : Fin 3 => if j = 1 then g else 1), (1 : ZeroSum (Fin 3) 2)) ∈ Rng := by
    let N : Subgroup G :=
      { carrier := {g | ((fun j : Fin 3 => if j = 1 then g else 1), (1 : ZeroSum (Fin 3) 2)) ∈ Rng}
        one_mem' := by
          change ((fun j : Fin 3 => if j = 1 then (1 : G) else 1), (1 : ZeroSum (Fin 3) 2)) ∈ Rng
          have h1 : ((fun j : Fin 3 => if j = 1 then (1 : G) else 1), (1 : ZeroSum (Fin 3) 2)) = 1 := by
            apply Prod.ext
            · funext j; simp
            · rfl
          rw [h1]; exact Subgroup.one_mem Rng
        mul_mem' := fun {x y} hx hy => by
          change ((fun j : Fin 3 => if j = 1 then x * y else 1), (1 : ZeroSum (Fin 3) 2)) ∈ Rng
          have hmul : ((fun j : Fin 3 => if j = 1 then x * y else 1), (1 : ZeroSum (Fin 3) 2)) =
              ((fun j : Fin 3 => if j = 1 then x else 1), 1) *
              ((fun j : Fin 3 => if j = 1 then y else 1), 1) := by
            apply Prod.ext
            · funext j; by_cases hj : j = 1 <;> simp [hj]
            · simp
          rw [hmul]; exact Subgroup.mul_mem _ hx hy
        inv_mem' := fun {x} hx => by
          change ((fun j : Fin 3 => if j = 1 then x⁻¹ else 1), (1 : ZeroSum (Fin 3) 2)) ∈ Rng
          have hinv : ((fun j : Fin 3 => if j = 1 then x⁻¹ else 1), (1 : ZeroSum (Fin 3) 2)) =
              ((fun j : Fin 3 => if j = 1 then x else 1), 1)⁻¹ := by
            apply Prod.ext
            · funext j; by_cases hj : j = 1 <;> simp [hj]
            · simp
          rw [hinv]; exact Subgroup.inv_mem _ hx }
    have hN_norm : N.Normal := by
      constructor
      intro n hn g
      have hg_slot1 : ∃ w : tfJ hk ha hb hba, (tfJEdge hk ha hb hba w).1 1 = g := by
        have hmem : g ∈ Subgroup.closure ({q0, q1} : Set G) := by
          rw [tfG_eq_closure_q0_q1]; trivial
        induction hmem using Subgroup.closure_induction with
        | mem z hz =>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · exact ⟨s0, by rw [hs0]; simp [q0]⟩
          · exact ⟨s1, by rw [hs1]; simp [q1]⟩
        | one => exact ⟨1, by simp⟩
        | mul x₁ x₂ _ _ ih₁ ih₂ =>
          rcases ih₁ with ⟨w₁, hw₁⟩; rcases ih₂ with ⟨w₂, hw₂⟩
          exact ⟨w₁ * w₂, by simp [map_mul, hw₁, hw₂]⟩
        | inv x _ ih =>
          rcases ih with ⟨w, hw⟩
          exact ⟨w⁻¹, by simp [map_inv, hw]⟩
      rcases hg_slot1 with ⟨w, hw⟩
      rcases hn with ⟨u, hu⟩
      refine ⟨w * u * w⁻¹, ?_⟩
      rw [map_mul, map_mul, map_inv, hu]
      apply Prod.ext
      · funext j; by_cases hj : j = 1
        · subst hj; simp [hw]
        · simp [hj]
      · simp
    have hq01_mem : q0 * q1 * q0⁻¹ * q1⁻¹ ∈ N := by
      refine ⟨s0 * s1 * s0⁻¹ * s1⁻¹, ?_⟩
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hs0, hs1]
      apply Prod.ext
      · funext j; fin_cases j <;> simp [q0, q1]
      · simp
    intro g hg
    exact mem_normal_of_two_gen_comm q0 q1 tfG_eq_closure_q0_q1 N hq01_mem hg
  -- Conjugating any element of Rng by r_i permutes coordinates by tFin3 i (up to inner conj in G)
  have hconj_rng : ∀ (i : Fin 3) (y : Fin 3 → G) (fl : ZeroSum (Fin 3) 2),
      (y, fl) ∈ Rng →
      ∃ c : Fin 3 → G,
        ((fun j => c j * y (tFin3 i j) * (c j)⁻¹),
          ⟨fun j => fl.1 (tFin3 i j), by
            change ∑ j : Fin 3, Multiplicative.toAdd (fl.1 (tFin3 i j)) = 0
            rw [Equiv.sum_comp (tFin3 i) (fun j => Multiplicative.toAdd (fl.1 j))]; exact fl.2⟩) ∈ Rng := by
    intro i y fl ⟨g, hg⟩
    let r := tfGen hk ha hb hba i
    have hπr : (tfDataOf hk ha hb hba r).π = tFin3 i := by rw [tfDataOf_tfGen]
    have ht_inv : ∀ j : Fin 3, tFin3 i (tFin3 i j) = j := by
      intro j; fin_cases i <;> fin_cases j <;> decide
    rcases tfJ_conj_data hk ha hb hba r g with ⟨hyc, hfc⟩
    refine ⟨fun j => (tfDataOf hk ha hb hba r).y (tFin3 i j),
      ⟨⟨r * g.1 * r⁻¹, tfJ_conj_mem hk ha hb hba r g⟩, ?_⟩⟩
    apply Prod.ext
    · funext j
      have h1 := hyc (tFin3 i j)
      rw [hπr, ht_inv] at h1
      change (tfDataOf hk ha hb hba (r * g.1 * r⁻¹)).y j = _
      rw [h1]
      have hy_eq : (tfDataOf hk ha hb hba g.1).y (tFin3 i j) = y (tFin3 i j) :=
        congrFun (congrArg Prod.fst hg) (tFin3 i j)
      rw [hy_eq]
    · apply Subtype.ext; funext j
      have h1 := hfc (tFin3 i j)
      rw [hπr, ht_inv] at h1
      change Multiplicative.ofAdd ((tfDataOf hk ha hb hba (r * g.1 * r⁻¹)).flip j) = _
      rw [h1]
      exact congrFun (congrArg Subtype.val (congrArg Prod.snd hg)) (tFin3 i j)
  -- Step 2: All pure commutator tuples are in Rng
  have hsingle_comm : ∀ (i₀ : Fin 3) (g : G), Abelianization.of g = 1 →
      ((fun j : Fin 3 => if j = i₀ then g else 1), (1 : ZeroSum (Fin 3) 2)) ∈ Rng := by
    intro i₀ g hg
    have hfin3 : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 := by fin_cases i₀ <;> simp
    rcases hfin3 with rfl | rfl | rfl
    · rcases hsingle1_comm g hg with ⟨u, hu⟩
      let r0 := tfGen hk ha hb hba 0
      rcases tfJ_conj_data hk ha hb hba r0 u with ⟨hyc, hfc⟩
      refine ⟨⟨r0 * u.1 * r0⁻¹, tfJ_conj_mem hk ha hb hba r0 u⟩, ?_⟩
      apply Prod.ext
      · funext j
        have hπ : (tfDataOf hk ha hb hba r0).π = tFin3 0 := by rw [tfDataOf_tfGen]
        have hyr : (tfDataOf hk ha hb hba r0).y = fun t => if t = 0 then q0 else 1 := by
          rw [tfDataOf_tfGen]
        have hyu : ∀ t, (tfDataOf hk ha hb hba u.1).y t = if t = 1 then g else 1 :=
          fun t => congrFun (congrArg Prod.fst hu) t
        have hstep := hyc (tFin3 0 j)
        rw [hπ, show tFin3 0 (tFin3 0 j) = j from by fin_cases j <;> decide, hyr, hyu] at hstep
        change (tfDataOf hk ha hb hba (r0 * u.1 * r0⁻¹)).y j = _
        rw [hstep]
        fin_cases j <;> simp [tFin3, Equiv.swap_apply_def]
      · apply Subtype.ext; funext j
        have hπ : (tfDataOf hk ha hb hba r0).π = tFin3 0 := by rw [tfDataOf_tfGen]
        have hfu : ∀ t, (tfDataOf hk ha hb hba u.1).flip t = 0 := fun t => by
          exact Multiplicative.ofAdd.injective (congrFun (congrArg Subtype.val (congrArg Prod.snd hu)) t)
        have hstep := hfc (tFin3 0 j)
        rw [hπ, show tFin3 0 (tFin3 0 j) = j from by fin_cases j <;> decide, hfu] at hstep
        change Multiplicative.ofAdd ((tfDataOf hk ha hb hba (r0 * u.1 * r0⁻¹)).flip j) =
          Multiplicative.ofAdd 0
        rw [hstep]
    · exact hsingle1_comm g hg
    · have hg' : Abelianization.of (q1⁻¹ * g * q1) = 1 := by simp [map_mul, map_inv, hg]
      rcases hsingle1_comm (q1⁻¹ * g * q1) hg' with ⟨u, hu⟩
      let r1 := tfGen hk ha hb hba 1
      rcases tfJ_conj_data hk ha hb hba r1 u with ⟨hyc, hfc⟩
      refine ⟨⟨r1 * u.1 * r1⁻¹, tfJ_conj_mem hk ha hb hba r1 u⟩, ?_⟩
      apply Prod.ext
      · funext j
        have hπ : (tfDataOf hk ha hb hba r1).π = tFin3 1 := by rw [tfDataOf_tfGen]
        have hyr : (tfDataOf hk ha hb hba r1).y = fun t => if t = 1 then q1 else 1 := by
          rw [tfDataOf_tfGen]
        have hyu : ∀ t, (tfDataOf hk ha hb hba u.1).y t = if t = 1 then q1⁻¹ * g * q1 else 1 :=
          fun t => congrFun (congrArg Prod.fst hu) t
        have hstep := hyc (tFin3 1 j)
        rw [hπ, show tFin3 1 (tFin3 1 j) = j from by fin_cases j <;> decide, hyr, hyu] at hstep
        change (tfDataOf hk ha hb hba (r1 * u.1 * r1⁻¹)).y j = _
        rw [hstep]
        fin_cases j <;> simp [tFin3, Equiv.swap_apply_def, mul_assoc]
      · apply Subtype.ext; funext j
        have hπ : (tfDataOf hk ha hb hba r1).π = tFin3 1 := by rw [tfDataOf_tfGen]
        have hfu : ∀ t, (tfDataOf hk ha hb hba u.1).flip t = 0 := fun t => by
          exact Multiplicative.ofAdd.injective (congrFun (congrArg Subtype.val (congrArg Prod.snd hu)) t)
        have hstep := hfc (tFin3 1 j)
        rw [hπ, show tFin3 1 (tFin3 1 j) = j from by fin_cases j <;> decide, hfu] at hstep
        change Multiplicative.ofAdd ((tfDataOf hk ha hb hba (r1 * u.1 * r1⁻¹)).flip j) =
          Multiplicative.ofAdd 0
        rw [hstep]
  have hcomm_all : ∀ y : Fin 3 → G, (∀ j, Abelianization.of (y j) = 1) →
      (y, (1 : ZeroSum (Fin 3) 2)) ∈ Rng := by
    intro y hy
    have hprod : (y, (1 : ZeroSum (Fin 3) 2)) =
        ((fun j => if j = 0 then y 0 else 1), 1) *
        ((fun j => if j = 1 then y 1 else 1), 1) *
        ((fun j => if j = 2 then y 2 else 1), 1) := by
      apply Prod.ext
      · funext j; fin_cases j <;> simp
      · simp
    rw [hprod]
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _ (hsingle_comm 0 (y 0) (hy 0)) (hsingle_comm 1 (y 1) (hy 1)))
      (hsingle_comm 2 (y 2) (hy 2))
  have hab_mod : ∀ y₁ y₂ : Fin 3 → G, (y₁, (1 : ZeroSum (Fin 3) 2)) ∈ Rng →
      (∀ j, Abelianization.of (y₂ j) = Abelianization.of (y₁ j)) →
      (y₂, (1 : ZeroSum (Fin 3) 2)) ∈ Rng := by
    intro y₁ y₂ hy₁ hab
    have hdiff : ((fun j => y₂ j * (y₁ j)⁻¹), (1 : ZeroSum (Fin 3) 2)) ∈ Rng :=
      hcomm_all _ fun j => by simp [map_mul, map_inv, hab j]
    have heq : (y₂, (1 : ZeroSum (Fin 3) 2)) =
        ((fun j => y₂ j * (y₁ j)⁻¹), 1) * (y₁, 1) := by
      apply Prod.ext
      · funext j; simp
      · simp
    rw [heq]; exact Subgroup.mul_mem _ hdiff hy₁
  -- Step 3: For every g : G, all three pairs (g, g, 1), (g, 1, g), (1, g, g) are in Rng with flip = 1
  have hpair_mem : ∀ g : G,
      ((fun j : Fin 3 => if j = 0 ∨ j = 1 then g else 1), (1 : ZeroSum (Fin 3) 2)) ∈ Rng ∧
      ((fun j : Fin 3 => if j = 0 ∨ j = 2 then g else 1), (1 : ZeroSum (Fin 3) 2)) ∈ Rng ∧
      ((fun j : Fin 3 => if j = 1 ∨ j = 2 then g else 1), (1 : ZeroSum (Fin 3) 2)) ∈ Rng := by
    have hswap : ∀ (i : Fin 3) (y : Fin 3 → G), (y, (1 : ZeroSum (Fin 3) 2)) ∈ Rng →
        ((fun j => y (tFin3 i j)), (1 : ZeroSum (Fin 3) 2)) ∈ Rng := by
      intro i y hy
      rcases hconj_rng i y 1 hy with ⟨c, hc⟩
      have hfl : (⟨fun j => (1 : ZeroSum (Fin 3) 2).1 (tFin3 i j), by
          change ∑ j : Fin 3, Multiplicative.toAdd ((1 : ZeroSum (Fin 3) 2).1 (tFin3 i j)) = 0
          simp⟩ : ZeroSum (Fin 3) 2) = 1 := by
        apply Subtype.ext; funext j; rfl
      rw [hfl] at hc
      exact hab_mod _ _ hc fun j => by simp [map_mul, map_inv]
    intro g
    have hmem : g ∈ Subgroup.closure ({q0, q1} : Set G) := by
      rw [tfG_eq_closure_q0_q1]; trivial
    induction hmem using Subgroup.closure_induction with
    | mem z hz =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · have h01 : ((fun j : Fin 3 => if j = 0 ∨ j = 1 then q0 else 1), (1 : ZeroSum (Fin 3) 2)) ∈ Rng :=
          ⟨s0, hs0⟩
        refine ⟨h01, ?_, ?_⟩
        · convert hswap 1 _ h01 using 2; funext j; fin_cases j <;> simp [tFin3, Equiv.swap_apply_def]
        · convert hswap 2 _ h01 using 2; funext j; fin_cases j <;> simp [tFin3, Equiv.swap_apply_def]
      · have h12 : ((fun j : Fin 3 => if j = 1 ∨ j = 2 then q1 else 1), (1 : ZeroSum (Fin 3) 2)) ∈ Rng :=
          ⟨s1, hs1⟩
        refine ⟨?_, ?_, h12⟩
        · convert hswap 2 _ h12 using 2; funext j; fin_cases j <;> simp [tFin3, Equiv.swap_apply_def]
        · convert hswap 0 _ h12 using 2; funext j; fin_cases j <;> simp [tFin3, Equiv.swap_apply_def]
    | one =>
      have h1 : ((fun _ : Fin 3 => (1 : G)), (1 : ZeroSum (Fin 3) 2)) ∈ Rng := Subgroup.one_mem Rng
      refine ⟨by simpa using h1, by simpa using h1, by simpa using h1⟩
    | mul x₁ x₂ _ _ ih₁ ih₂ =>
      refine ⟨?_, ?_, ?_⟩
      · have hm : ((fun j : Fin 3 => if j = 0 ∨ j = 1 then x₁ * x₂ else 1), (1 : ZeroSum (Fin 3) 2)) =
            ((fun j => if j = 0 ∨ j = 1 then x₁ else 1), 1) *
            ((fun j => if j = 0 ∨ j = 1 then x₂ else 1), 1) := by
          apply Prod.ext; · funext j; by_cases hj : j = 0 ∨ j = 1 <;> simp [hj]
          · simp
        rw [hm]; exact Subgroup.mul_mem _ ih₁.1 ih₂.1
      · have hm : ((fun j : Fin 3 => if j = 0 ∨ j = 2 then x₁ * x₂ else 1), (1 : ZeroSum (Fin 3) 2)) =
            ((fun j => if j = 0 ∨ j = 2 then x₁ else 1), 1) *
            ((fun j => if j = 0 ∨ j = 2 then x₂ else 1), 1) := by
          apply Prod.ext; · funext j; by_cases hj : j = 0 ∨ j = 2 <;> simp [hj]
          · simp
        rw [hm]; exact Subgroup.mul_mem _ ih₁.2.1 ih₂.2.1
      · have hm : ((fun j : Fin 3 => if j = 1 ∨ j = 2 then x₁ * x₂ else 1), (1 : ZeroSum (Fin 3) 2)) =
            ((fun j => if j = 1 ∨ j = 2 then x₁ else 1), 1) *
            ((fun j => if j = 1 ∨ j = 2 then x₂ else 1), 1) := by
          apply Prod.ext; · funext j; by_cases hj : j = 1 ∨ j = 2 <;> simp [hj]
          · simp
        rw [hm]; exact Subgroup.mul_mem _ ih₁.2.2 ih₂.2.2
    | inv x _ ih =>
      refine ⟨?_, ?_, ?_⟩
      · have hi : ((fun j : Fin 3 => if j = 0 ∨ j = 1 then x⁻¹ else 1), (1 : ZeroSum (Fin 3) 2)) =
            ((fun j => if j = 0 ∨ j = 1 then x else 1), 1)⁻¹ := by
          apply Prod.ext; · funext j; by_cases hj : j = 0 ∨ j = 1 <;> simp [hj]
          · simp
        rw [hi]; exact Subgroup.inv_mem _ ih.1
      · have hi : ((fun j : Fin 3 => if j = 0 ∨ j = 2 then x⁻¹ else 1), (1 : ZeroSum (Fin 3) 2)) =
            ((fun j => if j = 0 ∨ j = 2 then x else 1), 1)⁻¹ := by
          apply Prod.ext; · funext j; by_cases hj : j = 0 ∨ j = 2 <;> simp [hj]
          · simp
        rw [hi]; exact Subgroup.inv_mem _ ih.2.1
      · have hi : ((fun j : Fin 3 => if j = 1 ∨ j = 2 then x⁻¹ else 1), (1 : ZeroSum (Fin 3) 2)) =
            ((fun j => if j = 1 ∨ j = 2 then x else 1), 1)⁻¹ := by
          apply Prod.ext; · funext j; by_cases hj : j = 1 ∨ j = 2 <;> simp [hj]
          · simp
        rw [hi]; exact Subgroup.inv_mem _ ih.2.2
  -- Step 4: Singletons via odd exponent of Abelianization G
  have hsingle_all : ∀ (i₀ : Fin 3) (g : G),
      ((fun j : Fin 3 => if j = i₀ then g else 1), (1 : ZeroSum (Fin 3) 2)) ∈ Rng := by
    intro i₀ g
    have ⟨m, hm⟩ := hk
    let h : G := g ^ (m + 1)
    have hsq : Abelianization.of (h * h) = Abelianization.of g := by
      rw [map_mul, map_pow, ← pow_add, show m + 1 + (m + 1) = k + 1 by omega,
        pow_succ, tfG_ab_pow_k hk ha hb g, one_mul]
    rcases hpair_mem h with ⟨h01, h02, h12⟩
    have hfin3 : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 := by fin_cases i₀ <;> simp
    rcases hfin3 with rfl | rfl | rfl
    · have hcomb : ((fun j : Fin 3 => (if j = 0 ∨ j = 1 then h else 1) *
          (if j = 0 ∨ j = 2 then h else 1) * (if j = 1 ∨ j = 2 then h else 1)⁻¹),
          (1 : ZeroSum (Fin 3) 2)) ∈ Rng := by
        convert Subgroup.mul_mem _ (Subgroup.mul_mem _ h01 h02) (Subgroup.inv_mem _ h12) using 1
        apply Prod.ext
        · rfl
        · simp
      refine hab_mod _ _ hcomb ?_
      intro j; fin_cases j <;> simp [hsq]
    · have hcomb : ((fun j : Fin 3 => (if j = 0 ∨ j = 1 then h else 1) *
          (if j = 1 ∨ j = 2 then h else 1) * (if j = 0 ∨ j = 2 then h else 1)⁻¹),
          (1 : ZeroSum (Fin 3) 2)) ∈ Rng := by
        convert Subgroup.mul_mem _ (Subgroup.mul_mem _ h01 h12) (Subgroup.inv_mem _ h02) using 1
        apply Prod.ext
        · rfl
        · simp
      refine hab_mod _ _ hcomb ?_
      intro j; fin_cases j <;> simp [hsq]
    · have hcomb : ((fun j : Fin 3 => (if j = 0 ∨ j = 2 then h else 1) *
          (if j = 1 ∨ j = 2 then h else 1) * (if j = 0 ∨ j = 1 then h else 1)⁻¹),
          (1 : ZeroSum (Fin 3) 2)) ∈ Rng := by
        convert Subgroup.mul_mem _ (Subgroup.mul_mem _ h02 h12) (Subgroup.inv_mem _ h01) using 1
        apply Prod.ext
        · rfl
        · simp
      refine hab_mod _ _ hcomb ?_
      intro j; fin_cases j <;> simp [hsq]
  have hall_y : ∀ y : Fin 3 → G, (y, (1 : ZeroSum (Fin 3) 2)) ∈ Rng := by
    intro y
    have hprod : (y, (1 : ZeroSum (Fin 3) 2)) =
        ((fun j => if j = 0 then y 0 else 1), 1) *
        ((fun j => if j = 1 then y 1 else 1), 1) *
        ((fun j => if j = 2 then y 2 else 1), 1) := by
      apply Prod.ext
      · funext j; fin_cases j <;> simp
      · simp
    rw [hprod]
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _ (hsingle_all 0 (y 0)) (hsingle_all 1 (y 1)))
      (hsingle_all 2 (y 2))
  -- Step 5: Realize flips via w₀ = r₂ * r₀ * r₁ * r₀ ∈ J
  let w₀_raw := tfGen hk ha hb hba 2 * tfGen hk ha hb hba 0 *
    tfGen hk ha hb hba 1 * tfGen hk ha hb hba 0
  have hw₀_mem : w₀_raw ∈ tfJ hk ha hb hba := by
    change tfPiHom hk ha hb hba w₀_raw = 1
    simp only [w₀_raw, map_mul, tfPiHom_tfGen]; decide
  have hw₀_flip : (tfDataOf hk ha hb hba w₀_raw).flip = fun j : Fin 3 => if j = 1 then 0 else 1 := by
    simp only [w₀_raw, tfDataOf_mul, tfDataOf_tfGen, TFData.mul]
    funext j; fin_cases j <;> decide
  let fl101 : ZeroSum (Fin 3) 2 :=
    ⟨fun j => Multiplicative.ofAdd (if j = 1 then (0 : ZMod 2) else 1), by
      change ∑ j : Fin 3, (if j = 1 then (0 : ZMod 2) else 1) = 0; decide⟩
  let fl011 : ZeroSum (Fin 3) 2 :=
    ⟨fun j => Multiplicative.ofAdd (if j = 0 then (0 : ZMod 2) else 1), by
      change ∑ j : Fin 3, (if j = 0 then (0 : ZMod 2) else 1) = 0; decide⟩
  have hfl101_mem : ((1 : Fin 3 → G), fl101) ∈ Rng := by
    let y₀ := (tfDataOf hk ha hb hba w₀_raw).y
    have hw₀_in : (y₀, fl101) ∈ Rng := by
      refine ⟨⟨w₀_raw, hw₀_mem⟩, Prod.ext rfl ?_⟩
      apply Subtype.ext; funext j
      change Multiplicative.ofAdd ((tfDataOf hk ha hb hba w₀_raw).flip j) = _
      rw [hw₀_flip]
    have heq : ((1 : Fin 3 → G), fl101) = (y₀⁻¹, (1 : ZeroSum (Fin 3) 2)) * (y₀, fl101) := by
      apply Prod.ext <;> simp
    rw [heq]; exact Subgroup.mul_mem _ (hall_y y₀⁻¹) hw₀_in
  have hfl011_mem : ((1 : Fin 3 → G), fl011) ∈ Rng := by
    rcases hconj_rng 0 1 fl101 hfl101_mem with ⟨c, hc⟩
    have hfl_eq : (⟨fun j => fl101.1 (tFin3 0 j), by
        change ∑ j : Fin 3, Multiplicative.toAdd (fl101.1 (tFin3 0 j)) = 0
        rw [Equiv.sum_comp (tFin3 0) (fun j => Multiplicative.toAdd (fl101.1 j))]; exact fl101.2⟩ :
        ZeroSum (Fin 3) 2) = fl011 := by
      apply Subtype.ext; funext j; fin_cases j <;> decide
    have hy_eq : (fun j => c j * (1 : Fin 3 → G) (tFin3 0 j) * (c j)⁻¹) = (1 : Fin 3 → G) := by
      funext j; simp
    rwa [hfl_eq, hy_eq] at hc
  have hfl_all : ∀ fl : ZeroSum (Fin 3) 2, ((1 : Fin 3 → G), fl) ∈ Rng := by
    intro fl
    have hsum : Multiplicative.toAdd (fl.1 0) + Multiplicative.toAdd (fl.1 1) +
        Multiplicative.toAdd (fl.1 2) = 0 := by
      have hs : ∑ j : Fin 3, Multiplicative.toAdd (fl.1 j) = 0 := fl.2
      rwa [Fin.sum_univ_three] at hs
    have hcases : fl = 1 ∨ fl = fl101 ∨ fl = fl011 ∨ fl = fl101 * fl011 := by
      have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
        fin_cases x
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hz (Multiplicative.toAdd (fl.1 0)) with h0 | h0 <;>
        rcases hz (Multiplicative.toAdd (fl.1 1)) with h1 | h1 <;>
        rcases hz (Multiplicative.toAdd (fl.1 2)) with h2 | h2
      · left; apply Subtype.ext; funext j; fin_cases j
        · exact Multiplicative.toAdd.injective h0
        · exact Multiplicative.toAdd.injective h1
        · exact Multiplicative.toAdd.injective h2
      · rw [h0, h1, h2] at hsum; exact absurd hsum (by decide)
      · rw [h0, h1, h2] at hsum; exact absurd hsum (by decide)
      · right; right; left; apply Subtype.ext; funext j; fin_cases j
        · exact Multiplicative.toAdd.injective h0
        · exact Multiplicative.toAdd.injective h1
        · exact Multiplicative.toAdd.injective h2
      · rw [h0, h1, h2] at hsum; exact absurd hsum (by decide)
      · right; left; apply Subtype.ext; funext j; fin_cases j
        · exact Multiplicative.toAdd.injective h0
        · exact Multiplicative.toAdd.injective h1
        · exact Multiplicative.toAdd.injective h2
      · right; right; right; apply Subtype.ext; funext j; fin_cases j
        · exact Multiplicative.toAdd.injective (h0.trans (by decide))
        · exact Multiplicative.toAdd.injective (h1.trans (by decide))
        · exact Multiplicative.toAdd.injective (h2.trans (by decide))
      · rw [h0, h1, h2] at hsum; exact absurd hsum (by decide)
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem Rng
    · exact hfl101_mem
    · exact hfl011_mem
    · have hm : ((1 : Fin 3 → G), fl101 * fl011) = (1, fl101) * (1, fl011) := by simp
      rw [hm]; exact Subgroup.mul_mem _ hfl101_mem hfl011_mem
  rintro ⟨y, fl⟩
  have hprod : (y, fl) = (y, 1) * (1, fl) := by simp
  rw [hprod]
  exact Subgroup.mul_mem _ (hall_y y) (hfl_all fl)

/-- Explicit conjugation homomorphism on `E = (Fin 3 → G) × ZeroSum (Fin 3) 2` induced by `r ∈ R`. -/
noncomputable def tfConjE (r : (tfMap hk ha hb hba).rubikGroup) :
    ((Fin 3 → tfG a b) × ZeroSum (Fin 3) 2) →* ((Fin 3 → tfG a b) × ZeroSum (Fin 3) 2) where
  toFun e :=
    let dr := tfDataOf hk ha hb hba r
    (fun j => dr.y (dr.π⁻¹ j) * e.1 (dr.π⁻¹ j) * (dr.y (dr.π⁻¹ j))⁻¹,
     ⟨fun j => e.2.1 (dr.π⁻¹ j), by
       change ∑ j : Fin 3, Multiplicative.toAdd (e.2.1 (dr.π⁻¹ j)) = 0
       rw [Equiv.sum_comp dr.π⁻¹ (fun j => Multiplicative.toAdd (e.2.1 j))]; exact e.2.2⟩)
  map_one' := by
    apply Prod.ext
    · funext j; simp
    · apply Subtype.ext; funext j; rfl
  map_mul' e₁ e₂ := by
    apply Prod.ext
    · funext j; simp [mul_assoc]
    · apply Subtype.ext; funext j; rfl

lemma tfConjE_tfJEdge (r : (tfMap hk ha hb hba).rubikGroup) (g : tfJ hk ha hb hba) :
    tfConjE hk ha hb hba r (tfJEdge hk ha hb hba g) =
      tfJEdge hk ha hb hba ⟨r * g.1 * r⁻¹, tfJ_conj_mem hk ha hb hba r g⟩ := by
  rcases tfJ_conj_data hk ha hb hba r g with ⟨hyc, hfc⟩
  set dr := tfDataOf hk ha hb hba r
  apply Prod.ext
  · funext j
    have h := hyc (dr.π⁻¹ j)
    rw [perm_apply_inv_self] at h
    exact h.symm
  · apply Subtype.ext; funext j
    have h := hfc (dr.π⁻¹ j)
    rw [perm_apply_inv_self] at h
    exact congrArg Multiplicative.ofAdd h.symm

private lemma comm6_mul {H : Type} [Group H] (A1 B1 A2 B2 D1 D2 : H)
    (cA1 : ∀ q, A1 * q = q * A1) (cB1 : ∀ q, B1 * q = q * B1)
    (cA2 : ∀ q, A2 * q = q * A2) (cB2 : ∀ q, B2 * q = q * B2)
    (cD : D1 * D2 = D2 * D1) :
    A1 * B1 * D1 * (A2 * B2 * D2) = A2 * B2 * D2 * (A1 * B1 * D1) := by
  have h1 : D1 * (A2 * B2 * D2) = A2 * B2 * D2 * D1 := by
    calc D1 * (A2 * B2 * D2) = (D1 * A2) * B2 * D2 := by simp only [mul_assoc]
      _ = A2 * (D1 * B2) * D2 := by rw [← cA2]; simp only [mul_assoc]
      _ = A2 * B2 * (D1 * D2) := by rw [← cB2]; simp only [mul_assoc]
      _ = A2 * B2 * D2 * D1 := by rw [cD]; simp only [mul_assoc]
  calc A1 * B1 * D1 * (A2 * B2 * D2)
      = A1 * (B1 * (D1 * (A2 * B2 * D2))) := by simp only [mul_assoc]
    _ = A1 * (B1 * (A2 * B2 * D2 * D1)) := by rw [h1]
    _ = A1 * ((A2 * B2 * D2 * D1) * B1) := by rw [cB1]
    _ = ((A2 * B2 * D2 * D1) * B1) * A1 := by rw [cA1]
    _ = A2 * B2 * D2 * ((D1 * B1) * A1) := by simp only [mul_assoc]
    _ = A2 * B2 * D2 * (B1 * (D1 * A1)) := by rw [← cB1 D1]; simp only [mul_assoc]
    _ = A2 * B2 * D2 * ((B1 * A1) * D1) := by rw [← cA1 D1]; simp only [mul_assoc]
    _ = A2 * B2 * D2 * (A1 * B1 * D1) := by rw [← cA1 B1]

private lemma comm4_mul {H : Type} [Group H]
    (a0 a1 a2 a3 b0 b1 b2 b3 : H)
    (h00 : a0 * b0 = b0 * a0) (h01 : a0 * b1 = b1 * a0) (h02 : a0 * b2 = b2 * a0) (h03 : a0 * b3 = b3 * a0)
    (h10 : a1 * b0 = b0 * a1) (h11 : a1 * b1 = b1 * a1) (h12 : a1 * b2 = b2 * a1) (h13 : a1 * b3 = b3 * a1)
    (h20 : a2 * b0 = b0 * a2) (h21 : a2 * b1 = b1 * a2) (h22 : a2 * b2 = b2 * a2) (h23 : a2 * b3 = b3 * a2)
    (h3 : a3 * (b0 * b1 * b2 * b3) = (b0 * b1 * b2 * b3) * a3) :
    (a0 * a1 * a2 * a3) * (b0 * b1 * b2 * b3) = (b0 * b1 * b2 * b3) * (a0 * a1 * a2 * a3) := by
  have hgen : ∀ u : H, u * b0 = b0 * u → u * b1 = b1 * u → u * b2 = b2 * u → u * b3 = b3 * u →
      u * (b0 * b1 * b2 * b3) = (b0 * b1 * b2 * b3) * u := by
    intro u c0 c1 c2 c3
    calc u * (b0 * b1 * b2 * b3)
        = (u * b0) * b1 * b2 * b3 := by simp only [mul_assoc]
      _ = b0 * (u * b1) * b2 * b3 := by rw [c0]; simp only [mul_assoc]
      _ = b0 * b1 * (u * b2) * b3 := by rw [c1]; simp only [mul_assoc]
      _ = b0 * b1 * b2 * (u * b3) := by rw [c2]; simp only [mul_assoc]
      _ = (b0 * b1 * b2 * b3) * u := by rw [c3]; simp only [mul_assoc]
  have c0 := hgen a0 h00 h01 h02 h03
  have c1 := hgen a1 h10 h11 h12 h13
  have c2 := hgen a2 h20 h21 h22 h23
  calc (a0 * a1 * a2 * a3) * (b0 * b1 * b2 * b3)
      = a0 * a1 * a2 * (a3 * (b0 * b1 * b2 * b3)) := by simp only [mul_assoc]
    _ = a0 * a1 * (a2 * (b0 * b1 * b2 * b3)) * a3 := by rw [h3]; simp only [mul_assoc]
    _ = a0 * (a1 * (b0 * b1 * b2 * b3)) * a2 * a3 := by rw [c2]; simp only [mul_assoc]
    _ = (a0 * (b0 * b1 * b2 * b3)) * a1 * a2 * a3 := by rw [c1]; simp only [mul_assoc]
    _ = (b0 * b1 * b2 * b3) * (a0 * a1 * a2 * a3) := by rw [c0]; simp only [mul_assoc]

private lemma mul_pow_of_comm {H : Type} [Group H] (hcomm : ∀ x y : H, x * y = y * x)
    (x y : H) (n : ℕ) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    calc x ^ n * y ^ n * (x * y) = x ^ n * (y ^ n * x) * y := by simp only [mul_assoc]
      _ = x ^ n * (x * y ^ n) * y := by rw [hcomm (y ^ n) x]
      _ = x ^ n * x * (y ^ n * y) := by simp only [mul_assoc]

private lemma rhoFin3_ne (i : Fin 3) : rhoFin3 i ≠ i := by
  fin_cases i <;> decide

private lemma perm_fin3_sq_ne (σ : Equiv.Perm (Fin 3)) (h : ∀ t, σ t ≠ t) (i : Fin 3) :
    σ (σ i) ≠ i := by
  intro h2
  have hcov : ∀ x1 x2 x3 j : Fin 3, x2 ≠ x1 → x3 ≠ x2 → x3 ≠ x1 → j = x1 ∨ j = x2 ∨ j = x3 := by
    intro x1 x2 x3 j h1 h2 h3
    by_cases hj1 : j = x1
    · exact Or.inl hj1
    · by_cases hj2 : j = x2
      · exact Or.inr (Or.inl hj2)
      · right; right; apply Fin.ext
        have := x1.isLt; have := x2.isLt; have := x3.isLt; have := j.isLt
        have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2
        have := Fin.val_ne_of_ne h3; have := Fin.val_ne_of_ne hj1
        have := Fin.val_ne_of_ne hj2; omega
  have h3 : ∃ t : Fin 3, t ≠ i ∧ t ≠ σ i := by
    have hne : σ i ≠ i := h i
    by_cases h0 : (0 : Fin 3) ≠ i ∧ (0 : Fin 3) ≠ σ i
    · exact ⟨0, h0⟩
    · by_cases h1 : (1 : Fin 3) ≠ i ∧ (1 : Fin 3) ≠ σ i
      · exact ⟨1, h1⟩
      · refine ⟨2, ?_, ?_⟩ <;> intro heq <;>
        (have := i.isLt; have := (σ i).isLt; have := Fin.val_ne_of_ne hne;
         simp only [not_and, not_not, Fin.ext_iff] at h0 h1 heq; omega)
  rcases h3 with ⟨t, ht1, ht2⟩
  rcases hcov i (σ i) t (σ t) (h i) ht2 ht1 with h' | h' | h'
  · exact ht2 (σ.injective (h'.trans h2.symm))
  · exact ht1 (σ.injective h')
  · exact h t h'

set_option maxHeartbeats 600000 in
/-- §8 part 2: The corner-fixing image `Z = tfJEdge '' ker(tfJVert)` equals `D₃(G) × W₃(2)`. -/
lemma tfJ_cornerKer_edgeImage :
    (tfJVert hk ha hb hba).ker.map (tfJEdge hk ha hb hba) =
      (AbelianizationZeroSum (Fin 3) (tfG a b)).prod ⊤ := by
  set G := tfG a b
  set E := (Fin 3 → G) × ZeroSum (Fin 3) 2
  set Z : Subgroup E := (tfJVert hk ha hb hba).ker.map (tfJEdge hk ha hb hba)
  apply le_antisymm
  · rintro ⟨y, fl⟩ ⟨g, hg, hge⟩
    refine ⟨?_, trivial⟩
    change (∏ i : Fin 3, Abelianization.of (y i)) = 1
    have hy : y = (tfDataOf hk ha hb hba g.1).y := (congrArg Prod.fst hge).symm
    have hu : (tfDataOf hk ha hb hba g.1).u = 1 := congrArg Prod.fst hg
    have hw : (tfDataOf hk ha hb hba g.1).w = 1 := congrArg Prod.snd hg
    rw [hy, (tfDataOf_realizes hk ha hb hba g.1).2.2.1, hu, hw]; simp
  · have hZ_norm : Z.Normal := by
      constructor
      intro z hz e
      rcases hz with ⟨g, hg, rfl⟩
      rcases tfJEdge_surjective hk ha hb hba e with ⟨w, rfl⟩
      refine ⟨w * g * w⁻¹, ?_, by simp [map_mul, map_inv]⟩
      change tfJVert hk ha hb hba (w * g * w⁻¹) = 1
      rw [map_mul, map_mul, map_inv, hg, mul_one, mul_inv_cancel]
    let Y := E ⧸ Z
    let qE : E →* Y := QuotientGroup.mk' Z
    let U : Subgroup (G × G) := (tfJVert hk ha hb hba).range
    have hφ_wd : ∀ g₁ g₂ : tfJ hk ha hb hba,
        tfJVert hk ha hb hba g₁ = tfJVert hk ha hb hba g₂ →
        qE (tfJEdge hk ha hb hba g₁) = qE (tfJEdge hk ha hb hba g₂) := by
      intro g₁ g₂ h12
      apply eq_of_mul_inv_eq_one
      rw [← map_inv, ← map_mul, ← map_inv, ← map_mul]
      refine (QuotientGroup.eq_one_iff _).mpr ⟨g₁ * g₂⁻¹, ?_, rfl⟩
      change tfJVert hk ha hb hba (g₁ * g₂⁻¹) = 1
      rw [map_mul, map_inv, h12, mul_inv_cancel]
    let φ : U →* Y :=
      { toFun := fun u => qE (tfJEdge hk ha hb hba (Classical.choose u.2))
        map_one' := by
          have hsp : tfJVert hk ha hb hba (Classical.choose (1 : U).2) = tfJVert hk ha hb hba 1 :=
            (Classical.choose_spec (1 : U).2).trans (map_one _).symm
          exact (hφ_wd _ _ hsp).trans (by simp)
        map_mul' := fun u₁ u₂ => by
          have hsp : tfJVert hk ha hb hba (Classical.choose (u₁ * u₂).2) =
              tfJVert hk ha hb hba (Classical.choose u₁.2 * Classical.choose u₂.2) := by
            rw [Classical.choose_spec (u₁ * u₂).2, map_mul,
              Classical.choose_spec u₁.2, Classical.choose_spec u₂.2]; rfl
          exact (hφ_wd _ _ hsp).trans (by simp [map_mul]) }
    have hφ_apply : ∀ g : tfJ hk ha hb hba,
        φ ⟨tfJVert hk ha hb hba g, ⟨g, rfl⟩⟩ = qE (tfJEdge hk ha hb hba g) := fun g =>
      hφ_wd _ g (Classical.choose_spec (⟨g, rfl⟩ : tfJVert hk ha hb hba g ∈ U))
    have hφ_surj : Function.Surjective φ := by
      intro y
      rcases QuotientGroup.mk_surjective y with ⟨e, rfl⟩
      rcases tfJEdge_surjective hk ha hb hba e with ⟨g, rfl⟩
      exact ⟨⟨tfJVert hk ha hb hba g, ⟨g, rfl⟩⟩, hφ_apply g⟩
    let aG : G := ⟨a, tfMatching_mem 1⟩
    let hasχ : Prop := ∃ χ : G →* Multiplicative (ZMod 3),
      χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 ∧
      χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1)
    let N : Subgroup G := if h : hasχ then (Classical.choose h).ker else ⊤
    have hN_norm : N.Normal := by
      by_cases h : hasχ <;> simp only [N, h, ↓reduceDIte] <;> infer_instance
    have hpi_surj_of_not_χ : ¬ hasχ → ∀ π ∈ alternatingGroup (Fin 3),
        ∃ h ∈ (tfVertHom hk ha hb hba).ker, tfPiHom hk ha hb hba h = π := by
      intro hno π hπ
      have hne : ∃ g ∈ (tfVertHom hk ha hb hba).ker, tfPiHom hk ha hb hba g ≠ 1 := by
        by_contra hall; push Not at hall
        exact hno ((tfMap_h3_iso hk ha hb hba).2.mpr hall)
      rcases hne with ⟨g₀, hg₀, hpi₀⟩
      have hpi₀_even : tfPiHom hk ha hb hba g₀ ∈ alternatingGroup (Fin 3) := by
        rcases (tfVertHom_eq_one_iff hk ha hb hba g₀).mp hg₀ with ⟨_, _, he⟩
        rw [Equiv.Perm.mem_alternatingGroup]
        change Equiv.Perm.sign (tfDataOf hk ha hb hba g₀).π = 1
        rw [(tfDataOf_realizes hk ha hb hba g₀).1, he]; rfl
      have h3 : ∀ p : Equiv.Perm (Fin 3), p ∈ alternatingGroup (Fin 3) →
          p = 1 ∨ p = rhoFin3 ∨ p = rhoFin3 ^ 2 := fun p hp => by
        have hsg := Equiv.Perm.mem_alternatingGroup.mp hp
        have hall : ∀ q : Equiv.Perm (Fin 3),
            Equiv.Perm.sign q = 1 → q = 1 ∨ q = rhoFin3 ∨ q = rhoFin3 ^ 2 := by decide
        exact hall p hsg
      have hsq : rhoFin3 ^ 2 * rhoFin3 ^ 2 = rhoFin3 := by decide
      rcases h3 _ hpi₀_even with h | h | h
      · exact absurd h hpi₀
      · rcases h3 π hπ with rfl | rfl | rfl
        · exact ⟨1, Subgroup.one_mem _, map_one _⟩
        · exact ⟨g₀, hg₀, h⟩
        · exact ⟨g₀ ^ 2, Subgroup.pow_mem _ hg₀ 2, by rw [map_pow, h]⟩
      · rcases h3 π hπ with rfl | rfl | rfl
        · exact ⟨1, Subgroup.one_mem _, map_one _⟩
        · exact ⟨g₀ ^ 2, Subgroup.pow_mem _ hg₀ 2, by rw [map_pow, h, pow_two, hsq]⟩
        · exact ⟨g₀, hg₀, h⟩
    have hU_lift : ∀ u w : G,
        (∀ χ : G →* Multiplicative (ZMod 3),
          χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 →
          χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1) →
          χ u = χ w) →
        (u, w) ∈ U := by
      intro u w hχeq
      rcases tfVertHom_surjective hk ha hb hba (mkVertEl u w false) with ⟨r, hr⟩
      rcases (tfVertHom_eq_iff hk ha hb hba r u w false).mp hr with ⟨hru, hrw, hre⟩
      by_cases h : hasχ
      · rcases h with ⟨χ, hχa, hχb⟩
        have hpi : tfPiHom hk ha hb hba r = 1 := by
          change (tfDataOf hk ha hb hba r).π = 1
          rw [(tfDataOf_realizes hk ha hb hba r).2.1 χ hχa hχb, hre, hru, hrw]
          simp only [threeFaceForcedPi, Bool.false_eq_true, ↓reduceIte, hχeq χ hχa hχb, sub_self]
          rfl
        exact ⟨⟨r, hpi⟩, Prod.ext hru hrw⟩
      · have hpi_even : (tfPiHom hk ha hb hba r)⁻¹ ∈ alternatingGroup (Fin 3) := by
          rw [Equiv.Perm.mem_alternatingGroup, map_inv]
          change (Equiv.Perm.sign (tfDataOf hk ha hb hba r).π)⁻¹ = 1
          rw [(tfDataOf_realizes hk ha hb hba r).1, hre]; rfl
        rcases hpi_surj_of_not_χ h _ hpi_even with ⟨k₀, hk₀, hpi₀⟩
        have hpi : tfPiHom hk ha hb hba (k₀ * r) = 1 := by rw [map_mul, hpi₀, inv_mul_cancel]
        have hv : tfVertHom hk ha hb hba (k₀ * r) = mkVertEl u w false := by
          rw [map_mul, hk₀, one_mul, hr]
        rcases (tfVertHom_eq_iff hk ha hb hba (k₀ * r) u w false).mp hv with ⟨hu', hw', _⟩
        exact ⟨⟨k₀ * r, hpi⟩, Prod.ext hu' hw'⟩
    have hU_diag : ∀ g : G, (g, g) ∈ U := fun g => hU_lift g g fun _ _ _ => rfl
    have hχ_uniq : ∀ (χ₁ χ₂ : G →* Multiplicative (ZMod 3)),
        χ₁ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 →
        χ₁ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1) →
        χ₂ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 →
        χ₂ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1) →
        χ₁ = χ₂ := by
      intro χ₁ χ₂ h1a h1b h2a h2b
      apply MonoidHom.ext; rintro ⟨x, hx⟩
      induction hx using Subgroup.closure_induction with
      | mem z hz =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact h1a.trans h2a.symm
        · exact h1b.trans h2b.symm
      | one => exact (map_one χ₁).trans (map_one χ₂).symm
      | mul x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
        change χ₁ (⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩) = χ₂ (⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩)
        rw [map_mul, map_mul, ih₁, ih₂]
      | inv x hx ih =>
        change χ₁ (⟨x, hx⟩⁻¹) = χ₂ (⟨x, hx⟩⁻¹)
        rw [map_inv, map_inv, ih]
    have hU_N1 : ∀ n ∈ N, (n, (1 : G)) ∈ U := by
      intro n hn
      apply hU_lift; intro χ hχa hχb
      have h : hasχ := ⟨χ, hχa, hχb⟩
      simp only [N, h, ↓reduceDIte] at hn
      have hχeq : χ = Classical.choose h :=
        hχ_uniq χ _ hχa hχb (Classical.choose_spec h).1 (Classical.choose_spec h).2
      rw [hχeq]; exact hn.trans (map_one _).symm
    have hU_1N : ∀ n ∈ N, ((1 : G), n) ∈ U := by
      intro n hn
      apply hU_lift; intro χ hχa hχb
      have h : hasχ := ⟨χ, hχa, hχb⟩
      simp only [N, h, ↓reduceDIte] at hn
      have hχeq : χ = Classical.choose h :=
        hχ_uniq χ _ hχa hχb (Classical.choose_spec h).1 (Classical.choose_spec h).2
      rw [hχeq]; exact (map_one _).trans hn.symm
    have hG_decomp : ∀ g : G, ∃ (n : G) (m : ℕ), n ∈ N ∧ g = n * aG ^ m := by
      intro g
      by_cases h : hasχ
      · let χ := Classical.choose h
        have hχa := (Classical.choose_spec h).1
        let m := (Multiplicative.toAdd (χ g)).val
        refine ⟨g * (aG ^ m)⁻¹, m, ?_, by group⟩
        simp only [N, h, ↓reduceDIte, MonoidHom.mem_ker, map_mul, map_inv, map_pow]
        have ha_val : χ aG = Multiplicative.ofAdd 1 := hχa
        rw [ha_val]
        apply Multiplicative.toAdd.injective
        change Multiplicative.toAdd (χ g) + -(m • (1 : ZMod 3)) = 0
        simp [m]
      · exact ⟨g, 0, by simp [N, h], by simp⟩
    have hU_decomp : ∀ u : U, ∃ (n₁ n₂ : G) (m : ℕ),
        n₁ ∈ N ∧ n₂ ∈ N ∧ u.1 = (n₁, 1) * (1, n₂) * (aG, aG) ^ m := by
      rintro ⟨⟨u₁, u₂⟩, ⟨g, hg⟩⟩
      by_cases h : hasχ
      · let χ := Classical.choose h
        have hχa := (Classical.choose_spec h).1
        have hχb := (Classical.choose_spec h).2
        have hχeq : χ u₁ = χ u₂ := by
          have hpi : (tfDataOf hk ha hb hba g.1).π = 1 := g.2
          have he := tfJ_exch_false hk ha hb hba g
          have hu : (tfDataOf hk ha hb hba g.1).u = u₁ := congrArg Prod.fst hg
          have hw : (tfDataOf hk ha hb hba g.1).w = u₂ := congrArg Prod.snd hg
          have hf := (tfDataOf_realizes hk ha hb hba g.1).2.1 χ hχa hχb
          rw [hpi, he, hu, hw] at hf
          simp only [threeFaceForcedPi, Bool.false_eq_true, ↓reduceIte] at hf
          have hsub : Multiplicative.toAdd (χ u₂) - Multiplicative.toAdd (χ u₁) = 0 := by
            generalize Multiplicative.toAdd (χ u₂) - Multiplicative.toAdd (χ u₁) = t at hf ⊢
            fin_cases t
            · rfl
            · exact absurd hf.symm (by decide)
            · exact absurd hf.symm (by decide)
          exact Multiplicative.toAdd.injective (sub_eq_zero.mp hsub).symm
        let m := (Multiplicative.toAdd (χ u₁)).val
        refine ⟨u₁ * (aG ^ m)⁻¹, u₂ * (aG ^ m)⁻¹, m, ?_, ?_, ?_⟩
        · simp only [N, h, ↓reduceDIte, MonoidHom.mem_ker, map_mul, map_inv, map_pow]
          rw [show χ aG = Multiplicative.ofAdd 1 from hχa]
          apply Multiplicative.toAdd.injective
          change Multiplicative.toAdd (χ u₁) + -(m • (1 : ZMod 3)) = 0; simp [m]
        · simp only [N, h, ↓reduceDIte, MonoidHom.mem_ker, map_mul, map_inv, map_pow]
          rw [show χ aG = Multiplicative.ofAdd 1 from hχa, ← hχeq]
          apply Multiplicative.toAdd.injective
          change Multiplicative.toAdd (χ u₁) + -(m • (1 : ZMod 3)) = 0; simp [m]
        · apply Prod.ext <;> simp [mul_assoc]
      · exact ⟨u₁, u₂, 0, by simp [N, h], by simp [N, h], by apply Prod.ext <;> simp⟩
    -- Clean QuotientGroup.lift conjugation action conjY r : Y →* Y (5 lines!)
    have hconj_Z : ∀ (r : (tfMap hk ha hb hba).rubikGroup) (e : E),
        e ∈ Z → tfConjE hk ha hb hba r e ∈ Z := by
      rintro r _ ⟨g, hg, rfl⟩
      rw [tfConjE_tfJEdge hk ha hb hba r g]
      refine ⟨⟨r * g.1 * r⁻¹, tfJ_conj_mem hk ha hb hba r g⟩, ?_, rfl⟩
      have hV : tfVertHom hk ha hb hba g.1 = 1 :=
        (tfVertHom_eq_one_iff hk ha hb hba g.1).mpr
          ⟨congrArg Prod.fst hg, congrArg Prod.snd hg, tfJ_exch_false hk ha hb hba g⟩
      have hVc : tfVertHom hk ha hb hba (r * g.1 * r⁻¹) = 1 := by
        rw [map_mul, map_mul, map_inv, hV, mul_one, mul_inv_cancel]
      rcases (tfVertHom_eq_one_iff hk ha hb hba (r * g.1 * r⁻¹)).mp hVc with ⟨hu, hw, _⟩
      exact Prod.ext hu hw
    let conjY (r : (tfMap hk ha hb hba).rubikGroup) : Y →* Y :=
      QuotientGroup.lift Z (qE.comp (tfConjE hk ha hb hba r)) (fun e he =>
        (QuotientGroup.eq_one_iff _).mpr (hconj_Z r e he))
    have hconjY_qE : ∀ r e, conjY r (qE e) = qE (tfConjE hk ha hb hba r e) := fun _ _ => rfl
    have hconjY_apply : ∀ (r : (tfMap hk ha hb hba).rubikGroup) (g : tfJ hk ha hb hba),
        conjY r (qE (tfJEdge hk ha hb hba g)) =
          qE (tfJEdge hk ha hb hba ⟨r * g.1 * r⁻¹, tfJ_conj_mem hk ha hb hba r g⟩) := fun r g => by
      rw [hconjY_qE, tfConjE_tfJEdge]
    -- Define X i ≤ Y for i : Fin 3 and prove commutativity / normality
    let embE (i : Fin 3) : G →* E :=
      { toFun := fun g => (fun j => if j = i then g else 1, 1)
        map_one' := by
          apply Prod.ext
          · funext j; simp
          · rfl
        map_mul' := fun x y => by
          apply Prod.ext
          · funext j
            change (if j = i then x * y else 1) =
              (if j = i then x else 1) * (if j = i then y else 1)
            split_ifs
            · rfl
            · exact (mul_one 1).symm
          · change (1 : ZeroSum (Fin 3) 2) = 1 * 1; rw [mul_one] }
    have hembE : ∀ (i : Fin 3) (g : G), embE i g = (fun j => if j = i then g else 1, 1) :=
      fun _ _ => rfl
    let X (i : Fin 3) : Subgroup Y := (qE.comp (embE i)).range
    have hX_comm : ∀ (i j : Fin 3), i ≠ j → ∀ x ∈ X i, ∀ y ∈ X j, x * y = y * x := by
      rintro i j hij _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
      dsimp only [MonoidHom.comp_apply]
      rw [← map_mul, ← map_mul]
      congr 1; apply Prod.ext
      · funext t; change (embE i g₁).1 t * (embE j g₂).1 t = (embE j g₂).1 t * (embE i g₁).1 t
        rw [hembE, hembE]; dsimp only
        split_ifs with h1 h2 h2
        · exact absurd (h1.symm.trans h2) hij
        · rw [mul_one, one_mul]
        · rw [mul_one, one_mul]
        · rfl
      · change (embE i g₁).2 * (embE j g₂).2 = (embE j g₂).2 * (embE i g₁).2
        rw [hembE, hembE]
    have hfl_cent : ∀ fl : ZeroSum (Fin 3) 2, qE (1, fl) ∈ centralSubgroup Y := by
      intro fl y
      rcases QuotientGroup.mk_surjective y with ⟨⟨vy, vfl⟩, rfl⟩
      change qE (vy, vfl) * qE (1, fl) = qE (1, fl) * qE (vy, vfl)
      rw [← map_mul, ← map_mul]
      congr 1; apply Prod.ext
      · change vy * 1 = 1 * vy; rw [mul_one, one_mul]
      · apply Subtype.ext; funext j; exact mul_comm _ _
    have hY_decomp : ∀ y : Y, ∃ (x0 x1 x2 : Y) (fl : ZeroSum (Fin 3) 2),
        x0 ∈ X 0 ∧ x1 ∈ X 1 ∧ x2 ∈ X 2 ∧ y = x0 * x1 * x2 * qE (1, fl) := by
      intro y
      rcases QuotientGroup.mk_surjective y with ⟨⟨vy, vfl⟩, rfl⟩
      refine ⟨qE (embE 0 (vy 0)), qE (embE 1 (vy 1)), qE (embE 2 (vy 2)), vfl,
        ⟨vy 0, rfl⟩, ⟨vy 1, rfl⟩, ⟨vy 2, rfl⟩, ?_⟩
      change qE (vy, vfl) = _
      rw [← map_mul, ← map_mul, ← map_mul]
      congr 1; apply Prod.ext
      · funext j
        change vy j = (embE 0 (vy 0)).1 j * (embE 1 (vy 1)).1 j * (embE 2 (vy 2)).1 j * 1
        rw [hembE, hembE, hembE]
        fin_cases j <;> simp
      · change vfl = 1 * 1 * 1 * vfl; simp
    have hX_inter_cent : ∀ z : Y, z ∈ X 0 → z ∈ X 1 → z ∈ X 2 → z ∈ centralSubgroup Y := by
      intro z h0 h1 h2 y
      rcases hY_decomp y with ⟨x0, x1, x2, fl, hx0, hx1, hx2, rfl⟩
      have c0 := hX_comm 0 1 (by decide) x0 hx0 z h1
      have c1 := hX_comm 1 2 (by decide) x1 hx1 z h2
      have c2 := hX_comm 2 0 (by decide) x2 hx2 z h0
      have cf := (hfl_cent fl z).symm
      calc (x0 * x1 * x2 * qE (1, fl)) * z = x0 * x1 * x2 * (qE (1, fl) * z) := by group
        _ = x0 * x1 * (x2 * z) * qE (1, fl) := by rw [cf]; group
        _ = x0 * (x1 * z) * x2 * qE (1, fl) := by rw [c2]; group
        _ = (x0 * z) * x1 * x2 * qE (1, fl) := by rw [c1]; group
        _ = z * (x0 * x1 * x2 * qE (1, fl)) := by rw [c0]; group
    have hX_norm : ∀ i : Fin 3, (X i).Normal := by
      intro i; constructor
      rintro _ ⟨g, rfl⟩ y
      rcases QuotientGroup.mk_surjective y with ⟨⟨vy, vfl⟩, rfl⟩
      refine ⟨vy i * g * (vy i)⁻¹, ?_⟩
      change qE (embE i (vy i * g * (vy i)⁻¹)) = qE (vy, vfl) * qE (embE i g) * (qE (vy, vfl))⁻¹
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1; apply Prod.ext
      · funext j
        change (embE i (vy i * g * (vy i)⁻¹)).1 j = vy j * (embE i g).1 j * (vy j)⁻¹
        rw [hembE, hembE]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      · change (1 : ZeroSum (Fin 3) 2) = vfl * 1 * vfl⁻¹; simp
    have hconjY_emb : ∀ (r : (tfMap hk ha hb hba).rubikGroup) (i : Fin 3) (g : G),
        conjY r (qE (embE i g)) =
          qE (embE ((tfDataOf hk ha hb hba r).π i)
            ((tfDataOf hk ha hb hba r).y i * g * ((tfDataOf hk ha hb hba r).y i)⁻¹)) := by
      intro r i g
      rw [hconjY_qE]
      congr 1; apply Prod.ext
      · funext j
        change (tfDataOf hk ha hb hba r).y ((tfDataOf hk ha hb hba r).π⁻¹ j) *
          (if (tfDataOf hk ha hb hba r).π⁻¹ j = i then g else 1) *
          ((tfDataOf hk ha hb hba r).y ((tfDataOf hk ha hb hba r).π⁻¹ j))⁻¹ =
          if j = (tfDataOf hk ha hb hba r).π i then
            (tfDataOf hk ha hb hba r).y i * g * ((tfDataOf hk ha hb hba r).y i)⁻¹ else 1
        by_cases hj : j = (tfDataOf hk ha hb hba r).π i
        · subst hj
          have hinv : (tfDataOf hk ha hb hba r).π⁻¹ ((tfDataOf hk ha hb hba r).π i) = i := by
            rw [← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
          simp only [hinv, ↓reduceIte]
        · have hne : (tfDataOf hk ha hb hba r).π⁻¹ j ≠ i := fun h =>
            hj (by rw [← h, perm_apply_inv_self])
          have hL : (if (tfDataOf hk ha hb hba r).π⁻¹ j = i then g else 1) = 1 := by
            split_ifs with h
            · exact absurd h hne
            · rfl
          have hR : (if j = (tfDataOf hk ha hb hba r).π i then
              (tfDataOf hk ha hb hba r).y i * g * ((tfDataOf hk ha hb hba r).y i)⁻¹ else 1) = 1 := by
            simp only [hj, ↓reduceIte]
          rw [hL, hR, mul_one, mul_inv_cancel]
      · apply Subtype.ext; funext j; rfl
    have hconjY_X : ∀ (r : (tfMap hk ha hb hba).rubikGroup) (i : Fin 3) (x : Y),
        x ∈ X i → conjY r x ∈ X ((tfDataOf hk ha hb hba r).π i) := by
      rintro r i _ ⟨g, rfl⟩
      exact ⟨_, (hconjY_emb r i g).symm⟩
    -- Define α = r₀ * r₁ and β = r₀ * α * r₀⁻¹
    let α := tfGen hk ha hb hba 0 * tfGen hk ha hb hba 1
    let β := tfGen hk ha hb hba 0 * α * (tfGen hk ha hb hba 0)⁻¹
    have hα_data := tfGen_01_data hk ha hb hba
    have hconj_vert : ∀ (r : (tfMap hk ha hb hba).rubikGroup) (g : tfJ hk ha hb hba),
        (tfDataOf hk ha hb hba r).exch = false →
        tfJVert hk ha hb hba ⟨r * g.1 * r⁻¹, tfJ_conj_mem hk ha hb hba r g⟩ =
          ((tfDataOf hk ha hb hba r).u * (tfDataOf hk ha hb hba g.1).u *
              ((tfDataOf hk ha hb hba r).u)⁻¹,
           (tfDataOf hk ha hb hba r).w * (tfDataOf hk ha hb hba g.1).w *
              ((tfDataOf hk ha hb hba r).w)⁻¹) := by
      intro r g hre
      suffices ∀ c : (tfMap hk ha hb hba).rubikGroup, c * r = r * g.1 →
          ((tfDataOf hk ha hb hba c).u, (tfDataOf hk ha hb hba c).w) =
            ((tfDataOf hk ha hb hba r).u * (tfDataOf hk ha hb hba g.1).u *
                ((tfDataOf hk ha hb hba r).u)⁻¹,
             (tfDataOf hk ha hb hba r).w * (tfDataOf hk ha hb hba g.1).w *
                ((tfDataOf hk ha hb hba r).w)⁻¹) by
        exact this (r * g.1 * r⁻¹) (by group)
      intro c hmul
      have hd := congrArg (tfDataOf hk ha hb hba) hmul
      rw [tfDataOf_mul, tfDataOf_mul] at hd
      have hge := tfJ_exch_false hk ha hb hba g
      have hu := congrArg TFData.u hd
      have hw := congrArg TFData.w hd
      simp only [TFData.mul, hre, hge, Bool.false_eq_true, ↓reduceIte] at hu hw
      exact Prod.ext (eq_mul_inv_of_mul_eq hu) (eq_mul_inv_of_mul_eq hw)
    have hβ_data : (tfDataOf hk ha hb hba β).exch = false ∧
        (tfDataOf hk ha hb hba β).w = 1 ∧
        (tfDataOf hk ha hb hba β).π = rhoFin3 ^ 2 := by
      have hpi : tfPiHom hk ha hb hba β = rhoFin3 ^ 2 := by
        simp only [β, map_mul, map_inv, tfPiHom_tfGen]
        change tFin3 0 * (tfDataOf hk ha hb hba α).π * (tFin3 0)⁻¹ = rhoFin3 ^ 2
        rw [hα_data.2.2.2]; decide
      have hv : tfVertHom hk ha hb hba β =
          mkVertEl (aG⁻¹ * ⟨b⁻¹, Subgroup.inv_mem _ (tfMatching_mem 2)⟩ * aG) (1 : G) false := by
        simp only [β, map_mul, map_inv]
        have hr0 : tfVertHom hk ha hb hba (tfGen hk ha hb hba 0) = mkVertEl (1 : G) aG⁻¹ true := by
          rw [tfVertHom_eq_mkVertEl, tfDataOf_tfGen]; congr 1
        have hr0_inv : (mkVertEl (1 : G) aG⁻¹ true)⁻¹ = mkVertEl aG (1 : G) true := by
          apply inv_eq_of_mul_eq_one_right
          rw [mkVertEl_mul]; simpa using (mkVertEl_one (G := G))
        have hαv : tfVertHom hk ha hb hba α =
            mkVertEl (1 : G) ⟨b⁻¹, Subgroup.inv_mem _ (tfMatching_mem 2)⟩ false :=
          (tfVertHom_eq_iff hk ha hb hba α _ _ _).mpr ⟨hα_data.1, hα_data.2.1, hα_data.2.2.1⟩
        rw [hr0, hαv, hr0_inv, mkVertEl_mul, mkVertEl_mul]
        simp [mul_assoc]
      rcases (tfVertHom_eq_iff hk ha hb hba β _ _ _).mp hv with ⟨_, hβw, hβe⟩
      exact ⟨hβe, hβw, hpi⟩
    -- Define L_A, L_B ≤ Y, prove [L_A, Y], [L_B, Y] ≤ centralSubgroup Y
    let L_A : Subgroup Y :=
      { carrier := {y | ∃ (n : G) (hn : n ∈ N), y = φ ⟨(n, 1), hU_N1 n hn⟩}
        one_mem' := ⟨1, Subgroup.one_mem _, by
          rw [show (⟨(1, 1), hU_N1 1 (Subgroup.one_mem _)⟩ : U) = 1 from rfl, map_one]⟩
        mul_mem' := by
          rintro _ _ ⟨n₁, hn₁, rfl⟩ ⟨n₂, hn₂, rfl⟩
          exact ⟨n₁ * n₂, Subgroup.mul_mem _ hn₁ hn₂, by
            rw [← map_mul]; exact congrArg φ (Subtype.ext (Prod.ext rfl (by simp)))⟩
        inv_mem' := by
          rintro _ ⟨n, hn, rfl⟩
          exact ⟨n⁻¹, Subgroup.inv_mem _ hn, by
            rw [← map_inv]; exact congrArg φ (Subtype.ext (Prod.ext rfl (by simp)))⟩ }
    let L_B : Subgroup Y :=
      { carrier := {y | ∃ (n : G) (hn : n ∈ N), y = φ ⟨(1, n), hU_1N n hn⟩}
        one_mem' := ⟨1, Subgroup.one_mem _, by
          rw [show (⟨(1, 1), hU_1N 1 (Subgroup.one_mem _)⟩ : U) = 1 from rfl, map_one]⟩
        mul_mem' := by
          rintro _ _ ⟨n₁, hn₁, rfl⟩ ⟨n₂, hn₂, rfl⟩
          exact ⟨n₁ * n₂, Subgroup.mul_mem _ hn₁ hn₂, by
            rw [← map_mul]; exact congrArg φ (Subtype.ext (Prod.ext (by simp) rfl))⟩
        inv_mem' := by
          rintro _ ⟨n, hn, rfl⟩
          exact ⟨n⁻¹, Subgroup.inv_mem _ hn, by
            rw [← map_inv]; exact congrArg φ (Subtype.ext (Prod.ext (by simp) rfl))⟩ }
    have hLA_norm : L_A.Normal := by
      constructor
      rintro _ ⟨n, hn, rfl⟩ y
      rcases hφ_surj y with ⟨⟨⟨u₁, u₂⟩, hu⟩, rfl⟩
      refine ⟨u₁ * n * u₁⁻¹, hN_norm.conj_mem n hn u₁, ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul]
      exact congrArg φ (Subtype.ext (Prod.ext (by simp) (by simp)))
    have hLB_norm : L_B.Normal := by
      constructor
      rintro _ ⟨n, hn, rfl⟩ y
      rcases hφ_surj y with ⟨⟨⟨u₁, u₂⟩, hu⟩, rfl⟩
      refine ⟨u₂ * n * u₂⁻¹, hN_norm.conj_mem n hn u₂, ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul]
      exact congrArg φ (Subtype.ext (Prod.ext (by simp) (by simp)))
    have hα_fix_LA : ∀ y ∈ L_A, conjY α y = y := by
      rintro _ ⟨n, hn, rfl⟩
      rcases hU_N1 n hn with ⟨g, hg⟩
      have hφg : φ ⟨(n, 1), hU_N1 n hn⟩ = qE (tfJEdge hk ha hb hba g) := by
        rw [← hφ_apply g]; exact congrArg φ (Subtype.ext hg.symm)
      rw [hφg, hconjY_apply, ← hφ_apply, ← hφ_apply]
      apply congrArg φ; apply Subtype.ext
      change tfJVert hk ha hb hba ⟨α * g.1 * α⁻¹, tfJ_conj_mem hk ha hb hba α g⟩ =
        tfJVert hk ha hb hba g
      rw [hconj_vert α g hα_data.2.2.1, hα_data.1]
      change (1 * (tfDataOf hk ha hb hba g.1).u * 1⁻¹, _) = ((tfDataOf hk ha hb hba g.1).u, _)
      have hw : (tfDataOf hk ha hb hba g.1).w = 1 := congrArg Prod.snd hg
      rw [hw]; apply Prod.ext <;> simp
    have hβ_fix_LB : ∀ y ∈ L_B, conjY β y = y := by
      rintro _ ⟨n, hn, rfl⟩
      rcases hU_1N n hn with ⟨g, hg⟩
      have hφg : φ ⟨(1, n), hU_1N n hn⟩ = qE (tfJEdge hk ha hb hba g) := by
        rw [← hφ_apply g]; exact congrArg φ (Subtype.ext hg.symm)
      rw [hφg, hconjY_apply, ← hφ_apply, ← hφ_apply]
      apply congrArg φ; apply Subtype.ext
      change tfJVert hk ha hb hba ⟨β * g.1 * β⁻¹, tfJ_conj_mem hk ha hb hba β g⟩ =
        tfJVert hk ha hb hba g
      rw [hconj_vert β g hβ_data.1, hβ_data.2.1]
      change (_, 1 * (tfDataOf hk ha hb hba g.1).w * 1⁻¹) = (_, (tfDataOf hk ha hb hba g.1).w)
      have hu : (tfDataOf hk ha hb hba g.1).u = 1 := congrArg Prod.fst hg
      rw [hu]; apply Prod.ext <;> simp
    have hfin3_cover : ∀ x1 x2 x3 j : Fin 3, x2 ≠ x1 → x3 ≠ x2 → x3 ≠ x1 → j = x1 ∨ j = x2 ∨ j = x3 := by
      intro x1 x2 x3 j h1 h2 h3
      by_cases hj1 : j = x1
      · exact Or.inl hj1
      · by_cases hj2 : j = x2
        · exact Or.inr (Or.inl hj2)
        · right; right; apply Fin.ext
          have := x1.isLt; have := x2.isLt; have := x3.isLt; have := j.isLt
          have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2
          have := Fin.val_ne_of_ne h3; have := Fin.val_ne_of_ne hj1
          have := Fin.val_ne_of_ne hj2
          omega
    have hcent_of_fix_cycle : ∀ (L : Subgroup Y), L.Normal →
        ∀ (r : (tfMap hk ha hb hba).rubikGroup),
        (∀ y ∈ L, conjY r y = y) →
        (∀ i : Fin 3, (tfDataOf hk ha hb hba r).π i ≠ i) →
        ∀ ℓ ∈ L, ∀ y : Y, ℓ * y * ℓ⁻¹ * y⁻¹ ∈ centralSubgroup Y := by
      intro L hLn r hfix hπne ℓ hℓ y
      have hslot : ∀ (i : Fin 3) (x : Y), x ∈ X i → ℓ * x * ℓ⁻¹ * x⁻¹ ∈ centralSubgroup Y := by
        intro i x hx
        let c := ℓ * x * ℓ⁻¹ * x⁻¹
        have hcL : c ∈ L := by
          have : c = ℓ * (x * ℓ⁻¹ * x⁻¹) := by dsimp only [c]; simp only [mul_assoc]
          rw [this]; exact Subgroup.mul_mem _ hℓ (hLn.conj_mem _ (Subgroup.inv_mem _ hℓ) x)
        have hc0 : c ∈ X i := Subgroup.mul_mem _ ((hX_norm i).conj_mem x hx ℓ) (Subgroup.inv_mem _ hx)
        let σ := (tfDataOf hk ha hb hba r).π
        have hc1 : c ∈ X (σ i) := by rw [← hfix c hcL]; exact hconjY_X r i c hc0
        have hc2 : c ∈ X (σ (σ i)) := by rw [← hfix c hcL]; exact hconjY_X r (σ i) c hc1
        have hne1 : σ i ≠ i := hπne i
        have hne2 : σ (σ i) ≠ σ i := hπne (σ i)
        have hne3 : σ (σ i) ≠ i := perm_fin3_sq_ne σ hπne i
        have hall_X : ∀ j : Fin 3, c ∈ X j := fun j => by
          rcases hfin3_cover i (σ i) (σ (σ i)) j hne1 hne2 hne3 with rfl | rfl | rfl <;> assumption
        exact hX_inter_cent c (hall_X 0) (hall_X 1) (hall_X 2)
      rcases hY_decomp y with ⟨x0, x1, x2, fl, hx0, hx1, hx2, rfl⟩
      have hstep : ∀ u v : Y, ℓ * u * ℓ⁻¹ * u⁻¹ ∈ centralSubgroup Y →
          ℓ * v * ℓ⁻¹ * v⁻¹ ∈ centralSubgroup Y →
          ℓ * (u * v) * ℓ⁻¹ * (u * v)⁻¹ ∈ centralSubgroup Y := by
        intro u v hu hv
        have hident : ℓ * (u * v) * ℓ⁻¹ * (u * v)⁻¹ =
            (ℓ * u * ℓ⁻¹ * u⁻¹) * (u * (ℓ * v * ℓ⁻¹ * v⁻¹) * u⁻¹) := by group
        have hconj_c : u * (ℓ * v * ℓ⁻¹ * v⁻¹) * u⁻¹ = ℓ * v * ℓ⁻¹ * v⁻¹ := by
          rw [hv u]; group
        rw [hident, hconj_c]; exact Subgroup.mul_mem _ hu hv
      have hfl0 : ℓ * qE (1, fl) * ℓ⁻¹ * (qE (1, fl))⁻¹ ∈ centralSubgroup Y := by
        have : ℓ * qE (1, fl) * ℓ⁻¹ * (qE (1, fl))⁻¹ = 1 := by rw [hfl_cent fl ℓ]; group
        rw [this]; exact Subgroup.one_mem _
      exact hstep _ _ (hstep _ _ (hstep _ _ (hslot 0 x0 hx0) (hslot 1 x1 hx1)) (hslot 2 x2 hx2)) hfl0
    have hLA_comm_cent := hcent_of_fix_cycle L_A hLA_norm α hα_fix_LA
      (fun i => by rw [hα_data.2.2.2]; fin_cases i <;> decide)
    have hLB_comm_cent := hcent_of_fix_cycle L_B hLB_norm β hβ_fix_LB
      (fun i => by rw [hβ_data.2.2]; fin_cases i <;> decide)
    -- Reusable lemma: any hom ψ : U →* Q into an abelian group kills (1, G') and (G', 1)
    have hcomm_side : ∀ {Q : Type} [Group Q] (f : ∀ n ∈ N, Q),
        (∀ x y : Q, x * y = y * x) →
        f 1 (Subgroup.one_mem _) = 1 →
        (∀ x hx y hy, f (x * y) (Subgroup.mul_mem _ hx hy) = f x hx * f y hy) →
        (∀ x hx, f x⁻¹ (Subgroup.inv_mem _ hx) = (f x hx)⁻¹) →
        (∀ m hm g, f (g * m * g⁻¹) (hN_norm.conj_mem m hm g) = f m hm) →
        (∀ n hn g, f (n * g * n⁻¹ * g⁻¹)
          (by have : n * g * n⁻¹ * g⁻¹ = n * (g * n⁻¹ * g⁻¹) := by group
              rw [this]; exact Subgroup.mul_mem _ hn (hN_norm.conj_mem _ (Subgroup.inv_mem _ hn) g)) = 1) →
        ∀ g : G, Abelianization.of g = 1 → ∃ hn : g ∈ N, f g hn = 1 := by
      intro Q _ f _ hf1 hfmul hfinv hfconj hfcomm
      let M : Subgroup G :=
        { carrier := {g | ∃ hn : g ∈ N, f g hn = 1}
          one_mem' := ⟨Subgroup.one_mem _, hf1⟩
          mul_mem' := fun {x y} ⟨hx, hfx⟩ ⟨hy, hfy⟩ =>
            ⟨Subgroup.mul_mem _ hx hy, by rw [hfmul x hx y hy, hfx, hfy, one_mul]⟩
          inv_mem' := fun {x} ⟨hx, hfx⟩ =>
            ⟨Subgroup.inv_mem _ hx, by rw [hfinv x hx, hfx, inv_one]⟩ }
      have hM_norm : M.Normal := by
        constructor
        rintro m ⟨hm, hfm⟩ g
        exact ⟨hN_norm.conj_mem m hm g, (hfconj m hm g).trans hfm⟩
      have hM_comm : ∀ q₁ q₂ : G ⧸ M, q₁ * q₂ = q₂ * q₁ := by
        intro q₁ q₂
        rcases QuotientGroup.mk_surjective q₁ with ⟨g₁, rfl⟩
        rcases QuotientGroup.mk_surjective q₂ with ⟨g₂, rfl⟩
        have hn_cent : ∀ n ∈ N, ∀ g : G,
            QuotientGroup.mk' M n * QuotientGroup.mk' M g =
              QuotientGroup.mk' M g * QuotientGroup.mk' M n := by
          intro n hn g
          have hmem : n * g * n⁻¹ * g⁻¹ ∈ M := ⟨_, hfcomm n hn g⟩
          have hq1 : QuotientGroup.mk' M (n * g * n⁻¹ * g⁻¹) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr hmem
          simp only [map_mul, map_inv] at hq1
          calc QuotientGroup.mk' M n * QuotientGroup.mk' M g
              = (QuotientGroup.mk' M n * QuotientGroup.mk' M g *
                  (QuotientGroup.mk' M n)⁻¹ * (QuotientGroup.mk' M g)⁻¹) *
                  (QuotientGroup.mk' M g * QuotientGroup.mk' M n) := by group
            _ = QuotientGroup.mk' M g * QuotientGroup.mk' M n := by rw [hq1, one_mul]
        rcases hG_decomp g₁ with ⟨n₁, m₁, hn₁, rfl⟩
        rcases hG_decomp g₂ with ⟨n₂, m₂, hn₂, rfl⟩
        change QuotientGroup.mk' M (n₁ * aG ^ m₁) * QuotientGroup.mk' M (n₂ * aG ^ m₂) =
          QuotientGroup.mk' M (n₂ * aG ^ m₂) * QuotientGroup.mk' M (n₁ * aG ^ m₁)
        simp only [map_mul, map_pow]
        have hpow : QuotientGroup.mk' M aG ^ m₁ * QuotientGroup.mk' M aG ^ m₂ =
            QuotientGroup.mk' M aG ^ m₂ * QuotientGroup.mk' M aG ^ m₁ := by
          rw [← pow_add, add_comm, pow_add]
        have c1 := hn_cent n₁ hn₁ n₂
        have c2 : QuotientGroup.mk' M n₂ * (QuotientGroup.mk' M aG ^ m₁) =
            (QuotientGroup.mk' M aG ^ m₁) * QuotientGroup.mk' M n₂ := by
          simpa [map_pow] using hn_cent n₂ hn₂ (aG ^ m₁)
        have c3 : QuotientGroup.mk' M n₁ * (QuotientGroup.mk' M aG ^ m₂) =
            (QuotientGroup.mk' M aG ^ m₂) * QuotientGroup.mk' M n₁ := by
          simpa [map_pow] using hn_cent n₁ hn₁ (aG ^ m₂)
        calc QuotientGroup.mk' M n₁ * QuotientGroup.mk' M aG ^ m₁ *
              (QuotientGroup.mk' M n₂ * QuotientGroup.mk' M aG ^ m₂)
            = QuotientGroup.mk' M n₁ * (QuotientGroup.mk' M aG ^ m₁ * QuotientGroup.mk' M n₂) *
                QuotientGroup.mk' M aG ^ m₂ := by group
          _ = (QuotientGroup.mk' M n₁ * QuotientGroup.mk' M n₂) *
                (QuotientGroup.mk' M aG ^ m₁ * QuotientGroup.mk' M aG ^ m₂) := by rw [← c2]; group
          _ = QuotientGroup.mk' M n₂ * (QuotientGroup.mk' M n₁ * QuotientGroup.mk' M aG ^ m₂) *
                QuotientGroup.mk' M aG ^ m₁ := by rw [c1, hpow]; group
          _ = QuotientGroup.mk' M n₂ * QuotientGroup.mk' M aG ^ m₂ *
                (QuotientGroup.mk' M n₁ * QuotientGroup.mk' M aG ^ m₁) := by rw [c3]; group
      intro g hg
      exact mem_normal_of_abelian_quotient M hM_comm hg
    have hcomm_to_ab : ∀ {Q : Type} [Group Q] (ψ : U →* Q),
        (∀ x y : Q, x * y = y * x) →
        (∀ g : G, Abelianization.of g = 1 → ∃ hn : g ∈ N, ψ ⟨(1, g), hU_1N g hn⟩ = 1) ∧
        (∀ g : G, Abelianization.of g = 1 → ∃ hn : g ∈ N, ψ ⟨(g, 1), hU_N1 g hn⟩ = 1) := by
      intro Q _ ψ hQcomm
      constructor
      · refine hcomm_side (Q := Q) (fun n hn => ψ ⟨(1, n), hU_1N n hn⟩) hQcomm
          (by rw [show (⟨(1, 1), hU_1N 1 (Subgroup.one_mem _)⟩ : U) = 1 from rfl, map_one])
          (fun x hx y hy => by rw [← map_mul]; congr 1)
          (fun x hx => by rw [← map_inv]; congr 1)
          (fun m hm g => by
            have hc : (⟨(1, g * m * g⁻¹), hU_1N _ (hN_norm.conj_mem m hm g)⟩ : U) =
                ⟨(g, g), hU_diag g⟩ * ⟨(1, m), hU_1N m hm⟩ * ⟨(g, g), hU_diag g⟩⁻¹ := by
              apply Subtype.ext; apply Prod.ext <;> simp
            rw [hc, map_mul, map_mul, map_inv, hQcomm (ψ _) (ψ ⟨(1, m), _⟩),
              mul_assoc, mul_inv_cancel, mul_one])
          (fun n hn g => by
            have hng : n * g * n⁻¹ * g⁻¹ ∈ N := by
              have : n * g * n⁻¹ * g⁻¹ = n * (g * n⁻¹ * g⁻¹) := by group
              rw [this]; exact Subgroup.mul_mem _ hn (hN_norm.conj_mem _ (Subgroup.inv_mem _ hn) g)
            have hc : (⟨(1, n * g * n⁻¹ * g⁻¹), hU_1N _ hng⟩ : U) =
                ⟨(1, n), hU_1N n hn⟩ * ⟨(g, g), hU_diag g⟩ *
                  ⟨(1, n), hU_1N n hn⟩⁻¹ * ⟨(g, g), hU_diag g⟩⁻¹ := by
              apply Subtype.ext; apply Prod.ext <;> simp
            rw [hc, map_mul, map_mul, map_mul, map_inv, map_inv]
            let x := ψ ⟨(1, n), hU_1N n hn⟩
            let y := ψ ⟨(g, g), hU_diag g⟩
            change x * y * x⁻¹ * y⁻¹ = 1
            rw [hQcomm x y, mul_assoc y x x⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel])
      · refine hcomm_side (Q := Q) (fun n hn => ψ ⟨(n, 1), hU_N1 n hn⟩) hQcomm
          (by rw [show (⟨(1, 1), hU_N1 1 (Subgroup.one_mem _)⟩ : U) = 1 from rfl, map_one])
          (fun x hx y hy => by rw [← map_mul]; congr 1)
          (fun x hx => by rw [← map_inv]; congr 1)
          (fun m hm g => by
            have hc : (⟨(g * m * g⁻¹, 1), hU_N1 _ (hN_norm.conj_mem m hm g)⟩ : U) =
                ⟨(g, g), hU_diag g⟩ * ⟨(m, 1), hU_N1 m hm⟩ * ⟨(g, g), hU_diag g⟩⁻¹ := by
              apply Subtype.ext; apply Prod.ext <;> simp
            rw [hc, map_mul, map_mul, map_inv, hQcomm (ψ _) (ψ ⟨(m, 1), _⟩),
              mul_assoc, mul_inv_cancel, mul_one])
          (fun n hn g => by
            have hng : n * g * n⁻¹ * g⁻¹ ∈ N := by
              have : n * g * n⁻¹ * g⁻¹ = n * (g * n⁻¹ * g⁻¹) := by group
              rw [this]; exact Subgroup.mul_mem _ hn (hN_norm.conj_mem _ (Subgroup.inv_mem _ hn) g)
            have hc : (⟨(n * g * n⁻¹ * g⁻¹, 1), hU_N1 _ hng⟩ : U) =
                ⟨(n, 1), hU_N1 n hn⟩ * ⟨(g, g), hU_diag g⟩ *
                  ⟨(n, 1), hU_N1 n hn⟩⁻¹ * ⟨(g, g), hU_diag g⟩⁻¹ := by
              apply Subtype.ext; apply Prod.ext <;> simp
            rw [hc, map_mul, map_mul, map_mul, map_inv, map_inv]
            let x := ψ ⟨(n, 1), hU_N1 n hn⟩
            let y := ψ ⟨(g, g), hU_diag g⟩
            change x * y * x⁻¹ * y⁻¹ = 1
            rw [hQcomm x y, mul_assoc y x x⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel])
    -- Step A: Q := Y ⧸ centralSubgroup Y is abelian
    have hCZ_norm : (centralSubgroup Y).Normal := by
      constructor
      intro z hz y w
      have hc : y * z * y⁻¹ = z := by rw [hz y]; group
      rw [hc]; exact hz w
    let qZ : Y →* Y ⧸ centralSubgroup Y := QuotientGroup.mk' (centralSubgroup Y)
    have hQ_comm : ∀ q₁ q₂ : Y ⧸ centralSubgroup Y, q₁ * q₂ = q₂ * q₁ := by
      intro q₁ q₂
      rcases QuotientGroup.mk_surjective q₁ with ⟨y₁, rfl⟩
      rcases QuotientGroup.mk_surjective q₂ with ⟨y₂, rfl⟩
      rcases hφ_surj y₁ with ⟨u₁, rfl⟩
      rcases hφ_surj y₂ with ⟨u₂, rfl⟩
      rcases hU_decomp u₁ with ⟨n₁, n₂, m₁, hn₁, hn₂, hu₁⟩
      rcases hU_decomp u₂ with ⟨n₁', n₂', m₂, hn₁', hn₂', hu₂⟩
      have hcent_A : ∀ (n : G) (hn : n ∈ N) (q : Y ⧸ centralSubgroup Y),
          qZ (φ ⟨(n, 1), hU_N1 n hn⟩) * q = q * qZ (φ ⟨(n, 1), hU_N1 n hn⟩) := by
        intro n hn q
        rcases QuotientGroup.mk_surjective q with ⟨y, rfl⟩
        have hc := hLA_comm_cent (φ ⟨(n, 1), hU_N1 n hn⟩) ⟨n, hn, rfl⟩ y
        have hq1 : qZ (φ ⟨(n, 1), hU_N1 n hn⟩ * y * (φ ⟨(n, 1), hU_N1 n hn⟩)⁻¹ * y⁻¹) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hc
        simp only [map_mul, map_inv] at hq1
        calc qZ (φ ⟨(n, 1), hU_N1 n hn⟩) * qZ y
            = (qZ (φ ⟨(n, 1), hU_N1 n hn⟩) * qZ y * (qZ (φ ⟨(n, 1), hU_N1 n hn⟩))⁻¹ * (qZ y)⁻¹) *
                (qZ y * qZ (φ ⟨(n, 1), hU_N1 n hn⟩)) := by group
          _ = qZ y * qZ (φ ⟨(n, 1), hU_N1 n hn⟩) := by rw [hq1, one_mul]
      have hcent_B : ∀ (n : G) (hn : n ∈ N) (q : Y ⧸ centralSubgroup Y),
          qZ (φ ⟨(1, n), hU_1N n hn⟩) * q = q * qZ (φ ⟨(1, n), hU_1N n hn⟩) := by
        intro n hn q
        rcases QuotientGroup.mk_surjective q with ⟨y, rfl⟩
        have hc := hLB_comm_cent (φ ⟨(1, n), hU_1N n hn⟩) ⟨n, hn, rfl⟩ y
        have hq1 : qZ (φ ⟨(1, n), hU_1N n hn⟩ * y * (φ ⟨(1, n), hU_1N n hn⟩)⁻¹ * y⁻¹) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hc
        simp only [map_mul, map_inv] at hq1
        calc qZ (φ ⟨(1, n), hU_1N n hn⟩) * qZ y
            = (qZ (φ ⟨(1, n), hU_1N n hn⟩) * qZ y * (qZ (φ ⟨(1, n), hU_1N n hn⟩))⁻¹ * (qZ y)⁻¹) *
                (qZ y * qZ (φ ⟨(1, n), hU_1N n hn⟩)) := by group
          _ = qZ y * qZ (φ ⟨(1, n), hU_1N n hn⟩) := by rw [hq1, one_mul]
      have hu₁' : u₁ = ⟨(n₁, 1), hU_N1 n₁ hn₁⟩ * ⟨(1, n₂), hU_1N n₂ hn₂⟩ *
          ⟨(aG, aG), hU_diag aG⟩ ^ m₁ := Subtype.ext hu₁
      have hu₂' : u₂ = ⟨(n₁', 1), hU_N1 n₁' hn₁'⟩ * ⟨(1, n₂'), hU_1N n₂' hn₂'⟩ *
          ⟨(aG, aG), hU_diag aG⟩ ^ m₂ := Subtype.ext hu₂
      change qZ (φ u₁) * qZ (φ u₂) = qZ (φ u₂) * qZ (φ u₁)
      rw [hu₁', hu₂']; simp only [map_mul, map_pow]
      exact comm6_mul _ _ _ _ _ _ (hcent_A n₁ hn₁) (hcent_B n₂ hn₂)
        (hcent_A n₁' hn₁') (hcent_B n₂' hn₂') (by rw [← pow_add, add_comm, pow_add])
    -- Step B: conjY α acts trivially mod centralSubgroup Y, forcing Y to be abelian!
    have hα_mod_cent : ∀ y : Y, conjY α y * y⁻¹ ∈ centralSubgroup Y := by
      intro y
      rcases hφ_surj y with ⟨⟨⟨u₁, u₂⟩, ⟨g, hg⟩⟩, rfl⟩
      have hφg : φ ⟨(u₁, u₂), ⟨g, hg⟩⟩ = qE (tfJEdge hk ha hb hba g) := by
        rw [← hφ_apply g]; congr 1; exact Subtype.ext hg.symm
      rw [hφg, hconjY_apply, ← hφ_apply, ← hφg]
      let bInv : G := ⟨b⁻¹, Subgroup.inv_mem _ (tfMatching_mem 2)⟩
      have hgu : (tfDataOf hk ha hb hba g.1).u = u₁ := congrArg Prod.fst hg
      have hgw : (tfDataOf hk ha hb hba g.1).w = u₂ := congrArg Prod.snd hg
      have hcv : tfJVert hk ha hb hba ⟨α * g.1 * α⁻¹, tfJ_conj_mem hk ha hb hba α g⟩ =
          (u₁, bInv * u₂ * bInv⁻¹) := by
        rw [hconj_vert α g hα_data.2.2.1, hα_data.1, hα_data.2.1, hgu, hgw]
        apply Prod.ext <;> simp [bInv]
      rcases (hcomm_to_ab (qZ.comp φ) hQ_comm).1 (bInv * u₂ * bInv⁻¹ * u₂⁻¹)
        (ab_of_commutator_eq_one bInv u₂) with ⟨hN_c, hψ_c⟩
      have hmul : (⟨tfJVert hk ha hb hba ⟨α * g.1 * α⁻¹, tfJ_conj_mem hk ha hb hba α g⟩,
          ⟨_, rfl⟩⟩ : U) * (⟨(u₁, u₂), ⟨g, hg⟩⟩ : U)⁻¹ =
          ⟨(1, bInv * u₂ * bInv⁻¹ * u₂⁻¹), hU_1N _ hN_c⟩ := by
        apply Subtype.ext
        change tfJVert hk ha hb hba ⟨α * g.1 * α⁻¹, tfJ_conj_mem hk ha hb hba α g⟩ * (u₁, u₂)⁻¹ =
          (1, bInv * u₂ * bInv⁻¹ * u₂⁻¹)
        rw [hcv]; apply Prod.ext <;> simp
      have hq : qZ (φ ⟨tfJVert hk ha hb hba ⟨α * g.1 * α⁻¹, tfJ_conj_mem hk ha hb hba α g⟩,
          ⟨_, rfl⟩⟩ * (φ ⟨(u₁, u₂), ⟨g, hg⟩⟩)⁻¹) = 1 := by
        rw [← map_inv, ← map_mul, hmul]
        exact hψ_c
      exact (QuotientGroup.eq_one_iff _).mp hq
    have hY_comm : ∀ y₁ y₂ : Y, y₁ * y₂ = y₂ * y₁ := by
      have hXi_comm : ∀ (i : Fin 3) (x₁ x₂ : Y), x₁ ∈ X i → x₂ ∈ X i → x₁ * x₂ = x₂ * x₁ := by
        intro i x₁ x₂ hx₁ hx₂
        let z := conjY α x₁ * x₁⁻¹
        have hz : z ∈ centralSubgroup Y := hα_mod_cent x₁
        have hx₁_eq : x₁ = z⁻¹ * conjY α x₁ := by
          dsimp only [z]; rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
        have hαx₁ : conjY α x₁ ∈ X (rhoFin3 i) := by
          rw [← hα_data.2.2.2]; exact hconjY_X α i x₁ hx₁
        have c1 := hX_comm (rhoFin3 i) i (rhoFin3_ne i) _ hαx₁ x₂ hx₂
        have c2 : z⁻¹ * x₂ = x₂ * z⁻¹ := ((Subgroup.inv_mem _ hz) x₂).symm
        calc x₁ * x₂ = (z⁻¹ * conjY α x₁) * x₂ := congrArg (· * x₂) hx₁_eq
          _ = z⁻¹ * (conjY α x₁ * x₂) := mul_assoc _ _ _
          _ = z⁻¹ * (x₂ * conjY α x₁) := congrArg (z⁻¹ * ·) c1
          _ = (z⁻¹ * x₂) * conjY α x₁ := (mul_assoc _ _ _).symm
          _ = (x₂ * z⁻¹) * conjY α x₁ := congrArg (· * conjY α x₁) c2
          _ = x₂ * (z⁻¹ * conjY α x₁) := mul_assoc _ _ _
          _ = x₂ * x₁ := congrArg (x₂ * ·) hx₁_eq.symm
      have hX_all_comm : ∀ (i j : Fin 3) (x₁ x₂ : Y), x₁ ∈ X i → x₂ ∈ X j → x₁ * x₂ = x₂ * x₁ := by
        intro i j x₁ x₂ hx₁ hx₂
        by_cases h : i = j
        · subst h; exact hXi_comm i x₁ x₂ hx₁ hx₂
        · exact hX_comm i j h x₁ hx₁ x₂ hx₂
      intro y₁ y₂
      rcases hY_decomp y₁ with ⟨a0, a1, a2, fl1, ha0, ha1, ha2, rfl⟩
      rcases hY_decomp y₂ with ⟨b0, b1, b2, fl2, hb0, hb1, hb2, rfl⟩
      exact comm4_mul a0 a1 a2 (qE (1, fl1)) b0 b1 b2 (qE (1, fl2))
        (hX_all_comm 0 0 a0 b0 ha0 hb0) (hX_all_comm 0 1 a0 b1 ha0 hb1)
        (hX_all_comm 0 2 a0 b2 ha0 hb2) (hfl_cent fl2 a0)
        (hX_all_comm 1 0 a1 b0 ha1 hb0) (hX_all_comm 1 1 a1 b1 ha1 hb1)
        (hX_all_comm 1 2 a1 b2 ha1 hb2) (hfl_cent fl2 a1)
        (hX_all_comm 2 0 a2 b0 ha2 hb0) (hX_all_comm 2 1 a2 b1 ha2 hb1)
        (hX_all_comm 2 2 a2 b2 ha2 hb2) (hfl_cent fl2 a2)
        (hfl_cent fl1 (b0 * b1 * b2 * qE (1, fl2))).symm
    -- Step C: Since Y is abelian, conjY α = id, flips vanish, and qE depends only on ∏ ab(y i)
    have hα_id : ∀ y : Y, conjY α y = y := by
      intro y
      rcases hφ_surj y with ⟨⟨⟨u₁, u₂⟩, ⟨g, hg⟩⟩, rfl⟩
      have hφg : φ ⟨(u₁, u₂), ⟨g, hg⟩⟩ = qE (tfJEdge hk ha hb hba g) := by
        rw [← hφ_apply g]; congr 1; exact Subtype.ext hg.symm
      rw [hφg, hconjY_apply, ← hφ_apply, ← hφg]
      let bInv : G := ⟨b⁻¹, Subgroup.inv_mem _ (tfMatching_mem 2)⟩
      have hgu : (tfDataOf hk ha hb hba g.1).u = u₁ := congrArg Prod.fst hg
      have hgw : (tfDataOf hk ha hb hba g.1).w = u₂ := congrArg Prod.snd hg
      have hcv : tfJVert hk ha hb hba ⟨α * g.1 * α⁻¹, tfJ_conj_mem hk ha hb hba α g⟩ =
          (u₁, bInv * u₂ * bInv⁻¹) := by
        rw [hconj_vert α g hα_data.2.2.1, hα_data.1, hα_data.2.1, hgu, hgw]
        apply Prod.ext <;> simp [bInv]
      rcases (hcomm_to_ab φ hY_comm).1 (bInv * u₂ * bInv⁻¹ * u₂⁻¹)
        (ab_of_commutator_eq_one bInv u₂) with ⟨hN_c, hφ_c⟩
      apply eq_of_mul_inv_eq_one
      rw [← map_inv, ← map_mul]
      have hmul : (⟨tfJVert hk ha hb hba ⟨α * g.1 * α⁻¹, tfJ_conj_mem hk ha hb hba α g⟩,
          ⟨_, rfl⟩⟩ : U) * (⟨(u₁, u₂), ⟨g, hg⟩⟩ : U)⁻¹ =
          ⟨(1, bInv * u₂ * bInv⁻¹ * u₂⁻¹), hU_1N _ hN_c⟩ := by
        apply Subtype.ext
        change tfJVert hk ha hb hba ⟨α * g.1 * α⁻¹, tfJ_conj_mem hk ha hb hba α g⟩ * (u₁, u₂)⁻¹ =
          (1, bInv * u₂ * bInv⁻¹ * u₂⁻¹)
        rw [hcv]; apply Prod.ext <;> simp
      rw [hmul]; exact hφ_c
    have hY_pow_k : ∀ y : Y, y ^ k = 1 := by
      intro y
      rcases hφ_surj y with ⟨u, rfl⟩
      rcases hU_decomp u with ⟨n₁, n₂, m, hn₁, hn₂, hu⟩
      have hu' : u = ⟨(n₁, 1), hU_N1 n₁ hn₁⟩ * ⟨(1, n₂), hU_1N n₂ hn₂⟩ *
          ⟨(aG, aG), hU_diag aG⟩ ^ m := Subtype.ext hu
      rw [hu', map_mul, map_mul, map_pow, mul_pow_of_comm hY_comm, mul_pow_of_comm hY_comm]
      have h1 : φ ⟨(n₁, 1), hU_N1 n₁ hn₁⟩ ^ k = 1 := by
        rw [← map_pow]
        have hab1 : Abelianization.of (n₁ ^ k) = 1 := by rw [map_pow]; exact tfG_ab_pow_k hk ha hb n₁
        rcases (hcomm_to_ab φ hY_comm).2 (n₁ ^ k) hab1 with ⟨hn1k, hφ1⟩
        have heq : (⟨(n₁, 1), hU_N1 n₁ hn₁⟩ : U) ^ k = ⟨(n₁ ^ k, 1), hU_N1 _ hn1k⟩ := by
          apply Subtype.ext; apply Prod.ext <;> simp
        rw [heq]; exact hφ1
      have h2 : φ ⟨(1, n₂), hU_1N n₂ hn₂⟩ ^ k = 1 := by
        rw [← map_pow]
        have hab2 : Abelianization.of (n₂ ^ k) = 1 := by rw [map_pow]; exact tfG_ab_pow_k hk ha hb n₂
        rcases (hcomm_to_ab φ hY_comm).1 (n₂ ^ k) hab2 with ⟨hn2k, hφ2⟩
        have heq : (⟨(1, n₂), hU_1N n₂ hn₂⟩ : U) ^ k = ⟨(1, n₂ ^ k), hU_1N _ hn2k⟩ := by
          apply Subtype.ext; apply Prod.ext <;> simp
        rw [heq]; exact hφ2
      have h3 : (φ ⟨(aG, aG), hU_diag aG⟩ ^ m) ^ k = 1 := by
        have hk_eq : φ ⟨(aG, aG), hU_diag aG⟩ ^ k = 1 := by
          rw [← map_pow]
          have ha_k : aG ^ k = 1 := by apply Subtype.ext; exact isFullCycle_pow_card (odd_pos hk) ha
          have heq : (⟨(aG, aG), hU_diag aG⟩ : U) ^ k = 1 := by
            apply Subtype.ext; apply Prod.ext <;> simp [ha_k]
          rw [heq, map_one]
        rw [← pow_mul, mul_comm m k, pow_mul, hk_eq, one_pow]
      rw [h1, h2, h3, one_mul, one_mul]
    have hfl_one : ∀ fl : ZeroSum (Fin 3) 2, qE (1, fl) = 1 := by
      intro fl
      have hsq : qE (1, fl) ^ 2 = 1 := by
        rw [← map_pow]
        have hfl2 : ((1 : Fin 3 → G), fl) ^ 2 = 1 := by
          rw [sq]; apply Prod.ext
          · exact mul_one 1
          · apply Subtype.ext; funext j
            change fl.1 j * fl.1 j = 1
            have : Multiplicative.toAdd (fl.1 j) + Multiplicative.toAdd (fl.1 j) = 0 := by
              generalize Multiplicative.toAdd (fl.1 j) = t; fin_cases t <;> rfl
            exact Multiplicative.toAdd.injective this
        rw [hfl2, map_one]
      have hk1 := hY_pow_k (qE (1, fl))
      have ⟨m, hm⟩ := hk
      calc qE (1, fl) = (qE (1, fl) ^ 2) ^ m * qE (1, fl) := by rw [hsq, one_pow, one_mul]
        _ = qE (1, fl) ^ (2 * m + 1) := by rw [← pow_mul, ← pow_succ]
        _ = qE (1, fl) ^ k := congrArg (qE (1, fl) ^ ·) hm.symm
        _ = 1 := hk1
    have hemb_shift : ∀ (i : Fin 3) (g : G), qE (embE (rhoFin3 i) g) = qE (embE i g) := by
      intro i g
      have h1 := hα_id (qE (embE i g))
      rw [hconjY_emb α i g, hα_data.2.2.2] at h1
      have hinner : qE (embE (rhoFin3 i) ((tfDataOf hk ha hb hba α).y i * g *
          ((tfDataOf hk ha hb hba α).y i)⁻¹)) = qE (embE (rhoFin3 i) g) := by
        rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv,
          hY_comm (qE (embE _ _)) (qE (embE _ g)), mul_assoc, mul_inv_cancel, mul_one]
      exact hinner.symm.trans h1
    have hemb_eq : ∀ (i : Fin 3) (g : G), qE (embE i g) = qE (embE 0 g) := by
      intro i g
      have hfin3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hfin3 with rfl | rfl | rfl
      · rfl
      · simpa [show rhoFin3 0 = 1 by decide] using hemb_shift 0 g
      · calc qE (embE 2 g) = qE (embE (rhoFin3 1) g) := by rw [show rhoFin3 1 = 2 by decide]
          _ = qE (embE 1 g) := hemb_shift 1 g
          _ = qE (embE (rhoFin3 0) g) := by rw [show rhoFin3 0 = 1 by decide]
          _ = qE (embE 0 g) := hemb_shift 0 g
    rintro ⟨y, fl⟩ ⟨hy_ab, _⟩
    refine (QuotientGroup.eq_one_iff _).mp ?_
    have hdecomp : (y, fl) = embE 0 (y 0) * embE 1 (y 1) * embE 2 (y 2) * (1, fl) := by
      apply Prod.ext
      · funext j
        change y j = (embE 0 (y 0)).1 j * (embE 1 (y 1)).1 j * (embE 2 (y 2)).1 j * 1
        rw [hembE, hembE, hembE]; dsimp only
        fin_cases j <;> simp
      · change fl = 1 * 1 * 1 * fl; simp only [one_mul]
    change qE (y, fl) = 1
    rw [hdecomp, map_mul, map_mul, map_mul, hfl_one fl, mul_one,
      hemb_eq 1 (y 1), hemb_eq 2 (y 2), ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    have hy_prod : (∏ i : Fin 3, Abelianization.of (y i)) = 1 := hy_ab
    have hab0 : Abelianization.of (y 0 * y 1 * y 2) = 1 := by
      simpa [Fin.prod_univ_three, map_mul] using hy_prod
    have hker_comm : ∀ q₁ q₂ : G ⧸ (qE.comp (embE 0)).ker, q₁ * q₂ = q₂ * q₁ := by
      intro q₁ q₂
      rcases QuotientGroup.mk_surjective q₁ with ⟨g₁, rfl⟩
      rcases QuotientGroup.mk_surjective q₂ with ⟨g₂, rfl⟩
      apply QuotientGroup.eq.mpr
      show qE (embE 0 ((g₁ * g₂)⁻¹ * (g₂ * g₁))) = 1
      simp only [map_mul, map_inv]
      let u := qE (embE 0 g₁); let v := qE (embE 0 g₂)
      change (u * v)⁻¹ * (v * u) = 1
      rw [hY_comm v u, inv_mul_cancel]
    exact mem_normal_of_abelian_quotient (qE.comp (embE 0)).ker hker_comm hab0

/-! ## Sufficiency of Theorem B, Kernels `H₁, H₂`, and Exact Order on `mkThreeFaceMap` -/

theorem tfMap_mem_rubikGroup_iff
    (g : Equiv.Perm (Fin 2 × Fin 3 × Fin k) × Equiv.Perm (Fin 2 × Fin 3 × Fin k)) :
    g ∈ (tfMap hk ha hb hba).rubikGroup ↔ ThreeFaceAllowed a b g.1 g.2 := by
  constructor
  · exact mkThreeFaceMap_rubikGroup_le_allowed hk ha hb hba
  · rintro ⟨u, w, exch, π, y, flip, hsg, hχ, hab, hfl, hc, hs⟩
    set G := tfG a b
    let vtarget := mkVertEl u w exch
    rcases tfVertHom_surjective hk ha hb hba vtarget with ⟨g₁, hg₁⟩
    rcases (tfVertHom_eq_iff hk ha hb hba g₁ u w exch).mp hg₁ with ⟨h1u, h1w, h1e⟩
    have hπ_diff_even : π * (tfPiHom hk ha hb hba g₁)⁻¹ ∈ alternatingGroup (Fin 3) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hsg]
      change (if exch then -1 else 1) * (Equiv.Perm.sign (tfDataOf hk ha hb hba g₁).π)⁻¹ = 1
      rw [(tfDataOf_realizes hk ha hb hba g₁).1, h1e]
      cases exch <;> decide
    have hex_g₂ : ∃ g₂ : (tfMap hk ha hb hba).rubikGroup,
        tfVertHom hk ha hb hba g₂ = vtarget ∧ tfPiHom hk ha hb hba g₂ = π := by
      by_cases hexχ : ∃ χ : G →* Multiplicative (ZMod 3),
          χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 ∧
          χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1)
      · rcases hexχ with ⟨χ, hχa, hχb⟩
        refine ⟨g₁, hg₁, ?_⟩
        change (tfDataOf hk ha hb hba g₁).π = π
        rw [(tfDataOf_realizes hk ha hb hba g₁).2.1 χ hχa hχb, hχ χ hχa hχb, h1e, h1u, h1w]
      · have hne : ∃ h₀ ∈ (tfVertHom hk ha hb hba).ker, tfPiHom hk ha hb hba h₀ ≠ 1 := by
          by_contra hall; push Not at hall
          exact hexχ ((tfMap_h3_iso hk ha hb hba).2.mpr hall)
        rcases hne with ⟨h₀, hh₀, hpi₀⟩
        have hpi₀_even : tfPiHom hk ha hb hba h₀ ∈ alternatingGroup (Fin 3) := by
          rcases (tfVertHom_eq_one_iff hk ha hb hba h₀).mp hh₀ with ⟨_, _, he⟩
          rw [Equiv.Perm.mem_alternatingGroup]
          change Equiv.Perm.sign (tfDataOf hk ha hb hba h₀).π = 1
          rw [(tfDataOf_realizes hk ha hb hba h₀).1, he]; rfl
        have h3 : ∀ p : Equiv.Perm (Fin 3), p ∈ alternatingGroup (Fin 3) →
            p = 1 ∨ p = rhoFin3 ∨ p = rhoFin3 ^ 2 := fun p hp => by
          have hsg := Equiv.Perm.mem_alternatingGroup.mp hp
          have hall : ∀ q : Equiv.Perm (Fin 3),
              Equiv.Perm.sign q = 1 → q = 1 ∨ q = rhoFin3 ∨ q = rhoFin3 ^ 2 := by decide
          exact hall p hsg
        have hsq : rhoFin3 ^ 2 * rhoFin3 ^ 2 = rhoFin3 := by decide
        have hex_h : ∃ h ∈ (tfVertHom hk ha hb hba).ker,
            tfPiHom hk ha hb hba h = π * (tfPiHom hk ha hb hba g₁)⁻¹ := by
          rcases h3 _ hpi₀_even with h | h | h
          · exact absurd h hpi₀
          · rcases h3 _ hπ_diff_even with h' | h' | h'
            · exact ⟨1, Subgroup.one_mem _, by rw [map_one, h']⟩
            · exact ⟨h₀, hh₀, h.trans h'.symm⟩
            · exact ⟨h₀ ^ 2, Subgroup.pow_mem _ hh₀ 2, by rw [map_pow, h, h']⟩
          · rcases h3 _ hπ_diff_even with h' | h' | h'
            · exact ⟨1, Subgroup.one_mem _, by rw [map_one, h']⟩
            · exact ⟨h₀ ^ 2, Subgroup.pow_mem _ hh₀ 2, by rw [map_pow, h, pow_two, hsq, h']⟩
            · exact ⟨h₀, hh₀, h.trans h'.symm⟩
        rcases hex_h with ⟨h, hh, hpi⟩
        exact ⟨h * g₁, by rw [map_mul, hh, one_mul, hg₁], by rw [map_mul, hpi, inv_mul_cancel_right]⟩
    rcases hex_g₂ with ⟨g₂, hg₂v, hg₂π⟩
    rcases (tfVertHom_eq_iff hk ha hb hba g₂ u w exch).mp hg₂v with ⟨h2u, h2w, h2e⟩
    have hg₂_c : g₂.1.1 = g.1 := by
      have hd₂ := tfDataOf_realizes hk ha hb hba g₂
      apply Equiv.ext; intro x
      obtain ⟨⟨pt, v, cl⟩, rfl⟩ := (threeFaceCornerEquiv a b).symm.surjective x
      apply (threeFaceCornerEquiv a b).injective
      rw [hd₂.2.2.2.2.1 pt v cl, hc pt v cl, h2e, h2u, h2w]
      change (if exch then if pt = 0 then (1, u.1 v, tfPiHom hk ha hb hba g₂ cl)
          else (0, w.1 v, tfPiHom hk ha hb hba g₂ cl)
        else if pt = 0 then (0, u.1 v, tfPiHom hk ha hb hba g₂ cl)
          else (1, w.1 v, tfPiHom hk ha hb hba g₂ cl)) = _
      rw [hg₂π]
    have hdisc : ThreeFaceAllowed a b (g.1 * g₂.1.1⁻¹) (g.2 * g₂.1.2⁻¹) :=
      threeFaceAllowed_mul ⟨u, w, exch, π, y, flip, hsg, hχ, hab, hfl, hc, hs⟩
        (threeFaceAllowed_inv (mkThreeFaceMap_rubikGroup_le_allowed hk ha hb hba g₂.2))
    rw [hg₂_c, mul_inv_cancel] at hdisc
    rcases hdisc with ⟨u', w', e', π', y', f', hsg', hχ', hab', hf', hc', hs'⟩
    let v₀ : Fin k := ⟨0, odd_pos hk⟩
    have he' : e' = false := by
      have h0 := congrArg Prod.fst (hc' 0 v₀ 0)
      cases he'' : e' <;> simp [he''] at h0 ⊢
    have hu' : u' = 1 := by
      apply Subtype.ext; apply Equiv.ext; intro v
      have h0 := congrArg (fun t => t.2.1) (hc' 0 v 0)
      rw [he'] at h0; simpa using h0.symm
    have hw' : w' = 1 := by
      apply Subtype.ext; apply Equiv.ext; intro v
      have h0 := congrArg (fun t => t.2.1) (hc' 1 v 0)
      rw [he'] at h0; simpa using h0.symm
    have hπ' : π' = 1 := by
      apply Equiv.ext; intro cl
      have h0 := congrArg (fun t => t.2.2) (hc' 0 v₀ cl)
      rw [he'] at h0; simpa using h0.symm
    have hy'_ab : (∏ i : Fin 3, Abelianization.of (y' i)) = 1 := by
      rw [hab', hu', hw']; simp
    have hZ_mem : (y', (⟨fun j => Multiplicative.ofAdd (f' j), by
        change ∑ j : Fin 3, f' j = 0; exact hf'⟩ : ZeroSum (Fin 3) 2)) ∈
        (tfJVert hk ha hb hba).ker.map (tfJEdge hk ha hb hba) := by
      rw [tfJ_cornerKer_edgeImage hk ha hb hba]
      exact ⟨hy'_ab, trivial⟩
    rcases hZ_mem with ⟨z, hz_ker, hz_edge⟩
    have hz_eq : z.1.1 = (1, g.2 * g₂.1.2⁻¹) := by
      have hz_d : tfDataOf hk ha hb hba z.1 = ⟨1, 1, false, 1, y', f'⟩ := by
        have hze := tfJ_exch_false hk ha hb hba z
        have hzu : (tfDataOf hk ha hb hba z.1).u = 1 := congrArg Prod.fst hz_ker
        have hzw : (tfDataOf hk ha hb hba z.1).w = 1 := congrArg Prod.snd hz_ker
        have hzπ : (tfDataOf hk ha hb hba z.1).π = 1 := z.2
        have hzy : (tfDataOf hk ha hb hba z.1).y = y' := congrArg Prod.fst hz_edge
        have hzf : (tfDataOf hk ha hb hba z.1).flip = f' := by
          funext j
          exact Multiplicative.ofAdd.injective (congrFun (congrArg Subtype.val (congrArg Prod.snd hz_edge)) j)
        cases hdata : tfDataOf hk ha hb hba z.1
        rw [hdata] at hze hzu hzw hzπ hzy hzf
        simp only [TFData.mk.injEq] at *
        exact ⟨hzu, hzw, hze, hzπ, hzy, hzf⟩
      have hreal_z := tfDataOf_realizes hk ha hb hba z.1
      rw [hz_d] at hreal_z
      have hreal_disc : (⟨1, 1, false, 1, y', f'⟩ : TFData a b).Realizes 1 (g.2 * g₂.1.2⁻¹) := by
        have htmp : (⟨u', w', e', π', y', f'⟩ : TFData a b).Realizes 1 (g.2 * g₂.1.2⁻¹) :=
          ⟨hsg', hχ', hab', hf', hc', hs'⟩
        rwa [hu', hw', he', hπ'] at htmp
      rcases TFData.eq_perm_of_realizes hreal_z hreal_disc with ⟨hc_eq, hs_eq⟩
      exact Prod.ext hc_eq hs_eq
    have hg_eq : g = z.1.1 * g₂.1 := by
      rw [hz_eq]; apply Prod.ext <;> simp [hg₂_c]
    rw [hg_eq]
    exact Subgroup.mul_mem _ z.1.2 g₂.2

/-- Exact kernel `M₀.H₁ ≃* ZeroSum (Fin 3) 2`. -/
noncomputable def tfMap_h1Equiv : (tfMap hk ha hb hba).H₁ ≃* ZeroSum (Fin 3) 2 := by
  set M := tfMap hk ha hb hba
  have hh1_data : ∀ g : M.H₁,
      (tfDataOf hk ha hb hba g.1).u = 1 ∧ (tfDataOf hk ha hb hba g.1).w = 1 ∧
      (tfDataOf hk ha hb hba g.1).exch = false ∧ (tfDataOf hk ha hb hba g.1).π = 1 ∧
      (tfDataOf hk ha hb hba g.1).y = 1 := by
    rintro ⟨g, hg⟩
    have hc1 : g.1.1 = 1 := congrArg Prod.fst hg
    have he1 : OrientedCubicMap.permOnQuot g.1.2 (OrientedCubicMap.comm_zpowers (M.rubikGroup_comm g.1 g.2).2) = 1 :=
      congrArg Prod.snd hg
    have hd := tfDataOf_realizes hk ha hb hba g
    let v₀ : Fin k := ⟨0, odd_pos hk⟩
    have hexch : (tfDataOf hk ha hb hba g).exch = false := by
      have h0 := congrArg Prod.fst (hd.2.2.2.2.1 0 v₀ 0)
      rw [hc1] at h0; cases h' : (tfDataOf hk ha hb hba g).exch <;> simp [h'] at h0 ⊢
    have hu : (tfDataOf hk ha hb hba g).u = 1 := by
      apply Subtype.ext; apply Equiv.ext; intro v
      have h0 := congrArg (fun t => t.2.1) (hd.2.2.2.2.1 0 v 0)
      rw [hc1, hexch] at h0; simpa using h0.symm
    have hw : (tfDataOf hk ha hb hba g).w = 1 := by
      apply Subtype.ext; apply Equiv.ext; intro v
      have h0 := congrArg (fun t => t.2.1) (hd.2.2.2.2.1 1 v 0)
      rw [hc1, hexch] at h0; simpa using h0.symm
    have hπ : (tfDataOf hk ha hb hba g).π = 1 := by
      apply Equiv.ext; intro cl
      have h0 := congrArg (fun t => t.2.2) (hd.2.2.2.2.1 0 v₀ cl)
      rw [hc1, hexch] at h0; simpa using h0.symm
    have hy : (tfDataOf hk ha hb hba g).y = 1 := by
      funext j; apply Subtype.ext; apply Equiv.ext; intro x
      have hq := congrArg (fun p : Equiv.Perm M.Edge => p (M.edgeOf (0, j, x))) he1
      change M.edgeOf (g.1.2 (0, j, x)) = M.edgeOf (0, j, x) at hq
      rw [M.edgeOf_eq_iff, hd.2.2.2.2.2 0 j x, hπ] at hq
      rcases hq with h | h
      · exact (congrArg (fun t => t.2.2) h).symm
      · change (0, j, x) = threeFaceRev k (_, j, ((tfDataOf hk ha hb hba g).y j).1 x) at h
        exact (congrArg (fun t => t.2.2) h).symm
    exact ⟨hu, hw, hexch, hπ, hy⟩
  let f : M.H₁ →* ZeroSum (Fin 3) 2 :=
    { toFun := fun g =>
        ⟨fun j => Multiplicative.ofAdd ((tfDataOf hk ha hb hba g.1).flip j), by
          change ∑ j : Fin 3, (tfDataOf hk ha hb hba g.1).flip j = 0
          exact (tfDataOf_realizes hk ha hb hba g.1).2.2.2.1⟩
      map_one' := by apply Subtype.ext; funext j; simp [tfDataOf_one]
      map_mul' := fun g₁ g₂ => by
        apply Subtype.ext; funext j
        have hπ₂ := (hh1_data g₂).2.2.2.1
        change Multiplicative.ofAdd ((tfDataOf hk ha hb hba (g₁.1 * g₂.1)).flip j) =
          Multiplicative.ofAdd ((tfDataOf hk ha hb hba g₁.1).flip j) *
          Multiplicative.ofAdd ((tfDataOf hk ha hb hba g₂.1).flip j)
        rw [tfDataOf_mul]; simp [TFData.mul, hπ₂, ofAdd_add] }
  have hf_inj : Function.Injective f := by
    intro g₁ g₂ h12
    apply Subtype.ext; apply Subtype.ext
    have hfl : (tfDataOf hk ha hb hba g₁.1).flip = (tfDataOf hk ha hb hba g₂.1).flip := by
      funext j; exact Multiplicative.ofAdd.injective (congrFun (congrArg Subtype.val h12) j)
    have hd₁ := hh1_data g₁
    have hd₂ := hh1_data g₂
    have heq_d : tfDataOf hk ha hb hba g₁.1 = tfDataOf hk ha hb hba g₂.1 := by
      cases h1 : tfDataOf hk ha hb hba g₁.1
      cases h2 : tfDataOf hk ha hb hba g₂.1
      rw [h1] at hd₁ hfl; rw [h2] at hd₂ hfl
      simp only [TFData.mk.injEq] at *
      exact ⟨hd₁.1.trans hd₂.1.symm, hd₁.2.1.trans hd₂.2.1.symm,
        hd₁.2.2.1.trans hd₂.2.2.1.symm, hd₁.2.2.2.1.trans hd₂.2.2.2.1.symm,
        hd₁.2.2.2.2.trans hd₂.2.2.2.2.symm, hfl⟩
    have hr1 := tfDataOf_realizes hk ha hb hba g₁.1
    rw [heq_d] at hr1
    rcases TFData.eq_perm_of_realizes hr1 (tfDataOf_realizes hk ha hb hba g₂.1) with ⟨h1, h2⟩
    exact Prod.ext h1 h2
  have hf_surj : Function.Surjective f := by
    intro fl
    have hmem : ((1 : Fin 3 → tfG a b), fl) ∈ (tfJVert hk ha hb hba).ker.map (tfJEdge hk ha hb hba) := by
      rw [tfJ_cornerKer_edgeImage hk ha hb hba]
      exact ⟨by simp [AbelianizationZeroSum], trivial⟩
    rcases hmem with ⟨z, hz_ker, hz_edge⟩
    have hz_in_H1 : z.1 ∈ M.H₁ := by
      have hz_real := tfDataOf_realizes hk ha hb hba z.1
      have hze := tfJ_exch_false hk ha hb hba z
      have hzu : (tfDataOf hk ha hb hba z.1).u = 1 := congrArg Prod.fst hz_ker
      have hzw : (tfDataOf hk ha hb hba z.1).w = 1 := congrArg Prod.snd hz_ker
      have hzπ : (tfDataOf hk ha hb hba z.1).π = 1 := z.2
      have hzy : (tfDataOf hk ha hb hba z.1).y = 1 := congrArg Prod.fst hz_edge
      apply Prod.ext
      · apply Equiv.ext; intro x
        obtain ⟨⟨pt, v, cl⟩, rfl⟩ := (threeFaceCornerEquiv a b).symm.surjective x
        apply (threeFaceCornerEquiv a b).injective
        change threeFaceCornerEquiv a b (z.1.1.1 ((threeFaceCornerEquiv a b).symm (pt, v, cl))) =
          threeFaceCornerEquiv a b ((threeFaceCornerEquiv a b).symm (pt, v, cl))
        rw [hz_real.2.2.2.2.1 pt v cl, Equiv.apply_symm_apply, hze, hzu, hzw, hzπ]
        rcases (show pt = 0 ∨ pt = 1 from by fin_cases pt <;> simp) with rfl | rfl <;> simp
      · ext q
        refine Quotient.inductionOn q fun ⟨s, j, x⟩ => ?_
        change M.edgeOf (z.1.1.2 (s, j, x)) = M.edgeOf (s, j, x)
        rw [M.edgeOf_eq_iff, hz_real.2.2.2.2.2 s j x, hzπ, hzy]
        by_cases hf0 : (tfDataOf hk ha hb hba z.1).flip j = 0
        · left; simp [hf0]
        · right; simp [hf0, M, mkThreeFaceMap, threeFaceRev]
    exact ⟨⟨z.1, hz_in_H1⟩, congrArg Prod.snd hz_edge⟩
  exact MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩

/-- Exact kernel `M₀.H₂ ≃* AbelianizationZeroSum (Fin 3) G`. -/
noncomputable def tfMap_h2Equiv :
    (tfMap hk ha hb hba).H₂ ≃* AbelianizationZeroSum (Fin 3) (tfG a b) := by
  set M := tfMap hk ha hb hba
  set G := tfG a b
  let toH2 : (tfJVert hk ha hb hba).ker →* M.H₂ :=
    { toFun := fun z => ⟨⟨M.projCE z.1.1, ⟨z.1.1, rfl⟩⟩, by
        apply Subtype.ext
        change z.1.1.1.1 = 1
        have hz_real := tfDataOf_realizes hk ha hb hba z.1.1
        have hze := tfJ_exch_false hk ha hb hba z.1
        have hzu : (tfDataOf hk ha hb hba z.1.1).u = 1 := congrArg Prod.fst z.2
        have hzw : (tfDataOf hk ha hb hba z.1.1).w = 1 := congrArg Prod.snd z.2
        have hzπ : (tfDataOf hk ha hb hba z.1.1).π = 1 := z.1.2
        apply Equiv.ext; intro x
        obtain ⟨⟨pt, v, cl⟩, rfl⟩ := (threeFaceCornerEquiv a b).symm.surjective x
        apply (threeFaceCornerEquiv a b).injective
        change threeFaceCornerEquiv a b (z.1.1.1.1 ((threeFaceCornerEquiv a b).symm (pt, v, cl))) =
          threeFaceCornerEquiv a b ((threeFaceCornerEquiv a b).symm (pt, v, cl))
        rw [hz_real.2.2.2.2.1 pt v cl, Equiv.apply_symm_apply, hze, hzu, hzw, hzπ]
        rcases (show pt = 0 ∨ pt = 1 from by fin_cases pt <;> simp) with rfl | rfl <;> simp⟩
      map_one' := Subtype.ext (Subtype.ext (map_one M.projCE))
      map_mul' := fun z₁ z₂ => Subtype.ext (Subtype.ext (map_mul M.projCE z₁.1.1 z₂.1.1)) }
  have htoH2_surj : Function.Surjective toH2 := by
    rintro ⟨⟨ce, ⟨g, hge⟩⟩, hker⟩
    have hc1 : g.1.1 = 1 := by
      have h1 : ce.1 = 1 := congrArg Subtype.val hker
      rw [← hge] at h1; exact h1
    have hd := tfDataOf_realizes hk ha hb hba g
    let v₀ : Fin k := ⟨0, odd_pos hk⟩
    have hexch : (tfDataOf hk ha hb hba g).exch = false := by
      have h0 := congrArg Prod.fst (hd.2.2.2.2.1 0 v₀ 0)
      rw [hc1] at h0; cases h' : (tfDataOf hk ha hb hba g).exch <;> simp [h'] at h0 ⊢
    have hu : (tfDataOf hk ha hb hba g).u = 1 := by
      apply Subtype.ext; apply Equiv.ext; intro v
      have h0 := congrArg (fun t => t.2.1) (hd.2.2.2.2.1 0 v 0)
      rw [hc1, hexch] at h0; simpa using h0.symm
    have hw : (tfDataOf hk ha hb hba g).w = 1 := by
      apply Subtype.ext; apply Equiv.ext; intro v
      have h0 := congrArg (fun t => t.2.1) (hd.2.2.2.2.1 1 v 0)
      rw [hc1, hexch] at h0; simpa using h0.symm
    have hπ : (tfDataOf hk ha hb hba g).π = 1 := by
      apply Equiv.ext; intro cl
      have h0 := congrArg (fun t => t.2.2) (hd.2.2.2.2.1 0 v₀ cl)
      rw [hc1, hexch] at h0; simpa using h0.symm
    exact ⟨⟨⟨g, hπ⟩, Prod.ext hu hw⟩, Subtype.ext (Subtype.ext hge)⟩
  let toD3 : (tfJVert hk ha hb hba).ker →* AbelianizationZeroSum (Fin 3) G :=
    { toFun := fun z => ⟨(tfDataOf hk ha hb hba z.1.1).y, by
        change (∏ i : Fin 3, Abelianization.of ((tfDataOf hk ha hb hba z.1.1).y i)) = 1
        have h := (tfDataOf_realizes hk ha hb hba z.1.1).2.2.1
        have hu : (tfDataOf hk ha hb hba z.1.1).u = 1 := congrArg Prod.fst z.2
        have hw : (tfDataOf hk ha hb hba z.1.1).w = 1 := congrArg Prod.snd z.2
        rw [hu, hw] at h; simpa using h⟩
      map_one' := by apply Subtype.ext; funext j; simp [tfDataOf_one]
      map_mul' := fun z₁ z₂ => by
        apply Subtype.ext; funext j
        have hπ₂ : (tfDataOf hk ha hb hba z₂.1.1).π = 1 := z₂.1.2
        change (tfDataOf hk ha hb hba (z₁.1.1 * z₂.1.1)).y j = _
        rw [tfDataOf_mul]; simp [TFData.mul, hπ₂] }
  have htoD3_surj : Function.Surjective toD3 := by
    intro y
    have hmem : (y.1, (1 : ZeroSum (Fin 3) 2)) ∈
        (tfJVert hk ha hb hba).ker.map (tfJEdge hk ha hb hba) := by
      rw [tfJ_cornerKer_edgeImage hk ha hb hba]; exact ⟨y.2, trivial⟩
    rcases hmem with ⟨z, hz_ker, hz_edge⟩
    exact ⟨⟨z, hz_ker⟩, Subtype.ext (congrArg Prod.fst hz_edge)⟩
  have hker_eq : toH2.ker = toD3.ker := by
    ext ⟨z, hz_ker⟩
    simp only [MonoidHom.mem_ker]
    have hz_real := tfDataOf_realizes hk ha hb hba z.1
    have hzπ : (tfDataOf hk ha hb hba z.1).π = 1 := z.2
    constructor
    · intro h2
      have he1 : OrientedCubicMap.permOnQuot z.1.1.2 (OrientedCubicMap.comm_zpowers (M.rubikGroup_comm z.1.1 z.1.2).2) = 1 :=
        congrArg (fun w : M.H₂ => w.1.1.2) h2
      apply Subtype.ext; funext j; apply Subtype.ext; apply Equiv.ext; intro x
      have hq := congrArg (fun p : Equiv.Perm M.Edge => p (M.edgeOf (0, j, x))) he1
      change M.edgeOf (z.1.1.2 (0, j, x)) = M.edgeOf (0, j, x) at hq
      rw [M.edgeOf_eq_iff, hz_real.2.2.2.2.2 0 j x, hzπ] at hq
      rcases hq with h | h
      · exact (congrArg (fun t => t.2.2) h).symm
      · change (0, j, x) = threeFaceRev k (_, j, ((tfDataOf hk ha hb hba z.1).y j).1 x) at h
        exact (congrArg (fun t => t.2.2) h).symm
    · intro h3
      have hy : (tfDataOf hk ha hb hba z.1).y = 1 := congrArg Subtype.val h3
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · exact congrArg Subtype.val (toH2 ⟨z, hz_ker⟩).2
      · ext q
        refine Quotient.inductionOn q fun ⟨s, j, x⟩ => ?_
        change M.edgeOf (z.1.1.2 (s, j, x)) = M.edgeOf (s, j, x)
        rw [M.edgeOf_eq_iff, hz_real.2.2.2.2.2 s j x, hzπ, hy]
        by_cases hf0 : (tfDataOf hk ha hb hba z.1).flip j = 0
        · left; simp [hf0]
        · right; simp [hf0, M, mkThreeFaceMap, threeFaceRev]
  exact (QuotientGroup.quotientKerEquivOfSurjective toH2 htoH2_surj).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker_eq).trans
      (QuotientGroup.quotientKerEquivOfSurjective toD3 htoD3_surj))

lemma tfMap_card_rubikGroup :
    let G := tfG a b
    let δ : ℕ :=
      if ∃ χ : G →* Multiplicative (ZMod 3),
        χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 ∧
        χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1)
      then 1 else 3
    Nat.card (Abelianization G) ∣ (Nat.card G) ^ 5 ∧
    Nat.card (tfMap hk ha hb hba).rubikGroup * Nat.card (Abelianization G) =
      8 * δ * (Nat.card G) ^ 5 := by
  set M := tfMap hk ha hb hba
  set G := tfG a b
  set δ : ℕ :=
    if ∃ χ : G →* Multiplicative (ZMod 3),
      χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 ∧
      χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1)
    then 1 else 3
  have hH1 : Nat.card M.H₁ = 4 := by
    rw [Nat.card_congr (tfMap_h1Equiv hk ha hb hba).toEquiv, card_ZeroSum]; decide
  have hH2 : Nat.card M.H₂ * Nat.card (Abelianization G) = (Nat.card G) ^ 3 := by
    rw [Nat.card_congr (tfMap_h2Equiv hk ha hb hba).toEquiv]
    simpa using card_AbelianizationZeroSum (Fin 3) G
  have hH3 : Nat.card M.H₃ = δ := by
    rcases (tfMap_h3_iso hk ha hb hba).1 with ⟨e3⟩
    rw [Nat.card_congr e3.toEquiv]
    change Nat.card (Multiplicative (ZMod δ)) = δ
    by_cases hχ : ∃ χ : G →* Multiplicative (ZMod 3),
        χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 ∧
        χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1)
    · have hδ : δ = 1 := by simp only [δ, hχ, ↓reduceIte]
      rw [hδ, Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    · have hδ : δ = 3 := by simp only [δ, hχ, ↓reduceIte]
      rw [hδ, Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hRV : Nat.card M.R_V = 2 * (Nat.card G) ^ 2 := by
    rw [Nat.card_congr (tfMap_rVEquiv hk ha hb hba).toEquiv]
    let eSDP : ((Fin 2 → G) ⋊[permActFull (Fin 2) G] Equiv.Perm (Fin 2)) ≃
        (Fin 2 → G) × Equiv.Perm (Fin 2) :=
      { toFun := fun x => (x.left, x.right)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eSDP, Nat.card_prod]
    have h1 : Nat.card (Fin 2 → G) = (Nat.card G) ^ 2 := by
      let : Fintype G := Fintype.ofFinite G
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    have h2 : Nat.card (Equiv.Perm (Fin 2)) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    rw [h1, h2]; ring
  have hdvd : Nat.card (Abelianization G) ∣ (Nat.card G) ^ 5 := by
    refine ⟨Nat.card M.H₂ * (Nat.card G) ^ 2, ?_⟩
    calc (Nat.card G) ^ 5 = (Nat.card G) ^ 3 * (Nat.card G) ^ 2 := by ring
      _ = (Nat.card M.H₂ * Nat.card (Abelianization G)) * (Nat.card G) ^ 2 := by rw [← hH2]
      _ = Nat.card (Abelianization G) * (Nat.card M.H₂ * (Nat.card G) ^ 2) := by ring
  refine ⟨hdvd, ?_⟩
  rw [M.card_rubikGroup_eq_prod, hH1, hH3, hRV]
  calc 4 * Nat.card M.H₂ * δ * (2 * Nat.card G ^ 2) * Nat.card (Abelianization G)
      = 8 * δ * (Nat.card M.H₂ * Nat.card (Abelianization G)) * Nat.card G ^ 2 := by ring
    _ = 8 * δ * Nat.card G ^ 3 * Nat.card G ^ 2 := by rw [hH2]
    _ = 8 * δ * Nat.card G ^ 5 := by ring

end ThreeFaceSufficiency

/-! ## Theorem B (Main Three-Face Classification) -/

/-- Exact Theorem B classification transported to any `OrientedCubicMap D` with 3 faces,
together with the converse construction. -/
theorem theorem_B_three_faces_proved :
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
        M.rev = threeFaceRev k ∧ M.faceNext = threeFaceNext a b ∧ Nat.card M.Face = 3) := by
  constructor
  · intro D _ _ M hf3
    rcases exists_threeFace_model M hf3 with ⟨k, hk, a, b, e, ha, hb, hba, hiso, hcardV⟩
    let M₀ := mkThreeFaceMap k hk a b ha hb hba
    have hmapIso : IsMapIso M M₀ e := hiso
    rcases (tfMap_h3_iso hk ha hb hba).1 with ⟨eH3⟩
    rcases tfMap_card_rubikGroup hk ha hb hba with ⟨hdvd, hord⟩
    refine ⟨k, hk, a, b, e, ha, hb, hba, hiso, hcardV, ?_,
      ⟨hmapIso.rVEquiv.trans (tfMap_rVEquiv hk ha hb hba)⟩,
      ⟨hmapIso.h1Equiv.trans (tfMap_h1Equiv hk ha hb hba)⟩,
      ⟨hmapIso.h2Equiv.trans (tfMap_h2Equiv hk ha hb hba)⟩,
      ⟨hmapIso.h3Equiv.trans eH3⟩,
      hdvd, ?_⟩
    · intro g
      rw [hmapIso.mem_rubikGroup_iff, tfMap_mem_rubikGroup_iff hk ha hb hba]
    · rw [Nat.card_congr hmapIso.rubikEquiv.toEquiv]; exact hord
  · intro k hk a b ha hb hba
    exact ⟨mkThreeFaceMap k hk a b ha hb hba, rfl, rfl, mkThreeFaceMap_card_face hk ha hb hba⟩

end RubikCubicMaps
