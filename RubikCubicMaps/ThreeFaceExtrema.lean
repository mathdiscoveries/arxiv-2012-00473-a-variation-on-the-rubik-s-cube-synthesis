/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RubikCubicMaps.Basic
public import Mathlib.Data.Fintype.Perm

/-! # Sharp Extrema and Explicit Realizations for Three-Face Maps -/

@[expose] public section

namespace RubikCubicMaps

open Classical

/-- Character-existence factor `δ ∈ {1, 3}` in the Theorem B three-face order formula. -/
noncomputable def threeFaceDelta {k : ℕ} (a b : Equiv.Perm (Fin k)) : ℕ :=
  let G := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k)))
  if ∃ χ : G →* Multiplicative (ZMod 3),
    χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 ∧
    χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1)
  then 1 else 3

/-! ## Finite Subgroup, Abelianization, and Full-Cycle Helpers -/

private lemma natCard_subgroup_le {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (h : H ≤ K) : Nat.card H ≤ Nat.card K := by
  let : Fintype H := Fintype.ofFinite H
  let : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)

private lemma subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (h : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K := by
  let : Fintype H := Fintype.ofFinite H
  let : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  have hbij : Function.Bijective (Subgroup.inclusion h) :=
    (Fintype.bijective_iff_injective_and_card (Subgroup.inclusion h)).mpr
      ⟨Subgroup.inclusion_injective h, hcard⟩
  refine le_antisymm h fun x hx => ?_
  rcases hbij.2 ⟨x, hx⟩ with ⟨⟨y, hy⟩, hyx⟩
  have hxy : y = x := congrArg Subtype.val hyx
  exact hxy ▸ hy

private lemma natCard_eq_card_abelianization_mul_commutator (G : Type*) [Group G] [Finite G] :
    Nat.card G = Nat.card (Abelianization G) * Nat.card (commutator G) := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator G)
  exact h

private lemma natCard_abelianization_le (G : Type*) [Group G] [Finite G] :
    Nat.card (Abelianization G) ≤ Nat.card G := by
  have h := natCard_eq_card_abelianization_mul_commutator G
  have hc : 0 < Nat.card (commutator G) :=
    Nat.card_pos_iff.mpr ⟨⟨1⟩, inferInstance⟩
  calc Nat.card (Abelianization G)
      = Nat.card (Abelianization G) * 1 := (mul_one _).symm
    _ ≤ Nat.card (Abelianization G) * Nat.card (commutator G) :=
        Nat.mul_le_mul_left _ hc
    _ = Nat.card G := h.symm

private lemma natCard_abelianization_eq_of_comm (G : Type*) [Group G] [Finite G]
    (hcomm : ∀ x y : G, x * y = y * x) :
    Nat.card (Abelianization G) = Nat.card G := by
  have hbot : commutator G = ⊥ := by
    rw [eq_bot_iff, commutator, Subgroup.commutator_le]
    intro x _ y _
    rw [Subgroup.mem_bot, commutatorElement_def, hcomm x y, mul_inv_cancel_right,
      mul_inv_cancel]
  have hcard1 : Nat.card (commutator G) = 1 := by
    rw [hbot]
    exact Nat.card_unique
  have h := natCard_eq_card_abelianization_mul_commutator G
  rw [hcard1, mul_one] at h
  exact h.symm

private lemma natCard_abelianization_eq_one_of_commutator_top (G : Type*) [Group G] [Finite G]
    (htop : commutator G = ⊤) : Nat.card (Abelianization G) = 1 := by
  have hcard : Nat.card (commutator G) = Nat.card G := by
    rw [htop]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have h := natCard_eq_card_abelianization_mul_commutator G
  rw [hcard] at h
  have hpos : 0 < Nat.card G := Nat.card_pos_iff.mpr ⟨⟨1⟩, inferInstance⟩
  have hmul : Nat.card (Abelianization G) * Nat.card G = 1 * Nat.card G := by
    rw [one_mul]; exact h.symm
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private lemma hom_eq_one_of_commutator_top {G A : Type*} [Group G] [CommGroup A]
    (htop : commutator G = ⊤) (χ : G →* A) (g : G) : χ g = 1 := by
  have hle : commutator G ≤ χ.ker := by
    rw [commutator, Subgroup.commutator_le]
    intro x _ y _
    rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [mul_comm (χ x) (χ y), mul_inv_cancel_right, mul_inv_cancel]
  rw [htop] at hle
  exact hle (Subgroup.mem_top g)

private lemma finite_abelianization (G : Type*) [Group G] [Finite G] :
    Finite (Abelianization G) :=
  Quotient.finite _

private lemma IsFullCycle.numOrbits_eq_one {α : Type*} [Fintype α] [Nonempty α]
    {g : Equiv.Perm α} (hg : IsFullCycle g) : numOrbits g = 1 := by
  rcases ‹Nonempty α› with ⟨x₀⟩
  unfold numOrbits
  rw [Nat.card_eq_fintype_card]
  let : Unique (Quotient (MulAction.orbitRel (Subgroup.zpowers g) α)) :=
    { default := Quotient.mk'' x₀
      uniq := fun q => Quotient.inductionOn' q fun x =>
        Quotient.sound ((orbitRel_zpowers_iff g x x₀).mpr (hg x x₀)) }
  exact Fintype.card_unique

private lemma IsFullCycle.mem_alternatingGroup {k : ℕ} (hk : Odd k)
    {g : Equiv.Perm (Fin k)} (hg : IsFullCycle g) : g ∈ alternatingGroup (Fin k) := by
  rcases hk with ⟨m, rfl⟩
  have : Nonempty (Fin (2 * m + 1)) := ⟨⟨0, by omega⟩⟩
  rw [Equiv.Perm.mem_alternatingGroup, sign_eq_neg_one_pow_sub_numOrbits,
    hg.numOrbits_eq_one, Fintype.card_fin]
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hsub, pow_mul]
  simp

private lemma IsFullCycle.orderOf_eq {α : Type*} [Fintype α] [Nonempty α]
    {g : Equiv.Perm α} (hg : IsFullCycle g) : orderOf g = Fintype.card α := by
  rcases ‹Nonempty α› with ⟨x₀⟩
  set m := orderOf g
  have hm_pos : 0 < m := (isOfFinOrder_of_finite g).orderOf_pos
  let f : Fin m → α := fun i => (g ^ i.1) x₀
  have hsurj : Function.Surjective f := by
    intro y
    rcases sameCycle_exists_nat_pow (hg x₀ y) with ⟨n, hn⟩
    refine ⟨⟨n % m, Nat.mod_lt n hm_pos⟩, ?_⟩
    change (g ^ (n % m)) x₀ = y
    have hdiv := Nat.div_add_mod n m
    have hpow : g ^ n = g ^ (n % m) := by
      conv_lhs => rw [← hdiv, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
    rw [← hpow, hn]
  have hinj : Function.Injective f := by
    intro i j hij
    have hfix : ∀ r : ℕ, (g ^ r) x₀ = x₀ → g ^ r = 1 := by
      intro r hr
      ext y
      rcases sameCycle_exists_nat_pow (hg x₀ y) with ⟨n, rfl⟩
      calc (g ^ r) ((g ^ n) x₀) = (g ^ (r + n)) x₀ := by rw [pow_add]; rfl
        _ = (g ^ (n + r)) x₀ := by rw [add_comm]
        _ = (g ^ n) ((g ^ r) x₀) := by rw [pow_add]; rfl
        _ = (g ^ n) x₀ := by rw [hr]
    wlog hle : i.1 ≤ j.1 generalizing i j
    · exact (this hij.symm (Nat.le_of_not_ge hle)).symm
    have hdiff : (g ^ (j.1 - i.1)) x₀ = x₀ := by
      apply (g ^ i.1).injective
      change (g ^ i.1 * g ^ (j.1 - i.1)) x₀ = (g ^ i.1) x₀
      rw [← pow_add, Nat.add_sub_cancel' hle]
      exact hij.symm
    have hdvd : m ∣ j.1 - i.1 := orderOf_dvd_of_pow_eq_one (hfix _ hdiff)
    have hlt : j.1 - i.1 < m := by omega
    have hzero : j.1 - i.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact Fin.ext (by omega)
  have heq := Fintype.card_of_bijective (f := f) ⟨hinj, hsurj⟩
  rw [Fintype.card_fin] at heq
  exact heq

private lemma IsFullCycle.natCard_zpowers {k : ℕ} (hk : 0 < k)
    {a : Equiv.Perm (Fin k)} (ha : IsFullCycle a) :
    Nat.card (Subgroup.zpowers a) = k := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [Nat.card_zpowers, ha.orderOf_eq, Fintype.card_fin]

private lemma IsFullCycle.inv {α : Type*} {g : Equiv.Perm α} (hg : IsFullCycle g) :
    IsFullCycle g⁻¹ := by
  intro x y
  rcases hg x y with ⟨n, hn⟩
  exact ⟨-n, by simpa using hn⟩

private lemma IsFullCycle.conj {α : Type*} {g : Equiv.Perm α} (hg : IsFullCycle g)
    (h : Equiv.Perm α) : IsFullCycle (h * g * h⁻¹) := by
  intro x y
  rcases hg (h⁻¹ x) (h⁻¹ y) with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [conj_zpow]
  change h ((g ^ n) (h⁻¹ x)) = y
  rw [hn]
  simp

private lemma IsFullCycle.coprime_of_zpow {k : ℕ} (hk : 0 < k)
    {a : Equiv.Perm (Fin k)} (ha : IsFullCycle a) {j : ℤ}
    (hj : IsFullCycle (a ^ j)) {d : ℕ} (hdk : d ∣ k) (hdj : (d : ℤ) ∣ j) : d = 1 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hord_a : orderOf a = k := by rw [ha.orderOf_eq, Fintype.card_fin]
  have hord_aj : orderOf (a ^ j) = k := by rw [hj.orderOf_eq, Fintype.card_fin]
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdk hk
  have hkd_pos : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hdk) hd_pos
  rcases hdj with ⟨q, rfl⟩
  have hpow1 : (a ^ ((d : ℤ) * q)) ^ (k / d) = 1 := by
    have hmul : d * (k / d) = k := Nat.mul_div_cancel' hdk
    have hmulZ : (d : ℤ) * (k / d : ℕ) = (k : ℤ) := by exact_mod_cast hmul
    have hexp : ((d : ℤ) * q) * (k / d : ℕ) = (k : ℤ) * q := by
      calc ((d : ℤ) * q) * (k / d : ℕ) = ((d : ℤ) * (k / d : ℕ)) * q := by ring
        _ = (k : ℤ) * q := by rw [hmulZ]
    have hak_nat : a ^ k = 1 := by
      have h := pow_orderOf_eq_one a
      rwa [hord_a] at h
    calc (a ^ ((d : ℤ) * q)) ^ (k / d)
        = (a ^ ((d : ℤ) * q)) ^ ((k / d : ℕ) : ℤ) := (zpow_natCast _ _).symm
      _ = a ^ (((d : ℤ) * q) * (k / d : ℕ)) := (zpow_mul a _ _).symm
      _ = a ^ ((k : ℤ) * q) := by rw [hexp]
      _ = (a ^ (k : ℤ)) ^ q := zpow_mul a _ _
      _ = 1 := by
          have hak : a ^ (k : ℤ) = 1 := by rw [zpow_natCast, hak_nat]
          rw [hak, one_zpow]
  have hdvd : k ∣ k / d := by
    have h := orderOf_dvd_of_pow_eq_one hpow1
    rwa [hord_aj] at h
  have hle : k ≤ k / d := Nat.le_of_dvd hkd_pos hdvd
  have hmul : d * (k / d) = k := Nat.mul_div_cancel' hdk
  nlinarith

private lemma ofAdd_one_pow_zmod3 (n : ℕ) :
    (Multiplicative.ofAdd (1 : ZMod 3)) ^ n = Multiplicative.ofAdd (n : ZMod 3) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, ih, ← ofAdd_add, Nat.cast_succ]

private lemma threeFaceDelta_eq_three_of_not_dvd {k : ℕ} (hk : 0 < k) (h3 : ¬ 3 ∣ k)
    {a b : Equiv.Perm (Fin k)} (ha : IsFullCycle a) : threeFaceDelta a b = 3 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  unfold threeFaceDelta
  dsimp only
  split_ifs with h
  · exfalso
    rcases h with ⟨χ, hχa, _⟩
    have hord : orderOf a = k := by rw [ha.orderOf_eq, Fintype.card_fin]
    have hak : a ^ k = 1 := by
      have h1 := pow_orderOf_eq_one a
      rwa [hord] at h1
    have ha_pow : (⟨a, Subgroup.subset_closure (by simp)⟩ :
        Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k)))) ^ k = 1 := by
      apply Subtype.ext
      exact hak
    have h1 : χ (⟨a, Subgroup.subset_closure (by simp)⟩ ^ k) = 1 := by
      rw [ha_pow, map_one]
    rw [map_pow, hχa, ofAdd_one_pow_zmod3] at h1
    have h0 : (k : ZMod 3) = 0 := Multiplicative.ofAdd.injective h1
    exact h3 ((ZMod.natCast_eq_zero_iff k 3).mp h0)
  · rfl

private lemma threeFaceDelta_eq_one_of_cyclic {k : ℕ} (hk : 0 < k) (h3 : 3 ∣ k)
    {a b : Equiv.Perm (Fin k)} (ha : IsFullCycle a) (hb : IsFullCycle b)
    (hba : IsFullCycle (b⁻¹ * a))
    (hG : Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k))) = Subgroup.zpowers a) :
    threeFaceDelta a b = 1 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hord : orderOf a = k := by rw [ha.orderOf_eq, Fintype.card_fin]
  have hb_mem : b ∈ Subgroup.zpowers a := hG ▸ Subgroup.subset_closure (by simp)
  rcases Subgroup.mem_zpowers_iff.mp hb_mem with ⟨j, hj⟩
  have hnot0 : ¬ ((3 : ℤ) ∣ j) := by
    intro hdiv
    have := ha.coprime_of_zpow hk (hj.symm ▸ hb) h3 hdiv
    omega
  have hnot1 : ¬ ((3 : ℤ) ∣ (1 - j)) := by
    intro hdiv
    have hba_eq : a ^ (1 - j) = b⁻¹ * a := by
      rw [show (1 : ℤ) - j = -j + 1 by ring, zpow_add, zpow_neg, zpow_one, hj]
    have := ha.coprime_of_zpow hk (hba_eq.symm ▸ hba) h3 hdiv
    omega
  have hmod2 : j % 3 = 2 := by
    have hge : 0 ≤ j % 3 := Int.emod_nonneg j (by norm_num)
    have hlt : j % 3 < 3 := Int.emod_lt_of_pos j (by norm_num)
    have hne0 : j % 3 ≠ 0 := fun h => hnot0 (Int.dvd_of_emod_eq_zero h)
    have hne1 : j % 3 ≠ 1 := fun h => hnot1 (Int.dvd_of_emod_eq_zero (by omega))
    omega
  have hj_zmod : (j : ZMod 3) = -1 := by
    have hdiv : 3 * (j / 3) + j % 3 = j := Int.mul_ediv_add_emod j 3
    rw [hmod2] at hdiv
    rw [← hdiv]
    push_cast
    have h30 : (3 : ZMod 3) = 0 := by decide
    have h21 : (2 : ZMod 3) = -1 := by decide
    rw [h30, zero_mul, zero_add, h21]
  have hwd : ∀ m₁ m₂ : ℤ, a ^ m₁ = a ^ m₂ → (m₁ : ZMod 3) = (m₂ : ZMod 3) := by
    intro m₁ m₂ heq
    have h1 : a ^ (m₁ - m₂) = 1 := by
      rw [zpow_sub, heq, mul_inv_cancel]
    have hdvd_k : (k : ℤ) ∣ m₁ - m₂ := by
      have h := orderOf_dvd_iff_zpow_eq_one.mpr h1
      rwa [hord] at h
    have hdvd_3 : (3 : ℤ) ∣ m₁ - m₂ := dvd_trans (Int.ofNat_dvd.mpr h3) hdvd_k
    rcases hdvd_3 with ⟨q, hq⟩
    have hsub : ((m₁ - m₂ : ℤ) : ZMod 3) = 0 := by
      rw [hq]
      push_cast
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [h30, zero_mul]
    rw [Int.cast_sub, sub_eq_zero] at hsub
    exact hsub
  have hex : ∀ x : Subgroup.zpowers a, ∃ m : ℤ, a ^ m = x.1 :=
    fun x => Subgroup.mem_zpowers_iff.mp x.2
  let χz : Subgroup.zpowers a →* Multiplicative (ZMod 3) :=
    { toFun := fun x => Multiplicative.ofAdd (((hex x).choose : ℤ) : ZMod 3)
      map_one' := by
        have h0 : a ^ ((hex 1).choose : ℤ) = a ^ (0 : ℤ) := by
          simpa using (hex 1).choose_spec
        rw [hwd _ 0 h0]
        rfl
      map_mul' := fun x y => by
        have hm : a ^ ((hex (x * y)).choose : ℤ) =
            a ^ ((hex x).choose + (hex y).choose) := by
          rw [zpow_add, (hex x).choose_spec, (hex y).choose_spec]
          exact (hex (x * y)).choose_spec
        rw [hwd _ _ hm, Int.cast_add, ofAdd_add] }
  have hχz_zpow : ∀ (m : ℤ) (x : Subgroup.zpowers a), a ^ m = x.1 →
      χz x = Multiplicative.ofAdd (m : ZMod 3) := by
    intro m x hmx
    change Multiplicative.ofAdd (((hex x).choose : ℤ) : ZMod 3) = Multiplicative.ofAdd (m : ZMod 3)
    rw [hwd _ m ((hex x).choose_spec.trans hmx.symm)]
  let eG : Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k))) ≃* Subgroup.zpowers a :=
    MulEquiv.subgroupCongr hG
  let χ : Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k))) →* Multiplicative (ZMod 3) :=
    χz.comp eG.toMonoidHom
  unfold threeFaceDelta
  dsimp only
  split_ifs with h
  · rfl
  · exfalso
    apply h
    refine ⟨χ, ?_, ?_⟩
    · change χz (eG ⟨a, Subgroup.subset_closure (by simp)⟩) = Multiplicative.ofAdd 1
      exact hχz_zpow 1 (eG ⟨a, Subgroup.subset_closure (by simp)⟩) (by simp [eG])
    · change χz (eG ⟨b, Subgroup.subset_closure (by simp)⟩) = Multiplicative.ofAdd (-1)
      rw [hχz_zpow j (eG ⟨b, Subgroup.subset_closure (by simp)⟩) (by simpa [eG] using hj),
        hj_zmod]

private lemma two_mul_natCard_alternatingGroup {k : ℕ} (hk : 2 ≤ k) :
    2 * Nat.card (alternatingGroup (Fin k)) = Nat.factorial k := by
  have hker : (signMod2Hom (Fin k)).ker = alternatingGroup (Fin k) := by
    ext σ
    exact signMod2_eq_one_iff σ
  have hsurj : Function.Surjective (signMod2Hom (Fin k)) := by
    intro y
    have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
    obtain ⟨z, hz⟩ : ∃ z : ZMod 2, y = Multiplicative.ofAdd z := ⟨Multiplicative.toAdd y, rfl⟩
    rw [hz]
    fin_cases z
    · exact ⟨1, map_one (signMod2Hom (Fin k))⟩
    · refine ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, ?_⟩
      change Multiplicative.ofAdd
        (if Equiv.Perm.sign (Equiv.swap (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩) = 1
          then (0 : ZMod 2) else 1) = Multiplicative.ofAdd 1
      rw [Equiv.Perm.sign_swap h01]
      simp
  have heq := QuotientGroup.quotientKerEquivOfSurjective (signMod2Hom (Fin k)) hsurj
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (signMod2Hom (Fin k)).ker
  rw [Nat.card_congr heq.toEquiv, hker] at hlag
  have hdom : Nat.card (Equiv.Perm (Fin k)) = Nat.factorial k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hcod : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  rw [hdom, hcod] at hlag
  exact hlag.symm

private lemma natCard_alternatingGroup {k : ℕ} (hk : 2 ≤ k) :
    Nat.card (alternatingGroup (Fin k)) = Nat.factorial k / 2 := by
  have h := two_mul_natCard_alternatingGroup hk
  omega

/-! ## Three-Cycle Calculus and Star Generation of `alternatingGroup (Fin k)` -/

/-- The 3-cycle `(x y z)` sending `x ↦ y ↦ z ↦ x` when `x, y, z` are distinct. -/
private def threeCycle {α : Type*} [DecidableEq α] (x y z : α) : Equiv.Perm α :=
  Equiv.swap x y * Equiv.swap y z

private lemma threeCycle_apply_fst {α : Type*} [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) : threeCycle x y z x = y := by
  simp [threeCycle, Equiv.swap_apply_of_ne_of_ne hxy hxz]

private lemma threeCycle_apply_snd {α : Type*} [DecidableEq α] {x y z : α}
    (hxz : x ≠ z) (hyz : y ≠ z) : threeCycle x y z y = z := by
  simp [threeCycle, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]

private lemma threeCycle_apply_thd {α : Type*} [DecidableEq α] {x y z : α} :
    threeCycle x y z z = x := by
  simp [threeCycle]

private lemma threeCycle_apply_other {α : Type*} [DecidableEq α] {x y z w : α}
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) : threeCycle x y z w = w := by
  simp [threeCycle, Equiv.swap_apply_of_ne_of_ne hwy hwz, Equiv.swap_apply_of_ne_of_ne hwx hwy]

private lemma threeCycle_inv {α : Type*} [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (threeCycle x y z)⁻¹ = threeCycle x z y := by
  apply Equiv.Perm.ext
  intro w
  by_cases hwx : w = x
  · subst hwx
    rw [threeCycle_apply_fst hxz hxy]
    exact (Equiv.Perm.inv_eq_iff_eq.mpr threeCycle_apply_thd.symm)
  · by_cases hwy : w = y
    · subst hwy
      rw [threeCycle_apply_thd]
      exact (Equiv.Perm.inv_eq_iff_eq.mpr (threeCycle_apply_fst hxy hxz).symm)
    · by_cases hwz : w = z
      · subst hwz
        rw [threeCycle_apply_snd hxy hyz.symm]
        exact (Equiv.Perm.inv_eq_iff_eq.mpr (threeCycle_apply_snd hxz hyz).symm)
      · rw [threeCycle_apply_other hwx hwz hwy]
        exact (Equiv.Perm.inv_eq_iff_eq.mpr (threeCycle_apply_other hwx hwy hwz).symm)

private lemma threeCycle_rot {α : Type*} [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    threeCycle x y z = threeCycle y z x := by
  apply Equiv.Perm.ext
  intro w
  by_cases hwx : w = x
  · subst hwx
    rw [threeCycle_apply_fst hxy hxz, threeCycle_apply_thd]
  · by_cases hwy : w = y
    · subst hwy
      rw [threeCycle_apply_snd hxz hyz, threeCycle_apply_fst hyz hxy.symm]
    · by_cases hwz : w = z
      · subst hwz
        rw [threeCycle_apply_thd, threeCycle_apply_snd hxy.symm hxz.symm]
      · rw [threeCycle_apply_other hwx hwy hwz, threeCycle_apply_other hwy hwz hwx]

private lemma conj_swap {α : Type*} [DecidableEq α] (g : Equiv.Perm α) (x y : α) :
    g * Equiv.swap x y * g⁻¹ = Equiv.swap (g x) (g y) := by
  apply Equiv.Perm.ext
  intro w
  obtain ⟨u, rfl⟩ := g.surjective w
  change g (Equiv.swap x y (g⁻¹ (g u))) = Equiv.swap (g x) (g y) (g u)
  simp [Equiv.swap_apply_def, g.injective.eq_iff, apply_ite g]

private lemma conj_threeCycle {α : Type*} [DecidableEq α] (g : Equiv.Perm α) (x y z : α) :
    g * threeCycle x y z * g⁻¹ = threeCycle (g x) (g y) (g z) := by
  unfold threeCycle
  calc g * (Equiv.swap x y * Equiv.swap y z) * g⁻¹
      = (g * Equiv.swap x y * g⁻¹) * (g * Equiv.swap y z * g⁻¹) := by
          simp [mul_assoc]
    _ = Equiv.swap (g x) (g y) * Equiv.swap (g y) (g z) := by
          rw [conj_swap, conj_swap]

private lemma threeCycle_mem_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α]
    {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) :
    threeCycle x y z ∈ alternatingGroup α := by
  rw [Equiv.Perm.mem_alternatingGroup, threeCycle, map_mul,
    Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap hyz]
  simp

private lemma alternatingGroup_le_of_star_threeCycles {k : ℕ} (hk : 2 ≤ k)
    {H : Subgroup (Equiv.Perm (Fin k))}
    (hstar : ∀ x : Fin k, x ≠ ⟨0, by omega⟩ → x ≠ ⟨1, by omega⟩ →
      threeCycle ⟨0, by omega⟩ ⟨1, by omega⟩ x ∈ H) :
    alternatingGroup (Fin k) ≤ H := by
  set p0 : Fin k := ⟨0, by omega⟩
  set p1 : Fin k := ⟨1, by omega⟩
  have h01 : p0 ≠ p1 := by simp [p0, p1]
  have hswap0 : ∀ x : Fin k, x ≠ p0 → Equiv.swap p0 x * Equiv.swap p0 p1 ∈ H := by
    intro x hx0
    by_cases hx1 : x = p1
    · subst hx1
      rw [Equiv.swap_mul_self]
      exact H.one_mem
    · have heq : Equiv.swap p0 x * Equiv.swap p0 p1 = threeCycle p0 p1 x := by
        have hconj : Equiv.swap p0 p1 * Equiv.swap p1 x * (Equiv.swap p0 p1)⁻¹ =
            Equiv.swap p0 x := by
          rw [conj_swap, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hx0 hx1]
        have hinv : (Equiv.swap p0 p1)⁻¹ = Equiv.swap p0 p1 := Equiv.swap_inv p0 p1
        rw [hinv] at hconj
        calc Equiv.swap p0 x * Equiv.swap p0 p1
            = (Equiv.swap p0 p1 * Equiv.swap p1 x * Equiv.swap p0 p1) * Equiv.swap p0 p1 := by
                rw [hconj]
          _ = Equiv.swap p0 p1 * Equiv.swap p1 x * (Equiv.swap p0 p1 * Equiv.swap p0 p1) := by
                simp [mul_assoc]
          _ = threeCycle p0 p1 x := by rw [Equiv.swap_mul_self, mul_one]; rfl
      rw [heq]
      exact hstar x hx0 hx1
  have hswap0_inv : ∀ x : Fin k, x ≠ p0 → Equiv.swap p0 p1 * Equiv.swap p0 x ∈ H := by
    intro x hx0
    have hinv : (Equiv.swap p0 x * Equiv.swap p0 p1)⁻¹ = Equiv.swap p0 p1 * Equiv.swap p0 x := by
      rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
    rw [← hinv]
    exact H.inv_mem (hswap0 x hx0)
  have hswap_any : ∀ u v : Fin k, u ≠ v → Equiv.swap u v * Equiv.swap p0 p1 ∈ H := by
    intro u v huv
    by_cases hu0 : u = p0
    · subst hu0; exact hswap0 v huv.symm
    · by_cases hv0 : v = p0
      · subst hv0; rw [Equiv.swap_comm]; exact hswap0 u hu0
      · have hconj : Equiv.swap p0 u * Equiv.swap p0 v * Equiv.swap p0 u = Equiv.swap u v := by
          have := conj_swap (Equiv.swap p0 u) p0 v
          rw [Equiv.swap_inv, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hv0 huv.symm] at this
          exact this
        have hprod : Equiv.swap u v * Equiv.swap p0 p1 =
            (Equiv.swap p0 u * Equiv.swap p0 p1) *
            (Equiv.swap p0 p1 * Equiv.swap p0 v) *
            (Equiv.swap p0 u * Equiv.swap p0 p1) := by
          rw [← hconj]
          simp only [mul_assoc]
          have hcancel : Equiv.swap p0 p1 * (Equiv.swap p0 p1 *
              (Equiv.swap p0 v * (Equiv.swap p0 u * Equiv.swap p0 p1))) =
              Equiv.swap p0 v * (Equiv.swap p0 u * Equiv.swap p0 p1) := by
            rw [← mul_assoc (Equiv.swap p0 p1), Equiv.swap_mul_self, one_mul]
          rw [hcancel]
        rw [hprod]
        exact H.mul_mem (H.mul_mem (hswap0 u hu0) (hswap0_inv v hv0)) (hswap0 u hu0)
  have hswap_any_inv : ∀ u v : Fin k, u ≠ v → Equiv.swap p0 p1 * Equiv.swap u v ∈ H := by
    intro u v huv
    have hinv : (Equiv.swap u v * Equiv.swap p0 p1)⁻¹ = Equiv.swap p0 p1 * Equiv.swap u v := by
      rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
    rw [← hinv]
    exact H.inv_mem (hswap_any u v huv)
  have hmain : ∀ p : Equiv.Perm (Fin k),
      (Equiv.Perm.sign p = 1 → p ∈ H) ∧
      (Equiv.Perm.sign p = -1 → p * Equiv.swap p0 p1 ∈ H) := by
    intro p
    induction p using Equiv.Perm.swap_induction_on' with
    | one =>
      refine ⟨fun _ => H.one_mem, fun h => by simp at h⟩
    | mul_swap f u v huv ih =>
      rw [map_mul, Equiv.Perm.sign_swap huv]
      constructor
      · intro hsign
        have hf : Equiv.Perm.sign f = -1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign f) with h | h
          · rw [h] at hsign; simp at hsign
          · exact h
        have h1 : f * Equiv.swap p0 p1 ∈ H := ih.2 hf
        have h2 : Equiv.swap p0 p1 * Equiv.swap u v ∈ H := hswap_any_inv u v huv
        have heq : f * Equiv.swap u v =
            (f * Equiv.swap p0 p1) * (Equiv.swap p0 p1 * Equiv.swap u v) := by
          simp [mul_assoc, ← mul_assoc (Equiv.swap p0 p1), Equiv.swap_mul_self]
        rw [heq]
        exact H.mul_mem h1 h2
      · intro hsign
        have hf : Equiv.Perm.sign f = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign f) with h | h
          · exact h
          · rw [h] at hsign; simp at hsign
        have h1 : f ∈ H := ih.1 hf
        have h2 : Equiv.swap u v * Equiv.swap p0 p1 ∈ H := hswap_any u v huv
        rw [mul_assoc]
        exact H.mul_mem h1 h2
  intro p hp
  rw [Equiv.Perm.mem_alternatingGroup] at hp
  exact (hmain p).1 hp

private lemma commutator_alternatingGroup_eq_top {k : ℕ} (hk5 : 5 ≤ k) :
    commutator (alternatingGroup (Fin k)) = ⊤ := by
  set A := alternatingGroup (Fin k)
  set H : Subgroup (Equiv.Perm (Fin k)) := (commutator A).map A.subtype
  have hle : A ≤ H := by
    refine alternatingGroup_le_of_star_threeCycles (by omega) ?_
    intro x hx0 hx1
    set p0 : Fin k := ⟨0, by omega⟩
    set p1 : Fin k := ⟨1, by omega⟩
    have huv : ∃ u v : Fin k, u ≠ v ∧ u ≠ p0 ∧ u ≠ p1 ∧ u ≠ x ∧ v ≠ p0 ∧ v ≠ p1 ∧ v ≠ x := by
      by_cases hx2 : x = ⟨2, by omega⟩
      · refine ⟨⟨3, by omega⟩, ⟨4, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [hx2, p0, p1, Fin.ext_iff]
      · by_cases hx3 : x = ⟨3, by omega⟩
        · refine ⟨⟨2, by omega⟩, ⟨4, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [hx3, p0, p1, Fin.ext_iff]
        · have hx2' : x.1 ≠ 2 := fun h => hx2 (Fin.ext h)
          have hx3' : x.1 ≠ 3 := fun h => hx3 (Fin.ext h)
          refine ⟨⟨2, by omega⟩, ⟨3, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [p0, p1, Fin.ext_iff, Ne.symm hx2', Ne.symm hx3']
    rcases huv with ⟨u, v, huv, hu0, hu1, hux, hv0, hv1, hvx⟩
    have h01 : p0 ≠ p1 := by simp [p0, p1]
    set σ : Equiv.Perm (Fin k) := Equiv.swap p0 p1 * Equiv.swap u v
    set τ : Equiv.Perm (Fin k) := threeCycle p0 p1 x
    have hσA : σ ∈ A := by
      rw [Equiv.Perm.mem_alternatingGroup]
      simp [σ, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap huv]
    have hτA : τ ∈ A := threeCycle_mem_alternatingGroup h01 hx1.symm
    have hσ_inv : σ⁻¹ = σ := by
      have hcomm : Equiv.swap p0 p1 * Equiv.swap u v = Equiv.swap u v * Equiv.swap p0 p1 := by
        apply Equiv.Perm.Disjoint.commute
        intro w
        by_cases hw0 : w = p0
        · right; subst hw0; exact Equiv.swap_apply_of_ne_of_ne hu0.symm hv0.symm
        · by_cases hw1 : w = p1
          · right; subst hw1; exact Equiv.swap_apply_of_ne_of_ne hu1.symm hv1.symm
          · left; exact Equiv.swap_apply_of_ne_of_ne hw0 hw1
      rw [inv_eq_iff_mul_eq_one]
      calc σ * σ = Equiv.swap p0 p1 * (Equiv.swap u v * Equiv.swap p0 p1) * Equiv.swap u v := by
            simp [σ, mul_assoc]
        _ = Equiv.swap p0 p1 * (Equiv.swap p0 p1 * Equiv.swap u v) * Equiv.swap u v := by
            rw [← hcomm]
        _ = (Equiv.swap p0 p1 * Equiv.swap p0 p1) * (Equiv.swap u v * Equiv.swap u v) := by
            simp
        _ = 1 := by simp
    have hσ_p0 : σ p0 = p1 := by
      simp [σ, Equiv.swap_apply_of_ne_of_ne hu0.symm hv0.symm]
    have hσ_p1 : σ p1 = p0 := by
      simp [σ, Equiv.swap_apply_of_ne_of_ne hu1.symm hv1.symm]
    have hσ_x : σ x = x := by
      simp [σ, Equiv.swap_apply_of_ne_of_ne hux.symm hvx.symm,
        Equiv.swap_apply_of_ne_of_ne hx0 hx1]
    have hcomm_eq : σ * τ * σ⁻¹ * τ⁻¹ = τ := by
      rw [conj_threeCycle, hσ_p0, hσ_p1, hσ_x]
      have hτinv : τ⁻¹ = threeCycle p0 x p1 := threeCycle_inv h01 hx1.symm hx0.symm
      rw [hτinv]
      apply Equiv.Perm.ext
      intro w
      by_cases hw0 : w = p0
      · subst hw0
        change threeCycle p1 p0 x (threeCycle p0 x p1 p0) = threeCycle p0 p1 x p0
        rw [threeCycle_apply_fst hx0.symm h01, threeCycle_apply_thd,
          threeCycle_apply_fst h01 hx0.symm]
      · by_cases hw1 : w = p1
        · subst hw1
          change threeCycle p1 p0 x (threeCycle p0 x p1 p1) = threeCycle p0 p1 x p1
          rw [threeCycle_apply_thd, threeCycle_apply_snd hx1.symm hx0.symm,
            threeCycle_apply_snd hx0.symm hx1.symm]
        · by_cases hwx : w = x
          · rw [hwx]
            change threeCycle p1 p0 x (threeCycle p0 x p1 x) = threeCycle p0 p1 x x
            rw [threeCycle_apply_snd h01 hx1, threeCycle_apply_fst h01.symm hx1.symm,
              threeCycle_apply_thd]
          · change threeCycle p1 p0 x (threeCycle p0 x p1 w) = threeCycle p0 p1 x w
            rw [threeCycle_apply_other hw0 hwx hw1, threeCycle_apply_other hw1 hw0 hwx,
              threeCycle_apply_other hw0 hw1 hwx]
    have hmem := Subgroup.commutator_mem_commutator
      (Subgroup.mem_top (⟨σ, hσA⟩ : A)) (Subgroup.mem_top (⟨τ, hτA⟩ : A))
    exact ⟨_, hmem, hcomm_eq⟩
  rw [eq_top_iff]
  intro g _
  rcases hle g.2 with ⟨h, hh, hval⟩
  have hEq : h = g := Subtype.ext hval
  exact hEq ▸ hh

/-! ## Cyclic Shift Permutation `finShift` on `Fin k` -/

/-- Cyclic shift `x ↦ x + 1 (mod k)` on `Fin k`. -/
private def finShift (k : ℕ) : Equiv.Perm (Fin k) where
  toFun x := ⟨(x.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt x.2)⟩
  invFun x := ⟨(x.1 + k - 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt x.2)⟩
  left_inv x := by
    apply Fin.ext
    dsimp
    have hx := x.2
    by_cases h : x.1 + 1 < k
    · rw [Nat.mod_eq_of_lt h]
      have : x.1 + 1 + k - 1 = x.1 + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · have hEq : x.1 + 1 = k := by omega
      rw [hEq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv x := by
    apply Fin.ext
    dsimp
    have hx := x.2
    by_cases h : x.1 = 0
    · have h1 : (0 + k - 1) % k = k - 1 := by
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [h, h1]
      have h2 : k - 1 + 1 = k := by omega
      rw [h2, Nat.mod_self]
    · have h1 : (x.1 + k - 1) % k = x.1 - 1 := by
        have hsum : x.1 + k - 1 = (x.1 - 1) + k := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : x.1 - 1 + 1 = x.1 := by omega
      rw [h2, Nat.mod_eq_of_lt hx]

private lemma finShift_pow_apply {k : ℕ} (n : ℕ) (x : Fin k) :
    ((finShift k ^ n) x).1 = (x.1 + n) % k := by
  induction n with
  | zero =>
    simp [Nat.mod_eq_of_lt x.2]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (((finShift k ^ m) x).1 + 1) % k = (x.1 + (m + 1)) % k
    rw [ih, Nat.mod_add_mod, add_assoc]

private lemma finShift_isFullCycle (k : ℕ) : IsFullCycle (finShift k) := by
  intro x y
  refine ⟨((y.1 + k - x.1 : ℕ) : ℤ), ?_⟩
  rw [zpow_natCast]
  apply Fin.ext
  rw [finShift_pow_apply]
  have hx := x.2
  have hy := y.2
  have hsum : x.1 + (y.1 + k - x.1) = y.1 + k := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

private lemma finShift_sq_isFullCycle {k : ℕ} (hk : Odd k) :
    IsFullCycle (finShift k ^ 2) := by
  rcases hk with ⟨m, rfl⟩
  have ha : IsFullCycle (finShift (2 * m + 1)) := finShift_isFullCycle (2 * m + 1)
  have : Nonempty (Fin (2 * m + 1)) := ⟨⟨0, by omega⟩⟩
  have hpow : (finShift (2 * m + 1) ^ 2) ^ (m + 1) = finShift (2 * m + 1) := by
    rw [← pow_mul]
    have hexp : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hexp, pow_add, pow_one]
    have hord : orderOf (finShift (2 * m + 1)) = 2 * m + 1 := by
      rw [ha.orderOf_eq, Fintype.card_fin]
    have h1 : finShift (2 * m + 1) ^ (2 * m + 1) = 1 := by
      have h := pow_orderOf_eq_one (finShift (2 * m + 1))
      rwa [hord] at h
    rw [h1, one_mul]
  intro x y
  rcases sameCycle_exists_nat_pow (ha x y) with ⟨n, rfl⟩
  refine ⟨(((m + 1) * n : ℕ) : ℤ), ?_⟩
  rw [zpow_natCast, pow_mul, hpow]

/-! ## Main Theorems (Section 9 of Theorem B) -/

/-- Specialize the order formula of Theorem B at `k = 1`. In C3 this independently recovers
the order 24 for the theta map, the `{2,3}` case of Giovanni Luca Marchetti's Proposition 3.5
in *Rubik's Abstract Polytopes* (arXiv:2502.13518v2). -/
theorem threeFace_order_k1 (a b : Equiv.Perm (Fin 1)) (R_ord : ℕ)
    (hord : R_ord * Nat.card (Abelianization (Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin 1))))) =
      8 * threeFaceDelta a b * (Nat.card (Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin 1))))) ^ 5) :
    R_ord = 24 := by
  set G := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin 1)))
  have ha1 : a = 1 := Subsingleton.elim a 1
  have hG_card : Nat.card G = 1 := Nat.card_unique
  have hB_card : Nat.card (Abelianization G) = 1 := by
    have hle := natCard_abelianization_le G
    have hpos : 0 < Nat.card (Abelianization G) :=
      Nat.card_pos_iff.mpr ⟨⟨1⟩, finite_abelianization G⟩
    omega
  have hδ : threeFaceDelta a b = 3 := by
    unfold threeFaceDelta
    dsimp only
    split_ifs with h
    · exfalso
      rcases h with ⟨χ, hχa, _⟩
      have ha_one : (⟨a, Subgroup.subset_closure (by simp)⟩ : G) = 1 := Subtype.ext ha1
      rw [ha_one, map_one] at hχa
      have h01 : (0 : ZMod 3) = 1 := Multiplicative.ofAdd.injective hχa
      exact absurd h01 (by decide)
    · rfl
  change R_ord * Nat.card (Abelianization G) = 8 * threeFaceDelta a b * (Nat.card G) ^ 5 at hord
  rw [hG_card, hB_card, hδ] at hord
  omega

/-- Evaluate the three-face order formula in the six-vertex case of C3. -/
theorem threeFace_order_k3 (a b : Equiv.Perm (Fin 3))
    (ha : IsFullCycle a) (hb : IsFullCycle b) (hba : IsFullCycle (b⁻¹ * a)) (R_ord : ℕ)
    (hord : R_ord * Nat.card (Abelianization (Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin 3))))) =
      8 * threeFaceDelta a b * (Nat.card (Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin 3))))) ^ 5) :
    R_ord = 648 := by
  set G := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin 3)))
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  have hG_le_A : G ≤ alternatingGroup (Fin 3) := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ha.mem_alternatingGroup hodd3
    · exact hb.mem_alternatingGroup hodd3
  have hz_le_G : Subgroup.zpowers a ≤ G :=
    Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
  have hz_card : Nat.card (Subgroup.zpowers a) = 3 := ha.natCard_zpowers (by omega)
  have hA_card : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [natCard_alternatingGroup (by omega)]
    decide
  have hG_card : Nat.card G = 3 := by
    have h1 := natCard_subgroup_le hz_le_G
    have h2 := natCard_subgroup_le hG_le_A
    omega
  have hG_eq : G = Subgroup.zpowers a :=
    (subgroup_eq_of_le_of_card_eq hz_le_G (by omega)).symm
  have hB_card : Nat.card (Abelianization G) = 3 := by
    rw [natCard_abelianization_eq_of_comm G]
    · exact hG_card
    · intro x y
      have hx : x.1 ∈ Subgroup.zpowers a := hG_eq ▸ x.2
      have hy : y.1 ∈ Subgroup.zpowers a := hG_eq ▸ y.2
      rcases hx with ⟨m, hm⟩
      rcases hy with ⟨n, hn⟩
      apply Subtype.ext
      change x.1 * y.1 = y.1 * x.1
      rw [← hm, ← hn, ← zpow_add, ← zpow_add, add_comm]
  have hδ : threeFaceDelta a b = 1 :=
    threeFaceDelta_eq_one_of_cyclic (by omega) (dvd_refl 3) ha hb hba hG_eq
  change R_ord * Nat.card (Abelianization G) = 8 * threeFaceDelta a b * (Nat.card G) ^ 5 at hord
  rw [hG_card, hB_card, hδ] at hord
  omega

/-- Derive the bounds and equality criteria in C3 from the three-face order formula.
The constructions below supply the permutation pairs used to attain the bounds. -/
theorem threeFace_extrema_bounds {k : ℕ} (hk : Odd k) (hk5 : 5 ≤ k)
    (a b : Equiv.Perm (Fin k)) (ha : IsFullCycle a) (hb : IsFullCycle b)
    (hba : IsFullCycle (b⁻¹ * a)) (R_ord : ℕ)
    (hord : R_ord * Nat.card (Abelianization (Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k))))) =
      8 * threeFaceDelta a b * (Nat.card (Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k))))) ^ 5) :
    let G := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k)))
    let minOrd := if 3 ∣ k then 8 * k ^ 4 else 24 * k ^ 4
    let maxOrd := 24 * (Nat.factorial k / 2) ^ 5
    minOrd ≤ R_ord ∧ (R_ord = minOrd ↔ G = Subgroup.zpowers a) ∧
    R_ord ≤ maxOrd ∧ (R_ord = maxOrd ↔ G = alternatingGroup (Fin k)) := by
  dsimp only
  set G := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k)))
  set B_card := Nat.card (Abelianization G)
  set G_card := Nat.card G
  set δ := threeFaceDelta a b
  have hk_pos : 0 < k := by omega
  have hG_le_A : G ≤ alternatingGroup (Fin k) := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ha.mem_alternatingGroup hk
    · exact hb.mem_alternatingGroup hk
  have hz_le_G : Subgroup.zpowers a ≤ G :=
    Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
  have hz_card : Nat.card (Subgroup.zpowers a) = k := ha.natCard_zpowers hk_pos
  have hA_card : Nat.card (alternatingGroup (Fin k)) = Nat.factorial k / 2 :=
    natCard_alternatingGroup (by omega)
  have hk_le_G : k ≤ G_card := by
    rw [← hz_card]
    exact natCard_subgroup_le hz_le_G
  have hG_le_Ak : G_card ≤ Nat.factorial k / 2 := by
    rw [← hA_card]
    exact natCard_subgroup_le hG_le_A
  have hB_pos : 0 < B_card := Nat.card_pos_iff.mpr ⟨⟨1⟩, finite_abelianization G⟩
  have hB_le_G : B_card ≤ G_card := natCard_abelianization_le G
  have hδ_cases : δ = 1 ∨ δ = 3 := by
    dsimp [δ, threeFaceDelta]
    split_ifs <;> simp
  have hδ_pos : 1 ≤ δ := by omega
  have hδ_le3 : δ ≤ 3 := by omega
  have hord' : R_ord * B_card = 8 * δ * G_card ^ 5 := hord
  have hlow_G : 8 * δ * G_card ^ 4 ≤ R_ord := by
    have hmul : 8 * δ * G_card ^ 4 * B_card ≤ R_ord * B_card := by
      calc 8 * δ * G_card ^ 4 * B_card
          ≤ 8 * δ * G_card ^ 4 * G_card := Nat.mul_le_mul_left _ hB_le_G
        _ = 8 * δ * G_card ^ 5 := by ring
        _ = R_ord * B_card := hord'.symm
    exact Nat.le_of_mul_le_mul_right hmul hB_pos
  have hG_comm_of_cyclic : G = Subgroup.zpowers a → B_card = k := by
    intro hGeq
    have hGc : G_card = k := by dsimp [G_card]; rw [hGeq, hz_card]
    rw [← hGc]
    apply natCard_abelianization_eq_of_comm
    intro x y
    rcases (hGeq ▸ x.2 : x.1 ∈ Subgroup.zpowers a) with ⟨m, hm⟩
    rcases (hGeq ▸ y.2 : y.1 ∈ Subgroup.zpowers a) with ⟨n, hn⟩
    apply Subtype.ext
    change x.1 * y.1 = y.1 * x.1
    rw [← hm, ← hn, ← zpow_add, ← zpow_add, add_comm]
  have hpow4_le : k ^ 4 ≤ G_card ^ 4 := Nat.pow_le_pow_left hk_le_G 4
  have hpow5_le : G_card ^ 5 ≤ (Nat.factorial k / 2) ^ 5 := Nat.pow_le_pow_left hG_le_Ak 5
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- minOrd ≤ R_ord
    split_ifs with h3
    · calc 8 * k ^ 4 = 8 * 1 * k ^ 4 := by ring
        _ ≤ 8 * δ * G_card ^ 4 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 8 hδ_pos) hpow4_le
        _ ≤ R_ord := hlow_G
    · have hδ3 : δ = 3 := threeFaceDelta_eq_three_of_not_dvd hk_pos h3 ha
      calc 24 * k ^ 4 = 8 * δ * k ^ 4 := by rw [hδ3]
        _ ≤ 8 * δ * G_card ^ 4 := Nat.mul_le_mul_left _ hpow4_le
        _ ≤ R_ord := hlow_G
  · -- R_ord = minOrd ↔ G = Subgroup.zpowers a
    constructor
    · intro hEq
      have hG4_le : G_card ^ 4 ≤ k ^ 4 := by
        split_ifs at hEq with h3
        · have : 8 * 1 * G_card ^ 4 ≤ 8 * k ^ 4 := by
            calc 8 * 1 * G_card ^ 4 ≤ 8 * δ * G_card ^ 4 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hδ_pos)
              _ ≤ R_ord := hlow_G
              _ = 8 * k ^ 4 := hEq
          omega
        · have hδ3 : δ = 3 := threeFaceDelta_eq_three_of_not_dvd hk_pos h3 ha
          rw [hδ3] at hlow_G
          omega
      have hG_eq_k : G_card = k := by
        by_contra hne
        have hlt : k < G_card := lt_of_le_of_ne hk_le_G (Ne.symm hne)
        have hpow_lt : k ^ 4 < G_card ^ 4 := Nat.pow_lt_pow_left hlt (by omega)
        omega
      exact (subgroup_eq_of_le_of_card_eq hz_le_G (by omega)).symm
    · intro hGeq
      have hGc : G_card = k := by dsimp [G_card]; rw [hGeq, hz_card]
      have hBc : B_card = k := hG_comm_of_cyclic hGeq
      split_ifs with h3
      · have hδ1 : δ = 1 := threeFaceDelta_eq_one_of_cyclic hk_pos h3 ha hb hba hGeq
        rw [hGc, hBc, hδ1] at hord'
        have hmul : R_ord * k = (8 * k ^ 4) * k := by
          calc R_ord * k = 8 * 1 * k ^ 5 := hord'
            _ = (8 * k ^ 4) * k := by ring
        exact Nat.eq_of_mul_eq_mul_right hk_pos hmul
      · have hδ3 : δ = 3 := threeFaceDelta_eq_three_of_not_dvd hk_pos h3 ha
        rw [hGc, hBc, hδ3] at hord'
        have hmul : R_ord * k = (24 * k ^ 4) * k := by
          calc R_ord * k = 8 * 3 * k ^ 5 := hord'
            _ = (24 * k ^ 4) * k := by ring
        exact Nat.eq_of_mul_eq_mul_right hk_pos hmul
  · -- R_ord ≤ maxOrd
    calc R_ord = R_ord * 1 := (mul_one _).symm
      _ ≤ R_ord * B_card := Nat.mul_le_mul_left _ hB_pos
      _ = 8 * δ * G_card ^ 5 := hord'
      _ ≤ 8 * 3 * (Nat.factorial k / 2) ^ 5 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 8 hδ_le3) hpow5_le
      _ = 24 * (Nat.factorial k / 2) ^ 5 := by ring
  · -- R_ord = maxOrd ↔ G = alternatingGroup (Fin k)
    constructor
    · intro hEq
      have hge : (Nat.factorial k / 2) ^ 5 ≤ G_card ^ 5 := by
        have h1 : 24 * (Nat.factorial k / 2) ^ 5 ≤ 24 * G_card ^ 5 := by
          calc 24 * (Nat.factorial k / 2) ^ 5 = R_ord := hEq.symm
            _ = R_ord * 1 := (mul_one _).symm
            _ ≤ R_ord * B_card := Nat.mul_le_mul_left _ hB_pos
            _ = 8 * δ * G_card ^ 5 := hord'
            _ ≤ 8 * 3 * G_card ^ 5 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hδ_le3)
            _ = 24 * G_card ^ 5 := by ring
        omega
      have hGc : G_card = Nat.factorial k / 2 := by
        by_contra hne
        have hlt : G_card < Nat.factorial k / 2 := lt_of_le_of_ne hG_le_Ak hne
        have hpow_lt : G_card ^ 5 < (Nat.factorial k / 2) ^ 5 :=
          Nat.pow_lt_pow_left hlt (by omega)
        omega
      exact subgroup_eq_of_le_of_card_eq hG_le_A (by omega)
    · intro hGeq
      have hcomm_top : commutator G = ⊤ := by
        have eG : G ≃* alternatingGroup (Fin k) := MulEquiv.subgroupCongr hGeq
        have htopA : commutator (alternatingGroup (Fin k)) = ⊤ :=
          commutator_alternatingGroup_eq_top hk5
        have hle : commutator (alternatingGroup (Fin k)) ≤
            (commutator G).map eG.toMonoidHom := by
          rw [commutator, Subgroup.commutator_le]
          intro x _ y _
          have hmem := Subgroup.commutator_mem_commutator
            (Subgroup.mem_top (eG.symm x)) (Subgroup.mem_top (eG.symm y))
          refine ⟨_, hmem, ?_⟩
          simp [commutatorElement_def]
        rw [eq_top_iff]
        intro g _
        have hmem : eG g ∈ (commutator G).map eG.toMonoidHom :=
          hle (htopA ▸ Subgroup.mem_top (eG g))
        rcases hmem with ⟨x, hx, hxe⟩
        exact (eG.injective hxe) ▸ hx
      have hBc : B_card = 1 := natCard_abelianization_eq_one_of_commutator_top G hcomm_top
      have hδ3 : δ = 3 := by
        dsimp [δ, threeFaceDelta]
        split_ifs with h
        · exfalso
          rcases h with ⟨χ, hχa, _⟩
          have h1 := hom_eq_one_of_commutator_top hcomm_top χ
            ⟨a, Subgroup.subset_closure (by simp)⟩
          rw [hχa] at h1
          have h10 : (1 : ZMod 3) = 0 := Multiplicative.ofAdd.injective h1
          exact absurd h10 (by decide)
        · rfl
      have hGc : G_card = Nat.factorial k / 2 := by
        dsimp [G_card]
        rw [hGeq, hA_card]
      rw [hBc, hδ3, hGc, mul_one] at hord'
      calc R_ord = 8 * 3 * (Nat.factorial k / 2) ^ 5 := hord'
        _ = 24 * (Nat.factorial k / 2) ^ 5 := by ring

/-- Explicit cyclic realization achieving the minimum three-face Rubik group order for every
odd `k ≥ 5`. -/
theorem exists_min_threeFace_pair {k : ℕ} (hk : Odd k) (hk5 : 5 ≤ k) :
    ∃ a b : Equiv.Perm (Fin k), IsFullCycle a ∧ IsFullCycle b ∧ IsFullCycle (b⁻¹ * a) ∧
      Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k))) = Subgroup.zpowers a := by
  have _ := hk5
  refine ⟨finShift k, (finShift k)⁻¹, finShift_isFullCycle k, (finShift_isFullCycle k).inv, ?_, ?_⟩
  · simpa [pow_two] using finShift_sq_isFullCycle hk
  · refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact Subgroup.mem_zpowers _
    · exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)

/-- Explicit alternating-group realization achieving the maximum three-face Rubik group order
for every odd `k ≥ 5`. -/
theorem exists_max_threeFace_pair {k : ℕ} (hk : Odd k) (hk5 : 5 ≤ k) :
    ∃ a b : Equiv.Perm (Fin k), IsFullCycle a ∧ IsFullCycle b ∧ IsFullCycle (b⁻¹ * a) ∧
      Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k))) = alternatingGroup (Fin k) := by
  set a : Equiv.Perm (Fin k) := finShift k
  set p0 : Fin k := ⟨0, by omega⟩
  set p1 : Fin k := ⟨1, by omega⟩
  set p2 : Fin k := ⟨2, by omega⟩
  set p3 : Fin k := ⟨3, by omega⟩
  set pm2 : Fin k := ⟨k - 2, by omega⟩
  set pm1 : Fin k := ⟨k - 1, by omega⟩
  have h_pm1_2 : pm1 ≠ p2 := by simp [pm1, p2, Fin.ext_iff]; omega
  have h_2_1 : p2 ≠ p1 := by simp [p2, p1, Fin.ext_iff]
  have h_pm1_1 : pm1 ≠ p1 := by simp [pm1, p1, Fin.ext_iff]; omega
  have h_0_1 : p0 ≠ p1 := by simp [p0, p1, Fin.ext_iff]
  have h_0_2 : p0 ≠ p2 := by simp [p0, p2, Fin.ext_iff]
  have h_0_3 : p0 ≠ p3 := by simp [p0, p3, Fin.ext_iff]
  have h_1_3 : p1 ≠ p3 := by simp [p1, p3, Fin.ext_iff]
  have h_2_3 : p2 ≠ p3 := by simp [p2, p3, Fin.ext_iff]
  have h_pm2_0 : pm2 ≠ p0 := by simp [pm2, p0, Fin.ext_iff]; omega
  have h_pm2_1 : pm2 ≠ p1 := by simp [pm2, p1, Fin.ext_iff]; omega
  have h_pm2_2 : pm2 ≠ p2 := by simp [pm2, p2, Fin.ext_iff]; omega
  have h_pm2_pm1 : pm2 ≠ pm1 := by simp [pm2, pm1, Fin.ext_iff]; omega
  have h_pm1_0 : pm1 ≠ p0 := by simp [pm1, p0, Fin.ext_iff]; omega
  set t : Equiv.Perm (Fin k) := threeCycle pm1 p2 p1
  set b : Equiv.Perm (Fin k) := t * a⁻¹
  have ha : IsFullCycle a := finShift_isFullCycle k
  -- Step 1: `b = t * a⁻¹` is a full k-cycle: 0 ↦ 2 ↦ k-1 ↦ k-2 ↦ ... ↦ 3 ↦ 1 ↦ 0.
  have hb_step : ∀ x : Fin k, b x = t (a⁻¹ x) := fun _ => rfl
  have ha_inv_val : ∀ x : Fin k, (a⁻¹ x).1 = (x.1 + k - 1) % k := fun _ => rfl
  have hb0 : b p0 = p2 := by
    rw [hb_step]
    have hinv : a⁻¹ p0 = pm1 := by
      apply Fin.ext; rw [ha_inv_val]; dsimp [p0, pm1]
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [hinv, threeCycle_apply_fst h_pm1_2 h_pm1_1]
  have hb1 : b p1 = p0 := by
    rw [hb_step]
    have hinv : a⁻¹ p1 = p0 := by
      apply Fin.ext; rw [ha_inv_val]; dsimp [p1, p0]
      have : 1 + k - 1 = k := by omega
      rw [this, Nat.mod_self]
    rw [hinv, threeCycle_apply_other h_pm1_0.symm h_0_2 h_0_1]
  have hb2 : b p2 = pm1 := by
    rw [hb_step]
    have hinv : a⁻¹ p2 = p1 := by
      apply Fin.ext; rw [ha_inv_val]; dsimp [p2, p1]
      have : 2 + k - 1 = 1 + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hinv, threeCycle_apply_thd]
  have hb_dec : ∀ x : Fin k, 4 ≤ x.1 → b x = ⟨x.1 - 1, by omega⟩ := by
    intro x hx4
    rw [hb_step]
    have hx := x.2
    have hinv : a⁻¹ x = ⟨x.1 - 1, by omega⟩ := by
      apply Fin.ext; rw [ha_inv_val]
      have : x.1 + k - 1 = (x.1 - 1) + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hinv]
    refine threeCycle_apply_other ?_ ?_ ?_ <;>
      (simp [pm1, p2, p1, Fin.ext_iff]; omega)
  have hb_from_0 : ∀ x : Fin k, b.SameCycle p0 x := by
    have hdesc : ∀ j : ℕ, j ≤ k - 4 → b.SameCycle p0 ⟨k - 1 - j, by omega⟩ := by
      intro j
      induction j with
      | zero =>
        intro _
        have h1 : b.SameCycle p0 p2 := ⟨1, by simpa using hb0⟩
        have h2 : b.SameCycle p2 pm1 := ⟨1, by simpa using hb2⟩
        simpa [pm1] using h1.trans h2
      | succ j ih =>
        intro hj
        have hprev : b.SameCycle p0 ⟨k - 1 - j, by omega⟩ := ih (by omega)
        have hstep : b ⟨k - 1 - j, by omega⟩ = ⟨k - 1 - (j + 1), by omega⟩ := by
          rw [hb_dec ⟨k - 1 - j, by omega⟩ (by dsimp; omega)]
          apply Fin.ext; dsimp; omega
        exact hprev.trans ⟨1, by simpa using hstep⟩
    intro x
    have hx := x.2
    by_cases hx0 : x.1 = 0
    · have : x = p0 := Fin.ext hx0
      rw [this]
    · by_cases hx1 : x.1 = 1
      · have : x = p1 := Fin.ext hx1
        rw [this]
        exact Equiv.Perm.SameCycle.symm ⟨1, by simpa using hb1⟩
      · by_cases hx2 : x.1 = 2
        · have : x = p2 := Fin.ext hx2
          rw [this]
          exact ⟨1, by simpa using hb0⟩
        · have h3 : 3 ≤ x.1 := by omega
          have hsc := hdesc (k - 1 - x.1) (by omega)
          have heq : (⟨k - 1 - (k - 1 - x.1), by omega⟩ : Fin k) = x := by
            apply Fin.ext; dsimp; omega
          exact heq ▸ hsc
  have hb : IsFullCycle b := fun x y => (hb_from_0 x).symm.trans (hb_from_0 y)
  -- Step 2: `b⁻¹ * a = a * (t⁻¹ * a^2) * a⁻¹` is conjugate to `c = t⁻¹ * a^2`, a full k-cycle.
  set c : Equiv.Perm (Fin k) := t⁻¹ * a ^ 2
  have hba_conj : b⁻¹ * a = a * c * a⁻¹ := by
    simp [b, c, pow_two, mul_assoc]
  have htinv : t⁻¹ = threeCycle pm1 p1 p2 := threeCycle_inv h_pm1_2 h_2_1 h_pm1_1
  have hc_step : ∀ x : Fin k, c x = t⁻¹ ((a ^ 2) x) := fun _ => rfl
  have hc0 : c p0 = pm1 := by
    rw [hc_step, htinv]
    have ha2 : (a ^ 2) p0 = p2 := by
      apply Fin.ext; rw [finShift_pow_apply]; dsimp [p0, p2]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [ha2, threeCycle_apply_thd]
  have hc_pm1 : c pm1 = p2 := by
    rw [hc_step, htinv]
    have ha2 : (a ^ 2) pm1 = p1 := by
      apply Fin.ext; rw [finShift_pow_apply]; dsimp [pm1, p1]
      have : k - 1 + 2 = 1 + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [ha2, threeCycle_apply_snd h_pm1_2 h_2_1.symm]
  have hc_pm3 : c ⟨k - 3, by omega⟩ = p1 := by
    rw [hc_step, htinv]
    have ha2 : (a ^ 2) ⟨k - 3, by omega⟩ = pm1 := by
      apply Fin.ext; rw [finShift_pow_apply]; dsimp [pm1]
      have : k - 3 + 2 = k - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [ha2, threeCycle_apply_fst h_pm1_1 h_pm1_2]
  have hc_add2 : ∀ (x : Fin k) (_ : 1 ≤ x.1) (hx4 : x.1 ≤ k - 4),
      c x = ⟨x.1 + 2, by omega⟩ := by
    intro x hx1 hx4
    rw [hc_step, htinv]
    have ha2 : (a ^ 2) x = ⟨x.1 + 2, by omega⟩ := by
      apply Fin.ext; rw [finShift_pow_apply]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [ha2]
    refine threeCycle_apply_other ?_ ?_ ?_ <;>
      (simp [pm1, p1, p2, Fin.ext_iff]; try omega)
  have hc_from_0 : ∀ x : Fin k, c.SameCycle p0 x := by
    have hsc_pm1 : c.SameCycle p0 pm1 := ⟨1, by simpa using hc0⟩
    have hsc_2 : c.SameCycle p0 p2 := hsc_pm1.trans ⟨1, by simpa using hc_pm1⟩
    have heven : ∀ (j : ℕ) (_ : 1 ≤ j) (hj : 2 * j ≤ k - 3),
        c.SameCycle p0 ⟨2 * j, by omega⟩ := by
      intro j
      induction j with
      | zero => intro h; omega
      | succ j ih =>
        intro _ hle
        by_cases hj0 : j = 0
        · subst hj0; simpa [p2] using hsc_2
        · have hprev : c.SameCycle p0 ⟨2 * j, by omega⟩ := ih (by omega) (by omega)
          have hstep : c ⟨2 * j, by omega⟩ = ⟨2 * (j + 1), by omega⟩ := by
            rw [hc_add2 ⟨2 * j, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
            apply Fin.ext; dsimp; omega
          exact hprev.trans ⟨1, by simpa using hstep⟩
    rcases hk with ⟨m, hkm⟩
    have hsc_pm3 : c.SameCycle p0 ⟨k - 3, by omega⟩ := by
      have hsc := heven (m - 1) (by omega) (by omega)
      have heq : (⟨2 * (m - 1), by omega⟩ : Fin k) = ⟨k - 3, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      exact heq ▸ hsc
    have hsc_1 : c.SameCycle p0 p1 := hsc_pm3.trans ⟨1, by simpa using hc_pm3⟩
    have hodd : ∀ (j : ℕ) (hj : 2 * j + 1 ≤ k - 2),
        c.SameCycle p0 ⟨2 * j + 1, by omega⟩ := by
      intro j
      induction j with
      | zero => intro _; simpa [p1] using hsc_1
      | succ j ih =>
        intro hle
        have hprev : c.SameCycle p0 ⟨2 * j + 1, by omega⟩ := ih (by omega)
        have hstep : c ⟨2 * j + 1, by omega⟩ = ⟨2 * (j + 1) + 1, by omega⟩ := by
          rw [hc_add2 ⟨2 * j + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
          apply Fin.ext; dsimp; omega
        exact hprev.trans ⟨1, by simpa using hstep⟩
    intro x
    have hx := x.2
    by_cases hx0 : x.1 = 0
    · exact (Fin.ext hx0 : x = p0) ▸ Equiv.Perm.SameCycle.refl c p0
    · by_cases hx_last : x.1 = k - 1
      · exact (Fin.ext hx_last : x = pm1) ▸ hsc_pm1
      · by_cases hpar : x.1 % 2 = 0
        · have hsc := heven (x.1 / 2) (by omega) (by omega)
          have heq : (⟨2 * (x.1 / 2), by omega⟩ : Fin k) = x := by
            apply Fin.ext; dsimp; omega
          exact heq ▸ hsc
        · have hsc := hodd (x.1 / 2) (by omega)
          have heq : (⟨2 * (x.1 / 2) + 1, by omega⟩ : Fin k) = x := by
            apply Fin.ext; dsimp; omega
          exact heq ▸ hsc
  have hc : IsFullCycle c := fun x y => (hc_from_0 x).symm.trans (hc_from_0 y)
  have hba : IsFullCycle (b⁻¹ * a) := by
    rw [hba_conj]
    exact hc.conj a
  -- Step 3: Show `G = Subgroup.closure {a, b} = alternatingGroup (Fin k)`.
  set G := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin k)))
  have hG_le_A : G ≤ alternatingGroup (Fin k) := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ha.mem_alternatingGroup hk
    · exact hb.mem_alternatingGroup hk
  have haG : a ∈ G := Subgroup.subset_closure (by simp)
  have hbG : b ∈ G := Subgroup.subset_closure (by simp)
  have htG : t ∈ G := by
    have : t = b * a := by simp [b, mul_assoc]
    rw [this]
    exact G.mul_mem hbG haG
  have htinvG : t⁻¹ ∈ G := G.inv_mem htG
  -- `u = a⁻¹ * t⁻¹ * a = (k-2, 0, 1) ∈ G` and `v = t⁻¹ = (k-1, 1, 2) ∈ G`
  set u : Equiv.Perm (Fin k) := threeCycle pm2 p0 p1
  have huG : u ∈ G := by
    have hu_eq : a⁻¹ * t⁻¹ * a = u := by
      have := conj_threeCycle a⁻¹ pm1 p1 p2
      rw [inv_inv, ← htinv] at this
      rw [this]
      have h1 : a⁻¹ pm1 = pm2 := by
        apply Fin.ext; rw [ha_inv_val]; dsimp [pm1, pm2]
        have : k - 1 + k - 1 = (k - 2) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : a⁻¹ p1 = p0 := by
        apply Fin.ext; rw [ha_inv_val]; dsimp [p1, p0]
        have : 1 + k - 1 = k := by omega
        rw [this, Nat.mod_self]
      have h3 : a⁻¹ p2 = p1 := by
        apply Fin.ext; rw [ha_inv_val]; dsimp [p2, p1]
        have : 2 + k - 1 = 1 + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, h3]
    rw [← hu_eq]
    exact G.mul_mem (G.mul_mem (G.inv_mem haG) htinvG) haG
  -- `s0 = a * t⁻¹ * a⁻¹ = (0, 2, 3) ∈ G`
  set s0 : Equiv.Perm (Fin k) := threeCycle p0 p2 p3
  have hs0G : s0 ∈ G := by
    have hs0_eq : a * t⁻¹ * a⁻¹ = s0 := by
      rw [htinv, conj_threeCycle]
      have h1 : a pm1 = p0 := by
        apply Fin.ext; change (k - 1 + 1) % k = 0
        have : k - 1 + 1 = k := by omega
        rw [this, Nat.mod_self]
      have h2 : a p1 = p2 := by
        apply Fin.ext; change (1 + 1) % k = 2; rw [Nat.mod_eq_of_lt (by omega)]
      have h3 : a p2 = p3 := by
        apply Fin.ext; change (2 + 1) % k = 3; rw [Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, h3]
    rw [← hs0_eq]
    exact G.mul_mem (G.mul_mem haG htinvG) (G.inv_mem haG)
  -- `c2 = (0, 1, 2) ∈ G` via `u⁻¹ * t⁻¹ * u * t = (0, 2, 1)`
  set c2 : Equiv.Perm (Fin k) := threeCycle p0 p1 p2
  have hc2G : c2 ∈ G := by
    have hcomm : u⁻¹ * t⁻¹ * u * t = threeCycle p0 p2 p1 := by
      have huinv : u⁻¹ = threeCycle pm2 p1 p0 := threeCycle_inv h_pm2_0 h_0_1 h_pm2_1
      have hconj : u⁻¹ * t⁻¹ * u = threeCycle pm1 p0 p2 := by
        have := conj_threeCycle u⁻¹ pm1 p1 p2
        rw [inv_inv, ← htinv] at this
        rw [this, huinv,
          threeCycle_apply_other h_pm2_pm1.symm h_pm1_1 h_pm1_0,
          threeCycle_apply_snd h_pm2_0 h_0_1.symm,
          threeCycle_apply_other h_pm2_2.symm h_2_1 h_0_2.symm]
      rw [hconj]
      apply Equiv.Perm.ext
      intro w
      by_cases hw0 : w = p0
      · subst hw0
        change threeCycle pm1 p0 p2 (t p0) = threeCycle p0 p2 p1 p0
        rw [threeCycle_apply_other h_pm1_0.symm h_0_2 h_0_1,
          threeCycle_apply_snd h_pm1_2 h_0_2, threeCycle_apply_fst h_0_2 h_0_1]
      · by_cases hw2 : w = p2
        · subst hw2
          change threeCycle pm1 p0 p2 (t p2) = threeCycle p0 p2 p1 p2
          rw [threeCycle_apply_snd h_pm1_1 h_2_1,
            threeCycle_apply_other h_pm1_1.symm h_0_1.symm h_2_1.symm,
            threeCycle_apply_snd h_0_1 h_2_1]
        · by_cases hw1 : w = p1
          · subst hw1
            change threeCycle pm1 p0 p2 (t p1) = threeCycle p0 p2 p1 p1
            rw [threeCycle_apply_thd, threeCycle_apply_fst h_pm1_0 h_pm1_2,
              threeCycle_apply_thd]
          · by_cases hwpm1 : w = pm1
            · subst hwpm1
              change threeCycle pm1 p0 p2 (t pm1) = threeCycle p0 p2 p1 pm1
              rw [threeCycle_apply_fst h_pm1_2 h_pm1_1, threeCycle_apply_thd,
                threeCycle_apply_other h_pm1_0 h_pm1_2 h_pm1_1]
            · change threeCycle pm1 p0 p2 (t w) = threeCycle p0 p2 p1 w
              rw [threeCycle_apply_other hwpm1 hw2 hw1,
                threeCycle_apply_other hwpm1 hw0 hw2,
                threeCycle_apply_other hw0 hw2 hw1]
    have hinv_eq : (threeCycle p0 p2 p1)⁻¹ = c2 := threeCycle_inv h_0_2 h_2_1 h_0_1
    rw [← hinv_eq, ← hcomm]
    exact G.inv_mem (G.mul_mem (G.mul_mem (G.mul_mem (G.inv_mem huG) htinvG) huG) htG)
  -- `c3 = (0, 1, 3) ∈ G` via `c2 * s0 * c2⁻¹ = (1, 0, 3)`
  set c3 : Equiv.Perm (Fin k) := threeCycle p0 p1 p3
  have hc3G : c3 ∈ G := by
    have hconj : c2 * s0 * c2⁻¹ = threeCycle p1 p0 p3 := by
      rw [conj_threeCycle,
        threeCycle_apply_fst h_0_1 h_0_2,
        threeCycle_apply_thd,
        threeCycle_apply_other h_0_3.symm h_1_3.symm h_2_3.symm]
    have hinv_eq : (threeCycle p1 p0 p3)⁻¹ = c3 := by
      rw [threeCycle_inv h_0_1.symm h_0_3 h_1_3, threeCycle_rot h_1_3 h_0_3.symm h_0_1.symm,
        threeCycle_rot h_0_3.symm h_0_1 h_1_3.symm]
    rw [← hinv_eq, ← hconj]
    exact G.inv_mem (G.mul_mem (G.mul_mem hc2G hs0G) (G.inv_mem hc2G))
  -- Inductively get `threeCycle p0 p1 x ∈ G` for all `3 ≤ x.1 < k`
  have hc_ge3 : ∀ m : ℕ, 3 ≤ m → (hm : m < k) → threeCycle p0 p1 ⟨m, hm⟩ ∈ G := by
    intro m hm3
    induction m with
    | zero => omega
    | succ m ih =>
      intro hmk
      by_cases hm2 : m = 2
      · subst hm2; exact hc3G
      · have hprev : threeCycle p0 p1 ⟨m, by omega⟩ ∈ G := ih (by omega) (by omega)
        set w : Equiv.Perm (Fin k) := a ^ (m - 1) * c2 * (a ^ (m - 1))⁻¹
        have hwG : w ∈ G :=
          G.mul_mem (G.mul_mem (G.pow_mem haG (m - 1)) hc2G)
            (G.inv_mem (G.pow_mem haG (m - 1)))
        have hw_eq : w = threeCycle ⟨m - 1, by omega⟩ ⟨m, by omega⟩ ⟨m + 1, hmk⟩ := by
          dsimp [w, c2]
          rw [conj_threeCycle]
          have h1 : (a ^ (m - 1)) p0 = ⟨m - 1, by omega⟩ := by
            apply Fin.ext; rw [finShift_pow_apply]; dsimp [p0]
            rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          have h2 : (a ^ (m - 1)) p1 = ⟨m, by omega⟩ := by
            apply Fin.ext; rw [finShift_pow_apply]; dsimp [p1]
            have : 1 + (m - 1) = m := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          have h3 : (a ^ (m - 1)) p2 = ⟨m + 1, hmk⟩ := by
            apply Fin.ext; rw [finShift_pow_apply]; dsimp [p2]
            have : 2 + (m - 1) = m + 1 := by omega
            rw [this, Nat.mod_eq_of_lt hmk]
          rw [h1, h2, h3]
        have hstep : w * threeCycle p0 p1 ⟨m, by omega⟩ * w⁻¹ =
            threeCycle p0 p1 ⟨m + 1, hmk⟩ := by
          rw [conj_threeCycle, hw_eq]
          have hw0 : threeCycle ⟨m - 1, by omega⟩ ⟨m, by omega⟩ ⟨m + 1, hmk⟩ p0 = p0 :=
            threeCycle_apply_other (Fin.ne_of_val_ne (by dsimp [p0]; omega))
              (Fin.ne_of_val_ne (by dsimp [p0]; omega))
              (Fin.ne_of_val_ne (by dsimp [p0]; omega))
          have hw1 : threeCycle ⟨m - 1, by omega⟩ ⟨m, by omega⟩ ⟨m + 1, hmk⟩ p1 = p1 :=
            threeCycle_apply_other (Fin.ne_of_val_ne (by dsimp [p1]; omega))
              (Fin.ne_of_val_ne (by dsimp [p1]; omega))
              (Fin.ne_of_val_ne (by dsimp [p1]; omega))
          have hwm : threeCycle (⟨m - 1, by omega⟩ : Fin k) ⟨m, by omega⟩ ⟨m + 1, hmk⟩
              ⟨m, by omega⟩ = ⟨m + 1, hmk⟩ :=
            threeCycle_apply_snd (Fin.ne_of_val_ne (by dsimp; omega))
              (Fin.ne_of_val_ne (by dsimp; omega))
          rw [hw0, hw1, hwm]
        rw [← hstep]
        exact G.mul_mem (G.mul_mem hwG hprev) (G.inv_mem hwG)
  have hA_le_G : alternatingGroup (Fin k) ≤ G := by
    refine alternatingGroup_le_of_star_threeCycles (by omega) ?_
    intro x hx0 hx1
    have hx := x.2
    have hx0' : x.1 ≠ 0 := fun h => hx0 (Fin.ext h)
    have hx1' : x.1 ≠ 1 := fun h => hx1 (Fin.ext h)
    by_cases hx2 : x.1 = 2
    · exact (Fin.ext hx2 : x = p2) ▸ hc2G
    · exact hc_ge3 x.1 (by omega) hx
  exact ⟨a, b, ha, hb, hba, le_antisymm hG_le_A hA_le_G⟩

end RubikCubicMaps
