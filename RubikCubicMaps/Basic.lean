/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RubikCubicMaps.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Basic Properties of Oriented Cubic Maps, Euler Inequality, and Group Helpers -/

@[expose] public section

namespace RubikCubicMaps

open Classical

/-! ## Permutation Orbits, Transposition Splitting/Merging, and Sign Parity -/

/-- Number of orbits of a permutation `p` on a finite type `α`. -/
noncomputable def numOrbits {α : Type*} [Fintype α] (p : Equiv.Perm α) : ℕ :=
  Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers p) α))

lemma orbitRel_zpowers_iff {α : Type*} (p : Equiv.Perm α) (x y : α) :
    MulAction.orbitRel (Subgroup.zpowers p) α x y ↔ p.SameCycle x y := by
  constructor
  · rintro ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩
    exact ⟨-k, by
      have hk' : (p ^ k) y = x := hk
      calc (p ^ (-k)) x = (p ^ (-k)) ((p ^ k) y) := by rw [hk']
        _ = (p ^ (-k) * p ^ k) y := rfl
        _ = y := by rw [← zpow_add, neg_add_cancel, zpow_zero]; rfl⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨p ^ (-k), ⟨-k, rfl⟩⟩, by
      change (p ^ (-k)) y = x
      rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl⟩

lemma sameCycle_exists_nat_pow {α : Type*} [Finite α] {p : Equiv.Perm α} {x y : α}
    (h : p.SameCycle x y) : ∃ n : ℕ, (p ^ n) x = y := by
  rcases h with ⟨k, rfl⟩
  have hfin : IsOfFinOrder p := isOfFinOrder_of_finite p
  set m := orderOf p
  have hm_pos : 0 < m := hfin.orderOf_pos
  have hpm : p ^ m = 1 := pow_orderOf_eq_one p
  have hmod0 : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (by positivity)
  refine ⟨(k % (m : ℤ)).toNat, ?_⟩
  have hpow : p ^ ((k % (m : ℤ)).toNat) = p ^ k := by
    have hdiv : (m : ℤ) * (k / (m : ℤ)) + k % (m : ℤ) = k := Int.mul_ediv_add_emod k m
    calc p ^ ((k % (m : ℤ)).toNat)
        = p ^ (k % (m : ℤ)) := by rw [← zpow_natCast, Int.toNat_of_nonneg hmod0]
      _ = (p ^ (m : ℤ)) ^ (k / (m : ℤ)) * p ^ (k % (m : ℤ)) := by
          have : p ^ (m : ℤ) = 1 := by exact_mod_cast hpm
          rw [this, one_zpow, one_mul]
      _ = p ^ ((m : ℤ) * (k / (m : ℤ)) + k % (m : ℤ)) := by rw [zpow_add, zpow_mul]
      _ = p ^ k := by rw [hdiv]
  rw [hpow]

lemma numOrbits_one {α : Type*} [Fintype α] : numOrbits (1 : Equiv.Perm α) = Fintype.card α := by
  unfold numOrbits
  rw [Nat.card_eq_fintype_card]
  refine Fintype.card_congr
    { toFun := Quotient.lift id (fun a b h => by
        have h' : MulAction.orbitRel (Subgroup.zpowers (1 : Equiv.Perm α)) α a b := h
        rw [orbitRel_zpowers_iff] at h'
        rcases h' with ⟨k, hk⟩; simpa using hk)
      invFun := Quotient.mk''
      left_inv := fun q => Quotient.inductionOn' q fun _ => rfl
      right_inv := fun _ => rfl }

private lemma pow_eq_of_avoid {α : Type*} (p q : Equiv.Perm α) (x : α) (n : ℕ)
    (hstep : ∀ m < n, q ((p ^ m) x) = p ((p ^ m) x)) :
    (q ^ n) x = (p ^ n) x := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hm : (q ^ m) x = (p ^ m) x := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    calc (q ^ (m + 1)) x = q ((q ^ m) x) := by rw [pow_succ', Equiv.Perm.mul_apply]
      _ = q ((p ^ m) x) := by rw [hm]
      _ = p ((p ^ m) x) := hstep m (Nat.lt_succ_self m)
      _ = (p ^ (m + 1)) x := by rw [pow_succ', Equiv.Perm.mul_apply]

lemma sameCycle_mul_swap_merge_iff {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hnd : ¬ p.SameCycle a b) (x y : α) :
    (p * Equiv.swap a b).SameCycle x y ↔
      p.SameCycle x y ∨
        ((p.SameCycle x a ∨ p.SameCycle x b) ∧ (p.SameCycle y a ∨ p.SameCycle y b)) := by
  set q : Equiv.Perm α := p * Equiv.swap a b
  have hstep_other : ∀ z, z ≠ a → z ≠ b → q z = p z := by
    intro z hza hzb; simp [q, Equiv.swap_apply_of_ne_of_ne hza hzb]
  have hqa : q a = p b := by simp [q]
  have hqb : q b = p a := by simp [q]
  have hwalk_a : ∀ z, p.SameCycle a z → q.SameCycle z a := by
    intro z hsc
    have hnat : ∃ n : ℕ, (p ^ n) z = a := sameCycle_exists_nat_pow hsc.symm
    let n := Nat.find hnat
    have hn : (p ^ n) z = a := Nat.find_spec hnat
    have hpow : (q ^ n) z = (p ^ n) z := by
      refine pow_eq_of_avoid p q z n fun m hm => hstep_other _ ?_ ?_
      · exact Nat.find_min hnat hm
      · intro heq; exact hnd (hsc.trans ⟨(m : ℤ), by simpa using heq⟩)
    exact ⟨(n : ℤ), by simpa [hn] using hpow⟩
  have hwalk_b : ∀ z, p.SameCycle b z → q.SameCycle z b := by
    intro z hsc
    have hnat : ∃ n : ℕ, (p ^ n) z = b := sameCycle_exists_nat_pow hsc.symm
    let n := Nat.find hnat
    have hn : (p ^ n) z = b := Nat.find_spec hnat
    have hpow : (q ^ n) z = (p ^ n) z := by
      refine pow_eq_of_avoid p q z n fun m hm => hstep_other _ ?_ ?_
      · intro heq; exact hnd (hsc.trans ⟨(m : ℤ), by simpa using heq⟩).symm
      · exact Nat.find_min hnat hm
    exact ⟨(n : ℤ), by simpa [hn] using hpow⟩
  have hqab : q.SameCycle a b := by
    have h1 : q.SameCycle a (p b) := ⟨1, by simpa using hqa⟩
    have h2 : q.SameCycle (p b) b := hwalk_b (p b) ⟨1, by simp⟩
    exact h1.trans h2
  constructor
  · rintro ⟨k, rfl⟩
    let R : α → α → Prop := fun u v =>
      p.SameCycle u v ∨
        ((p.SameCycle u a ∨ p.SameCycle u b) ∧ (p.SameCycle v a ∨ p.SameCycle v b))
    have hR_refl : ∀ u, R u u := fun u => Or.inl (Equiv.Perm.SameCycle.refl p u)
    have hR_trans : ∀ u v w, R u v → R v w → R u w := by
      intro u v w huv hvw
      rcases huv with h1 | ⟨hu, hv1⟩
      · rcases hvw with h2 | ⟨hv2, hw⟩
        · exact Or.inl (h1.trans h2)
        · exact Or.inr ⟨hv2.imp (h1.trans ·) (h1.trans ·), hw⟩
      · rcases hvw with h2 | ⟨_, hw⟩
        · exact Or.inr ⟨hu, hv1.imp (fun h => h2.symm.trans h) (fun h => h2.symm.trans h)⟩
        · exact Or.inr ⟨hu, hw⟩
    have hR_step : ∀ u, R u (q u) := by
      intro u
      by_cases hua : u = a
      · rw [hua]
        exact Or.inr ⟨Or.inl (Equiv.Perm.SameCycle.refl p a),
          Or.inr (by rw [hqa]; exact ⟨-1, by simp⟩)⟩
      · by_cases hub : u = b
        · rw [hub]
          exact Or.inr ⟨Or.inr (Equiv.Perm.SameCycle.refl p b),
            Or.inl (by rw [hqb]; exact ⟨-1, by simp⟩)⟩
        · exact Or.inl ⟨1, by simpa using (hstep_other u hua hub).symm⟩
    have hR_symm : ∀ u v, R u v → R v u := by
      intro u v h
      rcases h with h1 | ⟨hu, hv⟩
      · exact Or.inl h1.symm
      · exact Or.inr ⟨hv, hu⟩
    change R x ((q ^ k) x)
    induction k using Int.induction_on with
    | zero => exact hR_refl x
    | succ n ih =>
      have : (q ^ ((n : ℤ) + 1)) x = q ((q ^ (n : ℤ)) x) := by
        rw [add_comm, zpow_add, zpow_one]; rfl
      rw [this]
      exact hR_trans _ _ _ ih (hR_step _)
    | pred n ih =>
      have hstepq : q ((q ^ (-(n : ℤ) - 1)) x) = (q ^ (-(n : ℤ))) x := by
        calc q ((q ^ (-(n : ℤ) - 1)) x)
            = (q ^ (1 : ℤ) * q ^ (-(n : ℤ) - 1)) x := by simp
          _ = (q ^ (1 + (-(n : ℤ) - 1))) x := by rw [zpow_add]
          _ = (q ^ (-(n : ℤ))) x := by ring_nf
      exact hR_trans _ _ _ ih (hR_symm _ _ (hstepq ▸ hR_step ((q ^ (-(n : ℤ) - 1)) x)))
  · rintro (hsc | ⟨hx, hy⟩)
    · by_cases hxa : p.SameCycle x a
      · exact (hwalk_a x hxa.symm).trans (hwalk_a y (hsc.symm.trans hxa).symm).symm
      · by_cases hxb : p.SameCycle x b
        · exact (hwalk_b x hxb.symm).trans (hwalk_b y (hsc.symm.trans hxb).symm).symm
        · rcases sameCycle_exists_nat_pow hsc with ⟨n, rfl⟩
          have hpow : (q ^ n) x = (p ^ n) x := by
            refine pow_eq_of_avoid p q x n fun m _ => hstep_other _ ?_ ?_
            · intro heq; exact hxa ⟨(m : ℤ), by simpa using heq⟩
            · intro heq; exact hxb ⟨(m : ℤ), by simpa using heq⟩
          exact ⟨(n : ℤ), by simpa using hpow⟩
    · have hqx : q.SameCycle x a := by
        rcases hx with hxa | hxb
        · exact hwalk_a x hxa.symm
        · exact (hwalk_b x hxb.symm).trans hqab.symm
      have hqy : q.SameCycle y a := by
        rcases hy with hya | hyb
        · exact hwalk_a y hya.symm
        · exact (hwalk_b y hyb.symm).trans hqab.symm
      exact hqx.trans hqy.symm

lemma numOrbits_mul_swap_merge {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hnd : ¬ p.SameCycle a b) :
    numOrbits (p * Equiv.swap a b) + 1 = numOrbits p := by
  set q : Equiv.Perm α := p * Equiv.swap a b
  have hiff := sameCycle_mul_swap_merge_iff p hnd
  let Qp := Quotient (MulAction.orbitRel (Subgroup.zpowers p) α)
  let Qq := Quotient (MulAction.orbitRel (Subgroup.zpowers q) α)
  let : Fintype Qp := Fintype.ofFinite _
  let : Fintype Qq := Fintype.ofFinite _
  let cb : Qp := Quotient.mk'' b
  let ca : Qp := Quotient.mk'' a
  have hcab : ca ≠ cb := by
    intro h; exact hnd ((orbitRel_zpowers_iff p a b).mp (Quotient.exact h))
  let toSub : Qq → {c : Qp // c ≠ cb} :=
    Quotient.lift (fun x =>
      if h : (Quotient.mk'' x : Qp) = cb then ⟨ca, hcab⟩ else ⟨Quotient.mk'' x, h⟩) (by
        intro x y hxy
        have hxy' : q.SameCycle x y := (orbitRel_zpowers_iff q x y).mp hxy
        rw [hiff] at hxy'
        ext
        by_cases hx : (Quotient.mk'' x : Qp) = cb <;> by_cases hy : (Quotient.mk'' y : Qp) = cb
        · simp [hx, hy]
        · simp only [hx, hy, ↓reduceDIte]
          have hxb : p.SameCycle x b := (orbitRel_zpowers_iff p x b).mp (Quotient.exact hx)
          rcases hxy' with hxy' | ⟨_, hya | hyb⟩
          · exfalso; exact hy (Quotient.sound ((orbitRel_zpowers_iff p y b).mpr (hxy'.symm.trans hxb)))
          · exact (Quotient.sound ((orbitRel_zpowers_iff p y a).mpr hya)).symm
          · exfalso; exact hy (Quotient.sound ((orbitRel_zpowers_iff p y b).mpr hyb))
        · simp only [hx, hy, ↓reduceDIte]
          have hyb : p.SameCycle y b := (orbitRel_zpowers_iff p y b).mp (Quotient.exact hy)
          rcases hxy' with hxy' | ⟨hxa | hxb, _⟩
          · exfalso; exact hx (Quotient.sound ((orbitRel_zpowers_iff p x b).mpr (hxy'.trans hyb)))
          · exact Quotient.sound ((orbitRel_zpowers_iff p x a).mpr hxa)
          · exfalso; exact hx (Quotient.sound ((orbitRel_zpowers_iff p x b).mpr hxb))
        · simp only [hx, hy, ↓reduceDIte]
          rcases hxy' with hxy' | ⟨hxa | hxb, hya | hyb⟩
          · exact Quotient.sound ((orbitRel_zpowers_iff p x y).mpr hxy')
          · exact Quotient.sound ((orbitRel_zpowers_iff p x y).mpr (hxa.trans hya.symm))
          · exfalso; exact hy (Quotient.sound ((orbitRel_zpowers_iff p y b).mpr hyb))
          · exfalso; exact hx (Quotient.sound ((orbitRel_zpowers_iff p x b).mpr hxb))
          · exfalso; exact hx (Quotient.sound ((orbitRel_zpowers_iff p x b).mpr hxb)))
  let fromSub : {c : Qp // c ≠ cb} → Qq := fun c =>
    Quotient.liftOn' c.1 (fun x => (Quotient.mk'' x : Qq)) (fun x y hxy =>
      Quotient.sound ((orbitRel_zpowers_iff q x y).mpr
        ((hiff x y).mpr (Or.inl ((orbitRel_zpowers_iff p x y).mp hxy)))))
  have hbij : Qq ≃ {c : Qp // c ≠ cb} :=
    { toFun := toSub
      invFun := fromSub
      left_inv := fun z => Quotient.inductionOn' z fun x => by
        by_cases hx : (Quotient.mk'' x : Qp) = cb
        · have hxb : p.SameCycle x b := (orbitRel_zpowers_iff p x b).mp (Quotient.exact hx)
          change fromSub (if h : (Quotient.mk'' x : Qp) = cb then ⟨ca, hcab⟩
            else ⟨Quotient.mk'' x, h⟩) = Quotient.mk'' x
          simp only [hx, ↓reduceDIte]
          exact Quotient.sound ((orbitRel_zpowers_iff q a x).mpr
            ((hiff a x).mpr (Or.inr ⟨Or.inl (Equiv.Perm.SameCycle.refl p a), Or.inr hxb⟩)))
        · change fromSub (if h : (Quotient.mk'' x : Qp) = cb then ⟨ca, hcab⟩
            else ⟨Quotient.mk'' x, h⟩) = Quotient.mk'' x
          simp only [hx, ↓reduceDIte]
          rfl
      right_inv := fun ⟨c, hc⟩ => by
        refine Quotient.inductionOn' c (fun x hx => ?_) hc
        apply Subtype.ext
        simp only [toSub, fromSub, Quotient.liftOn'_mk'', Quotient.lift_mk, hx, ↓reduceDIte] }
  unfold numOrbits
  have hcard : Nat.card Qq = Nat.card {c : Qp // c ≠ cb} := Nat.card_congr hbij
  have hsub : Nat.card {c : Qp // c ≠ cb} + 1 = Nat.card Qp := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    have h1 : Fintype.card {c : Qp // c = cb} = 1 := Fintype.card_unique
    have hpos : 0 < Fintype.card Qp := Fintype.card_pos_iff.mpr ⟨cb⟩
    omega
  change Nat.card Qq + 1 = Nat.card Qp
  omega

lemma numOrbits_mul_swap_split {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hab : a ≠ b) (hsc : p.SameCycle a b) :
    numOrbits (p * Equiv.swap a b) = numOrbits p + 1 := by
  set q : Equiv.Perm α := p * Equiv.swap a b
  have hqp : q * Equiv.swap a b = p := by
    simp [q, mul_assoc]
  have hnot : ¬ q.SameCycle a b := by
    have hnat : ∃ n : ℕ, (p ^ n) (p b) = a := by
      have h1 : p.SameCycle (p b) b := ⟨-1, by simp⟩
      exact sameCycle_exists_nat_pow (h1.trans hsc.symm)
    let n := Nat.find hnat
    have hn : (p ^ n) (p b) = a := Nat.find_spec hnat
    have hnob : ∀ m < n, (p ^ m) (p b) ≠ b := by
      intro m hm heq
      have hper : (p ^ (m + 1)) b = b := by
        simpa [pow_succ, Equiv.Perm.mul_apply] using heq
      have hper_pb : (p ^ (m + 1)) (p b) = p b := by
        calc (p ^ (m + 1)) (p b) = (p ^ (m + 1) * p) b := rfl
          _ = (p * p ^ (m + 1)) b := by rw [← pow_succ, ← pow_succ']
          _ = p ((p ^ (m + 1)) b) := rfl
          _ = p b := by rw [hper]
      have hmod : ∀ r : ℕ, (p ^ (r % (m + 1))) (p b) = (p ^ r) (p b) := by
        intro r
        have hdiv := Nat.div_add_mod r (m + 1)
        have hfix : ∀ t : ℕ, (p ^ ((m + 1) * t)) (p b) = p b := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
            rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper_pb, ih]
        conv_rhs => rw [← hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, hfix]
      have hlt : n % (m + 1) < n := lt_of_lt_of_le (Nat.mod_lt n (Nat.succ_pos m)) (Nat.succ_le_of_lt hm)
      have heqa : (p ^ (n % (m + 1))) (p b) = a := by rw [hmod n, hn]
      exact Nat.find_min hnat hlt heqa
    have hqpow : ∀ m ≤ n, (q ^ (m + 1)) a = (p ^ m) (p b) := by
      intro m hm
      induction m with
      | zero => simp [q]
      | succ m ih =>
        have hm' : m < n := Nat.lt_of_succ_le hm
        have hne_a : (p ^ m) (p b) ≠ a := Nat.find_min hnat hm'
        have hne_b : (p ^ m) (p b) ≠ b := hnob m hm'
        calc (q ^ (m + 2)) a = q ((q ^ (m + 1)) a) := by rw [pow_succ', Equiv.Perm.mul_apply]
          _ = q ((p ^ m) (p b)) := by rw [ih (Nat.le_of_lt hm')]
          _ = p ((p ^ m) (p b)) := by simp [q, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
          _ = (p ^ (m + 1)) (p b) := by rw [pow_succ', Equiv.Perm.mul_apply]
    have hcycle : (q ^ (n + 1)) a = a := by rw [hqpow n le_rfl, hn]
    intro hqab
    rcases sameCycle_exists_nat_pow hqab with ⟨r, hr⟩
    have hmodq : (q ^ (r % (n + 1))) a = (q ^ r) a := by
      have hdiv := Nat.div_add_mod r (n + 1)
      have hfix : ∀ t : ℕ, (q ^ ((n + 1) * t)) a = a := by
        intro t
        induction t with
        | zero => simp
        | succ t ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hcycle, ih]
      conv_rhs => rw [← hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, hfix]
    rw [hr] at hmodq
    have hrem_lt : r % (n + 1) < n + 1 := Nat.mod_lt r (Nat.succ_pos n)
    cases hrem : r % (n + 1) with
    | zero =>
      rw [hrem] at hmodq
      exact hab (by simpa using hmodq)
    | succ m =>
      rw [hrem] at hmodq hrem_lt
      have hm : m < n := Nat.lt_of_succ_lt_succ hrem_lt
      rw [hqpow m (Nat.le_of_lt hm)] at hmodq
      exact hnob m hm hmodq
  have := numOrbits_mul_swap_merge q hnot
  rw [hqp] at this
  omega

lemma numOrbits_le_card {α : Type*} [Fintype α] (p : Equiv.Perm α) :
    numOrbits p ≤ Fintype.card α := by
  unfold numOrbits
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective Quotient.mk'' Quotient.exists_rep

lemma numOrbits_mul_swap_le {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hab : a ≠ b) :
    numOrbits (p * Equiv.swap a b) ≤ numOrbits p + 1 := by
  by_cases h : p.SameCycle a b
  · rw [numOrbits_mul_swap_split p hab h]
  · have := numOrbits_mul_swap_merge p h
    omega

lemma sign_eq_neg_one_pow_sub_numOrbits {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) :
    Equiv.Perm.sign p = (-1 : ℤˣ) ^ (Fintype.card α - numOrbits p) := by
  induction p using Equiv.Perm.swap_induction_on' with
  | one =>
    rw [map_one, numOrbits_one, Nat.sub_self, pow_zero]
  | mul_swap f a b hab ih =>
    rw [map_mul, Equiv.Perm.sign_swap hab, ih]
    have hle1 : numOrbits f ≤ Fintype.card α := numOrbits_le_card f
    have hle2 : numOrbits (f * Equiv.swap a b) ≤ Fintype.card α := numOrbits_le_card _
    by_cases hsc : f.SameCycle a b
    · have hsp := numOrbits_mul_swap_split f hab hsc
      have hsub : Fintype.card α - numOrbits f =
          (Fintype.card α - numOrbits (f * Equiv.swap a b)) + 1 := by omega
      rw [hsub, pow_succ, mul_assoc]
      simp
    · have hmg := numOrbits_mul_swap_merge f hsc
      have hsub : Fintype.card α - numOrbits (f * Equiv.swap a b) =
          (Fintype.card α - numOrbits f) + 1 := by omega
      rw [hsub, pow_succ]

/-! ## Basic OrientedCubicMap Combinatorics and Euler's Inequality -/

namespace OrientedCubicMap

variable {D : Type} [Fintype D] [DecidableEq D] (M : OrientedCubicMap D)

lemma rot_eq : M.rot = M.faceNext * M.rev := rfl

lemma rev_inv_eq : M.rev⁻¹ = M.rev := inv_eq_of_mul_eq_one_right M.rev_sq

lemma rev_symm_eq : M.rev.symm = M.rev := M.rev_inv_eq

lemma rev_apply_rev (d : D) : M.rev (M.rev d) = d := by
  have := congrArg (fun p : Equiv.Perm D => p d) M.rev_sq
  simpa using this

lemma faceNext_eq_rot_mul_rev : M.faceNext = M.rot * M.rev := by
  rw [rot_eq, mul_assoc, M.rev_sq, mul_one]

lemma rot_apply_rot_apply_rot (d : D) : M.rot (M.rot (M.rot d)) = d := by
  have h : M.rot ^ 3 = 1 := M.rot_cube
  have h' := congrArg (fun p : Equiv.Perm D => p d) h
  simpa only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h'

lemma rot_symm_eq_sq (d : D) : M.rot.symm d = M.rot (M.rot d) := by
  apply M.rot.injective
  rw [Equiv.apply_symm_apply, M.rot_apply_rot_apply_rot]

lemma rot_sq_ne (d : D) : M.rot (M.rot d) ≠ d := by
  intro h
  have := congrArg M.rot h
  rw [M.rot_apply_rot_apply_rot] at this
  exact M.rot_ne d this.symm

lemma rot_ne_rot_sq (d : D) : M.rot d ≠ M.rot (M.rot d) := by
  intro h
  exact M.rot_ne d (M.rot.injective h).symm

lemma vertexOf_rot (d : D) : M.vertexOf (M.rot d) = M.vertexOf d :=
  Quotient.sound ⟨⟨M.rot, Subgroup.mem_zpowers _⟩, rfl⟩

lemma vertexOf_rot_symm (d : D) : M.vertexOf (M.rot.symm d) = M.vertexOf d := by
  rw [← M.vertexOf_rot (M.rot.symm d), Equiv.apply_symm_apply]

lemma edgeOf_rev (d : D) : M.edgeOf (M.rev d) = M.edgeOf d :=
  Quotient.sound ⟨⟨M.rev, Subgroup.mem_zpowers _⟩, rfl⟩

lemma faceOf_faceNext' (d : D) : M.faceOf (M.faceNext d) = M.faceOf d :=
  Quotient.sound ⟨⟨M.faceNext, Subgroup.mem_zpowers _⟩, rfl⟩

lemma faceOf_faceNext_symm' (d : D) : M.faceOf (M.faceNext.symm d) = M.faceOf d := by
  rw [← M.faceOf_faceNext' (M.faceNext.symm d), Equiv.apply_symm_apply]

lemma faceOf_zpow_faceNext (k : ℤ) (d : D) : M.faceOf ((M.faceNext ^ k) d) = M.faceOf d :=
  Quotient.sound ⟨⟨M.faceNext ^ k, ⟨k, rfl⟩⟩, rfl⟩

private lemma turnCorner_comm_rot_aux (F : M.Face) (d : D) :
    M.turnCorner F (M.rot d) = M.rot (M.turnCorner F d) := by
  have hfr : ∀ x : D, M.faceOf (M.rot x) ≠ M.faceOf x := fun x h => by
    rcases Quotient.exact h with ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩
    exact M.rot_ne x (M.distinct_vertex_face x (M.rot x) ⟨⟨1, by omega⟩, by simp [rot]⟩ ⟨k, hk⟩).symm
  have hfr_rs : ∀ x : D, M.faceOf (M.rot x) ≠ M.faceOf (M.rot.symm x) := fun x h =>
    hfr (M.rot x) (by rw [← M.rot_symm_eq_sq x]; exact h.symm)
  change M.turnCornerFn F (M.rot d) = M.rot (M.turnCornerFn F d)
  unfold turnCornerFn
  by_cases h0 : M.faceOf d = F
  · have ha : M.faceOf (M.rot d) ≠ F := by rw [← h0]; exact hfr d
    simp only [h0, ha, Equiv.symm_apply_apply, ↓reduceIte]
  · by_cases h1 : M.faceOf (M.rot.symm d) = F
    · have ha : M.faceOf (M.rot d) ≠ F := by rw [← h1]; exact hfr_rs d
      have hb : M.faceOf (M.rot.symm (M.rot d)) ≠ F := by rw [Equiv.symm_apply_apply]; exact h0
      simp only [h0, h1, ha, hb, ← M.rot_symm_eq_sq, ↓reduceIte]
    · by_cases h2 : M.faceOf (M.rot d) = F
      · simp only [h0, h1, h2, ↓reduceIte, Equiv.apply_symm_apply]
      · have hb : M.faceOf (M.rot.symm (M.rot d)) ≠ F := by rw [Equiv.symm_apply_apply]; exact h0
        have hc : M.faceOf (M.rot (M.rot d)) ≠ F := by rw [← M.rot_symm_eq_sq]; exact h1
        simp only [h0, h1, h2, hb, hc, ↓reduceIte]

private lemma turnSide_comm_rev_aux (F : M.Face) (d : D) :
    M.turnSide F (M.rev d) = M.rev (M.turnSide F d) := by
  have hfrev : ∀ x : D, M.faceOf (M.rev x) ≠ M.faceOf x := fun x h => by
    rcases Quotient.exact h with ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩
    exact M.distinct_edge_face x k hk
  change M.turnSideFn F (M.rev d) = M.rev (M.turnSideFn F d)
  unfold turnSideFn
  by_cases h0 : M.faceOf d = F
  · have h1 : M.faceOf (M.rev d) ≠ F := by rw [← h0]; exact hfrev d
    simp only [h0, h1, M.rev_apply_rev, ↓reduceIte]
  · by_cases h1 : M.faceOf (M.rev d) = F
    · simp only [h0, h1, ↓reduceIte, M.rev_apply_rev]
    · have h2 : M.faceOf (M.rev (M.rev d)) ≠ F := by rw [M.rev_apply_rev]; exact h0
      simp only [h0, h1, h2, ↓reduceIte]

theorem rubikGroup_comm (g : Equiv.Perm D × Equiv.Perm D) (hg : g ∈ M.rubikGroup) :
    (∀ d, g.1 (M.rot d) = M.rot (g.1 d)) ∧ (∀ d, g.2 (M.rev d) = M.rev (g.2 d)) := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨F, rfl⟩
    exact ⟨M.turnCorner_comm_rot_aux F, M.turnSide_comm_rev_aux F⟩
  | one => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | mul x y _ _ hx hy =>
    exact ⟨fun d => by simp [hx.1, hy.1], fun d => by simp [hx.2, hy.2]⟩
  | inv x _ hx =>
    refine ⟨fun d => ?_, fun d => ?_⟩
    · apply x.1.injective
      simpa using (hx.1 (x.1⁻¹ d)).symm
    · apply x.2.injective
      simpa using (hx.2 (x.2⁻¹ d)).symm

omit [Fintype D] [DecidableEq D] in
theorem comm_zpowers {a p : Equiv.Perm D} (h : ∀ d, p (a d) = a (p d)) :
    ∀ g ∈ Subgroup.zpowers a, ∀ d, p (g d) = g (p d) := by
  rintro _ ⟨k, rfl⟩ d
  have hp : p * a = a * p := Equiv.Perm.ext h
  have hz : p * a ^ k = a ^ k * p := Commute.zpow_right hp k
  exact congrArg (fun q : Equiv.Perm D => q d) hz

lemma vertexOf_eq_iff (d₁ d₂ : D) :
    M.vertexOf d₁ = M.vertexOf d₂ ↔ d₂ = d₁ ∨ d₂ = M.rot d₁ ∨ d₂ = M.rot (M.rot d₁) := by
  constructor
  · intro h
    rcases Quotient.exact h with ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩
    have hkeq : (M.rot ^ k) d₂ = d₁ := hk
    have hpow : M.rot ^ k = M.rot ^ (k % 3).toNat := by
      have hdiv : 3 * (k / 3) + k % 3 = k := Int.mul_ediv_add_emod k 3
      have hmod0 : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
      calc M.rot ^ k = M.rot ^ (3 * (k / 3) + k % 3) := by rw [hdiv]
        _ = (M.rot ^ (3 : ℤ)) ^ (k / 3) * M.rot ^ (k % 3) := by rw [zpow_add, zpow_mul]
        _ = M.rot ^ (k % 3) := by
          have : M.rot ^ (3 : ℤ) = 1 := by exact_mod_cast M.rot_cube
          rw [this, one_zpow, one_mul]
        _ = M.rot ^ (k % 3).toNat := by rw [← zpow_natCast, Int.toNat_of_nonneg hmod0]
    have hlt : (k % 3).toNat < 3 := by
      have := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 3)
      omega
    rw [hpow] at hkeq
    interval_cases m : (k % 3).toNat
    · left; simpa using hkeq
    · right; right
      have : M.rot d₂ = d₁ := by simpa using hkeq
      rw [← this, M.rot_apply_rot_apply_rot]
    · right; left
      have : M.rot (M.rot d₂) = d₁ := by simpa [pow_succ, pow_zero] using hkeq
      rw [← this, M.rot_apply_rot_apply_rot]
  · rintro (rfl | rfl | rfl)
    · rfl
    · exact (M.vertexOf_rot d₁).symm
    · rw [M.vertexOf_rot, M.vertexOf_rot]

lemma edgeOf_eq_iff (d₁ d₂ : D) :
    M.edgeOf d₁ = M.edgeOf d₂ ↔ d₂ = d₁ ∨ d₂ = M.rev d₁ := by
  constructor
  · intro h
    rcases Quotient.exact h with ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩
    have hkeq : (M.rev ^ k) d₂ = d₁ := hk
    have hsq : M.rev ^ (2 : ℕ) = 1 := by simpa [pow_two] using M.rev_sq
    have hpow : M.rev ^ k = M.rev ^ (k % 2).toNat := by
      have hdiv : 2 * (k / 2) + k % 2 = k := Int.mul_ediv_add_emod k 2
      have hmod0 : 0 ≤ k % 2 := Int.emod_nonneg k (by norm_num)
      calc M.rev ^ k = M.rev ^ (2 * (k / 2) + k % 2) := by rw [hdiv]
        _ = (M.rev ^ (2 : ℤ)) ^ (k / 2) * M.rev ^ (k % 2) := by rw [zpow_add, zpow_mul]
        _ = M.rev ^ (k % 2) := by
          have : M.rev ^ (2 : ℤ) = 1 := by exact_mod_cast hsq
          rw [this, one_zpow, one_mul]
        _ = M.rev ^ (k % 2).toNat := by rw [← zpow_natCast, Int.toNat_of_nonneg hmod0]
    have hlt : (k % 2).toNat < 2 := by
      have := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 2)
      omega
    rw [hpow] at hkeq
    interval_cases m : (k % 2).toNat
    · left; simpa using hkeq
    · right
      have : M.rev d₂ = d₁ := by simpa using hkeq
      rw [← this, M.rev_apply_rev]
  · rintro (rfl | rfl)
    · rfl
    · exact (M.edgeOf_rev d₁).symm

lemma faceOf_eq_iff (d₁ d₂ : D) :
    M.faceOf d₁ = M.faceOf d₂ ↔ ∃ k : ℤ, (M.faceNext ^ k) d₁ = d₂ := by
  constructor
  · intro h
    rcases Quotient.exact h with ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩
    refine ⟨-k, ?_⟩
    have hk' : (M.faceNext ^ k) d₂ = d₁ := hk
    calc (M.faceNext ^ (-k)) d₁ = (M.faceNext ^ (-k)) ((M.faceNext ^ k) d₂) := by rw [hk']
      _ = (M.faceNext ^ (-k) * M.faceNext ^ k) d₂ := rfl
      _ = d₂ := by rw [← zpow_add, neg_add_cancel, zpow_zero]; rfl
  · rintro ⟨k, rfl⟩
    exact (M.faceOf_zpow_faceNext k d₁).symm

lemma distinct_vertex_face' {d₁ d₂ : D} (hv : M.vertexOf d₁ = M.vertexOf d₂)
    (hf : M.faceOf d₁ = M.faceOf d₂) : d₁ = d₂ := by
  rw [M.vertexOf_eq_iff] at hv
  rw [M.faceOf_eq_iff] at hf
  apply M.distinct_vertex_face d₁ d₂ _ hf
  rcases hv with rfl | rfl | rfl
  · exact ⟨⟨0, by omega⟩, by simp⟩
  · exact ⟨⟨1, by omega⟩, by simp [rot]⟩
  · exact ⟨⟨2, by omega⟩, by simp [rot, pow_succ, pow_zero]⟩

lemma distinct_edge_face' (d : D) : M.faceOf (M.rev d) ≠ M.faceOf d := by
  intro h
  rw [M.faceOf_eq_iff] at h
  rcases h with ⟨k, hk⟩
  exact M.distinct_edge_face d (-k) (by
    calc (M.faceNext ^ (-k)) d = (M.faceNext ^ (-k)) ((M.faceNext ^ k) (M.rev d)) := by rw [hk]
      _ = (M.faceNext ^ (-k) * M.faceNext ^ k) (M.rev d) := rfl
      _ = M.rev d := by rw [← zpow_add, neg_add_cancel, zpow_zero]; rfl)

lemma vertexOf_rev_ne (d : D) : M.vertexOf (M.rev d) ≠ M.vertexOf d := by
  intro h
  rw [M.vertexOf_eq_iff] at h
  rcases h with h0 | h1 | h2
  · exact M.rev_ne d h0.symm
  · have hfn : M.faceNext d = d := by
      calc M.faceNext d = (M.rot * M.rev) d := by rw [M.faceNext_eq_rot_mul_rev]
        _ = M.rot (M.rev d) := rfl
        _ = d := h1.symm
    exact M.faceNext_ne d hfn
  · have hrot : M.rot d = M.rev d := by
      calc M.rot d = M.rot (M.rot (M.rot (M.rev d))) := by rw [← h2]
        _ = M.rev d := M.rot_apply_rot_apply_rot (M.rev d)
    have hfn : M.faceNext (M.rev d) = M.rev d := by
      calc M.faceNext (M.rev d) = (M.rot * M.rev) (M.rev d) := by rw [M.faceNext_eq_rot_mul_rev]
        _ = M.rot (M.rev (M.rev d)) := rfl
        _ = M.rot d := by rw [M.rev_apply_rev]
        _ = M.rev d := hrot
    exact M.faceNext_ne (M.rev d) hfn

lemma vertexOf_faceNext_eq_vertexOf_rev (d : D) :
    M.vertexOf (M.faceNext d) = M.vertexOf (M.rev d) := by
  have : M.faceNext d = M.rot (M.rev d) := by
    rw [M.faceNext_eq_rot_mul_rev]; rfl
  rw [this, M.vertexOf_rot]

lemma card_vertex_fiber (v : M.Vertex) :
    (Finset.univ.filter fun d : D => M.vertexOf d = v).card = 3 := by
  refine Quotient.inductionOn v fun d₀ => ?_
  change (Finset.univ.filter fun d : D => M.vertexOf d = M.vertexOf d₀).card = 3
  have hset : (Finset.univ.filter fun d : D => M.vertexOf d = M.vertexOf d₀) =
      {d₀, M.rot d₀, M.rot (M.rot d₀)} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [eq_comm, M.vertexOf_eq_iff]
  rw [hset]
  have h1 : d₀ ≠ M.rot d₀ := (M.rot_ne d₀).symm
  have h2 : d₀ ≠ M.rot (M.rot d₀) := (M.rot_sq_ne d₀).symm
  have h3 : M.rot d₀ ≠ M.rot (M.rot d₀) := M.rot_ne_rot_sq d₀
  rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
    Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]

lemma card_edge_fiber (e : M.Edge) :
    (Finset.univ.filter fun d : D => M.edgeOf d = e).card = 2 := by
  refine Quotient.inductionOn e fun d₀ => ?_
  change (Finset.univ.filter fun d : D => M.edgeOf d = M.edgeOf d₀).card = 2
  have hset : (Finset.univ.filter fun d : D => M.edgeOf d = M.edgeOf d₀) = {d₀, M.rev d₀} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [eq_comm, M.edgeOf_eq_iff]
  rw [hset]
  rw [Finset.card_insert_of_notMem (by simp [(M.rev_ne d₀).symm]), Finset.card_singleton]

lemma card_darts_eq_three_mul_vertex : Nat.card D = 3 * Nat.card M.Vertex := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h := Finset.card_eq_sum_card_fiberwise (f := M.vertexOf) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ] at h
  rw [h]
  simp only [M.card_vertex_fiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

lemma card_darts_eq_two_mul_edge : Nat.card D = 2 * Nat.card M.Edge := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h := Finset.card_eq_sum_card_fiberwise (f := M.edgeOf) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ] at h
  rw [h]
  simp only [M.card_edge_fiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

lemma three_mul_vertex_eq_two_mul_edge : 3 * Nat.card M.Vertex = 2 * Nat.card M.Edge := by
  rw [← M.card_darts_eq_three_mul_vertex, M.card_darts_eq_two_mul_edge]

lemma even_card_vertex : Even (Nat.card M.Vertex) := by
  have h := M.three_mul_vertex_eq_two_mul_edge
  refine ⟨Nat.card M.Edge - Nat.card M.Vertex, ?_⟩
  omega

lemma sum_faceLength : ∑ F : M.Face, M.faceLength F = Nat.card D := by
  rw [Nat.card_eq_fintype_card]
  have h := Finset.card_eq_sum_card_fiberwise (f := M.faceOf) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  simpa [faceLength] using h.symm

lemma two_le_faceLength (F : M.Face) : 2 ≤ M.faceLength F := by
  refine Quotient.inductionOn F fun d₀ => ?_
  change 2 ≤ (Finset.univ.filter fun d : D => M.faceOf d = M.faceOf d₀).card
  have hsub : ({d₀, M.faceNext d₀} : Finset D) ⊆
      Finset.univ.filter fun d : D => M.faceOf d = M.faceOf d₀ := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hd with rfl | rfl
    · rfl
    · exact M.faceOf_faceNext' d₀
  have hcard : ({d₀, M.faceNext d₀} : Finset D).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [(M.faceNext_ne d₀).symm]), Finset.card_singleton]
  linarith [Finset.card_le_card hsub]

lemma nonempty_vertex : Nonempty M.Vertex := M.nonempty.map M.vertexOf
lemma nonempty_edge : Nonempty M.Edge := M.nonempty.map M.edgeOf
lemma nonempty_face : Nonempty M.Face := M.nonempty.map M.faceOf

lemma three_le_card_face : 3 ≤ Nat.card M.Face := by
  rcases M.nonempty with ⟨d₀⟩
  rw [Nat.card_eq_fintype_card]
  have h1 : M.faceOf d₀ ≠ M.faceOf (M.rot d₀) := by
    intro h; exact M.rot_ne d₀ (M.distinct_vertex_face' (M.vertexOf_rot d₀).symm h).symm
  have h2 : M.faceOf d₀ ≠ M.faceOf (M.rot (M.rot d₀)) := by
    intro h
    have hv : M.vertexOf d₀ = M.vertexOf (M.rot (M.rot d₀)) := by
      rw [M.vertexOf_rot, M.vertexOf_rot]
    exact M.rot_sq_ne d₀ (M.distinct_vertex_face' hv h).symm
  have h3 : M.faceOf (M.rot d₀) ≠ M.faceOf (M.rot (M.rot d₀)) := by
    intro h
    have hv : M.vertexOf (M.rot d₀) = M.vertexOf (M.rot (M.rot d₀)) := by
      rw [M.vertexOf_rot, M.vertexOf_rot, M.vertexOf_rot]
    exact M.rot_ne_rot_sq d₀ (M.distinct_vertex_face' hv h)
  have hcard : ({M.faceOf d₀, M.faceOf (M.rot d₀), M.faceOf (M.rot (M.rot d₀))} :
      Finset M.Face).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
      Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
  calc 3 = ({M.faceOf d₀, M.faceOf (M.rot d₀), M.faceOf (M.rot (M.rot d₀))} :
      Finset M.Face).card := hcard.symm
    _ ≤ (Finset.univ : Finset M.Face).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card M.Face := Finset.card_univ

lemma four_le_card_vertex_of_four_le_face (hf : 4 ≤ Nat.card M.Face) :
    4 ≤ Nat.card M.Vertex := by
  have hev := M.even_card_vertex
  have hpos : 0 < Nat.card M.Vertex := Nat.card_pos_iff.mpr ⟨M.nonempty_vertex, inferInstance⟩
  by_contra hlt
  have h2 : Nat.card M.Vertex = 2 := by
    rcases hev with ⟨m, hm⟩
    omega
  rcases M.nonempty with ⟨d₀⟩
  have hsub : (Finset.univ : Finset M.Face) ⊆
      {M.faceOf d₀, M.faceOf (M.rot d₀), M.faceOf (M.rot (M.rot d₀))} := by
    intro F _
    refine Quotient.inductionOn F fun d => ?_
    change M.faceOf d ∈ ({M.faceOf d₀, M.faceOf (M.rot d₀), M.faceOf (M.rot (M.rot d₀))} :
      Finset M.Face)
    have hv : M.vertexOf d = M.vertexOf d₀ ∨ M.vertexOf (M.faceNext d) = M.vertexOf d₀ := by
      by_contra h
      push Not at h
      have hne : M.vertexOf d ≠ M.vertexOf (M.faceNext d) := by
        rw [M.vertexOf_faceNext_eq_vertexOf_rev]
        exact (M.vertexOf_rev_ne d).symm
      have hcard3 : ({M.vertexOf d₀, M.vertexOf d, M.vertexOf (M.faceNext d)} :
          Finset M.Vertex).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm h.1, Ne.symm h.2]),
          Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
      have hle : 3 ≤ Nat.card M.Vertex := by
        rw [Nat.card_eq_fintype_card]
        calc 3 = _ := hcard3.symm
          _ ≤ (Finset.univ : Finset M.Vertex).card := Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card M.Vertex := Finset.card_univ
      omega
    rcases hv with hv1 | hv2
    · rw [eq_comm, M.vertexOf_eq_iff] at hv1
      rcases hv1 with rfl | rfl | rfl <;> simp
    · rw [eq_comm, M.vertexOf_eq_iff] at hv2
      rw [← M.faceOf_faceNext' d]
      rcases hv2 with h | h | h <;> simp [h]
  have hle3 : Nat.card M.Face ≤ 3 := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_insert_le (M.faceOf d₀)
      ({M.faceOf (M.rot d₀), M.faceOf (M.rot (M.rot d₀))} : Finset M.Face)
    have hc3 := Finset.card_insert_le (M.faceOf (M.rot d₀))
      ({M.faceOf (M.rot (M.rot d₀))} : Finset M.Face)
    have hc4 : ({M.faceOf (M.rot (M.rot d₀))} : Finset M.Face).card = 1 := Finset.card_singleton _
    omega
  omega

/-- Euler characteristic parity: `|V| + |E| + |F|` is always even for any oriented cubic map. -/
lemma euler_parity : Even (Nat.card M.Vertex + Nat.card M.Edge + Nat.card M.Face) := by
  have hsign : Equiv.Perm.sign M.rot = Equiv.Perm.sign M.faceNext * Equiv.Perm.sign M.rev := by
    rw [M.rot_eq, map_mul]
  rw [sign_eq_neg_one_pow_sub_numOrbits, sign_eq_neg_one_pow_sub_numOrbits,
    sign_eq_neg_one_pow_sub_numOrbits, ← pow_add] at hsign
  have hv : numOrbits M.rot = Nat.card M.Vertex := rfl
  have he : numOrbits M.rev = Nat.card M.Edge := rfl
  have hf : numOrbits M.faceNext = Nat.card M.Face := rfl
  rw [hv, he, hf] at hsign
  have hleV : Nat.card M.Vertex ≤ Fintype.card D := numOrbits_le_card M.rot
  have hleE : Nat.card M.Edge ≤ Fintype.card D := numOrbits_le_card M.rev
  have hleF : Nat.card M.Face ≤ Fintype.card D := numOrbits_le_card M.faceNext
  have hval : ∀ n : ℕ, ((-1 : ℤˣ) ^ n) = if n % 2 = 0 then 1 else -1 := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hm : n % 2 = 0 := by omega
      simp only [hm, ↓reduceIte]
      rw [hk, ← two_mul, pow_mul]; simp
    · have hm : n % 2 ≠ 0 := by omega
      simp only [hm, ↓reduceIte]
      rw [hk, pow_add, pow_mul]; simp
  rw [hval, hval] at hsign
  have hmod : (Fintype.card D - Nat.card M.Vertex) % 2 =
      ((Fintype.card D - Nat.card M.Face) + (Fintype.card D - Nat.card M.Edge)) % 2 := by
    rcases Nat.mod_two_eq_zero_or_one (Fintype.card D - Nat.card M.Vertex) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one
        ((Fintype.card D - Nat.card M.Face) + (Fintype.card D - Nat.card M.Edge)) with h2 | h2
    · omega
    · rw [h1, h2] at hsign; norm_num at hsign
    · rw [h1, h2] at hsign; norm_num at hsign
    · omega
  have hd_even : Fintype.card D % 2 = 0 := by
    have := M.card_darts_eq_two_mul_edge
    rw [Nat.card_eq_fintype_card] at this
    omega
  rw [Nat.even_iff]
  omega

/-- Edge-transposition corresponding to an undirected edge `e = {d, rev d}`. -/
noncomputable def edgeSwap (e : M.Edge) : Equiv.Perm D :=
  Equiv.swap (Quotient.out e) (M.rev (Quotient.out e))

lemma edgeSwap_eq (d : D) : M.edgeSwap (M.edgeOf d) = Equiv.swap d (M.rev d) := by
  unfold edgeSwap
  have hrel : M.edgeOf (Quotient.out (M.edgeOf d)) = M.edgeOf d := Quotient.out_eq _
  rw [eq_comm, M.edgeOf_eq_iff] at hrel
  rcases hrel with h | h
  · rw [h]
  · rw [h, M.rev_apply_rev, Equiv.swap_comm]

lemma edgeSwap_comm (e₁ e₂ : M.Edge) : Commute (M.edgeSwap e₁) (M.edgeSwap e₂) := by
  by_cases h : e₁ = e₂
  · rw [h]
  · refine Quotient.inductionOn₂ e₁ e₂ (fun d₁ d₂ hne => ?_) h
    have hne' : M.edgeOf d₁ ≠ M.edgeOf d₂ := hne
    change Commute (M.edgeSwap (M.edgeOf d₁)) (M.edgeSwap (M.edgeOf d₂))
    rw [M.edgeSwap_eq, M.edgeSwap_eq]
    have h1 : d₁ ≠ d₂ := fun heq => hne' (congrArg M.edgeOf heq)
    have h2 : d₁ ≠ M.rev d₂ := fun heq => hne' (by rw [heq, M.edgeOf_rev])
    have h3 : M.rev d₁ ≠ d₂ := fun heq => hne' (by rw [← heq, M.edgeOf_rev])
    have h4 : M.rev d₁ ≠ M.rev d₂ := fun heq => h1 (M.rev.injective heq)
    exact Equiv.Perm.Disjoint.commute (by
      intro x
      by_cases hx1 : x = d₁
      · right; subst hx1; exact Equiv.swap_apply_of_ne_of_ne h1 h2
      · by_cases hx2 : x = M.rev d₁
        · right; subst hx2; exact Equiv.swap_apply_of_ne_of_ne h3 h4
        · left; exact Equiv.swap_apply_of_ne_of_ne hx1 hx2)

/-- Involution reversing darts on a subset `S` of undirected edges and fixing all others. -/
noncomputable def edgeRevOn (S : Finset M.Edge) : Equiv.Perm D where
  toFun d := if M.edgeOf d ∈ S then M.rev d else d
  invFun d := if M.edgeOf d ∈ S then M.rev d else d
  left_inv d := by
    by_cases h : M.edgeOf d ∈ S
    · simp only [h, M.edgeOf_rev, ↓reduceIte, M.rev_apply_rev]
    · simp only [h, ↓reduceIte]
  right_inv d := by
    by_cases h : M.edgeOf d ∈ S
    · simp only [h, M.edgeOf_rev, ↓reduceIte, M.rev_apply_rev]
    · simp only [h, ↓reduceIte]

lemma edgeRevOn_empty : M.edgeRevOn ∅ = 1 := by
  ext d; simp [edgeRevOn]

lemma edgeRevOn_univ : M.edgeRevOn Finset.univ = M.rev := by
  ext d; simp [edgeRevOn]

lemma edgeRevOn_insert {S : Finset M.Edge} {e : M.Edge} (heS : e ∉ S) :
    M.edgeRevOn (insert e S) = M.edgeRevOn S * M.edgeSwap e := by
  refine Quotient.inductionOn e (fun d₀ heS => ?_) heS
  have heS' : M.edgeOf d₀ ∉ S := heS
  change M.edgeRevOn (insert (M.edgeOf d₀) S) = M.edgeRevOn S * M.edgeSwap (M.edgeOf d₀)
  rw [M.edgeSwap_eq d₀]
  ext d
  simp only [Equiv.Perm.mul_apply, edgeRevOn, Equiv.coe_fn_mk]
  by_cases hd0 : d = d₀
  · subst hd0
    simp only [Finset.mem_insert_self, ↓reduceIte, Equiv.swap_apply_left, M.edgeOf_rev, heS']
  · by_cases hdr : d = M.rev d₀
    · subst hdr
      simp only [M.edgeOf_rev, Finset.mem_insert_self, ↓reduceIte, Equiv.swap_apply_right, heS',
        M.rev_apply_rev]
    · have hne : M.edgeOf d ≠ M.edgeOf d₀ := by
        intro h; rw [eq_comm, M.edgeOf_eq_iff] at h; rcases h with rfl | rfl <;> contradiction
      rw [Equiv.swap_apply_of_ne_of_ne hd0 hdr]
      simp [hne]

/-- Euler's inequality `|V| + |F| ≤ |E| + 2` for every oriented cubic map. -/
lemma euler_ineq : Nat.card M.Vertex + Nat.card M.Face ≤ Nat.card M.Edge + 2 := by
  let pOf : Finset M.Edge → Equiv.Perm D := fun S => M.rot * M.edgeRevOn S
  have hpOf_insert : ∀ (S : Finset M.Edge) (e : M.Edge), e ∉ S →
      pOf (insert e S) = pOf S * M.edgeSwap e := by
    intro S e heS
    dsimp [pOf]
    rw [M.edgeRevOn_insert heS, mul_assoc]
  let Good (S : Finset M.Edge) : Prop :=
    (∀ d : D, (pOf S).SameCycle d (M.rot d)) ∧
    (∀ d : D, M.edgeOf d ∈ S → (pOf S).SameCycle d (M.rev d)) ∧
    numOrbits (pOf S) + S.card = Nat.card M.Vertex
  have hstep : ∀ S, Good S → 1 < numOrbits (pOf S) →
      ∃ e ∉ S, Good (insert e S) ∧ numOrbits (pOf (insert e S)) + 1 = numOrbits (pOf S) := by
    intro S ⟨hrot, hrevS, hcard⟩ hgt
    have hsep : ∃ d : D, ¬ (pOf S).SameCycle d (M.rev d) := by
      by_contra hall
      push Not at hall
      rcases M.nonempty with ⟨d₀⟩
      have hgen_sc : ∀ g ∈ Subgroup.closure ({M.rev, M.faceNext} : Set (Equiv.Perm D)),
          ∀ x : D, (pOf S).SameCycle x (g x) := by
        intro g hg
        induction hg using Subgroup.closure_induction with
        | mem a ha =>
          intro x
          rcases ha with rfl | rfl
          · exact hall x
          · rw [M.faceNext_eq_rot_mul_rev]
            exact (hall x).trans (hrot (M.rev x))
        | one => intro x; exact Equiv.Perm.SameCycle.refl _ x
        | mul a b _ _ iha ihb =>
          intro x; exact (ihb x).trans (iha (b x))
        | inv a _ iha =>
          intro x
          have h := iha (a⁻¹ x)
          simpa using h.symm
      have htrans : ∀ d : D, (pOf S).SameCycle d₀ d := by
        intro d
        rcases M.connected d₀ d with ⟨g, hg, rfl⟩
        exact hgen_sc g hg d₀
      have hcard1 : numOrbits (pOf S) = 1 := by
        unfold numOrbits
        rw [Nat.card_eq_fintype_card]
        let : Unique (Quotient (MulAction.orbitRel (Subgroup.zpowers (pOf S)) D)) :=
          { default := Quotient.mk'' d₀
            uniq := fun q => Quotient.inductionOn' q fun d =>
              Quotient.sound ((orbitRel_zpowers_iff (pOf S) d d₀).mpr (htrans d).symm) }
        exact Fintype.card_unique
      omega
    rcases hsep with ⟨d, hnd⟩
    have heS : M.edgeOf d ∉ S := fun hmem => hnd (hrevS d hmem)
    have hpe : pOf (insert (M.edgeOf d) S) = pOf S * Equiv.swap d (M.rev d) := by
      rw [hpOf_insert S (M.edgeOf d) heS, M.edgeSwap_eq d]
    have hmerge := numOrbits_mul_swap_merge (pOf S) hnd
    have hiff := sameCycle_mul_swap_merge_iff (pOf S) hnd
    refine ⟨M.edgeOf d, heS, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x
      rw [hpe, hiff]
      exact Or.inl (hrot x)
    · intro x hx
      rw [hpe, hiff]
      rcases Finset.mem_insert.mp hx with hxe | hxS
      · rw [M.edgeOf_eq_iff] at hxe
        rcases hxe with rfl | rfl
        · exact Or.inr ⟨Or.inl (Equiv.Perm.SameCycle.refl _ _), Or.inr (Equiv.Perm.SameCycle.refl _ _)⟩
        · rw [M.rev_apply_rev]
          exact Or.inr ⟨Or.inr (Equiv.Perm.SameCycle.refl _ _), Or.inl (Equiv.Perm.SameCycle.refl _ _)⟩
      · exact Or.inl (hrevS x hxS)
    · rw [Finset.card_insert_of_notMem heS, hpe]
      omega
    · rw [hpe]; exact hmerge
  have hex_tree : ∃ T : Finset M.Edge, Good T ∧ numOrbits (pOf T) = 1 := by
    have hmain : ∀ k : ℕ, ∀ S : Finset M.Edge, Good S → numOrbits (pOf S) ≤ k + 1 →
        ∃ T : Finset M.Edge, Good T ∧ numOrbits (pOf T) = 1 := by
      intro k
      induction k with
      | zero =>
        intro S hS hle
        have hpos : 0 < numOrbits (pOf S) := by
          unfold numOrbits
          exact Nat.card_pos_iff.mpr ⟨M.nonempty.map Quotient.mk'', inferInstance⟩
        exact ⟨S, hS, by omega⟩
      | succ k ih =>
        intro S hS hle
        by_cases h1 : numOrbits (pOf S) = 1
        · exact ⟨S, hS, h1⟩
        · have hpos : 0 < numOrbits (pOf S) := by
            unfold numOrbits
            exact Nat.card_pos_iff.mpr ⟨M.nonempty.map Quotient.mk'', inferInstance⟩
          rcases hstep S hS (by omega) with ⟨e, _, hSe, hdec⟩
          exact ih (insert e S) hSe (by omega)
    have h0 : Good ∅ := by
      refine ⟨fun d => ?_, fun _ h => by simp at h, ?_⟩
      · dsimp [pOf]; rw [M.edgeRevOn_empty, mul_one]; exact ⟨1, by simp⟩
      · dsimp [pOf]; rw [M.edgeRevOn_empty, mul_one]; rfl
    exact hmain (Nat.card M.Vertex) ∅ h0 (by
      have : numOrbits (pOf ∅) = Nat.card M.Vertex := by
        dsimp [pOf]; rw [M.edgeRevOn_empty, mul_one]; rfl
      omega)
  rcases hex_tree with ⟨T, ⟨_, _, hTcard⟩, hT1⟩
  have hadd : ∀ (U : Finset M.Edge), Disjoint T U →
      numOrbits (pOf (T ∪ U)) ≤ numOrbits (pOf T) + U.card := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simp
    | insert e U heU ih =>
      intro hdisj
      have hdisj' : Disjoint T U :=
        Finset.disjoint_of_subset_right (Finset.subset_insert e U) hdisj
      have heT : e ∉ T := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self e U)
      have heTU : e ∉ T ∪ U := by simp [heT, heU]
      have hins : T ∪ insert e U = insert e (T ∪ U) := by ext x; simp
      rw [hins, hpOf_insert (T ∪ U) e heTU, Finset.card_insert_of_notMem heU]
      have hle : numOrbits (pOf (T ∪ U) * M.edgeSwap e) ≤ numOrbits (pOf (T ∪ U)) + 1 := by
        refine Quotient.inductionOn e (fun d₀ => ?_)
        change numOrbits (pOf (T ∪ U) * M.edgeSwap (M.edgeOf d₀)) ≤ _
        rw [M.edgeSwap_eq d₀]
        exact numOrbits_mul_swap_le _ (M.rev_ne d₀).symm
      linarith [ih hdisj']
  have hfinal := hadd (Finset.univ \ T) Finset.disjoint_sdiff
  have hunion : T ∪ (Finset.univ \ T) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ T)
  rw [hunion, hT1] at hfinal
  have hpuniv : pOf Finset.univ = M.faceNext := by
    dsimp [pOf]
    rw [M.edgeRevOn_univ, ← M.faceNext_eq_rot_mul_rev]
  rw [hpuniv] at hfinal
  have hsdiff : (Finset.univ \ T).card = Nat.card M.Edge - T.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Nat.card_eq_fintype_card]
  have hTleE : T.card ≤ Nat.card M.Edge := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ T)
  have hF : numOrbits M.faceNext = Nat.card M.Face := rfl
  rw [hF, hsdiff] at hfinal
  omega

/-- Cubic-map Euler corollary: `2 |F| ≤ |V| + 4` and `4 ∣ (|V| + 4 - 2 |F|)`. -/
lemma cubic_euler :
    2 * Nat.card M.Face ≤ Nat.card M.Vertex + 4 ∧
    4 ∣ (Nat.card M.Vertex + 4 - 2 * Nat.card M.Face) := by
  have h32 := M.three_mul_vertex_eq_two_mul_edge
  have hineq := M.euler_ineq
  have hpar := M.euler_parity
  rw [Nat.even_iff] at hpar
  constructor
  · omega
  · omega

/-! ## Induced Vertex and Edge Face Turns -/

/-- Vertex permutation induced by turning face `F`. -/
noncomputable def turnVertex (F : M.Face) : Equiv.Perm M.Vertex :=
  M.projV ⟨M.faceTurn F, Subgroup.subset_closure ⟨F, rfl⟩⟩

/-- Edge permutation induced by turning face `F`. -/
noncomputable def turnEdge (F : M.Face) : Equiv.Perm M.Edge :=
  (M.projCE ⟨M.faceTurn F, Subgroup.subset_closure ⟨F, rfl⟩⟩).2

lemma turnVertex_mem_R_V (F : M.Face) : M.turnVertex F ∈ M.R_V :=
  ⟨⟨M.faceTurn F, Subgroup.subset_closure ⟨F, rfl⟩⟩, rfl⟩

lemma turnVertex_apply_of_faceOf {F : M.Face} {d : D} (hd : M.faceOf d = F) :
    M.turnVertex F (M.vertexOf d) = M.vertexOf (M.faceNext d) := by
  change M.vertexOf (M.turnCornerFn F d) = M.vertexOf (M.faceNext d)
  unfold turnCornerFn
  simp only [hd, ↓reduceIte]

lemma turnVertex_apply_of_not_on_face {F : M.Face} {d : D}
    (h0 : M.faceOf d ≠ F) (h1 : M.faceOf (M.rot.symm d) ≠ F) (h2 : M.faceOf (M.rot d) ≠ F) :
    M.turnVertex F (M.vertexOf d) = M.vertexOf d := by
  change M.vertexOf (M.turnCornerFn F d) = M.vertexOf d
  unfold turnCornerFn
  simp only [h0, h1, h2, ↓reduceIte]

lemma turnEdge_apply_of_faceOf {F : M.Face} {d : D} (hd : M.faceOf d = F) :
    M.turnEdge F (M.edgeOf d) = M.edgeOf (M.faceNext d) := by
  change M.edgeOf (M.turnSideFn F d) = M.edgeOf (M.faceNext d)
  unfold turnSideFn
  simp only [hd, ↓reduceIte]

lemma turnEdge_apply_of_not_on_face {F : M.Face} {d : D}
    (h0 : M.faceOf d ≠ F) (h1 : M.faceOf (M.rev d) ≠ F) :
    M.turnEdge F (M.edgeOf d) = M.edgeOf d := by
  change M.edgeOf (M.turnSideFn F d) = M.edgeOf d
  unfold turnSideFn
  simp only [h0, h1, ↓reduceIte]

lemma turnVertex_isCycle (F : M.Face) : (M.turnVertex F).IsCycle := by
  refine Quotient.inductionOn F fun d₀ => ?_
  change (M.turnVertex (M.faceOf d₀)).IsCycle
  set F0 : M.Face := M.faceOf d₀
  refine ⟨M.vertexOf d₀, ?_, ?_⟩
  · rw [M.turnVertex_apply_of_faceOf rfl, M.vertexOf_faceNext_eq_vertexOf_rev]
    exact M.vertexOf_rev_ne d₀
  · intro v hv
    refine Quotient.inductionOn v (fun d hd => ?_) hv
    change (M.turnVertex F0).SameCycle (M.vertexOf d₀) (M.vertexOf d)
    have hd' : M.turnVertex F0 (M.vertexOf d) ≠ M.vertexOf d := hd
    have hon : M.faceOf d = F0 ∨ M.faceOf (M.rot.symm d) = F0 ∨ M.faceOf (M.rot d) = F0 := by
      by_contra h; push Not at h
      exact hd' (M.turnVertex_apply_of_not_on_face h.1 h.2.1 h.2.2)
    have hex : ∃ d' : D, M.vertexOf d' = M.vertexOf d ∧ M.faceOf d' = F0 := by
      rcases hon with h | h | h
      · exact ⟨d, rfl, h⟩
      · exact ⟨M.rot.symm d, M.vertexOf_rot_symm d, h⟩
      · exact ⟨M.rot d, M.vertexOf_rot d, h⟩
    rcases hex with ⟨d', hdv, hdf⟩
    rcases (M.faceOf_eq_iff d₀ d').mp hdf.symm with ⟨k, rfl⟩
    have hpow : ∀ n : ℤ, ((M.turnVertex F0) ^ n) (M.vertexOf d₀) =
        M.vertexOf ((M.faceNext ^ n) d₀) := by
      intro n
      induction n using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih,
          M.turnVertex_apply_of_faceOf (M.faceOf_zpow_faceNext m d₀),
          zpow_add, zpow_one]; rfl
      | pred m ih =>
        have hstep : M.turnVertex F0 (M.vertexOf ((M.faceNext ^ (-(m : ℤ) - 1)) d₀)) =
            M.vertexOf ((M.faceNext ^ (-(m : ℤ))) d₀) := by
          rw [M.turnVertex_apply_of_faceOf (M.faceOf_zpow_faceNext _ d₀)]
          have : M.faceNext ((M.faceNext ^ (-(m : ℤ) - 1)) d₀) = (M.faceNext ^ (-(m : ℤ))) d₀ := by
            calc M.faceNext ((M.faceNext ^ (-(m : ℤ) - 1)) d₀)
                = (M.faceNext ^ (1 + (-(m : ℤ) - 1))) d₀ := by rw [zpow_add, zpow_one]; rfl
              _ = (M.faceNext ^ (-(m : ℤ))) d₀ := by ring_nf
          rw [this]
        apply (M.turnVertex F0).injective
        rw [hstep, ← ih, ← Equiv.Perm.mul_apply, ← zpow_one_add]
        congr 2; ring
    exact ⟨k, by rw [hpow k, hdv]⟩

lemma turnEdge_isCycle (F : M.Face) : (M.turnEdge F).IsCycle := by
  refine Quotient.inductionOn F fun d₀ => ?_
  change (M.turnEdge (M.faceOf d₀)).IsCycle
  set F0 : M.Face := M.faceOf d₀
  refine ⟨M.edgeOf d₀, ?_, ?_⟩
  · rw [M.turnEdge_apply_of_faceOf rfl]
    intro heq
    rw [eq_comm, M.edgeOf_eq_iff] at heq
    rcases heq with h | h
    · exact M.faceNext_ne d₀ h
    · exact M.distinct_edge_face' d₀ (by rw [← h, M.faceOf_faceNext'])
  · intro e he
    refine Quotient.inductionOn e (fun d hd => ?_) he
    change (M.turnEdge F0).SameCycle (M.edgeOf d₀) (M.edgeOf d)
    have hd' : M.turnEdge F0 (M.edgeOf d) ≠ M.edgeOf d := hd
    have hon : M.faceOf d = F0 ∨ M.faceOf (M.rev d) = F0 := by
      by_contra h; push Not at h
      exact hd' (M.turnEdge_apply_of_not_on_face h.1 h.2)
    have hex : ∃ d' : D, M.edgeOf d' = M.edgeOf d ∧ M.faceOf d' = F0 := by
      rcases hon with h | h
      · exact ⟨d, rfl, h⟩
      · exact ⟨M.rev d, M.edgeOf_rev d, h⟩
    rcases hex with ⟨d', hde, hdf⟩
    rcases (M.faceOf_eq_iff d₀ d').mp hdf.symm with ⟨k, rfl⟩
    have hpow : ∀ n : ℤ, ((M.turnEdge F0) ^ n) (M.edgeOf d₀) =
        M.edgeOf ((M.faceNext ^ n) d₀) := by
      intro n
      induction n using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih,
          M.turnEdge_apply_of_faceOf (M.faceOf_zpow_faceNext m d₀),
          zpow_add, zpow_one]; rfl
      | pred m ih =>
        have hstep : M.turnEdge F0 (M.edgeOf ((M.faceNext ^ (-(m : ℤ) - 1)) d₀)) =
            M.edgeOf ((M.faceNext ^ (-(m : ℤ))) d₀) := by
          rw [M.turnEdge_apply_of_faceOf (M.faceOf_zpow_faceNext _ d₀)]
          have : M.faceNext ((M.faceNext ^ (-(m : ℤ) - 1)) d₀) = (M.faceNext ^ (-(m : ℤ))) d₀ := by
            calc M.faceNext ((M.faceNext ^ (-(m : ℤ) - 1)) d₀)
                = (M.faceNext ^ (1 + (-(m : ℤ) - 1))) d₀ := by rw [zpow_add, zpow_one]; rfl
              _ = (M.faceNext ^ (-(m : ℤ))) d₀ := by ring_nf
          rw [this]
        apply (M.turnEdge F0).injective
        rw [hstep, ← ih, ← Equiv.Perm.mul_apply, ← zpow_one_add]
        congr 2; ring
    exact ⟨k, by rw [hpow k, hde]⟩

lemma card_support_turnVertex (F : M.Face) : (M.turnVertex F).support.card = M.faceLength F := by
  unfold faceLength
  symm
  refine Finset.card_bij (fun d _ => M.vertexOf d) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [Equiv.Perm.mem_support, M.turnVertex_apply_of_faceOf hd,
      M.vertexOf_faceNext_eq_vertexOf_rev]
    exact M.vertexOf_rev_ne d
  · intro d₁ hd₁ d₂ hd₂ hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
    exact M.distinct_vertex_face' hv (hd₁.trans hd₂.symm)
  · intro v hv
    refine Quotient.inductionOn v (fun d hd => ?_) hv
    rw [Equiv.Perm.mem_support] at hd
    have hon : M.faceOf d = F ∨ M.faceOf (M.rot.symm d) = F ∨ M.faceOf (M.rot d) = F := by
      by_contra h; push Not at h
      exact hd (M.turnVertex_apply_of_not_on_face h.1 h.2.1 h.2.2)
    rcases hon with h | h | h
    · exact ⟨d, by simp [h], rfl⟩
    · exact ⟨M.rot.symm d, by simp [h], M.vertexOf_rot_symm d⟩
    · exact ⟨M.rot d, by simp [h], M.vertexOf_rot d⟩

lemma card_support_turnEdge (F : M.Face) : (M.turnEdge F).support.card = M.faceLength F := by
  unfold faceLength
  symm
  refine Finset.card_bij (fun d _ => M.edgeOf d) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [Equiv.Perm.mem_support, M.turnEdge_apply_of_faceOf hd]
    intro heq
    rw [eq_comm, M.edgeOf_eq_iff] at heq
    rcases heq with h | h
    · exact M.faceNext_ne d h
    · exact M.distinct_edge_face' d (by rw [← h, M.faceOf_faceNext'])
  · intro d₁ hd₁ d₂ hd₂ he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
    rw [M.edgeOf_eq_iff] at he
    rcases he with rfl | rfl
    · rfl
    · exfalso; exact M.distinct_edge_face' d₁ (hd₂.trans hd₁.symm)
  · intro e he
    refine Quotient.inductionOn e (fun d hd => ?_) he
    rw [Equiv.Perm.mem_support] at hd
    have hon : M.faceOf d = F ∨ M.faceOf (M.rev d) = F := by
      by_contra h; push Not at h
      exact hd (M.turnEdge_apply_of_not_on_face h.1 h.2)
    rcases hon with h | h
    · exact ⟨d, by simp [h], rfl⟩
    · exact ⟨M.rev d, by simp [h], M.edgeOf_rev d⟩

lemma sign_turnVertex (F : M.Face) :
    Equiv.Perm.sign (M.turnVertex F) = (-1 : ℤˣ) ^ (M.faceLength F - 1) := by
  have h1 := (M.turnVertex_isCycle F).sign
  rw [M.card_support_turnVertex F] at h1
  have h2 := M.two_le_faceLength F
  rw [h1]
  cases h : M.faceLength F with
  | zero => omega
  | succ m =>
    simp [pow_succ']

lemma sign_turnEdge (F : M.Face) :
    Equiv.Perm.sign (M.turnEdge F) = (-1 : ℤˣ) ^ (M.faceLength F - 1) := by
  have h1 := (M.turnEdge_isCycle F).sign
  rw [M.card_support_turnEdge F] at h1
  have h2 := M.two_le_faceLength F
  rw [h1]
  cases h : M.faceLength F with
  | zero => omega
  | succ m =>
    simp [pow_succ']

lemma card_fixed_turnVertex (F : M.Face) :
    (Finset.univ.filter fun v : M.Vertex => M.turnVertex F v = v).card =
      Nat.card M.Vertex - M.faceLength F := by
  have hcomp : (Finset.univ.filter fun v : M.Vertex => M.turnVertex F v = v) =
      Finset.univ \ (M.turnVertex F).support := by
    ext v; simp [Equiv.Perm.mem_support]
  rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    M.card_support_turnVertex F, Nat.card_eq_fintype_card]

lemma card_fixed_turnEdge (F : M.Face) :
    (Finset.univ.filter fun e : M.Edge => M.turnEdge F e = e).card =
      Nat.card M.Edge - M.faceLength F := by
  have hcomp : (Finset.univ.filter fun e : M.Edge => M.turnEdge F e = e) =
      Finset.univ \ (M.turnEdge F).support := by
    ext e; simp [Equiv.Perm.mem_support]
  rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    M.card_support_turnEdge F, Nat.card_eq_fintype_card]

/-! ## Successive Projection Order Product Formula -/

lemma projCE_to_C_surjective : Function.Surjective M.projCE_to_C := by
  rintro ⟨c, ⟨g, rfl⟩⟩
  exact ⟨⟨M.projCE g, ⟨g, rfl⟩⟩, Subtype.ext rfl⟩

lemma projC_to_V_surjective : Function.Surjective M.projC_to_V := by
  rintro ⟨v, ⟨g, rfl⟩⟩
  refine ⟨⟨M.projC g, ⟨g, rfl⟩⟩, Subtype.ext ?_⟩
  ext q
  exact Quotient.inductionOn' q fun _ => rfl

lemma card_rubikGroup_eq_prod :
    Nat.card M.rubikGroup =
      Nat.card M.H₁ * Nat.card M.H₂ * Nat.card M.H₃ * Nat.card M.R_V := by
  have h1 : Nat.card M.rubikGroup = Nat.card M.H₁ * Nat.card M.R_CE := by
    have heq := QuotientGroup.quotientKerEquivRange M.projCE
    have hq := Nat.card_congr heq.toEquiv
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup M.projCE.ker
    rw [hq] at hlag
    change Nat.card M.rubikGroup = Nat.card M.R_CE * Nat.card M.H₁ at hlag
    linarith
  have h2 : Nat.card M.R_CE = Nat.card M.H₂ * Nat.card M.R_C := by
    have heq := QuotientGroup.quotientKerEquivOfSurjective M.projCE_to_C M.projCE_to_C_surjective
    have hq := Nat.card_congr heq.toEquiv
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup M.projCE_to_C.ker
    rw [hq] at hlag
    change Nat.card M.R_CE = Nat.card M.R_C * Nat.card M.H₂ at hlag
    linarith
  have h3 : Nat.card M.R_C = Nat.card M.H₃ * Nat.card M.R_V := by
    have heq := QuotientGroup.quotientKerEquivOfSurjective M.projC_to_V M.projC_to_V_surjective
    have hq := Nat.card_congr heq.toEquiv
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup M.projC_to_V.ker
    rw [hq] at hlag
    change Nat.card M.R_C = Nat.card M.R_V * Nat.card M.H₃ at hlag
    linarith
  rw [h1, h2, h3]; ring

end OrientedCubicMap

/-! ## Group Cardinality & Sign Helpers -/

lemma signMod2_mul {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α) :
    signMod2 (σ * τ) = signMod2 σ * signMod2 τ := by
  unfold signMod2
  rw [map_mul, ← ofAdd_add]
  congr 1
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h2 | h2
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]; decide

lemma signMod2_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    signMod2 σ = 1 ↔ σ ∈ alternatingGroup α := by
  unfold signMod2
  rw [Equiv.Perm.mem_alternatingGroup]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · simp [h]

/-- `signMod2` bundled as a group homomorphism `Equiv.Perm α →* Multiplicative (ZMod 2)`. -/
def signMod2Hom (α : Type*) [Fintype α] [DecidableEq α] :
    Equiv.Perm α →* Multiplicative (ZMod 2) where
  toFun := signMod2
  map_one' := by simp [signMod2]
  map_mul' := signMod2_mul

lemma card_ZeroSum (α : Type*) [Fintype α] [Nonempty α] (r : ℕ) [NeZero r] :
    Nat.card (ZeroSum α r) = r ^ (Fintype.card α - 1) := by
  let sumHom : (α → Multiplicative (ZMod r)) →* Multiplicative (ZMod r) :=
    { toFun := fun z => Multiplicative.ofAdd (∑ i : α, Multiplicative.toAdd (z i))
      map_one' := by simp
      map_mul' := fun a b => by
        change Multiplicative.ofAdd (∑ i : α, (Multiplicative.toAdd (a i) + Multiplicative.toAdd (b i))) = _
        rw [Finset.sum_add_distrib, ofAdd_add] }
  have hker : sumHom.ker = ZeroSum α r := by
    ext z
    change Multiplicative.ofAdd (∑ i : α, Multiplicative.toAdd (z i)) = Multiplicative.ofAdd 0 ↔
      ∑ i : α, Multiplicative.toAdd (z i) = 0
    exact Multiplicative.ofAdd.injective.eq_iff
  have hsurj : Function.Surjective sumHom := by
    intro y
    rcases ‹Nonempty α› with ⟨i₀⟩
    refine ⟨fun i => if i = i₀ then y else 1, ?_⟩
    simp [sumHom]
  have heq := QuotientGroup.quotientKerEquivOfSurjective sumHom hsurj
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup sumHom.ker
  rw [Nat.card_congr heq.toEquiv, hker] at hlag
  have hdom : Nat.card (α → Multiplicative (ZMod r)) = r ^ Fintype.card α := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_congr Multiplicative.toAdd,
      ZMod.card]
  have hcod : Nat.card (Multiplicative (ZMod r)) = r := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  rw [hdom, hcod] at hlag
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  have hrpos : 0 < r := NeZero.pos r
  have hpow : r ^ Fintype.card α = r * r ^ (Fintype.card α - 1) := by
    cases h : Fintype.card α with
    | zero => omega
    | succ m => simp [pow_succ']
  rw [hpow] at hlag
  exact Nat.eq_of_mul_eq_mul_left hrpos hlag.symm

lemma card_AbelianizationZeroSum (α : Type*) [Fintype α] [Nonempty α]
    (G : Type*) [Group G] [Finite G] :
    Nat.card (AbelianizationZeroSum α G) * Nat.card (Abelianization G) =
      (Nat.card G) ^ Fintype.card α := by
  let prodHom : (α → G) →* Abelianization G :=
    { toFun := fun x => ∏ i : α, Abelianization.of (x i)
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul, Finset.prod_mul_distrib] }
  have hker : prodHom.ker = AbelianizationZeroSum α G := by
    ext x; rfl
  have hsurj : Function.Surjective prodHom := by
    intro y
    rcases QuotientGroup.mk_surjective y with ⟨g, rfl⟩
    rcases ‹Nonempty α› with ⟨i₀⟩
    refine ⟨fun i => if i = i₀ then g else 1, ?_⟩
    change (∏ i : α, Abelianization.of (if i = i₀ then g else 1)) = Abelianization.of g
    simp [apply_ite Abelianization.of]
  have heq := QuotientGroup.quotientKerEquivOfSurjective prodHom hsurj
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup prodHom.ker
  rw [Nat.card_congr heq.toEquiv, hker] at hlag
  have hdom : Nat.card (α → G) = (Nat.card G) ^ Fintype.card α := by
    let : Fintype G := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun]
  rw [hdom] at hlag
  linarith

/-! ## Transport Along Map Isomorphisms -/

/-- `Equiv.permCongr` bundled as a `MulEquiv`. -/
def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := e.permCongr
  map_mul' p q := Equiv.permCongr_mul e p q

/-- Predicate that a dart bijection `e : D₁ ≃ D₂` is an isomorphism of oriented cubic maps. -/
def IsMapIso {D₁ D₂ : Type} [Fintype D₁] [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂]
    (M₁ : OrientedCubicMap D₁) (M₂ : OrientedCubicMap D₂) (e : D₁ ≃ D₂) : Prop :=
  (∀ d, e (M₁.rev d) = M₂.rev (e d)) ∧ (∀ d, e (M₁.faceNext d) = M₂.faceNext (e d))

section MapIso

variable {D₁ D₂ : Type} [Fintype D₁] [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂]
variable {M₁ : OrientedCubicMap D₁} {M₂ : OrientedCubicMap D₂} {e : D₁ ≃ D₂}

lemma IsMapIso.rot (h : IsMapIso M₁ M₂ e) (d : D₁) : e (M₁.rot d) = M₂.rot (e d) := by
  change e (M₁.faceNext (M₁.rev d)) = M₂.faceNext (M₂.rev (e d))
  rw [h.2, h.1]

lemma IsMapIso.rot_symm (h : IsMapIso M₁ M₂ e) (d : D₁) :
    e (M₁.rot.symm d) = M₂.rot.symm (e d) := by
  apply M₂.rot.injective
  rw [Equiv.apply_symm_apply, ← h.rot, Equiv.apply_symm_apply]

lemma IsMapIso.zpow_faceNext (h : IsMapIso M₁ M₂ e) (k : ℤ) (d : D₁) :
    e ((M₁.faceNext ^ k) d) = (M₂.faceNext ^ k) (e d) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, h.2, ih, zpow_add, zpow_one]; rfl
  | pred n ih =>
    apply M₂.faceNext.injective
    have h1 : M₁.faceNext ((M₁.faceNext ^ (-(n : ℤ) - 1)) d) = (M₁.faceNext ^ (-(n : ℤ))) d := by
      calc M₁.faceNext ((M₁.faceNext ^ (-(n : ℤ) - 1)) d)
          = (M₁.faceNext ^ (1 + (-(n : ℤ) - 1))) d := by rw [zpow_add, zpow_one]; rfl
        _ = (M₁.faceNext ^ (-(n : ℤ))) d := by ring_nf
    have h2 : M₂.faceNext ((M₂.faceNext ^ (-(n : ℤ) - 1)) (e d)) = (M₂.faceNext ^ (-(n : ℤ))) (e d) := by
      calc M₂.faceNext ((M₂.faceNext ^ (-(n : ℤ) - 1)) (e d))
          = (M₂.faceNext ^ (1 + (-(n : ℤ) - 1))) (e d) := by rw [zpow_add, zpow_one]; rfl
        _ = (M₂.faceNext ^ (-(n : ℤ))) (e d) := by ring_nf
    rw [← h.2, h1, ih, h2]

/-- Induced vertex bijection of a map isomorphism. -/
noncomputable def IsMapIso.vertexEquiv (h : IsMapIso M₁ M₂ e) : M₁.Vertex ≃ M₂.Vertex where
  toFun := Quotient.map' e fun d₁ d₂ hrel => by
    have hv : M₁.vertexOf d₁ = M₁.vertexOf d₂ := Quotient.sound hrel
    rw [M₁.vertexOf_eq_iff] at hv
    refine Quotient.exact ?_
    change M₂.vertexOf (e d₁) = M₂.vertexOf (e d₂)
    rw [M₂.vertexOf_eq_iff]
    rcases hv with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (h.rot d₁))
    · exact Or.inr (Or.inr (by rw [h.rot, h.rot]))
  invFun := Quotient.map' e.symm fun d₁ d₂ hrel => by
    have hv : M₂.vertexOf d₁ = M₂.vertexOf d₂ := Quotient.sound hrel
    rw [M₂.vertexOf_eq_iff] at hv
    refine Quotient.exact ?_
    change M₁.vertexOf (e.symm d₁) = M₁.vertexOf (e.symm d₂)
    rw [M₁.vertexOf_eq_iff]
    have hrot_symm : ∀ y, e.symm (M₂.rot y) = M₁.rot (e.symm y) := fun y =>
      e.injective (by rw [Equiv.apply_symm_apply, h.rot, Equiv.apply_symm_apply])
    rcases hv with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hrot_symm d₁))
    · exact Or.inr (Or.inr (by rw [hrot_symm, hrot_symm]))
  left_inv q := Quotient.inductionOn' q fun d => by
    change Quotient.mk'' (e.symm (e d)) = Quotient.mk'' d; simp
  right_inv q := Quotient.inductionOn' q fun d => by
    change Quotient.mk'' (e (e.symm d)) = Quotient.mk'' d; simp

/-- Induced edge bijection of a map isomorphism. -/
noncomputable def IsMapIso.edgeEquiv (h : IsMapIso M₁ M₂ e) : M₁.Edge ≃ M₂.Edge where
  toFun := Quotient.map' e fun d₁ d₂ hrel => by
    have he : M₁.edgeOf d₁ = M₁.edgeOf d₂ := Quotient.sound hrel
    rw [M₁.edgeOf_eq_iff] at he
    refine Quotient.exact ?_
    change M₂.edgeOf (e d₁) = M₂.edgeOf (e d₂)
    rw [M₂.edgeOf_eq_iff]
    rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (h.1 d₁)
  invFun := Quotient.map' e.symm fun d₁ d₂ hrel => by
    have he : M₂.edgeOf d₁ = M₂.edgeOf d₂ := Quotient.sound hrel
    rw [M₂.edgeOf_eq_iff] at he
    refine Quotient.exact ?_
    change M₁.edgeOf (e.symm d₁) = M₁.edgeOf (e.symm d₂)
    rw [M₁.edgeOf_eq_iff]
    have hrev_symm : ∀ y, e.symm (M₂.rev y) = M₁.rev (e.symm y) := fun y =>
      e.injective (by rw [Equiv.apply_symm_apply, h.1, Equiv.apply_symm_apply])
    rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (hrev_symm d₁)
  left_inv q := Quotient.inductionOn' q fun d => by
    change Quotient.mk'' (e.symm (e d)) = Quotient.mk'' d; simp
  right_inv q := Quotient.inductionOn' q fun d => by
    change Quotient.mk'' (e (e.symm d)) = Quotient.mk'' d; simp

/-- Induced face bijection of a map isomorphism. -/
noncomputable def IsMapIso.faceEquiv (h : IsMapIso M₁ M₂ e) : M₁.Face ≃ M₂.Face where
  toFun := Quotient.map' e fun d₁ d₂ hrel => by
    have hf : M₁.faceOf d₁ = M₁.faceOf d₂ := Quotient.sound hrel
    rw [M₁.faceOf_eq_iff] at hf
    refine Quotient.exact ?_
    change M₂.faceOf (e d₁) = M₂.faceOf (e d₂)
    rw [M₂.faceOf_eq_iff]
    rcases hf with ⟨k, rfl⟩
    exact ⟨k, (h.zpow_faceNext k d₁).symm⟩
  invFun := Quotient.map' e.symm fun d₁ d₂ hrel => by
    have hf : M₂.faceOf d₁ = M₂.faceOf d₂ := Quotient.sound hrel
    rw [M₂.faceOf_eq_iff] at hf
    refine Quotient.exact ?_
    change M₁.faceOf (e.symm d₁) = M₁.faceOf (e.symm d₂)
    rw [M₁.faceOf_eq_iff]
    rcases hf with ⟨k, rfl⟩
    refine ⟨k, e.injective ?_⟩
    rw [h.zpow_faceNext, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  left_inv q := Quotient.inductionOn' q fun d => by
    change Quotient.mk'' (e.symm (e d)) = Quotient.mk'' d; simp
  right_inv q := Quotient.inductionOn' q fun d => by
    change Quotient.mk'' (e (e.symm d)) = Quotient.mk'' d; simp

lemma IsMapIso.turnCorner_conj (h : IsMapIso M₁ M₂ e) (F : M₁.Face) :
    e.permCongr (M₁.turnCorner F) = M₂.turnCorner (h.faceEquiv F) := by
  ext y
  obtain ⟨d, rfl⟩ := e.surjective y
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  change e (M₁.turnCornerFn F d) = M₂.turnCornerFn (h.faceEquiv F) (e d)
  unfold OrientedCubicMap.turnCornerFn
  have hfeq : ∀ x, M₂.faceOf (e x) = h.faceEquiv (M₁.faceOf x) := fun _ => rfl
  have h0 : M₁.faceOf d = F ↔ M₂.faceOf (e d) = h.faceEquiv F := by
    rw [hfeq]; exact h.faceEquiv.injective.eq_iff.symm
  have h1 : M₁.faceOf (M₁.rot.symm d) = F ↔ M₂.faceOf (M₂.rot.symm (e d)) = h.faceEquiv F := by
    rw [← h.rot_symm, hfeq]; exact h.faceEquiv.injective.eq_iff.symm
  have h2 : M₁.faceOf (M₁.rot d) = F ↔ M₂.faceOf (M₂.rot (e d)) = h.faceEquiv F := by
    rw [← h.rot, hfeq]; exact h.faceEquiv.injective.eq_iff.symm
  by_cases c0 : M₁.faceOf d = F
  · simp only [c0, h0.mp c0, ↓reduceIte, h.2]
  · by_cases c1 : M₁.faceOf (M₁.rot.symm d) = F
    · simp only [c0, c1, h0.not.mp c0, h1.mp c1, ↓reduceIte, h.rot, h.2, h.rot_symm]
    · by_cases c2 : M₁.faceOf (M₁.rot d) = F
      · simp only [c0, c1, c2, h0.not.mp c0, h1.not.mp c1, h2.mp c2, ↓reduceIte,
          h.rot_symm, h.2, h.rot]
      · simp only [c0, c1, c2, h0.not.mp c0, h1.not.mp c1, h2.not.mp c2, ↓reduceIte]

lemma IsMapIso.turnSide_conj (h : IsMapIso M₁ M₂ e) (F : M₁.Face) :
    e.permCongr (M₁.turnSide F) = M₂.turnSide (h.faceEquiv F) := by
  ext y
  obtain ⟨d, rfl⟩ := e.surjective y
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  change e (M₁.turnSideFn F d) = M₂.turnSideFn (h.faceEquiv F) (e d)
  unfold OrientedCubicMap.turnSideFn
  have hfeq : ∀ x, M₂.faceOf (e x) = h.faceEquiv (M₁.faceOf x) := fun _ => rfl
  have h0 : M₁.faceOf d = F ↔ M₂.faceOf (e d) = h.faceEquiv F := by
    rw [hfeq]; exact h.faceEquiv.injective.eq_iff.symm
  have h1 : M₁.faceOf (M₁.rev d) = F ↔ M₂.faceOf (M₂.rev (e d)) = h.faceEquiv F := by
    rw [← h.1, hfeq]; exact h.faceEquiv.injective.eq_iff.symm
  by_cases c0 : M₁.faceOf d = F
  · simp only [c0, h0.mp c0, ↓reduceIte, h.2]
  · by_cases c1 : M₁.faceOf (M₁.rev d) = F
    · simp only [c0, c1, h0.not.mp c0, h1.mp c1, ↓reduceIte, h.1, h.2]
    · simp only [c0, c1, h0.not.mp c0, h1.not.mp c1, ↓reduceIte]

lemma IsMapIso.mem_rubikGroup_iff (h : IsMapIso M₁ M₂ e) (g : Equiv.Perm D₁ × Equiv.Perm D₁) :
    g ∈ M₁.rubikGroup ↔ (e.permCongr g.1, e.permCongr g.2) ∈ M₂.rubikGroup := by
  let φ : (Equiv.Perm D₁ × Equiv.Perm D₁) ≃* (Equiv.Perm D₂ × Equiv.Perm D₂) :=
    MulEquiv.prodCongr (permCongrMulEquiv e) (permCongrMulEquiv e)
  have hmap : M₁.rubikGroup.map φ.toMonoidHom = M₂.rubikGroup := by
    unfold OrientedCubicMap.rubikGroup
    rw [MonoidHom.map_closure]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨F, rfl⟩, rfl⟩
      refine ⟨h.faceEquiv F, ?_⟩
      exact Prod.ext (h.turnCorner_conj F).symm (h.turnSide_conj F).symm
    · rintro ⟨F₂, rfl⟩
      refine ⟨M₁.faceTurn (h.faceEquiv.symm F₂), ⟨h.faceEquiv.symm F₂, rfl⟩, ?_⟩
      refine Prod.ext ?_ ?_
      · change e.permCongr (M₁.turnCorner (h.faceEquiv.symm F₂)) = M₂.turnCorner F₂
        rw [h.turnCorner_conj, Equiv.apply_symm_apply]
      · change e.permCongr (M₁.turnSide (h.faceEquiv.symm F₂)) = M₂.turnSide F₂
        rw [h.turnSide_conj, Equiv.apply_symm_apply]
  have : φ g ∈ M₂.rubikGroup ↔ g ∈ M₁.rubikGroup := by
    rw [← hmap, Subgroup.mem_map]
    exact ⟨fun ⟨a, ha, hfa⟩ => (φ.injective hfa) ▸ ha, fun hg => ⟨g, hg, rfl⟩⟩
  exact this.symm

/-- Induced isomorphism on full Rubik move groups `R`. -/
noncomputable def IsMapIso.rubikEquiv (h : IsMapIso M₁ M₂ e) :
    M₁.rubikGroup ≃* M₂.rubikGroup where
  toFun g := ⟨(e.permCongr g.1.1, e.permCongr g.1.2), (h.mem_rubikGroup_iff g.1).mp g.2⟩
  invFun g := ⟨(e.symm.permCongr g.1.1, e.symm.permCongr g.1.2), by
    rw [h.mem_rubikGroup_iff]
    have h1 : e.permCongr (e.symm.permCongr g.1.1) = g.1.1 := (permCongrMulEquiv e).apply_symm_apply g.1.1
    have h2 : e.permCongr (e.symm.permCongr g.1.2) = g.1.2 := (permCongrMulEquiv e).apply_symm_apply g.1.2
    rw [h1, h2]; exact g.2⟩
  left_inv g := Subtype.ext (Prod.ext ((permCongrMulEquiv e).symm_apply_apply _)
    ((permCongrMulEquiv e).symm_apply_apply _))
  right_inv g := Subtype.ext (Prod.ext ((permCongrMulEquiv e).apply_symm_apply _)
    ((permCongrMulEquiv e).apply_symm_apply _))
  map_mul' _ _ := Subtype.ext (Prod.ext (Equiv.permCongr_mul e _ _) (Equiv.permCongr_mul e _ _))

/-- Induced isomorphism on `R_V`. -/
noncomputable def IsMapIso.rVEquiv (h : IsMapIso M₁ M₂ e) : M₁.R_V ≃* M₂.R_V where
  toFun v := ⟨h.vertexEquiv.permCongr v.1, by
    rcases v.2 with ⟨g, hg⟩
    refine ⟨h.rubikEquiv g, ?_⟩
    ext q
    refine Quotient.inductionOn q fun y => ?_
    obtain ⟨d, rfl⟩ := e.surjective y
    have hgv := congrArg (fun p : Equiv.Perm M₁.Vertex => p (M₁.vertexOf d)) hg
    rw [Equiv.permCongr_apply]
    have hsym : h.vertexEquiv.symm (M₂.vertexOf (e d)) = M₁.vertexOf d := by
      change M₁.vertexOf (e.symm (e d)) = M₁.vertexOf d; simp
    change M₂.vertexOf (e.permCongr g.1.1 (e d)) =
      h.vertexEquiv (v.1 (h.vertexEquiv.symm (M₂.vertexOf (e d))))
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hsym, ← hgv]
    rfl⟩
  invFun v := ⟨h.vertexEquiv.symm.permCongr v.1, by
    rcases v.2 with ⟨g, hg⟩
    refine ⟨h.rubikEquiv.symm g, ?_⟩
    ext q
    refine Quotient.inductionOn q fun d => ?_
    have hgv := congrArg (fun p : Equiv.Perm M₂.Vertex => p (M₂.vertexOf (e d))) hg
    rw [Equiv.permCongr_apply]
    change M₁.vertexOf (e.symm.permCongr g.1.1 d) =
      h.vertexEquiv.symm (v.1 (h.vertexEquiv (M₁.vertexOf d)))
    rw [Equiv.permCongr_apply]
    have hfw : h.vertexEquiv (M₁.vertexOf d) = M₂.vertexOf (e d) := rfl
    rw [hfw, ← hgv]; rfl⟩
  left_inv v := Subtype.ext ((permCongrMulEquiv h.vertexEquiv).symm_apply_apply _)
  right_inv v := Subtype.ext ((permCongrMulEquiv h.vertexEquiv).apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (Equiv.permCongr_mul h.vertexEquiv _ _)

/-- Induced isomorphism on `R_CE`. -/
noncomputable def IsMapIso.rCEEquiv (h : IsMapIso M₁ M₂ e) : M₁.R_CE ≃* M₂.R_CE where
  toFun x := ⟨(e.permCongr x.1.1, h.edgeEquiv.permCongr x.1.2), by
    rcases x.2 with ⟨g, hg⟩
    refine ⟨h.rubikEquiv g, Prod.ext ?_ ?_⟩
    · have h1 : g.1.1 = x.1.1 := congrArg Prod.fst hg
      change e.permCongr g.1.1 = e.permCongr x.1.1
      rw [h1]
    · have hge := congrArg Prod.snd hg
      ext q
      refine Quotient.inductionOn q fun y => ?_
      obtain ⟨d, rfl⟩ := e.surjective y
      have hge' := congrArg (fun p : Equiv.Perm M₁.Edge => p (M₁.edgeOf d)) hge
      rw [Equiv.permCongr_apply]
      change M₂.edgeOf (e.permCongr g.1.2 (e d)) =
        h.edgeEquiv (x.1.2 (h.edgeEquiv.symm (M₂.edgeOf (e d))))
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      have hsym : h.edgeEquiv.symm (M₂.edgeOf (e d)) = M₁.edgeOf d := by
        change M₁.edgeOf (e.symm (e d)) = M₁.edgeOf d; simp
      rw [hsym, ← hge']; rfl⟩
  invFun x := ⟨(e.symm.permCongr x.1.1, h.edgeEquiv.symm.permCongr x.1.2), by
    rcases x.2 with ⟨g, hg⟩
    refine ⟨h.rubikEquiv.symm g, Prod.ext ?_ ?_⟩
    · have h1 : g.1.1 = x.1.1 := congrArg Prod.fst hg
      change e.symm.permCongr g.1.1 = e.symm.permCongr x.1.1
      rw [h1]
    · have hge := congrArg Prod.snd hg
      ext q
      refine Quotient.inductionOn q fun d => ?_
      have hge' := congrArg (fun p : Equiv.Perm M₂.Edge => p (M₂.edgeOf (e d))) hge
      rw [Equiv.permCongr_apply]
      change M₁.edgeOf (e.symm.permCongr g.1.2 d) =
        h.edgeEquiv.symm (x.1.2 (h.edgeEquiv (M₁.edgeOf d)))
      rw [Equiv.permCongr_apply]
      have hfw : h.edgeEquiv (M₁.edgeOf d) = M₂.edgeOf (e d) := rfl
      rw [hfw, ← hge']; rfl⟩
  left_inv x := Subtype.ext (Prod.ext ((permCongrMulEquiv e).symm_apply_apply _)
    ((permCongrMulEquiv h.edgeEquiv).symm_apply_apply _))
  right_inv x := Subtype.ext (Prod.ext ((permCongrMulEquiv e).apply_symm_apply _)
    ((permCongrMulEquiv h.edgeEquiv).apply_symm_apply _))
  map_mul' _ _ := Subtype.ext (Prod.ext (Equiv.permCongr_mul e _ _)
    (Equiv.permCongr_mul h.edgeEquiv _ _))

/-- Induced isomorphism on `R_C`. -/
noncomputable def IsMapIso.rCEquiv (h : IsMapIso M₁ M₂ e) : M₁.R_C ≃* M₂.R_C where
  toFun x := ⟨e.permCongr x.1, by
    rcases x.2 with ⟨g, hg⟩
    have hg' : g.1.1 = x.1 := hg
    refine ⟨h.rubikEquiv g, ?_⟩
    change e.permCongr g.1.1 = e.permCongr x.1
    rw [hg']⟩
  invFun x := ⟨e.symm.permCongr x.1, by
    rcases x.2 with ⟨g, hg⟩
    have hg' : g.1.1 = x.1 := hg
    refine ⟨h.rubikEquiv.symm g, ?_⟩
    change e.symm.permCongr g.1.1 = e.symm.permCongr x.1
    rw [hg']⟩
  left_inv x := Subtype.ext ((permCongrMulEquiv e).symm_apply_apply _)
  right_inv x := Subtype.ext ((permCongrMulEquiv e).apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (Equiv.permCongr_mul e _ _)

/-- Induced isomorphism on `H₁`. -/
noncomputable def IsMapIso.h1Equiv (h : IsMapIso M₁ M₂ e) : M₁.H₁ ≃* M₂.H₁ where
  toFun x := ⟨h.rubikEquiv x.1, by
    have hx : M₁.projCE x.1 = 1 := x.2
    have hfst : x.1.1.1 = 1 := congrArg Prod.fst hx
    have hsnd : (M₁.projCE x.1).2 = 1 := congrArg Prod.snd hx
    change M₂.projCE (h.rubikEquiv x.1) = 1
    refine Prod.ext (by change e.permCongr x.1.1.1 = 1; rw [hfst]; exact (permCongrMulEquiv e).map_one) ?_
    ext q
    refine Quotient.inductionOn q fun y => ?_
    obtain ⟨d, rfl⟩ := e.surjective y
    have h1 := congrArg (fun p : Equiv.Perm M₁.Edge => p (M₁.edgeOf d)) hsnd
    change M₂.edgeOf (e.permCongr x.1.1.2 (e d)) = M₂.edgeOf (e d)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact congrArg h.edgeEquiv h1⟩
  invFun x := ⟨h.rubikEquiv.symm x.1, by
    have hx : M₂.projCE x.1 = 1 := x.2
    have hfst : x.1.1.1 = 1 := congrArg Prod.fst hx
    have hsnd : (M₂.projCE x.1).2 = 1 := congrArg Prod.snd hx
    change M₁.projCE (h.rubikEquiv.symm x.1) = 1
    refine Prod.ext (by change e.symm.permCongr x.1.1.1 = 1; rw [hfst]; exact (permCongrMulEquiv e.symm).map_one) ?_
    ext q
    refine Quotient.inductionOn q fun d => ?_
    have h1 : M₂.edgeOf (x.1.1.2 (e d)) = M₂.edgeOf (e d) :=
      congrArg (fun p : Equiv.Perm M₂.Edge => p (M₂.edgeOf (e d))) hsnd
    change M₁.edgeOf (e.symm.permCongr x.1.1.2 d) = M₁.edgeOf d
    rw [Equiv.permCongr_apply]
    have h2 := congrArg h.edgeEquiv.symm h1
    change M₁.edgeOf (e.symm (x.1.1.2 (e d))) = M₁.edgeOf (e.symm (e d)) at h2
    simpa using h2⟩
  left_inv x := Subtype.ext (h.rubikEquiv.symm_apply_apply x.1)
  right_inv x := Subtype.ext (h.rubikEquiv.apply_symm_apply x.1)
  map_mul' _ _ := Subtype.ext (map_mul h.rubikEquiv _ _)

/-- Induced isomorphism on `H₂`. -/
noncomputable def IsMapIso.h2Equiv (h : IsMapIso M₁ M₂ e) : M₁.H₂ ≃* M₂.H₂ where
  toFun x := ⟨h.rCEEquiv x.1, by
    have hx : x.1.1.1 = 1 := congrArg Subtype.val x.2
    exact Subtype.ext (by change e.permCongr x.1.1.1 = 1; rw [hx]; exact (permCongrMulEquiv e).map_one)⟩
  invFun x := ⟨h.rCEEquiv.symm x.1, by
    have hx : x.1.1.1 = 1 := congrArg Subtype.val x.2
    exact Subtype.ext (by change e.symm.permCongr x.1.1.1 = 1; rw [hx]; exact (permCongrMulEquiv e.symm).map_one)⟩
  left_inv x := Subtype.ext (h.rCEEquiv.symm_apply_apply x.1)
  right_inv x := Subtype.ext (h.rCEEquiv.apply_symm_apply x.1)
  map_mul' _ _ := Subtype.ext (map_mul h.rCEEquiv _ _)

/-- Induced isomorphism on `H₃`. -/
noncomputable def IsMapIso.h3Equiv (h : IsMapIso M₁ M₂ e) : M₁.H₃ ≃* M₂.H₃ where
  toFun x := ⟨h.rCEquiv x.1, by
    have hx : (M₁.projC_to_V x.1).1 = 1 := congrArg Subtype.val x.2
    refine Subtype.ext (Equiv.Perm.ext fun q => Quotient.inductionOn q fun y => ?_)
    obtain ⟨d, rfl⟩ := e.surjective y
    have h1 := congrArg (fun p : Equiv.Perm M₁.Vertex => p (M₁.vertexOf d)) hx
    change M₂.vertexOf (e.permCongr x.1.1 (e d)) = M₂.vertexOf (e d)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact congrArg h.vertexEquiv h1⟩
  invFun x := ⟨h.rCEquiv.symm x.1, by
    have hx : (M₂.projC_to_V x.1).1 = 1 := congrArg Subtype.val x.2
    refine Subtype.ext (Equiv.Perm.ext fun q => Quotient.inductionOn q fun d => ?_)
    have h1 : M₂.vertexOf (x.1.1 (e d)) = M₂.vertexOf (e d) :=
      congrArg (fun p : Equiv.Perm M₂.Vertex => p (M₂.vertexOf (e d))) hx
    change M₁.vertexOf (e.symm.permCongr x.1.1 d) = M₁.vertexOf d
    rw [Equiv.permCongr_apply]
    have h2 := congrArg h.vertexEquiv.symm h1
    change M₁.vertexOf (e.symm (x.1.1 (e d))) = M₁.vertexOf (e.symm (e d)) at h2
    simpa using h2⟩
  left_inv x := Subtype.ext (h.rCEquiv.symm_apply_apply x.1)
  right_inv x := Subtype.ext (h.rCEquiv.apply_symm_apply x.1)
  map_mul' _ _ := Subtype.ext (map_mul h.rCEquiv _ _)

end MapIso

end RubikCubicMaps
