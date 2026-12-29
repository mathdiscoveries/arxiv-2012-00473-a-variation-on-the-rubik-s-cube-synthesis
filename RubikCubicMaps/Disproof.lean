/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RubikCubicMaps.ThreeFace
public import Mathlib.Data.Fintype.Perm

/-! # Unconditional Disproof of Dutour Sikirić's Conjecture 1 (First Law of Cubology) -/

@[expose] public section

namespace RubikCubicMaps

open Classical

/-! ## Generic Map Transport Along a Dart Bijection -/

/-- Transport an `OrientedCubicMap` along a dart bijection `e : D₁ ≃ D₂`. -/
def transportMap {D₁ D₂ : Type} [Fintype D₁] [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂]
    (M : OrientedCubicMap D₂) (e : D₁ ≃ D₂) : OrientedCubicMap D₁ where
  rev := e.symm.permCongr M.rev
  faceNext := e.symm.permCongr M.faceNext
  nonempty := ⟨e.symm M.nonempty.some⟩
  rev_sq := by
    change (permCongrMulEquiv e.symm) M.rev * (permCongrMulEquiv e.symm) M.rev = 1
    rw [← map_mul, M.rev_sq, map_one]
  rev_ne := fun d h => M.rev_ne (e d) (by
    have h' := congrArg e h
    simpa [Equiv.permCongr_apply] using h')
  faceNext_ne := fun d h => M.faceNext_ne (e d) (by
    have h' := congrArg e h
    simpa [Equiv.permCongr_apply] using h')
  rot_cube := by
    change ((permCongrMulEquiv e.symm) M.faceNext * (permCongrMulEquiv e.symm) M.rev) ^ 3 = 1
    rw [← map_mul, ← map_pow, M.rot_cube, map_one]
  rot_ne := fun d h => M.rot_ne (e d) (by
    have h' := congrArg e h
    simpa [Equiv.permCongr_apply] using h')
  connected := by
    intro d₁ d₂
    rcases M.connected (e d₁) (e d₂) with ⟨g, hg, hgd⟩
    let φ := permCongrMulEquiv e.symm
    have hmem : φ g ∈ Subgroup.closure
        ({e.symm.permCongr M.rev, e.symm.permCongr M.faceNext} : Set (Equiv.Perm D₁)) := by
      clear hgd
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact Subgroup.subset_closure (by simp [φ, permCongrMulEquiv])
        · exact Subgroup.subset_closure (by simp [φ, permCongrMulEquiv])
      | one => rw [map_one]; exact Subgroup.one_mem _
      | mul x y _ _ ihx ihy => rw [map_mul]; exact Subgroup.mul_mem _ ihx ihy
      | inv x _ ihx => rw [map_inv]; exact Subgroup.inv_mem _ ihx
    refine ⟨φ g, hmem, ?_⟩
    apply e.injective
    simpa [φ, permCongrMulEquiv, Equiv.permCongr_apply] using hgd
  distinct_vertex_face := by
    intro d₁ d₂ ⟨i, hi⟩ ⟨n, hn⟩
    have hrot : (e.symm.permCongr M.faceNext * e.symm.permCongr M.rev) ^ i.val =
        e.symm.permCongr ((M.faceNext * M.rev) ^ i.val) := by
      change ((permCongrMulEquiv e.symm) M.faceNext * (permCongrMulEquiv e.symm) M.rev) ^ i.val =
        (permCongrMulEquiv e.symm) ((M.faceNext * M.rev) ^ i.val)
      rw [← map_mul, ← map_pow]
    have hfn : (e.symm.permCongr M.faceNext) ^ n = e.symm.permCongr (M.faceNext ^ n) := by
      change ((permCongrMulEquiv e.symm) M.faceNext) ^ n = (permCongrMulEquiv e.symm) (M.faceNext ^ n)
      exact (map_zpow (permCongrMulEquiv e.symm) M.faceNext n).symm
    apply e.injective
    apply M.distinct_vertex_face (e d₁) (e d₂)
    · refine ⟨i, ?_⟩
      have h' := congrArg e hi
      rw [hrot] at h'
      simpa [Equiv.permCongr_apply] using h'
    · refine ⟨n, ?_⟩
      have h' := congrArg e hn
      rw [hfn] at h'
      simpa [Equiv.permCongr_apply] using h'
  distinct_edge_face := by
    intro d n h
    have hfn : (e.symm.permCongr M.faceNext) ^ n = e.symm.permCongr (M.faceNext ^ n) := by
      change ((permCongrMulEquiv e.symm) M.faceNext) ^ n = (permCongrMulEquiv e.symm) (M.faceNext ^ n)
      exact (map_zpow (permCongrMulEquiv e.symm) M.faceNext n).symm
    apply M.distinct_edge_face (e d) n
    have h' := congrArg e h
    rw [hfn] at h'
    simpa [Equiv.permCongr_apply] using h'

lemma transportMap_isMapIso {D₁ D₂ : Type} [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂] (M : OrientedCubicMap D₂) (e : D₁ ≃ D₂) :
    IsMapIso (transportMap M e) M e := by
  constructor
  · intro d; simp [transportMap, Equiv.permCongr_apply]
  · intro d; simp [transportMap, Equiv.permCongr_apply]

/-! ## Cardinality of `alternatingGroup α` for `2 ≤ |α|` -/

lemma card_alternatingGroup_mul_two {α : Type*} [Fintype α] [DecidableEq α]
    (h2 : 2 ≤ Fintype.card α) :
    Nat.card (alternatingGroup α) * 2 = Nat.factorial (Fintype.card α) := by
  have hsurj : Function.Surjective (signMod2Hom α) := by
    intro y
    have h12 : ∃ x₁ x₂ : α, x₁ ≠ x₂ := Fintype.one_lt_card_iff.mp (by omega)
    rcases h12 with ⟨x₁, x₂, hne⟩
    have hy : Multiplicative.toAdd y = 0 ∨ Multiplicative.toAdd y = 1 := by
      generalize Multiplicative.toAdd y = t
      fin_cases t
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hy with h0 | h1
    · refine ⟨1, ?_⟩
      rw [map_one]
      exact Multiplicative.toAdd.injective h0.symm
    · refine ⟨Equiv.swap x₁ x₂, ?_⟩
      have hsg : Equiv.Perm.sign (Equiv.swap x₁ x₂) = -1 := Equiv.Perm.sign_swap hne
      apply Multiplicative.toAdd.injective
      change (if Equiv.Perm.sign (Equiv.swap x₁ x₂) = 1 then (0 : ZMod 2) else 1) =
        Multiplicative.toAdd y
      rw [hsg, h1]; simp
  have hker : (signMod2Hom α).ker = alternatingGroup α := by
    ext σ; exact signMod2_eq_one_iff σ
  have heq := QuotientGroup.quotientKerEquivOfSurjective (signMod2Hom α) hsurj
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (signMod2Hom α).ker
  rw [Nat.card_congr heq.toEquiv, hker] at hlag
  have hdom : Nat.card (Equiv.Perm α) = Nat.factorial (Fintype.card α) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  have hcod : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  rw [hdom, hcod] at hlag
  linarith

/-! ## Part 1: Three-Face Counterexample (`k = 3`, `N = 18`, `v = 6`, `e = 9`, `f = 3`) -/

lemma disproof_three_faces :
    ∃ (N : ℕ) (M : OrientedCubicMap (Fin N)),
      Nat.card M.Face = 3 ∧
      ¬ Nonempty (M.H₁ ≃* (Fin (Nat.card M.Edge - 1) → Multiplicative (ZMod 2))) ∧
      ¬ Nonempty (M.H₂ ≃* alternatingGroup M.Edge) ∧
      ¬ Nonempty (M.H₃ ≃* (Fin (Nat.card M.Vertex - 1) → Multiplicative (ZMod 3))) ∧
      ¬ Nonempty (M.R_V ≃* alternatingGroup M.Vertex) ∧
      ¬ Nonempty (M.R_V ≃* Equiv.Perm M.Vertex) ∧
      ¬ FirstLawOfCubology M := by
  let a : Equiv.Perm (Fin 3) := rhoFin3
  let b : Equiv.Perm (Fin 3) := rhoFin3⁻¹
  have ha : IsFullCycle a := fun x y => by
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
  have hb : IsFullCycle b := isFullCycle_inv ha
  have hba : IsFullCycle (b⁻¹ * a) := fun x y => by
    have heq : b⁻¹ * a = rhoFin3 ^ 2 := by decide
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
  have hk : Odd 3 := ⟨1, rfl⟩
  let M₀ := mkThreeFaceMap 3 hk a b ha hb hba
  have hcard18 : Fintype.card (Fin 2 × Fin 3 × Fin 3) = 18 := by decide
  let e18 : Fin 18 ≃ Fin 2 × Fin 3 × Fin 3 := (Fintype.equivFinOfCardEq hcard18).symm
  let M := transportMap M₀ e18
  have hiso : IsMapIso M M₀ e18 := transportMap_isMapIso M₀ e18
  have hf3 : Nat.card M.Face = 3 := by
    rw [Nat.card_congr hiso.faceEquiv, mkThreeFaceMap_card_face]
  have hcardD : Nat.card (Fin 18) = 18 := Nat.card_fin 18
  have hcardV : Nat.card M.Vertex = 6 := by
    have h := M.card_darts_eq_three_mul_vertex; rw [hcardD] at h; omega
  have hcardE : Nat.card M.Edge = 9 := by
    have h := M.card_darts_eq_two_mul_edge; rw [hcardD] at h; omega
  -- Compute |G| = 3 for G = ⟨rhoFin3, rhoFin3⁻¹⟩ = alternatingGroup (Fin 3)
  set G := tfG a b
  have hG_eq : G = alternatingGroup (Fin 3) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      change x ∈ alternatingGroup (Fin 3)
      rcases hx with rfl | rfl <;> (rw [Equiv.Perm.mem_alternatingGroup]; decide)
    · intro x hx
      have hsg := Equiv.Perm.mem_alternatingGroup.mp hx
      have hall : ∀ p : Equiv.Perm (Fin 3),
          Equiv.Perm.sign p = 1 → p = 1 ∨ p = a ∨ p = b := by decide
      rcases hall x hsg with rfl | rfl | rfl
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
  have hcardG : Nat.card G = 3 := by
    rw [hG_eq, ← Nat.card_congr rhoZMod3Equiv.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  classical
  have hH1 : Nat.card M.H₁ = 4 := by
    rw [Nat.card_congr hiso.h1Equiv.toEquiv, Nat.card_congr (tfMap_h1Equiv hk ha hb hba).toEquiv,
      card_ZeroSum]
    decide
  have hH2_le : Nat.card M.H₂ ≤ 27 := by
    rw [Nat.card_congr hiso.h2Equiv.toEquiv, Nat.card_congr (tfMap_h2Equiv hk ha hb hba).toEquiv]
    have h1 := card_AbelianizationZeroSum (Fin 3) G
    rw [Fintype.card_fin, hcardG] at h1
    have hfinAb : Finite (Abelianization G) := Finite.of_surjective _ QuotientGroup.mk_surjective
    have hpos : 0 < Nat.card (Abelianization G) :=
      Nat.card_pos_iff.mpr ⟨⟨1⟩, hfinAb⟩
    nlinarith
  have hH3_le : Nat.card M.H₃ ≤ 3 := by
    rw [Nat.card_congr hiso.h3Equiv.toEquiv]
    rcases (tfMap_h3_iso hk ha hb hba).1 with ⟨e3⟩
    rw [Nat.card_congr e3.toEquiv]
    classical
    by_cases hχ : ∃ χ : G →* Multiplicative (ZMod 3),
        χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 ∧
        χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1)
    · have hδ : (if ∃ χ : G →* Multiplicative (ZMod 3),
          χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 ∧
          χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1)
          then 1 else 3) = 1 := by simp only [hχ, ↓reduceIte]
      have hcard1 : Nat.card (Multiplicative (ZMod 1)) = 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
      have hcard := congrArg (fun n => Nat.card (Multiplicative (ZMod n))) hδ
      rw [hcard, hcard1]; omega
    · have hδ : (if ∃ χ : G →* Multiplicative (ZMod 3),
          χ ⟨a, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd 1 ∧
          χ ⟨b, Subgroup.subset_closure (by simp)⟩ = Multiplicative.ofAdd (-1)
          then 1 else 3) = 3 := by simp only [hχ, ↓reduceIte]
      have hcard3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
      have hcard := congrArg (fun n => Nat.card (Multiplicative (ZMod n))) hδ
      rw [hcard, hcard3]
  have hRV : Nat.card M.R_V = 18 := by
    rw [Nat.card_congr hiso.rVEquiv.toEquiv, Nat.card_congr (tfMap_rVEquiv hk ha hb hba).toEquiv]
    let eSDP : ((Fin 2 → G) ⋊[permActFull (Fin 2) G] Equiv.Perm (Fin 2)) ≃
        (Fin 2 → G) × Equiv.Perm (Fin 2) :=
      { toFun := fun x => (x.left, x.right)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eSDP, Nat.card_prod]
    have h1 : Nat.card (Fin 2 → G) = 9 := by
      let : Fintype G := Fintype.ofFinite G
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        ← Nat.card_eq_fintype_card, hcardG]
      decide
    have h2 : Nat.card (Equiv.Perm (Fin 2)) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    rw [h1, h2]
  have hnotH1 : ¬ Nonempty (M.H₁ ≃* (Fin (Nat.card M.Edge - 1) → Multiplicative (ZMod 2))) := by
    rintro ⟨e⟩
    have hc := Nat.card_congr e.toEquiv
    rw [hH1, hcardE, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_congr Multiplicative.toAdd, ZMod.card] at hc
    omega
  have hnotH2 : ¬ Nonempty (M.H₂ ≃* alternatingGroup M.Edge) := by
    rintro ⟨e⟩
    have hc := Nat.card_congr e.toEquiv
    have hE9 : Fintype.card M.Edge = 9 := by rwa [Nat.card_eq_fintype_card] at hcardE
    have hA := card_alternatingGroup_mul_two (α := M.Edge) (by omega)
    rw [hE9] at hA
    have h9 : Nat.factorial 9 = 362880 := by decide
    omega
  have hnotH3 : ¬ Nonempty (M.H₃ ≃* (Fin (Nat.card M.Vertex - 1) → Multiplicative (ZMod 3))) := by
    rintro ⟨e⟩
    have hc := Nat.card_congr e.toEquiv
    rw [hcardV] at hc
    simp only [Nat.card_eq_fintype_card] at hc hH3_le
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr Multiplicative.toAdd, ZMod.card] at hc
    omega
  have hnotRV_A : ¬ Nonempty (M.R_V ≃* alternatingGroup M.Vertex) := by
    rintro ⟨e⟩
    have hc := Nat.card_congr e.toEquiv
    have hV6 : Fintype.card M.Vertex = 6 := by rwa [Nat.card_eq_fintype_card] at hcardV
    have hA := card_alternatingGroup_mul_two (α := M.Vertex) (by omega)
    rw [hV6] at hA
    have h6 : Nat.factorial 6 = 720 := by decide
    omega
  have hnotRV_S : ¬ Nonempty (M.R_V ≃* Equiv.Perm M.Vertex) := by
    rintro ⟨e⟩
    have hc := Nat.card_congr e.toEquiv
    have hV6 : Fintype.card M.Vertex = 6 := by rwa [Nat.card_eq_fintype_card] at hcardV
    rw [hRV, Nat.card_eq_fintype_card, Fintype.card_perm, hV6] at hc
    have h6 : Nat.factorial 6 = 720 := by decide
    omega
  exact ⟨18, M, hf3, hnotH1, hnotH2, hnotH3, hnotRV_A, hnotRV_S, fun h => hnotH1 h.1⟩

/-! ## Part 2: Four-Face Counterexample (24-Dart Degree-2 Tetrahedron Cover, `v = 8`, `e = 12`, `f = 4`) -/

/-- Oriented darts `(u, v)` (`u ≠ v`) of the base tetrahedron (`12` darts). -/
abbrev TetDart := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}

/-- Cyclic rotation of the neighbor `v` around vertex `u` in the oriented tetrahedron. -/
def tetRotTarget (u v : Fin 4) : Fin 4 :=
  match u.val, v.val with
  | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 1
  | 1, 0 => 3 | 1, 3 => 2 | 1, 2 => 0
  | 2, 0 => 1 | 2, 1 => 3 | 2, 3 => 0
  | 3, 0 => 2 | 3, 2 => 1 | 3, 1 => 0
  | _, _ => v

/-- Unique vertex of the tetrahedron missing from the left face of directed edge `(u, v)`. -/
def tetMissingVertex (u v : Fin 4) : Fin 4 :=
  match u.val, v.val with
  | 0, 1 => 2 | 1, 3 => 2 | 3, 0 => 2
  | 0, 2 => 3 | 2, 1 => 3 | 1, 0 => 3
  | 0, 3 => 1 | 3, 2 => 1 | 2, 0 => 1
  | 1, 2 => 0 | 2, 3 => 0 | 3, 1 => 0
  | _, _ => 0

/-- Sheet-flip twist (`1` on the opposite edge matching `{0,1}, {2,3}`, `0` on the other 4 edges). -/
def tetCovTwist (u v : Fin 4) : Fin 2 :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 1 else 0

/-- Reversal permutation on the 24-dart degree-2 cover `Fin 2 × TetDart`. -/
def tetCovRev : Equiv.Perm (Fin 2 × TetDart) where
  toFun := fun ⟨s, ⟨⟨u, v⟩, h⟩⟩ => ⟨s + tetCovTwist u v, ⟨⟨v, u⟩, h.symm⟩⟩
  invFun := fun ⟨s, ⟨⟨u, v⟩, h⟩⟩ => ⟨s + tetCovTwist u v, ⟨⟨v, u⟩, h.symm⟩⟩
  left_inv := by decide
  right_inv := by decide

/-- Vertex rotation permutation on `Fin 2 × TetDart` (sheet fixed at each vertex). -/
def tetCovRot : Equiv.Perm (Fin 2 × TetDart) where
  toFun := fun ⟨s, ⟨⟨u, v⟩, h⟩⟩ =>
    ⟨s, ⟨⟨u, tetRotTarget u v⟩, by revert u v h; decide⟩⟩
  invFun := fun ⟨s, ⟨⟨u, v⟩, h⟩⟩ =>
    ⟨s, ⟨⟨u, tetRotTarget u (tetRotTarget u v)⟩, by revert u v h; decide⟩⟩
  left_inv := by decide
  right_inv := by decide

/-- Facial succession `faceNext = rot * rev` on `Fin 2 × TetDart`. -/
def tetCovFaceNext : Equiv.Perm (Fin 2 × TetDart) := tetCovRot * tetCovRev

/-- Fixed-point-free deck involution swapping sheets `0` and `1`. -/
def tetCovDeck : Equiv.Perm (Fin 2 × TetDart) where
  toFun := fun ⟨s, d⟩ => ⟨1 - s, d⟩
  invFun := fun ⟨s, d⟩ => ⟨1 - s, d⟩
  left_inv := by decide
  right_inv := by decide

/-- The 24-dart degree-2 covering map of the tetrahedron (`v = 8`, `e = 12`, `f = 4`, all faces 6-cycles). -/
def tetCovMap : OrientedCubicMap (Fin 2 × TetDart) where
  rev := tetCovRev
  faceNext := tetCovFaceNext
  nonempty := ⟨(0, ⟨(0, 1), by decide⟩)⟩
  rev_sq := by decide
  rev_ne := by decide
  faceNext_ne := by decide
  rot_cube := by
    have hrot : tetCovFaceNext * tetCovRev = tetCovRot := by decide
    rw [hrot]; decide
  rot_ne := by
    have hrot : tetCovFaceNext * tetCovRev = tetCovRot := by decide
    rw [hrot]; decide
  connected := by
    set H := Subgroup.closure ({tetCovRev, tetCovFaceNext} : Set (Equiv.Perm (Fin 2 × TetDart)))
    have hrev : tetCovRev ∈ H := Subgroup.subset_closure (by simp)
    have hfn : tetCovFaceNext ∈ H := Subgroup.subset_closure (by simp)
    have hrot : tetCovRot ∈ H := by
      have : tetCovRot = tetCovFaceNext * tetCovRev := by decide
      rw [this]; exact Subgroup.mul_mem _ hfn hrev
    -- Show every dart can reach the base dart d₀ = (0, ⟨(0, 1), _⟩) via words in {rev, rot}
    let d₀ : Fin 2 × TetDart := (0, ⟨(0, 1), by decide⟩)
    -- Every dart at the same vertex (s, u) is linked by powers of tetCovRot
    have hsame_v : ∀ (s : Fin 2) (u v₁ v₂ : Fin 4) (h₁ : u ≠ v₁) (h₂ : u ≠ v₂),
        ∃ g ∈ H, g (s, ⟨(u, v₁), h₁⟩) = (s, ⟨(u, v₂), h₂⟩) := by
      have h3 : ∀ (s : Fin 2) (d₁ d₂ : TetDart), d₁.1.1 = d₂.1.1 →
          (s, d₂) = (s, d₁) ∨ (s, d₂) = tetCovRot (s, d₁) ∨
          (s, d₂) = (tetCovRot * tetCovRot) (s, d₁) := by decide
      intro s u v₁ v₂ h₁ h₂
      rcases h3 s ⟨(u, v₁), h₁⟩ ⟨(u, v₂), h₂⟩ rfl with h | h | h
      · exact ⟨1, Subgroup.one_mem _, h.symm⟩
      · exact ⟨tetCovRot, hrot, h.symm⟩
      · exact ⟨tetCovRot * tetCovRot, Subgroup.mul_mem _ hrot hrot, h.symm⟩
    -- Reach each vertex (s, u) from d₀ using rotations and at most three reversals.
    have hreach_v : ∀ (s : Fin 2) (u : Fin 4), ∃ (d : TetDart) (g : Equiv.Perm (Fin 2 × TetDart)),
        d.1.1 = u ∧ g ∈ H ∧ g d₀ = (s, d) := by
      intro s u
      have hfin2 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
      have hfin4 : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by fin_cases u <;> simp
      rcases hfin2 with rfl | rfl <;> rcases hfin4 with rfl | rfl | rfl | rfl
      · exact ⟨⟨(0, 1), by decide⟩, 1, rfl, Subgroup.one_mem _, rfl⟩
      · -- (0,0) -> (0,2) via rot, rev -> (0,2,0) -> rot -> (0,2,1) -> rev -> (0,1,2)
        refine ⟨⟨(1, 2), by decide⟩, tetCovRev * tetCovRot * tetCovRev * tetCovRot, rfl,
          Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hrev hrot) hrev) hrot, by decide⟩
      · -- (0,0,1) -> rot -> (0,0,2) -> rev -> (0,2,0)
        refine ⟨⟨(2, 0), by decide⟩, tetCovRev * tetCovRot, rfl,
          Subgroup.mul_mem _ hrev hrot, by decide⟩
      · -- (0,0,1) -> rot² -> (0,0,3) -> rev -> (0,3,0)
        refine ⟨⟨(3, 0), by decide⟩, tetCovRev * (tetCovRot * tetCovRot), rfl,
          Subgroup.mul_mem _ hrev (Subgroup.mul_mem _ hrot hrot), by decide⟩
      · -- (0,1,2) -> rot -> (0,1,0) -> rev -> (1,0,1)
        refine ⟨⟨(0, 1), by decide⟩,
          tetCovRev * tetCovRot * (tetCovRev * tetCovRot * tetCovRev * tetCovRot), rfl,
          Subgroup.mul_mem _ (Subgroup.mul_mem _ hrev hrot)
            (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hrev hrot) hrev) hrot),
          by decide⟩
      · -- (0,0,1) -> rev -> (1,1,0)
        refine ⟨⟨(1, 0), by decide⟩, tetCovRev, rfl, hrev, by decide⟩
      · -- (1,1,0) -> rot² -> (1,1,2) -> rev -> (1,2,1)
        refine ⟨⟨(2, 1), by decide⟩, tetCovRev * (tetCovRot * tetCovRot) * tetCovRev, rfl,
          Subgroup.mul_mem _ (Subgroup.mul_mem _ hrev (Subgroup.mul_mem _ hrot hrot)) hrev,
          by decide⟩
      · -- (1,1,0) -> rot -> (1,1,3) -> rev -> (1,3,1)
        refine ⟨⟨(3, 1), by decide⟩, tetCovRev * tetCovRot * tetCovRev, rfl,
          Subgroup.mul_mem _ (Subgroup.mul_mem _ hrev hrot) hrev, by decide⟩
    have hfrom0 : ∀ x : Fin 2 × TetDart, ∃ g ∈ H, g d₀ = x := by
      rintro ⟨s, ⟨⟨u, v⟩, huv⟩⟩
      rcases hreach_v s u with ⟨⟨⟨u', v'⟩, huv'⟩, g₁, hu', hg₁, h1⟩
      dsimp only at hu'
      subst u'
      rcases hsame_v s u v' v huv' huv with ⟨g₂, hg₂, h2⟩
      exact ⟨g₂ * g₁, Subgroup.mul_mem _ hg₂ hg₁, by rw [Equiv.Perm.mul_apply, h1, h2]⟩
    intro x y
    rcases hfrom0 x with ⟨g₁, hg₁, h1⟩
    rcases hfrom0 y with ⟨g₂, hg₂, h2⟩
    refine ⟨g₂ * g₁⁻¹, Subgroup.mul_mem _ hg₂ (Subgroup.inv_mem _ hg₁), ?_⟩
    rw [Equiv.Perm.mul_apply, ← h1, show g₁⁻¹ (g₁ d₀) = d₀ from by
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl, h2]
  distinct_vertex_face := by
    have hrot : tetCovFaceNext * tetCovRev = tetCovRot := by decide
    have hfn6 : tetCovFaceNext ^ (6 : ℤ) = 1 := by
      change tetCovFaceNext ^ (6 : ℕ) = 1; decide
    have hdec1 : ∀ (d : Fin 2 × TetDart) (m : Fin 6),
        (tetCovFaceNext ^ m.val) d ≠ tetCovRot d := by decide
    have hdec2 : ∀ (d : Fin 2 × TetDart) (m : Fin 6),
        (tetCovFaceNext ^ m.val) d ≠ (tetCovRot * tetCovRot) d := by decide
    intro d₁ d₂ ⟨i, hi⟩ ⟨n, hn⟩
    rw [hrot] at hi
    let r : ℕ := (n % (6 : ℤ)).toNat
    have hr_lt : r < 6 := by
      have h1 : 0 ≤ n % (6 : ℤ) := Int.emod_nonneg n (by omega)
      have h2 : n % (6 : ℤ) < 6 := Int.emod_lt_of_pos n (by omega)
      omega
    have hdiv : n = 6 * (n / 6) + (r : ℤ) := by
      have h1 := Int.mul_ediv_add_emod n 6
      have h2 : 0 ≤ n % (6 : ℤ) := Int.emod_nonneg n (by omega)
      have h3 : (r : ℤ) = n % (6 : ℤ) := Int.toNat_of_nonneg h2
      omega
    have hpow : tetCovFaceNext ^ n = tetCovFaceNext ^ r := by
      rw [hdiv, zpow_add, zpow_mul, hfn6, one_zpow, one_mul, zpow_natCast]
    rw [hpow] at hn
    fin_cases i
    · exact hi
    · exact absurd (hn.trans hi.symm) (hdec1 d₁ ⟨r, hr_lt⟩)
    · rw [pow_two] at hi
      exact absurd (hn.trans hi.symm) (hdec2 d₁ ⟨r, hr_lt⟩)
  distinct_edge_face := by
    have hfn6 : tetCovFaceNext ^ (6 : ℤ) = 1 := by
      change tetCovFaceNext ^ (6 : ℕ) = 1; decide
    have hdec : ∀ (d : Fin 2 × TetDart) (m : Fin 6),
        (tetCovFaceNext ^ m.val) d ≠ tetCovRev d := by decide
    intro d n h
    let r : ℕ := (n % (6 : ℤ)).toNat
    have hr_lt : r < 6 := by
      have h1 : 0 ≤ n % (6 : ℤ) := Int.emod_nonneg n (by omega)
      have h2 : n % (6 : ℤ) < 6 := Int.emod_lt_of_pos n (by omega)
      omega
    have hdiv : n = 6 * (n / 6) + (r : ℤ) := by
      have h1 := Int.mul_ediv_add_emod n 6
      have h2 : 0 ≤ n % (6 : ℤ) := Int.emod_nonneg n (by omega)
      have h3 : (r : ℤ) = n % (6 : ℤ) := Int.toNat_of_nonneg h2
      omega
    have hpow : tetCovFaceNext ^ n = tetCovFaceNext ^ r := by
      rw [hdiv, zpow_add, zpow_mul, hfn6, one_zpow, one_mul, zpow_natCast]
    rw [hpow] at h
    exact hdec d ⟨r, hr_lt⟩ h

lemma tetCovMap_faceOf_deck (d : Fin 2 × TetDart) :
    tetCovMap.faceOf (tetCovDeck d) = tetCovMap.faceOf d := by
  rw [tetCovMap.faceOf_eq_iff]
  have h3 : ∀ x : Fin 2 × TetDart, (tetCovFaceNext ^ (3 : ℕ)) (tetCovDeck x) = x := by decide
  exact ⟨3, h3 d⟩

lemma tetCovMap_deck_comm_rubik (g : Equiv.Perm (Fin 2 × TetDart) × Equiv.Perm (Fin 2 × TetDart))
    (hg : g ∈ tetCovMap.rubikGroup) :
    (∀ d, g.1 (tetCovDeck d) = tetCovDeck (g.1 d)) ∧
    (∀ d, g.2 (tetCovDeck d) = tetCovDeck (g.2 d)) := by
  have hdeck_rev : ∀ d, tetCovMap.rev (tetCovDeck d) = tetCovDeck (tetCovMap.rev d) := by decide
  have hdeck_fn : ∀ d, tetCovMap.faceNext (tetCovDeck d) = tetCovDeck (tetCovMap.faceNext d) := by decide
  have hdeck_rot : ∀ d, tetCovMap.rot (tetCovDeck d) = tetCovDeck (tetCovMap.rot d) := by
    intro d; change tetCovMap.faceNext (tetCovMap.rev (tetCovDeck d)) = _; rw [hdeck_rev, hdeck_fn]; rfl
  have hdeck_rot_symm : ∀ d, tetCovMap.rot.symm (tetCovDeck d) = tetCovDeck (tetCovMap.rot.symm d) := by
    intro d; apply tetCovMap.rot.injective
    rw [Equiv.apply_symm_apply, hdeck_rot, Equiv.apply_symm_apply]
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨F, rfl⟩
    constructor
    · intro d
      change tetCovMap.turnCornerFn F (tetCovDeck d) = tetCovDeck (tetCovMap.turnCornerFn F d)
      unfold OrientedCubicMap.turnCornerFn
      rw [tetCovMap_faceOf_deck, hdeck_rot_symm, tetCovMap_faceOf_deck, hdeck_rot, tetCovMap_faceOf_deck]
      by_cases c0 : tetCovMap.faceOf d = F
      · simp only [c0, ↓reduceIte, hdeck_fn]
      · by_cases c1 : tetCovMap.faceOf (tetCovMap.rot.symm d) = F
        · simp only [c0, c1, ↓reduceIte, hdeck_rot, hdeck_fn]
        · by_cases c2 : tetCovMap.faceOf (tetCovMap.rot d) = F
          · simp only [c0, c1, c2, ↓reduceIte, hdeck_rot_symm, hdeck_fn]
          · simp only [c0, c1, c2, ↓reduceIte]
    · intro d
      change tetCovMap.turnSideFn F (tetCovDeck d) = tetCovDeck (tetCovMap.turnSideFn F d)
      unfold OrientedCubicMap.turnSideFn
      rw [tetCovMap_faceOf_deck, hdeck_rev, tetCovMap_faceOf_deck]
      by_cases c0 : tetCovMap.faceOf d = F
      · simp only [c0, ↓reduceIte, hdeck_fn]
      · by_cases c1 : tetCovMap.faceOf (tetCovMap.rev d) = F
        · simp only [c0, c1, ↓reduceIte, hdeck_rev, hdeck_fn]
        · simp only [c0, c1, ↓reduceIte]
  | one => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | mul x y _ _ hx hy => exact ⟨fun d => by simp [hx.1, hy.1], fun d => by simp [hx.2, hy.2]⟩
  | inv x _ hx =>
    refine ⟨fun d => ?_, fun d => ?_⟩
    · apply x.1.injective; simpa using (hx.1 (x.1⁻¹ d)).symm
    · apply x.2.injective; simpa using (hx.2 (x.2⁻¹ d)).symm

/-- Upper bound on permutations of `Fin 2 × α` commuting with the sheet flip `(s, x) ↦ (1 - s, x)`. -/
lemma card_comm_sheetFlip_le {α : Type*} [Fintype α] [DecidableEq α]
    (S : Subgroup (Equiv.Perm (Fin 2 × α)))
    (hcomm : ∀ g ∈ S, ∀ s x, g (1 - s, x) = (1 - (g (s, x)).1, (g (s, x)).2)) :
    Nat.card S ≤ Nat.factorial (Fintype.card α) * 2 ^ Fintype.card α := by
  -- Every g ∈ S induces a permutation σ g : Perm α on the second coordinate and a flip vector Fin 2^α
  have hproj_eq : ∀ g ∈ S, ∀ s x, (g (s, x)).2 = (g (0, x)).2 := by
    intro g hg s x
    rcases (show s = 0 ∨ s = 1 from by fin_cases s <;> simp) with rfl | rfl
    · rfl
    · have := congrArg Prod.snd (hcomm g hg 0 x); simpa using this
  let toPair : S → Equiv.Perm α × (α → Fin 2) := fun g =>
    ({ toFun := fun x => (g.1 (0, x)).2
       invFun := fun y => (g.1⁻¹ (0, y)).2
       left_inv := fun x => by
         dsimp only
         have h1 := hproj_eq g.1⁻¹ (Subgroup.inv_mem _ g.2) (g.1 (0, x)).1 (g.1 (0, x)).2
         rw [← h1]
         have h2 : g.1⁻¹ (g.1 (0, x)) = (0, x) := by
           rw [← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
         exact congrArg Prod.snd h2
       right_inv := fun y => by
         dsimp only
         have h1 := hproj_eq g.1 g.2 (g.1⁻¹ (0, y)).1 (g.1⁻¹ (0, y)).2
         rw [← h1]
         have h2 : g.1 (g.1⁻¹ (0, y)) = (0, y) := by
           rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
         exact congrArg Prod.snd h2 },
     fun x => (g.1 (0, x)).1)
  have hinj : Function.Injective toPair := by
    intro g₁ g₂ h12
    apply Subtype.ext; apply Equiv.ext; rintro ⟨s, x⟩
    have hfst : (g₁.1 (0, x)).1 = (g₂.1 (0, x)).1 := congrFun (congrArg Prod.snd h12) x
    have hsnd : (g₁.1 (0, x)).2 = (g₂.1 (0, x)).2 :=
      congrArg (fun p : Equiv.Perm α => p x) (congrArg Prod.fst h12)
    have h0 : g₁.1 (0, x) = g₂.1 (0, x) := Prod.ext hfst hsnd
    rcases (show s = 0 ∨ s = 1 from by fin_cases s <;> simp) with rfl | rfl
    · exact h0
    · have h1 := hcomm g₁.1 g₁.2 0 x
      have h2 := hcomm g₂.1 g₂.2 0 x
      rw [h0] at h1
      simpa using h1.trans h2.symm
  have hle := Fintype.card_le_of_injective toPair hinj
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin] at hle
  rwa [Nat.card_eq_fintype_card]

lemma disproof_four_or_more_faces :
    ∃ (N : ℕ) (M : OrientedCubicMap (Fin N)),
      4 ≤ Nat.card M.Face ∧
      ¬ Nonempty (M.H₁ ≃* (Fin (Nat.card M.Edge - 1) → Multiplicative (ZMod 2))) ∧
      ¬ Nonempty (M.H₂ ≃* alternatingGroup M.Edge) ∧
      ¬ Nonempty (M.H₃ ≃* (Fin (Nat.card M.Vertex - 1) → Multiplicative (ZMod 3))) ∧
      ¬ Nonempty (M.R_V ≃* alternatingGroup M.Vertex) ∧
      ¬ Nonempty (M.R_V ≃* Equiv.Perm M.Vertex) ∧
      ¬ FirstLawOfCubology M := by
  let M₀ := tetCovMap
  have hcard24 : Fintype.card (Fin 2 × TetDart) = 24 := by decide
  let e24 : Fin 24 ≃ Fin 2 × TetDart := (Fintype.equivFinOfCardEq hcard24).symm
  let M := transportMap M₀ e24
  have hiso : IsMapIso M M₀ e24 := transportMap_isMapIso M₀ e24
  -- Vertex, edge, face counts: |V| = 8, |E| = 12, |F| = 4
  have hV_eq : ∀ d₁ d₂ : Fin 2 × TetDart,
      M₀.vertexOf d₁ = M₀.vertexOf d₂ ↔ d₁.1 = d₂.1 ∧ d₁.2.1.1 = d₂.2.1.1 := by
    intro d₁ d₂
    rw [M₀.vertexOf_eq_iff]
    have hrot : M₀.rot = tetCovRot := by decide
    rw [hrot]
    revert d₁ d₂; decide
  have hE_eq : ∀ d₁ d₂ : Fin 2 × TetDart,
      M₀.edgeOf d₁ = M₀.edgeOf d₂ ↔ d₁ = d₂ ∨ d₁ = tetCovRev d₂ := fun d₁ d₂ => by
    rw [eq_comm, M₀.edgeOf_eq_iff]; rfl
  have hF_eq : ∀ d₁ d₂ : Fin 2 × TetDart,
      M₀.faceOf d₁ = M₀.faceOf d₂ ↔
        tetMissingVertex d₁.2.1.1 d₁.2.1.2 = tetMissingVertex d₂.2.1.1 d₂.2.1.2 := by
    have hfn6 : tetCovFaceNext ^ (6 : ℤ) = 1 := by
      change tetCovFaceNext ^ (6 : ℕ) = 1; decide
    have hdec : ∀ d₁ d₂ : Fin 2 × TetDart,
        (∃ m : Fin 6, (tetCovFaceNext ^ m.val) d₁ = d₂) ↔
          tetMissingVertex d₁.2.1.1 d₁.2.1.2 = tetMissingVertex d₂.2.1.1 d₂.2.1.2 := by decide
    intro d₁ d₂
    rw [M₀.faceOf_eq_iff, ← hdec d₁ d₂]
    constructor
    · rintro ⟨n, hn⟩
      let r : ℕ := (n % (6 : ℤ)).toNat
      have hr_lt : r < 6 := by
        have h1 : 0 ≤ n % (6 : ℤ) := Int.emod_nonneg n (by omega)
        have h2 : n % (6 : ℤ) < 6 := Int.emod_lt_of_pos n (by omega)
        omega
      have hdiv : n = 6 * (n / 6) + (r : ℤ) := by
        have h1 := Int.mul_ediv_add_emod n 6
        have h2 : 0 ≤ n % (6 : ℤ) := Int.emod_nonneg n (by omega)
        have h3 : (r : ℤ) = n % (6 : ℤ) := Int.toNat_of_nonneg h2
        omega
      have hpow : tetCovFaceNext ^ n = tetCovFaceNext ^ r := by
        rw [hdiv, zpow_add, zpow_mul, hfn6, one_zpow, one_mul, zpow_natCast]
      exact ⟨⟨r, hr_lt⟩, by rwa [← hpow]⟩
    · rintro ⟨m, hm⟩
      refine ⟨m.val, ?_⟩
      change (tetCovFaceNext ^ (m.val : ℤ)) d₁ = d₂
      rw [zpow_natCast]; exact hm
  -- Explicit equivalences: M₀.Vertex ≃ Fin 2 × Fin 4, M₀.Edge ≃ Fin 2 × Fin 6, M₀.Face ≃ Fin 4
  let repV : Fin 4 → TetDart := fun u =>
    match u.val with
    | 0 => ⟨(0, 1), by decide⟩
    | 1 => ⟨(1, 0), by decide⟩
    | 2 => ⟨(2, 0), by decide⟩
    | _ => ⟨(3, 0), by decide⟩
  have hrepV : ∀ u : Fin 4, (repV u).1.1 = u := by decide
  let eV : M₀.Vertex ≃ Fin 2 × Fin 4 :=
    { toFun := Quotient.lift (fun d => (d.1, d.2.1.1)) (fun d₁ d₂ hrel => by
        have h := (hV_eq d₁ d₂).mp (Quotient.sound hrel); exact Prod.ext h.1 h.2)
      invFun := fun ⟨s, u⟩ => M₀.vertexOf (s, repV u)
      left_inv := fun v => Quotient.inductionOn v fun d => by
        change M₀.vertexOf (d.1, repV d.2.1.1) = M₀.vertexOf d
        rw [hV_eq]; exact ⟨rfl, hrepV d.2.1.1⟩
      right_inv := fun ⟨s, u⟩ => Prod.ext rfl (hrepV u) }
  let repE : Fin 6 → TetDart := fun j =>
    match j.val with
    | 0 => ⟨(0, 1), by decide⟩
    | 1 => ⟨(0, 2), by decide⟩
    | 2 => ⟨(0, 3), by decide⟩
    | 3 => ⟨(1, 2), by decide⟩
    | 4 => ⟨(1, 3), by decide⟩
    | _ => ⟨(2, 3), by decide⟩
  -- For any dart d, its edge is uniquely represented by (s', repE j) with (repE j) having u < v!
  let edgeCoord : Fin 2 × TetDart → Fin 2 × Fin 6 := fun ⟨s, ⟨⟨u, v⟩, _⟩⟩ =>
    let s' := if u < v then s else s + tetCovTwist u v
    let a := if u < v then u else v
    let b := if u < v then v else u
    let j : Fin 6 :=
      match a.val, b.val with
      | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2
      | 1, 2 => 3 | 1, 3 => 4 | _, _ => 5
    (s', j)
  have hedgeCoord_eq : ∀ d₁ d₂ : Fin 2 × TetDart,
      edgeCoord d₁ = edgeCoord d₂ ↔ d₁ = d₂ ∨ d₁ = tetCovRev d₂ := by decide
  have hedgeCoord_rep : ∀ s j, edgeCoord (s, repE j) = (s, j) := by decide
  have hedgeCoord_deck : ∀ d, edgeCoord (tetCovDeck d) =
      (1 - (edgeCoord d).1, (edgeCoord d).2) := by decide
  let eE : M₀.Edge ≃ Fin 2 × Fin 6 :=
    { toFun := Quotient.lift edgeCoord (fun d₁ d₂ hrel => by
        exact (hedgeCoord_eq d₁ d₂).mpr ((hE_eq d₁ d₂).mp (Quotient.sound hrel)))
      invFun := fun ⟨s, j⟩ => M₀.edgeOf (s, repE j)
      left_inv := fun e => Quotient.inductionOn e fun d => by
        change M₀.edgeOf ((edgeCoord d).1, repE (edgeCoord d).2) = M₀.edgeOf d
        rw [hE_eq, ← hedgeCoord_eq, hedgeCoord_rep]
      right_inv := fun ⟨s, j⟩ => hedgeCoord_rep s j }
  let repF : Fin 4 → Fin 2 × TetDart := fun m =>
    match m.val with
    | 0 => (0, ⟨(1, 2), by decide⟩)
    | 1 => (0, ⟨(0, 3), by decide⟩)
    | 2 => (0, ⟨(0, 1), by decide⟩)
    | _ => (0, ⟨(0, 2), by decide⟩)
  have hrepF : ∀ m : Fin 4, tetMissingVertex (repF m).2.1.1 (repF m).2.1.2 = m := by decide
  let eF : M₀.Face ≃ Fin 4 :=
    { toFun := Quotient.lift (fun d => tetMissingVertex d.2.1.1 d.2.1.2) (fun d₁ d₂ hrel =>
        (hF_eq d₁ d₂).mp (Quotient.sound hrel))
      invFun := fun m => M₀.faceOf (repF m)
      left_inv := fun F => Quotient.inductionOn F fun d => by
        change M₀.faceOf (repF (tetMissingVertex d.2.1.1 d.2.1.2)) = M₀.faceOf d
        rw [hF_eq, hrepF]
      right_inv := hrepF }
  have hcardF : Nat.card M.Face = 4 := by
    rw [Nat.card_congr hiso.faceEquiv, Nat.card_congr eF, Nat.card_fin]
  have hcardV : Nat.card M.Vertex = 8 := by
    rw [Nat.card_congr hiso.vertexEquiv, Nat.card_congr eV, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hcardE : Nat.card M.Edge = 12 := by
    rw [Nat.card_congr hiso.edgeEquiv, Nat.card_congr eE, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  classical
  -- Bound 1: |M.R_V| ≤ 24 * 16 = 384 (via deck commuting on eV : M₀.Vertex ≃ Fin 2 × Fin 4)
  have hRV_le : Nat.card M.R_V ≤ 384 := by
    rw [Nat.card_congr hiso.rVEquiv.toEquiv]
    let S := M₀.R_V.map (permCongrMulEquiv eV).toMonoidHom
    have hcard_eq : Nat.card M₀.R_V = Nat.card S :=
      Nat.card_congr (Equiv.ofBijective
        (fun x : M₀.R_V => (⟨(permCongrMulEquiv eV) x.1, ⟨x.1, x.2, rfl⟩⟩ : S))
        ⟨fun a b h => Subtype.ext ((permCongrMulEquiv eV).injective (congrArg Subtype.val h)),
         fun ⟨_, ⟨a, ha, rfl⟩⟩ => ⟨⟨a, ha⟩, rfl⟩⟩)
    rw [hcard_eq]
    have hcomm : ∀ p ∈ S, ∀ s u, p (1 - s, u) = (1 - (p (s, u)).1, (p (s, u)).2) := by
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩ s u
      have hdeck := (tetCovMap_deck_comm_rubik g.1 g.2).1 (s, repV u)
      change eV (M₀.projV g (eV.symm (1 - s, u))) =
        (1 - (eV (M₀.projV g (eV.symm (s, u)))).1, (eV (M₀.projV g (eV.symm (s, u)))).2)
      have hsym : eV.symm (1 - s, u) = M₀.vertexOf (tetCovDeck (s, repV u)) := rfl
      have hsym0 : eV.symm (s, u) = M₀.vertexOf (s, repV u) := rfl
      rw [hsym, hsym0]
      change eV (M₀.vertexOf (g.1.1 (tetCovDeck (s, repV u)))) =
        (1 - (eV (M₀.vertexOf (g.1.1 (s, repV u)))).1, (eV (M₀.vertexOf (g.1.1 (s, repV u)))).2)
      rw [hdeck]
      rfl
    have hle := card_comm_sheetFlip_le S hcomm
    rw [Fintype.card_fin] at hle
    have h384 : Nat.factorial 4 * 2 ^ 4 = 384 := by decide
    omega
  -- Bound 2: |M.H₂| ≤ 720 * 64 = 46080 (via deck commuting on eE : M₀.Edge ≃ Fin 2 × Fin 6)
  have hH2_le : Nat.card M.H₂ ≤ 46080 := by
    rw [Nat.card_congr hiso.h2Equiv.toEquiv]
    -- Project M₀.H₂ injectively to Perm M₀.Edge (since corners are fixed = 1), then conjugate by eE
    let toEdge : M₀.H₂ →* Equiv.Perm (Fin 2 × Fin 6) :=
      { toFun := fun h => eE.permCongr h.1.1.2
        map_one' := by change eE.permCongr 1 = 1; exact (permCongrMulEquiv eE).map_one
        map_mul' := fun a b => Equiv.permCongr_mul eE a.1.1.2 b.1.1.2 }
    have hinj : Function.Injective toEdge := by
      intro a b hab
      have h2 : a.1.1.2 = b.1.1.2 := (permCongrMulEquiv eE).injective hab
      have h1 : a.1.1.1 = b.1.1.1 := (congrArg Subtype.val a.2).trans (congrArg Subtype.val b.2).symm
      exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
    have hcard_eq : Nat.card M₀.H₂ = Nat.card toEdge.range :=
      Nat.card_congr (Equiv.ofBijective (fun x : M₀.H₂ => (⟨toEdge x, ⟨x, rfl⟩⟩ : toEdge.range))
        ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨_, ⟨a, rfl⟩⟩ => ⟨a, rfl⟩⟩)
    rw [hcard_eq]
    have hcomm : ∀ p ∈ toEdge.range, ∀ s j, p (1 - s, j) = (1 - (p (s, j)).1, (p (s, j)).2) := by
      rintro _ ⟨⟨⟨ce, ⟨g, hge⟩⟩, _⟩, rfl⟩ s j
      have hdeck := (tetCovMap_deck_comm_rubik g.1 g.2).2 (s, repE j)
      have hce2 : ce.2 = OrientedCubicMap.permOnQuot g.1.2
          (OrientedCubicMap.comm_zpowers (M₀.rubikGroup_comm g.1 g.2).2) := by
        rw [← hge]; rfl
      change eE (ce.2 (eE.symm (1 - s, j))) =
        (1 - (eE (ce.2 (eE.symm (s, j)))).1, (eE (ce.2 (eE.symm (s, j)))).2)
      rw [hce2]
      have hsym : eE.symm (1 - s, j) = M₀.edgeOf (tetCovDeck (s, repE j)) := rfl
      have hsym0 : eE.symm (s, j) = M₀.edgeOf (s, repE j) := rfl
      rw [hsym, hsym0]
      change edgeCoord (g.1.2 (tetCovDeck (s, repE j))) =
        (1 - (edgeCoord (g.1.2 (s, repE j))).1, (edgeCoord (g.1.2 (s, repE j))).2)
      rw [hdeck, hedgeCoord_deck]
    have hle := card_comm_sheetFlip_le toEdge.range hcomm
    rw [Fintype.card_fin] at hle
    have h46080 : Nat.factorial 6 * 2 ^ 6 = 46080 := by decide
    omega
  -- Bound 3: |M.H₃| ≤ 3^4 = 81 (each h ∈ M₀.H₃ fixes vertices, commutes with rot and deck -> determined by 4 reps!)
  have hH3_le : Nat.card M.H₃ ≤ 81 := by
    rw [Nat.card_congr hiso.h3Equiv.toEquiv]
    -- Every h ∈ M₀.H₃ fixes every vertex, so h.1 (0, repV u) = (M₀.rot ^ r) (0, repV u) for a unique r : Fin 3!
    let toF3 : M₀.H₃ → (Fin 4 → Fin 3) := fun h u =>
      if h.1.1 (0, repV u) = (0, repV u) then 0
      else if h.1.1 (0, repV u) = M₀.rot (0, repV u) then 1
      else 2
    have hact_rep : ∀ (h : M₀.H₃) (u : Fin 4),
        h.1.1 (0, repV u) = (M₀.rot ^ (toF3 h u).val) (0, repV u) := by
      intro h u
      rcases h.1.2 with ⟨g, hg⟩
      have hfixV : M₀.vertexOf (h.1.1 (0, repV u)) = M₀.vertexOf (0, repV u) := by
        have hV1 : (M₀.projC_to_V h.1).1 = 1 := congrArg Subtype.val h.2
        have hq := congrArg (fun p : Equiv.Perm M₀.Vertex => p (M₀.vertexOf (0, repV u))) hV1
        exact hq
      rw [eq_comm, M₀.vertexOf_eq_iff] at hfixV
      dsimp only [toF3]
      rcases hfixV with h0 | h1 | h2
      · rw [h0]; simp
      · have hne : M₀.rot (0, repV u) ≠ (0, repV u) := M₀.rot_ne _
        rw [h1]; simp [hne]
      · have hne0 : M₀.rot (M₀.rot (0, repV u)) ≠ (0, repV u) := M₀.rot_sq_ne _
        have hne1 : M₀.rot (M₀.rot (0, repV u)) ≠ M₀.rot (0, repV u) := (M₀.rot_ne_rot_sq _).symm
        rw [h2]; simp [hne0, hne1, pow_two]
    have hinj : Function.Injective toF3 := by
      intro h₁ h₂ h12
      apply Subtype.ext; apply Subtype.ext; apply Equiv.ext
      rintro ⟨s, d⟩
      rcases h₁.1.2 with ⟨g₁, hg₁⟩
      rcases h₂.1.2 with ⟨g₂, hg₂⟩
      have hrot1 : ∀ x, h₁.1.1 (M₀.rot x) = M₀.rot (h₁.1.1 x) := fun x => by
        rw [← hg₁]; exact (M₀.rubikGroup_comm g₁.1 g₁.2).1 x
      have hrot2 : ∀ x, h₂.1.1 (M₀.rot x) = M₀.rot (h₂.1.1 x) := fun x => by
        rw [← hg₂]; exact (M₀.rubikGroup_comm g₂.1 g₂.2).1 x
      have hdeck1 : ∀ x, h₁.1.1 (tetCovDeck x) = tetCovDeck (h₁.1.1 x) := fun x => by
        rw [← hg₁]; exact (tetCovMap_deck_comm_rubik g₁.1 g₁.2).1 x
      have hdeck2 : ∀ x, h₂.1.1 (tetCovDeck x) = tetCovDeck (h₂.1.1 x) := fun x => by
        rw [← hg₂]; exact (tetCovMap_deck_comm_rubik g₂.1 g₂.2).1 x
      have hbase : h₁.1.1 (0, repV d.1.1) = h₂.1.1 (0, repV d.1.1) := by
        rw [hact_rep h₁ d.1.1, hact_rep h₂ d.1.1, congrFun h12 d.1.1]
      have hsame : M₀.vertexOf (0, repV d.1.1) = M₀.vertexOf (0, d) := by
        rw [hV_eq]; exact ⟨rfl, hrepV d.1.1⟩
      rw [M₀.vertexOf_eq_iff] at hsame
      have h0 : h₁.1.1 (0, d) = h₂.1.1 (0, d) := by
        rcases hsame with heq | heq | heq
        · rw [heq, hbase]
        · rw [heq, hrot1, hrot2, hbase]
        · rw [heq, hrot1, hrot1, hrot2, hrot2, hbase]
      rcases (show s = 0 ∨ s = 1 from by fin_cases s <;> simp) with rfl | rfl
      · exact h0
      · have h1d : (1, d) = tetCovDeck (0, d) := rfl
        rw [h1d, hdeck1, hdeck2, h0]
    have hle := Fintype.card_le_of_injective toF3 hinj
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
    rw [Nat.card_eq_fintype_card]; omega
  -- Bound 4: |M.H₁| ≤ 2^6 = 64 (each h ∈ M₀.H₁ has h.1.1 = 1, fixes edges, commutes with rev and deck!)
  have hH1_le : Nat.card M.H₁ ≤ 64 := by
    rw [Nat.card_congr hiso.h1Equiv.toEquiv]
    let toF2 : M₀.H₁ → (Fin 6 → Fin 2) := fun h j =>
      if h.1.1.2 (0, repE j) = (0, repE j) then 0 else 1
    have hact_rep : ∀ (h : M₀.H₁) (j : Fin 6),
        h.1.1.2 (0, repE j) = if toF2 h j = 0 then (0, repE j) else M₀.rev (0, repE j) := by
      intro h j
      have hE1 : OrientedCubicMap.permOnQuot h.1.1.2
          (OrientedCubicMap.comm_zpowers (M₀.rubikGroup_comm h.1.1 h.1.2).2) = 1 :=
        congrArg Prod.snd h.2
      have hq := congrArg (fun p : Equiv.Perm M₀.Edge => p (M₀.edgeOf (0, repE j))) hE1
      change M₀.edgeOf (h.1.1.2 (0, repE j)) = M₀.edgeOf (0, repE j) at hq
      rw [eq_comm, M₀.edgeOf_eq_iff] at hq
      rcases hq with h0 | h1
      · simp [toF2, h0]
      · have hne : M₀.rev (0, repE j) ≠ (0, repE j) := M₀.rev_ne _
        simp [toF2, h1, hne]
    have hinj : Function.Injective toF2 := by
      intro h₁ h₂ h12
      apply Subtype.ext; apply Subtype.ext
      apply Prod.ext
      · exact (congrArg Prod.fst h₁.2).trans (congrArg Prod.fst h₂.2).symm
      · apply Equiv.ext; intro x
        have hrev1 : ∀ y, h₁.1.1.2 (M₀.rev y) = M₀.rev (h₁.1.1.2 y) :=
          (M₀.rubikGroup_comm h₁.1.1 h₁.1.2).2
        have hrev2 : ∀ y, h₂.1.1.2 (M₀.rev y) = M₀.rev (h₂.1.1.2 y) :=
          (M₀.rubikGroup_comm h₂.1.1 h₂.1.2).2
        have hdeck1 : ∀ y, h₁.1.1.2 (tetCovDeck y) = tetCovDeck (h₁.1.1.2 y) :=
          (tetCovMap_deck_comm_rubik h₁.1.1 h₁.1.2).2
        have hdeck2 : ∀ y, h₂.1.1.2 (tetCovDeck y) = tetCovDeck (h₂.1.1.2 y) :=
          (tetCovMap_deck_comm_rubik h₂.1.1 h₂.1.2).2
        let s0 := (edgeCoord x).1
        let j0 := (edgeCoord x).2
        have hbase : h₁.1.1.2 (0, repE j0) = h₂.1.1.2 (0, repE j0) := by
          rw [hact_rep h₁ j0, hact_rep h₂ j0, congrFun h12 j0]
        have hs_eq : h₁.1.1.2 (s0, repE j0) = h₂.1.1.2 (s0, repE j0) := by
          have hs2 : s0 = 0 ∨ s0 = 1 := by generalize s0 = t; fin_cases t <;> simp
          rcases hs2 with hs0 | hs1
          · rw [hs0]; exact hbase
          · have h1d : (s0, repE j0) = tetCovDeck (0, repE j0) := by rw [hs1]; rfl
            rw [h1d, hdeck1, hdeck2, hbase]
        have heq_edge : x = (s0, repE j0) ∨ x = tetCovRev (s0, repE j0) :=
          (hedgeCoord_eq x (s0, repE j0)).mp (hedgeCoord_rep s0 j0).symm
        rcases heq_edge with hx | hx
        · rw [hx]; exact hs_eq
        · rw [hx]; change h₁.1.1.2 (M₀.rev _) = h₂.1.1.2 (M₀.rev _)
          rw [hrev1, hrev2, hs_eq]
    have hle := Fintype.card_le_of_injective toF2 hinj
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
    rw [Nat.card_eq_fintype_card]; omega
  -- Compare cardinalities against Conjecture 1 claims!
  have hnotH1 : ¬ Nonempty (M.H₁ ≃* (Fin (Nat.card M.Edge - 1) → Multiplicative (ZMod 2))) := by
    rintro ⟨e⟩
    have hc := Nat.card_congr e.toEquiv
    rw [hcardE] at hc
    simp only [Nat.card_eq_fintype_card] at hc hH1_le
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr Multiplicative.toAdd, ZMod.card] at hc
    omega
  have hnotH2 : ¬ Nonempty (M.H₂ ≃* alternatingGroup M.Edge) := by
    rintro ⟨e⟩
    have hc := Nat.card_congr e.toEquiv
    have hE12 : Fintype.card M.Edge = 12 := by rwa [Nat.card_eq_fintype_card] at hcardE
    have hA := card_alternatingGroup_mul_two (α := M.Edge) (by omega)
    rw [hE12] at hA
    have h12 : Nat.factorial 12 = 479001600 := by decide
    omega
  have hnotH3 : ¬ Nonempty (M.H₃ ≃* (Fin (Nat.card M.Vertex - 1) → Multiplicative (ZMod 3))) := by
    rintro ⟨e⟩
    have hc := Nat.card_congr e.toEquiv
    rw [hcardV] at hc
    simp only [Nat.card_eq_fintype_card] at hc hH3_le
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr Multiplicative.toAdd, ZMod.card] at hc
    omega
  have hnotRV_A : ¬ Nonempty (M.R_V ≃* alternatingGroup M.Vertex) := by
    rintro ⟨e⟩
    have hc := Nat.card_congr e.toEquiv
    have hV8 : Fintype.card M.Vertex = 8 := by rwa [Nat.card_eq_fintype_card] at hcardV
    have hA := card_alternatingGroup_mul_two (α := M.Vertex) (by omega)
    rw [hV8] at hA
    have h8 : Nat.factorial 8 = 40320 := by decide
    omega
  have hnotRV_S : ¬ Nonempty (M.R_V ≃* Equiv.Perm M.Vertex) := by
    rintro ⟨e⟩
    have hc := Nat.card_congr e.toEquiv
    have hV8 : Fintype.card M.Vertex = 8 := by rwa [Nat.card_eq_fintype_card] at hcardV
    simp only [Nat.card_eq_fintype_card] at hc hRV_le
    rw [Fintype.card_perm, hV8] at hc
    have h8 : Nat.factorial 8 = 40320 := by decide
    omega
  exact ⟨24, M, by omega, hnotH1, hnotH2, hnotH3, hnotRV_A, hnotRV_S, fun h => hnotH1 h.1⟩

/-- Unconditional disproof of Dutour Sikirić's Conjecture 1 across all four clauses (i)-(iv)
for both three-face maps and maps with at least four faces. -/
theorem disproof_first_law_of_cubology_proved :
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
  ⟨disproof_three_faces, disproof_four_or_more_faces⟩

end RubikCubicMaps
