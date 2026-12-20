/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AntipodalRank.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Lower bound: `A(2k, k) ≥ 2k + 2` for every `k ≥ 1`

We construct the vertex set of the free sum of two centered `k`-simplices in `ℝ^(2k)` and show
that it has exactly `2k + 2` points and is antipodal of rank `k`.
-/

@[expose] public section

namespace AntipodalRank

section LowerBound

/-- Vertices of a centered `k`-simplex in `ℝ^k`: the `k` standard basis vectors together with
`(-1, ..., -1)`. -/
private def simplexPt (k : ℕ) (j : Fin (k + 1)) : Fin k → ℝ :=
  if h : j.val < k then Pi.single ⟨j.val, h⟩ (1 : ℝ) else fun _ => (-1 : ℝ)

private theorem simplexPt_castSucc (k : ℕ) (i : Fin k) :
    simplexPt k i.castSucc = Pi.single i (1 : ℝ) := by
  simp [simplexPt, i.isLt]

private theorem simplexPt_last (k : ℕ) :
    simplexPt k (Fin.last k) = fun _ => (-1 : ℝ) := by
  simp [simplexPt]

private theorem simplexPt_ne_zero {k : ℕ} (hk : 1 ≤ k) (j : Fin (k + 1)) :
    simplexPt k j ≠ 0 := by
  intro h0
  by_cases hj : j.val < k
  · have hval := congrFun h0 ⟨j.val, hj⟩
    simp [simplexPt, hj] at hval
  · have hval := congrFun h0 ⟨0, hk⟩
    simp [simplexPt, hj] at hval

private theorem simplexPt_injective (k : ℕ) : Function.Injective (simplexPt k) := by
  intro j₁ j₂ h
  by_cases h₁ : j₁.val < k <;> by_cases h₂ : j₂.val < k
  · have hval := congrFun h ⟨j₁.val, h₁⟩
    simp only [simplexPt, h₁, h₂, ↓reduceDIte, Pi.single_eq_same] at hval
    by_contra hne
    have hne' : (⟨j₂.val, h₂⟩ : Fin k) ≠ ⟨j₁.val, h₁⟩ := by
      intro heq
      apply hne
      exact Fin.ext (congrArg Fin.val heq).symm
    rw [Pi.single_eq_of_ne' hne'] at hval
    norm_num at hval
  · have hval := congrFun h ⟨j₁.val, h₁⟩
    simp [simplexPt, h₁, h₂] at hval
    linarith
  · have hval := congrFun h ⟨j₂.val, h₂⟩
    simp [simplexPt, h₁, h₂] at hval
    linarith
  · exact Fin.ext (by omega)

/-- First `k`-simplex embedded in the first `k` coordinates of `ℝ^(2k)`. -/
private def leftPt (k : ℕ) (j : Fin (k + 1)) : Fin (2 * k) → ℝ :=
  fun m => if h : m.val < k then simplexPt k j ⟨m.val, h⟩ else 0

/-- Second `k`-simplex embedded in the last `k` coordinates of `ℝ^(2k)`. -/
private def rightPt (k : ℕ) (j : Fin (k + 1)) : Fin (2 * k) → ℝ :=
  fun m => if h : k ≤ m.val then simplexPt k j ⟨m.val - k, by omega⟩ else 0

private theorem leftPt_injective (k : ℕ) : Function.Injective (leftPt k) := by
  intro j₁ j₂ h
  apply simplexPt_injective k
  funext i
  have hval := congrFun h ⟨i.val, by omega⟩
  simpa [leftPt, i.isLt] using hval

private theorem rightPt_injective (k : ℕ) : Function.Injective (rightPt k) := by
  intro j₁ j₂ h
  apply simplexPt_injective k
  funext i
  have hval := congrFun h ⟨k + i.val, by omega⟩
  have hge : k ≤ k + i.val := Nat.le_add_right k i.val
  simpa [rightPt, hge] using hval

private theorem leftPt_ne_rightPt {k : ℕ} (hk : 1 ≤ k) (j₁ j₂ : Fin (k + 1)) :
    leftPt k j₁ ≠ rightPt k j₂ := by
  intro h
  apply simplexPt_ne_zero hk j₁
  funext i
  have hval := congrFun h ⟨i.val, by omega⟩
  have hnot : ¬ k ≤ i.val := not_le.mpr i.isLt
  simpa [leftPt, rightPt, i.isLt, hnot] using hval

private def freeSumPt (k : ℕ) : Fin (k + 1) ⊕ Fin (k + 1) → (Fin (2 * k) → ℝ)
  | Sum.inl j => leftPt k j
  | Sum.inr j => rightPt k j

private theorem freeSumPt_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (freeSumPt k) := by
  rintro (j₁ | j₁) (j₂ | j₂) h
  · exact congrArg Sum.inl (leftPt_injective k h)
  · exact absurd h (leftPt_ne_rightPt hk j₁ j₂)
  · exact absurd h.symm (leftPt_ne_rightPt hk j₂ j₁)
  · exact congrArg Sum.inr (rightPt_injective k h)

/-- Linear part of the affine map extending balanced targets `(yL, yR)` on `leftPt` and
`rightPt`. -/
private def buildLinear (k : ℕ) (yL yR : Fin (k + 1) → (Fin (k + 1) → ℝ))
    (c : Fin (k + 1) → ℝ) : (Fin (2 * k) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) where
  toFun x :=
    (∑ i : Fin k, x ⟨i.val, by omega⟩ • (yL i.castSucc - c)) +
    (∑ i : Fin k, x ⟨k + i.val, by omega⟩ • (yR i.castSucc - c))
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply, smul_add]

/-- Explicit affine map sending `leftPt k j ↦ yL j` and `rightPt k j ↦ yR j` whenever
`∑ j, yL j = ∑ j, yR j`. -/
private noncomputable def buildAffine (k : ℕ) (yL yR : Fin (k + 1) → (Fin (k + 1) → ℝ)) :
    (Fin (2 * k) → ℝ) →ᵃ[ℝ] (Fin (k + 1) → ℝ) :=
  let c : Fin (k + 1) → ℝ := ((k + 1 : ℝ)⁻¹) • ∑ j : Fin (k + 1), yL j
  (buildLinear k yL yR c).toAffineMap + AffineMap.const ℝ (Fin (2 * k) → ℝ) c

private theorem sum_simplexPt_smul (k : ℕ) (y : Fin (k + 1) → (Fin (k + 1) → ℝ))
    (c : Fin (k + 1) → ℝ) (hc : ((k + 1 : ℝ)) • c = ∑ j : Fin (k + 1), y j)
    (j : Fin (k + 1)) :
    (∑ i : Fin k, simplexPt k j i • (y i.castSucc - c)) + c = y j := by
  by_cases hj : j.val < k
  · let j₀ : Fin k := ⟨j.val, hj⟩
    have hj_eq : j = j₀.castSucc := Fin.ext rfl
    rw [hj_eq, simplexPt_castSucc]
    have hsum : (∑ i : Fin k, ((Pi.single j₀ (1 : ℝ) : Fin k → ℝ) i) • (y i.castSucc - c)) =
        y j₀.castSucc - c := by
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · intro hmem
        exact absurd (Finset.mem_univ j₀) hmem
    rw [hsum, sub_add_cancel]
  · have hj_eq : j = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hj_eq, simplexPt_last]
    have hsplit : ∑ r : Fin (k + 1), y r = (∑ i : Fin k, y i.castSucc) + y (Fin.last k) :=
      Fin.sum_univ_castSucc y
    have hsum : (∑ i : Fin k, (-1 : ℝ) • (y i.castSucc - c)) =
        (k : ℝ) • c - ∑ i : Fin k, y i.castSucc := by
      calc ∑ i : Fin k, (-1 : ℝ) • (y i.castSucc - c)
          = ∑ i : Fin k, (c - y i.castSucc) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [neg_one_smul, neg_sub]
        _ = (∑ _ : Fin k, c) - ∑ i : Fin k, y i.castSucc := Finset.sum_sub_distrib _ _
        _ = (k : ℝ) • c - ∑ i : Fin k, y i.castSucc := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [hsum]
    have hkc : (k : ℝ) • c + c = ((k + 1 : ℝ)) • c := by
      rw [add_smul, one_smul]
    calc (k : ℝ) • c - (∑ i : Fin k, y i.castSucc) + c
        = ((k : ℝ) • c + c) - ∑ i : Fin k, y i.castSucc := by abel
      _ = ((k + 1 : ℝ)) • c - ∑ i : Fin k, y i.castSucc := by rw [hkc]
      _ = ((∑ i : Fin k, y i.castSucc) + y (Fin.last k)) - ∑ i : Fin k, y i.castSucc := by
          rw [hc, hsplit]
      _ = y (Fin.last k) := add_sub_cancel_left _ _

private theorem buildAffine_leftPt (k : ℕ) (yL yR : Fin (k + 1) → (Fin (k + 1) → ℝ))
    (j : Fin (k + 1)) :
    buildAffine k yL yR (leftPt k j) = yL j := by
  let c : Fin (k + 1) → ℝ := ((k + 1 : ℝ)⁻¹) • ∑ r : Fin (k + 1), yL r
  have hc : ((k + 1 : ℝ)) • c = ∑ r : Fin (k + 1), yL r := by
    dsimp [c]
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero k), one_smul]
  have hL : ∀ i : Fin k, leftPt k j ⟨i.val, by omega⟩ = simplexPt k j i := fun i => by
    simp [leftPt, i.isLt]
  have hR : ∀ i : Fin k, leftPt k j ⟨k + i.val, by omega⟩ = 0 := fun i => by
    have hnot : ¬ (k + i.val < k) := by omega
    simp [leftPt, hnot]
  change (∑ i : Fin k, leftPt k j ⟨i.val, by omega⟩ • (yL i.castSucc - c)) +
      (∑ i : Fin k, leftPt k j ⟨k + i.val, by omega⟩ • (yR i.castSucc - c)) + c = yL j
  simp only [hL, hR, zero_smul, Finset.sum_const_zero, add_zero]
  exact sum_simplexPt_smul k yL c hc j

private theorem buildAffine_rightPt (k : ℕ) (yL yR : Fin (k + 1) → (Fin (k + 1) → ℝ))
    (hsum : ∑ r : Fin (k + 1), yL r = ∑ r : Fin (k + 1), yR r) (j : Fin (k + 1)) :
    buildAffine k yL yR (rightPt k j) = yR j := by
  let c : Fin (k + 1) → ℝ := ((k + 1 : ℝ)⁻¹) • ∑ r : Fin (k + 1), yL r
  have hc : ((k + 1 : ℝ)) • c = ∑ r : Fin (k + 1), yR r := by
    dsimp [c]
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero k), one_smul, hsum]
  have hL : ∀ i : Fin k, rightPt k j ⟨i.val, by omega⟩ = 0 := fun i => by
    have hnot : ¬ (k ≤ i.val) := not_le.mpr i.isLt
    simp [rightPt, hnot]
  have hR : ∀ i : Fin k, rightPt k j ⟨k + i.val, by omega⟩ = simplexPt k j i := fun i => by
    have hge : k ≤ k + i.val := Nat.le_add_right k i.val
    simp [rightPt, hge]
  change (∑ i : Fin k, rightPt k j ⟨i.val, by omega⟩ • (yL i.castSucc - c)) +
      (∑ i : Fin k, rightPt k j ⟨k + i.val, by omega⟩ • (yR i.castSucc - c)) + c = yR j
  simp only [hL, hR, zero_smul, Finset.sum_const_zero, zero_add]
  exact sum_simplexPt_smul k yR c hc j

private theorem pi_single_one_injective (k : ℕ) :
    Function.Injective (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ)) := by
  intro i j h
  by_contra hne
  have hval : (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ) i =
      (Pi.single j (1 : ℝ) : Fin (k + 1) → ℝ) i := congrFun h i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
  exact one_ne_zero hval

/-- M1. Lower bound: for every `k ≥ 1` some rank-`k` antipodal set in `ℝ^(2k)` has exactly
`2k + 2` points. -/
theorem exists_isAntipodalOfRank_card_eq (k : ℕ) (hk : 1 ≤ k) :
    ∃ S : Finset (Fin (2 * k) → ℝ),
      IsAntipodalOfRank k (S : Set (Fin (2 * k) → ℝ)) ∧ S.card = 2 * k + 2 := by
  classical
  let S : Finset (Fin (2 * k) → ℝ) := Finset.univ.image (freeSumPt k)
  refine ⟨S, ?_, ?_⟩
  · intro Q hQS hQcard
    have hQS' : Q ⊆ S := Finset.coe_subset.mp hQS
    let A : Finset (Fin (k + 1)) := Finset.univ.filter fun j => leftPt k j ∈ Q
    let B : Finset (Fin (k + 1)) := Finset.univ.filter fun j => rightPt k j ∈ Q
    have hQeq : Q = A.image (leftPt k) ∪ B.image (rightPt k) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, A, B]
      constructor
      · intro hx
        have hxS : x ∈ S := hQS' hx
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hxS
        obtain ⟨u, rfl⟩ := hxS
        cases u with
        | inl j => exact Or.inl ⟨j, hx, rfl⟩
        | inr j => exact Or.inr ⟨j, hx, rfl⟩
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> exact hj
    have hdisj : Disjoint (A.image (leftPt k)) (B.image (rightPt k)) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨j₂, _, h⟩ := Finset.mem_image.mp hx₂
      exact leftPt_ne_rightPt hk j₁ j₂ h.symm
    have hABcard : A.card + B.card = k + 1 := by
      have h1 := congrArg Finset.card hQeq
      rw [hQcard, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (leftPt_injective k),
        Finset.card_image_of_injective _ (rightPt_injective k)] at h1
      exact h1.symm
    have hAc_card : (Finset.univ \ A).card = B.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    have hBc_card : (Finset.univ \ B).card = A.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    let eQ : {x // x ∈ Q} ≃ Fin (k + 1) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_fin, hQcard])
    let eA : {j : Fin (k + 1) // j ∈ Finset.univ \ A} ≃ {j : Fin (k + 1) // j ∈ B} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hAc_card])
    let eB : {j : Fin (k + 1) // j ∈ Finset.univ \ B} ≃ {j : Fin (k + 1) // j ∈ A} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hBc_card])
    let πL : Fin (k + 1) → Fin (k + 1) := fun j =>
      if h : j ∈ A then
        eQ ⟨leftPt k j, (Finset.mem_filter.mp h).2⟩
      else
        let b := eA ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, h⟩⟩
        eQ ⟨rightPt k b.1, (Finset.mem_filter.mp b.2).2⟩
    let πR : Fin (k + 1) → Fin (k + 1) := fun j =>
      if h : j ∈ B then
        eQ ⟨rightPt k j, (Finset.mem_filter.mp h).2⟩
      else
        let a := eB ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, h⟩⟩
        eQ ⟨leftPt k a.1, (Finset.mem_filter.mp a.2).2⟩
    have hπL_inj : Function.Injective πL := by
      intro j₁ j₂ h
      by_cases h₁ : j₁ ∈ A <;> by_cases h₂ : j₂ ∈ A
      · simp only [πL, h₁, h₂, ↓reduceDIte] at h
        have heq := congrArg Subtype.val (eQ.injective h)
        exact leftPt_injective k heq
      · simp only [πL, h₁, h₂, ↓reduceDIte] at h
        have heq := congrArg Subtype.val (eQ.injective h)
        exact absurd heq (leftPt_ne_rightPt hk _ _)
      · simp only [πL, h₁, h₂, ↓reduceDIte] at h
        have heq := congrArg Subtype.val (eQ.injective h)
        exact absurd heq.symm (leftPt_ne_rightPt hk _ _)
      · simp only [πL, h₁, h₂, ↓reduceDIte] at h
        have heq : (eA ⟨j₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₁, h₁⟩⟩).1 =
            (eA ⟨j₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₂, h₂⟩⟩).1 :=
          rightPt_injective k (congrArg Subtype.val (eQ.injective h))
        exact congrArg Subtype.val (eA.injective (Subtype.ext heq))
    have hπR_inj : Function.Injective πR := by
      intro j₁ j₂ h
      by_cases h₁ : j₁ ∈ B <;> by_cases h₂ : j₂ ∈ B
      · simp only [πR, h₁, h₂, ↓reduceDIte] at h
        have heq := congrArg Subtype.val (eQ.injective h)
        exact rightPt_injective k heq
      · simp only [πR, h₁, h₂, ↓reduceDIte] at h
        have heq := congrArg Subtype.val (eQ.injective h)
        exact absurd heq.symm (leftPt_ne_rightPt hk _ _)
      · simp only [πR, h₁, h₂, ↓reduceDIte] at h
        have heq := congrArg Subtype.val (eQ.injective h)
        exact absurd heq (leftPt_ne_rightPt hk _ _)
      · simp only [πR, h₁, h₂, ↓reduceDIte] at h
        have heq : (eB ⟨j₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₁, h₁⟩⟩).1 =
            (eB ⟨j₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₂, h₂⟩⟩).1 :=
          leftPt_injective k (congrArg Subtype.val (eQ.injective h))
        exact congrArg Subtype.val (eB.injective (Subtype.ext heq))
    let σL : Fin (k + 1) ≃ Fin (k + 1) :=
      Equiv.ofBijective πL (Finite.injective_iff_bijective.mp hπL_inj)
    let σR : Fin (k + 1) ≃ Fin (k + 1) :=
      Equiv.ofBijective πR (Finite.injective_iff_bijective.mp hπR_inj)
    let yL : Fin (k + 1) → (Fin (k + 1) → ℝ) := fun j => Pi.single (πL j) (1 : ℝ)
    let yR : Fin (k + 1) → (Fin (k + 1) → ℝ) := fun j => Pi.single (πR j) (1 : ℝ)
    have hsum_eq : ∑ j : Fin (k + 1), yL j = ∑ j : Fin (k + 1), yR j := by
      have h1 : ∑ j : Fin (k + 1), yL j = ∑ i : Fin (k + 1), Pi.single i (1 : ℝ) :=
        Equiv.sum_comp σL (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ))
      have h2 : ∑ j : Fin (k + 1), yR j = ∑ i : Fin (k + 1), Pi.single i (1 : ℝ) :=
        Equiv.sum_comp σR (fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ))
      rw [h1, h2]
    let f := buildAffine k yL yR
    have hfQ : ∀ q (hq : q ∈ Q), f q = Pi.single (eQ ⟨q, hq⟩) (1 : ℝ) := by
      intro q hq
      have hqS : q ∈ S := hQS' hq
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hqS
      obtain ⟨u, rfl⟩ := hqS
      cases u with
      | inl j =>
        have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hq⟩
        change buildAffine k yL yR (leftPt k j) = Pi.single (eQ ⟨leftPt k j, hq⟩) (1 : ℝ)
        rw [buildAffine_leftPt]
        simp [yL, πL, hjA]
      | inr j =>
        have hjB : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hq⟩
        change buildAffine k yL yR (rightPt k j) = Pi.single (eQ ⟨rightPt k j, hq⟩) (1 : ℝ)
        rw [buildAffine_rightPt k yL yR hsum_eq]
        simp [yR, πR, hjB]
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hsub : convexHull ℝ (S : Set (Fin (2 * k) → ℝ)) ⊆
          f ⁻¹' stdSimplex ℝ (Fin (k + 1)) := by
        refine convexHull_min (fun y hy => ?_) ((convex_stdSimplex ℝ _).affine_preimage f)
        have hyS : y ∈ S := Finset.mem_coe.mp hy
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hyS
        obtain ⟨u, rfl⟩ := hyS
        rw [Set.mem_preimage]
        cases u with
        | inl j =>
          change buildAffine k yL yR (leftPt k j) ∈ stdSimplex ℝ (Fin (k + 1))
          rw [buildAffine_leftPt]
          exact single_mem_stdSimplex ℝ (πL j)
        | inr j =>
          change buildAffine k yL yR (rightPt k j) ∈ stdSimplex ℝ (Fin (k + 1))
          rw [buildAffine_rightPt k yL yR hsum_eq]
          exact single_mem_stdSimplex ℝ (πR j)
      exact hsub hx
    · intro q hq
      have hq' : q ∈ Q := Finset.mem_coe.mp hq
      exact ⟨eQ ⟨q, hq'⟩, (hfQ q hq').symm⟩
    · intro q₁ hq₁ q₂ hq₂ hfeq
      have hq₁' : q₁ ∈ Q := Finset.mem_coe.mp hq₁
      have hq₂' : q₂ ∈ Q := Finset.mem_coe.mp hq₂
      rw [hfQ q₁ hq₁', hfQ q₂ hq₂'] at hfeq
      have hi := pi_single_one_injective k hfeq
      exact congrArg Subtype.val (eQ.injective hi)
    · rintro _ ⟨i, rfl⟩
      let q := eQ.symm i
      refine ⟨q.1, Finset.mem_coe.mpr q.2, ?_⟩
      rw [hfQ q.1 q.2]
      simp [q]
  · rw [Finset.card_image_of_injective _ (freeSumPt_injective hk), Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin]
    omega

end LowerBound

end AntipodalRank
