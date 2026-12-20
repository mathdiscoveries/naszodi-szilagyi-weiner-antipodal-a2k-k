/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AntipodalRank.Defs
public import AntipodalRank.LowerBound
public import AntipodalRank.UpperBound

set_option autoImplicit false

/-!
# Main theorems: `A(2k, k) = 2k + 2` for every `k ≥ 1`, and `A(4, 2) = 6`

Combines the lower bound (`LowerBound.lean`) and the affine-dimension upper bound
(`UpperBound.lean`) to prove M2, M2', M3, and M4.
-/

@[expose] public section

namespace AntipodalRank

/-- M2. Upper bound: for every `k ≥ 1`, every finite rank-`k` antipodal set in `ℝ^(2k)` has at
most `2k + 2` points. -/
theorem card_le_of_isAntipodalOfRank (k : ℕ) (hk : 1 ≤ k) (S : Finset (Fin (2 * k) → ℝ))
    (hS : IsAntipodalOfRank k (S : Set (Fin (2 * k) → ℝ))) : S.card ≤ 2 * k + 2 := by
  by_contra hgt
  have hge : 2 * k + 3 ≤ S.card := by omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hge
  have hT : IsAntipodalOfRank k (T : Set (Fin (2 * k) → ℝ)) :=
    isAntipodalOfRank_mono hS (Finset.coe_subset.mpr hTS)
  have hlo := two_mul_add_one_le_finrank_vectorSpan hk hT hTcard
  have hhi : Module.finrank ℝ (vectorSpan ℝ (T : Set (Fin (2 * k) → ℝ))) ≤ 2 * k := by
    have h1 := Submodule.finrank_le (vectorSpan ℝ (T : Set (Fin (2 * k) → ℝ)))
    simpa [Module.finrank_fin_fun] using h1
  omega

/-- M2'. Upper bound without assuming finiteness: for every `k ≥ 1`, every rank-`k` antipodal
set in `ℝ^(2k)` is finite and has at most `2k + 2` points. -/
theorem exists_finset_eq_and_card_le (k : ℕ) (hk : 1 ≤ k) (S : Set (Fin (2 * k) → ℝ))
    (hS : IsAntipodalOfRank k S) :
    ∃ T : Finset (Fin (2 * k) → ℝ), (T : Set (Fin (2 * k) → ℝ)) = S ∧ T.card ≤ 2 * k + 2 := by
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨T, hTS, hTcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (2 * k + 3)
    have hT := isAntipodalOfRank_mono hS hTS
    have hle := card_le_of_isAntipodalOfRank k hk T hT
    omega
  refine ⟨hfin.toFinset, hfin.coe_toFinset, ?_⟩
  exact card_le_of_isAntipodalOfRank k hk hfin.toFinset (by rwa [hfin.coe_toFinset])

/-- M3. `A(2k, k) = 2k + 2` for every `k ≥ 1`. -/
theorem isGreatest_antipodalSizes (k : ℕ) (hk : 1 ≤ k) :
    IsGreatest (antipodalSizes (2 * k) k) (2 * k + 2) := by
  refine ⟨exists_isAntipodalOfRank_card_eq k hk, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact card_le_of_isAntipodalOfRank k hk S hS

/-- M4. `A(4, 2) = 6`. -/
theorem isGreatest_antipodalSizes_four_two : IsGreatest (antipodalSizes 4 2) 6 := by
  exact isGreatest_antipodalSizes 2 (by omega)

end AntipodalRank
