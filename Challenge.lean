/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

set_option autoImplicit false

@[expose] public section

namespace AntipodalRank

/-- The `k + 1` vertices (standard unit vectors) of the standard simplex
`Δ_k = {x ∈ ℝ^(k+1) : x_i ≥ 0 for all i, ∑ x_i = 1}`. -/
def simplexVertices (k : ℕ) : Set (Fin (k + 1) → ℝ) :=
  Set.range fun i : Fin (k + 1) => Pi.single i (1 : ℝ)

/-- `S ⊆ ℝ^d` is antipodal of rank `k`: for every `(k + 1)`-element subset `Q` of `S` some
affine map sends the convex hull of `S` into `Δ_k` and `Q` bijectively onto the vertices. -/
def IsAntipodalOfRank {d : ℕ} (k : ℕ) (S : Set (Fin d → ℝ)) : Prop :=
  ∀ Q : Finset (Fin d → ℝ), (Q : Set (Fin d → ℝ)) ⊆ S → Q.card = k + 1 →
    ∃ f : (Fin d → ℝ) →ᵃ[ℝ] (Fin (k + 1) → ℝ),
      Set.MapsTo f (convexHull ℝ S) (stdSimplex ℝ (Fin (k + 1))) ∧
        Set.BijOn f (Q : Set (Fin d → ℝ)) (simplexVertices k)

/-- The sizes of the finite rank-`k` antipodal sets in `ℝ^d`; `A(d, k)` is the greatest one. -/
def antipodalSizes (d k : ℕ) : Set ℕ :=
  {n | ∃ S : Finset (Fin d → ℝ), IsAntipodalOfRank k (S : Set (Fin d → ℝ)) ∧ S.card = n}

/-- For every `k ≥ 1` some rank-`k` antipodal set in `ℝ^(2k)` has exactly `2k + 2` points. -/
theorem exists_isAntipodalOfRank_card_eq (k : ℕ) (hk : 1 ≤ k) :
    ∃ S : Finset (Fin (2 * k) → ℝ),
      IsAntipodalOfRank k (S : Set (Fin (2 * k) → ℝ)) ∧ S.card = 2 * k + 2 := by
  sorry

/-- For every `k ≥ 1`, every finite rank-`k` antipodal set in `ℝ^(2k)` has at most `2k + 2`
points. -/
theorem card_le_of_isAntipodalOfRank (k : ℕ) (hk : 1 ≤ k) (S : Finset (Fin (2 * k) → ℝ))
    (hS : IsAntipodalOfRank k (S : Set (Fin (2 * k) → ℝ))) : S.card ≤ 2 * k + 2 := by
  sorry

/-- For every `k ≥ 1`, every rank-`k` antipodal set in `ℝ^(2k)` is finite and has at most
`2k + 2` points. -/
theorem exists_finset_eq_and_card_le (k : ℕ) (hk : 1 ≤ k) (S : Set (Fin (2 * k) → ℝ))
    (hS : IsAntipodalOfRank k S) :
    ∃ T : Finset (Fin (2 * k) → ℝ), (T : Set (Fin (2 * k) → ℝ)) = S ∧ T.card ≤ 2 * k + 2 := by
  sorry

/-- `A(2k, k) = 2k + 2` for every `k ≥ 1`. -/
theorem isGreatest_antipodalSizes (k : ℕ) (hk : 1 ≤ k) :
    IsGreatest (antipodalSizes (2 * k) k) (2 * k + 2) := by
  sorry

/-- `A(4, 2) = 6`. -/
theorem isGreatest_antipodalSizes_four_two : IsGreatest (antipodalSizes 4 2) 6 := by
  sorry

end AntipodalRank
