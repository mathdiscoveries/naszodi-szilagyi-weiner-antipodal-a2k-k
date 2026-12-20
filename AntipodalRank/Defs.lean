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
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

set_option autoImplicit false

/-!
# Antipodal sets of rank `k`: definitions

The core definitions of the specification interface, copied verbatim so that the proof library can
import them independently of `Challenge.lean`.
-/

@[expose] public section

namespace AntipodalRank

/-- The `k + 1` vertices `e_0, ..., e_k` (the standard unit vectors) of the standard simplex
`Δ_k = {x ∈ ℝ^(k+1) : x_i ≥ 0 for all i, ∑ x_i = 1}`, which is Mathlib's
`stdSimplex ℝ (Fin (k + 1))`. -/
def simplexVertices (k : ℕ) : Set (Fin (k + 1) → ℝ) :=
  Set.range fun i : Fin (k + 1) => Pi.single i (1 : ℝ)

/-- `S ⊆ ℝ^d` is antipodal of rank `k`: for every `(k + 1)`-element subset `Q` of `S` there is
an affine map that sends the convex hull of `S` into `Δ_k` and sends `Q` bijectively onto the
vertex set of `Δ_k`. Other points of `S` may also go to vertices (the non-strict notion).

The paper takes an affine map defined only on `conv S`. Here `f` is an affine map on all of
`ℝ^d`. The two notions agree: an affine map on a convex hull extends to the whole space, and
the restriction of a global affine map to the hull is affine.

A set with at most `k` points satisfies the condition vacuously. -/
def IsAntipodalOfRank {d : ℕ} (k : ℕ) (S : Set (Fin d → ℝ)) : Prop :=
  ∀ Q : Finset (Fin d → ℝ), (Q : Set (Fin d → ℝ)) ⊆ S → Q.card = k + 1 →
    ∃ f : (Fin d → ℝ) →ᵃ[ℝ] (Fin (k + 1) → ℝ),
      Set.MapsTo f (convexHull ℝ S) (stdSimplex ℝ (Fin (k + 1))) ∧
        Set.BijOn f (Q : Set (Fin d → ℝ)) (simplexVertices k)

/-- The sizes of the finite rank-`k` antipodal sets in `ℝ^d`. The paper's `A(d, k)` is the
greatest element of this set. -/
def antipodalSizes (d k : ℕ) : Set ℕ :=
  {n | ∃ S : Finset (Fin d → ℝ), IsAntipodalOfRank k (S : Set (Fin d → ℝ)) ∧ S.card = n}

/-- `α` gives an affine dependence of the finite set `S`: `∑_{v ∈ S} α_v = 0` and
`∑_{v ∈ S} α_v v = 0`. Values of `α` outside `S` play no role. -/
def IsAffineDependence {d : ℕ} (S : Finset (Fin d → ℝ)) (α : (Fin d → ℝ) → ℝ) : Prop :=
  ∑ v ∈ S, α v = 0 ∧ ∑ v ∈ S, α v • v = 0

end AntipodalRank
