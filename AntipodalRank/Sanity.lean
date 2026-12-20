/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AntipodalRank
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Witnesses for the core definitions and theorem hypotheses

Each theorem below has a complete proof and mentions a definition of the statement file. None
of them uses a theorem of the statement file. They show that the definitions are neither always
true nor always false, and that the simplex and its vertices are the intended ones.
-/

@[expose] public section

namespace AntipodalRank

/-! ### The simplex and its vertices -/

theorem simplexVertices_subset_stdSimplex (k : ℕ) :
    simplexVertices k ⊆ stdSimplex ℝ (Fin (k + 1)) := by
  rintro _ ⟨i, rfl⟩
  exact single_mem_stdSimplex ℝ i

/-- The simplex `Δ_k` has exactly `k + 1` vertices. -/
theorem ncard_simplexVertices (k : ℕ) : (simplexVertices k).ncard = k + 1 := by
  have hinj : Function.Injective
      fun i : Fin (k + 1) => (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ) := by
    intro i j h
    by_contra hne
    have h1 : (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ) i =
        (Pi.single j (1 : ℝ) : Fin (k + 1) → ℝ) i := congrFun h i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
    exact one_ne_zero h1
  unfold simplexVertices
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The simplex `Δ_k` is the convex hull of its vertices. -/
theorem convexHull_simplexVertices (k : ℕ) :
    convexHull ℝ (simplexVertices k) = stdSimplex ℝ (Fin (k + 1)) := by
  apply Set.Subset.antisymm
  · exact convexHull_min (simplexVertices_subset_stdSimplex k) (convex_stdSimplex ℝ _)
  · intro x hx
    have hsum : x = ∑ i, x i • (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    exact (convex_convexHull ℝ (simplexVertices k)).sum_mem (fun i _ => hx.1 i) hx.2
      fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩

/-! ### Sets that are antipodal -/

/-- A set with at most `k` points is antipodal of rank `k`, because it has no `(k + 1)`-element
subset. -/
theorem isAntipodalOfRank_of_card_le {d k : ℕ} (S : Finset (Fin d → ℝ)) (h : S.card ≤ k) :
    IsAntipodalOfRank k (S : Set (Fin d → ℝ)) := by
  intro Q hQ hcard
  have hle := Finset.card_le_card (Finset.coe_subset.mp hQ)
  omega

/-- Rank one in terms of one real-valued affine function for each pair of points. -/
theorem isAntipodalOfRank_one_of_separating {d : ℕ} {S : Set (Fin d → ℝ)}
    (h : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      ∃ g : (Fin d → ℝ) →ᵃ[ℝ] ℝ, g p = 0 ∧ g q = 1 ∧ ∀ x ∈ S, g x ∈ Set.Icc (0 : ℝ) 1) :
    IsAntipodalOfRank 1 S := by
  intro Q hQ hcard
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
  have hp : p ∈ S := hQ (by simp)
  have hq : q ∈ S := hQ (by simp)
  obtain ⟨g, hgp, hgq, hg⟩ := h p hp q hq hpq
  have hne : (Pi.single 0 (1 : ℝ) : Fin (1 + 1) → ℝ) ≠ Pi.single 1 (1 : ℝ) := by
    intro h0
    have h1 := congrFun h0 0
    simp at h1
  let f : (Fin d → ℝ) →ᵃ[ℝ] (Fin (1 + 1) → ℝ) :=
    (AffineMap.lineMap (Pi.single 0 (1 : ℝ) : Fin (1 + 1) → ℝ)
      (Pi.single 1 (1 : ℝ) : Fin (1 + 1) → ℝ) : ℝ →ᵃ[ℝ] (Fin (1 + 1) → ℝ)).comp g
  have hf : ∀ x, f x = AffineMap.lineMap (Pi.single 0 (1 : ℝ) : Fin (1 + 1) → ℝ)
      (Pi.single 1 (1 : ℝ) : Fin (1 + 1) → ℝ) (g x) := fun _ => rfl
  have hfp : f p = Pi.single 0 (1 : ℝ) := by rw [hf, hgp, AffineMap.lineMap_apply_zero]
  have hfq : f q = Pi.single 1 (1 : ℝ) := by rw [hf, hgq, AffineMap.lineMap_apply_one]
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hsub : convexHull ℝ S ⊆ f ⁻¹' stdSimplex ℝ (Fin (1 + 1)) := by
      refine convexHull_min (fun y hy => ?_) ((convex_stdSimplex ℝ _).affine_preimage f)
      rw [Set.mem_preimage, hf]
      exact (convex_stdSimplex ℝ _).lineMap_mem (single_mem_stdSimplex ℝ 0)
        (single_mem_stdSimplex ℝ 1) (hg y hy)
    exact hsub hx
  · intro x hx
    have hx' : x = p ∨ x = q := by simpa using hx
    rcases hx' with h' | h'
    · exact ⟨0, by rw [h', hfp]⟩
    · exact ⟨1, by rw [h', hfq]⟩
  · intro x hx y hy hxy
    have hx' : x = p ∨ x = q := by simpa using hx
    have hy' : y = p ∨ y = q := by simpa using hy
    rcases hx' with h1 | h1 <;> rcases hy' with h2 | h2
    · rw [h1, h2]
    · rw [h1, h2, hfp, hfq] at hxy
      exact absurd hxy hne
    · rw [h1, h2, hfp, hfq] at hxy
      exact absurd hxy.symm hne
    · rw [h1, h2]
  · rintro _ ⟨i, rfl⟩
    have hi : i = 0 ∨ i = 1 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hi with h1 | h1
    · exact ⟨p, by simp, by rw [h1, hfp]⟩
    · exact ⟨q, by simp, by rw [h1, hfq]⟩

/-- The four points `(1,0), (-1,0), (0,1), (0,-1)` of the plane are antipodal of rank one. -/
theorem isAntipodalOfRank_one_cross :
    IsAntipodalOfRank 1 ({![1, 0], ![-1, 0], ![0, 1], ![0, -1]} : Set (Fin 2 → ℝ)) := by
  apply isAntipodalOfRank_one_of_separating
  intro p hp q hq hpq
  have key : ∃ a b : ℝ, a * p 0 + b * p 1 + 1 / 2 = 0 ∧ a * q 0 + b * q 1 + 1 / 2 = 1 ∧
      ∀ x ∈ ({![1, 0], ![-1, 0], ![0, 1], ![0, -1]} : Set (Fin 2 → ℝ)),
        0 ≤ a * x 0 + b * x 1 + 1 / 2 ∧ a * x 0 + b * x 1 + 1 / 2 ≤ 1 := by
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq
    | (refine ⟨1 / 2, 0, ?_, ?_, ?_⟩ <;>
        (try rintro x (rfl | rfl | rfl | rfl)) <;> norm_num <;> done)
    | (refine ⟨-1 / 2, 0, ?_, ?_, ?_⟩ <;>
        (try rintro x (rfl | rfl | rfl | rfl)) <;> norm_num <;> done)
    | (refine ⟨0, 1 / 2, ?_, ?_, ?_⟩ <;>
        (try rintro x (rfl | rfl | rfl | rfl)) <;> norm_num <;> done)
    | (refine ⟨0, -1 / 2, ?_, ?_, ?_⟩ <;>
        (try rintro x (rfl | rfl | rfl | rfl)) <;> norm_num <;> done)
    | (refine ⟨1 / 2, 1 / 2, ?_, ?_, ?_⟩ <;>
        (try rintro x (rfl | rfl | rfl | rfl)) <;> norm_num <;> done)
    | (refine ⟨1 / 2, -1 / 2, ?_, ?_, ?_⟩ <;>
        (try rintro x (rfl | rfl | rfl | rfl)) <;> norm_num <;> done)
    | (refine ⟨-1 / 2, 1 / 2, ?_, ?_, ?_⟩ <;>
        (try rintro x (rfl | rfl | rfl | rfl)) <;> norm_num <;> done)
    | (refine ⟨-1 / 2, -1 / 2, ?_, ?_, ?_⟩ <;>
        (try rintro x (rfl | rfl | rfl | rfl)) <;> norm_num <;> done)
  obtain ⟨a, b, h0, h1, h2⟩ := key
  let g : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
    (a • (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) +
      b • (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)).toAffineMap +
      AffineMap.const ℝ (Fin 2 → ℝ) (1 / 2 : ℝ)
  have hg : ∀ x, g x = a * x 0 + b * x 1 + 1 / 2 := fun _ => rfl
  exact ⟨g, by rw [hg, h0], by rw [hg, h1], fun x hx => by rw [hg]; exact h2 x hx⟩

/-- `4` is the size of a rank-one antipodal set in the plane, and that set has an affine
dependence that is positive at two points and negative at two points. So the hypotheses of M2,
S2 and S3 can be met. -/
theorem exists_cross_card_four_and_dependence :
    ∃ S : Finset (Fin 2 → ℝ), IsAntipodalOfRank 1 (S : Set (Fin 2 → ℝ)) ∧ S.card = 4 ∧
      ∃ α, IsAffineDependence S α ∧ (∃ v ∈ S, α v ≠ 0) ∧
        (S.filter fun v => 0 < α v).card = 1 + 1 ∧
        (S.filter fun v => α v < 0).card = 1 + 1 := by
  have h1 : (![1, 0] : Fin 2 → ℝ) ∉
      ({![-1, 0], ![0, 1], ![0, -1]} : Finset (Fin 2 → ℝ)) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> (have h0 := congrFun h 0; norm_num at h0)
  have h2 : (![-1, 0] : Fin 2 → ℝ) ∉ ({![0, 1], ![0, -1]} : Finset (Fin 2 → ℝ)) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> (have h0 := congrFun h 0; norm_num at h0)
  have h3 : (![0, 1] : Fin 2 → ℝ) ∉ ({![0, -1]} : Finset (Fin 2 → ℝ)) := by
    intro h
    simp only [Finset.mem_singleton] at h
    have h0 := congrFun h 1
    norm_num at h0
  have h4 : (![1, 0] : Fin 2 → ℝ) ≠ ![-1, 0] := fun h => h1 (by rw [h]; simp)
  have h5 : (![0, 1] : Fin 2 → ℝ) ≠ ![0, -1] := fun h => h3 (by rw [h]; simp)
  have hpos : ({![1, 0], ![-1, 0], ![0, 1], ![0, -1]} : Finset (Fin 2 → ℝ)).filter
      (fun v => 0 < v 0 ^ 2 - v 1 ^ 2) = {![1, 0], ![-1, 0]} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · norm_num at h
      · norm_num at h
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by norm_num⟩
      · exact ⟨Or.inr (Or.inl rfl), by norm_num⟩
  have hneg : ({![1, 0], ![-1, 0], ![0, 1], ![0, -1]} : Finset (Fin 2 → ℝ)).filter
      (fun v => v 0 ^ 2 - v 1 ^ 2 < 0) = {![0, 1], ![0, -1]} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h⟩
      · norm_num at h
      · norm_num at h
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by norm_num⟩
  refine ⟨{![1, 0], ![-1, 0], ![0, 1], ![0, -1]}, ?_, ?_, fun x => x 0 ^ 2 - x 1 ^ 2, ⟨?_, ?_⟩,
    ⟨![1, 0], by simp, by norm_num⟩, (congrArg Finset.card hpos).trans (Finset.card_pair h4),
    (congrArg Finset.card hneg).trans (Finset.card_pair h5)⟩
  · simpa only [Finset.coe_insert, Finset.coe_singleton] using isAntipodalOfRank_one_cross
  · rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  · rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    norm_num
  · rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    funext i
    fin_cases i <;> norm_num

theorem four_mem_antipodalSizes : 4 ∈ antipodalSizes 2 1 := by
  obtain ⟨S, hS, hcard, -⟩ := exists_cross_card_four_and_dependence
  exact ⟨S, hS, hcard⟩

/-- The five unit vectors of `ℝ^5` are antipodal of rank one, so the hypotheses of S4 can be met
(with `k = 1`). -/
theorem exists_isAntipodalOfRank_one_card_five :
    ∃ S : Finset (Fin 5 → ℝ),
      IsAntipodalOfRank 1 (S : Set (Fin 5 → ℝ)) ∧ S.card = 2 * 1 + 3 := by
  have hinj : Function.Injective fun i : Fin 5 => (Pi.single i (1 : ℝ) : Fin 5 → ℝ) := by
    intro i j h
    by_contra hne
    have h1 : (Pi.single i (1 : ℝ) : Fin 5 → ℝ) i = (Pi.single j (1 : ℝ) : Fin 5 → ℝ) i :=
      congrFun h i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
    exact one_ne_zero h1
  refine ⟨Finset.univ.image fun i : Fin 5 => (Pi.single i (1 : ℝ) : Fin 5 → ℝ), ?_, ?_⟩
  · apply isAntipodalOfRank_one_of_separating
    intro p hp q hq hpq
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp hq
    obtain ⟨i, rfl⟩ := hp
    obtain ⟨j, rfl⟩ := hq
    have hji : j ≠ i := fun h => hpq (by rw [h])
    refine ⟨(LinearMap.proj j : (Fin 5 → ℝ) →ₗ[ℝ] ℝ).toAffineMap, ?_, ?_, ?_⟩
    · exact Pi.single_eq_of_ne hji _
    · exact Pi.single_eq_same j _
    · intro x hx
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
      obtain ⟨l, rfl⟩ := hx
      change (Pi.single l (1 : ℝ) : Fin 5 → ℝ) j ∈ Set.Icc (0 : ℝ) 1
      by_cases h : j = l
      · subst h
        rw [Pi.single_eq_same]
        norm_num
      · rw [Pi.single_eq_of_ne h]
        norm_num
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-! ### A set that is not antipodal -/

/-- Three collinear points are not antipodal of rank one: the condition fails for the pair
`(0,0), (1,0)`, because the point `(2,0)` would leave the simplex. -/
theorem not_isAntipodalOfRank_one_collinear :
    ¬ IsAntipodalOfRank 1 ({![0, 0], ![1, 0], ![2, 0]} : Set (Fin 2 → ℝ)) := by
  intro h
  have hne : (![0, 0] : Fin 2 → ℝ) ≠ ![1, 0] := by
    intro h0
    have h1 := congrFun h0 0
    norm_num at h1
  obtain ⟨f, hmaps, hbij⟩ := h {![0, 0], ![1, 0]} (by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢
    tauto) (Finset.card_pair hne)
  have m0 : (![0, 0] : Fin 2 → ℝ) ∈
      ((({![0, 0], ![1, 0]} : Finset (Fin 2 → ℝ))) : Set (Fin 2 → ℝ)) := by simp
  have m1 : (![1, 0] : Fin 2 → ℝ) ∈
      ((({![0, 0], ![1, 0]} : Finset (Fin 2 → ℝ))) : Set (Fin 2 → ℝ)) := by simp
  obtain ⟨i, hi⟩ := hbij.mapsTo m0
  obtain ⟨j, hj⟩ := hbij.mapsTo m1
  have hi' : f ![0, 0] = Pi.single i (1 : ℝ) := hi.symm
  have hj' : f ![1, 0] = Pi.single j (1 : ℝ) := hj.symm
  have hij : i ≠ j := by
    intro h0
    exact hne (hbij.injOn m0 m1 (by rw [hi', hj', h0]))
  have hline : (![2, 0] : Fin 2 → ℝ) = AffineMap.lineMap ![0, 0] ![1, 0] (2 : ℝ) := by
    funext t
    fin_cases t <;> norm_num [AffineMap.lineMap_apply]
  have hval : f ![2, 0] i = -1 := by
    rw [hline, AffineMap.apply_lineMap, hi', hj', AffineMap.lineMap_apply]
    norm_num [Pi.single_eq_of_ne hij]
  have hmem : f ![2, 0] ∈ stdSimplex ℝ (Fin (1 + 1)) :=
    hmaps (subset_convexHull ℝ _ (by simp))
  have hnonneg : 0 ≤ f ![2, 0] i := hmem.1 i
  linarith

/-- The zero vector is not a vertex of `Δ_k`. -/
theorem zero_notMem_simplexVertices (k : ℕ) :
    ¬ ((0 : Fin (k + 1) → ℝ) ∈ simplexVertices k) := by
  rintro ⟨i, hi⟩
  have h := congrFun hi i
  simp at h

/-- Constant weight `1` on a singleton rank-1 antipodal set is not an affine dependence. -/
theorem not_isAffineDependence_singleton_one
    (_ : IsAntipodalOfRank 1 (({![0, 0]} : Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ))) :
    ¬ IsAffineDependence ({![0, 0]} : Finset (Fin 2 → ℝ)) (fun _ => (1 : ℝ)) := by
  intro h
  have hsum := h.1
  simp at hsum

/-- There is no 2-point set in `ℝ^0`, so `2 ∉ antipodalSizes 0 1`. -/
theorem two_notMem_antipodalSizes_zero : ¬ (2 ∈ antipodalSizes 0 1) := by
  rintro ⟨S, -, hcard⟩
  obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  apply hxy
  funext i
  exact Fin.elim0 i

/-! ### Hypothesis-satisfiability witnesses bound to the specification theorems -/

theorem witness_exists_isAntipodalOfRank_card_eq :
    ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

theorem witness_card_le_of_isAntipodalOfRank :
    ∃ (k : ℕ) (_ : 1 ≤ k) (S : Finset (Fin (2 * k) → ℝ))
      (_ : IsAntipodalOfRank k (S : Set (Fin (2 * k) → ℝ))), True := by
  obtain ⟨S, hS, -, -⟩ := exists_cross_card_four_and_dependence
  exact ⟨1, le_rfl, S, hS, trivial⟩

theorem witness_exists_finset_eq_and_card_le :
    ∃ (k : ℕ) (_ : 1 ≤ k) (S : Set (Fin (2 * k) → ℝ)) (_ : IsAntipodalOfRank k S), True :=
  ⟨1, le_rfl, {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}, isAntipodalOfRank_one_cross, trivial⟩

theorem witness_isGreatest_antipodalSizes :
    ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

theorem witness_isAntipodalOfRank_mono :
    ∃ (d : ℕ) (k : ℕ) (S : Set (Fin d → ℝ)) (T : Set (Fin d → ℝ))
      (_ : IsAntipodalOfRank k S) (_ : T ⊆ S) (Q : Finset (Fin d → ℝ))
      (_ : (Q : Set (Fin d → ℝ)) ⊆ T) (_ : Q.card = k + 1), True := by
  let S : Set (Fin 2 → ℝ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}
  let Q : Finset (Fin 2 → ℝ) := {![1, 0], ![-1, 0]}
  have hne : (![1, 0] : Fin 2 → ℝ) ≠ ![-1, 0] := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  refine ⟨2, 1, S, (Q : Set (Fin 2 → ℝ)), isAntipodalOfRank_one_cross, ?_, Q, Set.Subset.rfl,
    Finset.card_pair hne, trivial⟩
  intro x hx
  simp only [Q, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> simp [S]

theorem witness_card_pos_and_card_neg_of_isAffineDependence :
    ∃ (d : ℕ) (k : ℕ) (S : Finset (Fin d → ℝ))
      (_ : IsAntipodalOfRank k (S : Set (Fin d → ℝ))) (_ : k + 1 ≤ S.card)
      (α : (Fin d → ℝ) → ℝ) (_ : IsAffineDependence S α) (_ : ∃ v ∈ S, α v ≠ 0), True := by
  obtain ⟨S, hS, hcard, α, hα, hne, -, -⟩ := exists_cross_card_four_and_dependence
  exact ⟨2, 1, S, hS, by omega, α, hα, hne, trivial⟩

theorem witness_exists_abs_eq_of_isAffineDependence :
    ∃ (d : ℕ) (k : ℕ) (S : Finset (Fin d → ℝ))
      (_ : IsAntipodalOfRank k (S : Set (Fin d → ℝ)))
      (α : (Fin d → ℝ) → ℝ) (_ : IsAffineDependence S α)
      (_ : (S.filter fun v => 0 < α v).card = k + 1)
      (_ : (S.filter fun v => α v < 0).card = k + 1), True := by
  obtain ⟨S, hS, -, α, hα, -, hpos, hneg⟩ := exists_cross_card_four_and_dependence
  exact ⟨2, 1, S, hS, α, hα, hpos, hneg, trivial⟩

theorem witness_two_mul_add_one_le_finrank_vectorSpan :
    ∃ (d : ℕ) (k : ℕ) (_ : 1 ≤ k) (S : Finset (Fin d → ℝ))
      (_ : IsAntipodalOfRank k (S : Set (Fin d → ℝ))) (_ : S.card = 2 * k + 3), True := by
  obtain ⟨S, hS, hcard⟩ := exists_isAntipodalOfRank_one_card_five
  exact ⟨5, 1, le_rfl, S, hS, hcard, trivial⟩

end AntipodalRank
