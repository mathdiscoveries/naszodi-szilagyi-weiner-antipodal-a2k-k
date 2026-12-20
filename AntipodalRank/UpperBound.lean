/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AntipodalRank.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Upper bound supporting theorems (S1–S4)

Self-contained proofs of monotonicity (S1), support-size bounds for affine dependences (S2),
equal-magnitude rigidity for affine dependences with exactly `k + 1` positive and `k + 1`
negative entries (total support `2k + 2`) (S3), and the affine dimension lower bound
`2k + 1` for `(2k + 3)`-point rank-`k` antipodal sets (S4).
-/

@[expose] public section

namespace AntipodalRank

section UpperBound

/-- S1. A subset of a rank-`k` antipodal set is rank-`k` antipodal. -/
theorem isAntipodalOfRank_mono {d k : ℕ} {S T : Set (Fin d → ℝ)}
    (hS : IsAntipodalOfRank k S) (hTS : T ⊆ S) : IsAntipodalOfRank k T := by
  intro Q hQT hcard
  obtain ⟨f, hmaps, hbij⟩ := hS Q (hQT.trans hTS) hcard
  exact ⟨f, hmaps.mono_left (convexHull_mono hTS), hbij⟩

private theorem isAffineDependence_neg {d : ℕ} {S : Finset (Fin d → ℝ)}
    {α : (Fin d → ℝ) → ℝ} (hα : IsAffineDependence S α) :
    IsAffineDependence S (fun v => -α v) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_neg_distrib, hα.1, neg_zero]
  · simp only [neg_smul, Finset.sum_neg_distrib, hα.2, neg_zero]

private theorem isAffineDependence_smul {d : ℕ} {S : Finset (Fin d → ℝ)}
    {α : (Fin d → ℝ) → ℝ} (c : ℝ) (hα : IsAffineDependence S α) :
    IsAffineDependence S (fun v => c * α v) := by
  refine ⟨?_, ?_⟩
  · rw [← Finset.mul_sum, hα.1, mul_zero]
  · simp only [mul_smul, ← Finset.smul_sum, hα.2, smul_zero]

private theorem isAffineDependence_add {d : ℕ} {S : Finset (Fin d → ℝ)}
    {α β : (Fin d → ℝ) → ℝ} (hα : IsAffineDependence S α) (hβ : IsAffineDependence S β) :
    IsAffineDependence S (fun v => α v + β v) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_add_distrib, hα.1, hβ.1, add_zero]
  · simp only [add_smul, Finset.sum_add_distrib, hα.2, hβ.2, add_zero]

private theorem isAffineDependence_sub {d : ℕ} {S : Finset (Fin d → ℝ)}
    {α β : (Fin d → ℝ) → ℝ} (hα : IsAffineDependence S α) (hβ : IsAffineDependence S β) :
    IsAffineDependence S (fun v => α v - β v) := by
  simpa [sub_eq_add_neg] using isAffineDependence_add hα (isAffineDependence_neg hβ)

/-- Any affine functional vanishes against an affine dependence. -/
private theorem sum_mul_affineMap_eq_zero {d : ℕ} {S : Finset (Fin d → ℝ)}
    {α : (Fin d → ℝ) → ℝ} (hα : IsAffineDependence S α) (F : (Fin d → ℝ) →ᵃ[ℝ] ℝ) :
    ∑ v ∈ S, α v * F v = 0 := by
  have hterm : ∀ v : Fin d → ℝ, α v * F v = F.linear (α v • v) + α v * F 0 := fun v => by
    have hFv : F v = F.linear v + F 0 := by
      have h := F.map_vadd (0 : Fin d → ℝ) v
      rw [vadd_eq_add, add_zero, vadd_eq_add] at h
      exact h
    rw [hFv, mul_add, map_smul, smul_eq_mul]
  calc ∑ v ∈ S, α v * F v
      = ∑ v ∈ S, (F.linear (α v • v) + α v * F 0) :=
        Finset.sum_congr rfl fun v _ => hterm v
    _ = F.linear (∑ v ∈ S, α v • v) + (∑ v ∈ S, α v) * F 0 := by
        rw [Finset.sum_add_distrib, ← map_sum, ← Finset.sum_mul]
    _ = 0 := by rw [hα.1, hα.2, map_zero, zero_mul, add_zero]

/-- Splitting a weighted sum over `S` into positive and negative parts of `α`. -/
private theorem sum_pos_eq_sum_neg_of_sum_eq_zero {d : ℕ} {S : Finset (Fin d → ℝ)}
    {α g : (Fin d → ℝ) → ℝ} (hzero : ∑ v ∈ S, α v * g v = 0) :
    ∑ v ∈ S.filter (fun v => 0 < α v), α v * g v =
      ∑ v ∈ S.filter (fun v => α v < 0), (-α v) * g v := by
  have h1 : (∑ v ∈ S.filter (fun v => 0 < α v), α v * g v) +
      (∑ v ∈ S.filter (fun v => ¬ (0 < α v)), α v * g v) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, hzero]
  have h2 : ∑ v ∈ S.filter (fun v => ¬ (0 < α v)), α v * g v =
      ∑ v ∈ S.filter (fun v => α v < 0), α v * g v := by
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter fun v => ¬ (0 < α v))
      (fun v => α v < 0)]
    have hzero_rest :
        ∑ v ∈ (S.filter fun v => ¬ (0 < α v)).filter (fun v => ¬ (α v < 0)), α v * g v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      simp only [Finset.mem_filter] at hv
      have hav : α v = 0 := le_antisymm (not_lt.mp hv.1.2) (not_lt.mp hv.2)
      rw [hav, zero_mul]
    have hfilt : (S.filter fun v => ¬ (0 < α v)).filter (fun v => α v < 0) =
        S.filter (fun v => α v < 0) := by
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, not_lt.mpr (le_of_lt h.2)⟩, h.2⟩⟩
    rw [hzero_rest, add_zero, hfilt]
  rw [h2] at h1
  have hneg : ∑ v ∈ S.filter (fun v => α v < 0), (-α v) * g v =
      -(∑ v ∈ S.filter (fun v => α v < 0), α v * g v) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  linarith

private theorem sum_pos_eq_sum_neg {d : ℕ} {S : Finset (Fin d → ℝ)}
    {α : (Fin d → ℝ) → ℝ} (hα : IsAffineDependence S α) :
    ∑ v ∈ S.filter (fun v => 0 < α v), α v =
      ∑ v ∈ S.filter (fun v => α v < 0), (-α v) := by
  have h := sum_pos_eq_sum_neg_of_sum_eq_zero (S := S) (α := α) (g := fun _ => (1 : ℝ))
    (by simpa using hα.1)
  simpa using h

/-- For any `(k + 1)`-subset `Q` of a rank-`k` antipodal set `S` and any `A ⊆ Q`, there is an
affine functional taking values in `[0, 1]` on `S`, equal to `1` on `A`, and `0` on `Q \ A`. -/
private theorem exists_separating_affineMap {d k : ℕ} {S : Finset (Fin d → ℝ)}
    (hS : IsAntipodalOfRank k (S : Set (Fin d → ℝ)))
    {Q A : Finset (Fin d → ℝ)} (hQS : Q ⊆ S) (hQcard : Q.card = k + 1) (hAQ : A ⊆ Q) :
    ∃ F : (Fin d → ℝ) →ᵃ[ℝ] ℝ,
      (∀ v ∈ S, 0 ≤ F v ∧ F v ≤ 1) ∧
      (∀ q ∈ A, F q = 1) ∧
      (∀ q ∈ Q \ A, F q = 0) := by
  classical
  obtain ⟨f, hmaps, hbij⟩ := hS Q (Finset.coe_subset.mpr hQS) hQcard
  have hidx : ∀ q ∈ Q, ∃ i : Fin (k + 1), f q = Pi.single i (1 : ℝ) := fun q hq => by
    obtain ⟨i, hi⟩ := hbij.mapsTo (Finset.mem_coe.mpr hq)
    exact ⟨i, hi.symm⟩
  let I : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun i => ∃ q ∈ A, f q = Pi.single i (1 : ℝ)
  let L : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ I, LinearMap.proj i
  let F : (Fin d → ℝ) →ᵃ[ℝ] ℝ := L.toAffineMap.comp f
  have hF : ∀ x, F x = ∑ i ∈ I, f x i := fun x => by
    simp [F, L]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro v hv
    have hfv : f v ∈ stdSimplex ℝ (Fin (k + 1)) :=
      hmaps (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
    rw [hF]
    refine ⟨Finset.sum_nonneg fun i _ => hfv.1 i, ?_⟩
    calc ∑ i ∈ I, f v i
        ≤ ∑ i : Fin (k + 1), f v i := Finset.sum_le_univ_sum_of_nonneg hfv.1
      _ = 1 := hfv.2
  · intro q hq
    obtain ⟨i₀, hi₀⟩ := hidx q (hAQ hq)
    have hi₀I : i₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, q, hq, hi₀⟩
    rw [hF, hi₀, Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro hnot
      exact absurd hi₀I hnot
  · intro q hq
    have hqQ : q ∈ Q := (Finset.mem_sdiff.mp hq).1
    have hqA : q ∉ A := (Finset.mem_sdiff.mp hq).2
    obtain ⟨i₀, hi₀⟩ := hidx q hqQ
    have hi₀I : i₀ ∉ I := by
      intro hmem
      obtain ⟨a, haA, ha⟩ := (Finset.mem_filter.mp hmem).2
      have hqa : a = q :=
        hbij.injOn (Finset.mem_coe.mpr (hAQ haA)) (Finset.mem_coe.mpr hqQ) (ha.trans hi₀.symm)
      exact hqA (hqa ▸ haA)
    rw [hF, hi₀]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hne : i ≠ i₀ := fun heq => hi₀I (heq ▸ hi)
    simp [Pi.single_eq_of_ne hne]

private theorem card_pos_ge_of_isAffineDependence {d k : ℕ} {S : Finset (Fin d → ℝ)}
    (hS : IsAntipodalOfRank k (S : Set (Fin d → ℝ))) (hcard : k + 1 ≤ S.card)
    {α : (Fin d → ℝ) → ℝ} (hα : IsAffineDependence S α) (hne : ∃ v ∈ S, α v ≠ 0) :
    k + 1 ≤ (S.filter fun v => 0 < α v).card := by
  classical
  set P := S.filter fun v => 0 < α v
  set N := S.filter fun v => α v < 0
  have hN_nonempty : N.Nonempty := by
    by_contra hN_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hN_empty
    have hnonneg : ∀ v ∈ S, 0 ≤ α v := by
      intro v hv
      by_contra hlt
      have hmem : v ∈ N := Finset.mem_filter.mpr ⟨hv, not_le.mp hlt⟩
      rw [hN_empty] at hmem
      exact Finset.notMem_empty v hmem
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hα.1
    obtain ⟨v, hv, hvne⟩ := hne
    exact hvne (hall v hv)
  obtain ⟨q₀, hq₀⟩ := hN_nonempty
  have hq₀S : q₀ ∈ S := (Finset.mem_filter.mp hq₀).1
  have hq₀neg : α q₀ < 0 := (Finset.mem_filter.mp hq₀).2
  by_contra hlt
  have hPle : P.card ≤ k := by omega
  have hq₀P : q₀ ∉ P := by
    intro hmem
    linarith [(Finset.mem_filter.mp hmem).2]
  let P' := insert q₀ P
  have hP'S : P' ⊆ S := Finset.insert_subset hq₀S (Finset.filter_subset _ S)
  have hP'card : P'.card ≤ k + 1 := by
    rw [Finset.card_insert_of_notMem hq₀P]
    omega
  have hrem : k + 1 - P'.card ≤ (S \ P').card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hP'S]
    omega
  obtain ⟨R, hRS, hRcard⟩ := Finset.exists_subset_card_eq hrem
  let Q := P' ∪ R
  have hdisj : Disjoint P' R :=
    Finset.disjoint_of_subset_right hRS disjoint_sdiff_self_right
  have hQS : Q ⊆ S := Finset.union_subset hP'S (hRS.trans Finset.sdiff_subset)
  have hQcard : Q.card = k + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hRcard]
    omega
  have hPQ : P ⊆ Q := (Finset.subset_insert q₀ P).trans Finset.subset_union_left
  obtain ⟨F, hF01, hFP, hFQA⟩ := exists_separating_affineMap hS hQS hQcard hPQ
  have hFq₀ : F q₀ = 0 :=
    hFQA q₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left R (Finset.mem_insert_self q₀ P), hq₀P⟩)
  have hbal := sum_pos_eq_sum_neg_of_sum_eq_zero (sum_mul_affineMap_eq_zero hα F)
  have hLHS : ∑ v ∈ P, α v * F v = ∑ v ∈ P, α v :=
    Finset.sum_congr rfl fun v hv => by rw [hFP v hv, mul_one]
  have hstrict : ∑ v ∈ N, (-α v) * F v < ∑ v ∈ N, (-α v) := by
    refine Finset.sum_lt_sum ?_ ⟨q₀, hq₀, ?_⟩
    · intro v hv
      have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
      have hvneg : 0 < -α v := neg_pos.mpr (Finset.mem_filter.mp hv).2
      nlinarith [(hF01 v hvS).2]
    · rw [hFq₀, mul_zero]
      linarith
  have heq := sum_pos_eq_sum_neg hα
  linarith

/-- S2. In a finite rank-`k` antipodal set with at least `k + 1` points, an affine dependence
that is not zero on the whole set is positive at `k + 1` or more points and negative at `k + 1`
or more points. -/
theorem card_pos_and_card_neg_of_isAffineDependence {d k : ℕ} {S : Finset (Fin d → ℝ)}
    (hS : IsAntipodalOfRank k (S : Set (Fin d → ℝ))) (hcard : k + 1 ≤ S.card)
    {α : (Fin d → ℝ) → ℝ} (hα : IsAffineDependence S α) (hne : ∃ v ∈ S, α v ≠ 0) :
    k + 1 ≤ (S.filter fun v => 0 < α v).card ∧ k + 1 ≤ (S.filter fun v => α v < 0).card := by
  refine ⟨card_pos_ge_of_isAffineDependence hS hcard hα hne, ?_⟩
  have hne' : ∃ v ∈ S, -α v ≠ 0 := by
    obtain ⟨v, hv, hvne⟩ := hne
    exact ⟨v, hv, neg_ne_zero.mpr hvne⟩
  have h := card_pos_ge_of_isAffineDependence hS hcard (isAffineDependence_neg hα) hne'
  have hfilt : (S.filter fun v => 0 < -α v) = (S.filter fun v => α v < 0) := by
    ext v
    simp only [Finset.mem_filter, Right.neg_pos_iff]
  rwa [hfilt] at h

private theorem le_neg_of_card_eq {d k : ℕ} {S : Finset (Fin d → ℝ)}
    (hS : IsAntipodalOfRank k (S : Set (Fin d → ℝ)))
    {α : (Fin d → ℝ) → ℝ} (hα : IsAffineDependence S α)
    (hneg : (S.filter fun v => α v < 0).card = k + 1)
    {p n : Fin d → ℝ}
    (hp : p ∈ S.filter fun v => 0 < α v) (hn : n ∈ S.filter fun v => α v < 0) :
    α p ≤ -α n := by
  classical
  set P := S.filter fun v => 0 < α v
  set N := S.filter fun v => α v < 0
  have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
  have hppos : 0 < α p := (Finset.mem_filter.mp hp).2
  have hnneg : α n < 0 := (Finset.mem_filter.mp hn).2
  let A := N.erase n
  let Q := insert p A
  have hpA : p ∉ A := by
    intro hmem
    have hpN : p ∈ N := Finset.mem_of_mem_erase hmem
    linarith [(Finset.mem_filter.mp hpN).2]
  have hQS : Q ⊆ S :=
    Finset.insert_subset hpS ((Finset.erase_subset n N).trans (Finset.filter_subset _ S))
  have hQcard : Q.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hpA, Finset.card_erase_of_mem hn, hneg]
    omega
  have hAQ : A ⊆ Q := Finset.subset_insert p A
  obtain ⟨F, hF01, hFA, hFQA⟩ := exists_separating_affineMap hS hQS hQcard hAQ
  have hFp : F p = 0 :=
    hFQA p (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self p A, hpA⟩)
  have hbal := sum_pos_eq_sum_neg_of_sum_eq_zero (sum_mul_affineMap_eq_zero hα F)
  have hN_lower : ∑ v ∈ N.erase n, (-α v) ≤ ∑ v ∈ N, (-α v) * F v := by
    calc ∑ v ∈ N.erase n, (-α v)
        = ∑ v ∈ N.erase n, (-α v) * F v :=
          Finset.sum_congr rfl fun v hv => by rw [hFA v hv, mul_one]
      _ ≤ ∑ v ∈ N, (-α v) * F v := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset n N) ?_
          intro v hv _
          have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
          have hvneg : 0 ≤ -α v := le_of_lt (neg_pos.mpr (Finset.mem_filter.mp hv).2)
          exact mul_nonneg hvneg (hF01 v hvS).1
  have hP_upper : ∑ v ∈ P, α v * F v ≤ ∑ v ∈ P.erase p, α v := by
    rw [← Finset.add_sum_erase _ _ hp, hFp, mul_zero, zero_add]
    refine Finset.sum_le_sum fun v hv => ?_
    have hvP : v ∈ P := Finset.mem_of_mem_erase hv
    have hvS : v ∈ S := (Finset.mem_filter.mp hvP).1
    have hvpos : 0 < α v := (Finset.mem_filter.mp hvP).2
    nlinarith [(hF01 v hvS).2]
  have hN_split : (-α n) + ∑ v ∈ N.erase n, (-α v) = ∑ v ∈ N, (-α v) :=
    Finset.add_sum_erase N (fun v => -α v) hn
  have hP_split : α p + ∑ v ∈ P.erase p, α v = ∑ v ∈ P, α v :=
    Finset.add_sum_erase P α hp
  have heq := sum_pos_eq_sum_neg hα
  linarith

/-- S3. In a finite rank-`k` antipodal set, an affine dependence that is positive at exactly
`k + 1` points and negative at exactly `k + 1` points takes only the values `c`, `-c` and `0`
for some `c > 0`. -/
theorem exists_abs_eq_of_isAffineDependence {d k : ℕ} {S : Finset (Fin d → ℝ)}
    (hS : IsAntipodalOfRank k (S : Set (Fin d → ℝ)))
    {α : (Fin d → ℝ) → ℝ} (hα : IsAffineDependence S α)
    (hpos : (S.filter fun v => 0 < α v).card = k + 1)
    (hneg : (S.filter fun v => α v < 0).card = k + 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ S, α v = c ∨ α v = -c ∨ α v = 0 := by
  set P := S.filter fun v => 0 < α v
  set N := S.filter fun v => α v < 0
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hNne : N.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀⟩ := hPne
  obtain ⟨n₀, hn₀⟩ := hNne
  have heq_pn : ∀ p ∈ P, ∀ n ∈ N, α p = -α n := by
    intro p hp n hn
    have hle₁ := le_neg_of_card_eq hS hα hneg hp hn
    have hfilt_pos : (S.filter fun v => 0 < -α v) = N := by
      ext v; simp only [N, Finset.mem_filter, Right.neg_pos_iff]
    have hfilt_neg : (S.filter fun v => -α v < 0) = P := by
      ext v; simp only [P, Finset.mem_filter, neg_lt_zero]
    have hle₂ : -α n ≤ -(-α p) :=
      le_neg_of_card_eq hS (isAffineDependence_neg hα) (by rwa [hfilt_neg])
        (by rwa [hfilt_pos]) (by rwa [hfilt_neg])
    linarith
  refine ⟨α p₀, (Finset.mem_filter.mp hp₀).2, fun v hv => ?_⟩
  rcases lt_trichotomy (α v) 0 with hlt | heq | hgt
  · right; left
    have hvn : v ∈ N := Finset.mem_filter.mpr ⟨hv, hlt⟩
    linarith [heq_pn p₀ hp₀ v hvn]
  · right; right; exact heq
  · left
    have hvp : v ∈ P := Finset.mem_filter.mpr ⟨hv, hgt⟩
    linarith [heq_pn v hvp n₀ hn₀, heq_pn p₀ hp₀ n₀ hn₀]

/-- S4. For `k ≥ 1`, a rank-`k` antipodal set with exactly `2k + 3` points has an affine span
of dimension at least `2k + 1`. -/
theorem two_mul_add_one_le_finrank_vectorSpan {d k : ℕ} (hk : 1 ≤ k)
    {S : Finset (Fin d → ℝ)} (hS : IsAntipodalOfRank k (S : Set (Fin d → ℝ)))
    (hcard : S.card = 2 * k + 3) :
    2 * k + 1 ≤ Module.finrank ℝ (vectorSpan ℝ (S : Set (Fin d → ℝ))) := by
  classical
  by_contra hdim
  have hdim_le : Module.finrank ℝ (vectorSpan ℝ (S : Set (Fin d → ℝ))) ≤ 2 * k := by omega
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := hSne
  set V := vectorSpan ℝ (S : Set (Fin d → ℝ))
  let L : (S → ℝ) →ₗ[ℝ] ℝ × V :=
    { toFun := fun c =>
        (∑ v : S, c v,
         ∑ v : S, c v • (⟨v.1 -ᵥ v₀, vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr v.2)
           (Finset.mem_coe.mpr hv₀)⟩ : V))
      map_add' := fun c₁ c₂ => by
        ext
        · simp [Finset.sum_add_distrib]
        · simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext
        · simp [Finset.mul_sum]
        · simp [mul_smul, Finset.smul_sum] }
  have hker_dim : 2 ≤ Module.finrank ℝ (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℝ (S → ℝ) = 2 * k + 3 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard]
    have hcod : Module.finrank ℝ (ℝ × V) = 1 + Module.finrank ℝ V := by
      rw [Module.finrank_prod, Module.finrank_self]
    have hrng : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (ℝ × V) :=
      Submodule.finrank_le _
    omega
  -- Helper: any nonzero dependence of S has at most 1 zero entry in S.
  have card_zero_le_one : ∀ {γ : (Fin d → ℝ) → ℝ},
      IsAffineDependence S γ → (∃ v ∈ S, γ v ≠ 0) →
      (S.filter fun v => γ v = 0).card ≤ 1 := by
    intro γ hγ hne
    have hpn := card_pos_and_card_neg_of_isAffineDependence hS (by omega) hγ hne
    set P := S.filter fun v => 0 < γ v
    set N := S.filter fun v => γ v < 0
    set Z := S.filter fun v => γ v = 0
    have hdisjPN : Disjoint P N := by
      rw [Finset.disjoint_left]
      intro v hvP hvN
      linarith [(Finset.mem_filter.mp hvP).2, (Finset.mem_filter.mp hvN).2]
    have hdisjZ : Disjoint (P ∪ N) Z := by
      rw [Finset.disjoint_left]
      intro v hvPN hvZ
      have h0 : γ v = 0 := (Finset.mem_filter.mp hvZ).2
      rcases Finset.mem_union.mp hvPN with hvP | hvN
      · linarith [(Finset.mem_filter.mp hvP).2]
      · linarith [(Finset.mem_filter.mp hvN).2]
    have hsub : (P ∪ N) ∪ Z ⊆ S :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S))
        (Finset.filter_subset _ S)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisjZ, Finset.card_union_of_disjoint hdisjPN] at hle
    omega
  -- For each x ∈ S, construct a ±1-valued affine dependence vanishing only at x.
  have exists_pm_one : ∀ x ∈ S,
      ∃ β : (Fin d → ℝ) → ℝ,
        IsAffineDependence S β ∧ β x = 0 ∧
        ∀ v ∈ S, v ≠ x → β v = 1 ∨ β v = -1 := by
    intro x hx
    let ev : LinearMap.ker L →ₗ[ℝ] ℝ :=
      (LinearMap.proj (⟨x, hx⟩ : S)).comp (LinearMap.ker L).subtype
    have hker_ev_pos : 0 < Module.finrank ℝ (LinearMap.ker ev) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ev
      have hrng : Module.finrank ℝ (LinearMap.range ev) ≤ 1 := by
        simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range ev)
      omega
    have hker_ev_ne : LinearMap.ker ev ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_ev_pos
      exact lt_irrefl 0 hker_ev_pos
    obtain ⟨c, hc_ev, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ev_ne
    have hc_ker : L c.1 = 0 := LinearMap.mem_ker.mp c.2
    have hcx : c.1 ⟨x, hx⟩ = 0 := LinearMap.mem_ker.mp hc_ev
    have hc1_ne : c.1 ≠ 0 := fun h0 => hc_ne (Subtype.ext h0)
    let α : (Fin d → ℝ) → ℝ := fun v => if h : v ∈ S then c.1 ⟨v, h⟩ else 0
    have hα_dep : IsAffineDependence S α := by
      have hfst : ∑ v : S, c.1 v = 0 := congrArg Prod.fst hc_ker
      have hsnd_sub : ∑ v : S, c.1 v • (⟨v.1 -ᵥ v₀, vsub_mem_vectorSpan ℝ
          (Finset.mem_coe.mpr v.2) (Finset.mem_coe.mpr hv₀)⟩ : V) = 0 :=
        congrArg Prod.snd hc_ker
      have hsnd : ∑ v : S, c.1 v • (v.1 - v₀) = 0 := by
        have hval := congrArg Subtype.val hsnd_sub
        simpa [Submodule.coe_sum, vsub_eq_sub] using hval
      have hsum1 : ∑ v ∈ S, α v = 0 := by
        rw [← Finset.sum_attach S α]
        simpa [α] using hfst
      have hsum2 : ∑ v ∈ S, α v • v = 0 := by
        have hattach : ∑ v ∈ S, α v • v = ∑ v : S, c.1 v • v.1 := by
          rw [← Finset.sum_attach S (fun v => α v • v)]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp [α, v.2]
        rw [hattach]
        have hexp : ∑ v : S, c.1 v • (v.1 - v₀) =
            (∑ v : S, c.1 v • v.1) - (∑ v : S, c.1 v) • v₀ := by
          simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
        rw [hexp, hfst, zero_smul, sub_zero] at hsnd
        exact hsnd
      exact ⟨hsum1, hsum2⟩
    have hα_ne : ∃ v ∈ S, α v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hc1_ne
      funext ⟨v, hv⟩
      simpa [α, hv] using hall v hv
    have hαx : α x = 0 := by simp [α, hx, hcx]
    have hpn := card_pos_and_card_neg_of_isAffineDependence hS (by omega) hα_dep hα_ne
    set P := S.filter fun v => 0 < α v
    set N := S.filter fun v => α v < 0
    set Z := S.filter fun v => α v = 0
    have hxZ : x ∈ Z := Finset.mem_filter.mpr ⟨hx, hαx⟩
    have hZ_ge : 1 ≤ Z.card := Finset.card_pos.mpr ⟨x, hxZ⟩
    have hZ_le : Z.card ≤ 1 := card_zero_le_one hα_dep hα_ne
    have hZ_eq : Z = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hxZ, fun v hv => by
      have h1 : Z.card = 1 := by omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
      rw [hy, Finset.mem_singleton] at hxZ hv
      rw [hv, hxZ]⟩
    have hdisjPN : Disjoint P N := by
      rw [Finset.disjoint_left]
      intro v hvP hvN
      linarith [(Finset.mem_filter.mp hvP).2, (Finset.mem_filter.mp hvN).2]
    have hdisjZ : Disjoint (P ∪ N) Z := by
      rw [Finset.disjoint_left]
      intro v hvPN hvZ
      have h0 : α v = 0 := (Finset.mem_filter.mp hvZ).2
      rcases Finset.mem_union.mp hvPN with hvP | hvN
      · linarith [(Finset.mem_filter.mp hvP).2]
      · linarith [(Finset.mem_filter.mp hvN).2]
    have hpart : (P ∪ N) ∪ Z = S := by
      ext v
      simp only [P, N, Z, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
      · intro hv
        rcases lt_trichotomy (α v) 0 with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨hv, hlt⟩)
        · exact Or.inr ⟨hv, heq⟩
        · exact Or.inl (Or.inl ⟨hv, hgt⟩)
    have hcard_part : P.card + N.card + Z.card = 2 * k + 3 := by
      have h := congrArg Finset.card hpart
      rw [Finset.card_union_of_disjoint hdisjZ, Finset.card_union_of_disjoint hdisjPN, hcard] at h
      exact h
    have hPcard : P.card = k + 1 := by omega
    have hNcard : N.card = k + 1 := by omega
    obtain ⟨c₀, hc₀_pos, hc₀_vals⟩ :=
      exists_abs_eq_of_isAffineDependence hS hα_dep hPcard hNcard
    let β : (Fin d → ℝ) → ℝ := fun v => c₀⁻¹ * α v
    refine ⟨β, isAffineDependence_smul c₀⁻¹ hα_dep, by simp [β, hαx], fun v hv hvx => ?_⟩
    have hαv_ne : α v ≠ 0 := by
      intro h0
      have hvZ : v ∈ Z := Finset.mem_filter.mpr ⟨hv, h0⟩
      rw [hZ_eq, Finset.mem_singleton] at hvZ
      exact hvx hvZ
    rcases hc₀_vals v hv with h1 | h2 | h3
    · left
      dsimp [β]
      rw [h1, inv_mul_cancel₀ (ne_of_gt hc₀_pos)]
    · right
      dsimp [β]
      rw [h2, mul_neg, inv_mul_cancel₀ (ne_of_gt hc₀_pos)]
    · exact absurd h3 hαv_ne
  -- Choose two distinct points i, j ∈ S and compare βi ± βj on the remaining 2k + 1 points.
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨βi, hβi_dep, hβi_zero, hβi_pm⟩ := exists_pm_one i hi
  obtain ⟨βj, hβj_dep, hβj_zero, hβj_pm⟩ := exists_pm_one j hj
  set γp : (Fin d → ℝ) → ℝ := fun v => βi v + βj v
  set γm : (Fin d → ℝ) → ℝ := fun v => βi v - βj v
  have hβji_ne : βj i ≠ 0 := by
    rcases hβj_pm i hi hij with h1 | h2 <;> linarith
  have hγp_ne : ∃ v ∈ S, γp v ≠ 0 := ⟨i, hi, by simp [γp, hβi_zero, hβji_ne]⟩
  have hγm_ne : ∃ v ∈ S, γm v ≠ 0 := ⟨i, hi, by simp [γm, hβi_zero, hβji_ne]⟩
  have hZp_le : (S.filter fun v => γp v = 0).card ≤ 1 :=
    card_zero_le_one (isAffineDependence_add hβi_dep hβj_dep) hγp_ne
  have hZm_le : (S.filter fun v => γm v = 0).card ≤ 1 :=
    card_zero_le_one (isAffineDependence_sub hβi_dep hβj_dep) hγm_ne
  let R := (S.erase i).erase j
  have hj_er : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hRcard : R.card = 2 * k + 1 := by
    rw [Finset.card_erase_of_mem hj_er, Finset.card_erase_of_mem hi, hcard]
    omega
  have hRsub : R ⊆ (S.filter fun v => γp v = 0) ∪ (S.filter fun v => γm v = 0) := by
    intro v hv
    have hvj : v ≠ j := (Finset.mem_erase.mp hv).1
    have hvi : v ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    have hvS : v ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hβi_pm v hvS hvi with h1 | h1 <;> rcases hβj_pm v hvS hvj with h2 | h2
    · exact Or.inr ⟨hvS, by simp [γm, h1, h2]⟩
    · exact Or.inl ⟨hvS, by simp [γp, h1, h2]⟩
    · exact Or.inl ⟨hvS, by simp [γp, h1, h2]⟩
    · exact Or.inr ⟨hvS, by simp [γm, h1, h2]⟩
  have hRle := Finset.card_le_card hRsub
  have hunion := Finset.card_union_le (S.filter fun v => γp v = 0) (S.filter fun v => γm v = 0)
  omega

end UpperBound

end AntipodalRank
