/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AntipodalRank

/-!
# Axiom Verification for `AntipodalRank`

Explicit `#print axioms` audit for all 5 main theorems and all 4 supporting theorems.
-/

-- Main theorems (M1–M4, M2')
#print axioms AntipodalRank.exists_isAntipodalOfRank_card_eq
#print axioms AntipodalRank.card_le_of_isAntipodalOfRank
#print axioms AntipodalRank.exists_finset_eq_and_card_le
#print axioms AntipodalRank.isGreatest_antipodalSizes
#print axioms AntipodalRank.isGreatest_antipodalSizes_four_two

-- Supporting theorems (S1–S4)
#print axioms AntipodalRank.isAntipodalOfRank_mono
#print axioms AntipodalRank.card_pos_and_card_neg_of_isAffineDependence
#print axioms AntipodalRank.exists_abs_eq_of_isAffineDependence
#print axioms AntipodalRank.two_mul_add_one_le_finrank_vectorSpan
