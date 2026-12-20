# A direct proof of the upper bound A(2k, k) <= 2k + 2

Historical status (2026-12-19): originally written by an AI system as an informal working note
while preparing the Lean 4 statements. It followed steps 3 and 4 of section 2B of
`sources/proof-record-sections-1-2A-2B.md` and replaced steps 1, 2, and 5 without external cited
theorems. That direct argument has since been formalized in pure-kernel Lean 4 in
`AntipodalRank/UpperBound.lean` and `AntipodalRank/Main.lean` (specifically
`AntipodalRank.isAntipodalOfRank_mono` [S1],
`AntipodalRank.card_pos_and_card_neg_of_isAffineDependence` [S2],
`AntipodalRank.exists_abs_eq_of_isAffineDependence` [S3],
`AntipodalRank.two_mul_add_one_le_finrank_vectorSpan` [S4],
`AntipodalRank.card_le_of_isAntipodalOfRank` [M2], and
`AntipodalRank.exists_finset_eq_and_card_le` [M2']), all covered by the archived Lean 4.35.0
kernel receipt (`AntipodalRank/receipt.json` and `AntipodalRank/axioms.out`, standard axioms
only). No human mathematician has yet refereed the proof.

Notation. `S subset R^d` is finite and antipodal of rank `k`. An affine dependence of `S` is a family
`a = (a_v)`, `v in S`, with `sum a_v = 0` and `sum a_v v = 0`. Write `P` and `N` for the sets of
points with `a_v > 0` and `a_v < 0`. For an affine function `F` on `R^d`, `sum a_v F(v) = 0`. For a
`(k + 1)`-subset `Q` of `S`, the map in the definition has coordinates `f_q`, `q in Q`, with
`f_q(q') = 1` if `q' = q` and `0` for the other `q' in Q`. On `S` all `f_q >= 0` and
`sum_q f_q = 1`.

**Step 1 (ledger row S2; `AntipodalRank.card_pos_and_card_neg_of_isAffineDependence` in `AntipodalRank/UpperBound.lean`).** Let `|S| >= k + 1` and let `a` be a dependence that is not zero. Then
`|P| >= k + 1` and `|N| >= k + 1`.

Since `sum a_v = 0` and `a` is not zero, `P` and `N` are both nonempty. Suppose `|P| <= k`. Pick
`q0 in N` and a `(k + 1)`-subset `Q` of `S` that contains `P` and `q0`. Put `F = sum_{q in P} f_q`.
Then `0 <= F <= 1` on `S`, `F = 1` on `P`, and `F(q0) = 0`. From `sum a_v F(v) = 0`,

    sum_{P} a_v = sum_{N} |a_v| F(v) < sum_{N} |a_v| = sum_{P} a_v,

where the inequality is strict because of `q0`. This is a contradiction. Apply the same to `-a` for
the bound on `N`.

**Step 2 (ledger row S3; `AntipodalRank.exists_abs_eq_of_isAffineDependence` in `AntipodalRank/UpperBound.lean`).** Let `a` be a dependence with `|P| = |N| = k + 1`. Then there is `c > 0`
with `a_v = c` on `P` and `a_v = -c` on `N`.

Take `p in P` and `n in N`, let `Q = (N \ {n}) union {p}`, which has `k + 1` points, and let
`F = sum_{q in N \ {n}} f_q`. Then `0 <= F <= 1` on `S`, `F = 1` on `N \ {n}` and `F(p) = 0`. From
`sum a_v F(v) = 0`,

    sum_{N \ {n}} |a_v| <= sum_{N} |a_v| F(v) = sum_{P} a_v F(v) <= sum_{P \ {p}} a_v.

Both `sum_{N} |a_v|` and `sum_{P} a_v` equal the same number, so `a_p <= |a_n|`. The same argument
for `-a` gives `|a_n| <= a_p`. So `a_p = |a_n|` for all `p in P` and `n in N`.

**Step 3 (ledger row S4; `AntipodalRank.two_mul_add_one_le_finrank_vectorSpan` in `AntipodalRank/UpperBound.lean`).** Let `k >= 1` and `|S| = 2k + 3`. Then `dim aff(S) >= 2k + 1`.

Suppose `dim aff(S) <= 2k`. The space of affine dependences of `S` has dimension
`(2k + 3) - (dim aff(S) + 1) >= 2`. So for each `i in S` there is a nonzero dependence `a^i` with
`a^i_i = 0`. By step 1 a nonzero dependence has at least `2k + 2` nonzero entries, so at most one
entry is zero. Hence `a^i` is zero only at `i`, has `k + 1` positive and `k + 1` negative entries,
and by step 2 can be scaled so that its nonzero entries are `1` and `-1`.

Take `i != j` in `S`. Both `a^i + a^j` and `a^i - a^j` are nonzero, since at `i` they take the values
`a^j_i` and `-a^j_i`. At each of the other `2k + 1` points both `a^i` and `a^j` are `1` or `-1`, so
exactly one of `a^i + a^j` and `a^i - a^j` is zero there. Together the two dependences have at least
`2k + 1 >= 3` zero entries. But each has at most one. This is a contradiction.

**Conclusion (ledger rows M2 and M2'; `AntipodalRank.card_le_of_isAntipodalOfRank` and `AntipodalRank.exists_finset_eq_and_card_le` in `AntipodalRank/Main.lean`, using `AntipodalRank.isAntipodalOfRank_mono` for row S1).** A rank-`k` antipodal set in `R^{2k}` with `2k + 3` or more
points would contain a `(2k + 3)`-point subset, which is antipodal of rank `k` (row S1). By step 3
its affine span would have dimension at least `2k + 1`, which is impossible in `R^{2k}`.
