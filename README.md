# Antipodal sets of rank k in dimension 2k (Lean 4 Formalization)

A set `S` in `R^d` is antipodal of rank `k` if, for every `k + 1` points of `S`, some affine map sends
`conv(S)` into the standard `k`-simplex and sends those points one-to-one onto its vertices. Let
`A(d, k)` be the largest size of such a set in `R^d`. This pure-kernel Lean 4 package proves that
`A(2k, k) = 2k + 2` for every integer `k >= 1`, and in particular `A(4, 2) = 6`.

All 5 main theorems designated for comparison and 4 supporting theorems are proved unconditionally in pure-kernel
Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) with zero `sorry` in the proved library, zero
`native_decide`, and standard axioms `{propext, Classical.choice, Quot.sound}` only.

This covers the non-strict (Klee-type) notion of rank-`k` antipodality only. Strictly antipodal
sets, Erdős-type antipodal sets, and `A(3k, k)` for `k >= 2` are outside scope (`A(3k, k)` for
`k >= 2` remains open).

## Layout

- `Challenge.lean`: the 3 core definitions and 5 compared main statements (`sorry` placeholders for
  specification comparison).
- `Solution.lean`: re-exports the 5 proved main theorems from `AntipodalRank` matching
  `Challenge.lean` and `comparator.json`.
- `AntipodalRank/Defs.lean`: the 4 definitions (`simplexVertices`, `IsAntipodalOfRank`,
  `antipodalSizes`, `IsAffineDependence`).
- `AntipodalRank/LowerBound.lean`: explicit free-sum-of-simplices construction proving M1
  (`exists_isAntipodalOfRank_card_eq`, size `2k + 2` in `R^(2k)` for `k >= 1`).
- `AntipodalRank/UpperBound.lean`: self-contained proofs of monotonicity (S1), affine-dependence
  support bounds (S2), equal-magnitude rigidity when an affine dependence has exactly `k + 1`
  positive and `k + 1` negative entries (total support `2k + 2`) (S3), and the
  `2k + 1` affine-dimension lower bound for `(2k + 3)`-point rank-`k` antipodal sets (S4).
- `AntipodalRank/Main.lean`: finite and arbitrary-set upper bounds (M2, M2'), exact maximum
  `A(2k, k) = 2k + 2` (M3), and `A(4, 2) = 6` (M4).
- `AntipodalRank/Sanity.lean`: affirmative and negative definition tests plus 8
  hypothesis-satisfiability witnesses covering all parametrized theorems.
- `AntipodalRank/Verify.lean`: `#print axioms` verification for all 9 theorems.
- Companion archive and claims ledger: `https://mathdiscoveries.org/results/naszodi-szilagyi-weiner-antipodal-a2k-k`.

## Build & Verification

Lean `v4.35.0` with Mathlib `v4.35.0`.

```bash
lake build AntipodalRank Solution
lake build AntipodalRank.Sanity AntipodalRank.Verify
```

## Prior Work and Antecedents

- Márton Naszódi, Zsombor Szilágyi, and Mihály Weiner, *Higher rank antipodality*,
  *Mathematika* 71 (2025), no. 4, e70046 (`doi:10.1112/mtk.70046`, `arXiv:2307.16857v3`; full
  text of both the arXiv v3 preprint and the 12-page open-access *Mathematika* article read).
  It defines non-strict rank-`k` antipodality (Section 1, p. 2), proves
  `A(d, k) <= k((k + 1)/k)^d` (Theorem 1, p. 2) and `A(d, k) = d + 1` for `d/2 < k <= d`
  (Theorem 2, p. 3; under the universal `(k + 1)`-subset quantifier, sets with `|S| <= k`
  are vacuously rank-`k` antipodal when `k > d`, e.g., `A(1, 3) >= 3`, while no `(k + 1)`-subset
  in `R^d` with `k > d` can map affinely onto the `k + 1` affinely independent vertices of `Delta_k`),
  and remarks on published p. 4 (arXiv v3 p. 3) that neither theorem
  excludes a rank-2 antipodal set of size 6 in dimension 4.
- L. Danzer and B. Grünbaum, *Über zwei Probleme bezüglich konvexer Körper von P. Erdös und
  von V. L. Klee*, *Math. Z.* 79 (1962), 95–99 (`doi:10.1007/BF01193107`; full 5-page text
  read via the Göttingen GDZ institutional archive, `PPN266833020_0079`). Satz IIa–IIb
  (pp. 96, 98) prove the sharp bound `2^d` for pairwise antipodal sets (`k = 1`) and
  characterize equality by parallelotopes.
- M. Weiner, *Classical, quantum, and general probabilistic state-discrimination profiles*,
  `arXiv:2609.17920` (2026). Recent follow-up citing Naszódi, Szilágyi, and Weiner (2025) without
  determining `A(2k, k)` (Sections 4.3 and 9 read directly).
- Zs. Szilágyi, *Mathematical problems in quantum state discrimination and mutually unbiased bases*,
  PhD dissertation, Budapest University of Technology and Economics (BME), 2026
  (<https://repozitorium.omikk.bme.hu/bitstreams/ea0b9a87-a7da-43b5-a71a-1fdb80b94dca/download>).
  Chapter II incorporates *Mathematika* 71(4) e70046 and reproduces the open remark on a six-point
  rank-2 antipodal set in `R^4` (p. 43).
- V. Klee, *Unsolved problems in intuitive geometry*, mimeographed lecture notes, Seattle (1960).
  Origin of pairwise antipodality (secondary citation via Naszódi, Szilágyi, and Weiner 2025).
- B. Grünbaum, *Strictly antipodal sets*, Israel J. Math. 1 (1963), 5-10 (`doi:10.1007/BF02759795`),
  and *Convex Polytopes*, Graduate Texts in Mathematics 221, 2nd ed., Springer (2003),
  `doi:10.1007/978-1-4613-0019-9` (secondary citations via Naszódi, Szilágyi, and Weiner 2025).
- J. Körner and K. Marton, *New bounds for perfect hashing via information theory*, European J.
  Combin. 9 (1988), no. 6, 523-530 (`doi:10.1016/S0195-6698(88)80048-9`); C. Xing and C. Yuan,
  *Beating the probabilistic lower bound on perfect hashing*, SODA 2021, 33-41
  (`doi:10.1137/1.9781611976465.3`); and S. Della Fiore, S. Costa, and M. Dalai, *Improved bounds
  for (b, k)-hashing*, IEEE Trans. Inform. Theory 68 (2022), no. 8, 4983-4997
  (`doi:10.1109/TIT.2022.3167608`). Perfect-hashing background (secondary citations via Naszódi,
  Szilágyi, and Weiner 2025).
- L. Lami, D. Goldwater, and G. Adesso, *A post-quantum associative memory*, J. Phys. A: Math.
  Theor. 56 (2023), no. 45, 455304 (`doi:10.1088/1751-8121/acfeb7`), and M. Weiner, *Realization
  of an arbitrary structure of perfect distinguishability of states in general probability theory*,
  Rev. Math. Phys. 37 (2025), no. 8, 2450051 (`doi:10.1142/S0129055X2450051X`). General
  probability theory context (secondary citations via Naszódi, Szilágyi, and Weiner 2025).
- A. Barvinok, S. J. Lee, and I. Novik, *Explicit constructions of centrally symmetric k-neighborly
  polytopes and large strictly antipodal sets*, `arXiv:1203.6867` (2012). Contrasted with non-strict
  higher-rank antipodality in the companion literature search log.

## Disclosure

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
