#!/usr/bin/env python3
'''Standalone exact-integer verification for Karpov & Karabekyan (arXiv:2612.15764v1, Section 11).

Verifies on explicit finite test domains (using unconditional runtime `require(...)` checks
that remain active even under `python -O`, whereas general all-`m` theorems are proved in
`Solution.lean` and the companion manuscript):
1. Exact n-voter weak-order range characterization for k-approval (1 <= k < m), plurality (k=1),
   veto (k=m-1), and two-valued positional rules with a top-k cutoff (low weight a < b high
   weight) against Sym(m)-quotiented pseudopolynomial DP and explicit cyclic modular ballots on
   2 <= m <= 7, 1 <= k < m, 1 <= n <= 6 (126 triples, 3,852 compositions, 989 profiles), plus
   reversal duality on 2 <= m <= 7, 1 <= k < m, 1 <= n <= 6 (126 triples).
2. Parity-only refutations (both an even witness pair (2, m*(m-1)) and an odd witness pair
   (3, m*(m-1)+1) for each of 104 parameter pairs (m, k) with 3 <= m <= 15, 1 <= k < m, i.e.,
   208 witness pairs total), plurality [1, m-1] non-monotonicity examples (m=3, k=1 at n=2,3,4
   and m=5, k=1 at n=4,6), whole-range inclusion failures via [m] and m | n*k on 3 <= m <= 15,
   1 <= k < m (104 step-1 checks and 98 step-2 checks with 2*k != m), and half-approval
   (2*k = m) step-2 range inclusion n -> n + 2 on exact DP for m in {2, 4, 6}, starting
   1 <= n <= 4.
3. Exact k-approval voter thresholds on finite grids:
   - strict linear order 2 * n * min(k, m - k) >= m * (m - 1): checked on 2 <= m <= 12,
     1 <= k < m, 1 <= n <= 40 (2,640 instances);
   - universal electorate realizing all 2^(m-1) ordered class-size patterns up to alternative
     relabeling (e.g., 4 patterns and 13 labeled weak orders at m = 3), m | n*k and
     n * min(k, m - k) >= m * (m - 1) with c_r = (n*k)/m + sum_{i<r} m_i - sum_{i>r} m_i:
     checked on 2 <= m <= 8, 1 <= k < m, 1 <= n <= 84 (2,352 instances);
   - plurality Frobenius last-failure value n = m*(m - 2): checked through n = 84 for
     3 <= m <= 8 both directly for the two-level pattern [1, m - 1] and as the last
     gcd-eligible failure across all compositions of m (the all-m proof for [1, m - 1]
     follows from Theorem 3.3(iii) / Remark 4.5 of the manuscript).
4. Balanced 3-valued positional rule w = (0, 1, ..., 1, 2) (plurality-with-veto / best-worst
   voting):
   - exact fixed-n weak-order range against Sym(m) DP + constructive arc/cycle ballot
     realization checked on m in {3, 4, 5} with 1 <= n <= 6 and m = 6 with 1 <= n <= 5
     (328 DP checks, 191 profiles);
   - strict-order threshold (m // 2) * (m // 2 + 1) // 2 and empirical universal thresholds
     n_univ(m) found by stopping at the earliest succeeding n (with search cap 39) for
     3 <= m <= 9, plus centered-score sufficiency at n = m^2 // 4 across all compositions
     for 3 <= m <= 9 (matching m^2 // 4 for odd m in {3, 5, 7, 9} and giving 3, 6, 15 for
     even m in {4, 6, 8}; the general all-odd-m lower bound and all-m sufficiency are proved
     by unselected Lean companions in Solution.lean and Proposition 5.4 of the manuscript).
5. General positional strict-order voter lower bounds (using exact integer ceiling arithmetic)
   checked on 4 rules with m in {4, 5, 6} (stopping at earliest succeeding n <= 14) + 4 explicit
   failing negative controls.
'''

from __future__ import annotations

import argparse
import json
import math
import time
from functools import reduce
from itertools import combinations, permutations
from pathlib import Path


def require(condition: bool, message: str = 'Verification check failed') -> None:
    '''Unconditional runtime check (never stripped by `python -O`).'''
    if not condition:
        raise RuntimeError(message)


def ceil_div(num: int, den: int) -> int:
    '''Exact integer ceiling division ceil(num / den) for den > 0.'''
    require(den > 0, f'ceil_div requires positive denominator, got {den}')
    return -(-num // den)


def compositions(m: int) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []
    for mask in range(1 << (m - 1)):
        parts: list[int] = []
        cur = 1
        for bit in range(m - 1):
            if (mask >> bit) & 1:
                parts.append(cur)
                cur = 1
            else:
                cur += 1
        parts.append(cur)
        out.append(tuple(parts))
    return out


def gcd_list(vals: tuple[int, ...]) -> int:
    return reduce(math.gcd, vals, 0)


def knapsack_witness_c(levels: tuple[int, ...], n: int, target_sum: int) -> list[int] | None:
    '''Pseudopolynomial-time suffix-weight knapsack DP (in numeric target_sum) for
    0 <= c_0 < ... < c_{T-1} <= n with sum_r m_r * c_r = target_sum.
    '''
    t_len = len(levels)
    if t_len > n + 1:
        return None
    min_s = sum(levels[r] * r for r in range(t_len))
    max_s = sum(levels[r] * (n - (t_len - 1 - r)) for r in range(t_len))
    if target_sum < min_s or target_sum > max_s:
        return None
    rem = target_sum - min_s
    cap_u = n - (t_len - 1)
    if rem == 0:
        return list(range(t_len))
    suf = [0] * t_len
    running = 0
    for j in range(t_len - 1, -1, -1):
        running += levels[j]
        suf[j] = running
    inf = cap_u + 1
    dp = [inf] * (rem + 1)
    parent = [(-1, -1)] * (rem + 1)
    dp[0] = 0
    for j, w in enumerate(suf):
        for s in range(w, rem + 1):
            cand = dp[s - w] + 1
            if cand < dp[s]:
                dp[s] = cand
                parent[s] = (s - w, j)
    if dp[rem] > cap_u:
        return None
    x = [0] * t_len
    cur = rem
    while cur > 0:
        prev_s, j = parent[cur]
        x[j] += 1
        cur = prev_s
    c_vals: list[int] = []
    acc = 0
    for r in range(t_len):
        acc += x[r]
        c_vals.append(r + acc)
    return c_vals


def construct_and_verify_two_valued(
    levels: tuple[int, ...], c_vals: list[int], m: int, k: int, n: int
) -> dict:
    a_scores: list[int] = []
    for sz, c_val in zip(levels, c_vals):
        a_scores.extend([c_val] * sz)
    if len(a_scores) != m or sum(a_scores) != n * k:
        return {'ok': False, 'reason': 'bad_score_sum'}
    v_sets: list[set[int]] = []
    pref = 0
    for a_j in a_scores:
        if not (0 <= a_j <= n):
            return {'ok': False, 'reason': 'a_j_out_of_bounds'}
        vj = {(pref + t) % n for t in range(a_j)}
        if len(vj) != a_j:
            return {'ok': False, 'reason': 'vj_wrap_collision'}
        v_sets.append(vj)
        pref += a_j
    ballots: list[list[int]] = []
    for v in range(n):
        approved = [j for j in range(m) if v in v_sets[j]]
        if len(approved) != k:
            return {'ok': False, 'reason': 'voter_budget_mismatch'}
        unapproved = [j for j in range(m) if v not in v_sets[j]]
        b_v = [0] * m
        for pos_idx, j in enumerate(unapproved, start=1):
            b_v[j] = pos_idx
        for pos_idx, j in enumerate(approved, start=m - k + 1):
            b_v[j] = pos_idx
        if sorted(b_v) != list(range(1, m + 1)):
            return {'ok': False, 'reason': 'not_bijection'}
        ballots.append(b_v)
    recomputed = [sum(1 for v in range(n) if ballots[v][j] >= m - k + 1) for j in range(m)]
    if recomputed != a_scores:
        return {'ok': False, 'reason': 'recomputed_mismatch'}
    # Two-valued check with low weight a = -2 < b = 5 high weight
    two_val = [sum(5 if ballots[v][j] >= m - k + 1 else -2 for v in range(n)) for j in range(m)]
    freq_k: dict[int, int] = {}
    for s in recomputed:
        freq_k[s] = freq_k.get(s, 0) + 1
    freq_2v: dict[int, int] = {}
    for s in two_val:
        freq_2v[s] = freq_2v.get(s, 0) + 1
    if tuple(freq_k[s] for s in sorted(freq_k)) != levels:
        return {'ok': False, 'reason': 'pattern_k_mismatch'}
    if tuple(freq_2v[s] for s in sorted(freq_2v)) != levels:
        return {'ok': False, 'reason': 'pattern_2v_mismatch'}
    return {'ok': True}


def exact_k_approval_dp(m: int, k: int, n_max: int) -> dict[int, set[tuple[int, ...]]]:
    ballots = list(combinations(range(m), k))
    states: set[tuple[int, ...]] = {(0,) * m}
    out: dict[int, set[tuple[int, ...]]] = {}
    for step in range(1, n_max + 1):
        nxt: set[tuple[int, ...]] = set()
        for s in states:
            for b in ballots:
                lst = list(s)
                for idx in b:
                    lst[idx] += 1
                lst.sort()
                nxt.add(tuple(lst))
        states = nxt
        pats: set[tuple[int, ...]] = set()
        for s in states:
            pat: list[int] = []
            cur, cnt = s[0], 0
            for x in s:
                if x == cur:
                    cnt += 1
                else:
                    pat.append(cnt)
                    cur, cnt = x, 1
            pat.append(cnt)
            pats.add(tuple(pat))
        out[step] = pats
    return out


def three_valued_witness_dp(levels: tuple[int, ...], n: int) -> list[int] | None:
    '''Exact DP for strictly increasing -n <= c_0 < ... < c_{T-1} <= n with
    sum_r m_r * c_r = 0 and sum_r m_r * max(c_r, 0) <= n.
    '''
    m = sum(levels)
    if n == 1:
        return [-1, 0, 1] if levels == (1, m - 2, 1) else None
    t_len = len(levels)
    if t_len > 2 * n + 1:
        return None
    layers: list[dict[tuple[int, int], tuple[int, tuple[int, int] | None]]] = []
    first_layer: dict[tuple[int, int], tuple[int, tuple[int, int] | None]] = {}
    for c0 in range(-n, n - (t_len - 1) + 1):
        p0 = levels[0] * max(c0, 0)
        if p0 <= n:
            first_layer[(c0, levels[0] * c0)] = (p0, None)
    layers.append(first_layer)
    for r in range(1, t_len):
        rem_after = t_len - 1 - r
        max_cr = n - rem_after
        nxt_layer: dict[tuple[int, int], tuple[int, tuple[int, int] | None]] = {}
        for (prev_c, cur_sum), (pos_sum, _) in layers[-1].items():
            for cr in range(prev_c + 1, max_cr + 1):
                nsum = cur_sum + levels[r] * cr
                npos = pos_sum + levels[r] * max(cr, 0)
                if npos > n:
                    break
                lo_rem = sum(levels[r + 1 + j] * (cr + 1 + j) for j in range(rem_after))
                hi_rem = sum(
                    levels[r + 1 + j] * (n - (rem_after - 1 - j)) for j in range(rem_after)
                )
                if nsum + lo_rem > 0 or nsum + hi_rem < 0:
                    continue
                key = (cr, nsum)
                old = nxt_layer.get(key)
                if old is None or npos < old[0]:
                    nxt_layer[key] = (npos, (prev_c, cur_sum))
        layers.append(nxt_layer)
    best_end = None
    for (c_last, tot_sum), (pos_sum, _) in layers[-1].items():
        if tot_sum == 0 and pos_sum <= n:
            best_end = (c_last, tot_sum)
            break
    if best_end is None:
        return None
    res: list[int] = []
    cur_key: tuple[int, int] | None = best_end
    for r in range(t_len - 1, -1, -1):
        require(cur_key is not None, 'Backpointer unexpectedly None')
        assert cur_key is not None  # for type narrowing only; runtime enforced by require
        res.append(cur_key[0])
        cur_key = layers[r][cur_key][1]
    res.reverse()
    return res


def construct_and_verify_three_valued(
    levels: tuple[int, ...], c_vals: list[int], n: int
) -> dict:
    m = sum(levels)
    d_scores: list[int] = []
    for sz, c_val in zip(levels, c_vals):
        d_scores.extend([c_val] * sz)
    if sum(d_scores) != 0:
        return {'ok': False, 'reason': 'nonzero_sum'}
    pos_tokens = [j for j, d in enumerate(d_scores) for _ in range(max(d, 0))]
    neg_tokens = [j for j, d in enumerate(d_scores) for _ in range(max(-d, 0))]
    p_cnt = len(pos_tokens)
    if p_cnt != len(neg_tokens) or p_cnt > n:
        return {'ok': False, 'reason': 'bad_pos_sum'}
    arcs = list(zip(neg_tokens, pos_tokens))
    rem = n - p_cnt
    if rem == 0:
        pass
    elif rem % 2 == 0:
        for _ in range(rem // 2):
            arcs.extend([(0, 1), (1, 0)])
    elif rem >= 3:
        arcs.extend([(0, 1), (1, 2), (2, 0)])
        for _ in range((rem - 3) // 2):
            arcs.extend([(0, 1), (1, 0)])
    else:
        if p_cnt == 0:
            return {'ok': False, 'reason': 'n1_complete_tie'}
        w, u = arcs.pop(0)
        z = next(x for x in range(m) if x != w and x != u)
        arcs.extend([(w, z), (z, u)])
    if len(arcs) != n or any(w == u for w, u in arcs):
        return {'ok': False, 'reason': 'invalid_arcs'}
    ballots: list[list[int]] = []
    for w, u in arcs:
        b = [0] * m
        b[w] = 1
        b[u] = m
        for pos, x in enumerate((x for x in range(m) if x != w and x != u), start=2):
            b[x] = pos
        ballots.append(b)
    scores_012 = [
        sum(2 if b[j] == m else (0 if b[j] == 1 else 1) for b in ballots) for j in range(m)
    ]
    if scores_012 != [n + d for d in d_scores]:
        return {'ok': False, 'reason': 'score_mismatch'}
    freq: dict[int, int] = {}
    for s in scores_012:
        freq[s] = freq.get(s, 0) + 1
    if tuple(freq[s] for s in sorted(freq)) != levels:
        return {'ok': False, 'reason': 'pattern_mismatch'}
    return {'ok': True}


def exact_three_valued_dp(m: int, n_max: int) -> dict[int, set[tuple[int, ...]]]:
    pairs = [(w, u) for w in range(m) for u in range(m) if w != u]
    states: set[tuple[int, ...]] = {(0,) * m}
    out: dict[int, set[tuple[int, ...]]] = {}
    for step in range(1, n_max + 1):
        nxt: set[tuple[int, ...]] = set()
        for s in states:
            for w, u in pairs:
                lst = list(s)
                lst[w] -= 1
                lst[u] += 1
                lst.sort()
                nxt.add(tuple(lst))
        states = nxt
        pats: set[tuple[int, ...]] = set()
        for s in states:
            pat: list[int] = []
            cur, cnt = s[0], 0
            for x in s:
                if x == cur:
                    cnt += 1
                else:
                    pat.append(cnt)
                    cur, cnt = x, 1
            pat.append(cnt)
            pats.add(tuple(pat))
        out[step] = pats
    return out


def run_all_checks() -> dict:
    t0 = time.perf_counter()

    # Failing controls (enforced via require so `python -O` never bypasses them)
    fc1 = knapsack_witness_c((1, 3), n=2, target_sum=2) is None
    fc2 = not construct_and_verify_two_valued((1, 1), [0, 3], m=2, k=1, n=2)['ok']
    fc3 = not construct_and_verify_two_valued((2, 1), [0, 1], m=3, k=1, n=2)['ok']
    fc4 = not construct_and_verify_three_valued((3,), [0], n=1)['ok']
    require(fc1 and fc2 and fc3 and fc4, 'Failing controls did not trigger!')

    # 1. Exhaustive 2-valued / k-approval DP & ballot construction (2 <= m <= 7, 1 <= k < m, 1 <= n <= 6)
    triples_2v = 0
    comps_2v = 0
    constructed_2v = 0
    dp_cache: dict[tuple[int, int, int], set[tuple[int, ...]]] = {}
    for m in range(2, 8):
        comps = compositions(m)
        require(len(comps) == (1 << (m - 1)), f'Expected 2^(m-1) class-size patterns at m={m}')
        for k in range(1, m):
            by_n = exact_k_approval_dp(m, k, 6)
            for n in range(1, 7):
                triples_2v += 1
                gt = by_n[n]
                dp_cache[(m, k, n)] = gt
                for pat in comps:
                    comps_2v += 1
                    wit = knapsack_witness_c(pat, n, n * k)
                    require((wit is not None) == (pat in gt), f'DP mismatch at {(m, k, n, pat)}')
                    if wit is not None:
                        require(
                            construct_and_verify_two_valued(pat, wit, m, k, n)['ok'],
                            f'Two-valued profile construction failed at {(m, k, n, pat)}',
                        )
                        constructed_2v += 1
            if 2 * k == m:
                for n in range(1, 5):
                    require(
                        dp_cache[(m, k, n)].issubset(dp_cache[(m, k, n + 2)]),
                        f'Half-approval step-2 monotonicity failed at {(m, k, n)}',
                    )

    duality_checks = 0
    for (m, k, n), gt in dp_cache.items():
        require(
            {tuple(reversed(p)) for p in gt} == dp_cache[(m, m - k, n)],
            f'Reversal duality failed at {(m, k, n)}',
        )
        duality_checks += 1

    # 2. Strict-order threshold, universal electorate iff, and plurality Frobenius m*(m-2)
    strict_2v_checks = 0
    for m in range(2, 13):
        strict_pat = (1,) * m
        for k in range(1, m):
            for n in range(1, 41):
                strict_2v_checks += 1
                wit = knapsack_witness_c(strict_pat, n, n * k)
                require(
                    (wit is not None) == (2 * n * min(k, m - k) >= m * (m - 1)),
                    f'Strict-order threshold mismatch at {(m, k, n)}',
                )

    universal_2v_checks = 0
    plurality_frobenius: dict[str, int] = {}
    for m in range(2, 9):
        comps = compositions(m)
        gcds = [gcd_list(p) for p in comps]
        for k in range(1, m):
            last_gcd_fail = 0
            for n in range(1, 85):
                universal_2v_checks += 1
                all_ok = True
                for pat, g in zip(comps, gcds):
                    ok = knapsack_witness_c(pat, n, n * k) is not None
                    if not ok:
                        all_ok = False
                        if (n * k) % g == 0:
                            last_gcd_fail = n
                formula_univ = ((n * k) % m == 0) and (n * min(k, m - k) >= m * (m - 1))
                require(all_ok == formula_univ, f'Universal formula mismatch at {(m, k, n)}')
                if formula_univ:
                    q = (n * k) // m
                    for pat in comps:
                        c_closed = [q + sum(pat[:r]) - sum(pat[r + 1 :]) for r in range(len(pat))]
                        require(0 <= c_closed[0] and c_closed[-1] <= n, 'Centered bounds failed')
                        require(
                            all(c_closed[i] < c_closed[i + 1] for i in range(len(pat) - 1)),
                            'Centered strict monotonicity failed',
                        )
                        require(
                            sum(pat[r] * c_closed[r] for r in range(len(pat))) == n * k,
                            'Centered weighted sum failed',
                        )
            if m >= 3 and k == 1:
                last_one_pred_fail = max(
                    n for n in range(1, 85) if knapsack_witness_c((1, m - 1), n, n) is None
                )
                require(
                    last_one_pred_fail == m * (m - 2),
                    f'Plurality [1, m-1] Frobenius mismatch at m={m}',
                )
                require(last_gcd_fail == m * (m - 2), f'Plurality Frobenius mismatch at m={m}')
                plurality_frobenius[f'm={m}'] = last_gcd_fail

    # 3. Parity-only refutations (even & odd witness pairs across 104 parameter pairs (m, k))
    #    plus whole-range non-monotonicity via complete tie [m] and plurality [1, m-1] examples
    parity_param_pairs = 0
    range_nonmono_step1 = 0
    range_nonmono_step2 = 0
    for m in range(3, 16):
        for k in range(1, m):
            even_wit = (m,) if m == 3 else (1,) * m
            require(knapsack_witness_c(even_wit, 2, 2 * k) is None, 'Even n=2 should fail')
            require(
                knapsack_witness_c(even_wit, m * (m - 1), m * (m - 1) * k) is not None,
                'Even n=m(m-1) should succeed',
            )
            odd_wit = ((1,) * (m - 2) + (2,)) if 2 * k <= m else ((2,) + (1,) * (m - 2))
            require(knapsack_witness_c(odd_wit, 3, 3 * k) is None, 'Odd n=3 should fail')
            require(
                knapsack_witness_c(odd_wit, m * (m - 1) + 1, (m * (m - 1) + 1) * k) is not None,
                'Odd n=m(m-1)+1 should succeed',
            )
            parity_param_pairs += 1
            # Whole-range n -> n+1 non-inclusion via complete tie (m,): n = m works, n = m+1 fails
            require(knapsack_witness_c((m,), m, m * k) is not None, 'Tie [m] at n=m failed')
            require(knapsack_witness_c((m,), m + 1, (m + 1) * k) is None, 'Tie [m] at n=m+1 ok')
            range_nonmono_step1 += 1
            if 2 * k != m:
                require(
                    knapsack_witness_c((m,), m + 2, (m + 2) * k) is None,
                    'Tie [m] at n=m+2 should fail when 2k != m',
                )
                range_nonmono_step2 += 1
    # Specific plurality [1, m-1] non-monotonicity examples
    require(knapsack_witness_c((1, 2), 2, 2) is not None, 'Plurality m=3 n=2 [1,2] failed')
    require(knapsack_witness_c((1, 2), 3, 3) is None, 'Plurality m=3 n=3 [1,2] should fail')
    require(knapsack_witness_c((1, 2), 4, 4) is not None, 'Plurality m=3 n=4 [1,2] failed')
    require(knapsack_witness_c((1, 4), 4, 4) is not None, 'Plurality m=5 n=4 [1,4] failed')
    require(knapsack_witness_c((1, 4), 6, 6) is None, 'Plurality m=5 n=6 [1,4] should fail')

    # 4. Balanced 3-valued rule w = (0, 1, ..., 1, 2): DP + ballot construction + thresholds
    dp_3v_checks = 0
    constructed_3v = 0
    for m, n_lim in ((3, 6), (4, 6), (5, 6), (6, 5)):
        comps = compositions(m)
        by_n_3v = exact_three_valued_dp(m, n_lim)
        for n in range(1, n_lim + 1):
            gt = by_n_3v[n]
            for pat in comps:
                dp_3v_checks += 1
                wit = three_valued_witness_dp(pat, n)
                require((wit is not None) == (pat in gt), f'3-valued DP mismatch at {(m, n, pat)}')
                if wit is not None:
                    require(
                        construct_and_verify_three_valued(pat, wit, n)['ok'],
                        f'3-valued profile construction failed at {(m, n, pat)}',
                    )
                    constructed_3v += 1

    three_val_thresholds = []
    for m in range(3, 10):
        comps = compositions(m)
        strict_pat = (1,) * m
        strict_min = next(
            n for n in range(1, 40) if three_valued_witness_dp(strict_pat, n) is not None
        )
        require(
            strict_min == (m // 2) * (m // 2 + 1) // 2,
            f'3-valued strict threshold mismatch at m={m}',
        )
        univ_min = next(
            n for n in range(1, 40) if all(three_valued_witness_dp(p, n) is not None for p in comps)
        )
        n_bound = (m * m) // 4
        for pat in comps:
            d_closed = [sum(pat[:r]) - sum(pat[r + 1 :]) for r in range(len(pat))]
            require(sum(pat[r] * d_closed[r] for r in range(len(pat))) == 0, '3v sum != 0')
            require(
                sum(pat[r] * max(d_closed[r], 0) for r in range(len(pat))) <= n_bound,
                '3v pos sum > m^2 // 4',
            )
            require(
                construct_and_verify_three_valued(pat, d_closed, n_bound)['ok'],
                f'3v universal profile failed at {(m, pat)}',
            )
        require(univ_min <= n_bound, f'univ_min > m^2 // 4 at m={m}')
        if m % 2 == 1:
            require(univ_min == n_bound, f'odd m={m} univ_min != m^2 // 4')
        three_val_thresholds.append({
            'm': m,
            'strict_min_n': strict_min,
            'universal_min_n': univ_min,
            'm_sq_div_4_bound': n_bound,
        })

    # 5. General positional scoring strict-order lower bounds vs exact permutation DP
    general_checks = 0
    for w in ((0, 0, 1, 2), (0, 0, 0, 1, 2), (0, 0, 1, 1, 2, 2), (0, 0, 0, 1, 2, 3)):
        m = len(w)
        span_m = w[-1] - w[0]
        sigma = sum(x - w[0] for x in w)
        d_vals = len(set(w))
        k_pos = sum(1 for x in w if x > w[0])
        distinct_vecs = sorted(set(permutations(w)))
        cur = {(0,) * m}
        exact_n = None
        for n in range(1, 15):
            nxt = set()
            for st in cur:
                for vec in distinct_vecs:
                    arr = tuple(sorted(st[i] + vec[i] for i in range(m)))
                    if all(arr[i] < arr[i + 1] for i in range(m - 1)):
                        exact_n = n
                        break
                    nxt.add(arr)
                if exact_n is not None:
                    break
            if exact_n is not None:
                break
            cur = nxt
        if exact_n is None:
            raise RuntimeError(f'No strict order found for {w}')
        lb1 = ceil_div(m * (m - 1), 2 * min(sigma, m * span_m - sigma))
        lb2 = ceil_div(m - 1, span_m)
        lb3 = ceil_div(m - 1, k_pos)
        lb4 = next(n for n in range(1, 50) if math.comb(n + d_vals - 1, d_vals - 1) >= m)
        require(exact_n >= max(lb1, lb2, lb3, lb4), f'General lower bound violated for {w}')
        general_checks += 1

    return {
        'pass': True,
        'failing_controls_passed': True,
        'two_valued_dp_triples_verified': triples_2v,
        'two_valued_compositions_verified': comps_2v,
        'two_valued_ballot_profiles_verified': constructed_2v,
        'reversal_duality_triples_verified': duality_checks,
        'strict_order_threshold_cases_verified': strict_2v_checks,
        'universal_electorate_cases_verified': universal_2v_checks,
        'plurality_frobenius_last_fail_m3_to_8': plurality_frobenius,
        'parity_refutation_parameter_pairs_verified': parity_param_pairs,
        'parity_refutation_even_and_odd_witness_pairs_verified': 2 * parity_param_pairs,
        'range_nonmonotonicity_step1_pairs_verified': range_nonmono_step1,
        'range_nonmonotonicity_step2_pairs_verified': range_nonmono_step2,
        'three_valued_dp_checks_verified': dp_3v_checks,
        'three_valued_ballot_profiles_verified': constructed_3v,
        'three_valued_thresholds_m3_to_9': three_val_thresholds,
        'general_positional_rules_verified': general_checks,
        'elapsed_sec': round(time.perf_counter() - t0, 3),
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--json-out', type=Path, default=None)
    args = parser.parse_args()
    summary = run_all_checks()
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(summary, indent=2), encoding='utf-8')
    print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    main()
