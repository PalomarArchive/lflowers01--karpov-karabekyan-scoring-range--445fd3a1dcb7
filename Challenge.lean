/-
Copyright 2026 Lucas Daniel Flowers

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Monotone.Basic

/-!
# Challenge: Fixed-Electorate Weak-Order Ranges of Positional Scoring Rules

Self-frozen formalization addressing the Section 11 open questions of Alexander Karpov and
Daniel Karabekyan, *A Proof of the Kelly–Qi Conjecture on the Range of Borda's Rule*
(`arXiv:2612.15764v1`, December 2026, Section 11, p. 18):

> "For scoring rules other than Borda's, the range of the ranking for a fixed number of voters
> is open: which weak orders occur, is the answer again described by a parity condition, and how
> many voters are needed?"

Definitions follow Section 1.2 of Karpov and Karabekyan transparently on `Fin m`: a linear ballot
is a bijection `Equiv.Perm (Fin m)` from alternatives to ranks `{0, ..., m - 1}` (`0` bottom,
`m - 1` top), `positionalScore` sums integer rank weights `w : Fin m → ℤ` across voters, and a
weak-order pattern `L = [m₁, ..., m_T]` partitions `Fin m` into `T` nonempty indifference classes
of sizes `m₁, ..., m_T` ordered from lowest score to highest.
-/

@[expose] public section

namespace ScoringRange

/-- A linear ballot on `m` alternatives `Fin m` is a bijection `Equiv.Perm (Fin m)` assigning each
alternative its rank in `{0, ..., m - 1}` from bottom (`0`) to top (`m - 1`). -/
abbrev LinearBallot (m : ℕ) : Type :=
  Equiv.Perm (Fin m)

/-- An `n`-voter profile of linear ballots on `m` alternatives. -/
abbrev Profile (n m : ℕ) : Type :=
  Fin n → LinearBallot m

/-- Total positional score assigned to alternative `x` by profile `P` under integer weight vector
`w : Fin m → ℤ`. -/
def positionalScore {n m : ℕ} (w : Fin m → ℤ) (P : Profile n m) (x : Fin m) : ℤ :=
  ∑ v : Fin n, w (P v x)

/-- Weight vector of `k`-approval on `m` alternatives: awards `1` to the top `k` ranks
(`m ≤ pos.val + k`, i.e. `pos.val ∈ {m - k, ..., m - 1}` when `k ≤ m`) and `0` otherwise. -/
def kApprovalWeight (m k : ℕ) (pos : Fin m) : ℤ :=
  if m ≤ pos.val + k then 1 else 0

/-- Weight vector of plurality (`1`-approval) on `m` alternatives. -/
def pluralityWeight (m : ℕ) : Fin m → ℤ :=
  kApprovalWeight m 1

/-- Weight vector of veto (`(m - 1)`-approval, or anti-plurality) on `m` alternatives. -/
def vetoWeight (m : ℕ) : Fin m → ℤ :=
  kApprovalWeight m (m - 1)

/-- Weight vector of the balanced three-valued rule (plurality-with-veto, `(0, 1, ..., 1, 2)` on
`m ≥ 3` alternatives, positive-affinely equivalent to `(-1, 0, ..., 0, +1)`): awards `2` to the
top rank `m - 1`, `0` to the bottom rank `0`, and `1` to all intermediate ranks. -/
def pluralityWithVetoWeight (m : ℕ) (pos : Fin m) : ℤ :=
  if pos.val + 1 = m then 2 else if pos.val = 0 then 0 else 1

/-- Weight vector of Borda's rule (`pos ↦ pos.val + 1`, awarding `{1, ..., m}`), matching
Karpov and Karabekyan, Section 1.2. -/
def bordaWeight (m : ℕ) (pos : Fin m) : ℤ :=
  (pos.val : ℤ) + 1

/-- `k`-approval score vector induced by an `n`-voter profile `P`. -/
abbrev kApprovalScore {n m : ℕ} (k : ℕ) (P : Profile n m) : Fin m → ℤ :=
  positionalScore (kApprovalWeight m k) P

/-- Plurality score vector induced by an `n`-voter profile `P`. -/
abbrev pluralityScore {n m : ℕ} (P : Profile n m) : Fin m → ℤ :=
  positionalScore (pluralityWeight m) P

/-- Veto score vector induced by an `n`-voter profile `P`. -/
abbrev vetoScore {n m : ℕ} (P : Profile n m) : Fin m → ℤ :=
  positionalScore (vetoWeight m) P

/-- Balanced three-valued (plurality-with-veto) score vector induced by an `n`-voter profile `P`. -/
abbrev pluralityWithVetoScore {n m : ℕ} (P : Profile n m) : Fin m → ℤ :=
  positionalScore (pluralityWithVetoWeight m) P

/-- Borda score vector induced by an `n`-voter profile `P`. -/
abbrev bordaScore {n m : ℕ} (P : Profile n m) : Fin m → ℤ :=
  positionalScore (bordaWeight m) P

/-- An integer positional weight vector `w : Fin m → ℤ` is two-valued with top-`k` cutoff if it
assigns a low weight `a` to the bottom `m - k` ranks and a strictly higher weight `b > a` to the
top `k` ranks. -/
def IsTwoValuedWeight (m k : ℕ) (w : Fin m → ℤ) : Prop :=
  ∃ a b : ℤ, a < b ∧ ∀ pos : Fin m, w pos = if m ≤ pos.val + k then b else a

/-- Score function `score : Fin m → ℤ` has weak-order level-size pattern `L = [m₁, ..., m_T]`
(listed from lowest score to highest, matching Karpov and Karabekyan, Section 1.2) if `Fin m`
partitions into `T = L.length` pairwise disjoint nonempty cells `X₀, ..., X_{T-1}` of sizes
`(X i).card = L[i] > 0` with constant score `c i` on each cell `X i` and strictly increasing
scores `c 0 < ... < c (T - 1)`. -/
def HasWeakOrderPattern {m : ℕ} (score : Fin m → ℤ) (L : List ℕ) : Prop :=
  ∃ (X : Fin L.length → Finset (Fin m)) (c : Fin L.length → ℤ),
    (∀ i j : Fin L.length, i ≠ j → Disjoint (X i) (X j)) ∧
    (∀ x : Fin m, ∃ i : Fin L.length, x ∈ X i) ∧
    (∀ i : Fin L.length, 0 < L[i.val]'i.isLt ∧ (X i).card = L[i.val]'i.isLt) ∧
    StrictMono c ∧
    (∀ i : Fin L.length, ∀ x ∈ X i, score x = c i)

/-- Weak-order pattern `L` is attainable with `n` voters on `m` alternatives under positional
weight vector `w` if some `n`-voter profile `P : Profile n m` induces pattern `L`. -/
def IsAttainablePattern (n m : ℕ) (w : Fin m → ℤ) (L : List ℕ) : Prop :=
  ∃ P : Profile n m, HasWeakOrderPattern (positionalScore w P) L

/-- **Exact fixed-electorate weak-order range of `k`-approval:** for `n ≥ 1` voters and
`1 ≤ k < m`, a pattern `L = [m₁, ..., m_T]` is induced by some `n`-voter profile under
`k`-approval if and only if all `m_i > 0`, `∑ m_i = m`, and there exist strictly increasing
integers `0 ≤ c₀ < ... < c_{T-1} ≤ n` with `∑ m_i c_i = n k`. -/
theorem kApproval_attainable_iff {n m k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkm : k < m) (L : List ℕ) :
    IsAttainablePattern n m (kApprovalWeight m k) L ↔
      (∀ i : Fin L.length, 0 < L[i.val]'i.isLt) ∧
      L.sum = m ∧
      ∃ c : Fin L.length → ℕ,
        StrictMono c ∧
        (∀ i : Fin L.length, c i ≤ n) ∧
        (∑ i : Fin L.length, L[i.val]'i.isLt * c i) = n * k := by
  sorry

/-- **Positive-affine invariance for two-valued positional scoring rules:** any two-valued
integer positional weight vector `w` with top-`k` cutoff has the exact same `n`-voter weak-order
range as `k`-approval. -/
theorem twoValued_attainable_iff {n m k : ℕ} {w : Fin m → ℤ}
    (hw : IsTwoValuedWeight m k w) (L : List ℕ) :
    IsAttainablePattern n m w L ↔ IsAttainablePattern n m (kApprovalWeight m k) L := by
  sorry

/-- **Reversal duality between `k`-approval and `(m - k)`-approval:** for `k ≤ m`, pattern `L`
is attainable under `k`-approval if and only if `L.reverse` is attainable under
`(m - k)`-approval (in particular equating the veto range with reversed plurality patterns). -/
theorem kApproval_duality_iff {n m k : ℕ}
    (hk : k ≤ m) (L : List ℕ) :
    IsAttainablePattern n m (kApprovalWeight m k) L ↔
      IsAttainablePattern n m (kApprovalWeight m (m - k)) L.reverse := by
  sorry

/-- **Refutation of parity-only dependence for even electorates (`n ≥ 2`):** for every `m ≥ 3`
and every `1 ≤ k < m`, there exist even electorate sizes `n₁, n₂ ≥ 2` whose `k`-approval
weak-order ranges differ. -/
theorem kApproval_parity_refutation_even {m k : ℕ}
    (hm : 3 ≤ m) (hk : 1 ≤ k) (hkm : k < m) :
    ∃ n₁ n₂ : ℕ, 2 ≤ n₁ ∧ 2 ≤ n₂ ∧ Even n₁ ∧ Even n₂ ∧
      ∃ L : List ℕ,
        IsAttainablePattern n₂ m (kApprovalWeight m k) L ∧
        ¬ IsAttainablePattern n₁ m (kApprovalWeight m k) L := by
  sorry

/-- **Refutation of parity-only dependence for odd electorates (`n ≥ 3`):** for every `m ≥ 3`
and every `1 ≤ k < m`, there exist odd electorate sizes `n₁, n₂ ≥ 3` whose `k`-approval
weak-order ranges differ. -/
theorem kApproval_parity_refutation_odd {m k : ℕ}
    (hm : 3 ≤ m) (hk : 1 ≤ k) (hkm : k < m) :
    ∃ n₁ n₂ : ℕ, 3 ≤ n₁ ∧ 3 ≤ n₂ ∧ Odd n₁ ∧ Odd n₂ ∧
      ∃ L : List ℕ,
        IsAttainablePattern n₂ m (kApprovalWeight m k) L ∧
        ¬ IsAttainablePattern n₁ m (kApprovalWeight m k) L := by
  sorry

/-- **Exact voter threshold for strict linear rankings under `k`-approval:** for `n ≥ 1` and
`1 ≤ k < m`, the strict-order pattern `List.replicate m 1` is attainable under `k`-approval if
and only if `m (m - 1) ≤ 2 n min(k, m - k)`. -/
theorem kApproval_strictOrder_iff {n m k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkm : k < m) :
    IsAttainablePattern n m (kApprovalWeight m k) (List.replicate m 1) ↔
      m * (m - 1) ≤ 2 * n * min k (m - k) := by
  sorry

/-- **Exact two-level `[1, m - 1]` characterization:** for `n ≥ 1` and `1 ≤ k < m`, the two-level
pattern `[1, m - 1]` is attainable under `k`-approval if and only if
`⌊n k / m⌋ + 1 ≤ ⌊n k / (m - 1)⌋` (which fails non-monotonically at `m = 3, k = 1, n = 3`
between `n = 2` and `n = 4`). -/
theorem kApproval_twoLevel_one_pred_iff {n m k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkm : k < m) :
    IsAttainablePattern n m (kApprovalWeight m k) [1, m - 1] ↔
      (n * k) / m + 1 ≤ (n * k) / (m - 1) := by
  sorry

/-- **Exact characterization of universal electorates for `k`-approval:** for `n ≥ 1` and
`1 ≤ k < m`, an electorate of `n` voters realizes every positive composition `L` of `m` (all
`2^(m - 1)` ordered class-size patterns up to alternative relabeling; e.g., `4` patterns and `13`
labeled weak orders at `m = 3`) under `k`-approval if and only if `m ∣ n * k` and
`m * (m - 1) ≤ n * min k (m - k)`. -/
theorem kApproval_universal_electorate_iff {n m k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkm : k < m) :
    (∀ L : List ℕ, (∀ i : Fin L.length, 0 < L[i.val]'i.isLt) → L.sum = m →
      IsAttainablePattern n m (kApprovalWeight m k) L) ↔
      m ∣ n * k ∧ m * (m - 1) ≤ n * min k (m - k) := by
  sorry

/-- **Asymptotic `gcd` completeness of `k`-approval:** for every `1 ≤ k < m`, there exists a
threshold `N₀` such that for all `n ≥ N₀` and every positive composition `L` of `m`, `L` is
attainable under `k`-approval if and only if `gcd(L) ∣ n * k`. -/
theorem kApproval_gcd_complete_eventually {m k : ℕ}
    (hk : 1 ≤ k) (hkm : k < m) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ L : List ℕ,
      (∀ i : Fin L.length, 0 < L[i.val]'i.isLt) → L.sum = m →
        (IsAttainablePattern n m (kApprovalWeight m k) L ↔
          List.foldr Nat.gcd 0 L ∣ n * k) := by
  sorry

/-- **Single-voter weak-order range of the balanced three-valued rule (`n = 1, m ≥ 3`):** under
`pluralityWithVetoWeight m` (`(0, 1, ..., 1, 2)`), a pattern `L` is attainable with `1` voter if
and only if `L = [1, m - 2, 1]`. -/
theorem pluralityWithVeto_attainable_one_iff {m : ℕ}
    (hm : 3 ≤ m) (L : List ℕ) :
    IsAttainablePattern 1 m (pluralityWithVetoWeight m) L ↔
      L = [1, m - 2, 1] := by
  sorry

/-- **Exact fixed-electorate weak-order range of the balanced three-valued rule (`n ≥ 2, m ≥ 3`):**
under `pluralityWithVetoWeight m` (`(0, 1, ..., 1, 2)`), a pattern `L = [m₁, ..., m_T]` is
attainable with `n ≥ 2` voters if and only if all `m_i > 0`, `∑ m_i = m`, and there exist
strictly increasing integers `-n ≤ c₀ < ... < c_{T-1} ≤ n` with `∑ m_i c_i = 0` and
`∑ m_i max(c_i, 0) ≤ n`. -/
theorem pluralityWithVeto_attainable_iff {n m : ℕ}
    (hn : 2 ≤ n) (hm : 3 ≤ m) (L : List ℕ) :
    IsAttainablePattern n m (pluralityWithVetoWeight m) L ↔
      (∀ i : Fin L.length, 0 < L[i.val]'i.isLt) ∧
      L.sum = m ∧
      ∃ c : Fin L.length → ℤ,
        StrictMono c ∧
        (∀ i : Fin L.length, -(n : ℤ) ≤ c i ∧ c i ≤ (n : ℤ)) ∧
        (∑ i : Fin L.length, (L[i.val]'i.isLt : ℤ) * c i) = 0 ∧
        (∑ i : Fin L.length, (L[i.val]'i.isLt : ℤ) * max (c i) 0) ≤ (n : ℤ) := by
  sorry

/-- **Exact strict-order voter threshold for the balanced three-valued rule (`n ≥ 1, m ≥ 3`):**
`List.replicate m 1` is attainable under `pluralityWithVetoWeight m` if and only if
`(m / 2) * (m / 2 + 1) / 2 ≤ n`. -/
theorem pluralityWithVeto_strictOrder_iff {n m : ℕ}
    (hn : 1 ≤ n) (hm : 3 ≤ m) :
    IsAttainablePattern n m (pluralityWithVetoWeight m) (List.replicate m 1) ↔
      (m / 2) * (m / 2 + 1) / 2 ≤ n := by
  sorry

/-- **General integer positional scoring rule strict-order voter lower bounds:** for `m ≥ 2` and
any integer weight vector `w : Fin m → ℤ` bounded in `[a, b]`, realizing a strict ranking
requires both `m (m - 1) ≤ 2 n min(∑ (w - a), ∑ (b - w))` and `m - 1 ≤ n (b - a)`. -/
theorem positional_strictOrder_int_lower_bound {n m : ℕ} {w : Fin m → ℤ} {a b : ℤ}
    (hm : 2 ≤ m) (hlo : ∀ pos : Fin m, a ≤ w pos) (hhi : ∀ pos : Fin m, w pos ≤ b)
    (hatt : IsAttainablePattern n m w (List.replicate m 1)) :
    (m * (m - 1) : ℤ) ≤
        2 * (n : ℤ) * min (∑ pos : Fin m, (w pos - a)) (∑ pos : Fin m, (b - w pos)) ∧
      (m - 1 : ℤ) ≤ (n : ℤ) * (b - a) := by
  sorry

/-- **General bounded-support positional scoring rule strict-order voter lower bound:** for
`m ≥ 2` and any weight vector `w : Fin m → ℤ` equal to its minimum `a` outside the top `k`
positions (`pos.val + k < m → w pos = a`), realizing a strict ranking requires `m - 1 ≤ n * k`. -/
theorem positional_strictOrder_support_lower_bound {n m k : ℕ} {w : Fin m → ℤ} {a : ℤ}
    (hm : 2 ≤ m) (hlo : ∀ pos : Fin m, a ≤ w pos)
    (hsupp : ∀ pos : Fin m, pos.val + k < m → w pos = a)
    (hatt : IsAttainablePattern n m w (List.replicate m 1)) :
    m - 1 ≤ n * k := by
  sorry

end ScoringRange
