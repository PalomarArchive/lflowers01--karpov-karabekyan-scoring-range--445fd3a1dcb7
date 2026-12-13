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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.SplitIfs

/-!
# Solution: Fixed-Electorate Weak-Order Ranges of Positional Scoring Rules

Self-contained, `sorry`-free, `native_decide`-free Lean 4 formalization proving all `14`
target theorems in `Challenge.lean` (`comparator.json`) together with constructive combinatorial
realization engines (`ScoringRange.Combinatorial`), arithmetic threshold and Frobenius engines
(`ScoringRange.Arithmetic`), partition bridges (`ScoringRange.Bridge`), and unselected companion
theorems (`kApproval_half_step_two`, `plurality_frobenius_obstruction`,
`pluralityWithVeto_universal_of_quarter_sq`, `pluralityWithVeto_odd_universal_not_attainable`,
and `exists_profile_relabel_cells`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

/-! # Part 1: Core Definitions & Foundational Structural Lemmas -/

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

/-! ### Foundational Structural Lemmas -/

/-- When `k ≤ m`, `kApprovalWeight m k` agrees with `m - k ≤ pos.val`. -/
theorem kApprovalWeight_eq_sub {m k : ℕ} (hk : k ≤ m) (pos : Fin m) :
    kApprovalWeight m k pos = if m - k ≤ pos.val then 1 else 0 := by
  unfold kApprovalWeight
  split_ifs <;> omega

/-- On `Fin m`, `vetoWeight m` awards `1` to every rank `pos.val > 0` and `0` to rank `0`. -/
theorem vetoWeight_eq_pos {m : ℕ} (pos : Fin m) :
    vetoWeight m pos = if 0 < pos.val then 1 else 0 := by
  have hlt : pos.val < m := pos.isLt
  unfold vetoWeight kApprovalWeight
  split_ifs <;> omega

/-- For `m ≥ 2`, `pluralityWithVetoWeight m` decomposes as `pluralityWeight m + vetoWeight m`. -/
theorem pluralityWithVetoWeight_eq_add {m : ℕ} (hm : 2 ≤ m) (pos : Fin m) :
    pluralityWithVetoWeight m pos = pluralityWeight m pos + vetoWeight m pos := by
  have hlt : pos.val < m := pos.isLt
  unfold pluralityWithVetoWeight pluralityWeight vetoWeight kApprovalWeight
  split_ifs <;> omega

/-- Every `k`-approval weight lies in `[0, 1]`. -/
theorem kApprovalWeight_bounds (m k : ℕ) (pos : Fin m) :
    0 ≤ kApprovalWeight m k pos ∧ kApprovalWeight m k pos ≤ 1 := by
  unfold kApprovalWeight
  split_ifs <;> omega

/-- Every `k`-approval score of an `n`-voter profile lies in `[0, n]`. -/
theorem kApprovalScore_bounds {n m : ℕ} (k : ℕ) (P : Profile n m) (x : Fin m) :
    0 ≤ kApprovalScore k P x ∧ kApprovalScore k P x ≤ n := by
  constructor
  · exact Finset.sum_nonneg (fun v _ => (kApprovalWeight_bounds m k (P v x)).1)
  · calc
      kApprovalScore k P x = ∑ v : Fin n, kApprovalWeight m k (P v x) := rfl
      _ ≤ ∑ _v : Fin n, (1 : ℤ) :=
        Finset.sum_le_sum (fun v _ => (kApprovalWeight_bounds m k (P v x)).2)
      _ = n := by simp

/-- Equivalence between `HasWeakOrderPattern` and the level-score-free partition formulation. -/
theorem hasWeakOrderPattern_iff_cellwise {m : ℕ} (score : Fin m → ℤ) (L : List ℕ) :
    HasWeakOrderPattern score L ↔
      ∃ X : Fin L.length → Finset (Fin m),
        (∀ i j : Fin L.length, i ≠ j → Disjoint (X i) (X j)) ∧
        (∀ x : Fin m, ∃ i : Fin L.length, x ∈ X i) ∧
        (∀ i : Fin L.length, 0 < L[i.val] ∧ (X i).card = L[i.val]) ∧
        (∀ i : Fin L.length, ∀ x ∈ X i, ∀ y ∈ X i, score x = score y) ∧
        (∀ i j : Fin L.length, i < j → ∀ x ∈ X i, ∀ y ∈ X j, score x < score y) := by
  constructor
  · rintro ⟨X, c, hdisj, hcov, hcard, hmono, hsc⟩
    refine ⟨X, hdisj, hcov, hcard, ?_, ?_⟩
    · intro i x hx y hy
      rw [hsc i x hx, hsc i y hy]
    · intro i j hij x hx y hy
      rw [hsc i x hx, hsc j y hy]
      exact hmono hij
  · rintro ⟨X, hdisj, hcov, hcard, heq, hlt⟩
    have hne : ∀ i : Fin L.length, (X i).Nonempty := fun i =>
      Finset.card_pos.mp (by rw [(hcard i).2]; exact (hcard i).1)
    refine ⟨X, fun i => score (hne i).choose, hdisj, hcov, hcard, ?_, ?_⟩
    · intro i j hij
      exact hlt i j hij (hne i).choose (hne i).choose_spec (hne j).choose (hne j).choose_spec
    · intro i x hx
      exact heq i x hx (hne i).choose (hne i).choose_spec

/-- Total positional score across all alternatives equals `n` times the single-ballot weight sum. -/
theorem sum_positionalScore {n m : ℕ} (w : Fin m → ℤ) (P : Profile n m) :
    (∑ x : Fin m, positionalScore w P x) = (n : ℤ) * (∑ pos : Fin m, w pos) := by
  unfold positionalScore
  rw [Finset.sum_comm]
  have hballot : ∀ v : Fin n, (∑ x : Fin m, w (P v x)) = ∑ pos : Fin m, w pos := fun v =>
    Equiv.sum_comp (P v) w
  simp [hballot]

end ScoringRange

/-! # Part 2: Combinatorial Ballot-Realization Engines -/

namespace ScoringRange.Combinatorial

private lemma sum_fin_getElem_map {α β : Type*} [AddCommMonoid β] (f : α → β) :
    ∀ L : List α, (∑ i : Fin L.length, f (L[i.1]'i.isLt)) = (L.map f).sum
  | [] => by simp
  | x :: xs => by
    simp [Fin.sum_univ_succ, sum_fin_getElem_map f xs]

/-! ## 1. Subset-to-Linear-Ballot Extension -/

/-- The top `k` ranks `{i : Fin m | m - k ≤ i.val}` have cardinality `k` when `k ≤ m`. -/
theorem card_filter_topK {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter (fun i : Fin m => m - k ≤ i.1)).card = k := by
  let f : Fin k → Fin m := fun r => ⟨m - k + r.1, by omega⟩
  have hf : Function.Injective f := fun r₁ r₂ h => by
    ext
    exact Nat.add_left_cancel (congr_arg Fin.val h)
  have himg : Finset.univ.image f = Finset.univ.filter (fun i : Fin m => m - k ≤ i.1) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f, Fin.ext_iff]
    constructor
    · rintro ⟨r, hr⟩
      omega
    · intro hx
      have hxlt : x.1 < m := x.isLt
      exact ⟨⟨x.1 - (m - k), by omega⟩, Nat.add_sub_of_le hx⟩
  rw [← himg, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

/-- **Subset-to-Linear-Ballot Extension:** Every `k`-element subset `A ⊆ Fin m` (`k ≤ m`) is the
exact top-`k` set `{j | m - k ≤ (b j).val}` of some permutation `b : Equiv.Perm (Fin m)`. -/
theorem exists_perm_topK_eq {m k : ℕ} (hk : k ≤ m) (A : Finset (Fin m)) (hA : A.card = k) :
    ∃ b : Equiv.Perm (Fin m),
      Finset.univ.filter (fun j : Fin m => m - k ≤ (b j).1) = A := by
  let T : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => m - k ≤ i.1)
  have hT : T.card = k := card_filter_topK hk
  have hcard_in : Fintype.card {x : Fin m // x ∈ A} = Fintype.card {y : Fin m // y ∈ T} := by
    rw [Fintype.card_coe, Fintype.card_coe, hA, hT]
  have hcard_out : Fintype.card {x : Fin m // x ∉ A} = Fintype.card {y : Fin m // y ∉ T} := by
    have eA : {x : Fin m // x ∉ A} ≃ {x : Fin m // x ∈ Aᶜ} :=
      Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm)
    have eT : {y : Fin m // y ∉ T} ≃ {y : Fin m // y ∈ Tᶜ} :=
      Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm)
    rw [Fintype.card_congr eA, Fintype.card_congr eT, Fintype.card_coe, Fintype.card_coe,
      Finset.card_compl, Finset.card_compl, hA, hT]
  let e₁ : {x : Fin m // x ∈ A} ≃ {y : Fin m // y ∈ T} := Fintype.equivOfCardEq hcard_in
  let e₂ : {x : Fin m // x ∉ A} ≃ {y : Fin m // y ∉ T} := Fintype.equivOfCardEq hcard_out
  let b : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨b, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hT_mem : (m - k ≤ (b j).1) ↔ b j ∈ T := by simp [T]
  rw [hT_mem]
  dsimp only [b, Equiv.trans_apply]
  rcases h : (Equiv.sumCompl (· ∈ A)).symm j with x | x
  · have hj : j = x.1 := by
      simpa using congr_arg (Equiv.sumCompl (· ∈ A)) h
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, hj, x.2, iff_true]
    exact (e₁ x).2
  · have hj : j = x.1 := by
      simpa using congr_arg (Equiv.sumCompl (· ∈ A)) h
    simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr, hj, x.2, iff_false]
    exact (e₂ x).2

/-- Indicator formulation of `exists_perm_topK_eq`. -/
theorem exists_perm_topK_indicator {m k : ℕ} (hk : k ≤ m) (A : Finset (Fin m)) (hA : A.card = k) :
    ∃ b : Equiv.Perm (Fin m), ∀ j : Fin m,
      (if m - k ≤ (b j).1 then (1 : ℤ) else 0) = if j ∈ A then 1 else 0 := by
  obtain ⟨b, hb⟩ := exists_perm_topK_eq hk A hA
  refine ⟨b, fun j => ?_⟩
  have hmem : (m - k ≤ (b j).1) ↔ j ∈ A := by
    simpa [Finset.ext_iff] using congr_arg (j ∈ ·) hb
  by_cases hj : j ∈ A
  · have hb' : m - k ≤ (b j).1 := hmem.mpr hj
    simp [hj, hb']
  · have hb' : ¬ m - k ≤ (b j).1 := mt hmem.mp hj
    simp [hj, hb']

/-! ## 2. Cyclic Modular `k`-Approval Ballot Realization -/

/-- Strict prefix sum of target scores `a : Fin m → ℕ` before index `j`. -/
def finPrefixSum {m : ℕ} (a : Fin m → ℕ) (j : Fin m) : ℕ :=
  ∑ i ∈ Finset.univ.filter (· < j), a i

/-- Contiguous interval `[S_j, S_j + a_j)` assigned to alternative `j`. -/
def cyclicBlock {m : ℕ} (a : Fin m → ℕ) (j : Fin m) : Finset ℕ :=
  Finset.Ico (finPrefixSum a j) (finPrefixSum a j + a j)

private lemma finPrefixSum_add_le_of_lt {m : ℕ} (a : Fin m → ℕ) {j₁ j₂ : Fin m} (h : j₁ < j₂) :
    finPrefixSum a j₁ + a j₁ ≤ finPrefixSum a j₂ := by
  have hnotmem : j₁ ∉ Finset.univ.filter (· < j₁) := by simp
  have hsub : insert j₁ (Finset.univ.filter (· < j₁)) ⊆ Finset.univ.filter (· < j₂) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with rfl | hi
    · exact h
    · exact lt_trans hi h
  calc
    finPrefixSum a j₁ + a j₁
        = a j₁ + ∑ i ∈ Finset.univ.filter (· < j₁), a i := Nat.add_comm _ _
    _ = ∑ i ∈ insert j₁ (Finset.univ.filter (· < j₁)), a i := (Finset.sum_insert hnotmem).symm
    _ ≤ ∑ i ∈ Finset.univ.filter (· < j₂), a i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = finPrefixSum a j₂ := rfl

private lemma pairwiseDisjoint_cyclicBlock {m : ℕ} (a : Fin m → ℕ) :
    ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (cyclicBlock a) := by
  intro j₁ _ j₂ _ hne
  change Disjoint (cyclicBlock a j₁) (cyclicBlock a j₂)
  rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  simp only [cyclicBlock, Finset.mem_Ico] at ht₁ ht₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := finPrefixSum_add_le_of_lt a hlt
    omega
  · have hle := finPrefixSum_add_le_of_lt a hgt
    omega

private lemma biUnion_cyclicBlock_eq_range {m : ℕ} (a : Fin m → ℕ) {N : ℕ}
    (hsum : ∑ j : Fin m, a j = N) :
    Finset.univ.biUnion (cyclicBlock a) = Finset.range N := by
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cyclicBlock, Finset.mem_Ico] at ht
    rcases ht with ⟨j, _, hlt⟩
    have hnotmem : j ∉ Finset.univ.filter (· < j) := by simp
    have hsub : insert j (Finset.univ.filter (· < j)) ⊆ Finset.univ := Finset.subset_univ _
    have hbound : finPrefixSum a j + a j ≤ N := by
      calc
        finPrefixSum a j + a j
            = a j + ∑ i ∈ Finset.univ.filter (· < j), a i := Nat.add_comm _ _
        _ = ∑ i ∈ insert j (Finset.univ.filter (· < j)), a i := (Finset.sum_insert hnotmem).symm
        _ ≤ ∑ i ∈ Finset.univ, a i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        _ = N := hsum
    exact Finset.mem_range.mpr (lt_of_lt_of_le hlt hbound)
  · rw [Finset.card_biUnion (pairwiseDisjoint_cyclicBlock a), Finset.card_range]
    simp only [cyclicBlock, Nat.card_Ico, Nat.add_sub_cancel_left, hsum, le_refl]

/-- Modular projection `t ↦ t % n` into `Fin n` when `0 < n`. -/
def modFin {n : ℕ} (hn : 0 < n) (t : ℕ) : Fin n :=
  ⟨t % n, Nat.mod_lt t hn⟩

private lemma injOn_modFin_Ico {n : ℕ} (hn : 0 < n) (s len : ℕ) (hlen : len ≤ n) :
    Set.InjOn (modFin hn) (Finset.Ico s (s + len) : Set ℕ) := by
  intro t₁ ht₁ t₂ ht₂ heq
  simp only [Finset.mem_coe, Finset.mem_Ico] at ht₁ ht₂
  have hmod : t₁ % n = t₂ % n := congr_arg Fin.val heq
  exact Classical.byContradiction fun hne => by
    have hfalse : ∀ u₁ u₂ : ℕ, u₁ % n = u₂ % n → u₁ < u₂ → u₂ < u₁ + n → False := by
      intro u₁ u₂ hm hlt hspan
      have hdiv1 := Nat.div_add_mod u₁ n
      have hdiv2 := Nat.div_add_mod u₂ n
      have hqlt : u₁ / n < u₂ / n :=
        Classical.byContradiction fun hge => by
          have hle : u₂ / n ≤ u₁ / n := Nat.le_of_not_lt hge
          have hmul : n * (u₂ / n) ≤ n * (u₁ / n) := Nat.mul_le_mul_left n hle
          omega
      have hmul : n * (u₁ / n + 1) ≤ n * (u₂ / n) := Nat.mul_le_mul_left n hqlt
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hfalse t₁ t₂ hmod hlt (by omega)
    · exact hfalse t₂ t₁ hmod.symm hgt (by omega)

private lemma card_range_filter_modFin {n k : ℕ} (hn : 0 < n) (v : Fin n) :
    ((Finset.range (n * k)).filter (fun t => modFin hn t = v)).card = k := by
  let f : Fin k → ℕ := fun q => v.1 + n * q.1
  have hf : Function.Injective f := fun q₁ q₂ h => by
    ext
    exact Nat.eq_of_mul_eq_mul_left hn (Nat.add_left_cancel h)
  have himg : Finset.univ.image f = (Finset.range (n * k)).filter (fun t => modFin hn t = v) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_range,
      f, modFin, Fin.ext_iff]
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨?_, ?_⟩
      · have hq : n * (q.1 + 1) ≤ n * k := Nat.mul_le_mul_left n q.isLt
        rw [Nat.mul_add, Nat.mul_one] at hq
        have hv : v.1 < n := v.isLt
        omega
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]
    · rintro ⟨hlt, hmod⟩
      have hdiv := Nat.div_add_mod t n
      have hqlt : t / n < k :=
        Classical.byContradiction fun hge => by
          have hmul : n * k ≤ n * (t / n) := Nat.mul_le_mul_left n (Nat.le_of_not_lt hge)
          omega
      refine ⟨⟨t / n, hqlt⟩, ?_⟩
      dsimp only
      omega
  rw [← himg, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

/-- **Cyclic Modular `k`-Approval Ballot Realization:**
Given `0 < n`, `k ≤ m`, and `a : Fin m → ℕ` with `∀ j, a j ≤ n` and `∑ j, a j = n * k`,
there exists a linear-ballot profile `P : Fin n → Equiv.Perm (Fin m)` under which each
alternative `j` appears in the top `k` positions of exactly `a j` voters. -/
theorem exists_kApproval_perm_profile {m k n : ℕ} (hn : 0 < n) (hk : k ≤ m)
    (a : Fin m → ℕ) (ha_le : ∀ j : Fin m, a j ≤ n) (ha_sum : ∑ j : Fin m, a j = n * k) :
    ∃ P : Fin n → Equiv.Perm (Fin m), ∀ j : Fin m,
      (Finset.univ.filter (fun v : Fin n => m - k ≤ (P v j).1)).card = a j := by
  let V : Fin m → Finset (Fin n) := fun j => (cyclicBlock a j).image (modFin hn)
  have hV_card : ∀ j : Fin m, (V j).card = a j := fun j => by
    dsimp only [V, cyclicBlock]
    rw [Finset.card_image_of_injOn (injOn_modFin_Ico hn (finPrefixSum a j) (a j) (ha_le j)),
      Nat.card_Ico, Nat.add_sub_cancel_left]
  let A : Fin n → Finset (Fin m) := fun v => Finset.univ.filter (fun j : Fin m => v ∈ V j)
  have hA_card : ∀ v : Fin n, (A v).card = k := fun v => by
    let F : Fin m → Finset ℕ := fun j => (cyclicBlock a j).filter (fun t => modFin hn t = v)
    have hdisjF : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint F := by
      intro j₁ _ j₂ _ hne
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (pairwiseDisjoint_cyclicBlock a (Finset.mem_coe.mpr (Finset.mem_univ j₁))
          (Finset.mem_coe.mpr (Finset.mem_univ j₂)) hne)
    have hbiU : Finset.univ.biUnion F = (Finset.range (n * k)).filter (fun t => modFin hn t = v) := by
      rw [← biUnion_cyclicBlock_eq_range a ha_sum]
      ext t
      simp [F]
    have hF_card : ∀ j : Fin m, (F j).card = if j ∈ A v then 1 else 0 := fun j => by
      by_cases hj : j ∈ A v
      · simp only [hj, ↓reduceIte]
        have hv : v ∈ V j := (Finset.mem_filter.mp hj).2
        rcases Finset.mem_image.mp hv with ⟨t₀, ht₀, hmod₀⟩
        have hsub : F j = {t₀} := by
          ext t
          simp only [F, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨ht, hmod⟩
            exact injOn_modFin_Ico hn (finPrefixSum a j) (a j) (ha_le j)
              (Finset.mem_coe.mpr ht) (Finset.mem_coe.mpr ht₀) (hmod.trans hmod₀.symm)
          · rintro rfl
            exact ⟨ht₀, hmod₀⟩
        rw [hsub, Finset.card_singleton]
      · simp only [hj, ↓reduceIte]
        rw [Finset.card_eq_zero]
        ext t
        constructor
        · intro ht
          simp only [F, Finset.mem_filter] at ht
          apply False.elim (hj _)
          simp only [A, V, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨t, ht.1, ht.2⟩
        · intro ht
          simp at ht
    have hsumF : (Finset.univ.biUnion F).card = (A v).card := by
      rw [Finset.card_biUnion hdisjF]
      simp only [hF_card, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Nat.cast_id]
    rw [← hsumF, hbiU, card_range_filter_modFin hn v]
  have hex : ∀ v : Fin n, ∃ b : Equiv.Perm (Fin m),
      Finset.univ.filter (fun j : Fin m => m - k ≤ (b j).1) = A v :=
    fun v => exists_perm_topK_eq hk (A v) (hA_card v)
  let P : Fin n → Equiv.Perm (Fin m) := fun v => Classical.choose (hex v)
  have hP : ∀ v : Fin n, Finset.univ.filter (fun j : Fin m => m - k ≤ (P v j).1) = A v :=
    fun v => Classical.choose_spec (hex v)
  refine ⟨P, fun j => ?_⟩
  have hset : Finset.univ.filter (fun v : Fin n => m - k ≤ (P v j).1) = V j := by
    ext v
    have hmem : m - k ≤ (P v j).1 ↔ j ∈ A v := by
      simpa [Finset.ext_iff] using congr_arg (j ∈ ·) (hP v)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, A]
  rw [hset, hV_card j]

/-- Integer-sum formulation of `exists_kApproval_perm_profile`. -/
theorem exists_kApproval_perm_profile_sum {m k n : ℕ} (hn : 0 < n) (hk : k ≤ m)
    (a : Fin m → ℕ) (ha_le : ∀ j : Fin m, a j ≤ n) (ha_sum : ∑ j : Fin m, a j = n * k) :
    ∃ P : Fin n → Equiv.Perm (Fin m), ∀ j : Fin m,
      (∑ v : Fin n, if m - k ≤ (P v j).1 then (1 : ℤ) else 0) = (a j : ℤ) := by
  obtain ⟨P, hP⟩ := exists_kApproval_perm_profile hn hk a ha_le ha_sum
  refine ⟨P, fun j => ?_⟩
  rw [Finset.sum_boole, hP j]

/-! ## 3. Pair-to-Linear-Ballot & Balanced 3-Valued Ballot Realization -/

/-- **Pair-to-Linear-Ballot Extension:** For `2 ≤ m` and distinct alternatives `w ≠ u` in `Fin m`,
there exists a permutation `b : Equiv.Perm (Fin m)` placing `w` at rank `0` and `u` at rank `m - 1`. -/
theorem exists_perm_bot_top {m : ℕ} (hm : 2 ≤ m) (w u : Fin m) (hwu : w ≠ u) :
    ∃ b : Equiv.Perm (Fin m), (b w).1 = 0 ∧ (b u).1 = m - 1 := by
  let bot : Fin m := ⟨0, by omega⟩
  let top : Fin m := ⟨m - 1, by omega⟩
  have hbt : bot ≠ top := by
    intro h
    have hval : (0 : ℕ) = m - 1 := congr_arg Fin.val h
    omega
  let σ₁ : Equiv.Perm (Fin m) := Equiv.swap w bot
  have hσ₁w : σ₁ w = bot := Equiv.swap_apply_left w bot
  have hu' : σ₁ u ≠ bot := by
    rw [← hσ₁w]
    exact σ₁.injective.ne hwu.symm
  let σ₂ : Equiv.Perm (Fin m) := Equiv.swap (σ₁ u) top
  refine ⟨σ₁.trans σ₂, ?_, ?_⟩
  · dsimp only [Equiv.trans_apply]
    rw [hσ₁w]
    have hbot : σ₂ bot = bot := Equiv.swap_apply_of_ne_of_ne hu'.symm hbt
    rw [hbot]
  · dsimp only [Equiv.trans_apply, σ₂]
    rw [Equiv.swap_apply_left]

/-- Signed unit delta `+1` at `p.2` and `-1` at `p.1` contributed by directed arc `p = (w, u)`. -/
def arcDelta {m : ℕ} (p : Fin m × Fin m) (j : Fin m) : ℤ :=
  (if j = p.2 then 1 else 0) - (if j = p.1 then 1 else 0)

private lemma threeValuedWeight_eq_one_add_arcDelta {m : ℕ} (hm : 2 ≤ m)
    {b : Equiv.Perm (Fin m)} {w u : Fin m} (hwu : w ≠ u)
    (hbw : (b w).1 = 0) (hbu : (b u).1 = m - 1) (j : Fin m) :
    (if (b j).1 = m - 1 then (2 : ℤ) else if (b j).1 = 0 then 0 else 1) =
      1 + arcDelta (w, u) j := by
  have _ := hm
  dsimp only [arcDelta]
  by_cases hju : j = u
  · subst hju
    have hne : j ≠ w := hwu.symm
    simp only [hbu, hne, ↓reduceIte]
    omega
  · have hbju : (b j).1 ≠ m - 1 := by
      intro heq
      apply hju
      apply b.injective
      ext
      omega
    by_cases hjw : j = w
    · subst hjw
      simp only [hbw, hju, ↓reduceIte]
      omega
    · have hbjw : (b j).1 ≠ 0 := by
        intro heq
        apply hjw
        apply b.injective
        ext
        omega
      simp only [hbju, hbjw, hju, hjw, ↓reduceIte]
      omega

private lemma sum_int_eq_sub_sum_toNat {m : ℕ} (d : Fin m → ℤ) :
    ∑ j : Fin m, d j =
      ((∑ j : Fin m, (d j).toNat : ℕ) : ℤ) - ((∑ j : Fin m, (-d j).toNat : ℕ) : ℤ) := by
  calc
    ∑ j : Fin m, d j
        = ∑ j : Fin m, (((d j).toNat : ℤ) - ((-d j).toNat : ℤ)) :=
          Finset.sum_congr rfl (fun j _ => by omega)
    _ = (∑ j : Fin m, ((d j).toNat : ℤ)) - (∑ j : Fin m, ((-d j).toNat : ℤ)) :=
          Finset.sum_sub_distrib _ _
    _ = ((∑ j : Fin m, (d j).toNat : ℕ) : ℤ) - ((∑ j : Fin m, (-d j).toNat : ℕ) : ℤ) := by
          rw [Nat.cast_sum, Nat.cast_sum]

private lemma exists_exact_arcs {m : ℕ} :
    ∀ (k : ℕ) (d : Fin m → ℤ),
      (∑ j : Fin m, d j = 0) →
      (∑ j : Fin m, (d j).toNat = k) →
      ∃ L : List (Fin m × Fin m),
        L.length = k ∧
        (∀ p ∈ L, p.1 ≠ p.2) ∧
        (∀ j : Fin m, (L.map (fun p => arcDelta p j)).sum = d j)
  | 0, d, hd_sum, hd_pos => by
    have hsplit := sum_int_eq_sub_sum_toNat d
    have hd_neg : ∑ j : Fin m, (-d j).toNat = 0 := by omega
    have hzero_all : ∀ j : Fin m, d j = 0 := fun j => by
      have hp : (d j).toNat = 0 := Finset.sum_eq_zero_iff.mp hd_pos j (Finset.mem_univ j)
      have hn : (-d j).toNat = 0 := Finset.sum_eq_zero_iff.mp hd_neg j (Finset.mem_univ j)
      omega
    exact ⟨[], rfl, by simp, fun j => by simp [hzero_all j]⟩
  | k + 1, d, hd_sum, hd_pos => by
    have hsplit := sum_int_eq_sub_sum_toNat d
    have hd_neg : ∑ j : Fin m, (-d j).toNat = k + 1 := by omega
    have hex_u : ∃ u : Fin m, 0 < d u :=
      Classical.byContradiction fun h => by
        have hall : ∀ j : Fin m, (d j).toNat = 0 := fun j => by
          have hnlt : ¬ 0 < d j := fun hj => h ⟨j, hj⟩
          omega
        have hzero : ∑ j : Fin m, (d j).toNat = 0 := Finset.sum_eq_zero (fun j _ => hall j)
        omega
    obtain ⟨u, hu⟩ := hex_u
    have hex_w : ∃ w : Fin m, d w < 0 :=
      Classical.byContradiction fun h => by
        have hall : ∀ j : Fin m, (-d j).toNat = 0 := fun j => by
          have hnlt : ¬ d j < 0 := fun hj => h ⟨j, hj⟩
          omega
        have hzero : ∑ j : Fin m, (-d j).toNat = 0 := Finset.sum_eq_zero (fun j _ => hall j)
        omega
    obtain ⟨w, hw⟩ := hex_w
    have hwu : w ≠ u := by
      intro heq
      subst heq
      omega
    let d' : Fin m → ℤ := fun j => d j - arcDelta (w, u) j
    have hd'_sum : ∑ j : Fin m, d' j = 0 := by
      have harc : ∑ j : Fin m, arcDelta (w, u) j = 0 := by
        simp [arcDelta, Finset.sum_sub_distrib]
      simp [d', Finset.sum_sub_distrib, hd_sum, harc]
    have hd'_pos : ∑ j : Fin m, (d' j).toNat = k := by
      have hpt : ∀ j : Fin m, (d' j).toNat + (if j = u then 1 else 0) = (d j).toNat := fun j => by
        by_cases hju : j = u
        · subst hju
          have hne : j ≠ w := hwu.symm
          simp only [d', arcDelta, ↓reduceIte, hne]
          omega
        · by_cases hjw : j = w
          · subst hjw
            simp only [d', arcDelta, hju, ↓reduceIte]
            omega
          · simp only [d', arcDelta, hju, hjw, ↓reduceIte]
            omega
      have hsum_pt : ∑ j : Fin m, ((d' j).toNat + (if j = u then 1 else 0)) = k + 1 := by
        simpa only [hpt] using hd_pos
      rw [Finset.sum_add_distrib] at hsum_pt
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_pt
      omega
    obtain ⟨L', hlen', hne', hsum'⟩ := exists_exact_arcs k d' hd'_sum hd'_pos
    refine ⟨(w, u) :: L', by simp [hlen'], ?_, fun j => ?_⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hwu
      · exact hne' p hp
    · rw [List.map_cons, List.sum_cons, hsum' j]
      dsimp only [d']
      omega

private def neutralArcs {m : ℕ} (hm : 3 ≤ m) : ℕ → List (Fin m × Fin m)
  | 0 => []
  | 1 => []
  | 2 => [(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩)]
  | 3 => [(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩),
          (⟨2, by omega⟩, ⟨0, by omega⟩)]
  | r + 4 => [(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩)] ++
             neutralArcs hm (r + 2)

private lemma neutralArcs_spec {m : ℕ} (hm : 3 ≤ m) :
    ∀ r : ℕ, r ≠ 1 →
      (neutralArcs hm r).length = r ∧
      (∀ p ∈ neutralArcs hm r, p.1 ≠ p.2) ∧
      (∀ j : Fin m, ((neutralArcs hm r).map (fun p => arcDelta p j)).sum = 0)
  | 0, _ => ⟨rfl, by simp [neutralArcs], fun _ => by simp [neutralArcs]⟩
  | 1, hne => absurd rfl hne
  | 2, _ => by
    refine ⟨rfl, ?_, fun j => ?_⟩
    · intro p hp
      simp only [neutralArcs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [Fin.ext_iff]
    · simp only [neutralArcs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, arcDelta]
      omega
  | 3, _ => by
    refine ⟨rfl, ?_, fun j => ?_⟩
    · intro p hp
      simp only [neutralArcs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp [Fin.ext_iff]
    · simp only [neutralArcs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, arcDelta]
      omega
  | r + 4, _ => by
    obtain ⟨hlen, hne, hsum⟩ := neutralArcs_spec hm (r + 2) (by omega)
    refine ⟨by simp [neutralArcs, hlen], ?_, fun j => ?_⟩
    · intro p hp
      simp only [neutralArcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl) | hp
      · simp [Fin.ext_iff]
      · simp [Fin.ext_iff]
      · exact hne p hp
    · rw [neutralArcs, List.map_append, List.sum_append, hsum j, add_zero]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, arcDelta]
      omega

private lemma exists_third_fin {m : ℕ} (hm : 3 ≤ m) (w u : Fin m) :
    ∃ z : Fin m, z ≠ w ∧ z ≠ u := by
  let e₀ : Fin m := ⟨0, by omega⟩
  let e₁ : Fin m := ⟨1, by omega⟩
  let e₂ : Fin m := ⟨2, by omega⟩
  by_cases h0 : e₀ ≠ w ∧ e₀ ≠ u
  · exact ⟨e₀, h0⟩
  · by_cases h1 : e₁ ≠ w ∧ e₁ ≠ u
    · exact ⟨e₁, h1⟩
    · refine ⟨e₂, ?_⟩
      simp only [not_and_or, Classical.not_not, Fin.ext_iff, e₀, e₁] at h0 h1
      simp only [ne_eq, Fin.ext_iff, e₂]
      omega

@[simp]
theorem max_zero_toNat (x : ℤ) : (max x 0).toNat = x.toNat := by
  cases x <;> simp

/-- **Balanced 3-Valued Ballot Realization (`{0, 1, ..., 1, 2}`):**
Given `3 ≤ m`, `2 ≤ n`, and `d : Fin m → ℤ` with `∑ j, d j = 0` and `∑ j, (d j).toNat ≤ n`,
there exists a linear-ballot profile `P : Fin n → Equiv.Perm (Fin m)` whose `{0, 1, ..., 1, 2}`
positional score vector equals `n + d j` at every alternative `j : Fin m`. -/
theorem exists_threeValued_perm_profile {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n)
    (d : Fin m → ℤ) (hd_sum : ∑ j : Fin m, d j = 0)
    (hd_pos : (∑ j : Fin m, (d j).toNat) ≤ n) :
    ∃ P : Fin n → Equiv.Perm (Fin m), ∀ j : Fin m,
      (∑ v : Fin n,
        (if (P v j).1 = m - 1 then (2 : ℤ) else if (P v j).1 = 0 then 0 else 1)) =
        (n : ℤ) + d j := by
  set k : ℕ := ∑ j : Fin m, (d j).toNat
  obtain ⟨L₀, hlen₀, hne₀, hsum₀⟩ := exists_exact_arcs k d hd_sum rfl
  have hexL : ∃ L : List (Fin m × Fin m),
      L.length = n ∧
      (∀ p ∈ L, p.1 ≠ p.2) ∧
      (∀ j : Fin m, (L.map (fun p => arcDelta p j)).sum = d j) := by
    by_cases hrem : n - k = 1
    · have hk1 : 1 ≤ k := by omega
      cases L₀ with
      | nil => simp at hlen₀; omega
      | cons p rest =>
        have hp : p.1 ≠ p.2 := hne₀ p (List.mem_cons_self ..)
        obtain ⟨z, hzw, hzu⟩ := exists_third_fin hm p.1 p.2
        refine ⟨(p.1, z) :: (z, p.2) :: rest, ?_, ?_, fun j => ?_⟩
        · simp only [List.length_cons] at hlen₀ ⊢
          omega
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | hq
          · exact hzw.symm
          · exact hzu
          · exact hne₀ q (List.mem_cons_of_mem p hq)
        · have hsub : arcDelta (p.1, z) j + arcDelta (z, p.2) j = arcDelta p j := by
            dsimp only [arcDelta]
            omega
          have hprev := hsum₀ j
          simp only [List.map_cons, List.sum_cons] at hprev ⊢
          omega
    · obtain ⟨hlen_n, hne_n, hsum_n⟩ := neutralArcs_spec hm (n - k) hrem
      refine ⟨L₀ ++ neutralArcs hm (n - k), ?_, ?_, fun j => ?_⟩
      · rw [List.length_append, hlen₀, hlen_n]
        omega
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hne₀ p hp
        · exact hne_n p hp
      · rw [List.map_append, List.sum_append, hsum₀ j, hsum_n j, add_zero]
  obtain ⟨L, hlen, hne, hsum⟩ := hexL
  subst hlen
  have hm2 : 2 ≤ m := by omega
  have hexB : ∀ v : Fin L.length, ∃ b : Equiv.Perm (Fin m),
      (b (L[v.1]'v.isLt).1).1 = 0 ∧ (b (L[v.1]'v.isLt).2).1 = m - 1 :=
    fun v => exists_perm_bot_top hm2 (L[v.1]'v.isLt).1 (L[v.1]'v.isLt).2 (hne (L[v.1]'v.isLt) (List.getElem_mem v.isLt))
  let P : Fin L.length → Equiv.Perm (Fin m) := fun v => Classical.choose (hexB v)
  have hP : ∀ v : Fin L.length, (P v (L[v.1]'v.isLt).1).1 = 0 ∧ (P v (L[v.1]'v.isLt).2).1 = m - 1 :=
    fun v => Classical.choose_spec (hexB v)
  refine ⟨P, fun j => ?_⟩
  have hterm : ∀ v : Fin L.length,
      (if (P v j).1 = m - 1 then (2 : ℤ) else if (P v j).1 = 0 then 0 else 1) =
        1 + arcDelta (L[v.1]'v.isLt) j := fun v =>
    threeValuedWeight_eq_one_add_arcDelta hm2 (hne (L[v.1]'v.isLt) (List.getElem_mem v.isLt))
      (hP v).1 (hP v).2 j
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [sum_fin_getElem_map (fun p => arcDelta p j) L, hsum j]

/-- Variant of `exists_threeValued_perm_profile` phrased with `(max (d j) 0).toNat`. -/
theorem exists_threeValued_perm_profile_max {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n)
    (d : Fin m → ℤ) (hd_sum : ∑ j : Fin m, d j = 0)
    (hd_pos : (∑ j : Fin m, (max (d j) 0).toNat) ≤ n) :
    ∃ P : Fin n → Equiv.Perm (Fin m), ∀ j : Fin m,
      (∑ v : Fin n,
        (if (P v j).1 = m - 1 then (2 : ℤ) else if (P v j).1 = 0 then 0 else 1)) =
        (n : ℤ) + d j := by
  simp only [max_zero_toNat] at hd_pos
  exact exists_threeValued_perm_profile hm hn d hd_sum hd_pos

/-! ## 4. Centered Weak-Order Level Scores -/

/-- Strict prefix sum of block sizes `L : List ℕ` before level `r`. -/
def levelPrefixSum (L : List ℕ) (r : Fin L.length) : ℕ :=
  ∑ i ∈ Finset.univ.filter (· < r), L[i.1]'i.isLt

/-- Strict suffix sum of block sizes `L : List ℕ` after level `r`. -/
def levelSuffixSum (L : List ℕ) (r : Fin L.length) : ℕ :=
  ∑ i ∈ Finset.univ.filter (r < ·), L[i.1]'i.isLt

/-- Centered integer level score `c_r = q + prefixSum_r - suffixSum_r`. -/
def centeredLevelScore (L : List ℕ) (q : ℤ) (r : Fin L.length) : ℤ :=
  q + (levelPrefixSum L r : ℤ) - (levelSuffixSum L r : ℤ)

/-- Partition identity `prefixSum_r + L[r] + suffixSum_r = L.sum`. -/
theorem levelPrefixSum_add_getElem_add_levelSuffixSum (L : List ℕ) (r : Fin L.length) :
    levelPrefixSum L r + L[r.1]'r.isLt + levelSuffixSum L r = L.sum := by
  have hsum_univ : (∑ i : Fin L.length, L[i.1]'i.isLt) = L.sum := by
    simp
  rw [← hsum_univ]
  have hdisj₁ : Disjoint (Finset.univ.filter (· < r)) ({r} : Finset (Fin L.length)) := by
    simp
  have hdisj₂ : Disjoint (Finset.univ.filter (· < r) ∪ {r}) (Finset.univ.filter (r < ·)) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hi₁ hi₂
    rcases hi₁ with hlt | heq
    · exact lt_asymm hlt hi₂
    · subst heq
      exact lt_irrefl i hi₂
  have hunion : (Finset.univ.filter (· < r) ∪ {r}) ∪ Finset.univ.filter (r < ·) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      iff_true]
    rcases lt_trichotomy i r with hlt | rfl | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr hgt
  calc
    levelPrefixSum L r + L[r.1]'r.isLt + levelSuffixSum L r
        = (∑ i ∈ Finset.univ.filter (· < r), L[i.1]'i.isLt + ∑ i ∈ ({r} : Finset (Fin L.length)), L[i.1]'i.isLt) +
            ∑ i ∈ Finset.univ.filter (r < ·), L[i.1]'i.isLt := by
          simp [levelPrefixSum, levelSuffixSum]
    _ = ∑ i ∈ Finset.univ.filter (· < r) ∪ {r}, L[i.1]'i.isLt +
          ∑ i ∈ Finset.univ.filter (r < ·), L[i.1]'i.isLt := by
          rw [Finset.sum_union hdisj₁]
    _ = ∑ i ∈ (Finset.univ.filter (· < r) ∪ {r}) ∪ Finset.univ.filter (r < ·), L[i.1]'i.isLt := by
          rw [Finset.sum_union hdisj₂]
    _ = ∑ i : Fin L.length, L[i.1]'i.isLt := by rw [hunion]

/-- When all block sizes in `L` are positive, `centeredLevelScore L q` is strictly increasing. -/
theorem strictMono_centeredLevelScore {L : List ℕ} (hpos : ∀ x ∈ L, 0 < x) (q : ℤ) :
    StrictMono (centeredLevelScore L q) := by
  intro r s hrs
  have hr_pos : 0 < L[r.1]'r.isLt := hpos (L[r.1]'r.isLt) (List.getElem_mem r.isLt)
  have hs_pos : 0 < L[s.1]'s.isLt := hpos (L[s.1]'s.isLt) (List.getElem_mem s.isLt)
  have hpref : levelPrefixSum L r + L[r.1]'r.isLt ≤ levelPrefixSum L s := by
    have hnotmem : r ∉ Finset.univ.filter (· < r) := by simp
    have hsub : insert r (Finset.univ.filter (· < r)) ⊆ Finset.univ.filter (· < s) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with rfl | hi
      · exact hrs
      · exact lt_trans hi hrs
    calc
      levelPrefixSum L r + L[r.1]'r.isLt
          = L[r.1]'r.isLt + ∑ i ∈ Finset.univ.filter (· < r), L[i.1]'i.isLt := Nat.add_comm _ _
      _ = ∑ i ∈ insert r (Finset.univ.filter (· < r)), L[i.1]'i.isLt := (Finset.sum_insert hnotmem).symm
      _ ≤ ∑ i ∈ Finset.univ.filter (· < s), L[i.1]'i.isLt :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = levelPrefixSum L s := rfl
  have hsuff : levelSuffixSum L s + L[s.1]'s.isLt ≤ levelSuffixSum L r := by
    have hnotmem : s ∉ Finset.univ.filter (s < ·) := by simp
    have hsub : insert s (Finset.univ.filter (s < ·)) ⊆ Finset.univ.filter (r < ·) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with rfl | hi
      · exact hrs
      · exact lt_trans hrs hi
    calc
      levelSuffixSum L s + L[s.1]'s.isLt
          = L[s.1]'s.isLt + ∑ i ∈ Finset.univ.filter (s < ·), L[i.1]'i.isLt := Nat.add_comm _ _
      _ = ∑ i ∈ insert s (Finset.univ.filter (s < ·)), L[i.1]'i.isLt := (Finset.sum_insert hnotmem).symm
      _ ≤ ∑ i ∈ Finset.univ.filter (r < ·), L[i.1]'i.isLt :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = levelSuffixSum L r := rfl
  dsimp only [centeredLevelScore]
  omega

/-- Two-sided spread bounds `q - (m - 1) ≤ c_r ≤ q + (m - 1)` when all block sizes are positive
and `L.sum = m`. -/
theorem centeredLevelScore_bounds {L : List ℕ} {m : ℕ} (hpos : ∀ x ∈ L, 0 < x)
    (hsum : L.sum = m) (q : ℤ) (r : Fin L.length) :
    q - ((m : ℤ) - 1) ≤ centeredLevelScore L q r ∧
      centeredLevelScore L q r ≤ q + ((m : ℤ) - 1) := by
  have hpart := levelPrefixSum_add_getElem_add_levelSuffixSum L r
  have hr_pos : 0 < L[r.1]'r.isLt := hpos (L[r.1]'r.isLt) (List.getElem_mem r.isLt)
  dsimp only [centeredLevelScore]
  omega

/-- Exact weighted sum conservation `∑_r L[r] * c_r = m * q` when `L.sum = m`. -/
theorem sum_mul_centeredLevelScore (L : List ℕ) {m : ℕ} (hsum : L.sum = m) (q : ℤ) :
    (∑ r : Fin L.length, (L[r.1]'r.isLt : ℤ) * centeredLevelScore L q r) = (m : ℤ) * q := by
  have hanti : (∑ r : Fin L.length, (L[r.1]'r.isLt : ℤ) * (levelPrefixSum L r : ℤ)) =
      ∑ r : Fin L.length, (L[r.1]'r.isLt : ℤ) * (levelSuffixSum L r : ℤ) := by
    have hL : ∀ r : Fin L.length, (L[r.1]'r.isLt : ℤ) * (levelPrefixSum L r : ℤ) =
        ∑ i : Fin L.length, if i < r then (L[r.1]'r.isLt : ℤ) * (L[i.1]'i.isLt : ℤ) else 0 := fun r => by
      simp [levelPrefixSum, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
    have hR : ∀ i : Fin L.length, (L[i.1]'i.isLt : ℤ) * (levelSuffixSum L i : ℤ) =
        ∑ r : Fin L.length, if i < r then (L[i.1]'i.isLt : ℤ) * (L[r.1]'r.isLt : ℤ) else 0 := fun i => by
      simp [levelSuffixSum, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
    simp_rw [hL, hR]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun r _ => ?_))
    by_cases hir : i < r <;> simp [hir, mul_comm]
  have hq : (∑ r : Fin L.length, (L[r.1]'r.isLt : ℤ) * q) = (m : ℤ) * q := by
    rw [← Finset.sum_mul]
    have hsum_univ : (∑ r : Fin L.length, (L[r.1]'r.isLt : ℤ)) = (L.sum : ℤ) := by
      rw [← Nat.cast_sum]
      congr 1
      simp
    rw [hsum_univ, hsum]
  have hexpand : ∀ r : Fin L.length,
      (L[r.1]'r.isLt : ℤ) * centeredLevelScore L q r =
        (L[r.1]'r.isLt : ℤ) * q + ((L[r.1]'r.isLt : ℤ) * (levelPrefixSum L r : ℤ) -
          (L[r.1]'r.isLt : ℤ) * (levelSuffixSum L r : ℤ)) := fun r => by
    dsimp only [centeredLevelScore]
    rw [add_sub_assoc, mul_add, mul_sub]
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, hanti, sub_self, add_zero, hq]

/-- Natural-number centered level score `c_r = q + prefixSum_r - suffixSum_r` for universal
electorate constructions where `m - 1 ≤ q`. -/
def centeredLevelScoreNat (L : List ℕ) (q : ℕ) (r : Fin L.length) : ℕ :=
  q + levelPrefixSum L r - levelSuffixSum L r

/-- Cast bridge from `centeredLevelScoreNat` to `centeredLevelScore` when `m - 1 ≤ q`. -/
theorem coe_centeredLevelScoreNat {L : List ℕ} {m q : ℕ} (hpos : ∀ x ∈ L, 0 < x)
    (hsum : L.sum = m) (hq : m - 1 ≤ q) (r : Fin L.length) :
    (centeredLevelScoreNat L q r : ℤ) = centeredLevelScore L (q : ℤ) r := by
  have hpart := levelPrefixSum_add_getElem_add_levelSuffixSum L r
  have hr_pos : 0 < L[r.1]'r.isLt := hpos (L[r.1]'r.isLt) (List.getElem_mem r.isLt)
  dsimp only [centeredLevelScoreNat, centeredLevelScore]
  omega

/-- Strict monotonicity, upper bound `≤ n`, and exact weighted sum `∑ L[r] * c_r = m * q` for
`centeredLevelScoreNat`. -/
theorem centeredLevelScoreNat_spec {L : List ℕ} {m q n : ℕ} (hpos : ∀ x ∈ L, 0 < x)
    (hsum : L.sum = m) (hq_lo : m - 1 ≤ q) (hq_hi : q + (m - 1) ≤ n) :
    StrictMono (centeredLevelScoreNat L q) ∧
    (∀ r : Fin L.length, centeredLevelScoreNat L q r ≤ n) ∧
    (∑ r : Fin L.length, L[r.1]'r.isLt * centeredLevelScoreNat L q r) = m * q := by
  have hcast : ∀ r : Fin L.length,
      (centeredLevelScoreNat L q r : ℤ) = centeredLevelScore L (q : ℤ) r :=
    coe_centeredLevelScoreNat hpos hsum hq_lo
  refine ⟨?_, ?_, ?_⟩
  · intro r s hrs
    have hlt := strictMono_centeredLevelScore hpos (q : ℤ) hrs
    rw [← hcast r, ← hcast s] at hlt
    omega
  · intro r
    have hb := (centeredLevelScore_bounds hpos hsum (q : ℤ) r).2
    rw [← hcast r] at hb
    have hpart := levelPrefixSum_add_getElem_add_levelSuffixSum L r
    have hr_pos : 0 < L[r.1]'r.isLt := hpos (L[r.1]'r.isLt) (List.getElem_mem r.isLt)
    omega
  · have hsumZ := sum_mul_centeredLevelScore L hsum (q : ℤ)
    have hlhs : ((∑ r : Fin L.length, L[r.1]'r.isLt * centeredLevelScoreNat L q r : ℕ) : ℤ) =
        ∑ r : Fin L.length, (L[r.1]'r.isLt : ℤ) * centeredLevelScore L (q : ℤ) r := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Nat.cast_mul, hcast r]
    have heqZ : ((∑ r : Fin L.length, L[r.1]'r.isLt * centeredLevelScoreNat L q r : ℕ) : ℤ) =
        ((m * q : ℕ) : ℤ) := by
      rw [hlhs, hsumZ, Nat.cast_mul]
    exact Int.ofNat.inj heqZ

end ScoringRange.Combinatorial

/-! # Part 3: Arithmetic Thresholds, Semigroup & Centered-Score Engines -/

namespace ScoringRange.Arithmetic

/-! ## 0. Basic `Fin` Sum & Arithmetic Helpers -/

theorem two_mul_sum_range (m : ℕ) :
    2 * (∑ i ∈ Finset.range m, i) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.succ_sub_one]
      calc
        (m' + 1) * m' + 2 * (m' + 1) = (m' + 1) * m' + (m' + 1) * 2 := by rw [Nat.mul_comm 2]
        _ = (m' + 1) * (m' + 2) := (Nat.mul_add (m' + 1) m' 2).symm
        _ = (m' + 1 + 1) * (m' + 1) := Nat.mul_comm _ _

theorem two_mul_sum_range_succ (q : ℕ) :
    2 * (∑ i ∈ Finset.range q, (i + 1)) = q * (q + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    calc
      q * (q + 1) + 2 * (q + 1) = (q + 2) * (q + 1) := by
        rw [← Nat.add_mul, Nat.add_comm q 2]
      _ = (q + 1) * (q + 1 + 1) := Nat.mul_comm _ _

theorem sum_range_add_nat (f : ℕ → ℕ) (a b : ℕ) :
    (∑ x ∈ Finset.range (a + b), f x) =
      (∑ x ∈ Finset.range a, f x) + (∑ x ∈ Finset.range b, f (a + x)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.add_assoc]

theorem two_mul_sum_fin_val (m : ℕ) :
    2 * (∑ i : Fin m, i.val) = m * (m - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun x => x), two_mul_sum_range]

theorem sum_fin_val (m : ℕ) :
    (∑ i : Fin m, i.val) = m * (m - 1) / 2 := by
  have h := two_mul_sum_fin_val m
  omega

theorem strictMono_fin_ge_val {m : ℕ} {c : Fin m → ℕ} (hc : StrictMono c) (i : Fin m) :
    i.val ≤ c i := by
  obtain ⟨val, isLt⟩ := i
  induction val with
  | zero => exact Nat.zero_le _
  | succ v ih =>
    have hv : v < m := Nat.lt_of_succ_lt isLt
    have hlt : c ⟨v, hv⟩ < c ⟨v + 1, isLt⟩ := hc (Nat.lt_succ_self v)
    have hle : v ≤ c ⟨v, hv⟩ := ih hv
    change v + 1 ≤ c ⟨v + 1, isLt⟩
    omega

theorem sum_top_indicator_range (m r : ℕ) (hr : r ≤ m) :
    (∑ x ∈ Finset.range m, if m ≤ x + r then (1 : ℕ) else 0) = r := by
  have hpart : Finset.range m = Finset.range (m - r) ∪ Finset.Ico (m - r) m := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (m - r)) (Finset.Ico (m - r) m) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
    omega
  rw [hpart, Finset.sum_union hdisj]
  have h0 : (∑ x ∈ Finset.range (m - r), if m ≤ x + r then (1 : ℕ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp only [Finset.mem_range] at hx
    split_ifs <;> omega
  have h1 : (∑ x ∈ Finset.Ico (m - r) m, if m ≤ x + r then (1 : ℕ) else 0) = r := by
    have heq : ∀ x ∈ Finset.Ico (m - r) m, (if m ≤ x + r then (1 : ℕ) else 0) = 1 := by
      intro x hx
      simp only [Finset.mem_Ico] at hx
      split_ifs <;> omega
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    omega
  omega

theorem sum_top_indicator_fin (m r : ℕ) (hr : r ≤ m) :
    (∑ i : Fin m, if m ≤ i.val + r then (1 : ℕ) else 0) = r := by
  rw [Fin.sum_univ_eq_sum_range (fun x => if m ≤ x + r then (1 : ℕ) else 0),
    sum_top_indicator_range m r hr]

theorem four_mul_le_add_sq (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  rw [Nat.pow_two]
  rcases le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    simp only [Nat.mul_add, Nat.add_mul]
    rw [Nat.mul_comm d a]
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    simp only [Nat.mul_add, Nat.add_mul]
    rw [Nat.mul_comm d b]
    omega

theorem coe_toNat_eq_max (z : ℤ) : ((Int.toNat z : ℕ) : ℤ) = max z 0 := by
  by_cases h : 0 ≤ z
  · rw [Int.toNat_of_nonneg h, max_eq_left h]
  · have hnp : z ≤ 0 := by omega
    have h0 : Int.toNat z = 0 := by omega
    rw [h0, max_eq_right hnp]
    rfl

/-! ## 1. Strict-Order & Two-Level Score Sequence Biconditionals -/

/-- Exact necessary and sufficient condition for a bounded strictly increasing sequence `Fin m → ℕ`
to have total sum `S`. -/
theorem exists_strictMono_le_sum_iff {m n S : ℕ} :
    (∃ c : Fin m → ℕ, StrictMono c ∧ (∀ i, c i ≤ n) ∧ (∑ i, c i = S)) ↔
      m * (m - 1) ≤ 2 * S ∧ 2 * S + m * (m - 1) ≤ 2 * m * n := by
  constructor
  · rintro ⟨c, hc, hle, hsum⟩
    have hlo : (∑ i : Fin m, i.val) ≤ ∑ i : Fin m, c i :=
      Finset.sum_le_sum (fun i _ => strictMono_fin_ge_val hc i)
    have h1 : m * (m - 1) ≤ 2 * S := by
      have := two_mul_sum_fin_val m
      omega
    let c' : Fin m → ℕ := fun i => n - c i.rev
    have hc' : StrictMono c' := by
      intro i j hij
      have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
      have hlt : c j.rev < c i.rev := hc hrev
      have hi : c i.rev ≤ n := hle i.rev
      dsimp [c']
      omega
    have hpoint : ∀ i : Fin m, c i.rev + i.val ≤ n := by
      intro i
      have hge : i.val ≤ n - c i.rev := strictMono_fin_ge_val hc' i
      have hi : c i.rev ≤ n := hle i.rev
      omega
    have hsum_rev : (∑ i : Fin m, c i.rev) = S := by
      rw [← hsum]
      exact Equiv.sum_comp Fin.revPerm c
    have hsum_ub : (∑ i : Fin m, (c i.rev + i.val)) ≤ ∑ _i : Fin m, n :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    rw [Finset.sum_add_distrib, hsum_rev, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_ub
    have h2 : 2 * S + m * (m - 1) ≤ 2 * m * n := by
      rw [Nat.mul_assoc 2 m n]
      have := two_mul_sum_fin_val m
      omega
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hS : S = 0 := by omega
      subst hS
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
    · have h2mn : 2 * m * n = 2 * (m * n) := Nat.mul_assoc 2 m n
      have hmn : m - 1 ≤ n := by
        have hmul : (2 * m) * (m - 1) ≤ (2 * m) * n := by
          have ha1 : (2 * m) * (m - 1) = 2 * (m * (m - 1)) := Nat.mul_assoc 2 m (m - 1)
          omega
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
      let base : ℕ := m * (m - 1) / 2
      have hbase2 : 2 * base = m * (m - 1) := by
        have := two_mul_sum_fin_val m
        have := sum_fin_val m
        dsimp [base]
        omega
      have hbase_le : base ≤ S := by omega
      let Δ : ℕ := S - base
      have hΔ_ub : Δ ≤ m * (n - (m - 1)) := by
        have hmul_sub : m * (n - (m - 1)) = m * n - m * (m - 1) := Nat.mul_sub m n (m - 1)
        have hle_mn : m * (m - 1) ≤ m * n := Nat.mul_le_mul_left m hmn
        dsimp [Δ]
        omega
      let q : ℕ := Δ / m
      let r : ℕ := Δ % m
      have hqr : m * q + r = Δ := Nat.div_add_mod Δ m
      have hr_lt : r < m := Nat.mod_lt Δ hm_pos
      let c : Fin m → ℕ := fun i => i.val + q + if m ≤ i.val + r then 1 else 0
      refine ⟨c, ?_, ?_, ?_⟩
      · intro i j hij
        have hij_val : i.val < j.val := hij
        dsimp [c]
        split_ifs <;> omega
      · intro i
        have hi_lt : i.val < m := i.isLt
        dsimp [c]
        rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
        · have hq_le : q ≤ n - (m - 1) := by
            have : m * q ≤ m * (n - (m - 1)) := by omega
            exact Nat.le_of_mul_le_mul_left this hm_pos
          split_ifs <;> omega
        · have hq_lt : q < n - (m - 1) := by
            by_contra hge
            have hge' : n - (m - 1) ≤ q := by omega
            have : m * (n - (m - 1)) ≤ m * q := Nat.mul_le_mul_left m hge'
            omega
          split_ifs <;> omega
      · dsimp [c]
        simp only [Finset.sum_add_distrib, sum_fin_val, Finset.sum_const, Finset.card_fin,
          smul_eq_mul]
        rw [sum_top_indicator_fin m r (Nat.le_of_lt hr_lt)]
        change base + m * q + r = S
        omega

/-- **Strict-Order Score Sequence Biconditional:** for `k ≤ m`, there exists a strictly increasing
sequence `c : Fin m → ℕ` bounded by `n` with sum `n * k` iff `m * (m - 1) ≤ 2 * n * min k (m - k)`. -/
theorem exists_strict_inc_sum_iff {m n k : ℕ} (hk : k ≤ m) :
    (∃ c : Fin m → ℕ, StrictMono c ∧ (∀ i, c i ≤ n) ∧ (∑ i, c i = n * k)) ↔
      m * (m - 1) ≤ 2 * n * min k (m - k) := by
  rw [exists_strictMono_le_sum_iff]
  have hsub : n * (m - k) = n * m - n * k := Nat.mul_sub n m k
  have hnk_le : n * k ≤ n * m := Nat.mul_le_mul_left n hk
  have h2mn : 2 * m * n = 2 * (n * m) := by
    rw [Nat.mul_assoc 2 m n, Nat.mul_comm m n]
  rcases le_total k (m - k) with hmin | hmin
  · rw [min_eq_left hmin, Nat.mul_assoc 2 n k]
    have hk2 : n * k ≤ n * (m - k) := Nat.mul_le_mul_left n hmin
    omega
  · rw [min_eq_right hmin, Nat.mul_assoc 2 n (m - k)]
    have hk2 : n * (m - k) ≤ n * k := Nat.mul_le_mul_left n hmin
    omega

/-- **Two-Level `[1, m - 1]` Arithmetic Biconditional:** for `2 ≤ m` and `k < m`,
`c 0 + (m - 1) * c 1 = n * k` has a solution `0 ≤ c 0 < c 1 ≤ n` iff
`(n * k) / m + 1 ≤ (n * k) / (m - 1)`. -/
theorem twoLevel_one_pred_arith_iff {m n k : ℕ} (hm : 2 ≤ m) (hkm : k < m) :
    (∃ c : Fin 2 → ℕ, StrictMono c ∧ (∀ i, c i ≤ n) ∧ c 0 + (m - 1) * c 1 = n * k) ↔
      (n * k) / m + 1 ≤ (n * k) / (m - 1) := by
  have hm_pos : 0 < m := by omega
  have hm1_pos : 0 < m - 1 := by omega
  have hpred_mul : ∀ x : ℕ, (m - 1) * x + x = m * x := fun x => by
    calc
      (m - 1) * x + x = (m - 1) * x + 1 * x := by rw [Nat.one_mul]
      _ = ((m - 1) + 1) * x := (Nat.add_mul (m - 1) 1 x).symm
      _ = m * x := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  constructor
  · rintro ⟨c, hc, _, hsum⟩
    have hlt : c 0 < c 1 := hc (by decide : (0 : Fin 2) < 1)
    have hmul_gt : n * k < m * c 1 := by
      have := hpred_mul (c 1)
      omega
    have hdiv_lt : (n * k) / m < c 1 :=
      (Nat.div_lt_iff_lt_mul hm_pos).mpr (by rw [Nat.mul_comm (c 1) m]; exact hmul_gt)
    have hdiv_ge : c 1 ≤ (n * k) / (m - 1) := by
      rw [Nat.le_div_iff_mul_le hm1_pos, Nat.mul_comm]
      omega
    omega
  · intro hgap
    let q : ℕ := (n * k) / (m - 1)
    let r : ℕ := (n * k) % (m - 1)
    have hqr : (m - 1) * q + r = n * k := Nat.div_add_mod (n * k) (m - 1)
    have hr_lt : r < m - 1 := Nat.mod_lt (n * k) hm1_pos
    have hq_le_n : q ≤ n := by
      rw [Nat.div_le_iff_le_mul_add_pred hm1_pos]
      have hkm1 : k ≤ m - 1 := by omega
      have hmul : n * k ≤ n * (m - 1) := Nat.mul_le_mul_left n hkm1
      have hcomm : n * (m - 1) = (m - 1) * n := Nat.mul_comm n (m - 1)
      omega
    have hr_lt_q : r < q := by
      by_contra hge
      have hge' : q ≤ r := by omega
      have hmq_le : m * q ≤ n * k := by
        have := hpred_mul q
        omega
      have hq_le_div : q ≤ (n * k) / m := by
        rw [Nat.le_div_iff_mul_le hm_pos, Nat.mul_comm]
        exact hmq_le
      omega
    let w : Fin 2 → ℕ := fun i => if i.val = 0 then r else q
    refine ⟨w, ?_, ?_, ?_⟩
    · intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      have hij_v : i.val < j.val := hij
      dsimp [w]
      split_ifs <;> omega
    · intro i
      dsimp [w]
      split_ifs <;> omega
    · dsimp [w]
      omega

/-! ## 2. Prefix/Suffix Sums, Universal-Electorate & Asymptotic `gcd` Completeness -/

/-- Strict prefix sum `∑_{i < r} L[i]` of a composition `L` before index `r`. -/
def prefixSum (L : List ℕ) (r : Fin L.length) : ℕ :=
  (L.take r.val).sum

/-- Strict suffix sum `∑_{i > r} L[i]` of a composition `L` after index `r`. -/
def suffixSum (L : List ℕ) (r : Fin L.length) : ℕ :=
  (L.drop (r.val + 1)).sum

theorem sum_fin_getElem_eq_list_sum (L : List ℕ) :
    (∑ r : Fin L.length, L[r.val]'r.isLt) = L.sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    erw [Fin.sum_univ_succ]
    simp [ih]

theorem prefixSum_cons_zero (a : ℕ) (tl : List ℕ) :
    prefixSum (a :: tl) 0 = 0 := by
  simp [prefixSum]

theorem prefixSum_cons_succ (a : ℕ) (tl : List ℕ) (r : Fin tl.length) :
    prefixSum (a :: tl) r.succ = a + prefixSum tl r := by
  simp [prefixSum]

theorem suffixSum_cons_zero (a : ℕ) (tl : List ℕ) :
    suffixSum (a :: tl) 0 = tl.sum := by
  simp [suffixSum]

theorem suffixSum_cons_succ (a : ℕ) (tl : List ℕ) (r : Fin tl.length) :
    suffixSum (a :: tl) r.succ = suffixSum tl r := by
  simp [suffixSum]

theorem prefixSum_add_get_add_suffixSum (L : List ℕ) (r : Fin L.length) :
    prefixSum L r + L[r.val]'r.isLt + suffixSum L r = L.sum := by
  induction L with
  | nil => exact Fin.elim0 r
  | cons a tl ih =>
    refine Fin.cases ?_ ?_ r
    · simp [prefixSum_cons_zero, suffixSum_cons_zero]
    · intro j
      have hj := ih j
      simp only [prefixSum_cons_succ, suffixSum_cons_succ, Fin.val_succ, List.getElem_cons_succ,
        List.sum_cons]
      omega

/-- Fundamental antisymmetry identity: `∑_r L[r] * prefixSum L r = ∑_r L[r] * suffixSum L r`. -/
theorem sum_mul_prefixSum_eq_sum_mul_suffixSum (L : List ℕ) :
    (∑ r : Fin L.length, L[r.val]'r.isLt * prefixSum L r) =
      ∑ r : Fin L.length, L[r.val]'r.isLt * suffixSum L r := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    erw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      prefixSum_cons_zero, suffixSum_cons_zero, prefixSum_cons_succ, suffixSum_cons_succ,
      Nat.mul_zero, Nat.zero_add, Nat.mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_fin_getElem_eq_list_sum, ih]
    rw [Nat.mul_comm tl.sum a]

theorem prefixSum_step_le (L : List ℕ) {i j : Fin L.length} (hij : i < j) :
    prefixSum L i + L[i.val]'i.isLt ≤ prefixSum L j := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons a tl ih =>
    revert hij
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · intro h; exact (lt_irrefl _ h).elim
      · intro j' _
        simp only [prefixSum_cons_zero, prefixSum_cons_succ, Fin.val_zero, List.getElem_cons_zero]
        omega
    · intro i'
      refine Fin.cases ?_ ?_ j
      · intro h
        exact (Fin.not_lt_zero _ h).elim
      · intro j' h
        have hij' : i' < j' := Fin.succ_lt_succ_iff.mp h
        have hstep := ih hij'
        simp only [prefixSum_cons_succ, Fin.val_succ, List.getElem_cons_succ]
        omega

theorem suffixSum_step_le (L : List ℕ) {i j : Fin L.length} (hij : i < j) :
    suffixSum L j + L[j.val]'j.isLt ≤ suffixSum L i := by
  have hi := prefixSum_add_get_add_suffixSum L i
  have hj := prefixSum_add_get_add_suffixSum L j
  have hp := prefixSum_step_le L hij
  omega

/-- Closed-form level score witness `c_r = (q + prefixSum L r) - suffixSum L r` for universal
electorates when `q = (n * k) / m`. -/
def universalWitness (L : List ℕ) (q : ℕ) (r : Fin L.length) : ℕ :=
  (q + prefixSum L r) - suffixSum L r

theorem universalWitness_spec {m n q : ℕ} (L : List ℕ)
    (hpos : ∀ r : Fin L.length, 0 < L[r.val]'r.isLt) (hsum : L.sum = m)
    (hq_lo : m - 1 ≤ q) (hq_hi : q + (m - 1) ≤ n) :
    StrictMono (universalWitness L q) ∧
      (∀ r : Fin L.length, universalWitness L q r ≤ n) ∧
      (∑ r : Fin L.length, L[r.val]'r.isLt * universalWitness L q r) = m * q := by
  have hpre_ub : ∀ r : Fin L.length, prefixSum L r ≤ m - 1 := by
    intro r
    have h1 := prefixSum_add_get_add_suffixSum L r
    have h2 := hpos r
    omega
  have hsuf_ub : ∀ r : Fin L.length, suffixSum L r ≤ m - 1 := by
    intro r
    have h1 := prefixSum_add_get_add_suffixSum L r
    have h2 := hpos r
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hp := prefixSum_step_le L hij
    have hs := suffixSum_step_le L hij
    have hpi := hpos i
    have hpj := hpos j
    have hsi := hsuf_ub i
    have hsj := hsuf_ub j
    unfold universalWitness
    omega
  · intro r
    have hpr := hpre_ub r
    unfold universalWitness
    omega
  · have hpoint : ∀ r : Fin L.length,
        L[r.val]'r.isLt * universalWitness L q r + L[r.val]'r.isLt * suffixSum L r =
          L[r.val]'r.isLt * q + L[r.val]'r.isLt * prefixSum L r := by
      intro r
      have hsr : suffixSum L r ≤ q + prefixSum L r := by
        have := hsuf_ub r
        omega
      unfold universalWitness
      rw [← Nat.mul_add, Nat.sub_add_cancel hsr, Nat.mul_add]
    have hsum_eq :
        (∑ r : Fin L.length, (L[r.val]'r.isLt * universalWitness L q r + L[r.val]'r.isLt * suffixSum L r)) =
          ∑ r : Fin L.length, (L[r.val]'r.isLt * q + L[r.val]'r.isLt * prefixSum L r) :=
      Finset.sum_congr rfl (fun r _ => hpoint r)
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, sum_fin_getElem_eq_list_sum, hsum,
      sum_mul_prefixSum_eq_sum_mul_suffixSum] at hsum_eq
    omega

/-- **Universal-Electorate Arithmetic Biconditional:** for `1 ≤ n`, `1 ≤ k`, `k < m`, every
positive composition `L` of `m` admits a bounded strictly increasing `c` with weighted sum `n * k`
iff `m ∣ n * k ∧ m * (m - 1) ≤ n * min k (m - k)`. -/
theorem universal_kApproval_arith_iff {m n k : ℕ}
    (_hn : 1 ≤ n) (hk : 1 ≤ k) (hkm : k < m) :
    (∀ L : List ℕ, (∀ r : Fin L.length, 0 < L[r.val]'r.isLt) → L.sum = m →
      ∃ c : Fin L.length → ℕ,
        StrictMono c ∧ (∀ r, c r ≤ n) ∧ (∑ r, L[r.val]'r.isLt * c r) = n * k) ↔
      m ∣ n * k ∧ m * (m - 1) ≤ n * min k (m - k) := by
  have hm : 2 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hpred_mul : ∀ x : ℕ, (m - 1) * x + x = m * x := fun x => by
    calc
      (m - 1) * x + x = (m - 1) * x + 1 * x := by rw [Nat.one_mul]
      _ = ((m - 1) + 1) * x := (Nat.add_mul (m - 1) 1 x).symm
      _ = m * x := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  constructor
  · intro hall
    obtain ⟨c_all, _, _, hsum_all⟩ :=
      hall [m] (fun r => by match r with | ⟨0, _⟩ => simp; omega) (by simp)
    have hdvd : m ∣ n * k := ⟨c_all 0, by simpa using hsum_all.symm⟩
    obtain ⟨q, hq⟩ := hdvd
    obtain ⟨c_lo, hc_lo_mono, _, hsum_lo⟩ :=
      hall [1, m - 1]
        (fun r => by match r with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp; omega)
        (by simp; omega)
    have hlo_lt : c_lo 0 < c_lo 1 := hc_lo_mono (by decide : (0 : Fin 2) < 1)
    have hlo_eq : c_lo 0 + (m - 1) * c_lo 1 = m * q := by
      simpa [Fin.sum_univ_two, hq] using hsum_lo
    have hq_lt_c1 : q < c_lo 1 := by
      by_contra hge
      have hge' : c_lo 1 ≤ q := by omega
      have h1 : (m - 1) * c_lo 1 ≤ (m - 1) * q := Nat.mul_le_mul_left (m - 1) hge'
      have h2 := hpred_mul q
      omega
    have hm1_le_q : m - 1 ≤ q := by
      have h1 : (m - 1) * (q + 1) ≤ (m - 1) * c_lo 1 := Nat.mul_le_mul_left (m - 1) hq_lt_c1
      have h2 := hpred_mul q
      have h3 : (m - 1) * (q + 1) = (m - 1) * q + (m - 1) := by rw [Nat.mul_add, Nat.mul_one]
      omega
    obtain ⟨c_hi, hc_hi_mono, hc_hi_ub, hsum_hi⟩ :=
      hall [m - 1, 1]
        (fun r => by match r with | ⟨0, _⟩ => simp; omega | ⟨1, _⟩ => simp)
        (by simp; omega)
    have hhi_lt : c_hi 0 < c_hi 1 := hc_hi_mono (by decide : (0 : Fin 2) < 1)
    have hhi_ub1 : c_hi 1 ≤ n := hc_hi_ub 1
    have hhi_eq : (m - 1) * c_hi 0 + c_hi 1 = m * q := by
      simpa [Fin.sum_univ_two, hq] using hsum_hi
    have hc0_lt_q : c_hi 0 < q := by
      by_contra hge
      have hge' : q ≤ c_hi 0 := by omega
      have h1 : (m - 1) * q ≤ (m - 1) * c_hi 0 := Nat.mul_le_mul_left (m - 1) hge'
      have h2 := hpred_mul q
      omega
    have hq_hi : q + (m - 1) ≤ n := by
      have h1 : (m - 1) * (c_hi 0 + 1) ≤ (m - 1) * q := Nat.mul_le_mul_left (m - 1) hc0_lt_q
      have h2 := hpred_mul q
      have h3 : (m - 1) * (c_hi 0 + 1) = (m - 1) * c_hi 0 + (m - 1) := by rw [Nat.mul_add, Nat.mul_one]
      omega
    have hnk_lo : m * (m - 1) ≤ n * k := by
      rw [hq]
      exact Nat.mul_le_mul_left m hm1_le_q
    have hnk_hi : m * (m - 1) ≤ n * (m - k) := by
      have hmul : m * (q + (m - 1)) ≤ m * n := Nat.mul_le_mul_left m hq_hi
      have hsub : n * (m - k) = n * m - n * k := Nat.mul_sub n m k
      have hexp : m * (q + (m - 1)) = m * q + m * (m - 1) := Nat.mul_add m q (m - 1)
      have hcomm : m * n = n * m := Nat.mul_comm m n
      omega
    refine ⟨⟨q, hq⟩, ?_⟩
    rcases le_total k (m - k) with hmin | hmin
    · rw [min_eq_left hmin]; exact hnk_lo
    · rw [min_eq_right hmin]; exact hnk_hi
  · rintro ⟨⟨q, hq⟩, hbound⟩ L hpos hsum
    have hnk_lo : m * (m - 1) ≤ n * k := by
      rcases le_total k (m - k) with hmin | hmin
      · rw [min_eq_left hmin] at hbound; exact hbound
      · rw [min_eq_right hmin] at hbound
        exact le_trans hbound (Nat.mul_le_mul_left n hmin)
    have hnk_hi : m * (m - 1) ≤ n * (m - k) := by
      rcases le_total k (m - k) with hmin | hmin
      · rw [min_eq_left hmin] at hbound
        exact le_trans hbound (Nat.mul_le_mul_left n hmin)
      · rw [min_eq_right hmin] at hbound; exact hbound
    have hq_lo : m - 1 ≤ q := by
      rw [hq] at hnk_lo
      exact Nat.le_of_mul_le_mul_left hnk_lo hm_pos
    have hq_hi : q + (m - 1) ≤ n := by
      have hsub : n * (m - k) = n * m - n * k := Nat.mul_sub n m k
      have hnk_le : n * k ≤ n * m := Nat.mul_le_mul_left n (Nat.le_of_lt hkm)
      have hmul : m * (q + (m - 1)) ≤ m * n := by
        have hexp : m * (q + (m - 1)) = m * q + m * (m - 1) := Nat.mul_add m q (m - 1)
        have hcomm : m * n = n * m := Nat.mul_comm m n
        omega
      exact Nat.le_of_mul_le_mul_left hmul hm_pos
    obtain ⟨hm_w, hub_w, hsum_w⟩ := universalWitness_spec L hpos hsum hq_lo hq_hi
    exact ⟨universalWitness L q, hm_w, hub_w, by omega⟩

/-- Equivalent `List`-membership phrasing of `universal_kApproval_arith_iff`. -/
theorem universal_kApproval_arith_mem_iff {m n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkm : k < m) :
    (∀ L : List ℕ, L ≠ [] → (∀ x ∈ L, 0 < x) → L.sum = m →
      ∃ c : Fin L.length → ℕ,
        StrictMono c ∧ (∀ r, c r ≤ n) ∧ (∑ r, L[r.val]'r.isLt * c r) = n * k) ↔
      m ∣ n * k ∧ m * (m - 1) ≤ n * min k (m - k) := by
  rw [← universal_kApproval_arith_iff hn hk hkm]
  constructor
  · intro hall L hpos hsum
    have hne : L ≠ [] := by
      rintro rfl
      simp at hsum
      omega
    refine hall L hne (fun x hx => ?_) hsum
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact hpos ⟨i, hi⟩
  · intro hall L _ hmem hsum
    exact hall L (fun r => hmem (L[r.val]'r.isLt) (List.getElem_mem r.isLt)) hsum

/-- Computable generalized Bézout coefficients for `List.foldr Nat.gcd 0 L`. -/
def listBezout : (L : List ℕ) → Fin L.length → ℤ
  | [], i => Fin.elim0 i
  | a :: tl, i =>
      Fin.cases (Nat.gcdA a (List.foldr Nat.gcd 0 tl))
        (fun j => Nat.gcdB a (List.foldr Nat.gcd 0 tl) * listBezout tl j) i

theorem sum_mul_listBezout (L : List ℕ) :
    (∑ r : Fin L.length, (L[r.val]'r.isLt : ℤ) * listBezout L r) =
      ((List.foldr Nat.gcd 0 L : ℕ) : ℤ) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    erw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      listBezout, Fin.cases_zero, Fin.cases_succ, List.foldr_cons]
    have hpull :
        (∑ i : Fin tl.length,
            (tl[i.val]'i.isLt : ℤ) * (Nat.gcdB a (List.foldr Nat.gcd 0 tl) * listBezout tl i)) =
          Nat.gcdB a (List.foldr Nat.gcd 0 tl) *
            ∑ i : Fin tl.length, (tl[i.val]'i.isLt : ℤ) * listBezout tl i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← mul_assoc, mul_comm (tl[i.val]'i.isLt : ℤ), mul_assoc]
    rw [hpull, ih, Nat.gcd_eq_gcd_ab, mul_comm (Nat.gcdB a _) _]

theorem foldr_gcd_dvd_getElem (L : List ℕ) (r : Fin L.length) :
    List.foldr Nat.gcd 0 L ∣ L[r.val]'r.isLt := by
  induction L with
  | nil => exact Fin.elim0 r
  | cons a tl ih =>
    refine Fin.cases ?_ ?_ r
    · simp only [List.foldr_cons, Fin.val_zero, List.getElem_cons_zero]
      exact Nat.gcd_dvd_left a _
    · intro j
      simp only [List.foldr_cons, Fin.val_succ, List.getElem_cons_succ]
      exact dvd_trans (Nat.gcd_dvd_right a _) (ih j)

theorem foldr_gcd_dvd_sum (L : List ℕ) :
    List.foldr Nat.gcd 0 L ∣ L.sum := by
  rw [← sum_fin_getElem_eq_list_sum]
  exact Finset.dvd_sum (fun r _ => foldr_gcd_dvd_getElem L r)

theorem pos_comp_length_le (L : List ℕ) (hpos : ∀ r : Fin L.length, 0 < L[r.val]'r.isLt) :
    L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha : 0 < a := hpos ⟨0, by simp⟩
    have htl : ∀ r : Fin tl.length, 0 < tl[r.val]'r.isLt := fun r => hpos r.succ
    have hih := ih htl
    simp only [List.length_cons, List.sum_cons]
    omega

theorem getElem_le_sum (L : List ℕ) (r : Fin L.length) :
    L[r.val]'r.isLt ≤ L.sum := by
  have h := prefixSum_add_get_add_suffixSum L r
  omega

def bezoutListBound (L : List ℕ) : ℕ :=
  ∑ r : Fin L.length, (listBezout L r).natAbs

def boundedPosLists (m : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | d + 1 =>
      [] :: ((List.range m).flatMap fun x =>
        (boundedPosLists m d).map fun tl => (x + 1) :: tl)

theorem mem_boundedPosLists {m : ℕ} : ∀ (d : ℕ) (L : List ℕ),
    L.length ≤ d →
    (∀ r : Fin L.length, 0 < L[r.val]'r.isLt) →
    (∀ r : Fin L.length, L[r.val]'r.isLt ≤ m) →
    L ∈ boundedPosLists m d
  | 0, L, hlen, _, _ => by
      have hnil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp [boundedPosLists]
  | d + 1, [], _, _, _ => by
      simp [boundedPosLists]
  | d + 1, a :: tl, hlen, hpos, hub => by
      have ha_pos : 0 < a := hpos ⟨0, by simp⟩
      have ha_ub : a ≤ m := hub ⟨0, by simp⟩
      have htl_mem : tl ∈ boundedPosLists m d :=
        mem_boundedPosLists d tl (by simp at hlen; omega) (fun r => hpos r.succ) (fun r => hub r.succ)
      simp only [boundedPosLists, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
      exact Or.inr ⟨a - 1, by omega, tl, htl_mem, by rw [Nat.sub_add_cancel ha_pos]⟩

theorem le_list_map_sum {α : Type*} (f : α → ℕ) {x : α} {xs : List α} (hx : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.map_cons, List.sum_cons]
    rcases hx with rfl | hmem
    · omega
    · have := ih hmem
      omega

def bezoutUniformBound (m : ℕ) : ℕ :=
  ((boundedPosLists m m).map bezoutListBound).sum

theorem natAbs_listBezout_le_uniform {m : ℕ} (L : List ℕ)
    (hpos : ∀ r : Fin L.length, 0 < L[r.val]'r.isLt) (hsum : L.sum = m) (r : Fin L.length) :
    (listBezout L r).natAbs ≤ bezoutUniformBound m := by
  have hlen : L.length ≤ m := by
    rw [← hsum]
    exact pos_comp_length_le L hpos
  have hub : ∀ i : Fin L.length, L[i.val]'i.isLt ≤ m := fun i => by
    rw [← hsum]
    exact getElem_le_sum L i
  have hmem : L ∈ boundedPosLists m m := mem_boundedPosLists m L hlen hpos hub
  have h1 : (listBezout L r).natAbs ≤ bezoutListBound L :=
    Finset.single_le_sum (f := fun j : Fin L.length => (listBezout L j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  exact le_trans h1 (le_list_map_sum bezoutListBound hmem)

/-- **Asymptotic `gcd` Completeness (Arithmetic Engine):** for `1 ≤ k < m`, there exists `N₀` such
that for all `n ≥ N₀` and every positive composition `L` of `m`, a bounded strictly increasing
score witness exists iff `List.foldr Nat.gcd 0 L ∣ n * k`. -/
theorem gcd_complete_arith_eventually {m k : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ L : List ℕ,
      (∀ r : Fin L.length, 0 < L[r.val]'r.isLt) → L.sum = m →
        ((∃ c : Fin L.length → ℕ,
            StrictMono c ∧ (∀ r, c r ≤ n) ∧ (∑ r, L[r.val]'r.isLt * c r) = n * k) ↔
          List.foldr Nat.gcd 0 L ∣ n * k) := by
  have hm_pos : 0 < m := by omega
  let B : ℕ := bezoutUniformBound m
  let M : ℕ := m * B + 1
  let pad : ℕ := M * m + m * B + 1
  refine ⟨m * pad, fun n hn L hpos hsum => ?_⟩
  let g : ℕ := List.foldr Nat.gcd 0 L
  constructor
  · rintro ⟨c, _, _, hcsum⟩
    rw [← hcsum]
    exact Finset.dvd_sum (fun r _ => dvd_mul_of_dvd_left (foldr_gcd_dvd_getElem L r) (c r))
  · intro hdvd
    have hg_dvd_m : g ∣ m := by
      rw [← hsum]
      exact foldr_gcd_dvd_sum L
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_m hm_pos
    let q : ℕ := (n * k) / m
    let rem : ℕ := (n * k) % m
    have hqr : m * q + rem = n * k := Nat.div_add_mod (n * k) m
    have hrem_lt : rem < m := Nat.mod_lt (n * k) hm_pos
    have hg_dvd_rem : g ∣ rem := by
      have hg_mq : g ∣ m * q := dvd_mul_of_dvd_left hg_dvd_m q
      exact (Nat.dvd_add_right hg_mq).mp (by rw [hqr]; exact hdvd)
    obtain ⟨t, ht⟩ := hg_dvd_rem
    have ht_lt : t < m := by
      have h1 : 1 * t ≤ g * t := Nat.mul_le_mul_right t hg_pos
      omega
    have hq_lo : pad ≤ q := by
      rw [Nat.le_div_iff_mul_le hm_pos]
      have hnk : n ≤ n * k := Nat.le_mul_of_pos_right n hk
      have hcomm : pad * m = m * pad := Nat.mul_comm pad m
      omega
    have hq_hi : q + pad ≤ n := by
      have hkm1 : k ≤ m - 1 := by omega
      have hnk_ub : n * k ≤ n * (m - 1) := Nat.mul_le_mul_left n hkm1
      have hsub : n * (m - 1) = n * m - n := by simpa using Nat.mul_sub n m 1
      have hnk_le_nm : n ≤ n * m := Nat.le_mul_of_pos_right n hm_pos
      have hmul : m * (q + pad) ≤ m * n := by
        have hexp : m * (q + pad) = m * q + m * pad := Nat.mul_add m q pad
        have hcomm : m * n = n * m := Nat.mul_comm m n
        omega
      exact Nat.le_of_mul_le_mul_left hmul hm_pos
    let cZ : Fin L.length → ℤ := fun r =>
      (q : ℤ) + (t : ℤ) * listBezout L r +
        (M : ℤ) * ((prefixSum L r : ℤ) - (suffixSum L r : ℤ))
    have hub_term : ∀ r : Fin L.length,
        -((m * B : ℕ) : ℤ) ≤ (t : ℤ) * listBezout L r ∧
          (t : ℤ) * listBezout L r ≤ ((m * B : ℕ) : ℤ) := by
      intro r
      let bNat : ℕ := (listBezout L r).natAbs
      have hnat_mul : t * bNat ≤ m * B :=
        Nat.mul_le_mul (Nat.le_of_lt ht_lt) (natAbs_listBezout_le_uniform L hpos hsum r)
      have hbZ_lo : -(bNat : ℤ) ≤ listBezout L r := by dsimp [bNat]; omega
      have hbZ_hi : listBezout L r ≤ (bNat : ℤ) := by dsimp [bNat]; omega
      have hmul_lo : (t : ℤ) * (-(bNat : ℤ)) ≤ (t : ℤ) * listBezout L r :=
        Int.mul_le_mul_of_nonneg_left hbZ_lo (by omega)
      have hmul_hi : (t : ℤ) * listBezout L r ≤ (t : ℤ) * (bNat : ℤ) :=
        Int.mul_le_mul_of_nonneg_left hbZ_hi (by omega)
      have hcast_mul : (t : ℤ) * (bNat : ℤ) = ((t * bNat : ℕ) : ℤ) := (Nat.cast_mul t bNat).symm
      have hcast_neg : (t : ℤ) * (-(bNat : ℤ)) = -((t * bNat : ℕ) : ℤ) := by
        rw [mul_neg, hcast_mul]
      omega
    have hcZ_bounds : ∀ r : Fin L.length, 0 ≤ cZ r ∧ cZ r ≤ (n : ℤ) := by
      intro r
      have ht_bd := hub_term r
      have hps := prefixSum_add_get_add_suffixSum L r
      have hdiff_lo : -(m : ℤ) ≤ (prefixSum L r : ℤ) - (suffixSum L r : ℤ) := by omega
      have hdiff_hi : (prefixSum L r : ℤ) - (suffixSum L r : ℤ) ≤ (m : ℤ) := by omega
      have hM_lo : (M : ℤ) * (-(m : ℤ)) ≤ (M : ℤ) * ((prefixSum L r : ℤ) - (suffixSum L r : ℤ)) :=
        Int.mul_le_mul_of_nonneg_left hdiff_lo (by omega)
      have hM_hi : (M : ℤ) * ((prefixSum L r : ℤ) - (suffixSum L r : ℤ)) ≤ (M : ℤ) * (m : ℤ) :=
        Int.mul_le_mul_of_nonneg_left hdiff_hi (by omega)
      have hMm_cast : (M : ℤ) * (m : ℤ) = ((M * m : ℕ) : ℤ) := (Nat.cast_mul M m).symm
      have hMm_neg : (M : ℤ) * (-(m : ℤ)) = -((M * m : ℕ) : ℤ) := by rw [mul_neg, hMm_cast]
      have hpad_def : pad = M * m + m * B + 1 := rfl
      dsimp [cZ]
      omega
    have hcZ_mono : StrictMono cZ := by
      intro i j hij
      have hti := hub_term i
      have htj := hub_term j
      have hp := prefixSum_step_le L hij
      have hs := suffixSum_step_le L hij
      have hpi := hpos i
      have hpj := hpos j
      let diff_ij : ℤ :=
        ((prefixSum L j : ℤ) - (suffixSum L j : ℤ)) -
          ((prefixSum L i : ℤ) - (suffixSum L i : ℤ))
      have hdiff2 : (2 : ℤ) ≤ diff_ij := by dsimp [diff_ij]; omega
      have hM_diff : (M : ℤ) * 2 ≤ (M : ℤ) * diff_ij :=
        Int.mul_le_mul_of_nonneg_left hdiff2 (by omega)
      have hM_sub :
          (M : ℤ) * diff_ij =
            (M : ℤ) * ((prefixSum L j : ℤ) - (suffixSum L j : ℤ)) -
              (M : ℤ) * ((prefixSum L i : ℤ) - (suffixSum L i : ℤ)) :=
        mul_sub (M : ℤ) _ _
      have hM2 : (M : ℤ) * 2 = 2 * ((m * B : ℕ) : ℤ) + 2 := by
        have : M = m * B + 1 := rfl
        omega
      rw [hM2, hM_sub] at hM_diff
      dsimp [cZ]
      omega
    have hcZ_sum : (∑ r : Fin L.length, (L[r.val]'r.isLt : ℤ) * cZ r) = (n * k : ℤ) := by
      have hexp : ∀ r : Fin L.length,
          (L[r.val]'r.isLt : ℤ) * cZ r =
            (L[r.val]'r.isLt : ℤ) * (q : ℤ) +
              (t : ℤ) * ((L[r.val]'r.isLt : ℤ) * listBezout L r) +
              (M : ℤ) * ((L[r.val]'r.isLt : ℤ) * (prefixSum L r : ℤ) -
                (L[r.val]'r.isLt : ℤ) * (suffixSum L r : ℤ)) := by
        intro r
        dsimp [cZ]
        rw [mul_add, mul_add]
        have hmid : (L[r.val]'r.isLt : ℤ) * ((t : ℤ) * listBezout L r) =
            (t : ℤ) * ((L[r.val]'r.isLt : ℤ) * listBezout L r) := by
          rw [← mul_assoc, mul_comm (L[r.val]'r.isLt : ℤ) (t : ℤ), mul_assoc]
        have hend : (L[r.val]'r.isLt : ℤ) * ((M : ℤ) * ((prefixSum L r : ℤ) - (suffixSum L r : ℤ))) =
            (M : ℤ) * ((L[r.val]'r.isLt : ℤ) * (prefixSum L r : ℤ) -
              (L[r.val]'r.isLt : ℤ) * (suffixSum L r : ℤ)) := by
          rw [← mul_assoc, mul_comm (L[r.val]'r.isLt : ℤ) (M : ℤ), mul_assoc, mul_sub]
        rw [hmid, hend]
      rw [Finset.sum_congr rfl (fun r _ => hexp r)]
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hlsum : (∑ r : Fin L.length, (L[r.val]'r.isLt : ℤ)) = (m : ℤ) := by
        rw [← Nat.cast_sum, sum_fin_getElem_eq_list_sum, hsum]
      have hanti :
          (∑ r : Fin L.length, (L[r.val]'r.isLt : ℤ) * (prefixSum L r : ℤ)) =
            ∑ r : Fin L.length, (L[r.val]'r.isLt : ℤ) * (suffixSum L r : ℤ) := by
        have hnat := congrArg (Nat.cast (R := ℤ)) (sum_mul_prefixSum_eq_sum_mul_suffixSum L)
        simpa only [Nat.cast_sum, Nat.cast_mul] using hnat
      rw [hlsum, sum_mul_listBezout, hanti, sub_self, mul_zero, add_zero]
      have hqr_nat : m * q + t * g = n * k := by
        have htg : t * g = g * t := Nat.mul_comm t g
        omega
      have hqrZ := congrArg (Nat.cast (R := ℤ)) hqr_nat
      simpa only [Nat.cast_add, Nat.cast_mul] using hqrZ
    let c : Fin L.length → ℕ := fun r => (cZ r).toNat
    have hc_coe : ∀ r : Fin L.length, (c r : ℤ) = cZ r := fun r =>
      Int.toNat_of_nonneg (hcZ_bounds r).1
    refine ⟨c, ?_, ?_, ?_⟩
    · intro i j hij
      have hlt : (c i : ℤ) < (c j : ℤ) := by rw [hc_coe i, hc_coe j]; exact hcZ_mono hij
      omega
    · intro r
      have hle : (c r : ℤ) ≤ (n : ℤ) := by rw [hc_coe r]; exact (hcZ_bounds r).2
      omega
    · apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_sum, Nat.cast_mul]
      simp only [Nat.cast_mul, hc_coe]
      simpa only [Nat.cast_mul] using hcZ_sum

/-! ## 3. Universal Parity-Refutation Arithmetic Witnesses -/

/-- Reversal duality on arithmetic score witnesses between `(k, L)` and `(m - k, L.reverse)`. -/
theorem arith_reverse_iff {m n k : ℕ} (hk : k ≤ m) (L : List ℕ) (hsum : L.sum = m) :
    (∃ c : Fin L.length → ℕ, StrictMono c ∧ (∀ r, c r ≤ n) ∧ (∑ r, L[r.val]'r.isLt * c r) = n * k) ↔
      (∃ c : Fin L.reverse.length → ℕ,
        StrictMono c ∧ (∀ r, c r ≤ n) ∧ (∑ r, L.reverse[r.val] * c r) = n * (m - k)) := by
  have fwd : ∀ {k' : ℕ} (hk' : k' ≤ m) (L' : List ℕ) (hsum' : L'.sum = m),
      (∃ c : Fin L'.length → ℕ, StrictMono c ∧ (∀ r, c r ≤ n) ∧ (∑ r, L'[r.val]'r.isLt * c r) = n * k') →
      (∃ c : Fin L'.reverse.length → ℕ,
        StrictMono c ∧ (∀ r, c r ≤ n) ∧ (∑ r, L'.reverse[r.val] * c r) = n * (m - k')) := by
    intro k' hk' L' hsum' ⟨c, hc, hle, hcsum⟩
    let e : Fin L'.reverse.length ≃ Fin L'.length :=
      (Fin.castOrderIso L'.length_reverse).toEquiv.trans Fin.revPerm
    let c' : Fin L'.reverse.length → ℕ := fun r => n - c (e r)
    refine ⟨c', ?_, ?_, ?_⟩
    · intro i j hij
      have he : e j < e i := by
        dsimp [e]
        exact Fin.rev_lt_rev.mpr hij
      have hlt : c (e j) < c (e i) := hc he
      have hub : c (e i) ≤ n := hle (e i)
      dsimp [c']
      omega
    · intro r; dsimp [c']; omega
    · have hget : ∀ r : Fin L'.reverse.length, L'.reverse[r.val] = L'[(e r).val] := by
        intro r
        rw [List.getElem_reverse]
        congr 1
        have hr : r.val < L'.length := by
          have h1 : r.val < L'.reverse.length := r.isLt
          have h2 : L'.reverse.length = L'.length := L'.length_reverse
          omega
        change L'.length - 1 - r.val = L'.length - (r.val + 1)
        omega
      simp_rw [hget]
      have hreindex :
          (∑ r : Fin L'.reverse.length, L'[(e r).val] * c' r) =
            ∑ i : Fin L'.length, L'[i.val]'i.isLt * (n - c i) :=
        Equiv.sum_comp e (fun i : Fin L'.length => L'[i.val]'i.isLt * (n - c i))
      rw [hreindex]
      have hadd :
          (∑ i : Fin L'.length, L'[i.val]'i.isLt * (n - c i)) + (∑ i : Fin L'.length, L'[i.val]'i.isLt * c i) =
            m * n := by
        rw [← Finset.sum_add_distrib]
        have hp : ∀ i : Fin L'.length, L'[i.val]'i.isLt * (n - c i) + L'[i.val]'i.isLt * c i = L'[i.val]'i.isLt * n := by
          intro i
          have hi := hle i
          rw [← Nat.mul_add, Nat.sub_add_cancel hi]
        rw [Finset.sum_congr rfl (fun i _ => hp i), ← Finset.sum_mul, sum_fin_getElem_eq_list_sum,
          hsum']
      have hsub : n * (m - k') = n * m - n * k' := Nat.mul_sub n m k'
      have hnk : n * k' ≤ n * m := Nat.mul_le_mul_left n hk'
      have hcomm : m * n = n * m := Nat.mul_comm m n
      omega
  constructor
  · exact fwd hk L hsum
  · intro hrev
    have hsum_rev : L.reverse.sum = m := by rw [List.sum_reverse]; exact hsum
    obtain ⟨c'', hc'', hle'', hsum''⟩ := fwd (Nat.sub_le m k) L.reverse hsum_rev hrev
    have hkk : m - (m - k) = k := by omega
    rw [hkk] at hsum''
    let castF : Fin L.length ≃o Fin L.reverse.reverse.length :=
      (Fin.castOrderIso (congrArg List.length (List.reverse_reverse L))).symm
    refine ⟨fun i => c'' (castF i), ?_, ?_, ?_⟩
    · intro i j hij
      exact hc'' (castF.lt_iff_lt.mpr hij)
    · intro i; exact hle'' (castF i)
    · rw [← hsum'']
      have hbij :
          (∑ i : Fin L.length, L[i.val]'i.isLt * c'' (castF i)) =
            ∑ i : Fin L.length, L.reverse.reverse[(castF.toEquiv i).val] * c'' (castF.toEquiv i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hget : L.reverse.reverse[(castF.toEquiv i).val] = L[i.val]'i.isLt := by
          simp
        rw [hget]
        rfl
      rw [hbij]
      exact Equiv.sum_comp castF.toEquiv (fun r => L.reverse.reverse[r.val] * c'' r)

/-- **Even Parity-Refutation Arithmetic Witness (`n₁ = 2` vs `n₂ = m * (m - 1)`):** for every
`m ≥ 3` and `1 ≤ k < m`, there exists a positive composition `L` of `m` that admits a score
witness at `n₂ = m * (m - 1)` (even `≥ 6`) and fails at `n₁ = 2`. -/
theorem parity_refutation_even_arith {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k) (hkm : k < m) :
    2 ≤ (2 : ℕ) ∧ 2 ≤ m * (m - 1) ∧ Even (2 : ℕ) ∧ Even (m * (m - 1)) ∧
      ∃ L : List ℕ,
        (∀ r : Fin L.length, 0 < L[r.val]'r.isLt) ∧
        L.sum = m ∧
        (∃ c : Fin L.length → ℕ,
          StrictMono c ∧ (∀ r, c r ≤ m * (m - 1)) ∧ (∑ r, L[r.val]'r.isLt * c r) = m * (m - 1) * k) ∧
        ¬ (∃ c : Fin L.length → ℕ,
          StrictMono c ∧ (∀ r, c r ≤ 2) ∧ (∑ r, L[r.val]'r.isLt * c r) = 2 * k) := by
  have hm_even : Even (m * (m - 1)) := Nat.even_mul_pred_self m
  have hm_ge2 : 2 ≤ m * (m - 1) := by
    have : 3 * 2 ≤ m * (m - 1) := Nat.mul_le_mul hm (by omega)
    omega
  refine ⟨le_rfl, hm_ge2, ⟨1, rfl⟩, hm_even, ?_⟩
  by_cases hm3 : m = 3
  · subst hm3
    refine ⟨[3], fun r => by match r with | ⟨0, _⟩ => simp, by decide, ?_, ?_⟩
    · refine ⟨fun _ => 2 * k, ?_, ?_, ?_⟩
      · intro i j hij
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact (lt_irrefl _ hij).elim
      · intro _; simp; omega
      · simp; omega
    · rintro ⟨c, _, _, hsum⟩
      have h0 : 3 * c 0 = 2 * k := by simpa using hsum
      omega
  · have hm4 : 4 ≤ m := by omega
    let L : List ℕ := List.replicate m 1
    have hlen : L.length = m := List.length_replicate
    have hget : ∀ r : Fin L.length, L[r.val]'r.isLt = 1 := fun r => List.getElem_replicate r.isLt
    refine ⟨L, fun r => by rw [hget r]; decide, by simp [L], ?_, ?_⟩
    · have hthresh : m * (m - 1) ≤ 2 * (m * (m - 1)) * min k (m - k) := by
        have h1 : 1 ≤ 2 * min k (m - k) := by omega
        calc
          m * (m - 1) = m * (m - 1) * 1 := (Nat.mul_one _).symm
          _ ≤ m * (m - 1) * (2 * min k (m - k)) := Nat.mul_le_mul_left _ h1
          _ = 2 * (m * (m - 1)) * min k (m - k) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (m * (m - 1)) 2, Nat.mul_assoc]
      obtain ⟨c, hc, hle, hsum_c⟩ :=
        (exists_strict_inc_sum_iff (n := m * (m - 1)) (Nat.le_of_lt hkm)).mpr hthresh
      let castF : Fin L.length ≃o Fin m := Fin.castOrderIso hlen
      refine ⟨fun r => c (castF r), ?_, ?_, ?_⟩
      · intro i j hij; exact hc (castF.lt_iff_lt.mpr hij)
      · intro r; exact hle (castF r)
      · simp_rw [hget, Nat.one_mul]
        rw [← hsum_c]
        exact Equiv.sum_comp castF.toEquiv c
    · rintro ⟨c, hc, hle, _⟩
      have h3lt : 3 < L.length := by omega
      have hge3 : 3 ≤ c ⟨3, h3lt⟩ := strictMono_fin_ge_val hc ⟨3, h3lt⟩
      have hle2 : c ⟨3, h3lt⟩ ≤ 2 := hle ⟨3, h3lt⟩
      omega

/-- Helper witness for the half-range `2 * k ≤ m` of the odd parity-refutation theorem: the
composition `L = List.replicate (m - 2) 1 ++ [2]` succeeds at `n₂ = m * (m - 1) + 1` and fails at
`n₁ = 3`. -/
theorem odd_half_witness_arith {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k) (h2k : 2 * k ≤ m) :
    let L : List ℕ := List.replicate (m - 2) 1 ++ [2]
    let n₂ : ℕ := m * (m - 1) + 1
    (∀ r : Fin L.length, 0 < L[r.val]'r.isLt) ∧
      L.sum = m ∧
      (∃ c : Fin L.length → ℕ,
        StrictMono c ∧ (∀ r, c r ≤ n₂) ∧ (∑ r, L[r.val]'r.isLt * c r) = n₂ * k) ∧
      ¬ (∃ c : Fin L.length → ℕ,
        StrictMono c ∧ (∀ r, c r ≤ 3) ∧ (∑ r, L[r.val]'r.isLt * c r) = 3 * k) := by
  intro L n₂
  have hlen : L.length = m - 1 := by simp [L]; omega
  have hget : ∀ r : Fin L.length, L[r.val]'r.isLt = if r.val < m - 2 then 1 else 2 := by
    intro r
    have hr_lt : r.val < m - 1 := by rw [← hlen]; exact r.isLt
    by_cases hlt : r.val < m - 2
    · have hlt' : r.val < (List.replicate (m - 2) 1).length := by
        rw [List.length_replicate]; exact hlt
      have h1 : L[r.val]'r.isLt = (List.replicate (m - 2) 1)[r.val] :=
        List.getElem_append_left hlt'
      rw [h1, List.getElem_replicate]
      split_ifs
      rfl
    · have hrep_len : (List.replicate (m - 2) 1).length = m - 2 := List.length_replicate
      have hge' : (List.replicate (m - 2) 1).length ≤ r.val := by omega
      have hvalid : r.val - (List.replicate (m - 2) 1).length < ([2] : List ℕ).length := by
        simp [hrep_len]; omega
      have h2 : L[r.val]'r.isLt = ([2] : List ℕ)[r.val - (List.replicate (m - 2) 1).length]'hvalid :=
        List.getElem_append_right hge'
      have hidx : r.val - (List.replicate (m - 2) 1).length = 0 := by omega
      rw [h2]
      simp only [hidx, List.getElem_cons_zero]
      split_ifs
      rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r; rw [hget r]; split_ifs <;> decide
  · simp [L]; omega
  · let s : ℕ := (m - 1) * (k - 1)
    let B : ℕ := (m - 2) * (m - 3) / 2
    have hB2 : 2 * B = (m - 2) * (m - 3) := by
      obtain ⟨t, ht⟩ := Nat.even_mul_pred_self (m - 2)
      have hm23 : m - 2 - 1 = m - 3 := by omega
      rw [hm23] at ht
      dsimp [B]
      omega
    have hlo_ineq : m * s + B + 2 * m ≤ n₂ * k + 1 := by
      have hms : m * s = m * (m - 1) * (k - 1) := by dsimp [s]; rw [Nat.mul_assoc]
      have hn2k : n₂ * k = m * (m - 1) * (k - 1) + m * (m - 1) + k := by
        have hk1 : k = (k - 1) + 1 := by omega
        dsimp [n₂]
        conv_lhs => rw [hk1]
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        omega
      have hquad : (m - 2) * (m - 3) + 4 * m ≤ 2 * (m * (m - 1) + k) + 2 := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        have hm2 : 3 + d - 2 = d + 1 := by omega
        have hm3 : 3 + d - 3 = d := by omega
        have hm1 : 3 + d - 1 = d + 2 := by omega
        rw [hm2, hm3, hm1]
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
        omega
      omega
    have hhi_ineq : n₂ * k ≤ 2 * n₂ + (m - 2) * s + B := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · dsimp [s]; simp; omega
      · let j : ℕ := k - 1
        have hk_eq : k = j + 1 := by dsimp [j]; omega
        have hn2k : n₂ * k = m * (m - 1) * j + m * (m - 1) + j + 1 := by
          dsimp [n₂]
          rw [hk_eq]
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
          omega
        have hsplit_ms : (m - 2) * s + 2 * ((m - 1) * j) = m * (m - 1) * j := by
          dsimp [s, j]
          calc
            (m - 2) * ((m - 1) * (k - 1)) + 2 * ((m - 1) * (k - 1)) =
                ((m - 2) + 2) * ((m - 1) * (k - 1)) := (Nat.add_mul _ _ _).symm
            _ = m * ((m - 1) * (k - 1)) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ m)]
            _ = m * (m - 1) * (k - 1) := (Nat.mul_assoc _ _ _).symm
        have h2mj_le : 2 * ((m - 1) * j) + 2 * (m - 1) ≤ m * (m - 1) := by
          have h2j_le : 2 * j ≤ m - 2 := by dsimp [j]; omega
          have hmul : (m - 1) * (2 * j) ≤ (m - 1) * (m - 2) := Nat.mul_le_mul_left (m - 1) h2j_le
          have hcomm1 : 2 * ((m - 1) * j) = (m - 1) * (2 * j) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 (m - 1), Nat.mul_assoc]
          have hadd_m : (m - 1) * (m - 2) + 2 * (m - 1) = m * (m - 1) := by
            calc
              (m - 1) * (m - 2) + 2 * (m - 1) = (m - 1) * (m - 2) + (m - 1) * 2 := by
                rw [Nat.mul_comm 2 (m - 1)]
              _ = (m - 1) * ((m - 2) + 2) := (Nat.mul_add _ _ _).symm
              _ = (m - 1) * m := by rw [Nat.sub_add_cancel (by omega : 2 ≤ m)]
              _ = m * (m - 1) := Nat.mul_comm _ _
          omega
        have hj_le : j + 1 ≤ 2 * (m - 1) + 2 := by omega
        dsimp [n₂] at hn2k ⊢
        omega
    let S0 : ℕ := (m - 2) * s + B
    have hS0_le : S0 + 1 ≤ n₂ * k := by
      have hms : (m - 2) * s ≤ m * s := Nat.mul_le_mul_right s (by omega)
      omega
    let δ : ℕ := (n₂ * k - S0) % 2
    have hδ_le : δ ≤ 1 := by dsimp [δ]; omega
    let topVal : ℕ := (n₂ * k - (S0 + δ)) / 2
    have heven_rem : 2 * topVal = n₂ * k - (S0 + δ) := by
      dsimp [topVal, δ]
      omega
    let cF : Fin (m - 1) → ℕ := fun i =>
      if i.val < m - 2 then
        s + i.val + (if i.val = m - 3 then δ else 0)
      else
        topVal
    have hcF_mono : StrictMono cF := by
      intro i j hij
      have hi_lt : i.val < m - 1 := i.isLt
      have hj_lt : j.val < m - 1 := j.isLt
      have hij_v : i.val < j.val := hij
      have htop_gt : s + (m - 3) + δ < topVal := by
        have h2s : 2 * s + (m - 2) * s = m * s := by
          calc
            2 * s + (m - 2) * s = (2 + (m - 2)) * s := (Nat.add_mul _ _ _).symm
            _ = m * s := by rw [Nat.add_sub_cancel' (by omega : 2 ≤ m)]
        dsimp [S0] at heven_rem
        omega
      dsimp [cF]
      split_ifs <;> omega
    have hcF_ub : ∀ i : Fin (m - 1), cF i ≤ n₂ := by
      intro i
      have htop_ub : topVal ≤ n₂ := by
        dsimp [S0] at heven_rem
        omega
      have hi_lt : i.val < m - 1 := i.isLt
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi_lt) with hlt_top | heq_top
      · have hlt : i < ⟨m - 2, by omega⟩ := hlt_top
        have hmono_le : cF i ≤ cF ⟨m - 2, by omega⟩ := Nat.le_of_lt (hcF_mono hlt)
        have hlast_eq : cF ⟨m - 2, by omega⟩ = topVal := by
          dsimp [cF]; split_ifs <;> omega
        omega
      · have heq : i = ⟨m - 2, by omega⟩ := Fin.ext heq_top
        rw [heq]
        dsimp [cF]; split_ifs <;> omega
    have hcF_sum :
        (∑ i : Fin (m - 1), (if i.val < m - 2 then 1 else 2) * cF i) = n₂ * k := by
      have hsplit_m1 : m - 1 = (m - 2) + 1 := by omega
      let e1 : Fin (m - 1) ≃ Fin ((m - 2) + 1) := (Fin.castOrderIso hsplit_m1).toEquiv
      rw [← Equiv.sum_comp e1.symm]
      rw [Fin.sum_univ_castSucc]
      have hlast :
          (if (e1.symm (Fin.last (m - 2))).val < m - 2 then 1 else 2) *
              cF (e1.symm (Fin.last (m - 2))) = 2 * topVal := by
        have hv : (e1.symm (Fin.last (m - 2))).val = m - 2 := rfl
        simp [hv, cF]
      have hinit :
          (∑ x : Fin (m - 2),
              (if (e1.symm x.castSucc).val < m - 2 then 1 else 2) * cF (e1.symm x.castSucc)) =
            S0 + δ := by
        have hterm : ∀ x : Fin (m - 2),
            (if (e1.symm x.castSucc).val < m - 2 then 1 else 2) * cF (e1.symm x.castSucc) =
              s + x.val + (if x.val = m - 3 then δ else 0) := by
          intro x
          have hv : (e1.symm x.castSucc).val = x.val := rfl
          simp [hv, x.isLt, cF]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
          sum_fin_val]
        have hδ_sum : (∑ x : Fin (m - 2), if x.val = m - 3 then δ else 0) = δ := by
          let x0 : Fin (m - 2) := ⟨m - 3, by omega⟩
          have heq_ite : ∀ x : Fin (m - 2),
              (if x.val = m - 3 then δ else 0) = if x = x0 then δ else 0 := by
            intro x
            by_cases hx : x = x0
            · subst hx; simp [x0]
            · have hne : x.val ≠ m - 3 := fun h => hx (Fin.ext h)
              simp [hx, hne]
          simp_rw [heq_ite]
          simp
        rw [hδ_sum]
        have hm23 : m - 2 - 1 = m - 3 := by omega
        rw [hm23]
      rw [hinit, hlast]
      omega
    let castL : Fin L.length ≃o Fin (m - 1) := Fin.castOrderIso hlen
    refine ⟨fun r => cF (castL r), ?_, ?_, ?_⟩
    · intro i j hij; exact hcF_mono (castL.lt_iff_lt.mpr hij)
    · intro r; exact hcF_ub (castL r)
    · simp_rw [hget]
      rw [← hcF_sum]
      exact Equiv.sum_comp castL.toEquiv (fun i => (if i.val < m - 2 then 1 else 2) * cF i)
  · rintro ⟨c, hc, hle, hsum_c⟩
    by_cases hm6 : 6 ≤ m
    · have h4lt : 4 < L.length := by omega
      have hge4 : 4 ≤ c ⟨4, h4lt⟩ := strictMono_fin_ge_val hc ⟨4, h4lt⟩
      have hle3 : c ⟨4, h4lt⟩ ≤ 3 := hle ⟨4, h4lt⟩
      omega
    · let eL : Fin (m - 1) ≃o Fin L.length := (Fin.castOrderIso hlen).symm
      let c' : Fin (m - 1) → ℕ := fun i => c (eL i)
      have hc'_mono : StrictMono c' := fun i j hij => hc (eL.lt_iff_lt.mpr hij)
      have hc'_ub : ∀ i : Fin (m - 1), c' i ≤ 3 := fun i => hle (eL i)
      have hc'_sum : (∑ i : Fin (m - 1), (if i.val < m - 2 then 1 else 2) * c' i) = 3 * k := by
        rw [← hsum_c]
        have hreindex :=
          Equiv.sum_comp eL.toEquiv (fun r : Fin L.length => L[r.val]'r.isLt * c r)
        rw [← hreindex]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hv : (eL.toEquiv i).val = i.val := rfl
        have hg := hget (eL.toEquiv i)
        rw [hg, hv]
        rfl
      rcases (by omega : m = 3 ∨ m = 4 ∨ m = 5) with rfl | rfl | rfl
      · have hk1 : k = 1 := by omega
        have h01 : c' 0 < c' 1 := hc'_mono (by decide : (0 : Fin 2) < 1)
        have hs3 : c' 0 + 2 * c' 1 = 3 * k := by
          simpa [Fin.sum_univ_two] using hc'_sum
        omega
      · have h01 : c' 0 < c' 1 := hc'_mono (by decide : (0 : Fin 3) < 1)
        have h12 : c' 1 < c' 2 := hc'_mono (by decide : (1 : Fin 3) < 2)
        have hu2 : c' 2 ≤ 3 := hc'_ub 2
        have hs4 : c' 0 + c' 1 + 2 * c' 2 = 3 * k := by
          simpa [Fin.sum_univ_three, Nat.add_assoc] using hc'_sum
        rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;>
          rcases (by omega : c' 2 = 0 ∨ c' 2 = 1 ∨ c' 2 = 2 ∨ c' 2 = 3) with h2 | h2 | h2 | h2 <;>
          omega
      · have h01 : c' 0 < c' 1 := hc'_mono (by decide : (0 : Fin 4) < 1)
        have h12 : c' 1 < c' 2 := hc'_mono (by decide : (1 : Fin 4) < 2)
        have h23 : c' 2 < c' 3 := hc'_mono (by decide : (2 : Fin 4) < 3)
        have hu3 : c' 3 ≤ 3 := hc'_ub 3
        have hs5 : c' 0 + c' 1 + c' 2 + 2 * c' 3 = 3 * k := by
          simpa [Fin.sum_univ_four, Nat.add_assoc] using hc'_sum
        omega

/-- **Odd Parity-Refutation Arithmetic Witness (`n₁ = 3` vs `n₂ = m * (m - 1) + 1`):** for every
`m ≥ 3` and `1 ≤ k < m`, there exists a positive composition `L` of `m` that admits a score
witness at `n₂ = m * (m - 1) + 1` (odd `≥ 7`) and fails at `n₁ = 3`. -/
theorem parity_refutation_odd_arith {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k) (hkm : k < m) :
    3 ≤ (3 : ℕ) ∧ 3 ≤ m * (m - 1) + 1 ∧ Odd (3 : ℕ) ∧ Odd (m * (m - 1) + 1) ∧
      ∃ L : List ℕ,
        (∀ r : Fin L.length, 0 < L[r.val]'r.isLt) ∧
        L.sum = m ∧
        (∃ c : Fin L.length → ℕ,
          StrictMono c ∧ (∀ r, c r ≤ m * (m - 1) + 1) ∧
            (∑ r, L[r.val]'r.isLt * c r) = (m * (m - 1) + 1) * k) ∧
        ¬ (∃ c : Fin L.length → ℕ,
          StrictMono c ∧ (∀ r, c r ≤ 3) ∧ (∑ r, L[r.val]'r.isLt * c r) = 3 * k) := by
  obtain ⟨t, ht⟩ := Nat.even_mul_pred_self m
  have hn2_odd : Odd (m * (m - 1) + 1) := ⟨t, by omega⟩
  have hn2_ge3 : 3 ≤ m * (m - 1) + 1 := by
    have : 3 * 2 ≤ m * (m - 1) := Nat.mul_le_mul hm (by omega)
    omega
  refine ⟨le_rfl, hn2_ge3, ⟨1, rfl⟩, hn2_odd, ?_⟩
  by_cases h2k : 2 * k ≤ m
  · obtain ⟨hpos, hsum, hok, hfail⟩ := odd_half_witness_arith hm hk h2k
    exact ⟨List.replicate (m - 2) 1 ++ [2], hpos, hsum, hok, hfail⟩
  · have hk'1 : 1 ≤ m - k := by omega
    have h2k' : 2 * (m - k) ≤ m := by omega
    obtain ⟨hpos, hsum, hok, hfail⟩ := odd_half_witness_arith hm hk'1 h2k'
    let L₀ : List ℕ := List.replicate (m - 2) 1 ++ [2]
    refine ⟨L₀.reverse, ?_, ?_, ?_, ?_⟩
    · intro r
      have hmem : L₀.reverse[r.val] ∈ L₀ :=
        List.mem_reverse.mp (List.getElem_mem r.isLt)
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      rw [← heq]
      exact hpos ⟨i, hi⟩
    · rw [List.sum_reverse]; exact hsum
    · have hkk : m - (m - k) = k := by omega
      have hrev := (arith_reverse_iff (n := m * (m - 1) + 1) (Nat.sub_le m k) L₀ hsum).mp hok
      rwa [hkk] at hrev
    · intro h3
      apply hfail
      have hkk : m - (m - k) = k := by omega
      exact (arith_reverse_iff (n := 3) (Nat.sub_le m k) L₀ hsum).mpr (by rwa [hkk])

/-! ## 4. Three-Valued Strict-Order & Centered-Score Universal Bounds -/

/-- Sum lower bound for any finite set of integers bounded below by `L`: distinctness forces
`2 * ∑_{x ∈ s} x ≥ 2 * |s| * L + |s| * (|s| - 1)`. -/
theorem finset_int_sum_ge_of_forall_ge (s : Finset ℤ) (L : ℤ) (hlo : ∀ x ∈ s, L ≤ x) :
    2 * (s.card : ℤ) * L + (s.card : ℤ) * ((s.card : ℤ) - 1) ≤ 2 * (∑ x ∈ s, x) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, s.card = k := ⟨s.card, rfl⟩
  induction k generalizing s L with
  | zero =>
    have hs : s = ∅ := Finset.card_eq_zero.mp hk
    subst hs; simp
  | succ k ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let x₀ : ℤ := s.min' hne
    have hx₀_mem : x₀ ∈ s := Finset.min'_mem s hne
    have hx₀_ge : L ≤ x₀ := hlo x₀ hx₀_mem
    let s' : Finset ℤ := s.erase x₀
    have hs'_card : s'.card = k := by
      rw [Finset.card_erase_of_mem hx₀_mem, hk]; simp
    have hs'_lo : ∀ y ∈ s', L + 1 ≤ y := by
      intro y hy
      have hy_mem : y ∈ s := Finset.mem_of_mem_erase hy
      have hy_ne : y ≠ x₀ := Finset.ne_of_mem_erase hy
      have hx₀_le : x₀ ≤ y := Finset.min'_le s y hy_mem
      omega
    have hih := ih s' (L + 1) hs'_lo hs'_card
    rw [hs'_card] at hih
    have hsum : (∑ x ∈ s, x) = x₀ + ∑ y ∈ s', y := by
      rw [← Finset.add_sum_erase s (fun x => x) hx₀_mem]
    rw [hk, hsum, Nat.cast_add, Nat.cast_one]
    simp only [mul_add, add_mul, mul_one, one_mul, mul_sub] at hih ⊢
    omega

theorem finset_int_sum_le_of_forall_le (s : Finset ℤ) (U : ℤ) (hhi : ∀ x ∈ s, x ≤ U) :
    2 * (∑ x ∈ s, x) + (s.card : ℤ) * ((s.card : ℤ) - 1) ≤ 2 * (s.card : ℤ) * U := by
  let s_neg : Finset ℤ := s.image (fun x => -x)
  have hinj : Function.Injective (fun x : ℤ => -x) := neg_injective
  have hcard : s_neg.card = s.card := Finset.card_image_of_injective s hinj
  have hsum : (∑ y ∈ s_neg, y) = -(∑ x ∈ s, x) := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.sum_neg_distrib]
  have hlo : ∀ y ∈ s_neg, -U ≤ y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have := hhi x hx
    omega
  have h := finset_int_sum_ge_of_forall_ge s_neg (-U) hlo
  rw [hcard, hsum, mul_neg] at h
  omega

/-- **Three-Valued Strict-Order Arithmetic Biconditional (`Int.toNat` form):** there exists a
strictly increasing zero-sum vector `d : Fin m → ℤ` with `∑ i, Int.toNat (d i) ≤ n` iff
`(m / 2) * (m / 2 + 1) / 2 ≤ n`. -/
theorem exists_strictMono_int_sum_zero_toNat_le_iff {m n : ℕ} :
    (∃ d : Fin m → ℤ, StrictMono d ∧ (∑ i, d i = 0) ∧ (∑ i, Int.toNat (d i) ≤ n)) ↔
      (m / 2) * (m / 2 + 1) / 2 ≤ n := by
  constructor
  · rintro ⟨d, hd, hzero, hpos_le⟩
    let s : Finset ℤ := Finset.univ.image d
    have hs_card : s.card = m := by
      rw [Finset.card_image_of_injective _ hd.injective, Finset.card_fin]
    have hs_sum : (∑ x ∈ s, x) = 0 := by
      rw [Finset.sum_image (fun _ _ _ _ h => hd.injective h), hzero]
    let s_pos : Finset ℤ := s.filter (fun x => 0 < x)
    let s_np : Finset ℤ := s.filter (fun x => x ≤ 0)
    have hunion : s_pos ∪ s_np = s := by
      ext x
      simp only [s_pos, s_np, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases lt_or_ge 0 x with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    have hdisj : Disjoint s_pos s_np := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [s_pos, s_np, Finset.mem_filter] at hx1 hx2
      omega
    have hcards : s_pos.card + s_np.card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hs_card]
    have hsums : (∑ x ∈ s_pos, x) + (∑ x ∈ s_np, x) = 0 := by
      rw [← Finset.sum_union hdisj, hunion, hs_sum]
    let Pnat : ℕ := ∑ i : Fin m, Int.toNat (d i)
    have hpos_eq : (∑ x ∈ s_pos, x) = (Pnat : ℤ) := by
      have h1 : (∑ x ∈ s_pos, x) = ∑ x ∈ s, max x 0 := by
        rw [← hunion, Finset.sum_union hdisj]
        have hp : ∀ x ∈ s_pos, max x 0 = x := by
          intro x hx; simp only [s_pos, Finset.mem_filter] at hx; omega
        have hn : (∑ x ∈ s_np, max x 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx; simp only [s_np, Finset.mem_filter] at hx; omega
        rw [Finset.sum_congr rfl hp, hn, add_zero]
      dsimp [Pnat]
      rw [h1, Finset.sum_image (fun _ _ _ _ h => hd.injective h), Nat.cast_sum]
      refine Finset.sum_congr rfl (fun i _ => (coe_toNat_eq_max (d i)).symm)
    have hP_pos : s_pos.card * (s_pos.card + 1) ≤ 2 * Pnat := by
      have h := finset_int_sum_ge_of_forall_ge s_pos 1 (by
        intro x hx; simp only [s_pos, Finset.mem_filter] at hx; omega)
      rw [hpos_eq] at h
      have hcast : (((s_pos.card * (s_pos.card + 1)) : ℕ) : ℤ) =
          2 * (s_pos.card : ℤ) * 1 + (s_pos.card : ℤ) * ((s_pos.card : ℤ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        simp only [mul_add, mul_sub, mul_one]
        omega
      have hZ : (((s_pos.card * (s_pos.card + 1)) : ℕ) : ℤ) ≤ (((2 * Pnat) : ℕ) : ℤ) := by
        rw [hcast, Nat.cast_mul, Nat.cast_ofNat]
        omega
      omega
    have hP_np : s_np.card * (s_np.card - 1) ≤ 2 * Pnat := by
      have h := finset_int_sum_le_of_forall_le s_np 0 (by
        intro x hx; simp only [s_np, Finset.mem_filter] at hx; omega)
      have hsnp_eq : (∑ x ∈ s_np, x) = -(Pnat : ℤ) := by omega
      rw [hsnp_eq, mul_zero] at h
      rcases Nat.eq_zero_or_pos s_np.card with h0 | hpos_np
      · rw [h0]; simp
      · have hcast : (((s_np.card * (s_np.card - 1)) : ℕ) : ℤ) =
            (s_np.card : ℤ) * ((s_np.card : ℤ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub hpos_np, Nat.cast_one]
        have hZ : (((s_np.card * (s_np.card - 1)) : ℕ) : ℤ) ≤ (((2 * Pnat) : ℕ) : ℤ) := by
          rw [hcast, Nat.cast_mul, Nat.cast_ofNat]
          omega
        omega
    let q : ℕ := m / 2
    have h2P_ge : q * (q + 1) ≤ 2 * Pnat := by
      by_cases hcmp : q ≤ s_pos.card
      · exact le_trans (Nat.mul_le_mul hcmp (by omega)) hP_pos
      · have hnp_ge : q + 1 ≤ s_np.card := by omega
        have hmul : (q + 1) * q ≤ s_np.card * (s_np.card - 1) :=
          Nat.mul_le_mul hnp_ge (by omega)
        have hcomm : q * (q + 1) = (q + 1) * q := Nat.mul_comm q (q + 1)
        omega
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self q
    have hP_le_n : Pnat ≤ n := hpos_le
    change q * (q + 1) / 2 ≤ n
    omega
  · intro hbound
    let q : ℕ := m / 2
    have hbound_q : q * (q + 1) / 2 ≤ n := hbound
    by_cases heven : m % 2 = 0
    · have hm_eq : m = q + q := by omega
      let d : Fin m → ℤ := fun i =>
        if i.val < q then (i.val : ℤ) - (q : ℤ) else (i.val : ℤ) - (q : ℤ) + 1
      have hd_rev : ∀ i : Fin m, d i.rev = -d i := by
        intro i
        have hi : i.val < m := i.isLt
        simp only [d, Fin.val_rev]
        split_ifs <;> omega
      refine ⟨d, ?_, ?_, ?_⟩
      · intro i j hij
        have hij_v : i.val < j.val := hij
        dsimp [d]
        split_ifs <;> omega
      · have hsum_rev : (∑ i : Fin m, d i.rev) = ∑ i : Fin m, d i :=
          Equiv.sum_comp Fin.revPerm d
        simp_rw [hd_rev, Finset.sum_neg_distrib] at hsum_rev
        omega
      · have hpos_sum : (∑ i : Fin m, Int.toNat (d i)) = q * (q + 1) / 2 := by
          rw [Fin.sum_univ_eq_sum_range
            (fun x => Int.toNat (if x < q then (x : ℤ) - (q : ℤ) else (x : ℤ) - (q : ℤ) + 1))]
          rw [hm_eq, sum_range_add_nat
            (fun x => Int.toNat (if x < q then (x : ℤ) - (q : ℤ) else (x : ℤ) - (q : ℤ) + 1)) q q]
          have h0 :
              (∑ x ∈ Finset.range q,
                  Int.toNat (if x < q then (x : ℤ) - (q : ℤ) else (x : ℤ) - (q : ℤ) + 1)) = 0 := by
            apply Finset.sum_eq_zero
            intro x hx; simp only [Finset.mem_range] at hx; split_ifs; omega
          have h1 :
              (∑ x ∈ Finset.range q,
                  Int.toNat (if q + x < q then ((q + x : ℕ) : ℤ) - (q : ℤ)
                    else ((q + x : ℕ) : ℤ) - (q : ℤ) + 1)) =
                ∑ x ∈ Finset.range q, (x + 1) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            split_ifs <;> omega
          rw [h0, zero_add, h1]
          have h2 := two_mul_sum_range_succ q
          omega
        rw [hpos_sum]
        exact hbound_q
    · have hm_eq : m = (q + 1) + q := by omega
      let d : Fin m → ℤ := fun i => (i.val : ℤ) - (q : ℤ)
      have hd_rev : ∀ i : Fin m, d i.rev = -d i := by
        intro i
        have hi : i.val < m := i.isLt
        simp only [d, Fin.val_rev]
        omega
      refine ⟨d, ?_, ?_, ?_⟩
      · intro i j hij
        have hij_v : i.val < j.val := hij
        dsimp [d]; omega
      · have hsum_rev : (∑ i : Fin m, d i.rev) = ∑ i : Fin m, d i :=
          Equiv.sum_comp Fin.revPerm d
        simp_rw [hd_rev, Finset.sum_neg_distrib] at hsum_rev
        omega
      · have hpos_sum : (∑ i : Fin m, Int.toNat (d i)) = q * (q + 1) / 2 := by
          rw [Fin.sum_univ_eq_sum_range (fun x => Int.toNat ((x : ℤ) - (q : ℤ)))]
          rw [hm_eq, sum_range_add_nat (fun x => Int.toNat ((x : ℤ) - (q : ℤ))) (q + 1) q]
          have h0 : (∑ x ∈ Finset.range (q + 1), Int.toNat ((x : ℤ) - (q : ℤ))) = 0 := by
            apply Finset.sum_eq_zero
            intro x hx; simp only [Finset.mem_range] at hx; omega
          have h1 :
              (∑ x ∈ Finset.range q, Int.toNat (((q + 1 + x : ℕ) : ℤ) - (q : ℤ))) =
                ∑ x ∈ Finset.range q, (x + 1) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            omega
          rw [h0, zero_add, h1]
          have h2 := two_mul_sum_range_succ q
          omega
        rw [hpos_sum]
        exact hbound_q

/-- Matching `max (c i) 0` and `[-n, n]`-bounded phrasing directly aligned with
`Challenge.pluralityWithVeto_attainable_iff` and `Challenge.pluralityWithVeto_strictOrder_iff`. -/
theorem exists_strictMono_int_sum_zero_max_le_iff {m n : ℕ} :
    (∃ c : Fin m → ℤ,
      StrictMono c ∧
      (∀ i : Fin m, -(n : ℤ) ≤ c i ∧ c i ≤ (n : ℤ)) ∧
      (∑ i : Fin m, c i) = 0 ∧
      (∑ i : Fin m, max (c i) 0) ≤ (n : ℤ)) ↔
      (m / 2) * (m / 2 + 1) / 2 ≤ n := by
  rw [← exists_strictMono_int_sum_zero_toNat_le_iff]
  constructor
  · rintro ⟨c, hc, _, hzero, hmax⟩
    refine ⟨c, hc, hzero, ?_⟩
    have heq : ((∑ i : Fin m, Int.toNat (c i) : ℕ) : ℤ) = ∑ i : Fin m, max (c i) 0 := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl (fun i _ => coe_toNat_eq_max (c i))
    have hZ : ((∑ i : Fin m, Int.toNat (c i) : ℕ) : ℤ) ≤ (n : ℤ) := heq.le.trans hmax
    omega
  · rintro ⟨d, hd, hzero, htoNat⟩
    have hmax : (∑ i : Fin m, max (d i) 0) ≤ (n : ℤ) := by
      have heq : (∑ i : Fin m, max (d i) 0) = ((∑ i : Fin m, Int.toNat (d i) : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl (fun i _ => (coe_toNat_eq_max (d i)).symm)
      rw [heq]
      omega
    refine ⟨d, hd, ?_, hzero, hmax⟩
    intro i
    have hi_hi : d i ≤ (n : ℤ) := by
      have h1 : d i ≤ max (d i) 0 := le_max_left _ _
      have h2 : max (d i) 0 ≤ ∑ j : Fin m, max (d j) 0 :=
        Finset.single_le_sum (fun j _ => le_max_right (d j) 0) (Finset.mem_univ i)
      omega
    have hi_lo : -(n : ℤ) ≤ d i := by
      have hneg_eq : (∑ j : Fin m, max (-d j) 0) = ∑ j : Fin m, max (d j) 0 := by
        have hdecomp : ∀ j : Fin m, max (d j) 0 - max (-d j) 0 = d j := fun j => by omega
        have hsum_sub : (∑ j : Fin m, (max (d j) 0 - max (-d j) 0)) = 0 := by
          simp_rw [hdecomp]; exact hzero
        rw [Finset.sum_sub_distrib] at hsum_sub
        omega
      have h1 : -d i ≤ max (-d i) 0 := le_max_left _ _
      have h2 : max (-d i) 0 ≤ ∑ j : Fin m, max (-d j) 0 :=
        Finset.single_le_sum (fun j _ => le_max_right (-d j) 0) (Finset.mem_univ i)
      omega
    exact ⟨hi_lo, hi_hi⟩

/-- Centered zero-sum level scores `d_r = prefixSum L r - suffixSum L r` for any composition `L`. -/
def centeredLevelScore (L : List ℕ) (r : Fin L.length) : ℤ :=
  (prefixSum L r : ℤ) - (suffixSum L r : ℤ)

theorem centeredLevelScore_strictMono (L : List ℕ) (hpos : ∀ r : Fin L.length, 0 < L[r.val]'r.isLt) :
    StrictMono (centeredLevelScore L) := by
  intro i j hij
  have hp := prefixSum_step_le L hij
  have hs := suffixSum_step_le L hij
  have hpi := hpos i
  have hpj := hpos j
  unfold centeredLevelScore
  omega

theorem centeredLevelScore_weighted_sum_zero (L : List ℕ) :
    (∑ r : Fin L.length, (L[r.val]'r.isLt : ℤ) * centeredLevelScore L r) = 0 := by
  unfold centeredLevelScore
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h : (∑ r : Fin L.length, (L[r.val]'r.isLt : ℤ) * (prefixSum L r : ℤ)) =
      ∑ r : Fin L.length, (L[r.val]'r.isLt : ℤ) * (suffixSum L r : ℤ) := by
    have hnat := congrArg (Nat.cast (R := ℤ)) (sum_mul_prefixSum_eq_sum_mul_suffixSum L)
    simpa only [Nat.cast_sum, Nat.cast_mul] using hnat
  omega

theorem shifted_centered_pos_sum_four_mul_le (A : ℕ) (L : List ℕ) :
    4 * (∑ r : Fin L.length, L[r.val]'r.isLt * Int.toNat ((A + prefixSum L r : ℤ) - (suffixSum L r : ℤ))) ≤
      (A + L.sum) ^ 2 := by
  induction L generalizing A with
  | nil => simp
  | cons a tl ih =>
    by_cases hcmp : A ≤ tl.sum
    · erw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, prefixSum_cons_zero, suffixSum_cons_zero,
        Fin.val_succ, List.getElem_cons_succ, prefixSum_cons_succ, suffixSum_cons_succ,
        List.sum_cons]
      have h0 : Int.toNat ((A + (0 : ℕ) : ℤ) - (tl.sum : ℤ)) = 0 := by omega
      rw [h0, Nat.mul_zero, Nat.zero_add]
      have htail_eq :
          (∑ i : Fin tl.length,
              tl[i.val]'i.isLt * Int.toNat ((A : ℤ) + ((a + prefixSum tl i : ℕ) : ℤ) - (suffixSum tl i : ℤ))) =
            ∑ i : Fin tl.length,
              tl[i.val]'i.isLt * Int.toNat (((A + a : ℕ) : ℤ) + (prefixSum tl i : ℤ) - (suffixSum tl i : ℤ)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        congr 2
        omega
      rw [htail_eq]
      have hih := ih (A + a)
      have hsum_eq : A + a + tl.sum = A + (a + tl.sum) := Nat.add_assoc A a tl.sum
      rw [hsum_eq] at hih
      exact hih
    · have hall_nonneg : ∀ r : Fin (a :: tl).length,
          0 ≤ ((A : ℤ) + (prefixSum (a :: tl) r : ℤ) - (suffixSum (a :: tl) r : ℤ)) := by
        intro r
        refine Fin.cases ?_ ?_ r
        · simp only [prefixSum_cons_zero, suffixSum_cons_zero]; omega
        · intro j
          simp only [prefixSum_cons_succ, suffixSum_cons_succ, Nat.cast_add]
          have hj := prefixSum_add_get_add_suffixSum tl j
          omega
      have hZ :
          ((∑ r : Fin (a :: tl).length,
              (a :: tl)[r.val] *
                Int.toNat ((A : ℤ) + (prefixSum (a :: tl) r : ℤ) - (suffixSum (a :: tl) r : ℤ)) : ℕ) : ℤ) =
            (((a + tl.sum) * A : ℕ) : ℤ) := by
        rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_add]
        have hterm : ∀ r : Fin (a :: tl).length,
            (((a :: tl)[r.val] *
                Int.toNat ((A : ℤ) + (prefixSum (a :: tl) r : ℤ) - (suffixSum (a :: tl) r : ℤ)) : ℕ) : ℤ) =
              ((a :: tl)[r.val] : ℤ) * (A : ℤ) +
                (((a :: tl)[r.val] : ℤ) * (prefixSum (a :: tl) r : ℤ) -
                  ((a :: tl)[r.val] : ℤ) * (suffixSum (a :: tl) r : ℤ)) := by
          intro r
          rw [Nat.cast_mul, Int.toNat_of_nonneg (hall_nonneg r), mul_sub, mul_add,
            add_sub_assoc]
        rw [Finset.sum_congr rfl (fun r _ => hterm r)]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
        have hls : (∑ r : Fin (a :: tl).length, ((a :: tl)[r.val] : ℤ)) = (a : ℤ) + (tl.sum : ℤ) := by
          rw [← Nat.cast_sum, sum_fin_getElem_eq_list_sum, List.sum_cons, Nat.cast_add]
        have hanti :
            (∑ r : Fin (a :: tl).length, ((a :: tl)[r.val] : ℤ) * (prefixSum (a :: tl) r : ℤ)) =
              ∑ r : Fin (a :: tl).length, ((a :: tl)[r.val] : ℤ) * (suffixSum (a :: tl) r : ℤ) := by
          have hnat := congrArg (Nat.cast (R := ℤ)) (sum_mul_prefixSum_eq_sum_mul_suffixSum (a :: tl))
          simpa only [Nat.cast_sum, Nat.cast_mul] using hnat
        rw [hls, hanti, sub_self, add_zero]
      have hnat := Nat.cast_injective hZ
      simp only [List.sum_cons]
      rw [hnat, Nat.mul_comm (a + tl.sum) A]
      exact four_mul_le_add_sq A (a + tl.sum)

/-- **Centered-Score Universal Upper Bound:** for every composition `L` with sum `m`,
`∑_r L[r] * Int.toNat (centeredLevelScore L r) ≤ m ^ 2 / 4`. -/
theorem centeredLevelScore_pos_weighted_sum_le {m : ℕ} (L : List ℕ) (hsum : L.sum = m) :
    (∑ r : Fin L.length, L[r.val]'r.isLt * Int.toNat (centeredLevelScore L r)) ≤ m ^ 2 / 4 := by
  have h4 := shifted_centered_pos_sum_four_mul_le 0 L
  simp only [Nat.cast_zero, zero_add, hsum] at h4
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by rw [Nat.mul_comm]; exact h4)

/-- **Odd `m = 2 * q + 1` Two-Level Lower Bound:** for `q ≥ 1`, any zero-sum strictly increasing
score witness on `L = [q, q + 1]` forces `q * (q + 1) ≤ n` (`= m ^ 2 / 4`). -/
theorem odd_twoLevel_centered_lower_bound {q n : ℕ} (hq : 1 ≤ q) {d : Fin 2 → ℤ}
    (hmono : StrictMono d)
    (hzero : (q : ℤ) * d 0 + (q + 1 : ℤ) * d 1 = 0)
    (hle : q * Int.toNat (d 0) + (q + 1) * Int.toNat (d 1) ≤ n) :
    q * (q + 1) ≤ n := by
  have hlt : d 0 < d 1 := hmono (by decide : (0 : Fin 2) < 1)
  have hd1_pos : 1 ≤ d 1 := by
    by_contra hnp
    have hd1_le : d 1 ≤ 0 := by omega
    have hd0_le : d 0 ≤ -1 := by omega
    have h1 : (q : ℤ) * d 0 ≤ (q : ℤ) * (-1) :=
      Int.mul_le_mul_of_nonneg_left hd0_le (by omega)
    have h2 : ((q : ℤ) + 1) * d 1 ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hd1_le
    rw [mul_neg, mul_one] at h1
    omega
  have hdiv_eq : d 1 = (q : ℤ) * (-(d 0 + d 1)) := by
    have hexp : (q : ℤ) * d 0 + ((q : ℤ) + 1) * d 1 = (q : ℤ) * (d 0 + d 1) + d 1 := by
      rw [add_mul, one_mul, mul_add]
      omega
    have hmul_neg : (q : ℤ) * (-(d 0 + d 1)) = -((q : ℤ) * (d 0 + d 1)) := mul_neg _ _
    omega
  have hfactor_pos : 1 ≤ -(d 0 + d 1) := by
    by_contra hnp
    have hle0 : -(d 0 + d 1) ≤ 0 := by omega
    have hprod_le0 : (q : ℤ) * (-(d 0 + d 1)) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle0
    omega
  have hd1_ge_q : (q : ℤ) ≤ d 1 := by
    have hmul : (q : ℤ) * 1 ≤ (q : ℤ) * (-(d 0 + d 1)) :=
      Int.mul_le_mul_of_nonneg_left hfactor_pos (by omega)
    rw [mul_one] at hmul
    omega
  have htoNat_ge : q ≤ Int.toNat (d 1) := by omega
  have hmul : (q + 1) * q ≤ (q + 1) * Int.toNat (d 1) := Nat.mul_le_mul_left (q + 1) htoNat_ge
  have hcomm : q * (q + 1) = (q + 1) * q := Nat.mul_comm q (q + 1)
  omega

/-! ## 5. General Integer-Span & Bounded-Support Positional Strict-Order Lower Bounds -/

/-- **General `[a, b]`-Bounded Integer Positional Strict-Order Lower Bounds:** for `m ≥ 2` and
`w : Fin m → ℤ` bounded in `[a, b]`, if the total profile scores are injective (`m` distinct
scores), then both `m * (m - 1) ≤ 2 * n * min (∑ (w - a)) (∑ (b - w))` and `m - 1 ≤ n * (b - a)`. -/
theorem positional_injective_int_lower_bound {n m : ℕ} {w : Fin m → ℤ} {a b : ℤ}
    (hm : 2 ≤ m) (hlo : ∀ pos : Fin m, a ≤ w pos) (hhi : ∀ pos : Fin m, w pos ≤ b)
    (P : Fin n → Equiv.Perm (Fin m))
    (hinj : Function.Injective (fun x : Fin m => ∑ v : Fin n, w (P v x))) :
    (m * (m - 1) : ℤ) ≤
        2 * (n : ℤ) * min (∑ pos : Fin m, (w pos - a)) (∑ pos : Fin m, (b - w pos)) ∧
      (m - 1 : ℤ) ≤ (n : ℤ) * (b - a) := by
  let score : Fin m → ℤ := fun x => ∑ v : Fin n, w (P v x)
  let s : Finset ℤ := Finset.univ.image score
  have hs_card : s.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hs_sum : (∑ y ∈ s, y) = (n : ℤ) * (∑ pos : Fin m, w pos) := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    rw [Finset.sum_comm]
    have hballot : ∀ v : Fin n, (∑ x : Fin m, w (P v x)) = ∑ pos : Fin m, w pos := fun v =>
      Equiv.sum_comp (P v) w
    simp [hballot]
  have hs_lo : ∀ y ∈ s, (n : ℤ) * a ≤ y := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hlo (P v x))
    simpa [score] using h
  have hs_hi : ∀ y ∈ s, y ≤ (n : ℤ) * b := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hhi (P v x))
    simpa [score] using h
  let W : ℤ := ∑ pos : Fin m, w pos
  have hs_sum' : (∑ y ∈ s, y) = (n : ℤ) * W := hs_sum
  have h1 := finset_int_sum_ge_of_forall_ge s ((n : ℤ) * a) hs_lo
  have h2 := finset_int_sum_le_of_forall_le s ((n : ℤ) * b) hs_hi
  rw [hs_card, hs_sum'] at h1 h2
  have hsum_lo_eq :
      2 * (n : ℤ) * (∑ pos : Fin m, (w pos - a)) =
        2 * ((n : ℤ) * W) - 2 * (m : ℤ) * ((n : ℤ) * a) := by
    have hsub : (∑ pos : Fin m, (w pos - a)) = W - (m : ℤ) * a := by
      dsimp [W]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hsub, mul_sub, mul_assoc 2 (n : ℤ) W]
    have hcomm : 2 * (n : ℤ) * ((m : ℤ) * a) = 2 * (m : ℤ) * ((n : ℤ) * a) := by
      calc
        2 * (n : ℤ) * ((m : ℤ) * a) = 2 * ((n : ℤ) * ((m : ℤ) * a)) := mul_assoc _ _ _
        _ = 2 * (((n : ℤ) * (m : ℤ)) * a) := by rw [mul_assoc (n : ℤ) (m : ℤ) a]
        _ = 2 * (((m : ℤ) * (n : ℤ)) * a) := by rw [mul_comm (n : ℤ) (m : ℤ)]
        _ = 2 * ((m : ℤ) * ((n : ℤ) * a)) := by rw [mul_assoc (m : ℤ) (n : ℤ) a]
        _ = 2 * (m : ℤ) * ((n : ℤ) * a) := (mul_assoc _ _ _).symm
    rw [hcomm]
  have hsum_hi_eq :
      2 * (n : ℤ) * (∑ pos : Fin m, (b - w pos)) =
        2 * (m : ℤ) * ((n : ℤ) * b) - 2 * ((n : ℤ) * W) := by
    have hsub : (∑ pos : Fin m, (b - w pos)) = (m : ℤ) * b - W := by
      dsimp [W]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hsub, mul_sub, mul_assoc 2 (n : ℤ) W]
    have hcomm : 2 * (n : ℤ) * ((m : ℤ) * b) = 2 * (m : ℤ) * ((n : ℤ) * b) := by
      calc
        2 * (n : ℤ) * ((m : ℤ) * b) = 2 * ((n : ℤ) * ((m : ℤ) * b)) := mul_assoc _ _ _
        _ = 2 * (((n : ℤ) * (m : ℤ)) * b) := by rw [mul_assoc (n : ℤ) (m : ℤ) b]
        _ = 2 * (((m : ℤ) * (n : ℤ)) * b) := by rw [mul_comm (n : ℤ) (m : ℤ)]
        _ = 2 * ((m : ℤ) * ((n : ℤ) * b)) := by rw [mul_assoc (m : ℤ) (n : ℤ) b]
        _ = 2 * (m : ℤ) * ((n : ℤ) * b) := (mul_assoc _ _ _).symm
    rw [hcomm]
  have hb1 : (m * (m - 1) : ℤ) ≤ 2 * (n : ℤ) * (∑ pos : Fin m, (w pos - a)) := by
    rw [hsum_lo_eq]; omega
  have hb2 : (m * (m - 1) : ℤ) ≤ 2 * (n : ℤ) * (∑ pos : Fin m, (b - w pos)) := by
    rw [hsum_hi_eq]; omega
  have hmin_bound :
      (m * (m - 1) : ℤ) ≤
        2 * (n : ℤ) * min (∑ pos : Fin m, (w pos - a)) (∑ pos : Fin m, (b - w pos)) := by
    rcases le_total (∑ pos : Fin m, (w pos - a)) (∑ pos : Fin m, (b - w pos)) with hle_m | hle_m
    · rw [min_eq_left hle_m]; exact hb1
    · rw [min_eq_right hle_m]; exact hb2
  have hspan_bound : (m - 1 : ℤ) ≤ (n : ℤ) * (b - a) := by
    have hdiff_2m :
        2 * (m : ℤ) * ((n : ℤ) * b) - 2 * (m : ℤ) * ((n : ℤ) * a) =
          (2 * (m : ℤ)) * ((n : ℤ) * (b - a)) := by
      rw [← mul_sub, ← mul_sub]
    have hmul_2m : (2 * (m : ℤ)) * ((m : ℤ) - 1) ≤ (2 * (m : ℤ)) * ((n : ℤ) * (b - a)) := by
      have h2m_assoc : (2 * (m : ℤ)) * ((m : ℤ) - 1) = 2 * ((m : ℤ) * ((m : ℤ) - 1)) :=
        mul_assoc _ _ _
      omega
    by_contra hlt
    have hge : (n : ℤ) * (b - a) + 1 ≤ (m : ℤ) - 1 := by omega
    have hmul_gt : (2 * (m : ℤ)) * ((n : ℤ) * (b - a) + 1) ≤ (2 * (m : ℤ)) * ((m : ℤ) - 1) :=
      Int.mul_le_mul_of_nonneg_left hge (by omega)
    rw [mul_add, mul_one] at hmul_gt
    omega
  exact ⟨hmin_bound, hspan_bound⟩

/-- **Monotone Integer-Span Positional Strict-Order Lower Bound:** specialization of
`positional_injective_int_lower_bound` to a monotone weight vector `w : Fin m → ℤ` (`m ≥ 2`),
with span `M = w (m - 1) - w 0` and shifted weight sum `sumW = ∑ i, (w i - w 0)`. -/
theorem positional_injective_monotone_span_le {n m : ℕ} {w : Fin m → ℤ}
    (hm : 2 ≤ m) (hw : Monotone w)
    (P : Fin n → Equiv.Perm (Fin m))
    (hinj : Function.Injective (fun x : Fin m => ∑ v : Fin n, w (P v x))) :
    let w₀ : ℤ := w ⟨0, by omega⟩
    let M : ℤ := w ⟨m - 1, by omega⟩ - w₀
    let sumW : ℤ := ∑ pos : Fin m, (w pos - w₀)
    (m * (m - 1) : ℤ) ≤ 2 * (n : ℤ) * min sumW ((m : ℤ) * M - sumW) ∧
      (m - 1 : ℤ) ≤ (n : ℤ) * M := by
  intro w₀ M sumW
  have hlo : ∀ pos : Fin m, w₀ ≤ w pos := fun pos => hw (Nat.zero_le pos.val)
  have hhi : ∀ pos : Fin m, w pos ≤ w ⟨m - 1, by omega⟩ := fun pos =>
    hw (show pos ≤ ⟨m - 1, by omega⟩ from Nat.le_sub_one_of_lt pos.isLt)
  obtain ⟨hb1, hb2⟩ := positional_injective_int_lower_bound hm hlo hhi P hinj
  have hhi_sum : (∑ pos : Fin m, (w ⟨m - 1, by omega⟩ - w pos)) = (m : ℤ) * M - sumW := by
    dsimp [M, sumW]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub]
    omega
  rw [hhi_sum] at hb1
  exact ⟨hb1, hb2⟩

/-- **General Bounded-Support Positional Strict-Order Lower Bound:** over any `AddCommMonoid R`,
if `w : Fin m → R` equals `a` outside the top `k` ranks (`pos.val + k < m → w pos = a`) and
profile `P` induces `m` distinct total scores, then `m - 1 ≤ n * k`. -/
theorem positional_injective_support_lower_bound {R : Type*} [AddCommMonoid R]
    {n m k : ℕ} {w : Fin m → R} {a : R}
    (hsupp : ∀ pos : Fin m, pos.val + k < m → w pos = a)
    (P : Fin n → Equiv.Perm (Fin m))
    (hinj : Function.Injective (fun x : Fin m => ∑ v : Fin n, w (P v x))) :
    m - 1 ≤ n * k := by
  classical
  let active : Fin n → Finset (Fin m) := fun v =>
    Finset.univ.filter (fun x : Fin m => m ≤ (P v x).val + k)
  let S : Finset (Fin m) := Finset.univ.biUnion active
  have hcard_active : ∀ v : Fin n, (active v).card ≤ k := by
    intro v
    let topPos : Finset (Fin m) := Finset.univ.filter (fun pos : Fin m => m ≤ pos.val + k)
    have heq_card : (active v).card = topPos.card := by
      have hmap : active v = topPos.map (P v).symm.toEmbedding := by
        ext x
        simp only [active, topPos, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · intro hx; exact ⟨P v x, hx, by simp⟩
        · rintro ⟨pos, hpos, rfl⟩; simpa using hpos
      rw [hmap, Finset.card_map]
    rw [heq_card]
    have hsum_top : topPos.card = ∑ pos : Fin m, if m ≤ pos.val + k then (1 : ℕ) else 0 := by
      rw [← Finset.card_filter]
    rw [hsum_top]
    rcases le_or_gt k m with hkm | hmk
    · rw [sum_top_indicator_fin m k hkm]
    · calc
        (∑ pos : Fin m, if m ≤ pos.val + k then (1 : ℕ) else 0)
            ≤ ∑ _pos : Fin m, (1 : ℕ) := Finset.sum_le_sum (fun pos _ => by split_ifs <;> omega)
        _ = m := by simp
        _ ≤ k := Nat.le_of_lt hmk
  have hS_card : S.card ≤ n * k := by
    calc
      S.card ≤ ∑ v : Fin n, (active v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v : Fin n, k := Finset.sum_le_sum (fun v _ => hcard_active v)
      _ = n * k := by simp
  have hcompl_le1 : (Finset.univ \ S).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro x y hx hy
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_biUnion,
      active, Finset.mem_filter, not_exists, not_le] at hx hy
    apply hinj
    dsimp only
    have hx_sc : (∑ v : Fin n, w (P v x)) = ∑ _v : Fin n, a :=
      Finset.sum_congr rfl (fun v _ => hsupp (P v x) (hx v))
    have hy_sc : (∑ v : Fin n, w (P v y)) = ∑ _v : Fin n, a :=
      Finset.sum_congr rfl (fun v _ => hsupp (P v y) (hy v))
    rw [hx_sc, hy_sc]
  have htot : m ≤ S.card + (Finset.univ \ S).card := by
    have hunion : S ∪ (Finset.univ \ S) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
      exact Classical.em (x ∈ S)
    calc
      m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
      _ = (S ∪ (Finset.univ \ S)).card := by rw [hunion]
      _ ≤ S.card + (Finset.univ \ S).card := Finset.card_union_le S (Finset.univ \ S)
  omega

end ScoringRange.Arithmetic

/-! # Part 4: Weak-Order Pattern Partition Bridge -/

namespace ScoringRange.Bridge

/-! ## 1. Partition Sum Conservation & Contiguous `Fin m` Realization -/

/-- Total size of a `HasWeakOrderPattern` partition equals `m`. -/
theorem sum_eq_of_partition {m : ℕ} {L : List ℕ}
    {X : Fin L.length → Finset (Fin m)}
    (hdisj : ∀ i j : Fin L.length, i ≠ j → Disjoint (X i) (X j))
    (hcov : ∀ x : Fin m, ∃ i : Fin L.length, x ∈ X i)
    (hcard : ∀ i : Fin L.length, 0 < L[i.val]'i.isLt ∧ (X i).card = L[i.val]'i.isLt) :
    L.sum = m := by
  have hpw : ((Finset.univ : Finset (Fin L.length)) : Set (Fin L.length)).PairwiseDisjoint X :=
    fun i _ j _ hij => hdisj i j hij
  have hbiU : Finset.univ.biUnion X = (Finset.univ : Finset (Fin m)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hcov x
  have hm_card : (Finset.univ.biUnion X).card = m := by
    rw [hbiU, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_biUnion hpw] at hm_card
  have hcards : (∑ i : Fin L.length, (X i).card) = L.sum := by
    simp [fun i => (hcard i).2]
  omega

/-- Integer sum over `Fin m` decomposes across a `HasWeakOrderPattern` partition as
`∑_i L[i] * v i`. -/
theorem sum_int_over_partition {m : ℕ} {L : List ℕ}
    {X : Fin L.length → Finset (Fin m)}
    (hdisj : ∀ i j : Fin L.length, i ≠ j → Disjoint (X i) (X j))
    (hcov : ∀ x : Fin m, ∃ i : Fin L.length, x ∈ X i)
    (hcard : ∀ i : Fin L.length, 0 < L[i.val]'i.isLt ∧ (X i).card = L[i.val]'i.isLt)
    (g : Fin m → ℤ) (v : Fin L.length → ℤ)
    (hg : ∀ i : Fin L.length, ∀ x ∈ X i, g x = v i) :
    (∑ x : Fin m, g x) = ∑ i : Fin L.length, (L[i.val]'i.isLt : ℤ) * v i := by
  have hpw : ((Finset.univ : Finset (Fin L.length)) : Set (Fin L.length)).PairwiseDisjoint X :=
    fun i _ j _ hij => hdisj i j hij
  have hbiU : Finset.univ.biUnion X = (Finset.univ : Finset (Fin m)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hcov x
  rw [← hbiU, Finset.sum_biUnion hpw]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_congr rfl (fun x hx => hg i x hx), Finset.sum_const, (hcard i).2, nsmul_eq_mul]

/-- Strict prefix sum of block sizes `L : List ℕ` before index `i`. -/
def blockPrefix (L : List ℕ) (i : Fin L.length) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), L[j.val]'j.isLt

/-- Contiguous cell of `Fin m` of size `L[i]` starting at `blockPrefix L i`. -/
def patternCell (L : List ℕ) (m : ℕ) (i : Fin L.length) : Finset (Fin m) :=
  Finset.univ.filter (fun x : Fin m =>
    blockPrefix L i ≤ x.val ∧ x.val < blockPrefix L i + L[i.val]'i.isLt)

private lemma blockPrefix_step (L : List ℕ) {i₁ i₂ : Fin L.length} (h : i₁ < i₂) :
    blockPrefix L i₁ + L[i₁.val]'i₁.isLt ≤ blockPrefix L i₂ := by
  have hnotmem : i₁ ∉ Finset.univ.filter (· < i₁) := by simp
  have hsub : insert i₁ (Finset.univ.filter (· < i₁)) ⊆ Finset.univ.filter (· < i₂) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with rfl | hj
    · exact h
    · exact lt_trans hj h
  calc
    blockPrefix L i₁ + L[i₁.val]'i₁.isLt
        = L[i₁.val]'i₁.isLt + ∑ j ∈ Finset.univ.filter (· < i₁), L[j.val]'j.isLt := Nat.add_comm _ _
    _ = ∑ j ∈ insert i₁ (Finset.univ.filter (· < i₁)), L[j.val]'j.isLt :=
        (Finset.sum_insert hnotmem).symm
    _ ≤ ∑ j ∈ Finset.univ.filter (· < i₂), L[j.val]'j.isLt :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = blockPrefix L i₂ := rfl

private lemma blockPrefix_add_le_sum {L : List ℕ} {m : ℕ} (hsum : L.sum = m)
    (i : Fin L.length) :
    blockPrefix L i + L[i.val]'i.isLt ≤ m := by
  have hnotmem : i ∉ Finset.univ.filter (· < i) := by simp
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum_univ : (∑ j : Fin L.length, L[j.val]'j.isLt) = m := by simp [hsum]
  calc
    blockPrefix L i + L[i.val]'i.isLt
        = L[i.val]'i.isLt + ∑ j ∈ Finset.univ.filter (· < i), L[j.val]'j.isLt := Nat.add_comm _ _
    _ = ∑ j ∈ insert i (Finset.univ.filter (· < i)), L[j.val]'j.isLt :=
        (Finset.sum_insert hnotmem).symm
    _ ≤ ∑ j : Fin L.length, L[j.val]'j.isLt :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = m := hsum_univ

theorem disjoint_patternCell (L : List ℕ) (m : ℕ) {i j : Fin L.length} (hij : i ≠ j) :
    Disjoint (patternCell L m i) (patternCell L m j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  simp only [patternCell, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle := blockPrefix_step L hlt
    omega
  · have hle := blockPrefix_step L hgt
    omega

theorem card_patternCell {L : List ℕ} {m : ℕ} (hsum : L.sum = m) (i : Fin L.length) :
    (patternCell L m i).card = L[i.val]'i.isLt := by
  have hbound := blockPrefix_add_le_sum hsum i
  let f : Fin (L[i.val]'i.isLt) → Fin m := fun r => ⟨blockPrefix L i + r.val, by have := r.isLt; omega⟩
  have hf : Function.Injective f := fun r₁ r₂ h => by
    ext
    exact Nat.add_left_cancel (congr_arg Fin.val h)
  have himg : Finset.univ.image f = patternCell L m i := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, patternCell, Finset.mem_filter,
      f, Fin.ext_iff]
    constructor
    · rintro ⟨r, hr⟩
      have := r.isLt
      omega
    · rintro ⟨hlo, hhi⟩
      exact ⟨⟨x.val - blockPrefix L i, by omega⟩, by dsimp; omega⟩
  rw [← himg, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

theorem mem_patternCell_exists {L : List ℕ} {m : ℕ} (hsum : L.sum = m) (x : Fin m) :
    ∃ i : Fin L.length, x ∈ patternCell L m i := by
  have hpw : ((Finset.univ : Finset (Fin L.length)) : Set (Fin L.length)).PairwiseDisjoint
      (patternCell L m) := fun i _ j _ hij => disjoint_patternCell L m hij
  have hbiU_card : (Finset.univ.biUnion (patternCell L m)).card = m := by
    rw [Finset.card_biUnion hpw]
    simp [card_patternCell hsum, hsum]
  have hbiU : Finset.univ.biUnion (patternCell L m) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [hbiU_card, Finset.card_univ, Fintype.card_fin])
  have hx : x ∈ Finset.univ.biUnion (patternCell L m) := by
    rw [hbiU]
    exact Finset.mem_univ x
  simpa using hx

/-- Canonical block-assignment on `Fin m` taking value `v i` on every `x ∈ patternCell L m i`. -/
theorem exists_block_assignment {α : Type*} {L : List ℕ} {m : ℕ}
    (hpos : ∀ i : Fin L.length, 0 < L[i.val]'i.isLt) (hsum : L.sum = m) (v : Fin L.length → α) :
    ∃ (X : Fin L.length → Finset (Fin m)) (a : Fin m → α),
      (∀ i j : Fin L.length, i ≠ j → Disjoint (X i) (X j)) ∧
      (∀ x : Fin m, ∃ i : Fin L.length, x ∈ X i) ∧
      (∀ i : Fin L.length, 0 < L[i.val]'i.isLt ∧ (X i).card = L[i.val]'i.isLt) ∧
      (∀ i : Fin L.length, ∀ x ∈ X i, a x = v i) := by
  let X : Fin L.length → Finset (Fin m) := patternCell L m
  let idx : Fin m → Fin L.length := fun x => Classical.choose (mem_patternCell_exists hsum x)
  have hidx : ∀ x : Fin m, x ∈ X (idx x) := fun x =>
    Classical.choose_spec (mem_patternCell_exists hsum x)
  refine ⟨X, fun x => v (idx x), fun i j hij => disjoint_patternCell L m hij,
    mem_patternCell_exists hsum, fun i => ⟨hpos i, card_patternCell hsum i⟩, ?_⟩
  intro i x hx
  dsimp only
  have heq : idx x = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint_patternCell L m hne) (hidx x) hx
  rw [heq]

/-! ## 2. Single-Ballot Weight Sums -/

theorem sum_kApprovalWeight {m k : ℕ} (hk : k ≤ m) :
    (∑ pos : Fin m, kApprovalWeight m k pos) = (k : ℤ) := by
  simp_rw [kApprovalWeight_eq_sub hk]
  rw [Finset.sum_boole, Combinatorial.card_filter_topK hk]

theorem sum_pluralityWithVetoWeight {m : ℕ} (hm : 2 ≤ m) :
    (∑ pos : Fin m, pluralityWithVetoWeight m pos) = (m : ℤ) := by
  simp_rw [pluralityWithVetoWeight_eq_add hm]
  rw [Finset.sum_add_distrib]
  unfold pluralityWeight vetoWeight
  rw [sum_kApprovalWeight (by omega : 1 ≤ m), sum_kApprovalWeight (Nat.sub_le m 1)]
  omega

/-! ## 3. Exact Fixed-Electorate `k`-Approval Characterization -/

theorem kApproval_attainable_iff_bridge {n m k : ℕ}
    (hn : 1 ≤ n) (_hk : 1 ≤ k) (hkm : k < m) (L : List ℕ) :
    IsAttainablePattern n m (kApprovalWeight m k) L ↔
      (∀ i : Fin L.length, 0 < L[i.val]'i.isLt) ∧
      L.sum = m ∧
      ∃ c : Fin L.length → ℕ,
        StrictMono c ∧
        (∀ i : Fin L.length, c i ≤ n) ∧
        (∑ i : Fin L.length, L[i.val]'i.isLt * c i) = n * k := by
  have hk_le : k ≤ m := Nat.le_of_lt hkm
  constructor
  · rintro ⟨P, X, cZ, hdisj, hcov, hcard, hmono, hsc⟩
    have hpos : ∀ i : Fin L.length, 0 < L[i.val]'i.isLt := fun i => (hcard i).1
    have hsum : L.sum = m := sum_eq_of_partition hdisj hcov hcard
    have hcZ_bounds : ∀ i : Fin L.length, 0 ≤ cZ i ∧ cZ i ≤ (n : ℤ) := fun i => by
      have hne : (X i).Nonempty := Finset.card_pos.mp (by rw [(hcard i).2]; exact (hcard i).1)
      rcases hne with ⟨x, hx⟩
      rw [← hsc i x hx]
      exact kApprovalScore_bounds k P x
    let c : Fin L.length → ℕ := fun i => (cZ i).toNat
    have hc_coe : ∀ i : Fin L.length, (c i : ℤ) = cZ i := fun i =>
      Int.toNat_of_nonneg (hcZ_bounds i).1
    refine ⟨hpos, hsum, c, ?_, ?_, ?_⟩
    · intro i j hij
      have hlt : (c i : ℤ) < (c j : ℤ) := by rw [hc_coe i, hc_coe j]; exact hmono hij
      omega
    · intro i
      have hle : (c i : ℤ) ≤ (n : ℤ) := by rw [hc_coe i]; exact (hcZ_bounds i).2
      omega
    · have htotZ : (∑ i : Fin L.length, (L[i.val]'i.isLt : ℤ) * cZ i) = (n * k : ℤ) := by
        rw [← sum_int_over_partition hdisj hcov hcard (positionalScore (kApprovalWeight m k) P)
          cZ hsc, sum_positionalScore, sum_kApprovalWeight hk_le]
      apply Nat.cast_injective (R := ℤ)
      push_cast
      simp_rw [hc_coe]
      exact htotZ
  · rintro ⟨hpos, hsum, c, hmono, hle, hcsum⟩
    obtain ⟨X, a, hdisj, hcov, hcard, ha⟩ := exists_block_assignment hpos hsum c
    have ha_le : ∀ x : Fin m, a x ≤ n := fun x => by
      rcases hcov x with ⟨i, hx⟩
      rw [ha i x hx]
      exact hle i
    have ha_sum : ∑ x : Fin m, a x = n * k := by
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_sum,
        sum_int_over_partition hdisj hcov hcard (fun x => (a x : ℤ)) (fun i => (c i : ℤ))
          (fun i x hx => by simp [ha i x hx])]
      exact_mod_cast hcsum
    obtain ⟨P, hP⟩ := Combinatorial.exists_kApproval_perm_profile_sum (by omega : 0 < n) hk_le
      a ha_le ha_sum
    refine ⟨P, X, fun i => (c i : ℤ), hdisj, hcov, hcard,
      fun i j hij => by dsimp only; have := hmono hij; omega, ?_⟩
    intro i x hx
    unfold positionalScore
    simp_rw [kApprovalWeight_eq_sub hk_le]
    rw [hP x, ha i x hx]

/-! ## 4. Exact Fixed-Electorate Balanced Three-Valued Characterization (`n ≥ 2`) -/

theorem pluralityWithVeto_attainable_iff_bridge {n m : ℕ}
    (hn : 2 ≤ n) (hm : 3 ≤ m) (L : List ℕ) :
    IsAttainablePattern n m (pluralityWithVetoWeight m) L ↔
      (∀ i : Fin L.length, 0 < L[i.val]'i.isLt) ∧
      L.sum = m ∧
      ∃ c : Fin L.length → ℤ,
        StrictMono c ∧
        (∀ i : Fin L.length, -(n : ℤ) ≤ c i ∧ c i ≤ (n : ℤ)) ∧
        (∑ i : Fin L.length, (L[i.val]'i.isLt : ℤ) * c i) = 0 ∧
        (∑ i : Fin L.length, (L[i.val]'i.isLt : ℤ) * max (c i) 0) ≤ (n : ℤ) := by
  have hm2 : 2 ≤ m := by omega
  constructor
  · rintro ⟨P, X, cRaw, hdisj, hcov, hcard, hmono, hsc⟩
    have hpos : ∀ i : Fin L.length, 0 < L[i.val]'i.isLt := fun i => (hcard i).1
    have hsum : L.sum = m := sum_eq_of_partition hdisj hcov hcard
    let c : Fin L.length → ℤ := fun i => cRaw i - (n : ℤ)
    have hw_bounds : ∀ pos : Fin m,
        0 ≤ pluralityWithVetoWeight m pos ∧ pluralityWithVetoWeight m pos ≤ 2 := fun pos => by
      unfold pluralityWithVetoWeight
      split_ifs <;> omega
    have hsc_bounds : ∀ x : Fin m,
        0 ≤ positionalScore (pluralityWithVetoWeight m) P x ∧
          positionalScore (pluralityWithVetoWeight m) P x ≤ 2 * (n : ℤ) := fun x => by
      constructor
      · exact Finset.sum_nonneg (fun v _ => (hw_bounds (P v x)).1)
      · calc
          positionalScore (pluralityWithVetoWeight m) P x
              = ∑ v : Fin n, pluralityWithVetoWeight m (P v x) := rfl
          _ ≤ ∑ _v : Fin n, (2 : ℤ) := Finset.sum_le_sum (fun v _ => (hw_bounds (P v x)).2)
          _ = 2 * (n : ℤ) := by simp [mul_comm]
    refine ⟨hpos, hsum, c, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      have hlt := hmono hij
      dsimp [c]
      omega
    · intro i
      have hne : (X i).Nonempty := Finset.card_pos.mp (by rw [(hcard i).2]; exact (hcard i).1)
      rcases hne with ⟨x, hx⟩
      have hb := hsc_bounds x
      have hcx := hsc i x hx
      dsimp [c]
      omega
    · have htotRaw : (∑ i : Fin L.length, (L[i.val]'i.isLt : ℤ) * cRaw i) = (n : ℤ) * (m : ℤ) := by
        rw [← sum_int_over_partition hdisj hcov hcard
          (positionalScore (pluralityWithVetoWeight m) P) cRaw hsc,
          sum_positionalScore, sum_pluralityWithVetoWeight hm2]
      have hlsumZ : (∑ i : Fin L.length, (L[i.val]'i.isLt : ℤ)) = (m : ℤ) := by
        rw [← Nat.cast_sum]
        congr 1
        simp [hsum]
      calc
        (∑ i : Fin L.length, (L[i.val]'i.isLt : ℤ) * c i)
            = (∑ i : Fin L.length, (L[i.val]'i.isLt : ℤ) * cRaw i) -
                (∑ i : Fin L.length, (L[i.val]'i.isLt : ℤ)) * (n : ℤ) := by
              dsimp [c]
              simp_rw [mul_sub]
              rw [Finset.sum_sub_distrib, Finset.sum_mul]
        _ = (n : ℤ) * (m : ℤ) - (m : ℤ) * (n : ℤ) := by rw [htotRaw, hlsumZ]
        _ = 0 := by rw [mul_comm (n : ℤ) (m : ℤ), sub_self]
    · have hw_le : ∀ pos : Fin m,
          pluralityWithVetoWeight m pos - 1 ≤ pluralityWeight m pos := fun pos => by
        have hlt : pos.val < m := pos.isLt
        unfold pluralityWithVetoWeight pluralityWeight kApprovalWeight
        split_ifs <;> omega
      have hexcess : ∀ x : Fin m,
          max (positionalScore (pluralityWithVetoWeight m) P x - (n : ℤ)) 0 ≤
            pluralityScore P x := fun x => by
        apply max_le
        · calc
            positionalScore (pluralityWithVetoWeight m) P x - (n : ℤ)
                = (∑ v : Fin n, pluralityWithVetoWeight m (P v x)) -
                    ∑ _v : Fin n, (1 : ℤ) := by
                  simp [positionalScore]
            _ = ∑ v : Fin n, (pluralityWithVetoWeight m (P v x) - 1) :=
                  (Finset.sum_sub_distrib _ _).symm
            _ ≤ ∑ v : Fin n, pluralityWeight m (P v x) :=
                  Finset.sum_le_sum (fun v _ => hw_le (P v x))
            _ = pluralityScore P x := rfl
        · exact (kApprovalScore_bounds 1 P x).1
      calc
        (∑ i : Fin L.length, (L[i.val]'i.isLt : ℤ) * max (c i) 0)
            = ∑ x : Fin m,
                max (positionalScore (pluralityWithVetoWeight m) P x - (n : ℤ)) 0 :=
              (sum_int_over_partition hdisj hcov hcard
                (fun x => max (positionalScore (pluralityWithVetoWeight m) P x - (n : ℤ)) 0)
                (fun i => max (c i) 0)
                (fun i x hx => by dsimp [c]; rw [hsc i x hx])).symm
        _ ≤ ∑ x : Fin m, pluralityScore P x :=
              Finset.sum_le_sum (fun x _ => hexcess x)
        _ = (n : ℤ) * (∑ pos : Fin m, pluralityWeight m pos) := sum_positionalScore _ P
        _ = (n : ℤ) * 1 := by
              rw [pluralityWeight, sum_kApprovalWeight (by omega : 1 ≤ m)]
              simp
        _ = (n : ℤ) := mul_one _
  · rintro ⟨hpos, hsum, c, hmono, _hbounds, hcsum, hcmax⟩
    obtain ⟨X, d, hdisj, hcov, hcard, hd⟩ := exists_block_assignment hpos hsum c
    have hd_sum : ∑ x : Fin m, d x = 0 := by
      rw [sum_int_over_partition hdisj hcov hcard d c hd, hcsum]
    have hd_pos : (∑ x : Fin m, (max (d x) 0).toNat) ≤ n := by
      have hcast : ((∑ x : Fin m, (max (d x) 0).toNat : ℕ) : ℤ) =
          ∑ i : Fin L.length, (L[i.val]'i.isLt : ℤ) * max (c i) 0 := by
        rw [Nat.cast_sum]
        refine (sum_int_over_partition hdisj hcov hcard
          (fun x => (((max (d x) 0).toNat : ℕ) : ℤ))
          (fun i => max (c i) 0) ?_)
        intro i x hx
        rw [hd i x hx, Int.toNat_of_nonneg (le_max_right _ _)]
      have hZ : ((∑ x : Fin m, (max (d x) 0).toNat : ℕ) : ℤ) ≤ (n : ℤ) := by
        rw [hcast]; exact hcmax
      omega
    obtain ⟨P, hP⟩ := Combinatorial.exists_threeValued_perm_profile_max hm hn d hd_sum hd_pos
    have hw_eq : ∀ pos : Fin m, pluralityWithVetoWeight m pos =
        (if pos.val = m - 1 then (2 : ℤ) else if pos.val = 0 then 0 else 1) := fun pos => by
      have hlt : pos.val < m := pos.isLt
      unfold pluralityWithVetoWeight
      split_ifs <;> omega
    refine ⟨P, X, fun i => (n : ℤ) + c i, hdisj, hcov, hcard,
      fun i j hij => by dsimp only; have := hmono hij; omega, ?_⟩
    intro i x hx
    unfold positionalScore
    simp_rw [hw_eq]
    rw [hP x, hd i x hx]

end ScoringRange.Bridge

/-! # Part 5: Two-Valued Invariance, Reversal Duality & General Bounds -/

namespace ScoringRange

/-! ### 1. Two-Valued Positive-Affine Invariance -/

/-- **Positive-affine invariance for two-valued positional scoring rules:** any two-valued
integer positional weight vector `w` with top-`k` cutoff has the exact same `n`-voter weak-order
range as `k`-approval. -/
theorem twoValued_attainable_iff {n m k : ℕ} {w : Fin m → ℤ}
    (hw : IsTwoValuedWeight m k w) (L : List ℕ) :
    IsAttainablePattern n m w L ↔ IsAttainablePattern n m (kApprovalWeight m k) L := by
  rcases hw with ⟨a, b, hab, hw_eq⟩
  have hd : 0 < b - a := by omega
  have hmul_lt : ∀ u v : ℤ, u < v → (b - a) * u < (b - a) * v := fun u v huv =>
    Int.mul_lt_mul_of_pos_left huv hd
  have hw_aff : ∀ pos : Fin m, w pos = a + (b - a) * kApprovalWeight m k pos := by
    intro pos
    rw [hw_eq pos]
    unfold kApprovalWeight
    split_ifs
    · rw [mul_one]
      omega
    · rw [mul_zero]
      omega
  have hscore : ∀ (P : Profile n m) (x : Fin m),
      positionalScore w P x =
        (n : ℤ) * a + (b - a) * positionalScore (kApprovalWeight m k) P x := by
    intro P x
    calc
      positionalScore w P x
        = ∑ v : Fin n, (a + (b - a) * kApprovalWeight m k (P v x)) := by
          unfold positionalScore
          simp_rw [hw_aff]
      _ = (∑ _v : Fin n, a) + (b - a) * positionalScore (kApprovalWeight m k) P x := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rfl
      _ = (n : ℤ) * a + (b - a) * positionalScore (kApprovalWeight m k) P x := by
          have ha : (∑ _v : Fin n, a) = (n : ℤ) * a := by simp
          rw [ha]
  have hpat : ∀ P : Profile n m,
      HasWeakOrderPattern (positionalScore w P) L ↔
        HasWeakOrderPattern (positionalScore (kApprovalWeight m k) P) L := by
    intro P
    rw [hasWeakOrderPattern_iff_cellwise, hasWeakOrderPattern_iff_cellwise]
    constructor
    · rintro ⟨X, hdisj, hcov, hcard, heq, hlt⟩
      refine ⟨X, hdisj, hcov, hcard, ?_, ?_⟩
      · intro i x hx y hy
        have hxy := heq i x hx y hy
        rw [hscore P x, hscore P y] at hxy
        rcases lt_trichotomy (positionalScore (kApprovalWeight m k) P x)
            (positionalScore (kApprovalWeight m k) P y) with huv | h | hvu
        · have := hmul_lt _ _ huv
          omega
        · exact h
        · have := hmul_lt _ _ hvu
          omega
      · intro i j hij x hx y hy
        have hxy := hlt i j hij x hx y hy
        rw [hscore P x, hscore P y] at hxy
        rcases lt_trichotomy (positionalScore (kApprovalWeight m k) P x)
            (positionalScore (kApprovalWeight m k) P y) with huv | h | hvu
        · exact huv
        · rw [h] at hxy
          omega
        · have := hmul_lt _ _ hvu
          omega
    · rintro ⟨X, hdisj, hcov, hcard, heq, hlt⟩
      refine ⟨X, hdisj, hcov, hcard, ?_, ?_⟩
      · intro i x hx y hy
        rw [hscore P x, hscore P y, heq i x hx y hy]
      · intro i j hij x hx y hy
        have hxy := hmul_lt _ _ (hlt i j hij x hx y hy)
        rw [hscore P x, hscore P y]
        omega
  exact exists_congr hpat

/-! ### 2. Reversal Duality for `k`-Approval -/

/-- Order-reversing permutation `pos ↦ m - 1 - pos` on `Fin m`. -/
def finRevPerm (m : ℕ) : Equiv.Perm (Fin m) where
  toFun i := ⟨m - 1 - i.val, by have := i.isLt; omega⟩
  invFun i := ⟨m - 1 - i.val, by have := i.isLt; omega⟩
  left_inv i := by ext; dsimp; have := i.isLt; omega
  right_inv i := by ext; dsimp; have := i.isLt; omega

/-- Forward implication of reversal duality between `k`-approval and `(m - k)`-approval. -/
theorem kApproval_duality_imp {n m k : ℕ}
    (hk : k ≤ m) (L : List ℕ) :
    IsAttainablePattern n m (kApprovalWeight m k) L →
      IsAttainablePattern n m (kApprovalWeight m (m - k)) L.reverse := by
  rintro ⟨P, hpat⟩
  have hw_dual : ∀ pos : Fin m,
      kApprovalWeight m (m - k) (finRevPerm m pos) = 1 - kApprovalWeight m k pos := by
    intro pos
    have hpos : pos.val < m := pos.isLt
    unfold kApprovalWeight finRevPerm
    dsimp
    split_ifs <;> omega
  let P' : Profile n m := fun v => (P v).trans (finRevPerm m)
  have hscore : ∀ x : Fin m,
      positionalScore (kApprovalWeight m (m - k)) P' x =
        (n : ℤ) - positionalScore (kApprovalWeight m k) P x := by
    intro x
    unfold positionalScore P'
    simp only [Equiv.trans_apply, hw_dual, Finset.sum_sub_distrib]
    simp
  refine ⟨P', ?_⟩
  rw [hasWeakOrderPattern_iff_cellwise] at hpat ⊢
  rcases hpat with ⟨X, hdisj, hcov, hcard, heq, hlt⟩
  let revIdx : Fin L.reverse.length → Fin L.length := fun i =>
    ⟨L.length - 1 - i.val, by have hi := i.isLt; simp at hi; omega⟩
  have hrevIdx_inj : ∀ i j : Fin L.reverse.length, revIdx i = revIdx j → i = j := by
    intro i j hij
    have hval : (revIdx i).val = (revIdx j).val := congrArg Fin.val hij
    have hi : i.val < L.length := by have := i.isLt; simpa using this
    have hj : j.val < L.length := by have := j.isLt; simpa using this
    ext
    dsimp [revIdx] at hval
    omega
  refine ⟨fun i => X (revIdx i), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact hdisj (revIdx i) (revIdx j) (fun h => hij (hrevIdx_inj i j h))
  · intro x
    rcases hcov x with ⟨kIdx, hkIdx⟩
    let i : Fin L.reverse.length :=
      ⟨L.length - 1 - kIdx.val, by have hk0 := kIdx.isLt; simp; omega⟩
    have hrev_i : revIdx i = kIdx := by
      ext
      dsimp [revIdx, i]
      have hk0 := kIdx.isLt
      omega
    refine ⟨i, ?_⟩
    dsimp
    rwa [hrev_i]
  · intro i
    have hi : i.val < L.length := by have := i.isLt; simpa using this
    have hget : L.reverse[i.val] = L[(revIdx i).val] := by
      simp [revIdx]
    rw [hget]
    exact hcard (revIdx i)
  · intro i x hx y hy
    rw [hscore x, hscore y, heq (revIdx i) x hx y hy]
  · intro i j hij x hx y hy
    have hi : i.val < L.length := by have := i.isLt; simpa using this
    have hj : j.val < L.length := by have := j.isLt; simpa using this
    have hrev_lt : revIdx j < revIdx i := by
      rw [Fin.lt_def]
      have hij_val : i.val < j.val := hij
      dsimp [revIdx]
      omega
    have hlt_yx := hlt (revIdx j) (revIdx i) hrev_lt y hy x hx
    rw [hscore x, hscore y]
    omega

/-- **Reversal duality between `k`-approval and `(m - k)`-approval:** for `k ≤ m`, pattern `L`
is attainable under `k`-approval if and only if `L.reverse` is attainable under
`(m - k)`-approval (in particular equating the veto range with reversed plurality patterns). -/
theorem kApproval_duality_iff {n m k : ℕ}
    (hk : k ≤ m) (L : List ℕ) :
    IsAttainablePattern n m (kApprovalWeight m k) L ↔
      IsAttainablePattern n m (kApprovalWeight m (m - k)) L.reverse := by
  constructor
  · exact kApproval_duality_imp hk L
  · intro h
    have h' := kApproval_duality_imp (Nat.sub_le m k) L.reverse h
    rwa [Nat.sub_sub_self hk, List.reverse_reverse] at h'

/-! ### 3. Single-Voter Range of Plurality-with-Veto -/

/-- **Single-voter weak-order range of the balanced three-valued rule (`n = 1, m ≥ 3`):** under
`pluralityWithVetoWeight m` (`(0, 1, ..., 1, 2)`), a pattern `L` is attainable with `1` voter if
and only if `L = [1, m - 2, 1]`. -/
theorem pluralityWithVeto_attainable_one_iff {m : ℕ}
    (hm : 3 ≤ m) (L : List ℕ) :
    IsAttainablePattern 1 m (pluralityWithVetoWeight m) L ↔
      L = [1, m - 2, 1] := by
  have hscore1 : ∀ (P : Profile 1 m) (x : Fin m),
      positionalScore (pluralityWithVetoWeight m) P x = pluralityWithVetoWeight m (P 0 x) := by
    intro P x
    unfold positionalScore
    exact Fin.sum_univ_one _
  constructor
  · rintro ⟨P, X, c, _, hcov, hcard, hmono, hsc⟩
    let b : LinearBallot m := P 0
    have hw_bounds : ∀ pos : Fin m,
        0 ≤ pluralityWithVetoWeight m pos ∧ pluralityWithVetoWeight m pos ≤ 2 := by
      intro pos
      unfold pluralityWithVetoWeight
      split_ifs <;> omega
    have hc_bounds : ∀ i : Fin L.length, 0 ≤ c i ∧ c i ≤ 2 := by
      intro i
      have hne : (X i).Nonempty := Finset.card_pos.mp (by rw [(hcard i).2]; exact (hcard i).1)
      rcases hne with ⟨x, hx⟩
      have hcx := hsc i x hx
      rw [hscore1 P x] at hcx
      rw [← hcx]
      exact hw_bounds (b x)
    have hlen_le : L.length ≤ 3 := by
      by_contra hgt
      let j0 : Fin L.length := ⟨0, by omega⟩
      let j1 : Fin L.length := ⟨1, by omega⟩
      let j2 : Fin L.length := ⟨2, by omega⟩
      let j3 : Fin L.length := ⟨3, by omega⟩
      have h01 : c j0 < c j1 := hmono (by show (0 : ℕ) < 1; omega)
      have h12 : c j1 < c j2 := hmono (by show (1 : ℕ) < 2; omega)
      have h23 : c j2 < c j3 := hmono (by show (2 : ℕ) < 3; omega)
      have hb0 := hc_bounds j0
      have hb3 := hc_bounds j3
      omega
    let y0 : Fin m := b.symm ⟨0, by omega⟩
    let y1 : Fin m := b.symm ⟨1, by omega⟩
    let y2 : Fin m := b.symm ⟨m - 1, by omega⟩
    have hy0_sc : positionalScore (pluralityWithVetoWeight m) P y0 = 0 := by
      rw [hscore1 P y0]
      change pluralityWithVetoWeight m (b (b.symm ⟨0, by omega⟩)) = 0
      simp only [Equiv.apply_symm_apply, pluralityWithVetoWeight]
      dsimp
      split_ifs <;> omega
    have hy1_sc : positionalScore (pluralityWithVetoWeight m) P y1 = 1 := by
      rw [hscore1 P y1]
      change pluralityWithVetoWeight m (b (b.symm ⟨1, by omega⟩)) = 1
      simp only [Equiv.apply_symm_apply, pluralityWithVetoWeight]
      dsimp
      split_ifs <;> omega
    have hy2_sc : positionalScore (pluralityWithVetoWeight m) P y2 = 2 := by
      rw [hscore1 P y2]
      change pluralityWithVetoWeight m (b (b.symm ⟨m - 1, by omega⟩)) = 2
      simp only [Equiv.apply_symm_apply, pluralityWithVetoWeight]
      split_ifs <;> omega
    rcases hcov y0 with ⟨i0, hi0⟩
    rcases hcov y1 with ⟨i1, hi1⟩
    rcases hcov y2 with ⟨i2, hi2⟩
    have hc0 : c i0 = 0 := by have := hsc i0 y0 hi0; omega
    have hc1 : c i1 = 1 := by have := hsc i1 y1 hi1; omega
    have hc2 : c i2 = 2 := by have := hsc i2 y2 hi2; omega
    have hi01 : i0 < i1 := hmono.lt_iff_lt.mp (by omega)
    have hi12 : i1 < i2 := hmono.lt_iff_lt.mp (by omega)
    have hi0_lt : i0.val < i1.val := hi01
    have hi1_lt : i1.val < i2.val := hi12
    have hi2_lt : i2.val < L.length := i2.isLt
    have hlen : L.length = 3 := by omega
    have hi0_val : i0.val = 0 := by omega
    have hi1_val : i1.val = 1 := by omega
    have hi2_val : i2.val = 2 := by omega
    have hX0 : X i0 = {y0} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        have hcx := hsc i0 x hx
        rw [hc0, hscore1 P x] at hcx
        change pluralityWithVetoWeight m (b x) = 0 at hcx
        have hbx_lt : (b x).val < m := (b x).isLt
        unfold pluralityWithVetoWeight at hcx
        have hbx_zero : (b x).val = 0 := by split_ifs at hcx <;> omega
        have hbx_eq : b x = ⟨0, by omega⟩ := by ext; exact hbx_zero
        calc
          x = b.symm (b x) := (b.symm_apply_apply x).symm
          _ = y0 := by rw [hbx_eq]
      · rintro rfl
        exact hi0
    have hX2 : X i2 = {y2} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        have hcx := hsc i2 x hx
        rw [hc2, hscore1 P x] at hcx
        change pluralityWithVetoWeight m (b x) = 2 at hcx
        have hbx_lt : (b x).val < m := (b x).isLt
        unfold pluralityWithVetoWeight at hcx
        have hbx_top : (b x).val = m - 1 := by split_ifs at hcx <;> omega
        have hbx_eq : b x = ⟨m - 1, by omega⟩ := by ext; exact hbx_top
        calc
          x = b.symm (b x) := (b.symm_apply_apply x).symm
          _ = y2 := by rw [hbx_eq]
      · rintro rfl
        exact hi2
    have hX1 : X i1 = (Finset.univ.erase y0).erase y2 := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hx
        have hcx := hsc i1 x hx
        rw [hc1] at hcx
        refine ⟨?_, ?_⟩
        · rintro rfl
          omega
        · rintro rfl
          omega
      · rintro ⟨hne2, hne0⟩
        rcases hcov x with ⟨j, hj⟩
        have hj_lt : j.val < 3 := by have := j.isLt; omega
        have hj_cases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases hj_cases with hj0 | hj1 | hj2
        · have hji0 : j = i0 := by ext; omega
          rw [hji0, hX0, Finset.mem_singleton] at hj
          exact False.elim (hne0 hj)
        · have hji1 : j = i1 := by ext; omega
          rwa [← hji1]
        · have hji2 : j = i2 := by ext; omega
          rw [hji2, hX2, Finset.mem_singleton] at hj
          exact False.elim (hne2 hj)
    have hy20 : y2 ≠ y0 := by
      intro h
      rw [h] at hy2_sc
      omega
    have hcard0 : L[i0.val]'i0.isLt = 1 := by
      rw [← (hcard i0).2, hX0, Finset.card_singleton]
    have hcard2 : L[i2.val]'i2.isLt = 1 := by
      rw [← (hcard i2).2, hX2, Finset.card_singleton]
    have hcard1 : L[i1.val]'i1.isLt = m - 2 := by
      rw [← (hcard i1).2, hX1]
      have hmem2 : y2 ∈ (Finset.univ : Finset (Fin m)).erase y0 := by
        simp [hy20]
      rw [Finset.card_erase_of_mem hmem2,
        Finset.card_erase_of_mem (Finset.mem_univ y0), Finset.card_fin]
      omega
    rcases L with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩ <;> simp at hlen
    simp only [hi0_val] at hcard0
    simp only [hi1_val] at hcard1
    simp only [hi2_val] at hcard2
    simp at hcard0 hcard1 hcard2
    rw [hcard0, hcard1, hcard2]
  · rintro rfl
    let P : Profile 1 m := fun _ => Equiv.refl (Fin m)
    let x0 : Fin m := ⟨0, by omega⟩
    let x2 : Fin m := ⟨m - 1, by omega⟩
    have hx20 : x2 ≠ x0 := by
      intro h
      have hval := congrArg Fin.val h
      dsimp [x0, x2] at hval
      omega
    let S0 : Finset (Fin m) := {x0}
    let S2 : Finset (Fin m) := {x2}
    let S1 : Finset (Fin m) := (Finset.univ.erase x0).erase x2
    let X : Fin [1, m - 2, 1].length → Finset (Fin m) := fun i =>
      match i.val with
      | 0 => S0
      | 1 => S1
      | _ => S2
    let c : Fin [1, m - 2, 1].length → ℤ := fun i => (i.val : ℤ)
    refine ⟨P, X, c, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      have hi3 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have h : i.val < 3 := i.isLt; omega
      have hj3 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by have h : j.val < 3 := j.isLt; omega
      rcases hi3 with hi | hi | hi <;> rcases hj3 with hj | hj | hj
      · exact hij (Fin.ext (by omega))
      · simp [X, hi, hj, S0, S1] at hxi hxj; exact hxj.2 hxi
      · simp [X, hi, hj, S0, S2] at hxi hxj; exact hx20 (hxi.symm.trans hxj).symm
      · simp [X, hi, hj, S0, S1] at hxi hxj; exact hxi.2 hxj
      · exact hij (Fin.ext (by omega))
      · simp [X, hi, hj, S1, S2] at hxi hxj; exact hxi.1 hxj
      · simp [X, hi, hj, S0, S2] at hxi hxj; exact hx20 (hxj.symm.trans hxi).symm
      · simp [X, hi, hj, S1, S2] at hxi hxj; exact hxj.1 hxi
      · exact hij (Fin.ext (by omega))
    · intro x
      by_cases hx0 : x = x0
      · refine ⟨⟨0, by simp⟩, ?_⟩
        simp [X, S0, hx0]
      · by_cases hx2 : x = x2
        · refine ⟨⟨2, by simp⟩, ?_⟩
          simp [X, S2, hx2]
        · refine ⟨⟨1, by simp⟩, ?_⟩
          simp [X, S1, hx0, hx2]
    · intro i
      have hcardS1 : S1.card = m - 2 := by
        have hmem2 : x2 ∈ (Finset.univ : Finset (Fin m)).erase x0 := by simp [hx20]
        dsimp [S1]
        rw [Finset.card_erase_of_mem hmem2,
          Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_fin]
        omega
      have hi3 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have h : i.val < 3 := i.isLt; omega
      rcases hi3 with hi | hi | hi
      · simp [X, hi, S0]
      · simp [X, hi, hcardS1]
        omega
      · simp [X, hi, S2]
    · intro i j hij
      have h : i.val < j.val := hij
      dsimp [c]
      omega
    · intro i x hx
      rw [hscore1 P x]
      change pluralityWithVetoWeight m x = c i
      have hx_lt : x.val < m := x.isLt
      have hi3 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have h : i.val < 3 := i.isLt; omega
      rcases hi3 with hi | hi | hi
      · simp [X, hi, S0] at hx
        subst hx
        dsimp [c, x0, pluralityWithVetoWeight]
        rw [hi]
        split_ifs <;> omega
      · simp [X, hi, S1] at hx
        rcases hx with ⟨hne2, hne0⟩
        have hv0 : x.val ≠ 0 := fun h => hne0 (by ext; exact h)
        have hv2 : x.val + 1 ≠ m := fun h => hne2 (by ext; dsimp [x2]; omega)
        dsimp [c, pluralityWithVetoWeight]
        rw [hi]
        split_ifs <;> omega
      · simp [X, hi, S2] at hx
        subst hx
        dsimp [c, x2, pluralityWithVetoWeight]
        rw [hi]
        split_ifs <;> omega

/-! ### 4. General Positional Strict-Order Lower Bounds -/

/-- Any score function realizing the strict-order pattern `List.replicate m 1` is injective. -/
theorem strictOrder_injective_score {m : ℕ} {score : Fin m → ℤ}
    (hpat : HasWeakOrderPattern score (List.replicate m 1)) :
    Function.Injective score := by
  rcases hpat with ⟨X, c, _, hcov, hcard, hmono, hsc⟩
  intro x y hxy
  rcases hcov x with ⟨ix, hix⟩
  rcases hcov y with ⟨iy, hiy⟩
  have hc_eq : c ix = c iy := by
    rw [← hsc ix x hix, ← hsc iy y hiy]
    exact hxy
  have hix_eq : ix = iy := hmono.injective hc_eq
  rw [← hix_eq] at hiy
  have hcard1 : (X ix).card ≤ 1 := by
    rw [(hcard ix).2, List.getElem_replicate]
  exact Finset.card_le_one_iff.mp hcard1 hix hiy

/-- **General integer positional scoring rule strict-order voter lower bounds:** for `m ≥ 2` and
any integer weight vector `w : Fin m → ℤ` bounded in `[a, b]`, realizing a strict ranking
requires both `m (m - 1) ≤ 2 n min(∑ (w - a), ∑ (b - w))` and `m - 1 ≤ n (b - a)`. -/
theorem positional_strictOrder_int_lower_bound {n m : ℕ} {w : Fin m → ℤ} {a b : ℤ}
    (hm : 2 ≤ m) (hlo : ∀ pos : Fin m, a ≤ w pos) (hhi : ∀ pos : Fin m, w pos ≤ b)
    (hatt : IsAttainablePattern n m w (List.replicate m 1)) :
    (m * (m - 1) : ℤ) ≤
        2 * (n : ℤ) * min (∑ pos : Fin m, (w pos - a)) (∑ pos : Fin m, (b - w pos)) ∧
      (m - 1 : ℤ) ≤ (n : ℤ) * (b - a) := by
  rcases hatt with ⟨P, hpat⟩
  exact Arithmetic.positional_injective_int_lower_bound hm hlo hhi P
    (strictOrder_injective_score hpat)

set_option linter.unusedVariables false in
/-- **General bounded-support positional scoring rule strict-order voter lower bound:** for
`m ≥ 2` and any weight vector `w : Fin m → ℤ` equal to its minimum `a` outside the top `k`
positions (`pos.val + k < m → w pos = a`), realizing a strict ranking requires `m - 1 ≤ n * k`. -/
theorem positional_strictOrder_support_lower_bound {n m k : ℕ} {w : Fin m → ℤ} {a : ℤ}
    (hm : 2 ≤ m) (hlo : ∀ pos : Fin m, a ≤ w pos)
    (hsupp : ∀ pos : Fin m, pos.val + k < m → w pos = a)
    (hatt : IsAttainablePattern n m w (List.replicate m 1)) :
    m - 1 ≤ n * k := by
  rcases hatt with ⟨P, hpat⟩
  exact Arithmetic.positional_injective_support_lower_bound hsupp P
    (strictOrder_injective_score hpat)

end ScoringRange

/-! # Part 6: Target Theorem Integration & Unselected Companions -/

namespace ScoringRange

/-! ## 1. Remaining Comparator-Selected Target Theorems -/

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
        (∑ i : Fin L.length, L[i.val]'i.isLt * c i) = n * k :=
  Bridge.kApproval_attainable_iff_bridge hn hk hkm L

/-- **Refutation of parity-only dependence for even electorates (`n ≥ 2`):** for every `m ≥ 3`
and every `1 ≤ k < m`, there exist even electorate sizes `n₁, n₂ ≥ 2` whose `k`-approval
weak-order ranges differ. -/
theorem kApproval_parity_refutation_even {m k : ℕ}
    (hm : 3 ≤ m) (hk : 1 ≤ k) (hkm : k < m) :
    ∃ n₁ n₂ : ℕ, 2 ≤ n₁ ∧ 2 ≤ n₂ ∧ Even n₁ ∧ Even n₂ ∧
      ∃ L : List ℕ,
        IsAttainablePattern n₂ m (kApprovalWeight m k) L ∧
        ¬ IsAttainablePattern n₁ m (kApprovalWeight m k) L := by
  obtain ⟨h2, hn2, hev1, hev2, L, hpos, hsum, hok, hfail⟩ :=
    Arithmetic.parity_refutation_even_arith hm hk hkm
  refine ⟨2, m * (m - 1), h2, hn2, hev1, hev2, L, ?_, ?_⟩
  · exact (kApproval_attainable_iff (by omega) hk hkm L).mpr ⟨hpos, hsum, hok⟩
  · intro hatt
    exact hfail ((kApproval_attainable_iff (by decide) hk hkm L).mp hatt).2.2

/-- **Refutation of parity-only dependence for odd electorates (`n ≥ 3`):** for every `m ≥ 3`
and every `1 ≤ k < m`, there exist odd electorate sizes `n₁, n₂ ≥ 3` whose `k`-approval
weak-order ranges differ. -/
theorem kApproval_parity_refutation_odd {m k : ℕ}
    (hm : 3 ≤ m) (hk : 1 ≤ k) (hkm : k < m) :
    ∃ n₁ n₂ : ℕ, 3 ≤ n₁ ∧ 3 ≤ n₂ ∧ Odd n₁ ∧ Odd n₂ ∧
      ∃ L : List ℕ,
        IsAttainablePattern n₂ m (kApprovalWeight m k) L ∧
        ¬ IsAttainablePattern n₁ m (kApprovalWeight m k) L := by
  obtain ⟨h3, hn2, hod1, hod2, L, hpos, hsum, hok, hfail⟩ :=
    Arithmetic.parity_refutation_odd_arith hm hk hkm
  refine ⟨3, m * (m - 1) + 1, h3, hn2, hod1, hod2, L, ?_, ?_⟩
  · exact (kApproval_attainable_iff (by omega) hk hkm L).mpr ⟨hpos, hsum, hok⟩
  · intro hatt
    exact hfail ((kApproval_attainable_iff (by decide) hk hkm L).mp hatt).2.2

/-- **Exact voter threshold for strict linear rankings under `k`-approval:** for `n ≥ 1` and
`1 ≤ k < m`, the strict-order pattern `List.replicate m 1` is attainable under `k`-approval if
and only if `m (m - 1) ≤ 2 n min(k, m - k)`. -/
theorem kApproval_strictOrder_iff {n m k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkm : k < m) :
    IsAttainablePattern n m (kApprovalWeight m k) (List.replicate m 1) ↔
      m * (m - 1) ≤ 2 * n * min k (m - k) := by
  rw [kApproval_attainable_iff hn hk hkm (List.replicate m 1),
    ← Arithmetic.exists_strict_inc_sum_iff (Nat.le_of_lt hkm)]
  let e : Fin (List.replicate m 1).length ≃o Fin m := Fin.castOrderIso List.length_replicate
  constructor
  · rintro ⟨_, _, c, hmono, hle, hcsum⟩
    refine ⟨fun i => c (e.symm i), fun i j hij => hmono (e.symm.lt_iff_lt.mpr hij),
      fun i => hle (e.symm i), ?_⟩
    calc
      (∑ i : Fin m, c (e.symm i))
          = ∑ r : Fin (List.replicate m 1).length, c r := Equiv.sum_comp e.symm.toEquiv c
      _ = ∑ r : Fin (List.replicate m 1).length, (List.replicate m 1)[r.val] * c r := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            simp
      _ = n * k := hcsum
  · rintro ⟨c, hmono, hle, hcsum⟩
    refine ⟨fun r => by simp, by simp, fun r => c (e r),
      fun i j hij => hmono (e.lt_iff_lt.mpr hij), fun r => hle (e r), ?_⟩
    calc
      (∑ r : Fin (List.replicate m 1).length, (List.replicate m 1)[r.val] * c (e r))
          = ∑ r : Fin (List.replicate m 1).length, c (e r) := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            simp
      _ = ∑ i : Fin m, c i := Equiv.sum_comp e.toEquiv c
      _ = n * k := hcsum

/-- **Exact two-level `[1, m - 1]` characterization:** for `n ≥ 1` and `1 ≤ k < m`, `[1, m - 1]`
is attainable under `k`-approval iff `(n * k) / m + 1 ≤ (n * k) / (m - 1)`. -/
theorem kApproval_twoLevel_one_pred_iff {n m k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkm : k < m) :
    IsAttainablePattern n m (kApprovalWeight m k) [1, m - 1] ↔
      (n * k) / m + 1 ≤ (n * k) / (m - 1) := by
  rw [kApproval_attainable_iff hn hk hkm [1, m - 1],
    ← Arithmetic.twoLevel_one_pred_arith_iff (by omega : 2 ≤ m) hkm]
  have hpos : ∀ i : Fin [1, m - 1].length, 0 < [1, m - 1][i.val] := by
    intro i
    have hi2 : i.val = 0 ∨ i.val = 1 := by have h : i.val < 2 := i.isLt; omega
    rcases hi2 with hi | hi
    · simp [hi]
    · simp [hi]
      omega
  have hsum : [1, m - 1].sum = m := by
    simp
    omega
  constructor
  · rintro ⟨_, _, c, hmono, hle, hcsum⟩
    refine ⟨c, hmono, hle, ?_⟩
    simpa [Fin.sum_univ_two] using hcsum
  · rintro ⟨c, hmono, hle, hcsum⟩
    refine ⟨hpos, hsum, c, hmono, hle, ?_⟩
    simpa [Fin.sum_univ_two] using hcsum

/-- **Exact characterization of universal electorates for `k`-approval:** for `n ≥ 1` and
`1 ≤ k < m`, `n` voters realize every positive composition `L` of `m` (all `2^(m - 1)` ordered
class-size patterns up to alternative relabeling) under `k`-approval iff `m ∣ n * k` and
`m * (m - 1) ≤ n * min k (m - k)`. -/
theorem kApproval_universal_electorate_iff {n m k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkm : k < m) :
    (∀ L : List ℕ, (∀ i : Fin L.length, 0 < L[i.val]'i.isLt) → L.sum = m →
      IsAttainablePattern n m (kApprovalWeight m k) L) ↔
      m ∣ n * k ∧ m * (m - 1) ≤ n * min k (m - k) := by
  rw [← Arithmetic.universal_kApproval_arith_iff hn hk hkm]
  refine forall_congr' (fun L => imp_congr_right (fun hpos => imp_congr_right (fun hsum => ?_)))
  rw [kApproval_attainable_iff hn hk hkm L]
  exact ⟨fun h => h.2.2, fun h => ⟨hpos, hsum, h⟩⟩

/-- **Asymptotic `gcd` completeness of `k`-approval:** for every `1 ≤ k < m`, there exists `N₀`
such that for all `n ≥ N₀` and every positive composition `L` of `m`, `L` is attainable under
`k`-approval iff `List.foldr Nat.gcd 0 L ∣ n * k`. -/
theorem kApproval_gcd_complete_eventually {m k : ℕ}
    (hk : 1 ≤ k) (hkm : k < m) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ L : List ℕ,
      (∀ i : Fin L.length, 0 < L[i.val]'i.isLt) → L.sum = m →
        (IsAttainablePattern n m (kApprovalWeight m k) L ↔
          List.foldr Nat.gcd 0 L ∣ n * k) := by
  obtain ⟨N₀, hN₀⟩ := Arithmetic.gcd_complete_arith_eventually hk hkm
  refine ⟨max N₀ 1, fun n hn L hpos hsum => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hnN : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn
  rw [kApproval_attainable_iff hn1 hk hkm L]
  exact ⟨fun h => (hN₀ n hnN L hpos hsum).mp h.2.2,
    fun hdvd => ⟨hpos, hsum, (hN₀ n hnN L hpos hsum).mpr hdvd⟩⟩

/-- **Exact fixed-electorate weak-order range of the balanced three-valued rule (`n ≥ 2, m ≥ 3`).** -/
theorem pluralityWithVeto_attainable_iff {n m : ℕ}
    (hn : 2 ≤ n) (hm : 3 ≤ m) (L : List ℕ) :
    IsAttainablePattern n m (pluralityWithVetoWeight m) L ↔
      (∀ i : Fin L.length, 0 < L[i.val]'i.isLt) ∧
      L.sum = m ∧
      ∃ c : Fin L.length → ℤ,
        StrictMono c ∧
        (∀ i : Fin L.length, -(n : ℤ) ≤ c i ∧ c i ≤ (n : ℤ)) ∧
        (∑ i : Fin L.length, (L[i.val]'i.isLt : ℤ) * c i) = 0 ∧
        (∑ i : Fin L.length, (L[i.val]'i.isLt : ℤ) * max (c i) 0) ≤ (n : ℤ) :=
  Bridge.pluralityWithVeto_attainable_iff_bridge hn hm L

/-- **Exact strict-order voter threshold for the balanced three-valued rule (`n ≥ 1, m ≥ 3`).** -/
theorem pluralityWithVeto_strictOrder_iff {n m : ℕ}
    (hn : 1 ≤ n) (hm : 3 ≤ m) :
    IsAttainablePattern n m (pluralityWithVetoWeight m) (List.replicate m 1) ↔
      (m / 2) * (m / 2 + 1) / 2 ≤ n := by
  rcases eq_or_lt_of_le hn with h1 | hn2
  · subst h1
    rw [pluralityWithVeto_attainable_one_iff hm (List.replicate m 1)]
    by_cases hm3 : m = 3
    · subst hm3
      decide
    · constructor
      · intro h
        have hlen := congr_arg List.length h
        simp at hlen
        omega
      · intro hle
        have hq : 2 ≤ m / 2 := by omega
        have hmul : 2 * 3 ≤ (m / 2) * (m / 2 + 1) := Nat.mul_le_mul hq (by omega)
        omega
  · have hn_ge2 : 2 ≤ n := hn2
    rw [pluralityWithVeto_attainable_iff hn_ge2 hm (List.replicate m 1),
      ← Arithmetic.exists_strictMono_int_sum_zero_max_le_iff]
    let e : Fin (List.replicate m 1).length ≃o Fin m := Fin.castOrderIso List.length_replicate
    have hgetZ : ∀ r : Fin (List.replicate m 1).length,
        (((List.replicate m 1)[r.val] : ℕ) : ℤ) = 1 := fun r => by
      rw [List.getElem_replicate]
      rfl
    constructor
    · rintro ⟨_, _, c, hmono, hbnd, hzero, hmax⟩
      refine ⟨fun i => c (e.symm i), fun i j hij => hmono (e.symm.lt_iff_lt.mpr hij),
        fun i => hbnd (e.symm i), ?_, ?_⟩
      · calc
          (∑ i : Fin m, c (e.symm i))
              = ∑ r : Fin (List.replicate m 1).length, c r := Equiv.sum_comp e.symm.toEquiv c
          _ = ∑ r : Fin (List.replicate m 1).length,
                (((List.replicate m 1)[r.val] : ℕ) : ℤ) * c r := by
                refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [hgetZ r, one_mul]
          _ = 0 := hzero
      · calc
          (∑ i : Fin m, max (c (e.symm i)) 0)
              = ∑ r : Fin (List.replicate m 1).length, max (c r) 0 :=
                Equiv.sum_comp e.symm.toEquiv (fun r => max (c r) 0)
          _ = ∑ r : Fin (List.replicate m 1).length,
                (((List.replicate m 1)[r.val] : ℕ) : ℤ) * max (c r) 0 := by
                refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [hgetZ r, one_mul]
          _ ≤ (n : ℤ) := hmax
    · rintro ⟨c, hmono, hbnd, hzero, hmax⟩
      refine ⟨fun r => by rw [List.getElem_replicate]; decide, by simp, fun r => c (e r),
        fun i j hij => hmono (e.lt_iff_lt.mpr hij), fun r => hbnd (e r), ?_, ?_⟩
      · calc
          (∑ r : Fin (List.replicate m 1).length,
              (((List.replicate m 1)[r.val] : ℕ) : ℤ) * c (e r))
              = ∑ r : Fin (List.replicate m 1).length, c (e r) := by
                refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [hgetZ r, one_mul]
          _ = ∑ i : Fin m, c i := Equiv.sum_comp e.toEquiv c
          _ = 0 := hzero
      · calc
          (∑ r : Fin (List.replicate m 1).length,
              (((List.replicate m 1)[r.val] : ℕ) : ℤ) * max (c (e r)) 0)
              = ∑ r : Fin (List.replicate m 1).length, max (c (e r)) 0 := by
                refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [hgetZ r, one_mul]
          _ = ∑ i : Fin m, max (c i) 0 := Equiv.sum_comp e.toEquiv (fun i => max (c i) 0)
          _ ≤ (n : ℤ) := hmax

/-! ## 2. Unselected Strengthening & Boundary Companions -/

/-- **Half-approval `n ↦ n + 2` monotonicity (`2k = m`):** when `2 * k = m` (`k ≥ 1`, `n ≥ 1`),
every pattern attainable with `n` voters under `k`-approval is also attainable with `n + 2` voters. -/
theorem kApproval_half_step_two {n m k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (h2k : 2 * k = m) (L : List ℕ)
    (hatt : IsAttainablePattern n m (kApprovalWeight m k) L) :
    IsAttainablePattern (n + 2) m (kApprovalWeight m k) L := by
  have hkm : k < m := by omega
  obtain ⟨hpos, hsum, c, hmono, hle, hcsum⟩ :=
    (kApproval_attainable_iff hn hk hkm L).mp hatt
  refine (kApproval_attainable_iff (by omega) hk hkm L).mpr
    ⟨hpos, hsum, fun i => c i + 1, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only
    have := hmono hij
    omega
  · intro i
    dsimp only
    have := hle i
    omega
  · have hlsum : (∑ i : Fin L.length, L[i.val]) = m := by simp [hsum]
    calc
      (∑ i : Fin L.length, L[i.val] * (c i + 1))
          = (∑ i : Fin L.length, L[i.val] * c i) + ∑ i : Fin L.length, L[i.val] := by
            simp_rw [Nat.mul_add, Nat.mul_one, Finset.sum_add_distrib]
      _ = n * k + m := by rw [hcsum, hlsum]
      _ = n * k + 2 * k := by rw [← h2k]
      _ = (n + 2) * k := (Nat.add_mul n 2 k).symm

/-- **Plurality Frobenius obstruction at `n = m(m - 2)`:** for every `m ≥ 3`, `[1, m - 1]` has
`gcd = 1 ∣ n` yet is unattainable under plurality at `n = m * (m - 2)`. -/
theorem plurality_frobenius_obstruction {m : ℕ} (hm : 3 ≤ m) :
    List.foldr Nat.gcd 0 [1, m - 1] ∣ (m * (m - 2)) * 1 ∧
      ¬ IsAttainablePattern (m * (m - 2)) m (pluralityWeight m) [1, m - 1] := by
  refine ⟨by simp, ?_⟩
  have hn_pos : 1 ≤ m * (m - 2) := by
    have : 3 * 1 ≤ m * (m - 2) := Nat.mul_le_mul hm (by omega)
    omega
  unfold pluralityWeight
  rw [kApproval_twoLevel_one_pred_iff hn_pos (le_refl 1) (by omega : 1 < m)]
  rw [Nat.mul_one]
  have hdiv1 : (m * (m - 2)) / m = m - 2 := Nat.mul_div_right (m - 2) (by omega)
  have hlt : m * (m - 2) < (m - 1) * (m - 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hd2 : 3 + d - 2 = d + 1 := by omega
    have hd1 : 3 + d - 1 = d + 2 := by omega
    rw [hd2, hd1]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have hdiv2 : (m * (m - 2)) / (m - 1) < m - 1 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < m - 1)).mpr hlt
  omega

/-- **Quarter-square universal bound for plurality-with-veto:** for `m ≥ 3`, every electorate of
size `n ≥ m ^ 2 / 4` realizes every positive composition `L` of `m` under `pluralityWithVetoWeight m`. -/
theorem pluralityWithVeto_universal_of_quarter_sq {n m : ℕ}
    (hm : 3 ≤ m) (hn : m ^ 2 / 4 ≤ n) (L : List ℕ)
    (hpos : ∀ i : Fin L.length, 0 < L[i.val]) (hsum : L.sum = m) :
    IsAttainablePattern n m (pluralityWithVetoWeight m) L := by
  have hsq9 : 9 ≤ m ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact Nat.mul_le_mul hm hm
  have hn2 : 2 ≤ n := by omega
  have hsq_lin : 4 * (m - 1) ≤ m ^ 2 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    have hd1 : m - 1 = d + 2 := by omega
    rw [hd1, hd]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add]
    omega
  have hm_le_n : m - 1 ≤ n :=
    le_trans ((Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by rw [Nat.mul_comm]; exact hsq_lin)) hn
  refine (pluralityWithVeto_attainable_iff hn2 hm L).mpr
    ⟨hpos, hsum, Arithmetic.centeredLevelScore L,
      Arithmetic.centeredLevelScore_strictMono L hpos, ?_,
      Arithmetic.centeredLevelScore_weighted_sum_zero L, ?_⟩
  · intro r
    have hpart := Arithmetic.prefixSum_add_get_add_suffixSum L r
    have hr_pos := hpos r
    unfold Arithmetic.centeredLevelScore
    omega
  · have hpos_le :=
      le_trans (Arithmetic.centeredLevelScore_pos_weighted_sum_le L hsum) hn
    have hcast : ((∑ r : Fin L.length,
        L[r.val] * (Arithmetic.centeredLevelScore L r).toNat : ℕ) : ℤ) =
        ∑ r : Fin L.length, (L[r.val] : ℤ) * max (Arithmetic.centeredLevelScore L r) 0 := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Nat.cast_mul]
      congr 1
      omega
    rw [← hcast]
    omega

/-- **Odd-`m` matching lower bound (`m = 2q + 1`):** for `q ≥ 1` and `1 ≤ n < q(q + 1)`, the
two-level composition `[q, q + 1]` is unattainable under `pluralityWithVetoWeight (2q + 1)`. -/
theorem pluralityWithVeto_odd_universal_not_attainable {q n : ℕ}
    (hq : 1 ≤ q) (hn_pos : 1 ≤ n) (hn_lt : n < q * (q + 1)) :
    ¬ IsAttainablePattern n (2 * q + 1) (pluralityWithVetoWeight (2 * q + 1)) [q, q + 1] := by
  have hm : 3 ≤ 2 * q + 1 := by omega
  rcases eq_or_lt_of_le hn_pos with h1 | hn2
  · subst h1
    rw [pluralityWithVeto_attainable_one_iff hm [q, q + 1]]
    intro h
    have hlen := congr_arg List.length h
    simp at hlen
  · intro hatt
    obtain ⟨_, _, c, hmono, _, hzero, hmax⟩ :=
      (pluralityWithVeto_attainable_iff hn2 hm [q, q + 1]).mp hatt
    have hzero2 : (q : ℤ) * c 0 + (q + 1 : ℤ) * c 1 = 0 := by
      simpa [Fin.sum_univ_two] using hzero
    have hmax2 : (q : ℤ) * max (c 0) 0 + (q + 1 : ℤ) * max (c 1) 0 ≤ (n : ℤ) := by
      simpa [Fin.sum_univ_two] using hmax
    have htoNat : q * (c 0).toNat + (q + 1) * (c 1).toNat ≤ n := by
      have hcast : ((q * (c 0).toNat + (q + 1) * (c 1).toNat : ℕ) : ℤ) =
          (q : ℤ) * max (c 0) 0 + (q + 1 : ℤ) * max (c 1) 0 := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        have h0 : ((c 0).toNat : ℤ) = max (c 0) 0 := by omega
        have h1 : ((c 1).toNat : ℤ) = max (c 1) 0 := by omega
        rw [h0, h1]
      have hZ : ((q * (c 0).toNat + (q + 1) * (c 1).toNat : ℕ) : ℤ) ≤ (n : ℤ) := by
        rw [hcast]; exact hmax2
      omega
    have hge := Arithmetic.odd_twoLevel_centered_lower_bound hq hmono hzero2 htoNat
    omega

/-- **Neutrality of `HasWeakOrderPattern` under alternative relabeling:** any permutation
`σ : Equiv.Perm (Fin m)` maps an `L`-pattern profile `P` to a profile `fun v => σ.trans (P v)`
realizing the relabeled indifference cells `(X i).map σ.symm.toEmbedding`. -/
theorem exists_profile_relabel_cells {n m : ℕ} {w : Fin m → ℤ} {L : List ℕ}
    {P : Profile n m} {X : Fin L.length → Finset (Fin m)} {c : Fin L.length → ℤ}
    (hsc : ∀ i : Fin L.length, ∀ x ∈ X i, positionalScore w P x = c i)
    (σ : Equiv.Perm (Fin m)) :
    ∀ i : Fin L.length, ∀ y ∈ (X i).map σ.symm.toEmbedding,
      positionalScore w (fun v => σ.trans (P v)) y = c i := by
  intro i y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  have hpt : positionalScore w (fun v => σ.trans (P v)) (σ.symm x) = positionalScore w P x := by
    unfold positionalScore
    simp
  simp only [Equiv.coe_toEmbedding]
  rw [hpt, hsc i x hx]

end ScoringRange
