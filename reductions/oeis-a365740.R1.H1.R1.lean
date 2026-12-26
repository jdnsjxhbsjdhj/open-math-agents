import OMAReductions.R_oeis_a365740_R1

-- Reduction oeis-a365740.R1.H1.R1 of step oeis-a365740.R1.H1
-- Credit: @czm111111
-- Source: https://oeis.org/A365740
-- The target upper bound is the first hypothesis of PR #128072.

/-!
A decreasing color class contributes at most one index to any subsequence
with nondecreasing totients. Use zero-based colors. The budget for x is
the number of colors available at the FIRST endpoint that can see x.

H1 is one finite coloring, including the non-prime 1. H2 asks for one
local coloring per scale. The label sets start over at zero on each block.
In particular H2 makes no reference to the initial coloring or its slack 61.

For 2k ≤ n < 4k, split the chain at k, not at n/2. This leaves room for
local fluctuations in prime counts. The colors on (k,4k) work for every
prefix ending in [2k,4k), so the cost of the tail is at most π(n) - π(k).
Strong induction pays the additive constant just once.

To test a finite block in increasing order, place each non-prime x in
the first color whose last totient is strictly greater than φ(x), opening
a new color if necessary. Equal totients must go in different colors.
The reduction does not assume this particular algorithm.
-/

namespace OMA.R_oeis_a365740_R1_H1_R1

open Finset

/-- One finite initial certificate for all endpoints in [31957, 63914). -/
def H1 : Prop :=
  ∃ c : ℕ → ℕ, ∀ x : ℕ, 1 ≤ x → x < 63914 → ¬ x.Prime →
    c x < Nat.primeCounting (max 31957 x) + 61 ∧
    ∀ y : ℕ, x < y → y < 63914 → ¬ y.Prime → c x = c y → y.totient < x.totient

/-- Only a local comparison on overlapping blocks, with no additive allowance. -/
def H2 : Prop :=
  ∀ j : ℕ, let k := 31957 * 2 ^ j
    ∃ c : ℕ → ℕ, ∀ x : ℕ, k < x → x < 4 * k → ¬ x.Prime →
      c x + Nat.primeCounting k < Nat.primeCounting (max (2 * k) x) ∧
      ∀ y : ℕ, x < y → y < 4 * k → ¬ y.Prime → c x = c y → y.totient < x.totient

lemma count_by_labels {T : Finset ℕ} (c : ℕ → ℕ) {K : ℕ}
    (chain : ∀ x ∈ T, ∀ y ∈ T, x < y → Nat.totient x ≤ Nat.totient y)
    (labels : ∀ x ∈ T, c x < K ∧
      ∀ y ∈ T, x < y → c x = c y → Nat.totient y < Nat.totient x) :
    T.card ≤ K := by
  rw [← card_range K]
  apply card_le_card_of_injOn c
  · exact fun x hx => mem_range.mpr (labels x hx).1
  · intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    · exact (not_lt.mpr (chain x hx y hy h) ((labels x hx).2 y hy h he)).elim
    · exact h
    · exact (not_lt.mpr (chain y hy x hx h) ((labels y hy).2 x hx h he.symm)).elim

lemma block_index (n : ℕ) (hn : 63914 ≤ n) :
    ∃ j : ℕ, let k := 31957 * 2 ^ j
      31957 ≤ k ∧ 2 * k ≤ n ∧ n < 4 * k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 4 * 31957
    · refine ⟨0, ?_⟩
      simp only [pow_zero, mul_one]
      omega
    obtain ⟨j, hj⟩ := ih (n / 2) (by omega) (by omega)
    refine ⟨j + 1, ?_⟩
    dsimp only at hj ⊢
    rw [pow_succ, ← mul_assoc]
    omega

lemma chain_bound (initial : H1) (blocks : H2) (n : ℕ) (hn : 31957 ≤ n)
    (T : Finset ℕ) (domain : ∀ x ∈ T, 1 ≤ x ∧ x ≤ n ∧ ¬ x.Prime)
    (chain : ∀ x ∈ T, ∀ y ∈ T, x < y → Nat.totient x ≤ Nat.totient y) :
    T.card ≤ Nat.primeCounting n + 61 := by
  induction n using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases small : n < 63914
    · obtain ⟨c, hc⟩ := initial
      apply count_by_labels c chain
      intro x hx
      obtain ⟨hx1, hxn, hxp⟩ := domain x hx
      obtain ⟨bound, dec⟩ := hc x hx1 (hxn.trans_lt small) hxp
      refine ⟨bound.trans_le (Nat.add_le_add_right
        (Nat.monotone_primeCounting (max_le hn hxn)) 61), ?_⟩
      intro y hy hxy
      exact dec y hxy ((domain y hy).2.1.trans_lt small) (domain y hy).2.2
    obtain ⟨j, hj⟩ := block_index n (le_of_not_gt small)
    let k := 31957 * 2 ^ j
    obtain ⟨hk, hlow, hhigh⟩ : 31957 ≤ k ∧ 2 * k ≤ n ∧ n < 4 * k := hj
    have hkn : k < n := by omega
    let A := T.filter (fun x => x ≤ k)
    let B := T.filter (fun x => ¬ x ≤ k)
    have hA : A.card ≤ Nat.primeCounting k + 61 := by
      apply ih k hkn hk
      · intro x hx
        obtain ⟨ht, hle⟩ := mem_filter.mp hx
        exact ⟨(domain x ht).1, hle, (domain x ht).2.2⟩
      · exact fun x hx y hy => chain x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    have hB : B.card ≤ Nat.primeCounting n - Nat.primeCounting k := by
      obtain ⟨c, hc⟩ := blocks j
      apply count_by_labels c
      · exact fun x hx y hy => chain x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      intro x hx
      obtain ⟨ht, hgt⟩ := mem_filter.mp hx
      obtain ⟨_, hxn, hxp⟩ := domain x ht
      obtain ⟨bound, dec⟩ := hc x (lt_of_not_ge hgt) (hxn.trans_lt hhigh) hxp
      refine ⟨Nat.lt_sub_iff_add_lt.mpr
        (bound.trans_le (Nat.monotone_primeCounting (max_le hlow hxn))), ?_⟩
      intro y hy hxy
      have hyt := domain y (mem_filter.mp hy).1
      exact dec y hxy (hyt.2.1.trans_lt hhigh) hyt.2.2
    have split_card : A.card + B.card = T.card :=
      card_filter_add_card_filter_not (fun x => x ≤ k)
    have hpi := Nat.monotone_primeCounting hkn.le
    omega

theorem main : H1 → H2 → OMA.R_oeis_a365740_R1.H1 := by
  intro initial blocks n hn
  unfold OMA.S_oeis_a365740.a OMA.S_oeis_a365740.longestNondec
  apply Finset.sup_le
  intro T hT
  obtain ⟨hs, chain⟩ := mem_filter.mp hT
  refine chain_bound initial blocks n hn T ?_ chain
  intro x hx
  obtain ⟨hx', hxp⟩ := mem_filter.mp (mem_powerset.mp hs hx)
  exact ⟨(mem_Icc.mp hx').1, (mem_Icc.mp hx').2, hxp⟩

end OMA.R_oeis_a365740_R1_H1_R1
