import OMAReductions.R_arxiv_2511_05603_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1

private theorem mem_square_iff (n p : ℕ) :
    p ∈ (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime ↔
      p.Prime ∧ p.sqrt = n := by
  rw [Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨hl, hu⟩, hp⟩
    exact ⟨hp, (Nat.eq_sqrt'.2 ⟨hl.le, hu⟩).symm⟩
  · rintro ⟨hp, hs⟩
    obtain ⟨hl, hu⟩ := Nat.eq_sqrt'.1 hs.symm
    have hne : n ^ 2 ≠ p := by
      intro he
      exact Nat.Prime.not_prime_pow le_rfl (he.symm ▸ hp)
    exact ⟨⟨lt_of_le_of_ne hl hne, hu⟩, hp⟩

private def TwoPrimes (n : ℕ) : Prop :=
  2 ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card

-- If all large intervals had at most one prime, mapping primes to their
-- square roots would bound the prime reciprocal sum by a quadratic series.
theorem arbitrarily_large_intervals (N : ℕ) : ∃ n > N, TwoPrimes n := by
  by_contra! h
  let cutoff := (N + 1) ^ 2
  let index (p : Nat.Primes) : ℕ :=
    if (p : ℕ) < cutoff then p else cutoff + (p : ℕ).sqrt
  have hinj : Function.Injective index := by
    intro p q he
    unfold index at he
    split at he <;> split at he
    · exact Nat.Primes.coe_nat_injective he
    · omega
    · omega
    · rename_i hp hq
      have hs : (q : ℕ).sqrt = (p : ℕ).sqrt := by omega
      have hn : N < (p : ℕ).sqrt := Nat.le_sqrt'.2 (le_of_not_gt hp)
      by_contra hne
      have hc : TwoPrimes (p : ℕ).sqrt := Finset.one_lt_card.2
        ⟨p, (mem_square_iff _ _).2 ⟨p.property, rfl⟩,
          q, (mem_square_iff _ _).2 ⟨q.property, hs⟩,
          fun heq => hne (Nat.Primes.coe_nat_injective heq)⟩
      exact h (p : ℕ).sqrt hn hc
  let majorant (i : ℕ) : ℝ :=
    if i < cutoff then 1 / (i : ℝ) else 1 / ((i - cutoff : ℕ) : ℝ) ^ 2
  have hsum : Summable majorant := by
    apply (summable_nat_add_iff cutoff).1
    simpa [majorant] using Real.summable_one_div_nat_pow.2 (show 1 < (2 : ℕ) by decide)
  apply Nat.Primes.not_summable_one_div
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_)
    (hsum.comp_injective hinj)
  by_cases hp : (p : ℕ) < cutoff
  · simp [Function.comp_def, index, majorant, hp]
  · have hlarge : cutoff ≤ (p : ℕ) := le_of_not_gt hp
    have hpos : 0 < (p : ℕ).sqrt := lt_of_lt_of_le (Nat.zero_lt_succ _)
      (Nat.le_sqrt'.2 hlarge)
    have hnot : ¬ cutoff + (p : ℕ).sqrt < cutoff := by omega
    have hsub : cutoff + (p : ℕ).sqrt - cutoff = (p : ℕ).sqrt := by omega
    simp only [Function.comp_def, index, majorant, hp, if_false, hnot, hsub]
    exact one_div_le_one_div_of_le (by positivity) (by
      exact_mod_cast Nat.sqrt_le' (p : ℕ))

/-- The first finite range beyond the previous reduction. -/
def H1 : Prop :=
  ∀ n : ℕ, 4096 < n → n ≤ 32768 →
    2 ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card

/-- The second finite range. -/
def H2 : Prop :=
  ∀ n : ℕ, 32768 < n → n ≤ 65536 →
    2 ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card

/-- An interval has a prime if the next interval has two primes. -/
def H3 : Prop :=
  ∀ n : ℕ, 65536 < n →
    2 ≤ ((Finset.Ioo ((n + 1) ^ 2) ((n + 2) ^ 2)).filter Nat.Prime).card →
    ∃ p : ℕ, p.Prime ∧ p.sqrt = n

/-- A prime has a distinct prime in its interval if the next interval has two primes. -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 65536 < p.sqrt →
    2 ≤ ((Finset.Ioo ((p.sqrt + 1) ^ 2) ((p.sqrt + 2) ^ 2)).filter Nat.Prime).card →
    ∃ q : ℕ, q.Prime ∧ q.sqrt = p.sqrt ∧ q ≠ p

theorem tail_iff : H3 ∧ H4 ↔ ∀ n : ℕ, 65536 < n → TwoPrimes n := by
  constructor
  · rintro ⟨hexists, hpartner⟩ n hn
    obtain ⟨m, hm, hgood⟩ := arbitrarily_large_intervals n
    refine Nat.decreasingInduction' (P := TwoPrimes) ?_ hm.le hgood
    intro k hkm hnk hnext
    have hk : 65536 < k := hn.trans_le hnk
    obtain ⟨p, hp, hpk⟩ := hexists k hk hnext
    obtain ⟨q, hq, hqp, hne⟩ := hpartner p hp (hpk.symm ▸ hk) (hpk.symm ▸ hnext)
    exact Finset.one_lt_card.mpr
      ⟨p, (mem_square_iff k p).2 ⟨hp, hpk⟩,
        q, (mem_square_iff k q).2 ⟨hq, hqp.trans hpk⟩, hne.symm⟩
  · intro hcount
    constructor
    · intro n hn _
      obtain ⟨p, hp, _, _, _⟩ := Finset.one_lt_card.mp (hcount n hn)
      exact ⟨p, (mem_square_iff n p).1 hp⟩
    · intro p hp hn _
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (hcount p.sqrt hn)
      by_cases hap : a = p
      · obtain ⟨hbp, hbs⟩ := (mem_square_iff p.sqrt b).1 hb
        exact ⟨b, hbp, hbs, by
          intro he
          exact hab (hap.trans he.symm)⟩
      · obtain ⟨haprime, hasqrt⟩ := (mem_square_iff p.sqrt a).1 ha
        exact ⟨a, haprime, hasqrt, hap⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2511_05603_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 p q hp hq hpq hthreshold hcount
  by_contra! hspan
  let n := max 4097 (p.sqrt + 1)
  have hn : 4096 < n := lt_of_lt_of_le (by decide) (le_max_left _ _)
  have hpn : p.sqrt < n :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hnq : n < q.sqrt := max_lt hthreshold hspan
  have hleft : p < n ^ 2 := Nat.sqrt_lt'.1 hpn
  have hright : (n + 1) ^ 2 ≤ q := Nat.le_sqrt'.1 hnq
  have hsub : (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime ⊆
      (Finset.Ioo p q).filter Nat.Prime := by
    intro r hr
    obtain ⟨hrange, hprime⟩ := Finset.mem_filter.1 hr
    obtain ⟨hl, hu⟩ := Finset.mem_Ioo.1 hrange
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioo.2
      ⟨hleft.trans hl, hu.trans_le hright⟩, hprime⟩
  have hlarge : 2 ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card := by
    by_cases hlow : n ≤ 32768
    · exact h1 n hn hlow
    · by_cases hmid : n ≤ 65536
      · exact h2 n (by omega) hmid
      · exact tail_iff.1 ⟨h3, h4⟩ n (by omega)
  have hle := Finset.card_le_card hsub
  omega

end OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1
