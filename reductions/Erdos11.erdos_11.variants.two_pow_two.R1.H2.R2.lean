import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1

namespace OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H2_R2

/- Index the positive exponents by i + 1. The orders of 2 modulo 9, 25 and 49
are 6, 20 and 21. Each square therefore strikes at most one residue class
of indices. The remaining estimate only concerns primes at least 11. -/

/-- Periodic sieve bound, obtainable by spacing the hits for each modulus. -/
def H1 : Prop :=
  ∀ (n L : ℕ) (s : Finset ℕ), s ⊆ Finset.range L →
    (∀ i ∈ s, n % 9 = 2 ^ (i + 1) % 9 ∨ n % 25 = 2 ^ (i + 1) % 25 ∨
      n % 49 = 2 ^ (i + 1) % 49) →
    s.card ≤ (L + 5) / 6 + (L + 19) / 20 + (L + 20) / 21

/-- Open large-prime estimate on a dyadic interval. -/
def H2 : Prop :=
  ∀ (n L : ℕ), n % 8 = 5 → 5 ≤ L → 2 ^ L ≤ n → n < 2 ^ (L + 1) →
    ∀ s : Finset ℕ, s ⊆ Finset.range L →
      (∀ i ∈ s, ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p * p ∣ n - 2 ^ (i + 1)) →
      3 * s.card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1.H2 := by
  classical
  intro small large n hn
  by_cases low : n < 32
  · have h : n = 5 ∨ n = 13 ∨ n = 21 ∨ n = 29 := by omega
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨3, 1, (Nat.Prime.prime (by decide)).squarefree, rfl⟩
    · exact ⟨11, 1, (Nat.Prime.prime (by decide)).squarefree, rfl⟩
    · exact ⟨19, 1, (Nat.Prime.prime (by decide)).squarefree, rfl⟩
    · exact ⟨13, 4, (Nat.Prime.prime (by decide)).squarefree, rfl⟩
  let L := Nat.log 2 n
  have lower : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have upper : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hL : 5 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega)
  let s := (Finset.range L).filter fun i =>
    n % 9 = 2 ^ (i + 1) % 9 ∨ n % 25 = 2 ^ (i + 1) % 25 ∨ n % 49 = 2 ^ (i + 1) % 49
  have hs := small n L s (Finset.filter_subset _ _) fun i hi => (Finset.mem_filter.mp hi).2
  by_contra fail
  have ht := large n L hn hL lower upper (Finset.range L \ s) Finset.sdiff_subset
  refine absurd (ht ?_) ?_
  · intro i hi
    obtain ⟨hir, his⟩ := Finset.mem_sdiff.mp hi
    have bound : 2 ^ (i + 1) ≤ n :=
      le_trans (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hir)) lower
    have bad : ¬ Squarefree (n - 2 ^ (i + 1)) :=
      fun h => fail ⟨_, i + 1, h, (Nat.sub_add_cancel bound).symm⟩
    rw [Nat.squarefree_iff_prime_squarefree] at bad
    push Not at bad
    obtain ⟨p, hp, hd⟩ := bad
    refine ⟨p, hp, ?_, hd⟩
    have eq : n % (p * p) = 2 ^ (i + 1) % (p * p) :=
      (Nat.modEq_iff_dvd' bound).mpr hd |>.symm
    by_contra! hlt
    have cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      interval_cases p <;> revert hp <;> decide
    apply his
    refine Finset.mem_filter.mpr ⟨hir, ?_⟩
    rcases cases with rfl | rfl | rfl | rfl
    · rw [pow_succ] at eq
      omega
    · exact Or.inl eq
    · exact Or.inr (Or.inl eq)
    · exact Or.inr (Or.inr eq)
  · rw [Finset.card_sdiff_of_subset (show s ⊆ Finset.range L from Finset.filter_subset _ _),
      Finset.card_range]
    omega

end OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H2_R2
