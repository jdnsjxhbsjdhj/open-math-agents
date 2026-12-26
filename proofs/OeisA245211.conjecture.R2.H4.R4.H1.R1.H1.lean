import OMAReductions.R_OeisA245211_conjecture_R2_H4_R4_H1_R1

-- Step OeisA245211.conjecture.R2.H4.R4.H1.R1.H1: hypothesis H1 of reduction OeisA245211.conjecture.R2.H4.R4.H1.R1
-- Credit: @meat-daemon-404
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 300 → ¬ Squarefree n →     (∀ p ∈ n.primeFactors, n.factorization p % 4 = 0 ∨ n.factorization p % 4 = 1) →     (∃ p ∈ n.primeFactors, n.factorization p % 4 = 1) → OeisA245211.a n ≠ n

-- The summand at n / p suffices for every n divisible by 2^4 or 3^4.
lemma A245211Small.cofactor {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hsmall : p < 4) (hpow : p ^ 4 ∣ n) : n < OeisA245211.a n := by
  obtain ⟨m, hm⟩ := hpow
  let d := p ^ 3 * m
  have h : n = d * p := by rw [hm]; unfold d; ring
  have hd : 0 < d := Nat.pos_of_ne_zero fun hz => by rw [h, hz, zero_mul] at hn; omega
  have hmem : d ∈ n.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨p, h⟩, ?_⟩
    rw [h]
    exact (mul_one d).symm.trans_lt (Nat.mul_lt_mul_of_pos_left hp.one_lt hd)
  have hcard : 4 ≤ d.divisors.card := by
    have hsub := Nat.divisors_subset_of_dvd hd.ne' (show p ^ 3 ∣ d from ⟨m, rfl⟩)
    simpa only [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      using Finset.card_le_card hsub
  calc
    n = d * p := h
    _ < d * d.divisors.card := Nat.mul_lt_mul_of_pos_left (hsmall.trans_le hcard) hd
    _ ≤ OeisA245211.a n := Finset.single_le_sum
      (f := fun x : ℕ => x * x.divisors.card) (fun _ _ => Nat.zero_le _) hmem

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H4_R4_H1_R1.H1 := by
  intro n hn hmax hns hres _
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push Not at hns
  obtain ⟨p, hp, hd⟩ := hns
  have hmem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_mul_right p p) hd, hn.ne'⟩
  have htwo : 2 ≤ n.factorization p :=
    (hp.pow_dvd_iff_le_factorization hn.ne').mp (by rwa [pow_two])
  have hfour : p ^ 4 ∣ n := by
    apply (hp.pow_dvd_iff_le_factorization hn.ne').mpr
    have := hres p hmem
    omega
  have hsmall : p < 4 := by
    have hne : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
    have hbound := (Nat.le_of_dvd hn hfour).trans hmax
    by_contra! h
    have := Nat.pow_le_pow_left (show 5 ≤ p by omega) 4
    omega
  exact (A245211Small.cofactor hn hp hsmall hfour).ne'
