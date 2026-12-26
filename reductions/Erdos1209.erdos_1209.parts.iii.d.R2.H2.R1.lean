import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_d_R2

namespace OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2_H2_R1

/-- Local lifting step. Squaring the Fermat congruence gives exponent
2^(k+1), which divides p-1 by the order of 2 modulo p. -/
def H1 : Prop :=
  ∀ k p : ℕ, p.Prime → p ^ 2 ∣ Nat.fermatNumber k →
    p ^ 2 ∣ 2 ^ (p - 1) - 1

/-- The deficit in the count of base-two Wieferich prime factors of
2^(2^N) - 1 relative to N is unbounded. Each prime is counted once. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ,
    ((2 ^ (2 ^ N) - 1 : ℕ).primeFactors.filter
      (fun p : ℕ => p ^ 2 ∣ 2 ^ (p - 1) - 1)).card + B < N

theorem main : H1 → H2 → OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2.H2 := by
  intro lift sparse _
  let K : Set ℕ := {k | ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ Nat.fermatNumber k}
  refine ⟨1, K, ?_, fun k hk p hp => ?_⟩
  · intro hfin
    obtain ⟨b, hb⟩ := hfin.bddAbove
    obtain ⟨N, hN⟩ := sparse (b + 1)
    have bad : ∀ k : ℕ, ∃ p : ℕ, b < k →
        p.Prime ∧ p ^ 2 ∣ Nat.fermatNumber k := by
      intro k
      by_cases hk : b < k
      · have hn : k ∉ K := fun h => hk.not_ge (hb h)
        simp only [K, Set.mem_setOf_eq] at hn
        push Not at hn
        obtain ⟨p, hp, hd⟩ := hn
        exact ⟨p, fun _ => ⟨hp, hd⟩⟩
      · exact ⟨0, fun h => (hk h).elim⟩
    choose f hf using bad
    let S := (2 ^ (2 ^ N) - 1 : ℕ).primeFactors.filter
      (fun p : ℕ => p ^ 2 ∣ 2 ^ (p - 1) - 1)
    have factor : ∀ k : ℕ, b < k → f k ∣ Nat.fermatNumber k :=
      fun k hk => dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (hf k hk).2
    have bound : (Finset.Ico (b+1) N).card ≤ S.card := by
      apply Finset.card_le_card_of_injOn f
      · intro k hk
        obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hk
        obtain ⟨hp, hd⟩ := hf k lo
        refine Finset.mem_filter.mpr ⟨?_, lift k _ hp hd⟩
        have he : (2 ^ (2 ^ N) - 1 : ℕ) = ∏ i ∈ Finset.range N, Nat.fermatNumber i := by
          rw [Nat.prod_fermatNumber, Nat.fermatNumber]
          omega
        rw [he]
        refine Nat.mem_primeFactors.mpr ⟨hp, (factor k lo).trans
          (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)), ?_⟩
        exact Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt
          (lt_trans (by decide : 0 < 2) (Nat.two_lt_fermatNumber i))
      · intro i hi j hj hij
        have li := (Finset.mem_Ico.mp hi).1
        have lj := (Finset.mem_Ico.mp hj).1
        by_contra hne
        exact (hf i li).1.ne_one (Nat.eq_one_of_dvd_coprimes
          (Nat.coprime_fermatNumber_fermatNumber hne) (factor i li) (hij.symm ▸ factor j lj))
    rw [Nat.card_Ico] at bound
    change S.card + (b + 1) < N at hN
    omega
  · rw [Nat.add_comm]
    exact hk p hp

end OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2_H2_R1
