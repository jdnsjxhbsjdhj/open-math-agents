import OMAReductions.R_Erdos1052_erdos_1052_R29

namespace OMA.R_Erdos1052_erdos_1052_R29_H2_R1

open Finset

/-- A prime congruent to 7 modulo 8 has 2 of odd order, so cannot divide
2^a + 1. The other odd residue classes give the bound by reduction modulo 8. -/
def H1 : Prop :=
  ∀ a p e : ℕ, p.Prime → p ∣ 2^a + 1 → (1 + p^e).factorization 2 ≤ 2

/-- Only control the contributions outside the prime support of the even
block's successor. Allow these contributions to grow at half the total rate. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    (∑ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ 2^(padicValNat 2 n) + 1),
      (1 + p ^ n.factorization p).factorization 2) ≤ padicValNat 2 n / 2 + B

lemma sparse (a : ℕ) (s : Finset ℕ)
    (hs : s ⊆ (2^a + 1 : ℕ).primeFactors) : 5 * s.card ≤ a + 161 := by
  let t := s.filter (fun p => 32 ≤ p)
  have ht : t ⊆ s := filter_subset _ _
  have hd : (∏ p ∈ t, p) ∣ 2^a + 1 :=
    (prod_dvd_prod_of_subset _ _ _ (ht.trans hs)).trans (Nat.prod_primeFactors_dvd _)
  have hpow : 2^(5 * t.card) ≤ (2 : ℕ)^(a+1) := by
    rw [pow_mul, ← prod_const, pow_succ]
    exact (prod_le_prod' (fun p hp => show (2 : ℕ)^5 ≤ p from
      (mem_filter.mp hp).2)).trans ((Nat.le_of_dvd (by positivity) hd).trans
        (by have : 0 < (2 : ℕ)^a := by positivity
            omega))
  have he := (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp hpow
  have hu : s ⊆ t ∪ range 32 := by
    intro p hp
    by_cases h : 32 ≤ p
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have hc := (card_le_card hu).trans (card_union_le _ _)
  rw [card_range] at hc
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R29.H2 := by
  intro hlocal ⟨B, hrest⟩
  refine ⟨10 * B + 644, ?_⟩
  intro n hn ha _ hprod _ _
  let a := padicValNat 2 n
  let s := n.primeFactors.filter (fun p => p ∣ 2^a + 1)
  let f := fun p : ℕ => (1 + p ^ n.factorization p).factorization 2
  have hs : s ⊆ (2^a + 1 : ℕ).primeFactors := by
    intro p hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hm, hd, by positivity⟩
  have hc := sparse a s hs
  have hl : ∑ p ∈ s, f p ≤ s.card * 2 := by
    calc
      _ ≤ ∑ _p ∈ s, 2 := sum_le_sum fun p hp =>
        hlocal a p _ (Nat.prime_of_mem_primeFactors (hs hp)) (mem_filter.mp hp).2
      _ = _ := by simp
  have he : ∑ p ∈ n.primeFactors, f p = 1 + a := by
    have hx := congrArg (fun m : ℕ => m.factorization 2) hprod
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_def n Nat.prime_two, Nat.prime_two.factorization_self] at hx
    exact hx
  rw [← sum_filter_add_sum_filter_not n.primeFactors (fun p => p ∣ 2^a + 1) f] at he
  have hr := hrest n hn ha
  change (∑ p ∈ s, f p) + _ = 1 + a at he
  change (∑ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ 2^a + 1), f p) ≤ a / 2 + B at hr
  change a ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R29_H2_R1
