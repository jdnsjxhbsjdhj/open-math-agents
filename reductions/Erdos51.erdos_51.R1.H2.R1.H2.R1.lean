import OMAReductions.R_Erdos51_erdos_51_R1_H2_R1

namespace OMA.R_Erdos51_erdos_51_R1_H2_R1_H2_R1

open scoped BigOperators Nat

/-- Multiplying a squarefree base by a number supported on its primes
scales the shifted prime product by that number. -/
def H1 : Prop :=
  ∀ b t : ℕ, Squarefree b → 0 < t → t.primeFactors ⊆ b.primeFactors →
    φ (b * t) = t * ∏ q ∈ b.primeFactors, (q - 1)

/-- Construct a number A for which no product of distinct shifted primes
with q ≡ 1 mod p can divide A and exhaust its p-part, for each required p.
Only primes q ≤ A + 1 can occur in such a product. -/
def H2 : Prop :=
  ∀ d : ℕ, Squarefree d →
    ∃ b t : ℕ, Squarefree b ∧ 0 < t ∧ t.primeFactors ⊆ b.primeFactors ∧
      ∀ p ∈ d.primeFactors, ∀ S : Finset ℕ,
        (∀ q ∈ S, Nat.Prime q ∧ p ∣ q - 1) →
        ∀ u : ℕ, t * (∏ q ∈ b.primeFactors, (q - 1)) =
          u * (∏ q ∈ S, (q - 1)) → p ∣ u

theorem main : H1 → H2 → OMA.R_Erdos51_erdos_51_R1_H2_R1.H2 := by
  intro h1 h2 d hd
  obtain ⟨b, t, hb, ht, hsub, havoid⟩ := h2 d hd
  have hn := Nat.mul_pos (Nat.pos_of_ne_zero hb.ne_zero) ht
  refine ⟨b * t, hn, ?_⟩
  intro k hk
  have hk0 : k ≠ 0 := (Nat.totient_pos.mp (hk.symm ▸ Nat.totient_pos.mpr hn)).ne'
  rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.prod_primeFactors_dvd_iff hk0]
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  let S := k.primeFactors.filter (fun q => p ∣ q - 1)
  let T := k.primeFactors.filter (fun q => ¬ p ∣ q - 1)
  have hS : ∀ q ∈ S, Nat.Prime q ∧ p ∣ q - 1 := by
    intro q hq
    obtain ⟨h, h'⟩ := Finset.mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors h, h'⟩
  have hsplit : (∏ q ∈ T, (q - 1)) * (∏ q ∈ S, (q - 1)) =
      ∏ q ∈ k.primeFactors, (q - 1) := by
    rw [mul_comm]
    exact Finset.prod_filter_mul_prod_filter_not _ (fun q => p ∣ q - 1) _
  have hu := havoid p hp S hS
    ((k / ∏ q ∈ k.primeFactors, q) * ∏ q ∈ T, (q - 1)) (by
      rw [← h1 b t hb ht hsub, ← hk, mul_assoc, hsplit]
      exact Nat.totient_eq_div_primeFactors_mul k)
  refine Nat.mem_primeFactors.mpr ⟨hprime, ?_, hk0⟩
  rcases hprime.dvd_mul.mp hu with h | h
  · exact h.trans (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd k))
  · obtain ⟨q, hq, hdq⟩ := (hprime.prime.dvd_finsetProd_iff _).mp h
    exact False.elim ((Finset.mem_filter.mp hq).2 hdq)

end OMA.R_Erdos51_erdos_51_R1_H2_R1_H2_R1
