import OMAReductions.R_Erdos1052_erdos_1052_R41

namespace OMA.R_Erdos1052_erdos_1052_R41_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R41

/-- Elementary cancellation. Since t is even, t+1 is coprime to 2t.
The common scale d is half the deficit of s from 2m. -/
def H1 : Prop :=
  ∀ t m s : ℕ, 0 < m → 2 ∣ t → (1 + t) * s = 2 * (t * m) →
    ∃ d : ℕ, 0 < d ∧ m = (1 + t) * d ∧ s = 2 * t * d

/-- Uniform relative deficiency for odd integers whose positive half-deficit
divides the integer and whose unitary divisor sum is divisible by 32.
The quotient by the half-deficit need not be one more than a power of two. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ m d : ℕ, Odd m → 0 < d → d ∣ m →
    32 ∣ (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) → (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) + 2 * d = 2 * m → m ≤ C * d

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R41.H2 := by
  rintro cancel ⟨C, gap⟩
  refine ⟨C, ?_⟩
  intro n hn ha bal _
  have hn0 : n ≠ 0 := hn.2.ne'
  rw [← Nat.factorization_def n Nat.prime_two] at ha ⊢
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  let S := n.primeFactors.erase 2
  have sub : S ⊆ n.primeFactors := erase_subset _ _
  let m := ∏ p ∈ S, p ^ n.factorization p
  have hm : 0 < m := Nat.pos_of_ne_zero (ppart_ne_zero sub)
  have factors : m.primeFactors = S := primeFactors_ppart sub
  have odd : Odd m := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro hd
    have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hm.ne'⟩
    rw [factors] at hmem
    exact (notMem_erase _ _) hmem
  have hs : (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) = ∏ p ∈ S, (1 + p ^ n.factorization p) := by
    rw [factors]
    refine prod_congr rfl fun p hp => ?_
    have he : m.factorization p = n.factorization p := by
      rw [show m = ∏ q ∈ S, q ^ n.factorization q from rfl, factorization_ppart sub, if_pos hp]
    rw [he]
  let t := 2 ^ n.factorization 2
  have splitN : t * m = n := by
    exact (mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) htwo).trans
      (prod_primeFactors_pow_self hn0)
  have eqn : (1 + t) * (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) = 2 * (t * m) := by
    rw [splitN, hs]
    exact (mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) htwo).trans bal
  have ht : 16 ∣ t := pow_dvd_pow 2 ha
  obtain ⟨d, hd, hmd, hsd⟩ := cancel t m _ hm (dvd_trans (by decide : 2 ∣ 16) ht) eqn
  have div32 : 32 ∣ (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) := by
    rw [hsd]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 2 ht) d
  have deficit : (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) + 2 * d = 2 * m := by
    rw [hsd, hmd]
    ring
  have bound := gap m d odd hd (by rw [hmd]; exact dvd_mul_left _ _) div32 deficit
  rw [hmd] at bound
  have lim : 1 + t ≤ C := Nat.le_of_mul_le_mul_right bound hd
  have grow : n.factorization 2 < t := Nat.lt_two_pow_self
  omega

end OMA.R_Erdos1052_erdos_1052_R41_H2_R1
