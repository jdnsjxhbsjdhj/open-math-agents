import OMAReductions.R_Erdos1052_erdos_1052_R12_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R12_H3_R1_H2_R1

open Finset

-- Fixed-length rational product lemma. Ordering the entries bounds the
-- smallest by comparing 2 with (1 + 1/min)^k. After removing it, iterate
-- with the remaining rational target, which exceeds one for a nonempty tail.
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ (s : Finset ℕ) (x : ℕ → ℕ), s.card ≤ k →
    (∀ i ∈ s, 0 < x i) →
    (∏ i ∈ s, (1 + x i)) = 2 * ∏ i ∈ s, x i →
    (∏ i ∈ s, x i) ≤ B

-- Only the number of prime blocks needs control, restricted to odd
-- support sizes and with a uniform residue condition including the dyadic block.
def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, 0 < n → 55 ≤ n.primeFactors.card →
    Odd n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p ^ n.factorization p % 3 = 1) →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    n.primeFactors.card ≤ k

lemma odd_support (s : Finset ℕ) (x : ℕ → ℕ)
    (hx : ∀ i ∈ s, x i % 3 = 1)
    (he : (∏ i ∈ s, (1 + x i)) = 2 * ∏ i ∈ s, x i) : Odd s.card := by
  have h : ∀ i ∈ s, (x i : ZMod 3) = 1 := by
    intro i hi
    rw [← ZMod.natCast_mod (x i) 3, hx i hi, Nat.cast_one]
  have e := congrArg (fun a : ℕ => (a : ZMod 3)) he
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at e
  rw [prod_congr rfl (g := fun _ => (2 : ZMod 3)) (by
        intro i hi
        rw [h i hi, one_add_one_eq_two]),
      prod_congr rfl (g := fun _ => (1 : ZMod 3)) h,
      prod_const, prod_const, one_pow, mul_one] at e
  rcases Nat.even_or_odd s.card with ⟨m, hm⟩ | ho
  · rw [hm, ← two_mul, pow_mul, show (2 : ZMod 3)^2 = 1 by decide, one_pow] at e
    exact absurd e (by decide)
  · exact ho

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R12_H3_R1.H2 := by
  rintro h1 ⟨k, hk⟩
  obtain ⟨B, hB⟩ := h1 k
  apply (Set.finite_Iic B).subset
  rintro n ⟨⟨hn, he⟩, _, _, ha, hc, hr, _, _⟩
  have hx : ∀ p ∈ n.primeFactors, p ^ n.factorization p % 3 = 1 := by
    intro p hp
    by_cases h : p = 2
    · subst p
      obtain ⟨m, hm⟩ := ha
      rw [Nat.factorization_def n Nat.prime_two, hm, ← two_mul, pow_mul,
        Nat.pow_mod, show 2 ^ 2 % 3 = 1 by decide, one_pow]
      decide
    · have := (hr p (mem_erase.mpr ⟨h, hp⟩)).2
      omega
  have hself := OMA.R_Erdos1052_erdos_1052_R12.prod_primeFactors_pow_self hn.ne'
  have eqn := he.trans (congrArg (2 * ·) hself.symm)
  have ho := odd_support n.primeFactors (fun p => p ^ n.factorization p) hx eqn
  have h55 : 55 ≤ n.primeFactors.card := by
    obtain ⟨m, hm⟩ := ho
    omega
  have hb := hB n.primeFactors (fun p => p ^ n.factorization p)
    (hk n hn h55 ho hx he) (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) eqn
  rw [hself] at hb
  exact hb

end OMA.R_Erdos1052_erdos_1052_R12_H3_R1_H2_R1
