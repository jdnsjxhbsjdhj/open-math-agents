import OMAReductions.R_Erdos386_erdos_386_variants_two_R1

namespace OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R2

open Finset

/-- Local divisibility at distinct primes combines without loss of multiplicity. -/
def H1 : Prop :=
  ∀ (s : Finset ℕ) (m : ℕ), (∀ i ∈ s, Nat.nth Nat.Prime i ∣ m) →
    (∏ i ∈ s, Nat.nth Nat.Prime i) ∣ m

/-- Seek a small positive simultaneous root of X(2X ± 1) modulo the
primes in a block. The same sign is used throughout the block, but the
vanishing factor can vary with the prime. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ p q x y : ℕ,
    B ≤ x ∧ (y = 2 * x + 1 ∨ y + 1 = 2 * x) ∧
    x ^ 2 + x ≤ (∏ i ∈ Ico p q, Nat.nth Nat.Prime i) ∧
    ∀ i ∈ Ico p q, Nat.nth Nat.Prime i ∣ x ∨ Nat.nth Nat.Prime i ∣ y

section Proof

theorem combine : H1 := by
  intro s m
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro h
    rw [prod_insert ha]
    have hc : Nat.Coprime (Nat.nth Nat.Prime a) (∏ i ∈ s, Nat.nth Nat.Prime i) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro i hi
      apply (Nat.coprime_primes (Nat.prime_nth_prime a) (Nat.prime_nth_prime i)).mpr
      intro he
      exact ha (((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he).symm ▸ hi)
    exact hc.mul_dvd_of_dvd_of_dvd (h a (mem_insert_self _ _))
      (ih fun i hi => h i (mem_insert_of_mem hi))

theorem main : H1 → H2 → OMA.R_Erdos386_erdos_386_variants_two_R1.H2 := by
  intro joinRoots smallRoot B
  obtain ⟨p, q, x, y, hx, hs, hsize, hlocal⟩ := smallRoot (B + 6)
  let P := ∏ i ∈ Ico p q, Nat.nth Nat.Prime i
  change x ^ 2 + x ≤ P at hsize
  have hd : P ∣ x * y := by
    apply joinRoots
    intro i hi
    exact (hlocal i hi).elim (fun h => dvd_mul_of_dvd_left h _)
      (fun h => dvd_mul_of_dvd_right h _)
  -- The positive multiple lies strictly below twice the modulus.
  have hpos : 0 < x * y := Nat.mul_pos (by omega) (by omega)
  have hlt : x * y < 2 * P := by
    have hy : y ≤ 2 * x + 1 := by omega
    nlinarith [Nat.mul_le_mul_left x hy]
  obtain ⟨k, hk⟩ := hd
  have hk1 : k = 1 := by
    by_cases h : k = 0
    · simp [h] at hk
      omega
    by_contra hn
    have := Nat.mul_le_mul_left P (show 2 ≤ k by omega)
    nlinarith
  have he : P = x * y := by simpa [hk1] using hk.symm
  refine ⟨p, q, ?_⟩
  change B ≤ P ∧ 6 ≤ P ∧ IsSquare (8 * P + 1)
  refine ⟨by omega, by omega, x * 2 + y, ?_⟩
  rw [he]
  rcases hs with h | h <;> nlinarith [congrArg (fun z : ℕ => z ^ 2) h]

end Proof

end OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R2
