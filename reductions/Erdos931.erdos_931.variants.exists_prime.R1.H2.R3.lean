import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R1
import Mathlib.NumberTheory.Bertrand

namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R3

open Finset

/-- Prime support of a positive block can be tested one entry at a time. -/
def H1 : Prop :=
  ∀ n k p : ℕ, p.Prime →
    (p ∈ (∏ i ∈ Icc 1 k, (n + i)).primeFactors ↔
      ∃ i ∈ Icc 1 k, p ∣ n + i)

/-- Only the six entries facing the gap are tested. For each prime divisor
of an entry, the interval of possible distances to the opposite block
must contain a multiple of that prime. -/
def H2 : Prop :=
  ∀ x a b g : ℕ, 3 ≤ b → b ≤ a → a + g + b < x →
    (∀ t : ℕ, t < 3 → ∀ p : ℕ, p.Prime → p ∣ x + a - t →
      ∃ d : ℕ, g + t < d ∧ d ≤ g + t + b ∧ p ∣ d) →
    (∀ t : ℕ, t < 3 → ∀ p : ℕ, p.Prime → p ∣ x + a + g + 1 + t →
      ∃ d : ℕ, g + t < d ∧ d ≤ g + t + a ∧ p ∣ d) →
    ∃ q : ℕ, x ≤ q ∧ q ≤ x + a + g + b ∧ q.Prime

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_variants_exists_prime_R1.H2 := by
  intro entry six a b x y hba hb hxy gap _ heq
  have hx : x ≠ 0 := by
    intro h
    exact gap 2 (by omega) (by omega) Nat.prime_two
  obtain ⟨r, hr, hxr, hrx⟩ := Nat.exists_prime_lt_and_le_two_mul x hx
  have hshort : y + b < r := by
    by_contra! h
    exact gap r hxr.le h hr
  let g := y - (x + a)
  have transfer (p : ℕ) (hp : p.Prime) :
      (∃ i ∈ Icc 1 a, p ∣ x + i) ↔ (∃ j ∈ Icc 1 b, p ∣ y + j) := by
    rw [← entry x a p hp, ← entry y b p hp, heq]
  suffices ∃ q : ℕ, x ≤ q ∧ q ≤ x + a + g + b ∧ q.Prime by
    obtain ⟨q, hq, hq', hp⟩ := this
    exact gap q hq (by omega) hp
  apply six x a b g hb hba (by omega)
  · intro t ht p hp hd
    have hi : a - t ∈ Icc 1 a := mem_Icc.mpr (by omega)
    rw [show x + a - t = x + (a - t) by omega] at hd
    obtain ⟨j, hj, hjp⟩ := (transfer p hp).mp ⟨a - t, hi, hd⟩
    obtain ⟨_, _⟩ := mem_Icc.mp hj
    exact ⟨y + j - (x + (a - t)), by omega, by omega, Nat.dvd_sub hjp hd⟩
  · intro t ht p hp hd
    have hj : 1 + t ∈ Icc 1 b := mem_Icc.mpr (by omega)
    rw [show x + a + g + 1 + t = y + (1 + t) by omega] at hd
    obtain ⟨i, hi, hip⟩ := (transfer p hp).mpr ⟨1 + t, hj, hd⟩
    obtain ⟨_, _⟩ := mem_Icc.mp hi
    exact ⟨y + (1 + t) - (x + i), by omega, by omega, Nat.dvd_sub hd hip⟩

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R3
