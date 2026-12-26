import OMAReductions.R_oeis_a238444_R1_H2_R1_H2_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a238444.R1.H2.R1.H2.R1 at A = 5.
  For every 3 < A ≤ 5, N = 5 has no prime p in Ioc 5 10 with p % 4 = 1 and 5 ≤ p,
  so the filtered set is empty and 2 * 0 ≤ primes.card. The leftover is every A > 5.
-/

namespace OMA.R_oeis_a238444_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ A : ℕ, 3 < A → A ≤ 5 → ∃ N ≥ A,
    let primes := (Finset.Ioc N (2 * N)).filter fun p => p.Prime ∧ p % 4 = 1 ∧ 5 ≤ p
    2 * (primes.filter fun p => ∃ i ∈ Finset.Icc 2 (p / 2), (i.factorial : ZMod p) = -1).card ≤
      primes.card

def H2 : Prop :=
  ∀ A : ℕ, 5 < A → ∃ N ≥ A,
    let primes := (Finset.Ioc N (2 * N)).filter fun p => p.Prime ∧ p % 4 = 1 ∧ 5 ≤ p
    2 * (primes.filter fun p => ∃ i ∈ Finset.Icc 2 (p / 2), (i.factorial : ZMod p) = -1).card ≤
      primes.card

theorem H1_holds : H1 := by
  intro A hlo hhi
  refine ⟨5, by omega, ?_⟩
  dsimp only
  have hempty : ((Finset.Ioc 5 (2 * 5)).filter fun p => p.Prime ∧ p % 4 = 1 ∧ 5 ≤ p) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hlo', hhi'⟩, hpr, hmod, h5⟩ := hp
    have hc : p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact absurd hpr (by decide)
    · omega
    · exact absurd hpr (by decide)
    · exact absurd hpr (by decide)
    · exact absurd hpr (by decide)
  rw [hempty]
  simp

theorem main : H1 → H2 → OMA.R_oeis_a238444_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 A hlo
  by_cases hle : A ≤ 5
  · exact h1 A hlo hle
  · exact h2 A (by omega)

end OMA.R_oeis_a238444_R1_H2_R1_H2_R1_H2_R1
