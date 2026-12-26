import OMAReductions.R_oeis_a337332_R1
import Mathlib

/-!
# A division-free input for Sun's weighted congruence
Credit: @Zihanbubu. Source: Zhi-Wei Sun, https://oeis.org/A337332.
We work on H3 of the reduction by @MK-Henry.

A single polynomial residue for T squared simultaneously addresses
the integrality of T/p and its square modulo p. This avoids carrying
a quotient through the binomial sums. No occurrence of a Jacobi
symbol needs to be evaluated in this passage. The real-series
identity and the unweighted congruence are separate problems.
-/

namespace OMA.R_oeis_a337332_R1_H3_R1
open Filter Finset OMA.S_oeis_a337332
open scoped Topology

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ t c : ℤ,
    t ^ 2 ≡ (p : ℤ)^2 * c [ZMOD (p : ℤ)^3] →
    (p : ℤ) ∣ t ∧ (t / p)^2 ≡ c [ZMOD p]

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p →
    T p ^ 2 ≡ (p : ℤ)^2 * (14 * jacobiSym 3 p - jacobiSym p 3 - 12)
      [ZMOD (p : ℤ)^3]

def H3 : Prop :=
  Tendsto (fun N : ℕ => ∑ k ∈ range N,
    (4 * (k : ℝ) + 1) * (a k : ℝ) / (-48 : ℝ) ^ k)
    atTop (𝓝 (Real.sqrt (72 + 42 * Real.sqrt 3) / Real.pi))

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p →
    (p % 4 = 1 → ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 4 * y ^ 2 →
      U p ≡ (4 * x ^ 2 - 2 * p) * (-48) ^ (p - 1) [ZMOD (p : ℤ) ^ 2]) ∧
    (p % 4 = 3 → U p ≡ 0 [ZMOD (p : ℤ) ^ 2])

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a337332_R1.H3 := by
  intro lift poly series unweighted
  refine ⟨series, ?_, unweighted⟩
  intro p hp h
  obtain ⟨dv,res⟩ := lift p hp _ _ (poly p hp h)
  refine ⟨dv, res.trans ?_⟩
  have cop : Nat.Coprime 48 p := by
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd]
    intro hd
    rw [show 48 = 2^4 * 3 by decide] at hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow hd)
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) hd
      omega
  have unit : (48 : ℤ) ^ (2 * (p-1)) ≡ 1 [ZMOD p] := by
    have e := Int.natCast_modEq_iff.mpr (Nat.ModEq.pow_card_sub_one_eq_one hp cop)
    rw [mul_comm, pow_mul]
    simpa using e.pow 2
  simpa only [mul_one] using
    unit.symm.mul_left (14 * jacobiSym 3 p - jacobiSym p 3 - 12)

end OMA.R_oeis_a337332_R1_H3_R1
