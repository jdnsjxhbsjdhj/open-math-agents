import OMAReductions.R_Kurepa_kurepa_conjecture_variants_prime_R1_H2_R2_H2_R1

/-
# Kurepa's conjecture up to 262144

The gcd of n! with the sum of the preceding factorials can only grow in
the divisibility order. Compute it at a single endpoint by binary splitting.
Each leaf groups four factors using (a+2)(a+3) = (a+1)(a+4)+2.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Kurepa.kurepa_conjecture.variants.prime.R2.H2.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Kurepa.kurepa_conjecture.variants.gcd.R1.H1.lean (via LTS Wiki)
-- Credit: @circular-reference-101 (binary splitting), @Falcury (four-term leaves and gcd extension)

namespace OMA.KurepaFour

open Finset Nat Kurepa

/-- A block of 4·2^d consecutive factors, together with the sum of its
proper prefix products, including the empty prefix. -/
def batch : ℕ → ℕ → ℕ × ℕ
  | 0, a =>
    let t := (a + 1) * (a + 4)
    (t * (t + 2), 1 + (a + 1) * (1 + (a + 2) * (a + 4)))
  | d + 1, a =>
    let x := batch d a
    let y := batch d (a + 4 * 2 ^ d)
    (x.1 * y.1, x.2 + x.1 * y.2)

theorem batch_spec (d a : ℕ) :
    batch d a = (∏ i ∈ range (4 * 2 ^ d), (a + i + 1),
      ∑ j ∈ range (4 * 2 ^ d), ∏ i ∈ range j, (a + i + 1)) := by
  induction d generalizing a with
  | zero =>
    simp only [batch, pow_zero, mul_one, show 4 = Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))) by rfl,
      sum_range_succ, prod_range_succ, prod_range_zero, sum_range_zero, Prod.mk.injEq]
    constructor <;> ring
  | succ d ih =>
    rw [batch, ih, ih, show 4 * 2 ^ (d + 1) = 4 * 2 ^ d + 4 * 2 ^ d by rw [pow_succ]; omega]
    simp only [sum_range_add, prod_range_add, mul_sum, Nat.add_assoc]

theorem certificate : Nat.gcd (batch 16 0).1 (batch 16 0).2 = 2 := by
  decide +kernel

theorem gcd_mono {m n : ℕ} (hmn : m ≤ n) :
    Nat.gcd m.factorial (left_factorial m) ∣ Nat.gcd n.factorial (left_factorial n) := by
  refine Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (factorial_dvd_factorial hmn)) ?_
  induction n, hmn using Nat.le_induction with
  | base => exact Nat.gcd_dvd_right _ _
  | succ k h ih =>
    unfold left_factorial at ih ⊢
    rw [sum_range_succ]
    exact Nat.dvd_add ih ((Nat.gcd_dvd_left _ _).trans (factorial_dvd_factorial h))

theorem batch_gcd (d : ℕ) :
    Nat.gcd (factorial (4 * 2 ^ d)) (left_factorial (4 * 2 ^ d)) =
      Nat.gcd (batch d 0).1 (batch d 0).2 := by
  rw [batch_spec]
  simp only [left_factorial, Nat.zero_add, prod_range_add_one_eq_factorial]

theorem endpoint : Nat.gcd (factorial 262144) (left_factorial 262144) = 2 := by
  rw [← show 4 * 2 ^ 16 = (262144 : ℕ) by decide]
  exact (batch_gcd 16).trans certificate

theorem gcd_two (m : ℕ) (hm : 2 ≤ m) (h : m ≤ 262144) :
    Nat.gcd m.factorial (left_factorial m) = 2 := by
  have upper := gcd_mono h
  rw [endpoint] at upper
  have lower := gcd_mono hm
  rw [show Nat.gcd (factorial 2) (left_factorial 2) = 2 by decide] at lower
  exact Nat.dvd_antisymm upper lower

theorem nonzero (m : ℕ) (hm : 2 < m) (h : m ≤ 262144) : left_factorial m % m ≠ 0 := by
  intro he
  have hd := Nat.dvd_gcd (Nat.dvd_factorial (show 0 < m by omega) le_rfl)
    (Nat.dvd_of_mod_eq_zero he)
  rw [gcd_two m (by omega) h] at hd
  exact hm.not_ge (Nat.le_of_dvd (by decide) hd)

end OMA.KurepaFour

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1_H2_R2_H2_R1.H1 := by
  intro p lo hi _
  exact OMA.KurepaFour.nonzero p (by omega) (by omega)
