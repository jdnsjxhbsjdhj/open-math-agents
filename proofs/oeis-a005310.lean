import OMAStatements.S_oeis_a005310
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

open OMA.S_oeis_a005310 PowerSeries Finset

-- The coefficient-seven comparison also appears in the incumbent proof.
-- Here each factor acts by sparse convolution directly on coefficient sequences.
namespace OMA.A005310

-- Multiplication by the k-th factor, acting on a sequence of coefficients.
def multiplyFactor (k : ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ ij ∈ antidiagonal n, if ij.1 = 0 then f ij.2 else if k ∣ ij.1 then 2 * f ij.2 else 0

lemma multiply_ok (k m : ℕ) (f : ℕ → ℤ) :
    mk ((multiplyFactor k)^[m] f) = fermionicFactor k ^ m * mk f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, ← ih]
    ext n
    simp [multiplyFactor, fermionicFactor, coeff_mul]

def partialProd : ℕ → ℕ → ℤ
  | 0 => fun i => if i = 0 then 1 else 0
  | k + 1 => (multiplyFactor (k + 1))^[k] (partialProd k)

lemma partialProd_ok (k : ℕ) :
    mk (partialProd k) = ∏ j ∈ Icc 1 k, fermionicFactor j ^ (j - 1) := by
  induction k with
  | zero => ext n; simp [partialProd, coeff_one]
  | succ k ih => rw [partialProd, multiply_ok, prod_Icc_succ_top (by omega), ih]; simp [mul_comm]

end OMA.A005310

open OMA.A005310 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005310.main) := by
  intro h
  have e := congrArg (coeff 7) h
  have form : ((-1 + C (2 : ℤ) * X) * (X - 1) : PowerSeries ℤ) = 1 - 3 * X + 2 * X ^ 2 := by
    simp only [map_ofNat]; ring
  rw [form] at e
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_succ_X_mul,
    pow_succ, pow_zero, coeff_mk, coeff_C_mul, coeff_one, coeff_X,
    show (3 : PowerSeries ℤ) = C 3 by simp, show (2 : PowerSeries ℤ) = C 2 by simp] at e
  simp only [A005310, A005309, ← partialProd_ok, coeff_mk] at e
  revert e
  decide +kernel
