import OMAStatements.S_oeis_a284024

/-!
# A284024 from one firing every eight steps

Write b(t) for the bit at (1,0). Three tasks have different roles.

* H1 is local in time. For each coefficient the only possible obstruction
  is a missed firing among at most four times in the previous 15 generations,
  counting the current one. This includes the initial coefficients and
  subsumes the finite check through degree 2048.
* H2 is a local rule for interpolating between firings eight steps apart.
  The pattern ON, OFF, ON at spacing four is impossible at odd times.
* H3 is the remaining dynamical question. It asks for a single bit at
  one generation out of eight, starting at time 2045.

H1 and H2 have separate local Lean proofs. For H1, the axis decomposition
gives the odd residual 10 (J(n) - 10^8 J(n-8)) with J(n) = b(n) - b(n-4).
It vanishes at even indices by pairing. For H2 the argument is a finite
Boolean proof in the square of radius eight. Neither relies on H3.

-- Credit: @ipt01titus
The coefficient expansion follows the model_spec argument of @NOELOO6.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91579942f5eaac752cad4b42c53a8268cb63bc9d/reductions/oeis-a284024.R1.lean#L690-L710 (via LTS Wiki)
-/

namespace OMA.R_oeis_a284024_R2
open OMA.S_oeis_a284024 (a cell)
open PowerSeries

def H1 : Prop :=
  ∀ n : ℕ, (∀ t : ℕ, 2049 ≤ t → t ≤ n → n ≤ t+14 → t%4=1 → cell 782 t 1 0 = true) →
    coeff n (PowerSeries.mk (fun n => (a n : ℚ)) * (100000000 * X ^ 11 - 100000000 * X ^ 10 + 100000000 * X ^ 9 - 100000000 * X ^ 8 - X ^ 3 + X ^ 2 - X + 1 : PowerSeries ℚ)) =
    coeff n (1000000000000 * X ^ 32 + 1010000000000 * X ^ 30 + 10000000000 * X ^ 28 + 101000000000 * X ^ 27 - 10000000000 * X ^ 26 + 99000000000 * X ^ 25 - 1000100010000 * X ^ 24 - 101000000000 * X ^ 23 - 990100010100 * X ^ 22 - 101000000000 * X ^ 21 - 9900000100 * X ^ 20 - 1010 * X ^ 19 - 9999999900 * X ^ 18 + 989999010 * X ^ 17 - 99990000 * X ^ 16 - 98990 * X ^ 15 - 990100 * X ^ 14 - 100000 * X ^ 13 - 10000 * X ^ 12 - 9900010 * X ^ 11 - 10000 * X ^ 10 + 9999990 * X ^ 9 + 100 * X ^ 8 + 9999010 * X ^ 7 + 1010000 * X ^ 6 + 101000 * X ^ 5 + 10000 * X ^ 4 + 1000 * X ^ 3 + 101 * X ^ 2 + 10 * X + 1 : PowerSeries ℚ)

def H2 : Prop :=
  ∀ n : ℕ, 37 ≤ n → n%2=1 → cell 782 n 1 0 = true →
    cell 782 (n+8) 1 0 = true → cell 782 (n+4) 1 0 = true

def H3 : Prop := ∀ k : ℕ, cell 782 (2045+8*k) 1 0 = true

lemma interpolate (h : H2) (samples : H3) (t : ℕ) (ht : 2049 ≤ t) (phase : t%4=1) :
    cell 782 t 1 0 = true := by
  let k := (t-2045)/8
  by_cases a : t%8=5
  · rw [show t = 2045+8*k by dsimp [k]; omega]
    exact samples k
  have next := samples (k+1)
  rw [show 2045+8*(k+1) = 2045+8*k+8 by omega] at next
  have mid := h (2045+8*k) (by omega) (by omega) (samples k) next
  rwa [show 2045+8*k+4 = t by dsimp [k]; omega] at mid

set_option maxHeartbeats 8000000 in
lemma extract (n : ℕ) (hn : 33 ≤ n)
    (eqn : coeff n (PowerSeries.mk (fun n => (a n : ℚ)) * (100000000 * X ^ 11 - 100000000 * X ^ 10 + 100000000 * X ^ 9 - 100000000 * X ^ 8 - X ^ 3 + X ^ 2 - X + 1 : PowerSeries ℚ)) =
      coeff n (1000000000000 * X ^ 32 + 1010000000000 * X ^ 30 + 10000000000 * X ^ 28 + 101000000000 * X ^ 27 - 10000000000 * X ^ 26 + 99000000000 * X ^ 25 - 1000100010000 * X ^ 24 - 101000000000 * X ^ 23 - 990100010100 * X ^ 22 - 101000000000 * X ^ 21 - 9900000100 * X ^ 20 - 1010 * X ^ 19 - 9999999900 * X ^ 18 + 989999010 * X ^ 17 - 99990000 * X ^ 16 - 98990 * X ^ 15 - 990100 * X ^ 14 - 100000 * X ^ 13 - 10000 * X ^ 12 - 9900010 * X ^ 11 - 10000 * X ^ 10 + 9999990 * X ^ 9 + 100 * X ^ 8 + 9999010 * X ^ 7 + 1010000 * X ^ 6 + 101000 * X ^ 5 + 10000 * X ^ 4 + 1000 * X ^ 3 + 101 * X ^ 2 + 10 * X + 1 : PowerSeries ℚ)) :
    (a n : ℚ) = a (n - 1) - a (n - 2) + a (n - 3) + 100000000 * a (n - 8) - 100000000 * a (n - 9) + 100000000 * a (n - 10) - 100000000 * a (n - 11) := by
  let F : PowerSeries ℚ := mk (fun n => (a n : ℚ))
  have lhs : F * (100000000 * X ^ 11 - 100000000 * X ^ 10 + 100000000 * X ^ 9 - 100000000 * X ^ 8 - X ^ 3 + X ^ 2 - X + 1 : PowerSeries ℚ) = F + (-1:ℤ) • (F*X^1) + (1:ℤ) • (F*X^2) + (-1:ℤ) • (F*X^3) + (-100000000:ℤ) • (F*X^8) + (100000000:ℤ) • (F*X^9) + (-100000000:ℤ) • (F*X^10) + (100000000:ℤ) • (F*X^11) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have rhs : (1000000000000 * X ^ 32 + 1010000000000 * X ^ 30 + 10000000000 * X ^ 28 + 101000000000 * X ^ 27 - 10000000000 * X ^ 26 + 99000000000 * X ^ 25 - 1000100010000 * X ^ 24 - 101000000000 * X ^ 23 - 990100010100 * X ^ 22 - 101000000000 * X ^ 21 - 9900000100 * X ^ 20 - 1010 * X ^ 19 - 9999999900 * X ^ 18 + 989999010 * X ^ 17 - 99990000 * X ^ 16 - 98990 * X ^ 15 - 990100 * X ^ 14 - 100000 * X ^ 13 - 10000 * X ^ 12 - 9900010 * X ^ 11 - 10000 * X ^ 10 + 9999990 * X ^ 9 + 100 * X ^ 8 + 9999010 * X ^ 7 + 1010000 * X ^ 6 + 101000 * X ^ 5 + 10000 * X ^ 4 + 1000 * X ^ 3 + 101 * X ^ 2 + 10 * X + 1 : PowerSeries ℚ) = (1000000000000:ℤ) • X^32 + (1010000000000:ℤ) • X^30 + (10000000000:ℤ) • X^28 + (101000000000:ℤ) • X^27 + (-10000000000:ℤ) • X^26 + (99000000000:ℤ) • X^25 + (-1000100010000:ℤ) • X^24 + (-101000000000:ℤ) • X^23 + (-990100010100:ℤ) • X^22 + (-101000000000:ℤ) • X^21 + (-9900000100:ℤ) • X^20 + (-1010:ℤ) • X^19 + (-9999999900:ℤ) • X^18 + (989999010:ℤ) • X^17 + (-99990000:ℤ) • X^16 + (-98990:ℤ) • X^15 + (-990100:ℤ) • X^14 + (-100000:ℤ) • X^13 + (-10000:ℤ) • X^12 + (-9900010:ℤ) • X^11 + (-10000:ℤ) • X^10 + (9999990:ℤ) • X^9 + (100:ℤ) • X^8 + (9999010:ℤ) • X^7 + (1010000:ℤ) • X^6 + (101000:ℤ) • X^5 + (10000:ℤ) • X^4 + (1000:ℤ) • X^3 + (101:ℤ) • X^2 + (10:ℤ) • X^1 + (1:ℤ) • X^0 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [lhs,rhs] at eqn

  simp only [map_add,map_zsmul,coeff_mul_X_pow',F,coeff_mk,coeff_X_pow] at eqn
  simp only [zsmul_eq_mul] at eqn
  simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 8 ≤ n by omega, show 9 ≤ n by omega, show 10 ≤ n by omega, show 11 ≤ n by omega,
      show n ≠ 32 by omega, show n ≠ 30 by omega, show n ≠ 28 by omega, show n ≠ 27 by omega, show n ≠ 26 by omega, show n ≠ 25 by omega, show n ≠ 24 by omega, show n ≠ 23 by omega, show n ≠ 22 by omega, show n ≠ 21 by omega, show n ≠ 20 by omega, show n ≠ 19 by omega, show n ≠ 18 by omega, show n ≠ 17 by omega, show n ≠ 16 by omega, show n ≠ 15 by omega, show n ≠ 14 by omega, show n ≠ 13 by omega, show n ≠ 12 by omega, show n ≠ 11 by omega, show n ≠ 10 by omega, show n ≠ 9 by omega, show n ≠ 8 by omega, show n ≠ 7 by omega, show n ≠ 6 by omega, show n ≠ 5 by omega, show n ≠ 4 by omega, show n ≠ 3 by omega, show n ≠ 2 by omega, show n ≠ 1 by omega, show n ≠ 0 by omega,ite_true,ite_false] at eqn
  norm_num at eqn
  linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a284024.main := by
  intro localEq noHole samples
  have allEq (n : ℕ) := localEq n (fun t ht _ _ hp => interpolate noHole samples t ht hp)
  constructor
  · intro n hn
    exact extract n hn (allEq n)
  · ext n
    exact allEq n

end OMA.R_oeis_a284024_R2
