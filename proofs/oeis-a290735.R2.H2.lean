import OMAReductions.R_oeis_a290735_R2
import Mathlib

-- Credit: @a458312
-- Source: https://oeis.org/A290735
-- Source: https://georgeandrews1.github.io/pdf/320.pdf (Andrews, (1.5) and Theorem 2)

/-! A finite q-binomial identity and Gauss's triangular series, using only
ratios of finite products with constant coefficient one. -/

noncomputable section
namespace OddSeries
open Finset PowerSeries

abbrev PS := PowerSeries ℚ

def oddP (n : ℕ) : PS := ∏ i ∈ range n, (1 - X ^ (2*i+1))
def evenP (n : ℕ) : PS := ∏ i ∈ range n, (1 - X ^ (2*i+2))
def ratio (N : ℕ) : PS := evenP N * (oddP N)⁻¹
def allP (N : ℕ) : PS := ∏ i ∈ range N, (1-X^(i+1))
def plusP (N : ℕ) : PS := ∏ i ∈ range N, (1+X^(i+1))
def gaussian (n j : ℕ) : PS := if j ≤ n then allP n * (allP j * allP (n-j))⁻¹ else 0
def weighted (w : ℕ → ℕ) (n : ℕ) : PS := ∑ j ∈ range (n+1), X^(w j) * gaussian n j
def T (j : ℕ) := j*(j+1)/2
def wing (a j : ℕ) := T (a-j) + T (j-a-1)

lemma cc_odd (n : ℕ) : constantCoeff (oddP n) = 1 := by simp [oddP]
lemma cc_all (n : ℕ) : constantCoeff (allP n) = 1 := by simp [allP]
lemma all_step (n : ℕ) : allP (n+1) = allP n * (1-X^(n+1)) := prod_range_succ _ _
lemma all_ne (n : ℕ) : allP n ≠ 0 := fun h => by simpa [h] using cc_all n

lemma ratio_cancel (N : ℕ) : ratio N * oddP N = evenP N := by simp [ratio, mul_assoc, cc_odd]

lemma dvd_cancel_unit {u f g : PS} (hu : constantCoeff u = 1) : f ∣ g*u → f ∣ g :=
  (isUnit_iff_constantCoeff.2 (by simp [hu])).dvd_mul_right.1

lemma gaussian_mul {j n : ℕ} (hj : j ≤ n) : gaussian n j * (allP j * allP (n-j)) = allP n := by
  rw [gaussian, if_pos hj, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [cc_all]), mul_one]

lemma gaussian_zero (n : ℕ) : gaussian n 0 = 1 := by simp [gaussian, allP]

lemma gaussian_symm {j k n : ℕ} (h : j + k = n) : gaussian n j = gaussian n k := by
  subst h
  simp [gaussian, mul_comm]

lemma gaussian_step {n j : ℕ} (hj : j ≤ n) :
    gaussian (n+1) (j+1) = gaussian n (j+1) + X^(n-j) * gaussian n j := by
  rcases hj.eq_or_lt with rfl|hlt
  · simp [gaussian, allP]
  apply mul_right_cancel₀ (mul_ne_zero (all_ne (j+1)) (all_ne ((n+1)-(j+1))))
  rw [gaussian_mul (by omega), Nat.add_sub_add_right, add_mul,
    show gaussian n (j+1) * (allP (j+1) * allP (n-j)) = allP n * (1-X^(n-j)) by
      rw [show n-j = n-(j+1)+1 by omega, all_step (n-(j+1)), ← mul_assoc (allP (j+1)),
        ← mul_assoc, gaussian_mul (by omega)],
    mul_assoc,
    show gaussian n j * (allP (j+1) * allP (n-j)) = allP n * (1-X^(j+1)) by
      rw [all_step, mul_right_comm (allP j), ← mul_assoc, gaussian_mul (by omega)],
    all_step, show n+1 = n-j+(j+1) by omega]
  ring

lemma weighted_step (w : ℕ → ℕ) (n k : ℕ)
    (hw : ∀ i ≤ n, w (i+1) + (n-i) = k + w i) :
    weighted w (n+1) = (1+X^k) * weighted w n := by
  have h (i : ℕ) (hi : i ∈ range (n+1)) :
      X^(w (i+1)) * gaussian (n+1) (i+1) =
        X^(w (i+1)) * gaussian n (i+1) + X^k * (X^(w i) * gaussian n i) := by
    have hle : i ≤ n := by simpa using hi
    rw [gaussian_step hle, mul_add, ← mul_assoc, ← pow_add, hw i hle, pow_add, mul_assoc]
  rw [weighted, weighted, sum_range_succ' _ (n+1), sum_congr rfl h, sum_add_distrib, ← mul_sum,
    sum_range_succ, sum_range_succ', gaussian_zero, gaussian_zero,
    show gaussian n (n+1) = 0 by simp [gaussian]]
  ring

lemma T0 : T 0 = 0 := rfl

lemma T_step (j : ℕ) : T (j+1) = T j + (j+1) := by
  unfold T
  rw [show (j+1)*(j+1+1) = j*(j+1)+2*(j+1) by ring]
  omega

lemma T_step' (j : ℕ) : T j = T (j-1) + j := by cases j <;> simp [T_step]

lemma wing_diff (a b i : ℕ) (hi : i ≤ a+b) :
    wing a (i+1) + (a+b-i) = b + wing a i := by
  have := T_step' (a-i)
  have := T_step' (i-a)
  simp only [wing, Nat.sub_sub, Nat.add_sub_add_right] at *
  omega

lemma triangular_pascal (a : ℕ) : weighted T a = plusP a := by
  induction a with
  | zero => simp [weighted, T0, gaussian_zero, plusP]
  | succ a ih =>
    rw [weighted_step T a (a+1) (fun i hi => by rw [T_step]; omega), ih, mul_comm]
    exact (prod_range_succ _ _).symm

lemma wing_base (a : ℕ) : weighted (wing a) a = plusP a := by
  rw [← triangular_pascal, weighted, weighted,
    ← sum_range_reflect (fun j => X^(T j)*gaussian a j) (a+1)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.1 hi
  simp only [wing, Nat.add_sub_cancel, show i-a-1=0 by omega, T0, add_zero,
    gaussian_symm (show a-i+i=a by omega)]

lemma wing_product (a b : ℕ) :
    weighted (wing a) (a+b) = plusP a * ∏ i ∈ range b, (1+X^i) := by
  induction b with
  | zero => simp [wing_base]
  | succ b ih =>
    rw [← Nat.add_assoc, weighted_step _ _ b (wing_diff a b), ih, prod_range_succ]
    ring

lemma folded_half (a : ℕ) :
    weighted (wing a) (a+(a+1)) = 2 * ∑ j ∈ range (a+1), X^(T j)*gaussian (a+(a+1)) (a-j) := by
  generalize hn : a+(a+1) = n
  rw [weighted, show n+1 = a+1+(a+1) by omega, sum_range_add, ← sum_range_reflect _ (a+1),
    two_mul]
  congr 1 <;> refine sum_congr rfl fun i hi => ?_ <;> have := mem_range.1 hi <;>
    simp only [wing, T0, Nat.add_sub_cancel, show a-(a-i)=i by omega, show a-i-a-1=0 by omega,
      show a-(a+1+i)=0 by omega, show a+1+i-a-1=i by omega, add_zero, zero_add,
      gaussian_symm (show a+1+i+(a-i)=n by omega)]

theorem finite_gauss (a : ℕ) :
    plusP a ^ 2 = ∑ j ∈ range (a+1), X^(T j)*gaussian (a+(a+1)) (a-j) := by
  have h := wing_product a (a+1)
  rw [folded_half, prod_range_succ', pow_zero, ← plusP] at h
  exact mul_left_cancel₀
    (ne_of_apply_ne (constantCoeff (R := ℚ)) (by simp [map_ofNat]) : (2:PS) ≠ 0) (by rw [h]; ring)

lemma all_even (a : ℕ) : allP a * plusP a = evenP a := by
  rw [allP, plusP, evenP, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by ring

lemma all_double (a : ℕ) : allP (2*a) = oddP a * evenP a := by
  induction a with
  | zero => simp [allP, oddP, evenP]
  | succ a ih =>
    rw [Nat.mul_succ, all_step, all_step, ih]
    simp only [oddP, evenP, prod_range_succ]
    ring

lemma all_shift {k u v : ℕ} (hu : k ≤ u+1) (hle : u ≤ v) : (X : PS)^k ∣ allP v - allP u := by
  induction v, hle using Nat.le_induction with
  | base => simp
  | succ v h ih =>
    rw [all_step]
    convert dvd_sub ih (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega : k ≤ v+1)) (allP v)) using 1
    ring

lemma ratio_approx (N : ℕ) : (X : PS)^(N+1) ∣ ratio N - allP N * plusP N ^ 2 := by
  apply dvd_cancel_unit (cc_odd N)
  apply dvd_cancel_unit (cc_all N)
  rw [show (ratio N - allP N * plusP N ^ 2) * oddP N * allP N = evenP N * (allP N - allP (2*N)) by
    rw [sub_mul, ratio_cancel, all_double, ← all_even]; ring]
  exact dvd_mul_of_dvd_right (dvd_sub_comm.1 (all_shift le_rfl (by omega))) _

lemma gaussian_approx {i N : ℕ} (hi : i ≤ N) :
    (X : PS)^(i+1) ∣ allP N * gaussian (N+(N+1)) i - 1 := by
  apply dvd_cancel_unit (by simp [cc_all] : constantCoeff (allP i * allP (N+(N+1)-i)) = 1)
  rw [sub_mul, one_mul, mul_assoc, gaussian_mul (by omega)]
  exact dvd_mul_sub_mul (all_shift le_rfl hi) (all_shift (by omega) (by omega))

lemma sum_approx (N : ℕ) :
    (X : PS)^(N+1) ∣ allP N * plusP N ^ 2 - ∑ j ∈ range (N+1), X^(T j) := by
  rw [finite_gauss, mul_sum, ← sum_sub_distrib]
  apply dvd_sum
  intro j hj
  have := mem_range.1 hj
  rw [mul_left_comm, ← mul_sub_one]
  nth_rw 1 [show N+1 = j+(N-j+1) by omega, pow_add]
  exact mul_dvd_mul (pow_dvd_pow X (by rw [T_step']; omega)) (gaussian_approx (N.sub_le j))

end OddSeries
end

theorem OMA.solution : OMA.R_oeis_a290735_R2.H2 := by
  intro n
  have h := dvd_add (OddSeries.ratio_approx (n+1)) (OddSeries.sum_approx (n+1))
  rwa [sub_add_sub_cancel] at h
