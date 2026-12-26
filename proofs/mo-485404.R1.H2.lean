import OMAReductions.R_mo_485404_R1
import Mathlib

section Mo485404H2

open OMA.S_mo_485404

private noncomputable def iTerm (m k : ℕ) (y : ℝ) : ℝ :=
  (y / 2) ^ (2 * k + m) / ((k.factorial : ℝ) * (k + m).factorial)

private noncomputable def modI (m : ℕ) (y : ℝ) : ℝ :=
  ∑' k : ℕ, iTerm m k y

private noncomputable def maj (m : ℕ) (R : ℝ) (k : ℕ) : ℝ :=
  R ^ (2 * k + m) / k.factorial

private lemma summMaj (m : ℕ) (R : ℝ) : Summable (maj m R) := by
  unfold maj
  simpa [pow_add, pow_mul, div_mul_eq_mul_div] using
    (Real.summable_pow_div_factorial (R ^ 2)).mul_right (R ^ m)

private lemma sumI (m : ℕ) {y : ℝ} (hy : 0 ≤ y) : Summable (fun k => iTerm m k y) :=
  .of_nonneg_of_le (fun k => by unfold iTerm; positivity) (fun k => div_le_div₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos _))) (summMaj m y)

private lemma natImag (m : ℕ) (y : ℝ) :
    besselJNat m ((y : ℂ) * Complex.I) = Complex.I ^ m * (modI m y : ℂ) := by
  rw [besselJNat, modI, Complex.ofReal_tsum, ← tsum_mul_left]
  congr 1; ext k
  simp only [iTerm]; push_cast
  rw [show (y : ℂ) * Complex.I / 2 = (y / 2) * Complex.I by ring, mul_pow,
    pow_add Complex.I, pow_mul Complex.I, Complex.I_sq]
  rw [show (-1 : ℂ) ^ k * ((y / 2) ^ (2 * k + m) * ((-1) ^ k * Complex.I ^ m)) =
    ((-1 : ℂ) * (-1)) ^ k * ((y / 2) ^ (2 * k + m) * Complex.I ^ m) by rw [mul_pow]; ring]
  norm_num; ring

private lemma n1 (y : ℝ) : ‖besselJNat 1 (y * Complex.I)‖ = |modI 1 y| := by
  simp [natImag]

private lemma n2 (y : ℝ) :
    ‖(besselJNat 0 (y * Complex.I) - besselJNat 2 (y * Complex.I)) / 2‖ =
      |(modI 0 y + modI 2 y) / 2| := by
  rw [natImag, natImag, pow_zero, Complex.I_sq, ← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  congr 1
  ring

private noncomputable def prodC (m₁ m₂ n : ℕ) : ℝ :=
  ((2 * n + m₁ + m₂).factorial : ℝ) /
    ((n.factorial : ℝ) * (n + m₁ + m₂).factorial * (n + m₁).factorial * (n + m₂).factorial)

private lemma prodC_eq_choose (m₁ m₂ n : ℕ) :
    prodC m₁ m₂ n =
      ((2 * n + m₁ + m₂).choose n : ℝ) / (((n + m₁).factorial : ℝ) * (n + m₂).factorial) := by
  rw [prodC, Nat.cast_choose ℝ (by omega : n ≤ 2 * n + m₁ + m₂),
    show 2 * n + m₁ + m₂ - n = n + m₁ + m₂ by omega]
  ring

private lemma antidiag_iTerm_sum (m₁ m₂ n : ℕ) (y : ℝ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, iTerm m₁ ij.1 y * iTerm m₂ ij.2 y) =
      prodC m₁ m₂ n * (y / 2) ^ (2 * n + m₁ + m₂) := by
  have hterm : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal n, iTerm m₁ ij.1 y * iTerm m₂ ij.2 y =
      (((n + m₂).choose ij.1 * (n + m₁).choose ij.2 : ℕ) : ℝ) *
        ((y / 2) ^ (2 * n + m₁ + m₂) / (((n + m₁).factorial : ℝ) * (n + m₂).factorial)) := by
    intro ij hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [Nat.cast_mul, Nat.cast_choose ℝ (by omega : ij.1 ≤ n + m₂),
      Nat.cast_choose ℝ (by omega : ij.2 ≤ n + m₁), show n + m₂ - ij.1 = ij.2 + m₂ by omega,
      show n + m₁ - ij.2 = ij.1 + m₁ by omega, iTerm, iTerm, div_mul_div_comm, ← pow_add,
      show 2 * ij.1 + m₁ + (2 * ij.2 + m₂) = 2 * n + m₁ + m₂ by omega]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum,
    ← Nat.add_choose_eq (n + m₂) (n + m₁) n,
    show n + m₂ + (n + m₁) = 2 * n + m₁ + m₂ by omega, prodC_eq_choose]
  ring

private lemma hasP (a b : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    HasSum (fun n => prodC a b n * (y / 2) ^ (2 * n + a + b)) (modI a y * modI b y) := by
  have h := (sumI a hy).mul_of_nonneg (sumI b hy) (fun k => by unfold iTerm; positivity)
    fun k => by unfold iTerm; positivity
  unfold modI
  rw [(sumI a hy).tsum_mul_tsum_eq_tsum_sum_antidiagonal (sumI b hy) h]
  simpa [antidiag_iTerm_sum] using (summable_sum_mul_antidiagonal_of_summable_mul
    (f := fun k => iTerm a k y) (g := fun k => iTerm b k y) h).hasSum

private noncomputable def c22 : ℕ → ℝ
  | 0 => 0
  | r + 1 => prodC 2 2 r

private lemma ct2 (m : ℕ) :
    (prodC 0 0 (m + 1) + 2 * prodC 0 2 m + c22 m) / 4 ≤ prodC 1 1 m := by
  rcases m with _ | r
  · norm_num [prodC, c22, Nat.factorial]
  · simp only [c22, prodC, add_zero, mul_add, mul_one, Nat.factorial_succ]
    push_cast
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity

private lemma modI_avg_sq_le {y : ℝ} (hy : 0 ≤ y) :
    ((modI 0 y + modI 2 y) / 2) ^ 2 ≤ 1 / 4 + (modI 1 y) ^ 2 := by
  have h22 : HasSum (fun n => c22 n * (y / 2) ^ (2 * n + 2)) (modI 2 y * modI 2 y) :=
    (hasSum_nat_add_iff' 1).1 (by simpa [c22, mul_add] using hasP 2 2 hy)
  have := hasSum_le (fun n => ?_) ((((hasSum_nat_add_iff' 1).2 (hasP 0 0 hy)).add
    ((hasP 0 2 hy).mul_left 2)).add h22) ((hasP 1 1 hy).mul_left 4)
  · norm_num [prodC] at this
    linarith
  · show _ * (y / 2) ^ (2 * n + 2) + 2 * (_ * (y / 2) ^ (2 * n + 2)) + _ * (y / 2) ^ (2 * n + 2) ≤
      4 * (_ * (y / 2) ^ (2 * n + 2))
    linarith [mul_le_mul_of_nonneg_right (ct2 n)
      (pow_nonneg (div_nonneg hy two_pos.le) (2 * n + 2))]

private lemma w2 (m : ℕ) :
    Real.pi * prodC 1 1 m / 2 ^ (2 * m + 2) ≤ 2 ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ) := by
  have hw := Real.Wallis.le_W (m + 1)
  rw [Real.Wallis.W_eq_factorial_ratio, div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)] at hw
  rw [prodC, mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 2)
  simp only [mul_add, mul_one, Nat.factorial_succ, pow_succ, pow_zero, one_mul, pow_mul'] at hw ⊢
  push_cast at hw ⊢
  linarith [mul_nonneg (mul_nonneg Real.pi_pos.le (by positivity : (0 : ℝ) ≤ 2 * m + 3))
    (sq_nonneg (((2 * m).factorial : ℝ) * (2 * m + 2) * (2 * m + 1)))]

private lemma pi_mul_modI1_sq_le {y : ℝ} (hy : 0 ≤ y) :
    Real.pi * y * (modI 1 y) ^ 2 ≤ Real.sinh (2 * y) - 2 * y := by
  have := hasSum_le (fun m => ?_) ((hasP 1 1 hy).mul_left (Real.pi * y))
    ((hasSum_nat_add_iff' 1).2 (Real.hasSum_sinh (2 * y)))
  · norm_num at this
    linarith
  · show Real.pi * y * (_ * (y / 2) ^ (2 * m + 2)) ≤
      (2 * y) ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ)
    rw [mul_pow, ← div_mul_eq_mul_div]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (w2 m) (pow_nonneg hy _))
    rw [div_pow, pow_succ y (2 * m + 2)]
    ring

end Mo485404H2

theorem OMA.solution : OMA.R_mo_485404_R1.H2 := by
  intro y hy
  simp only [n1, n2]
  refine (mul_le_mul_of_nonneg_right (?_ : _ ≤ Real.sinh (2 * y) - 1) (Real.cosh_pos _).le).trans ?_
  · have h0 : 0 ≤ y := by linarith
    have := pi_mul_modI1_sq_le h0
    have := mul_le_mul_of_nonneg_left (modI_avg_sq_le h0) (by positivity : 0 ≤ Real.pi * y)
    rcases max_choice |modI 1 y| |(modI 0 y + modI 2 y) / 2| with h | h <;> rw [h, sq_abs] <;>
      nlinarith [Real.pi_lt_four]
  · nlinarith [Real.cosh_sq (2 * y), Real.one_le_cosh (2 * y), Real.sinh_lt_cosh (2 * y)]
