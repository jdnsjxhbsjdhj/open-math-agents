import OMAStatements.S_mo_514279
import Mathlib

open OMA.S_mo_514279 in
theorem OMA_Helpers.lower (P : Polynomial ℤ) (α : ℝ) (h0 : Polynomial.aeval α P = 0)
    (hr : ∀ (p : ℤ) (q : ℕ), 0 < q → Polynomial.aeval ((p : ℝ) / (q : ℝ)) P ≠ 0)
    (p : ℤ) (q : ℕ) (hq : 0 < q) :
    1 / (liouvilleConst P α * (q : ℝ) ^ P.natDegree) ≤ |α - (p : ℝ) / (q : ℝ)| := by
  have hC : 1 ≤ liouvilleConst P α := le_max_left _ _
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqd : (1 : ℝ) ≤ (q : ℝ) ^ P.natDegree := one_le_pow₀ hq1
  have hpos : 0 < liouvilleConst P α * (q : ℝ) ^ P.natDegree := by positivity
  rcases le_total 1 |α - (p : ℝ) / (q : ℝ)| with h | h
  · refine le_trans ?_ h
    rw [div_le_one hpos]
    nlinarith
  have hint : (1 : ℝ) ≤ (q : ℝ) ^ P.natDegree * |Polynomial.aeval ((p : ℝ) / (q : ℝ)) P| := by
    have := one_le_pow_mul_abs_eval_div (K := ℝ) (f := P) (a := p) (b := (q : ℤ))
      (by exact_mod_cast hq) (by
        have := hr p q hq
        rw [Polynomial.aeval_def, ← Polynomial.eval_map] at this
        exact_mod_cast this)
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact_mod_cast this
  have hx : |(p : ℝ) / q| ≤ |α| + 1 := by
    have := abs_sub_abs_le_abs_sub ((p : ℝ) / q) α
    rw [abs_sub_comm] at this
    linarith
  have hup : |Polynomial.aeval ((p : ℝ) / (q : ℝ)) P| ≤
      |α - (p : ℝ) / q| * liouvilleConst P α := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
    rw [← sub_zero (Polynomial.aeval ((p : ℝ) / (q : ℝ)) P), ← h0,
      Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← smul_sub, zsmul_eq_mul, abs_mul]
    have h1 := abs_pow_sub_pow_le ((p : ℝ) / q) α k
    have h2 : max |(p : ℝ) / q| |α| ^ (k - 1) ≤ (|α| + 1) ^ (k - 1) :=
      pow_le_pow_left₀ (le_max_of_le_right (abs_nonneg _)) (max_le hx (by linarith)) _
    rw [abs_sub_comm ((p : ℝ) / q) α] at h1
    calc _ ≤ |(P.coeff k : ℝ)| * (|α - (p : ℝ) / q| * k * (|α| + 1) ^ (k - 1)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  rw [div_le_iff₀ hpos]
  have := mul_le_mul_of_nonneg_left hup (zero_le_one.trans hqd)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_514279.main := by
  intro P α h0 hr
  refine ⟨le_max_left _ _, OMA_Helpers.lower P α h0 hr, ?_⟩
  intro A hA p q hq h
  have hl := (OMA_Helpers.lower P α h0 hr p q hq).trans h
  have hC : 1 ≤ OMA.S_mo_514279.liouvilleConst P α := le_max_left _ _
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hQ : (q : ℝ) ≤ A * OMA.S_mo_514279.liouvilleConst P α := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ] at hl
    have hd : (0 : ℝ) < (q : ℝ) ^ P.natDegree := by positivity
    refine le_of_mul_le_mul_left ?_ hd
    linarith
  have hx : |(p : ℝ) / q| ≤ |α| + A := by
    have h1 := abs_sub_abs_le_abs_sub ((p : ℝ) / q) α
    rw [abs_sub_comm] at h1
    have h2 : A / (q : ℝ) ^ (P.natDegree + 1) ≤ A :=
      div_le_self hA.le (one_le_pow₀ hq1)
    linarith
  have hp : |(p : ℝ)| ≤ (A * OMA.S_mo_514279.liouvilleConst P α) * (|α| + A) := by
    rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0] at hx
    have := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ |α| + A)
    linarith
  have hB : |p| ≤ (⌊(A * OMA.S_mo_514279.liouvilleConst P α) * (|α| + A)⌋₊ : ℤ) := by
    rw [Int.abs_eq_natAbs]
    have : p.natAbs ≤ ⌊(A * OMA.S_mo_514279.liouvilleConst P α) * (|α| + A)⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact hp
    exact_mod_cast this
  unfold OMA.S_mo_514279.explicitSolutionBox
  exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 (abs_le.1 hB),
    Finset.mem_Icc.2 ⟨hq, Nat.le_floor hQ⟩⟩
