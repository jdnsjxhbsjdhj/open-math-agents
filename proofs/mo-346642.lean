import OMAStatements.S_mo_346642
import Mathlib

-- ID: mo-346642
-- UTC: 2026-12-25T08:59:22Z
-- SHA: 88e45656c4bd8ea2b51882076024177efbc8afd4
-- Upstream: 4970964f4dbf24b18247ac3961d780c5286193ad
-- Model: GPT-6

open OMA.S_mo_346642 Real Set

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_346642.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro X inst b
    have genericDense : ∀ S : Set X, IsGenericSet S → Dense S := by
      rintro S ⟨U, hU, hS⟩
      exact (dense_iInter_of_isOpen (fun n => (hU n).1) (fun n => (hU n).2)).mono hS
    refine ⟨genericDense, ?_, ?_, ?_, ?_⟩
    · rintro S T ⟨U, hU, hS⟩ h
      exact ⟨U, hU, hS.trans h⟩
    · intro A h
      unfold IsGenericSet at h
      choose U ho hs using h
      refine ⟨fun i => U (Nat.unpair i).1 (Nat.unpair i).2, fun i => ho _ _, ?_⟩
      intro x hx
      refine mem_iInter.mpr fun n => hs n (mem_iInter.mpr fun m => ?_)
      simpa only [Nat.unpair_pair] using mem_iInter.mp hx (Nat.pair n m)
    · intro f c hf h
      have ho := isOpen_lt hf (continuous_const (y := c))
      have hd : Dense {x | f x < c} := by
        intro x
        rcases lt_or_ge (f x) c with hx | hx
        · exact subset_closure hx
        · exact mem_closure_iff_nhds.mpr (h x hx)
      exact ⟨ho, hd, fun _ => {x | f x < c}, fun _ => ⟨ho, hd⟩,
        fun _ hx => mem_iInter.mp hx 0⟩
    · intro f c hf h
      have hg : IsGenericSet {x | ∀ n, f x ≠ c n} := by
        refine ⟨fun n => {x | f x ≠ c n}, ?_, fun _ hx n => mem_iInter.mp hx n⟩
        intro n
        refine ⟨(isClosed_eq hf continuous_const).isOpen_compl, ?_⟩
        intro x
        by_cases hx : f x = c n
        · exact mem_closure_iff_nhds.mpr (h n x hx)
        · exact subset_closure hx
      exact ⟨hg, genericDense _ hg⟩
  · intro n hn R hR
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hg := Gamma_pos_of_pos (show 0 < ((n : ℝ) + 1) / 2 by positivity)
    have hp : 0 < 2 * √π / Gamma (((n : ℝ) + 1) / 2) := by positivity
    have formula (x a : ℝ) (hx : 0 < x) (ha : 0 < a) :
        x ^ a * exp (-x) ≤ (a / exp 1) ^ a ∧
        (x ^ a * exp (-x) = (a / exp 1) ^ a ↔ x = a) := by
      rw [rpow_def_of_pos hx, ← exp_add, rpow_def_of_pos (by positivity),
        log_div ha.ne' (exp_pos _).ne', log_exp]
      by_cases he : x = a
      · subst x
        rw [show log a * a + -a = (log a - 1) * a by ring]
        simp
      have hl := log_lt_sub_one_of_pos (div_pos hx ha) (mt (div_eq_one_iff_eq ha.ne').mp he)
      rw [log_div hx.ne' ha.ne'] at hl
      have hh := mul_lt_mul_of_pos_right hl ha
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ ha.ne'] at hh
      have hs := exp_lt_exp.mpr (show log x * a + -x < (log a - 1) * a by linarith)
      exact ⟨hs.le, iff_of_false hs.ne he⟩
    have spec (t : ℝ) (ht : 0 < t) :
        sphereF n R t ≤ sphereEntropy n ∧
        (sphereF n R t = sphereEntropy n ↔ t = R ^ 2 / (2 * (n : ℝ))) := by
      have h := formula (R ^ 2 / (4 * t)) ((n : ℝ) / 2) (by positivity) (by positivity)
      unfold sphereF sphereEntropy
      rw [mul_assoc, show (n : ℝ) / (2 * exp 1) = (n : ℝ) / 2 / exp 1 by ring]
      exact ⟨mul_le_mul_of_nonneg_left h.1 hp.le, by
        rw [mul_right_inj' hp.ne', h.2]
        constructor <;> intro he <;> field_simp at he ⊢ <;> linarith⟩
    exact ⟨(spec _ (by positivity)).2.mpr rfl, fun t ht => (spec t ht).1,
      fun t ht => (spec t ht).2, fun t ht ne =>
        lt_of_le_of_ne (spec t ht).1 (mt (spec t ht).2.mp ne)⟩
  · have hs : 0 < √π := by positivity
    have he := exp_pos 1
    have sq (x : ℝ) (hx : 0 < x) (m : ℕ) :
        (x ^ ((m : ℝ) / 2)) ^ 2 = x ^ m := by
      rw [← rpow_two, ← rpow_mul hx.le, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
        rpow_natCast]
    have h1 : sphereEntropy 1 = √(2 * π / exp 1) := by
      unfold sphereEntropy
      rw [show ((↑(1 : ℕ) : ℝ) + 1) / 2 = 1 by norm_num, Gamma_one]
      symm
      apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      rw [mul_pow, sq _ (by positivity) 1, div_pow, mul_pow, sq_sqrt pi_pos.le]
      push_cast
      ring
    have h2 : sphereEntropy 2 = 4 / exp 1 := by
      unfold sphereEntropy
      rw [show ((↑(2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
        Gamma_add_one (by norm_num), Gamma_one_half_eq,
        show (↑(2 : ℕ) : ℝ) / 2 = 1 by norm_num, rpow_one]
      push_cast
      field_simp
      ring
    have h3 : sphereEntropy 3 = √(27 * π / (2 * exp 1 ^ 3)) := by
      unfold sphereEntropy
      rw [show ((↑(3 : ℕ) : ℝ) + 1) / 2 = 2 by norm_num, Gamma_two]
      symm
      apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      rw [mul_pow, sq _ (by positivity) 3, div_pow, mul_pow, sq_sqrt pi_pos.le]
      push_cast
      ring
    refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
    · rw [h3, lt_sqrt (by norm_num), lt_div_iff₀ (by positivity)]
      have hc : exp 1 ^ 3 < (3 : ℝ) ^ 3 := by gcongr; exact exp_one_lt_three
      linarith [pi_gt_three]
    · rw [h3, h2, sqrt_lt (by positivity) (by positivity), div_pow]
      have h : 27 * π < 32 * exp 1 := by linarith [pi_lt_d2, exp_one_gt_d9]
      field_simp
      linarith
    · rw [h2, h1, lt_sqrt (by positivity), div_pow]
      have h : 8 < π * exp 1 := by nlinarith [exp_one_gt_d9, pi_gt_three]
      field_simp
      linarith
  · intro n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h0 : shrinkerEigenvalue n 0 = -1 := by simp [shrinkerEigenvalue]
    have h1 : shrinkerEigenvalue n 1 = -(1 / 2 : ℝ) := by
      unfold shrinkerEigenvalue
      push_cast
      field_simp
      ring
    have h2 : shrinkerEigenvalue n 2 = 1 / (n : ℝ) := by
      unfold shrinkerEigenvalue
      push_cast
      field_simp
      ring
    have bound (k : ℕ) (hk : 2 ≤ k) : 1 / (n : ℝ) ≤ shrinkerEigenvalue n k := by
      rw [← h2]
      unfold shrinkerEigenvalue
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      push_cast
      refine sub_le_sub ?_ le_rfl
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul hk' (by linarith) (by linarith) (by positivity)
    refine ⟨h0, h1, h2, bound, ?_⟩
    intro k
    constructor
    · intro h
      by_contra hn'
      exact (not_lt_of_ge (le_trans (by positivity) (bound k (by omega)))) h
    · rintro (rfl | rfl) <;> simp [h0, h1]

