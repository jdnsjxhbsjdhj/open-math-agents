import OMAStatements.S_mo_299133
import Mathlib

open MvPolynomial OMA.S_mo_299133

namespace OMA_Helpers

lemma bidiff_swap (n : ℕ) (f g : Obs) : bidiff n g f = C ((-1) ^ n) * bidiff n f g := by
  unfold bidiff
  rw [← Finset.sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
  have e1 : n + 1 - 1 - k = n - k := by omega
  have e2 : n - (n - k) = k := by omega
  have e3 : ((-1 : ℂ)) ^ (n - k) = (-1) ^ n * (-1) ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
    rw [Nat.add_sub_cancel_left, pow_add]
    have : ((-1 : ℂ)) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    linear_combination (-(-1 : ℂ) ^ m) * this
  rw [e1, e2, Nat.choose_symm hk', e3]
  simp only [C_mul]
  ring

lemma moyal_eq (ħ : ℂ) (f g : Obs) : moyal ħ f g =
    ∑ n ∈ Finset.range (f.totalDegree + g.totalDegree + 2),
      C ((Complex.I * ħ / 2) ^ n / (n.factorial : ℂ) * (1 - (-1) ^ n)) * bidiff n f g := by
  unfold moyal OMA.S_mo_299133.star
  rw [add_comm g.totalDegree f.totalDegree, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [bidiff_swap n f g]
  simp only [C_mul, C_sub, C_1]
  ring

lemma bidiff_one (f g : Obs) : bidiff 1 f g = poisson f g := by
  simp [bidiff, poisson, Finset.sum_range_succ]
  ring

lemma deg_pderiv (i : Fin 2) (f : Obs) (n : ℕ) (h : f.totalDegree ≤ n + 1) :
    (pderiv i f).totalDegree ≤ n := by
  classical
  rw [f.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [pderiv_monomial]
  by_cases h0 : s i = 0
  · simp [h0]
  · refine (totalDegree_monomial_le _ _).trans ?_
    have h1 := (le_totalDegree hs).trans h
    rw [Finsupp.sum_fintype _ _ (by simp)] at h1 ⊢
    fin_cases i <;> simp [Fin.sum_univ_two] at h0 h1 ⊢ <;> omega

lemma pderiv_zero_of (i : Fin 2) (f : Obs) (h : f.totalDegree = 0) : pderiv i f = 0 := by
  rw [totalDegree_eq_zero_iff_eq_C.mp h, pderiv_C]

lemma iter_deg (i : Fin 2) (n k : ℕ) : ∀ f : Obs, f.totalDegree < n + k + 1 →
    ((pderiv i)^[k] f).totalDegree < n + 1 := by
  induction k with
  | zero => intro f h; simpa using h
  | succ k ih =>
    intro f h
    rw [Function.iterate_succ_apply]
    exact ih _ (Nat.lt_succ_of_le (deg_pderiv i f _ (by omega)))

lemma iter_zero (i : Fin 2) (k : ℕ) (f : Obs) (h : f.totalDegree < k) :
    (pderiv i)^[k] f = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  have := iter_deg i 0 m f (by omega)
  exact pderiv_zero_of i _ (by omega)

lemma bidiff_zero (n : ℕ) (f g : Obs) (h : f.totalDegree < n) : bidiff n f g = 0 := by
  unfold bidiff
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
  have : dq^[n - k] (dp^[k] f) = 0 := by
    change (pderiv 0)^[n - k] ((pderiv 1)^[k] f) = 0
    rcases Nat.eq_zero_or_pos (n - k) with h0 | h0
    · have : k = n := by omega
      subst this
      rw [iter_zero 1 k f h, h0]; rfl
    · refine iter_zero 0 _ _ ?_
      have := iter_deg 1 (n - k - 1) k f (by omega)
      omega
  rw [this]; simp

lemma moyal_split (ħ : ℂ) (f g : Obs) :
    moyal ħ f g = C (Complex.I * ħ) * poisson f g +
      ∑ n ∈ Finset.range (f.totalDegree + g.totalDegree - 1),
      C ((Complex.I * ħ / 2) ^ (n + 3) / ((n + 3).factorial : ℂ) * (1 - (-1) ^ (n + 3))) *
        bidiff (n + 3) f g := by
  have key : C (Complex.I * ħ) * poisson f g =
      C ((Complex.I * ħ / 2) ^ 1 / ((1).factorial : ℂ) * (1 - (-1) ^ 1)) * bidiff 1 f g := by
    rw [bidiff_one]; congr 2; simp; ring
  rw [moyal_eq, key]
  generalize f.totalDegree + g.totalDegree = M
  cases M with
  | zero => simp [Finset.sum_range_succ]
  | succ k =>
    rw [show k + 1 + 2 = k + 3 by ring, Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp
    exact add_comm _ _

lemma cube3 (i : Fin 2) : (pderiv i)^[3] ((X i : Obs) ^ 3) = C 6 := by
  have h1 : pderiv i ((X i : Obs) ^ 3) = C 3 * X i ^ 2 := by
    rw [pderiv_pow, pderiv_X_self, mul_one]; rfl
  have h2 : pderiv i ((X i : Obs) ^ 2) = C 2 * X i := by
    rw [pderiv_pow, pderiv_X_self, mul_one, pow_one]; rfl
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_one, h1,
    pderiv_C_mul, h2, pderiv_C_mul, pderiv_C_mul, pderiv_X_self, mul_one, ← C_mul]
  norm_num

lemma dp_q : dp (q ^ 3) = 0 := by
  unfold dp q
  rw [pderiv_pow, pderiv_X_of_ne (by decide), mul_zero]

lemma dp_iter_q (k : ℕ) : dp^[k + 1] (q ^ 3) = 0 := by
  rw [Function.iterate_succ_apply, dp_q]
  exact Function.iterate_fixed (map_zero (pderiv (1 : Fin 2))) k

lemma dq_iter_zero (k : ℕ) : dq^[k] 0 = 0 :=
  Function.iterate_fixed (map_zero (pderiv (0 : Fin 2))) k

lemma bidiff_cubes : bidiff 3 (q ^ 3) (p ^ 3) = C 36 := by
  unfold bidiff
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · have a : dq^[3 - 0] (dp^[0] (q ^ 3)) = C 6 := cube3 0
    have b : dq^[0] (dp^[3 - 0] (p ^ 3)) = C 6 := cube3 1
    rw [a, b, Nat.choose_zero_right, ← C_mul, ← C_mul]
    refine congrArg _ ?_
    norm_num
  · intro k _ hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Nat.succ_eq_add_one, dp_iter_q, dq_iter_zero, zero_mul, mul_zero]

lemma coeff_cubes (ħ : ℂ) : (Complex.I * ħ / 2) ^ 3 / ((3).factorial : ℂ) * (1 - (-1) ^ 3) * 36
    = -(3 / 2 * Complex.I * ħ ^ 3) := by
  have hI : Complex.I ^ 3 = - Complex.I := Complex.I_pow_three
  have h6 : ((3).factorial : ℂ) = 6 := by norm_num [Nat.factorial]
  rw [h6]
  linear_combination (3 / 2 * ħ ^ 3) * hI

lemma part3 (ħ : ℂ) : moyal ħ (q ^ 3) (p ^ 3) =
    C (Complex.I * ħ) * poisson (q ^ 3) (p ^ 3) - C (3 / 2 * Complex.I * ħ ^ 3) := by
  have hq : (q ^ 3 : Obs).totalDegree = 3 := by simp [q]
  have hp : (p ^ 3 : Obs).totalDegree = 3 := by simp [p]
  rw [moyal_split, sub_eq_add_neg, hq, hp, ← C_neg, ← coeff_cubes, C_mul (a' := 36),
    ← bidiff_cubes]
  refine congrArg _ (Finset.sum_eq_single_of_mem 0 (by simp) fun n _ hn => ?_)
  rw [bidiff_zero _ _ _ (by omega), mul_zero]

lemma part1 (f g : Obs) : ∃ (N : ℕ) (R : ℕ → Obs), ∀ ħ : ℂ,
    moyal ħ f g = C (Complex.I * ħ) * poisson f g +
      C (ħ ^ 3) * ∑ j ∈ Finset.range N, C (ħ ^ j) * R j := by
  refine ⟨f.totalDegree + g.totalDegree - 1, fun j =>
    C ((Complex.I / 2) ^ (j + 3) / ((j + 3).factorial : ℂ) * (1 - (-1) ^ (j + 3))) *
      bidiff (j + 3) f g, fun ħ => ?_⟩
  rw [moyal_split, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  refine congrArg (fun z => C z * bidiff (j + 3) f g) ?_
  rw [show Complex.I * ħ / 2 = ħ * (Complex.I / 2) by ring, mul_pow, pow_add ħ]
  ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_299133.main := by
  refine ⟨part1, ?_, part3, ?_⟩
  · intro ħ f g hf
    rw [moyal_split, Finset.sum_eq_zero, add_zero]
    intro n _
    rw [bidiff_zero _ _ _ (by omega), mul_zero]
  · intro ħ hħ h
    rw [part3 ħ, sub_eq_self, C_eq_zero] at h
    simp [hħ] at h
