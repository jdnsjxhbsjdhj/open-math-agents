import OMAStatements.S_mo_79411
import Mathlib

open OMA.S_mo_79411

theorem OMA.solution : type_of% @OMA.S_mo_79411.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Exact Bochner identity (1/2) (sum h_i^2)'' = sum (h_i')^2 + sum h_i h_i''
    intro m h t h1 h2
    have hev_all : ∀ᶠ s in nhds t, ∀ i : Fin m, DifferentiableAt ℝ (h i) s :=
      Filter.eventually_all.mpr h1
    have hd1 : deriv (fun s : ℝ => ∑ i : Fin m, h i s ^ 2) =ᶠ[nhds t]
        fun s : ℝ => ∑ i : Fin m, 2 * h i s * deriv (h i) s := by
      filter_upwards [hev_all] with s hs
      have hsum : HasDerivAt (fun τ : ℝ => ∑ i : Fin m, h i τ ^ 2)
          (∑ i : Fin m, 2 * h i s * deriv (h i) s) s :=
        HasDerivAt.fun_sum (u := Finset.univ) fun i _ => by
          have := (hs i).hasDerivAt.fun_pow 2
          simpa [mul_assoc] using this
      exact hsum.deriv
    rw [hd1.deriv_eq]
    have hsum2 : HasDerivAt (fun s : ℝ => ∑ i : Fin m, 2 * h i s * deriv (h i) s)
        (∑ i : Fin m, (2 * deriv (h i) t * deriv (h i) t + 2 * h i t * deriv (deriv (h i)) t)) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        (((h1 i).self_of_nhds.hasDerivAt.const_mul (2 : ℝ)).fun_mul (h2 i).hasDerivAt)
    rw [hsum2.deriv, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · -- (2) Cauchy-Schwarz H^2 <= n * |A|^2
    intro n lam
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) lam
    simpa using h
  · -- (3) Cubic trace bound |sum lam_i^3| <= |A|^2 * |A| and Simons lower bound
    intro n lam
    dsimp only
    set A2 : ℝ := ∑ i : Fin n, lam i ^ 2
    set H : ℝ := ∑ i : Fin n, lam i
    have hA2_nn : 0 ≤ A2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hcoord : ∀ i : Fin n, |lam i| ≤ Real.sqrt A2 := fun i => by
      have hle : lam i ^ 2 ≤ A2 :=
        Finset.single_le_sum (f := fun j : Fin n => lam j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq : |lam i| ^ 2 ≤ Real.sqrt A2 ^ 2 := by rw [sq_abs, Real.sq_sqrt hA2_nn]; exact hle
      nlinarith [abs_nonneg (lam i), Real.sqrt_nonneg A2]
    have hcub : |∑ i : Fin n, lam i ^ 3| ≤ A2 * Real.sqrt A2 := by
      calc |∑ i : Fin n, lam i ^ 3|
          ≤ ∑ i : Fin n, |lam i ^ 3| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, lam i ^ 2 * |lam i| := Finset.sum_congr rfl fun i _ => by
              rw [abs_pow, pow_succ, sq_abs]
        _ ≤ ∑ i : Fin n, lam i ^ 2 * Real.sqrt A2 :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcoord i) (sq_nonneg _)
        _ = A2 * Real.sqrt A2 := (Finset.sum_mul _ _ _).symm
    have hprod : |H * ∑ i : Fin n, lam i ^ 3| ≤ |H| * (A2 * Real.sqrt A2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcub (abs_nonneg H)
    have hlo : -(|H| * (A2 * Real.sqrt A2)) ≤ H * ∑ i : Fin n, lam i ^ 3 := (abs_le.mp hprod).1
    exact ⟨hcub, by linarith⟩
  · -- (4) Young absorption inequality
    intro a b c hc
    nlinarith [sq_nonneg (a - b)]
  · -- (5) Schoen-Yau asymptotic falloff bounds
    intro g dg d2g r c hr hbd
    have hr_pos : 0 < r := by linarith
    have hr2_pos : 0 < r ^ 2 := pow_pos hr_pos 2
    have h1 : r * |dg| ≤ c := by nlinarith [abs_nonneg g, abs_nonneg d2g]
    have h2 : r ^ 2 * |d2g| ≤ c := by nlinarith [abs_nonneg g, abs_nonneg dg]
    have hdg : |dg| ≤ c / r := (le_div_iff₀' hr_pos).mpr h1
    have hd2g : |d2g| ≤ c / r ^ 2 := (le_div_iff₀' hr2_pos).mpr h2
    have hdg_sq : dg ^ 2 ≤ c ^ 2 / r ^ 2 := by
      have hsq : |dg| ^ 2 ≤ (c / r) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg dg) hdg 2
      rwa [sq_abs, div_pow] at hsq
    exact ⟨hdg, hd2g, hdg_sq⟩
