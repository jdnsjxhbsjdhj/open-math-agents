import OMAStatements.S_mo_413474
import Mathlib

open OMA.S_mo_413474

open PowerSeries

theorem exists_td : ∃ Td : PowerSeries ℚ, Td * (1 - rescale (-1 : ℚ) (exp ℚ)) = X := by
  refine ⟨rescale (-1 : ℚ) (bernoulliPowerSeries ℚ), ?_⟩
  have h := congrArg (rescale (-1 : ℚ)) (bernoulliPowerSeries_mul_exp_sub_one ℚ)
  rw [map_mul, map_sub, map_one, rescale_X] at h
  have hC : (C (-1 : ℚ)) = -1 := by rw [map_neg, map_one]
  rw [hC] at h
  linear_combination -h

theorem OMA.solution : type_of% @OMA.S_mo_413474.main := by
  obtain ⟨B, hB⟩ := exists_td
  refine ⟨B, hB, ?_⟩
  set E : ℚ → PowerSeries ℚ := fun d => rescale d (exp ℚ) with hE
  have hEadd : ∀ x y : ℚ, E x * E y = E (x + y) := fun x y => exp_mul_exp_eq_exp_add x y
  have hE0 : E 0 = 1 := by
    simp only [hE, rescale_zero, RingHom.comp_apply, constantCoeff_exp, map_one]
  have hE1 : d⁄dX ℚ (E (-1)) = -E (-1) := by
    ext k
    simp only [hE, coeff_derivative, coeff_rescale, coeff_exp, map_neg, Algebra.algebraMap_self,
      RingHom.id_apply]
    rw [Nat.factorial_succ]
    push_cast
    have : (k.factorial : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  set u : PowerSeries ℚ := 1 - E (-1) with hu
  have hBu : B * u = X := hB
  have hdu : d⁄dX ℚ u = 1 - u := by
    rw [hu, map_sub, Derivation.map_one_eq_zero, hE1]
    ring
  have hdB : d⁄dX ℚ B * u + B * (1 - u) = 1 := by
    have h := congrArg (d⁄dX ℚ) hBu
    rw [Derivation.leibniz, derivative_X, hdu] at h
    simp only [smul_eq_mul] at h
    linear_combination h
  have hXB : X * d⁄dX ℚ B = B - B ^ 2 + X * B := by
    linear_combination B * hdB + (B - d⁄dX ℚ B) * hBu
  have h0 : constantCoeff B = 1 := by
    have h := congrArg (constantCoeff) hdB
    have hu0 : constantCoeff u = 0 := by
      rw [hu, map_sub, map_one, hE]
      simp only
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
      simp
    simpa [hu0] using h
  have hdiag : ∀ n, coeff n (B ^ (n + 1)) = 1 := by
    intro n
    induction n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply]
      simp [h0]
    | succ n ih =>
      have hpow : X * d⁄dX ℚ (B ^ (n + 1)) =
          C ((n : ℚ) + 1) * (B ^ (n + 1) - B ^ (n + 2) + X * B ^ (n + 1)) := by
        rw [Derivation.leibniz_pow]
        simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, map_add, map_natCast, map_one,
          Nat.cast_add, Nat.cast_one]
        linear_combination (((n : PowerSeries ℚ) + 1) * B ^ n) * hXB
      have h := congrArg (coeff (n + 1)) hpow
      rw [coeff_succ_X_mul, coeff_derivative, coeff_C_mul, map_add, map_sub,
        coeff_succ_X_mul, ih] at h
      have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ hn
      linear_combination h
  set F : ℕ → ℚ → ℚ := fun n d => coeff n (E d * B ^ (n + 1)) with hF
  have hrec : ∀ (n : ℕ) (d : ℚ), F (n + 1) (d + 1) = F (n + 1) d + F n (d + 1) := by
    intro n d
    have h1 : E (d + 1) * E (-1) = E d := by
      rw [hEadd]
      congr 1
      ring
    have h2 : E (d + 1) * B ^ (n + 2) - E d * B ^ (n + 2) = X * (E (d + 1) * B ^ (n + 1)) := by
      rw [← hBu, hu, ← h1]
      ring
    have h := congrArg (coeff (n + 1)) h2
    rw [map_sub, coeff_succ_X_mul] at h
    simp only [hF]
    linear_combination h
  have hF0 : ∀ n, F n 0 = 1 := by
    intro n
    simp only [hF, hE0, one_mul]
    exact hdiag n
  have hFz : ∀ d : ℚ, F 0 d = 1 := by
    intro d
    simp only [hF]
    rw [coeff_zero_eq_constantCoeff_apply, map_mul]
    have : constantCoeff (E d) = 1 := by
      rw [hE]
      simp only
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
      simp
    simp [this, h0]
  have hmain : ∀ (n : ℕ) (d : ℤ), F n d = Ring.choose ((d : ℚ) + n) n := by
    intro n
    induction n with
    | zero =>
      intro d
      rw [hFz, Ring.choose_zero_right]
    | succ n ih =>
      intro d
      have hc : ∀ e : ℤ, Ring.choose (((e + 1 : ℤ) : ℚ) + (n + 1 : ℕ)) (n + 1) =
          Ring.choose ((e : ℚ) + (n + 1 : ℕ)) (n + 1) +
            Ring.choose (((e + 1 : ℤ) : ℚ) + (n : ℕ)) n := by
        intro e
        have h1 : ((e + 1 : ℤ) : ℚ) + (n + 1 : ℕ) = ((e : ℚ) + (n + 1 : ℕ)) + 1 := by
          push_cast; ring
        have h2 : ((e + 1 : ℤ) : ℚ) + (n : ℕ) = (e : ℚ) + (n + 1 : ℕ) := by
          push_cast; ring
        rw [h1, h2, Ring.choose_succ_succ, add_comm]
      have hr : ∀ e : ℤ, F (n + 1) ((e + 1 : ℤ) : ℚ) = F (n + 1) (e : ℚ) + F n ((e + 1 : ℤ) : ℚ) := by
        intro e
        push_cast
        exact hrec n e
      induction d using Int.induction_on with
      | zero =>
        rw [Int.cast_zero, hF0, zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
      | succ i hi =>
        rw [hr, hc, hi, ih]
      | pred i hi =>
        have e1 := hr (-(i : ℤ) - 1)
        have e2 := hc (-(i : ℤ) - 1)
        rw [sub_add_cancel] at e1 e2
        rw [ih] at e1
        linear_combination hi - e1 + e2
  refine ⟨fun n d => hmain n d, fun n d => ?_⟩
  have h := hmain n (d : ℤ)
  simp only [hF, hE, Int.cast_natCast] at h
  rw [h, Sym.card_sym_eq_choose, Fintype.card_fin, ← Nat.cast_add, Ring.choose_natCast]
  congr 1
  have : n + 1 + d - 1 = d + n := by omega
  rw [this, Nat.choose_symm_add]
