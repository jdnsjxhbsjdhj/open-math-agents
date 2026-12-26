import OMAStatements.S_mo_239428

open OMA.S_mo_239428 PowerSeries

namespace OMA.S_mo_239428

private lemma x_mul_toddQuot :
    (X : PowerSeries ℚ) * toddQuot = 1 - rescale (-1 : ℚ) (exp ℚ) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul,
      coeff_zero_eq_constantCoeff_apply, map_sub, map_one,
      ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
    simp
  | succ k =>
    rw [coeff_succ_X_mul, map_sub, coeff_rescale, coeff_exp]
    simp only [toddQuot, coeff_mk, coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_sub,
      show ∀ x : ℚ, (algebraMap ℚ ℚ) x = x from fun _ => rfl]
    have hpow : (-1 : ℚ) ^ (k + 1) = -((-1 : ℚ) ^ k) := by ring
    rw [hpow]
    ring

private lemma toddQuot_isUnit : IsUnit toddQuot := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h0 : constantCoeff toddQuot = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [toddQuot]
  rw [h0]
  exact isUnit_one

private lemma exists_unique_todd :
    ∃! Td : PowerSeries ℚ,
      Td * (1 - rescale (-1 : ℚ) (exp ℚ)) = X := by
  rcases toddQuot_isUnit with ⟨u, hu⟩
  refine ⟨((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ), ?_, ?_⟩
  · rw [← x_mul_toddQuot, ← hu]
    calc ((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * (X * (u : PowerSeries ℚ))
        = X * (((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * (u : PowerSeries ℚ)) := by ring
      _ = X * 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = X := mul_one X
  · intro Td hTd
    rw [← x_mul_toddQuot, ← hu] at hTd
    have hXne : (X : PowerSeries ℚ) ≠ 0 := PowerSeries.X_ne_zero
    have hmul : X * (Td * (u : PowerSeries ℚ) - 1) = 0 := by linear_combination hTd
    have hsub : Td * (u : PowerSeries ℚ) - 1 = 0 := (mul_eq_zero.mp hmul).resolve_left hXne
    have h1 : Td * (u : PowerSeries ℚ) = 1 := sub_eq_zero.mp hsub
    calc Td = Td * ((u : PowerSeries ℚ) * ((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = (Td * (u : PowerSeries ℚ)) * ((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by ring
      _ = 1 * ((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by rw [h1]
      _ = ((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := one_mul _

private lemma exp_rescale_mul (a b : ℚ) :
    rescale a (exp ℚ) * rescale b (exp ℚ) = rescale (a + b) (exp ℚ) := by
  ext n
  rw [coeff_mul, coeff_rescale, coeff_exp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (rescale a (exp ℚ)) * coeff j (rescale b (exp ℚ))) n]
  simp only [coeff_rescale, coeff_exp, show ∀ x : ℚ, (algebraMap ℚ ℚ) x = x from fun _ => rfl]
  have hsum : (∑ k ∈ Finset.range (n + 1),
      a ^ k * (1 / (k.factorial : ℚ)) * (b ^ (n - k) * (1 / ((n - k).factorial : ℚ)))) =
      (1 / (n.factorial : ℚ)) * ∑ k ∈ Finset.range (n + 1),
        a ^ k * b ^ (n - k) * (n.choose k : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Finset.mem_range] at hk
    have hle : k ≤ n := by omega
    have hchoose : (n.choose k : ℚ) = (n.factorial : ℚ) / ((k.factorial : ℚ) * ((n - k).factorial : ℚ)) := by
      have h : (n.choose k : ℚ) * ((k.factorial : ℚ) * ((n - k).factorial : ℚ)) = (n.factorial : ℚ) := by
        exact_mod_cast (by
          have := Nat.choose_mul_factorial_mul_factorial hle
          linarith : n.choose k * (k.factorial * (n - k).factorial) = n.factorial)
      have hfk : (k.factorial : ℚ) ≠ 0 := by positivity
      have hfnk : ((n - k).factorial : ℚ) ≠ 0 := by positivity
      rw [eq_div_iff (mul_ne_zero hfk hfnk)]
      exact h
    rw [hchoose]
    have hfn : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  rw [hsum, ← add_pow a b n]
  ring

private lemma todd_func_eq (Td : PowerSeries ℚ)
    (hTd : Td * (1 - rescale (-1 : ℚ) (exp ℚ)) = X) :
    rescale (-1 : ℚ) Td = rescale (-1 : ℚ) (exp ℚ) * Td ∧
    Td - rescale (-1 : ℚ) Td = X := by
  have hres_inv : ∀ f : PowerSeries ℚ, rescale (-1 : ℚ) (rescale (-1 : ℚ) f) = f := by
    intro f
    ext n
    simp only [coeff_rescale]
    rw [← mul_assoc, ← mul_pow]
    norm_num
  have hexp_mul : rescale (-1 : ℚ) (exp ℚ) * rescale (1 : ℚ) (exp ℚ) = 1 := by
    rw [exp_rescale_mul]
    simp
  have hres1 : rescale (1 : ℚ) (exp ℚ) = exp ℚ := by
    ext n; simp
  rw [hres1] at hexp_mul
  have hres_eq := congrArg (rescale (-1 : ℚ)) hTd
  rw [map_mul, map_sub, map_one, hres_inv, rescale_X] at hres_eq
  have hmul : rescale (-1 : ℚ) Td * (1 - exp ℚ) = -X := by simpa using hres_eq
  have hmul2 : (rescale (-1 : ℚ) (exp ℚ) * Td) * (1 - exp ℚ) = -X := by
    calc (rescale (-1 : ℚ) (exp ℚ) * Td) * (1 - exp ℚ)
        = Td * (rescale (-1 : ℚ) (exp ℚ) - rescale (-1 : ℚ) (exp ℚ) * exp ℚ) := by ring
      _ = Td * (rescale (-1 : ℚ) (exp ℚ) - 1) := by rw [hexp_mul]
      _ = -(Td * (1 - rescale (-1 : ℚ) (exp ℚ))) := by ring
      _ = -X := by rw [hTd]
  have huniq : rescale (-1 : ℚ) Td = rescale (-1 : ℚ) (exp ℚ) * Td := by
    have hdiff : (rescale (-1 : ℚ) Td - rescale (-1 : ℚ) (exp ℚ) * Td) * (1 - exp ℚ) = 0 := by
      rw [sub_mul, hmul, hmul2, sub_self]
    have hne : (1 - exp ℚ : PowerSeries ℚ) ≠ 0 := by
      intro h0
      have h1 := congrArg (coeff 1) h0
      simp [coeff_exp] at h1
    -- More directly, 1 - exp ℚ = -X * rescale (-1) toddQuot
    have hfac : (1 - exp ℚ) = -(X * rescale (-1 : ℚ) toddQuot) := by
      have := congrArg (rescale (-1 : ℚ)) x_mul_toddQuot
      rw [map_mul, rescale_X, map_sub, map_one, hres_inv, map_neg, map_one] at this
      linear_combination -this
    rw [hfac] at hdiff
    have hunit : IsUnit (rescale (-1 : ℚ) toddQuot) :=
      toddQuot_isUnit.map (rescale (-1 : ℚ))
    have hXne : (X : PowerSeries ℚ) ≠ 0 := PowerSeries.X_ne_zero
    have h1 : rescale (-1 : ℚ) Td - rescale (-1 : ℚ) (exp ℚ) * Td = 0 := by
      have h2 : (rescale (-1 : ℚ) Td - rescale (-1 : ℚ) (exp ℚ) * Td) * X *
          rescale (-1 : ℚ) toddQuot = 0 := by linear_combination -hdiff
      rcases hunit with ⟨v, hv⟩
      rw [← hv] at h2
      have h3 : (rescale (-1 : ℚ) Td - rescale (-1 : ℚ) (exp ℚ) * Td) * X = 0 := by
        have := congrArg (· * ((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) h2
        simpa [mul_assoc, ← Units.val_mul] using this
      exact (mul_eq_zero.mp h3).resolve_right hXne
    exact sub_eq_zero.mp h1
  refine ⟨huniq, ?_⟩
  rw [huniq]
  linear_combination hTd

private lemma todd_coeffs (Td : PowerSeries ℚ)
    (hTd : Td * (1 - rescale (-1 : ℚ) (exp ℚ)) = X) :
    coeff 0 Td = 1 ∧ coeff 1 Td = 1 / 2 ∧ coeff 2 Td = 1 / 12 ∧
    coeff 3 Td = 0 ∧ coeff 4 Td = -1 / 720 ∧ coeff 5 Td = 0 := by
  have hmul : Td * toddQuot = 1 := by
    rw [← x_mul_toddQuot] at hTd
    have hXne : (X : PowerSeries ℚ) ≠ 0 := PowerSeries.X_ne_zero
    have : X * (Td * toddQuot - 1) = 0 := by linear_combination hTd
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hXne)
  have hq : ∀ n : ℕ, coeff n toddQuot = (-1 : ℚ) ^ n / ((n + 1).factorial : ℚ) := by
    intro n; simp [toddQuot]
  have hc : ∀ n : ℕ, coeff n (Td * toddQuot) = coeff n (1 : PowerSeries ℚ) := fun n =>
    congrArg (coeff n) hmul
  have c0 : coeff 0 Td = 1 := by
    have := hc 0
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i Td * coeff j toddQuot) 0] at this
    simpa [hq, coeff_zero_eq_constantCoeff_apply] using this
  have c1 : coeff 1 Td = 1 / 2 := by
    have := hc 1
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i Td * coeff j toddQuot) 1] at this
    simp [Finset.sum_range_succ, hq, c0, Nat.factorial] at this
    linarith
  have c2 : coeff 2 Td = 1 / 12 := by
    have := hc 2
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i Td * coeff j toddQuot) 2] at this
    simp [Finset.sum_range_succ, hq, c0, c1, Nat.factorial] at this
    linarith
  have c3 : coeff 3 Td = 0 := by
    have := hc 3
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i Td * coeff j toddQuot) 3] at this
    simp [Finset.sum_range_succ, hq, c0, c1, c2, Nat.factorial] at this
    linarith
  have c4 : coeff 4 Td = -1 / 720 := by
    have := hc 4
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i Td * coeff j toddQuot) 4] at this
    simp [Finset.sum_range_succ, hq, c0, c1, c2, c3, Nat.factorial] at this
    linarith
  have c5 : coeff 5 Td = 0 := by
    have := hc 5
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i Td * coeff j toddQuot) 5] at this
    simp [Finset.sum_range_succ, hq, c0, c1, c2, c3, c4, Nat.factorial] at this
    linarith
  exact ⟨c0, c1, c2, c3, c4, c5⟩

end OMA.S_mo_239428

theorem OMA.solution : type_of% @OMA.S_mo_239428.main := by
  refine ⟨x_mul_toddQuot, exists_unique_todd, todd_func_eq, todd_coeffs, exp_rescale_mul, ?_⟩
  intro d g
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (1 + C (d : ℚ) * X) * coeff j (1 + C ((1 - g : ℤ) : ℚ) * X)) 1]
  simp [Finset.sum_range_succ]
  push_cast
  ring
