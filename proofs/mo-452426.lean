import OMAStatements.S_mo_452426

namespace OMA.P_mo_452426
open OMA.S_mo_452426
open PowerSeries Matrix

theorem det_one_sub (B : Matrix (Fin 2) (Fin 2) ℝ) (h : B.det = 1) : (1 - B).det = 2 - B.trace := by
  rw [Matrix.det_fin_two] at h
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  simp
  linear_combination h

theorem cayley (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A.det = 1) : A ^ 2 = A.trace • A - 1 := by
  rw [Matrix.det_fin_two] at h
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
  · linear_combination -h
  · ring
  · ring
  · linear_combination -h

theorem rec_trace (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A.det = 1) (m : ℕ) :
    (A ^ (m + 2)).trace = A.trace * (A ^ (m + 1)).trace - (A ^ m).trace := by
  have : A ^ (m + 2) = A.trace • A ^ (m + 1) - A ^ m := by
    rw [pow_add, cayley A h, mul_sub, mul_one, mul_smul_comm, ← pow_succ]
  rw [this, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

theorem seq_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A.det = 1) (g : ℕ → ℝ) (g0 : g 0 = 2) (g1 : g 1 = A.trace)
    (grec : ∀ m, g (m + 2) = A.trace * g (m + 1) - g m) (m : ℕ) : (A ^ m).trace = g m := by
  have : ∀ m, (A ^ m).trace = g m ∧ (A ^ (m + 1)).trace = g (m + 1) := by
    intro m
    induction m with
    | zero => exact ⟨by rw [g0, pow_zero, Matrix.trace_one]; simp, by rw [pow_one, g1]⟩
    | succ m ih => exact ⟨ih.2, by rw [rec_trace A h, grec, ih.1, ih.2]⟩
  exact (this m).1

theorem hyp_trace (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A.det = 1) (ht : 2 < A.trace) (m : ℕ) (hm : 1 ≤ m) :
    2 < (A ^ m).trace := by
  set r := Real.sqrt (A.trace ^ 2 - 4) with hr
  have hr2 : r ^ 2 = A.trace ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  set l := (A.trace + r) / 2 with hl
  set l' := (A.trace - r) / 2 with hl'
  have hsum : l + l' = A.trace := by rw [hl, hl']; ring
  have hprod : l * l' = 1 := by rw [hl, hl']; linear_combination (-1 / 4 : ℝ) * hr2
  have h1 : 1 < l := by rw [hl]; linarith
  rw [seq_eq A h (fun m => l ^ m + l' ^ m) (by norm_num) (by simpa using hsum) ?_ m]
  · have hp : 1 < l ^ m := one_lt_pow₀ h1 (by omega)
    have hpp : l ^ m * l' ^ m = 1 := by rw [← mul_pow, hprod, one_pow]
    have hq : 0 < l' ^ m := pos_of_mul_pos_right (by rw [hpp]; norm_num) (by positivity)
    nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hp)]
  · intro n
    linear_combination (-(l ^ n + l' ^ n)) * hprod + (l ^ (n + 1) + l' ^ (n + 1)) * hsum

theorem index_pos_hyp (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A.det = 1) (ht : 2 < A.trace) (m : ℕ) (hm : 1 ≤ m) :
    index A m = -1 := by
  have := hyp_trace A h ht m hm
  unfold index
  rw [det_one_sub _ (by rw [Matrix.det_pow, h, one_pow]), if_neg (by linarith)]

theorem index_neg_hyp (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A.det = 1) (ht : A.trace < -2) (m : ℕ) (hm : 1 ≤ m) :
    index A m = (-1) ^ (m + 1) := by
  have hn : (-A).det = 1 := by rw [Matrix.det_neg, h]; simp
  have := hyp_trace (-A) hn (by rw [Matrix.trace_neg]; linarith) m hm
  unfold index
  rw [det_one_sub _ (by rw [Matrix.det_pow, h, one_pow])]
  rcases Nat.even_or_odd m with he | ho
  · rw [he.neg_pow] at this
    rw [if_neg (by linarith), Odd.neg_one_pow (Even.add_one he)]
  · rw [ho.neg_pow, Matrix.trace_neg] at this
    rw [if_pos (by linarith), Even.neg_one_pow (Odd.add_one ho)]

theorem index_ell (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : NondegenerateReturn A) (ht : |A.trace| < 2) (m : ℕ) (hm : 1 ≤ m) :
    index A m = 1 := by
  obtain ⟨h, hnd⟩ := hA
  have hb := abs_lt.mp ht
  set θ := Real.arccos (A.trace / 2) with hθ
  have hc : Real.cos θ = A.trace / 2 := Real.cos_arccos (by linarith [hb.1]) (by linarith [hb.2])
  have hT : (A ^ m).trace = 2 * Real.cos (m * θ) := by
    refine seq_eq A h (fun m => 2 * Real.cos (m * θ)) (by simp) (by simp [hc]; ring) ?_ m
    intro n
    have e1 : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have e2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    have ht2 : A.trace = 2 * Real.cos θ := by rw [hc]; ring
    simp only [e1, e2, ht2, Real.cos_add, Real.cos_sub]
    ring
  have hdet := det_one_sub (A ^ m) (by rw [Matrix.det_pow, h, one_pow])
  have hne := hnd m hm
  have hle : (A ^ m).trace ≤ 2 := by rw [hT]; linarith [Real.cos_le_one (m * θ)]
  unfold index
  rw [if_pos]
  exact lt_of_le_of_ne (by rw [hdet]; linarith) (Ne.symm hne)

theorem uniq (e : ℕ → ℚ) (F G : PowerSeries ℚ) (hF0 : constantCoeff F = 1) (hG0 : constantCoeff G = 1)
    (hF : PowerSeries.derivative ℚ F = F * PowerSeries.mk e) (hG : PowerSeries.derivative ℚ G = G * PowerSeries.mk e) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hF0, hG0]
    | succ n =>
      have h1 := congrArg (coeff n) hF
      have h2 := congrArg (coeff n) hG
      rw [coeff_derivative, coeff_mul] at h1 h2
      have : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 F * coeff p.2 (PowerSeries.mk e)
          = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 G * coeff p.2 (PowerSeries.mk e) := by
        refine Finset.sum_congr rfl (fun p hp => ?_)
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [ih p.1 (by omega)]
      rw [this, ← h2] at h1
      exact mul_right_cancel₀ (by positivity) h1

theorem ode_ell : PowerSeries.derivative ℚ (PowerSeries.mk fun _ => (1 : ℚ)) =
    (PowerSeries.mk fun _ => (1 : ℚ)) * PowerSeries.mk (fun _ => (1 : ℚ)) := by
  ext n
  rw [coeff_derivative, coeff_mul]
  simp [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem ode_lin (σ : ℚ) (hσ : σ ^ 2 = 1) : PowerSeries.derivative ℚ (1 + PowerSeries.C σ * X) =
    (1 + PowerSeries.C σ * X) * PowerSeries.mk (fun n => σ * (-σ) ^ n) := by
  ext n
  rw [coeff_derivative, add_mul, one_mul, mul_assoc]
  cases n with
  | zero => simp [coeff_one, coeff_X, coeff_C_mul]
  | succ n =>
    simp only [map_add, coeff_one, coeff_C_mul, coeff_X, coeff_succ_X_mul, coeff_mk, Nat.succ_ne_zero, if_false,
      zero_add]
    rw [if_neg (by omega), mul_zero, zero_mul, pow_succ]
    ring

theorem sol (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : NondegenerateReturn A) (F : PowerSeries ℚ) (hF : IsZeta A F) :
    (|A.trace| < 2 → F = PowerSeries.mk (fun _ => 1)) ∧ (2 < A.trace → F = 1 - X) ∧ (A.trace < -2 → F = 1 + X) := by
  refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
  · have e : (fun n => index A (n + 1)) = fun _ => (1 : ℚ) := funext fun n => index_ell A hA ht _ (by omega)
    refine uniq (fun _ => 1) _ _ hF.1 (by simp [← coeff_zero_eq_constantCoeff_apply]) ?_ ode_ell
    rw [← e]; exact hF.2
  · have e : (fun n => index A (n + 1)) = fun n => (-1 : ℚ) * (-(-1)) ^ n :=
      funext fun n => by rw [index_pos_hyp A hA.1 ht _ (by omega)]; simp
    have h1 : (1 - X : PowerSeries ℚ) = 1 + PowerSeries.C (-1) * X := by simp [sub_eq_add_neg]
    rw [h1]
    refine uniq _ _ _ hF.1 (by simp) ?_ (ode_lin (-1) (by norm_num))
    rw [← e]; exact hF.2
  · have e : (fun n => index A (n + 1)) = fun n => (1 : ℚ) * (-1) ^ n :=
      funext fun n => by rw [index_neg_hyp A hA.1 ht _ (by omega), one_mul, pow_succ, pow_succ]; ring
    have h1 : (1 + X : PowerSeries ℚ) = 1 + PowerSeries.C 1 * X := by simp
    rw [h1]
    refine uniq _ _ _ hF.1 (by simp) ?_ (ode_lin 1 (by norm_num))
    rw [← e]; exact hF.2

theorem exist (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : NondegenerateReturn A) : ∃ F : PowerSeries ℚ, IsZeta A F := by
  have hne : |A.trace| ≠ 2 := by
    intro h
    have h1 := det_one_sub (A ^ 1) (by rw [pow_one]; exact hA.1)
    have h2 := det_one_sub (A ^ 2) (by rw [Matrix.det_pow, hA.1, one_pow])
    have t2 : (A ^ 2).trace = A.trace ^ 2 - 2 := by
      rw [cayley A hA.1, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      simp; ring
    have : A.trace ^ 2 = 4 := by rw [← sq_abs, h]; norm_num
    exact hA.2 2 (by norm_num) (by rw [h2, t2, this]; norm_num)
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨PowerSeries.mk (fun _ => 1), by simp [← coeff_zero_eq_constantCoeff_apply], ?_⟩
    have e : (fun n => index A (n + 1)) = fun _ => (1 : ℚ) := funext fun n => index_ell A hA h _ (by omega)
    rw [e]; exact ode_ell
  · rcases lt_abs.mp h with h | h
    · refine ⟨1 + PowerSeries.C (-1) * X, by simp, ?_⟩
      have e : (fun n => index A (n + 1)) = fun n => (-1 : ℚ) * (-(-1)) ^ n :=
        funext fun n => by rw [index_pos_hyp A hA.1 h _ (by omega)]; simp
      rw [e]; exact ode_lin (-1) (by norm_num)
    · refine ⟨1 + PowerSeries.C 1 * X, by simp, ?_⟩
      have h' : A.trace < -2 := by linarith
      have e : (fun n => index A (n + 1)) = fun n => (1 : ℚ) * (-1) ^ n :=
        funext fun n => by rw [index_neg_hyp A hA.1 h' _ (by omega), one_mul, pow_succ, pow_succ]; ring
      rw [e]; exact ode_lin 1 (by norm_num)

end OMA.P_mo_452426

open OMA.P_mo_452426 OMA.S_mo_452426
open PowerSeries Matrix
theorem OMA.solution : type_of% @OMA.S_mo_452426.main := by
  refine ⟨sol, exist, ?_⟩
  intro ι _ s A F h n
  rw [coeff_prod, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hco : ∀ i ∈ s, coeff (m i) (F i) =
      if (2 < |(A i).trace| → m i ≤ 1) then (if 2 < (A i).trace ∧ m i = 1 then (-1 : ℚ) else 1) else 0 := by
    intro i hi
    obtain ⟨hA, hne, hF⟩ := h i hi
    have hs := sol (A i) hA (F i) hF
    rcases lt_or_gt_of_ne hne with ht | ht
    · rw [hs.1 ht, coeff_mk, if_pos (fun h' => absurd h' (by linarith)), if_neg]
      rintro ⟨h', _⟩
      linarith [le_abs_self (A i).trace]
    · have hle : (2 < |(A i).trace| → m i ≤ 1) ↔ m i ≤ 1 := ⟨fun f => f ht, fun f _ => f⟩
      simp only [hle]
      rcases lt_abs.mp ht with hp | hp
      · rw [hs.2.1 hp, map_sub, coeff_one, coeff_X]
        rcases Nat.lt_trichotomy (m i) 1 with h0 | h1 | h2
        · have : m i = 0 := by omega
          simp [this]
        · simp [h1, hp]
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
      · have hp' : ¬ 2 < (A i).trace := by linarith
        rw [hs.2.2 (by linarith), map_add, coeff_one, coeff_X]
        rcases Nat.lt_trichotomy (m i) 1 with h0 | h1 | h2
        · have : m i = 0 := by omega
          simp [this]
        · simp [h1, hp']
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  rw [Finset.prod_congr rfl hco]
  split_ifs with hm
  · rw [Finset.prod_congr rfl (fun i hi => if_pos (hm i hi)), Finset.prod_ite]
    simp
  · simp only [not_forall] at hm
    obtain ⟨i, hi, h1, h2⟩ := hm
    exact Finset.prod_eq_zero hi (if_neg (fun f => h2 (f h1)))
