import OMAStatements.S_mo_157376

/-!
# Gevrey index of the formal solutions of u_t = (d/dx)^m u: proofs

Source: https://mathoverflow.net/questions/157376
Credit: @Kay0k1
-/

open OMA.S_mo_157376 Filter Topology

namespace OMA.Proof_mo_157376

lemma deriv_iter_div (c : ℝ) : ∀ (k : ℕ) (f : ℝ → ℝ),
    deriv^[k] (fun y => f y / c) = fun y => deriv^[k] f y / c := by
  intro k
  induction k with
  | zero => intro f; rfl
  | succ k ih =>
    intro f
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h : deriv (fun y => f y / c) = fun y => deriv f y / c :=
      funext fun y => deriv_div_const c
    rw [h, ih]

lemma fact_add_le (a k : ℕ) : (a + k).factorial ≤ a.factorial * (a + k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ]
    calc (a + k + 1) * (a + k).factorial ≤ (a + k + 1) * (a.factorial * (a + k) ^ k) :=
          Nat.mul_le_mul_left _ ih
      _ ≤ (a + k + 1) * (a.factorial * (a + k + 1) ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = a.factorial * (a + k + 1) ^ (k + 1) := by ring

lemma fact_add_ge (a k : ℕ) : a.factorial * (a + 1) ^ k ≤ (a + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ, pow_succ]
    calc a.factorial * ((a + 1) ^ k * (a + 1)) = (a.factorial * (a + 1) ^ k) * (a + 1) := by ring
      _ ≤ (a + k).factorial * (a + k + 1) := Nat.mul_le_mul ih (by omega)
      _ = (a + k + 1) * (a + k).factorial := by ring

lemma mult_le (m n : ℕ) : (m * n).factorial ≤ m ^ (m * n) * n.factorial ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := fact_add_le (m * n) m
    rw [show m * n + m = m * (n + 1) by ring] at h1
    calc (m * (n + 1)).factorial ≤ (m * n).factorial * (m * (n + 1)) ^ m := h1
      _ ≤ (m ^ (m * n) * n.factorial ^ m) * (m * (n + 1)) ^ m := Nat.mul_le_mul_right _ ih
      _ = m ^ (m * (n + 1)) * (n + 1).factorial ^ m := by
          have e : m ^ (m * (n + 1)) = m ^ (m * n) * m ^ m := by rw [mul_add, mul_one, pow_add]
          rw [e, Nat.factorial_succ, mul_pow, mul_pow]
          ring

lemma fact_ge (m n : ℕ) (hm : 1 ≤ m) : n.factorial ^ m ≤ (m * n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := fact_add_ge (m * n) m
    rw [show m * n + m = m * (n + 1) by ring] at h1
    have h2 : n + 1 ≤ m * n + 1 := by
      have : n ≤ m * n := Nat.le_mul_of_pos_left n (by omega)
      omega
    calc (n + 1).factorial ^ m = n.factorial ^ m * (n + 1) ^ m := by
          rw [Nat.factorial_succ, mul_pow, mul_comm]
      _ ≤ (m * n).factorial * (m * n + 1) ^ m :=
          Nat.mul_le_mul ih (Nat.pow_le_pow_left h2 _)
      _ ≤ (m * (n + 1)).factorial := h1

lemma iD_phi0 : ∀ (k : ℕ) (x : ℝ), x ≠ 1 →
    iteratedDeriv k phi0 x = (k.factorial : ℝ) * ((1 - x) ^ (k + 1))⁻¹ := by
  intro k
  induction k with
  | zero => intro x _; simp [phi0]
  | succ k ih =>
    intro x hx
    have hx' : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    have hev : iteratedDeriv k phi0 =ᶠ[𝓝 x]
        fun y => (k.factorial : ℝ) * ((1 - y) ^ (k + 1))⁻¹ :=
      (eventually_ne_nhds hx).mono fun y hy => ih y hy
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have h3 := ((h1.pow (k + 1)).inv (pow_ne_zero _ hx')).const_mul (k.factorial : ℝ)
    have hd : HasDerivAt (fun y => (k.factorial : ℝ) * ((1 - y) ^ (k + 1))⁻¹)
        ((k.factorial : ℝ) * (-(((k + 1 : ℕ) : ℝ) * (1 - x) ^ (k + 1 - 1) * -1)
          / ((1 - x) ^ (k + 1)) ^ 2)) x := h3
    rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma coef_phi0 (m n : ℕ) (x : ℝ) (hx : x < 1) :
    coef m phi0 n x = ((m * n).factorial : ℝ) / ((n.factorial : ℝ) * (1 - x) ^ (m * n + 1)) := by
  have h1x : 1 - x ≠ 0 := by
    have : 0 < 1 - x := by linarith
    exact this.ne'
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [coef, iD_phi0 _ _ hx.ne]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

lemma lower (m n : ℕ) (x : ℝ) (hm : 1 ≤ m) (hx : x < 1) :
    (n.factorial : ℝ) ^ (m - 1) * (((1 - x) ^ m)⁻¹) ^ n * (1 - x)⁻¹ ≤ |coef m phi0 n x| := by
  have h1x : 0 < 1 - x := by linarith
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [coef_phi0 m n x hx, abs_of_pos (by positivity)]
  have hf : (n.factorial : ℝ) ^ m ≤ ((m * n).factorial : ℝ) := by exact_mod_cast fact_ge m n hm
  have e2 : (n.factorial : ℝ) ^ (m - 1) * n.factorial = (n.factorial : ℝ) ^ m :=
    pow_sub_one_mul (by omega) _
  have e3 : (1 - x) ^ (m * n + 1) = ((1 - x) ^ m) ^ n * (1 - x) := by rw [pow_succ, pow_mul]
  have hP : (0 : ℝ) < (1 - x) ^ m := pow_pos h1x m
  rw [e3, le_div_iff₀ (by positivity)]
  calc (n.factorial : ℝ) ^ (m - 1) * (((1 - x) ^ m)⁻¹) ^ n * (1 - x)⁻¹
        * ((n.factorial : ℝ) * (((1 - x) ^ m) ^ n * (1 - x)))
        = (n.factorial : ℝ) ^ (m - 1) * n.factorial := by
          rw [inv_pow]
          field_simp
    _ = (n.factorial : ℝ) ^ m := e2
    _ ≤ ((m * n).factorial : ℝ) := hf

lemma pow_rpow_swap {A : ℝ} (hA : 0 ≤ A) (n : ℕ) (r : ℝ) : (A ^ n) ^ r = (A ^ r) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hA, ← Real.rpow_mul hA, mul_comm]

lemma sharp (m : ℕ) (x s : ℝ) (hm : 1 ≤ m) (hx : x < 1) (hs : s < (m : ℝ) - 1) :
    ¬ ∃ C B : ℝ, ∀ᶠ n in atTop, |coef m phi0 n x| ≤ C * B ^ n * (n.factorial : ℝ) ^ s := by
  rintro ⟨C, B, hev⟩
  have h1x : 0 < 1 - x := by linarith
  set δ : ℝ := (m : ℝ) - 1 - s with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hq : 0 < ((1 - x) ^ m)⁻¹ := by positivity
  have hq0 : 0 < (1 - x)⁻¹ := by positivity
  have hK : 0 ≤ |C| / (1 - x)⁻¹ := by positivity
  have hA : 0 ≤ |B| / ((1 - x) ^ m)⁻¹ := by positivity
  have hev2 : ∀ᶠ n in atTop, (n.factorial : ℝ) ^ δ
      ≤ (|C| / (1 - x)⁻¹) * (|B| / ((1 - x) ^ m)⁻¹) ^ n := by
    filter_upwards [hev] with n hn
    have hl := lower m n x hm hx
    have hnf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hsplit : (n.factorial : ℝ) ^ (m - 1)
        = (n.factorial : ℝ) ^ s * (n.factorial : ℝ) ^ δ := by
      rw [← Real.rpow_add hnf, ← Real.rpow_natCast]
      congr 1
      rw [hδ, Nat.cast_sub hm]
      push_cast
      ring
    have hs0 : 0 < (n.factorial : ℝ) ^ s := Real.rpow_pos_of_pos hnf s
    have hCB : C * B ^ n ≤ |C| * |B| ^ n := by
      calc C * B ^ n ≤ |C * B ^ n| := le_abs_self _
        _ = |C| * |B| ^ n := by rw [abs_mul, abs_pow]
    have h3 : (n.factorial : ℝ) ^ s * ((n.factorial : ℝ) ^ δ * (((1 - x) ^ m)⁻¹) ^ n * (1 - x)⁻¹)
        ≤ (n.factorial : ℝ) ^ s * (|C| * |B| ^ n) := by
      calc (n.factorial : ℝ) ^ s * ((n.factorial : ℝ) ^ δ * (((1 - x) ^ m)⁻¹) ^ n * (1 - x)⁻¹)
            = (n.factorial : ℝ) ^ (m - 1) * (((1 - x) ^ m)⁻¹) ^ n * (1 - x)⁻¹ := by
              rw [hsplit]; ring
        _ ≤ |coef m phi0 n x| := hl
        _ ≤ C * B ^ n * (n.factorial : ℝ) ^ s := hn
        _ ≤ |C| * |B| ^ n * (n.factorial : ℝ) ^ s := mul_le_mul_of_nonneg_right hCB hs0.le
        _ = (n.factorial : ℝ) ^ s * (|C| * |B| ^ n) := by ring
    have h4 := le_of_mul_le_mul_left h3 hs0
    have e : (|C| / (1 - x)⁻¹) * (|B| / ((1 - x) ^ m)⁻¹) ^ n
        = |C| * |B| ^ n / ((((1 - x) ^ m)⁻¹) ^ n * (1 - x)⁻¹) := by
      rw [div_pow]
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have hev3 : ∀ᶠ n in atTop, (n.factorial : ℝ)
      ≤ (|C| / (1 - x)⁻¹) ^ δ⁻¹ * ((|B| / ((1 - x) ^ m)⁻¹) ^ δ⁻¹) ^ n := by
    filter_upwards [hev2] with n hn
    have hnf : (0 : ℝ) ≤ n.factorial := by positivity
    have h := Real.rpow_le_rpow (by positivity) hn (inv_nonneg.2 hδ0.le)
    rw [Real.rpow_rpow_inv hnf hδ0.ne', Real.mul_rpow hK (pow_nonneg hA n)] at h
    have e : ((|B| / ((1 - x) ^ m)⁻¹) ^ n) ^ δ⁻¹ = ((|B| / ((1 - x) ^ m)⁻¹) ^ δ⁻¹) ^ n :=
      pow_rpow_swap hA n δ⁻¹
    rw [e] at h
    exact h
  set c : ℝ := (|B| / ((1 - x) ^ m)⁻¹) ^ δ⁻¹ with hc
  set K' : ℝ := (|C| / (1 - x)⁻¹) ^ δ⁻¹ with hK'
  have hc0 : 0 ≤ c := Real.rpow_nonneg hA _
  have hK0 : 0 ≤ K' := Real.rpow_nonneg hK _
  have hlim := (Real.summable_pow_div_factorial c).tendsto_atTop_zero
  have hev4 := hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (K' + 1)))
  obtain ⟨n, hn1, hn2⟩ := (hev3.and hev4).exists
  have hnf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_lt_div_iff₀ hnf (by positivity)] at hn2
  have := pow_nonneg hc0 n
  nlinarith

end OMA.Proof_mo_157376

open OMA.Proof_mo_157376 in
theorem OMA.solution : type_of% @OMA.S_mo_157376.main := by
  refine ⟨?_, ?_, ?_, coef_phi0, sharp, ?_⟩
  · intro m φ x
    simp [coef]
  · intro m φ n x
    have hfun : coef m φ n = fun y => iteratedDeriv (m * n) φ y / (n.factorial : ℝ) := rfl
    rw [hfun, deriv_iter_div, coef]
    beta_reduce
    simp only [iteratedDeriv_eq_iterate]
    rw [← Function.iterate_add_apply, show m + m * n = m * (n + 1) by ring, Nat.factorial_succ,
      Nat.cast_mul]
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    push_cast
    field_simp
  · intro m φ C A x hm hA hb n
    have hC : 0 ≤ C := by
      have h0 := hb 0
      simp only [iteratedDeriv_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one] at h0
      exact (abs_nonneg _).trans h0
    have hk := hb (m * n)
    have hf : ((m * n).factorial : ℝ) ≤ (m : ℝ) ^ (m * n) * (n.factorial : ℝ) ^ m := by
      exact_mod_cast mult_le m n
    have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    rw [coef, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    have e1 : ((m : ℝ) ^ m * A ^ m) ^ n = (m : ℝ) ^ (m * n) * A ^ (m * n) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    have e2 : (n.factorial : ℝ) ^ (m - 1) * n.factorial = (n.factorial : ℝ) ^ m :=
      pow_sub_one_mul (by omega) _
    calc |iteratedDeriv (m * n) φ x| ≤ C * A ^ (m * n) * ((m * n).factorial : ℝ) := hk
      _ ≤ C * A ^ (m * n) * ((m : ℝ) ^ (m * n) * (n.factorial : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hf (mul_nonneg hC (pow_nonneg hA _))
      _ = C * ((m : ℝ) ^ m * A ^ m) ^ n * (n.factorial : ℝ) ^ (m - 1) * n.factorial := by
          rw [e1, ← e2]
          ring
  · intro m x t hm hx ht hsum
    have h1 := hsum.tendsto_atTop_zero.norm
    rw [norm_zero] at h1
    have h2 := h1.eventually (ge_mem_nhds one_pos)
    refine sharp m x 0 (by omega) hx (by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith) ⟨1, |t|⁻¹, h2.mono fun n hn => ?_⟩
    have htp : 0 < |t| ^ n := pow_pos (abs_pos.2 ht) n
    rw [Real.norm_eq_abs, abs_mul, abs_pow] at hn
    rw [Real.rpow_zero, mul_one, one_mul, inv_pow, ← one_div, le_div_iff₀ htp]
    exact hn
