import OMAStatements.S_mo_426263

open OMA.S_mo_426263 Polynomial

section curvature

lemma pd_fst {m : ℕ} (F : ℝ → ℝ) (x : Fin (m + 3) → ℝ) (hF : DifferentiableAt ℝ F (x 0))
    (i : Fin (m + 3)) :
    pd i (fun y => F (y 0)) x = if i = 0 then deriv F (x 0) else 0 := by
  have h1 : HasFDerivAt (fun y : Fin (m + 3) → ℝ => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 3) => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 3) => ℝ) 0).hasFDerivAt
  have h2 := hF.hasDerivAt.comp_hasFDerivAt x h1
  have h3 : fderiv ℝ (fun y : Fin (m + 3) → ℝ => F (y 0)) x = _ := h2.fderiv
  rw [pd, h3]
  by_cases h : i = 0
  · subst h; simp
  · simp [h, Pi.single_apply, Ne.symm h]

/-- Kronecker symbol. -/
def dl {n : ℕ} (a b : Fin n) : ℝ := if a = b then 1 else 0

/-- Structure constants of the Christoffel symbols. -/
def ee {m : ℕ} (k i j : Fin (m + 3)) : ℝ := dl i 0 * dl j k + dl j 0 * dl i k - dl k 0 * dl i j

lemma christoffel_deform (m : ℕ) (a : ℝ → ℝ) (ha : Differentiable ℝ a) (k i j : Fin (m + 3)) :
    christoffel (fun x => Matrix.diagonal fun _ => Real.exp (2 * a (x 0))) k i j =
      fun x => deriv a (x 0) * ee k i j := by
  funext x
  have hE : ∀ s, HasDerivAt (fun s => Real.exp (2 * a s))
      (Real.exp (2 * a s) * (2 * deriv a s)) s :=
    fun s => ((ha s).hasDerivAt.const_mul 2).exp
  have hpd : ∀ i j l : Fin (m + 3), pd i (fun y : Fin (m + 3) → ℝ =>
      (Matrix.diagonal (fun _ => Real.exp (2 * a (y 0))) : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ)
        j l) x = dl i 0 * dl j l * (Real.exp (2 * a (x 0)) * (2 * deriv a (x 0))) := by
    intro i j l
    by_cases h : j = l
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      rw [pd_fst (fun s => Real.exp (2 * a s)) x (hE _).differentiableAt, (hE _).deriv]
      by_cases h0 : i = 0 <;> simp [dl, h0]
    · simp only [Matrix.diagonal_apply_ne _ h]
      simp [pd, dl, h]
  have hinv : (Matrix.diagonal (fun _ => Real.exp (2 * a (x 0))) :
      Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ)⁻¹ =
      Matrix.diagonal fun _ => (Real.exp (2 * a (x 0)))⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext _
    exact inv_mul_cancel₀ (Real.exp_ne_zero _)
  have hne := Real.exp_ne_zero (2 * a (x 0))
  rw [christoffel, Finset.sum_eq_single k]
  · simp only [hpd, hinv, Matrix.diagonal_apply_eq, ee]
    field_simp
  · intro l _ hl
    simp only [hinv]
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hl), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ k) h

lemma sum_dl {n : ℕ} (b : Fin n) (f : Fin n → ℝ) : ∑ k, dl k b * f k = f b := by
  simp [dl]

lemma dl_comm {n : ℕ} (a b : Fin n) : dl a b = dl b a := by
  simp [dl, eq_comm]

lemma dl_self {n : ℕ} (a : Fin n) : dl a a = 1 := by simp [dl]

lemma ee_trace {m : ℕ} (i : Fin (m + 3)) : ∑ k, ee k i k = (m + 3) * dl i 0 := by
  have h : ∀ k : Fin (m + 3), ee k i k = dl i 0 := by
    intro k
    rw [ee, dl_self, dl_comm i k]
    ring
  simp [h]

lemma ee_trace' {m : ℕ} (l : Fin (m + 3)) : ∑ k, ee k k l = (m + 3) * dl l 0 := by
  have h : ∀ k : Fin (m + 3), ee k k l = dl l 0 := by
    intro k
    rw [ee, dl_self, dl_comm l k]
    ring
  simp [h]

lemma ee_quad {m : ℕ} (i j : Fin (m + 3)) :
    ∑ k, ∑ l, (ee k k l * ee l i j - ee k j l * ee l i k) =
      (m + 1) * (dl i 0 * dl j 0 - dl i j) := by
  have h1 : ∑ k : Fin (m + 3), ∑ l, ee k k l * ee l i j = (m + 3) * ee 0 i j := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ee_trace']
    simp only [mul_assoc, ← Finset.mul_sum, sum_dl]
  have h2 : ∀ k : Fin (m + 3), ∑ l, ee k j l * ee l i k =
      dl j 0 * ee k i k + dl j k * ee 0 i k - dl k 0 * ee j i k := by
    intro k
    have : ∀ l : Fin (m + 3), ee k j l * ee l i k =
        dl l k * (dl j 0 * ee l i k) + dl l 0 * (dl j k * ee l i k)
          - dl l j * (dl k 0 * ee l i k) := by
      intro l
      rw [ee, dl_comm j l]
      ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_dl]
  have h3 : ∑ k : Fin (m + 3), (dl j 0 * ee k i k + dl j k * ee 0 i k - dl k 0 * ee j i k) =
      dl j 0 * ((m + 3) * dl i 0) + ee 0 i j - ee j i 0 := by
    have : ∀ k : Fin (m + 3), dl j k * ee 0 i k = dl k j * ee 0 i k := by
      intro k; rw [dl_comm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_dl, ← Finset.mul_sum,
      ee_trace, this]
  simp only [Finset.sum_sub_distrib, h1, h2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h3
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h3]
  simp only [ee, dl_self, dl_comm (0 : Fin (m + 3)) j]
  ring

lemma ricciForm_deform (m : ℕ) (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (x v : Fin (m + 3) → ℝ) :
    ricciForm (fun x => Matrix.diagonal fun _ => Real.exp (2 * a (x 0))) x v =
      -deriv (deriv a) (x 0) * ((m + 1) * v 0 ^ 2 + ∑ i, v i ^ 2) +
        (m + 1) * deriv a (x 0) ^ 2 * (v 0 ^ 2 - ∑ i, v i ^ 2) := by
  have h1 : Differentiable ℝ a := ha.differentiable (by simp)
  have h2 : Differentiable ℝ (deriv a) :=
    ((contDiff_infty_iff_deriv.1 ha).2).differentiable (by simp)
  have hpd : ∀ l k i j : Fin (m + 3), pd l (fun x : Fin (m + 3) → ℝ => deriv a (x 0) * ee k i j) x
      = dl l 0 * (deriv (deriv a) (x 0) * ee k i j) := by
    intro l k i j
    rw [pd_fst (fun s => deriv a s * ee k i j) x ((h2 _).mul_const _), deriv_mul_const (h2 _)]
    by_cases h0 : l = 0 <;> simp [dl, h0]
  have hric : ∀ i j, ricci (fun x : Fin (m + 3) → ℝ =>
      (Matrix.diagonal fun _ => Real.exp (2 * a (x 0)) : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ))
        i j x = -deriv (deriv a) (x 0) * ((m + 1) * (dl i 0 * dl j 0) + dl i j) +
        (m + 1) * deriv a (x 0) ^ 2 * (dl i 0 * dl j 0 - dl i j) := by
    intro i j
    have h3 : ∑ k : Fin (m + 3), ∑ l, (deriv a (x 0) * ee k k l * (deriv a (x 0) * ee l i j) -
        deriv a (x 0) * ee k j l * (deriv a (x 0) * ee l i k)) =
        deriv a (x 0) ^ 2 * ((m + 1) * (dl i 0 * dl j 0 - dl i j)) := by
      rw [← ee_quad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    simp only [ricci, christoffel_deform m a h1, hpd]
    rw [h3, sum_dl, ← Finset.mul_sum, ← Finset.mul_sum, ee_trace]
    simp only [ee, dl_self]
    ring
  have s1 : ∑ i : Fin (m + 3), ∑ j, dl i 0 * dl j 0 * v i * v j = v 0 ^ 2 := by
    have : ∀ i j : Fin (m + 3), dl i 0 * dl j 0 * v i * v j = dl i 0 * (v i * (dl j 0 * v j)) := by
      intro i j; ring
    simp only [this, ← Finset.mul_sum, sum_dl]
    ring
  have s2 : ∑ i : Fin (m + 3), ∑ j, dl i j * v i * v j = ∑ i, v i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ j : Fin (m + 3), dl i j * v i * v j = dl j i * (v i * v j) := by
      intro j; rw [dl_comm]; ring
    simp only [this, sum_dl]
    ring
  rw [ricciForm]
  simp only [hric]
  have : ∀ i j : Fin (m + 3), (-deriv (deriv a) (x 0) * ((m + 1) * (dl i 0 * dl j 0) + dl i j) +
        (m + 1) * deriv a (x 0) ^ 2 * (dl i 0 * dl j 0 - dl i j)) * v i * v j =
      (-deriv (deriv a) (x 0) * (m + 1) + (m + 1) * deriv a (x 0) ^ 2) *
        (dl i 0 * dl j 0 * v i * v j) +
      (-deriv (deriv a) (x 0) - (m + 1) * deriv a (x 0) ^ 2) * (dl i j * v i * v j) := by
    intro i j; ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, s1, s2]
  ring

lemma form_eq (m : ℕ) (ψ : ℝ → ℝ) (hψ : IsProfile ψ) (t : ℝ) (x v : Fin (m + 3) → ℝ) :
    ricciForm (deform m ψ t) x v =
      t * deriv (deriv ψ) (x 0) * ((m + 1) * v 0 ^ 2 + ∑ i, v i ^ 2) +
        (m + 1) * t ^ 2 * deriv ψ (x 0) ^ 2 * (v 0 ^ 2 - ∑ i, v i ^ 2) := by
  have h1 : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have h2 : Differentiable ℝ (deriv ψ) :=
    ((contDiff_infty_iff_deriv.1 hψ.1).2).differentiable (by simp)
  have d1 : deriv (fun s => -t * ψ s) = fun s => -t * deriv ψ s := by
    funext s; exact deriv_const_mul _ (h1 s)
  have d2 : deriv (fun s => -t * deriv ψ s) = fun s => -t * deriv (deriv ψ) s := by
    funext s; exact deriv_const_mul _ (h2 s)
  have := ricciForm_deform m (fun s => -t * ψ s) (contDiff_const.mul hψ.1) x v
  simp only [d1, d2] at this
  unfold deform
  rw [this]
  ring

lemma sq_split {m : ℕ} (v : Fin (m + 3) → ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∑ i, v i ^ 2 = v 0 ^ 2 + R ∧ (v ≠ 0 → 0 < v 0 ^ 2 + R) := by
  refine ⟨∑ i, v i ^ 2 - v 0 ^ 2, ?_, by ring, fun hv => ?_⟩
  · exact sub_nonneg.2 (Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ 0))
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have h1 : v i ^ 2 ≤ ∑ i, v i ^ 2 := Finset.single_le_sum (f := fun i => v i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : 0 < v i ^ 2 := by
      have : v i ≠ 0 := hi
      positivity
    linarith

lemma form_single (m : ℕ) (ψ : ℝ → ℝ) (hψ : IsProfile ψ) (t : ℝ) (x : Fin (m + 3) → ℝ) :
    ricciForm (deform m ψ t) x (Pi.single 1 1) =
      t * (deriv (deriv ψ) (x 0) - (m + 1) * t * deriv ψ (x 0) ^ 2) := by
  rw [form_eq m ψ hψ]
  have h1 : (Pi.single 1 1 : Fin (m + 3) → ℝ) 0 = 0 := by
    rw [Pi.single_apply, if_neg]
    exact Fin.ne_of_val_ne (by simp)
  have h2 : ∑ i, (Pi.single 1 1 : Fin (m + 3) → ℝ) i ^ 2 = 1 := by
    simp [Pi.single_apply]
  rw [h1, h2]
  ring

lemma pos_iff (m : ℕ) (ψ : ℝ → ℝ) (hψ : IsProfile ψ) (t : ℝ) (ht : 0 < t)
    (x : Fin (m + 3) → ℝ) :
    RicciPos (deform m ψ t) x ↔ (m + 1) * t * deriv ψ (x 0) ^ 2 < deriv (deriv ψ) (x 0) := by
  constructor
  · intro h
    have h1 := h (Pi.single 1 1) (by simp)
    rw [form_single m ψ hψ] at h1
    have := (mul_pos_iff_of_pos_left ht).1 h1
    linarith
  · intro h v hv
    rw [form_eq m ψ hψ]
    obtain ⟨R, hR, hs, hpos⟩ := sq_split v
    have hpos := hpos hv
    rw [hs]
    have h0 : 0 ≤ (m + 1 : ℝ) * t * deriv ψ (x 0) ^ 2 := by positivity
    have hP : 0 < deriv (deriv ψ) (x 0) := h0.trans_lt h
    have hD : 0 < deriv (deriv ψ) (x 0) - (m + 1) * t * deriv ψ (x 0) ^ 2 := by linarith
    have e : t * deriv (deriv ψ) (x 0) * ((m + 1) * v 0 ^ 2 + (v 0 ^ 2 + R)) +
        (m + 1) * t ^ 2 * deriv ψ (x 0) ^ 2 * (v 0 ^ 2 - (v 0 ^ 2 + R)) =
        t * ((m + 2) * deriv (deriv ψ) (x 0) * v 0 ^ 2 +
          (deriv (deriv ψ) (x 0) - (m + 1) * t * deriv ψ (x 0) ^ 2) * R) := by ring
    rw [e]
    refine mul_pos ht ?_
    rcases (sq_nonneg (v 0)).lt_or_eq with h1 | h1
    · have : 0 < (m + 2 : ℝ) * deriv (deriv ψ) (x 0) * v 0 ^ 2 := by positivity
      have := mul_nonneg hD.le hR
      linarith
    · have hR' : 0 < R := by linarith
      have := mul_pos hD hR'
      rw [← h1]
      linarith

lemma uniform_iff (m : ℕ) (ψ : ℝ → ℝ) (hψ : IsProfile ψ) (δ : ℝ) :
    UniformOnSlab m ψ δ ↔ ∃ c : ℝ, ∀ s, 0 < s → s < δ →
      0 < deriv (deriv ψ) s ∧ deriv ψ s ^ 2 ≤ c * deriv (deriv ψ) s := by
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨((m + 1) * t)⁻¹, fun s hs hs' => ?_⟩
    have h1 := (pos_iff m ψ hψ t ht (fun _ => s)).1 (h t ht le_rfl (fun _ => s) hs hs')
    have hmt : 0 < (m + 1 : ℝ) * t := by positivity
    have h0 : 0 ≤ (m + 1 : ℝ) * t * deriv ψ s ^ 2 := by positivity
    refine ⟨h0.trans_lt h1, ?_⟩
    rw [inv_mul_eq_div, le_div_iff₀ hmt]
    linarith
  · rintro ⟨c, hc⟩
    have hm : 0 < (m + 1 : ℝ) := by positivity
    have hc1 : 0 < |c| + 1 := by positivity
    refine ⟨((m + 1) * (|c| + 1))⁻¹, by positivity, fun t ht ht' x hx hx' => ?_⟩
    rw [pos_iff m ψ hψ t ht]
    obtain ⟨hP, hle⟩ := hc _ hx hx'
    have h1 : (m + 1) * t * (|c| + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left ht' (mul_pos hm hc1).le
      rw [mul_inv_cancel₀ (mul_pos hm hc1).ne'] at this
      linarith
    have h2 : deriv ψ (x 0) ^ 2 ≤ |c| * deriv (deriv ψ) (x 0) :=
      hle.trans (mul_le_mul_of_nonneg_right (le_abs_self c) hP.le)
    have h3 : (m + 1) * t * deriv ψ (x 0) ^ 2 ≤ (m + 1) * t * (|c| * deriv (deriv ψ) (x 0)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 0 < (m + 1) * t * deriv (deriv ψ) (x 0) := by positivity
    have h5 := mul_le_mul_of_nonneg_right h1 hP.le
    nlinarith

end curvature

section profiles

lemma E_deriv (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun x => p.eval x⁻¹ * expNegInvGlue x)
      ((X ^ 2 * (p - derivative (R := ℝ) p)).eval x⁻¹ * expNegInvGlue x) x :=
  expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p x

lemma E_exp (s : ℝ) (hs : 0 < s) : expNegInvGlue s = Real.exp (-s⁻¹) := by
  simp [expNegInvGlue, not_le.2 hs]

/-- Oscillating flat functions. -/
noncomputable def osc (P Q : ℝ[X]) (x : ℝ) : ℝ :=
  (P.eval x⁻¹ * expNegInvGlue x) * Real.cos (2 * x⁻¹) +
    (Q.eval x⁻¹ * expNegInvGlue x) * Real.sin (2 * x⁻¹)

lemma osc_zero (P Q : ℝ[X]) (x : ℝ) (hx : x ≤ 0) : osc P Q x = 0 := by
  simp [osc, expNegInvGlue.zero_of_nonpos hx]

lemma osc_tendsto (P Q : ℝ[X]) : Filter.Tendsto (osc P Q) (nhds 0) (nhds 0) := by
  have hP := (expNegInvGlue.tendsto_polynomial_inv_mul_zero P).abs
  have hQ := (expNegInvGlue.tendsto_polynomial_inv_mul_zero Q).abs
  have h := hP.add hQ
  simp only [abs_zero, add_zero] at h
  refine squeeze_zero_norm (fun x => ?_) h
  rw [Real.norm_eq_abs, osc]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

lemma osc_deriv (P Q : ℝ[X]) (x : ℝ) :
    HasDerivAt (osc P Q) (osc (X ^ 2 * (P - derivative (R := ℝ) P - 2 * Q))
      (X ^ 2 * (Q - derivative (R := ℝ) Q + 2 * P)) x) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [osc_zero _ _ 0 le_rfl, hasDerivAt_iff_tendsto_slope]
    have h := (osc_tendsto (X * P) (X * Q)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine h.congr fun y => ?_
    rw [slope_def_field, osc_zero P Q 0 le_rfl]
    simp only [osc, eval_mul, eval_X, sub_zero]
    rw [div_eq_inv_mul]
    ring
  · have hi : HasDerivAt (fun x : ℝ => 2 * x⁻¹) (2 * (-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_inv hx).const_mul 2
    have h := ((E_deriv P x).mul hi.cos).add ((E_deriv Q x).mul hi.sin)
    refine h.congr_deriv ?_
    simp only [osc, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_ofNat]
    rw [← inv_pow]
    ring

lemma osc_contDiff (n : ℕ) : ∀ P Q : ℝ[X], ContDiff ℝ n (osc P Q) := by
  induction n with
  | zero =>
    intro P Q
    exact contDiff_zero.2
      (continuous_iff_continuousAt.2 fun x => (osc_deriv P Q x).continuousAt)
  | succ n ih =>
    intro P Q
    have hd : deriv (osc P Q) = _ := funext fun x => (osc_deriv P Q x).deriv
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun x => (osc_deriv P Q x).differentiableAt, by simp, ?_⟩
    rw [hd]
    exact ih _ _

lemma good_profile (m : ℕ) : ∃ ψ, IsProfile ψ ∧ ∃ δ > 0, UniformOnSlab m ψ δ := by
  have hp : IsProfile expNegInvGlue :=
    ⟨expNegInvGlue.contDiff, fun s hs => expNegInvGlue.zero_of_nonpos hs⟩
  have d1 : deriv expNegInvGlue = fun x => (X ^ 2 : ℝ[X]).eval x⁻¹ * expNegInvGlue x := by
    funext x
    have := E_deriv 1 x
    simp only [eval_one, one_mul, derivative_one, sub_zero, mul_one] at this
    exact this.deriv
  refine ⟨expNegInvGlue, hp, 1 / 4, by norm_num, (uniform_iff m _ hp _).2 ⟨2, fun s hs hs' => ?_⟩⟩
  have d2 : deriv (deriv expNegInvGlue) s =
      (X ^ 2 * (X ^ 2 - derivative (R := ℝ) (X ^ 2))).eval s⁻¹ * expNegInvGlue s := by
    rw [d1]
    exact (E_deriv _ s).deriv
  have hE := expNegInvGlue.pos_of_pos hs
  have hE1 : expNegInvGlue s ≤ 1 := by
    rw [E_exp s hs]
    exact Real.exp_le_one_iff.2 (by have := inv_pos.2 hs; linarith)
  have hu : 4 < s⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hs]
    linarith
  rw [d2, d1]
  simp only [eval_mul, eval_sub, eval_pow, eval_X, derivative_X_pow, eval_C, Nat.cast_ofNat]
  set u := s⁻¹
  set e := expNegInvGlue s
  norm_num
  have h1 : 0 < u ^ 2 * (u ^ 2 - 2 * u) := by
    have : 0 < u * (u - 2) := mul_pos (by linarith) (by linarith)
    have h : 0 < u ^ 2 := by positivity
    nlinarith
  have h2 : u ^ 4 ≤ 2 * (u ^ 2 * (u ^ 2 - 2 * u)) := by
    have : 0 ≤ u ^ 3 * (u - 4) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  refine ⟨mul_pos h1 hE, ?_⟩
  calc (u ^ 2 * e) ^ 2 = u ^ 4 * (e * e) := by ring
    _ ≤ u ^ 4 * (1 * e) := by gcongr
    _ ≤ 2 * (u ^ 2 * (u ^ 2 - 2 * u)) * (1 * e) := by gcongr
    _ = _ := by ring

/-- The derivative of the bad profile. -/
noncomputable def badG (s : ℝ) : ℝ :=
  expNegInvGlue s + osc (C (-1 / 5)) (C (2 / 5)) s + expNegInvGlue s ^ 3

lemma badG_deriv (s : ℝ) : HasDerivAt badG
    (s⁻¹ ^ 2 * expNegInvGlue s * (1 - Real.cos (2 * s⁻¹)) +
      3 * s⁻¹ ^ 2 * expNegInvGlue s ^ 3) s := by
  have h1 := E_deriv 1 s
  simp only [eval_one, one_mul, derivative_one, sub_zero, mul_one] at h1
  have h := (h1.add (osc_deriv (C (-1 / 5)) (C (2 / 5)) s)).add (h1.pow 3)
  refine h.congr_deriv ?_
  simp only [osc, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_ofNat, eval_C,
    derivative_C, eval_zero]
  norm_num
  ring

lemma badG_contDiff : ContDiff ℝ (⊤ : ℕ∞) badG := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (osc (C (-1 / 5)) (C (2 / 5))) :=
    contDiff_infty.2 fun n => osc_contDiff n _ _
  exact (expNegInvGlue.contDiff.add h1).add (expNegInvGlue.contDiff.pow 3)

lemma badG_zero (s : ℝ) (hs : s ≤ 0) : badG s = 0 := by
  simp [badG, osc_zero _ _ s hs, expNegInvGlue.zero_of_nonpos hs]

lemma bad_profile (m : ℕ) : ∃ ψ, IsProfile ψ ∧ (∀ s > 0, 0 < deriv (deriv ψ) s) ∧
    ∀ t > 0, ∀ δ > 0, ∃ x v : Fin (m + 3) → ℝ, 0 < x 0 ∧ x 0 < δ ∧
      ricciForm (deform m ψ t) x v < 0 := by
  have hc : Continuous badG := badG_contDiff.continuous
  have hd : ∀ s, HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, badG r) (badG s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have d1 : deriv (fun s => ∫ r in (0 : ℝ)..s, badG r) = badG := funext fun s => (hd s).deriv
  have hp : IsProfile (fun s => ∫ r in (0 : ℝ)..s, badG r) := by
    refine ⟨contDiff_infty_iff_deriv.2 ⟨fun s => (hd s).differentiableAt, ?_⟩, fun s hs => ?_⟩
    · rw [d1]; exact badG_contDiff
    · have : ∀ r ∈ Set.uIcc 0 s, badG r = 0 := by
        intro r hr
        rw [Set.uIcc_of_ge hs] at hr
        exact badG_zero r hr.2
      change ∫ r in (0 : ℝ)..s, badG r = 0
      rw [intervalIntegral.integral_congr this]
      simp
  refine ⟨_, hp, fun s hs => ?_, fun t ht δ hδ => ?_⟩
  · rw [d1, (badG_deriv s).deriv]
    have hE := expNegInvGlue.pos_of_pos hs
    have hu := inv_pos.2 hs
    have h1 : 0 ≤ 1 - Real.cos (2 * s⁻¹) := by linarith [Real.cos_le_one (2 * s⁻¹)]
    have h2 : 0 < 3 * s⁻¹ ^ 2 * expNegInvGlue s ^ 3 := by positivity
    have h3 : 0 ≤ s⁻¹ ^ 2 * expNegInvGlue s * (1 - Real.cos (2 * s⁻¹)) := by positivity
    linarith
  · -- points s = 1 / (k π) with k large
    have hlim : Filter.Tendsto (fun k : ℕ => (k : ℝ) * Real.pi) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hlim).eventually
      (gt_mem_nhds (show 0 < t / 5 by positivity))
    have h2 := hlim.eventually (Filter.eventually_gt_atTop (δ⁻¹))
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    simp only [Function.comp] at hk1
    set u : ℝ := k * Real.pi with hu
    have hu0 : 0 < u := (inv_pos.2 hδ).trans hk2
    refine ⟨fun _ => u⁻¹, Pi.single 1 1, inv_pos.2 hu0, (inv_lt_comm₀ hδ hu0).1 hk2, ?_⟩
    rw [form_single m _ hp, d1, (badG_deriv _).deriv]
    have hcos : Real.cos (2 * u) = 1 := by
      rw [show 2 * u = k * (2 * Real.pi) by rw [hu]; ring]
      exact Real.cos_nat_mul_two_pi k
    have hsin : Real.sin (2 * u) = 0 := by
      rw [show 2 * u = ((2 * k : ℕ) : ℝ) * Real.pi by rw [hu]; push_cast; ring]
      exact Real.sin_nat_mul_pi _
    have hE : expNegInvGlue u⁻¹ = Real.exp (-u) := by
      rw [E_exp _ (inv_pos.2 hu0), inv_inv]
    have hG : badG u⁻¹ = 4 / 5 * Real.exp (-u) + Real.exp (-u) ^ 3 := by
      simp only [badG, osc, eval_C, inv_inv, hcos, hsin, hE]
      ring
    rw [hG, hE, inv_inv, hcos]
    set e := Real.exp (-u)
    have he : 0 < e := Real.exp_pos _
    refine mul_neg_of_pos_of_neg ht ?_
    have h3 : (4 / 5 * e) ^ 2 ≤ (4 / 5 * e + e ^ 3) ^ 2 := by
      have : 0 < e ^ 3 := by positivity
      gcongr
      linarith
    have h4 : t * (4 / 5 * e) ^ 2 ≤ (m + 1) * t * (4 / 5 * e + e ^ 3) ^ 2 := by
      have hm : (1 : ℝ) ≤ m + 1 := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      calc t * (4 / 5 * e) ^ 2 = 1 * t * (4 / 5 * e) ^ 2 := by ring
        _ ≤ (m + 1) * t * (4 / 5 * e + e ^ 3) ^ 2 := by gcongr
    have h5 : 3 * u ^ 2 * e ^ 3 < t * (4 / 5 * e) ^ 2 := by
      have h6 : (u ^ 2 * e) * (3 * e ^ 2) < t / 5 * (3 * e ^ 2) :=
        mul_lt_mul_of_pos_right hk1 (by positivity)
      have h7 : 0 < t * e ^ 2 := by positivity
      nlinarith
    nlinarith

end profiles

theorem OMA.solution : type_of% @OMA.S_mo_426263.main := by
  intro m
  refine ⟨fun ψ hψ x v => ?_, fun ψ hψ t ht x => pos_iff m ψ hψ t ht x,
    fun ψ hψ δ _ => uniform_iff m ψ hψ δ, good_profile m, bad_profile m⟩
  have h : (fun t => ricciForm (deform m ψ t) x v) = fun t =>
      t * deriv (deriv ψ) (x 0) * ((m + 1) * v 0 ^ 2 + ∑ i, v i ^ 2) +
        (m + 1) * t ^ 2 * deriv ψ (x 0) ^ 2 * (v 0 ^ 2 - ∑ i, v i ^ 2) :=
    funext fun t => form_eq m ψ hψ t x v
  rw [h]
  have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const (deriv (deriv ψ) (x 0))).mul_const
    ((m + 1) * v 0 ^ 2 + ∑ i, v i ^ 2)).add
    ((((hasDerivAt_pow 2 (0 : ℝ)).const_mul ((m : ℝ) + 1)).mul_const
      (deriv ψ (x 0) ^ 2)).mul_const (v 0 ^ 2 - ∑ i, v i ^ 2))
  refine h1.congr_deriv ?_
  simp
