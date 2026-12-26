import OMAStatements.S_mo_120314
import Mathlib

namespace OMA_H_S
open scoped Matrix

noncomputable def F (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p v : ℝ × ℝ) : ℝ :=
  Real.sqrt (![v.1, v.2] ⬝ᵥ (g p).mulVec ![v.1, v.2])

noncomputable def L (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ → ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), F g (γ t) (deriv γ t)

noncomputable def C (r : ℝ) (n : ℕ) (t : ℝ) : ℝ × ℝ :=
  (r * Real.cos ((n : ℝ) * t), r * Real.sin ((n : ℝ) * t))

noncomputable def R (r θ : ℝ) (n : ℕ) (t : ℝ) : ℝ × ℝ :=
  (r * (1 - Real.cos ((n : ℝ) * t)) / 2 * Real.cos θ,
    r * (1 - Real.cos ((n : ℝ) * t)) / 2 * Real.sin θ)

lemma F_cont {g} (hg : Continuous g) {X : Type} [TopologicalSpace X] {p v : X → ℝ × ℝ}
    (hp : Continuous p) (hv : Continuous v) : Continuous (fun x => F g (p x) (v x)) := by
  unfold F; fun_prop

lemma F_abs (g p) (c : ℝ) (v : ℝ × ℝ) : F g p (c • v) = |c| * F g p v := by
  unfold F
  have : ![(c • v).1, (c • v).2] = c • ![v.1, v.2] := by simp
  rw [this, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

lemma scale (n : ℕ) (f : ℝ → ℝ) (hf : Function.Periodic f (2 * Real.pi)) (hc : Continuous f) :
    ∫ t in (0:ℝ)..(2 * Real.pi), (n:ℝ) * f (n * t) = n * ∫ t in (0:ℝ)..(2 * Real.pi), f t := by
  rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left, mul_zero]
  simpa using hf.intervalIntegral_add_zsmul_eq n 0 hc.intervalIntegrable

lemma dC (r : ℝ) (n : ℕ) (t : ℝ) : deriv (C r n) t =
    (n:ℝ) • r • (-Real.sin (n * t), Real.cos (n * t)) := by
  apply HasDerivAt.deriv
  have h := hasDerivAt_const_mul (n:ℝ) (x := t)
  refine ((h.cos.const_mul r).prodMk (h.sin.const_mul r)).congr_deriv ?_
  ext <;> simp <;> ring

lemma dR (r θ : ℝ) (n : ℕ) (t : ℝ) : deriv (R r θ n) t =
    ((n:ℝ) * (r * Real.sin (n * t) / 2)) • (Real.cos θ, Real.sin θ) := by
  apply HasDerivAt.deriv
  have h := (((hasDerivAt_const_mul (n:ℝ) (x := t)).cos.const_sub 1).const_mul r).div_const 2
  refine ((h.mul_const (Real.cos θ)).prodMk (h.mul_const (Real.sin θ))).congr_deriv ?_
  ext <;> simp <;> first | exact Or.inl trivial | (left; ring)

noncomputable def fC (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) (t : ℝ) : ℝ :=
  F g (r * Real.cos t, r * Real.sin t) (r • (-Real.sin t, Real.cos t))

noncomputable def fR (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (r θ : ℝ) (t : ℝ) : ℝ :=
  F g (r * (1 - Real.cos t) / 2 * Real.cos θ, r * (1 - Real.cos t) / 2 * Real.sin θ)
    ((r * Real.sin t / 2) • (Real.cos θ, Real.sin θ))

lemma LC {g} (hg : Continuous g) (r : ℝ) (n : ℕ) :
    L g (C r n) = n * ∫ t in (0:ℝ)..(2 * Real.pi), fC g r t := by
  simp only [L, dC, F_abs _ _ (n:ℝ), Nat.abs_cast]
  exact scale n (fC g r) (fun t => by simp [fC]) (F_cont hg (by fun_prop) (by fun_prop))

lemma LR {g} (hg : Continuous g) (r θ : ℝ) (n : ℕ) :
    L g (R r θ n) = n * ∫ t in (0:ℝ)..(2 * Real.pi), fR g r θ t := by
  simp only [L, dR, mul_smul, F_abs _ _ (n:ℝ), Nat.abs_cast]
  exact scale n (fR g r θ) (fun t => by simp [fR]) (F_cont hg (by fun_prop) (by fun_prop))

lemma key {g} (hg : Continuous g) (α a b : ℝ)
    (hC : ∀ r : ℝ, 0 < r → r < 1 → ∫ t in (0:ℝ)..(2 * Real.pi), fC g r t ≤ b * (α * r))
    (hR : ∀ r θ : ℝ, 0 < r → r < 1 → a * (2 * r) ≤ ∫ t in (0:ℝ)..(2 * Real.pi), fR g r θ t) :
    a * (2 * Real.pi) ≤ b * α := by
  -- radial bound at apex
  have hsin : ∫ t in (0:ℝ)..(2 * Real.pi), |Real.sin t| / 2 = 2 := by
    have h1 : ∫ t in (0:ℝ)..Real.pi, |Real.sin t| / 2 = 1 := by
      rw [intervalIntegral.integral_congr (g := fun t => Real.sin t / 2)]
      · rw [intervalIntegral.integral_div, integral_sin]; norm_num
      · intro t ht
        rw [Set.uIcc_of_le Real.pi_pos.le] at ht
        simp [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ht)]
    have h2 : ∫ t in Real.pi..(2 * Real.pi), |Real.sin t| / 2 = 1 := by
      have := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi)
        (fun t => |Real.sin t| / 2) Real.pi
      rw [zero_add, ← two_mul] at this
      rw [← this]
      simpa using h1
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi), h1, h2]
    · norm_num
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hdir : ∀ θ : ℝ, a ≤ F g 0 (Real.cos θ, Real.sin θ) := by
    intro θ
    let G : ℝ → ℝ → ℝ := fun r t => |Real.sin t| / 2 *
      F g (r * (1 - Real.cos t) / 2 * Real.cos θ, r * (1 - Real.cos t) / 2 * Real.sin θ)
        (Real.cos θ, Real.sin θ)
    have h0 : ∫ t in (0:ℝ)..(2 * Real.pi), G 0 t = 2 * F g 0 (Real.cos θ, Real.sin θ) := by
      simp only [G, zero_mul, zero_div, ← Prod.zero_eq_mk, intervalIntegral.integral_mul_const, hsin]
    have hG : Continuous (fun r => ∫ t in (0:ℝ)..(2 * Real.pi), G r t) := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      apply Continuous.mul (by fun_prop)
      exact F_cont hg (by fun_prop) (by fun_prop)
    have : 2 * a ≤ ∫ t in (0:ℝ)..(2 * Real.pi), G 0 t := by
      apply ge_of_tendsto (hG.continuousWithinAt (s := Set.Ioi 0) (x := 0))
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
      have : (∫ t in (0:ℝ)..(2 * Real.pi), fR g r θ t)
          = r * ∫ t in (0:ℝ)..(2 * Real.pi), G r t := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext t
        unfold fR
        rw [F_abs, abs_div, abs_mul, abs_of_pos hr.1, abs_two]
        simp only [G]; ring
      exact le_of_mul_le_mul_left (by linarith [hR r θ hr.1 hr.2]) hr.1
    linarith
  let H : ℝ → ℝ → ℝ := fun r t =>
    F g (r * Real.cos t, r * Real.sin t) (-Real.sin t, Real.cos t)
  have hH : Continuous (fun r => ∫ t in (0:ℝ)..(2 * Real.pi), H r t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (F_cont hg (by fun_prop) (by fun_prop)) _ _
  have h1 : (∫ t in (0:ℝ)..(2 * Real.pi), H 0 t) ≤ b * α := by
    apply le_of_tendsto (hH.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
    have : (∫ t in (0:ℝ)..(2 * Real.pi), fC g r t)
        = r * ∫ t in (0:ℝ)..(2 * Real.pi), H r t := by
      simp only [fC, H, F_abs, abs_of_pos hr.1, intervalIntegral.integral_const_mul]
    exact le_of_mul_le_mul_left (by linarith [hC r hr.1 hr.2]) hr.1
  have h2 : (∫ t in (0:ℝ)..(2 * Real.pi), a) ≤ ∫ t in (0:ℝ)..(2 * Real.pi), H 0 t :=
    intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
      (Continuous.intervalIntegrable (F_cont hg (by fun_prop) (by fun_prop)) _ _)
      fun t _ => by
        simpa [H, Prod.zero_eq_mk, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
          using hdir (t + Real.pi / 2)
  simp at h2
  linarith

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_120314.main := by
  intro vec riemLen circleLoop radialLoop α hα hα2
  simp only [show riemLen = L from rfl, show circleLoop = C from rfl,
    show radialLoop = R from rfl]
  refine ⟨fun g hg r θ n _ => by simp [LC hg, LR hg], ?_, ?_⟩
  · rintro ⟨g, δ, hg, -, -, hC, hR⟩
    simp only [LC hg, LR hg, mul_assoc] at hC hR
    -- divide by n
    have lim : ∀ x y : ℝ, (∀ n : ℕ, 1 ≤ n → |(n:ℝ) * x - n * y| ≤ δ) → x = y := by
      intro x y h
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_gt (δ / |x - y|)
      have h1 := h (n+1) (by omega)
      rw [← mul_sub, abs_mul, Nat.abs_cast] at h1
      rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))] at hn
      push_cast at h1
      linarith [abs_nonneg (x - y)]
    linarith [key hg α 1 1 (fun r h0 h1 => by linarith [lim _ _ (hC r h0 h1)])
      (fun r θ h0 h1 => by linarith [lim _ _ (hR r θ h0 h1)])]
  · rintro ε hε hε2 ⟨g, hg, -, hC, hR⟩
    simp only [LC hg, LR hg, Nat.cast_one, one_mul] at hC hR
    rw [lt_div_iff₀ (by linarith [Real.pi_pos])] at hε2
    linarith [key hg α (1-ε) (1+ε) (fun r h0 h1 => (hC r h0 h1).2)
      (fun r θ h0 h1 => (hR r θ h0 h1).1)]
