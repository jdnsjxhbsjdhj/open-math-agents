import OMAStatements.S_mo_297767
import Mathlib

open OMA.S_mo_297767

theorem OMA.solution : type_of% @OMA.S_mo_297767.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Translation invariance of discrete interaction sum
    intro n γ w x a
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 2; ring
  · -- (2) Affine shift invariance of f''
    intro f c1 c0 x hf
    have hd1 : deriv (fun s : ℝ => f s + c1 * s + c0) =ᶠ[nhds x] fun s : ℝ => deriv f s + c1 := by
      filter_upwards [hf] with s hs
      have h : HasDerivAt (fun τ : ℝ => f τ + c1 * τ + c0) (deriv f s + c1) s := by
        simpa using (hs.hasDerivAt.fun_add ((hasDerivAt_id' s).const_mul c1)).add_const c0
      exact h.deriv
    rw [hd1.deriv_eq, deriv_add_const c1]
  · -- (3) Evenness and lower bound log|u| <= regGamma eps u
    intro ε u
    refine ⟨by unfold regGamma; rw [neg_sq], fun hu => ?_⟩
    unfold regGamma
    have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
    have hle : Real.log (u ^ 2) ≤ Real.log (u ^ 2 + ε ^ 2) :=
      Real.log_le_log hu2 (by linarith [sq_nonneg ε])
    have hl : (1 / 2 : ℝ) * Real.log (u ^ 2) = Real.log |u| := by
      rw [show u ^ 2 = |u| ^ 2 by rw [sq_abs], Real.log_pow]; push_cast; ring
    linarith
  · -- (4) Limit regGamma eps u -> log|u| as eps -> 0
    intro u hu
    have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
    have hc : ContinuousAt (fun ε : ℝ => (1 / 2 : ℝ) * Real.log (u ^ 2 + ε ^ 2)) 0 :=
      continuousAt_const.mul ((Real.continuousAt_log (by positivity)).comp
        (continuousAt_const.add (continuous_pow 2).continuousAt))
    have ht := hc.tendsto
    have hval : (1 / 2 : ℝ) * Real.log (u ^ 2 + 0 ^ 2) = Real.log |u| := by
      rw [zero_pow (by norm_num), add_zero, show u ^ 2 = |u| ^ 2 by rw [sq_abs], Real.log_pow]
      push_cast; ring
    rwa [hval] at ht
  · -- (5) Perturbative SW prepotential F(u) = (1/2) u^2 (log u - 3/2) has F''(u) = log u
    intro u hu
    dsimp only
    have hd1_all : ∀ s : ℝ, 0 < s →
        HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2 * (Real.log t - 3 / 2))
          (s * (Real.log s - 1)) s := fun s hs => by
      have h1 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2) s s := by
        have h := (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)
        have hv : (1 / 2 : ℝ) * ((2 : ℕ) * s ^ (2 - 1)) = s := by push_cast; ring
        rwa [hv] at h
      have h2 : HasDerivAt (fun t : ℝ => Real.log t - 3 / 2) s⁻¹ s :=
        (Real.hasDerivAt_log hs.ne').sub_const (3 / 2 : ℝ)
      have htot := h1.fun_mul h2
      have hv : s * (Real.log s - 3 / 2) + (1 / 2 : ℝ) * s ^ 2 * s⁻¹ = s * (Real.log s - 1) := by
        field_simp [hs.ne']; ring
      rwa [hv] at htot
    refine ⟨hd1_all u hu, ?_⟩
    have hd1_ev : deriv (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2 * (Real.log t - 3 / 2)) =ᶠ[nhds u]
        fun s : ℝ => s * (Real.log s - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with s hs
      exact (hd1_all s hs).deriv
    rw [hd1_ev.deriv_eq]
    have hd2 := (hasDerivAt_id' u).fun_mul ((Real.hasDerivAt_log hu.ne').sub_const (1 : ℝ))
    have hv : 1 * (Real.log u - 1) + u * u⁻¹ = Real.log u := by field_simp [hu.ne']; ring
    rw [hd2.deriv, hv]
