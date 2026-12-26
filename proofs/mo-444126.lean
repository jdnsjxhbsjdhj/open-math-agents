import OMAStatements.S_mo_444126
import Mathlib

namespace OMA_Helpers
open scoped ContDiff
open Set Filter Topology

lemma K_deriv (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ s in (0:ℝ)..1, s ^ m * f (t * s))
      (∫ s in (0:ℝ)..1, s ^ (m + 1) * deriv f (x * s)) x := by
  have hd := contDiff_infty_iff_deriv.1 hf
  have hc : Continuous f := hf.continuous
  have hc' : Continuous (deriv f) := hd.2.continuous
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => p.2 ^ (m + 1) * deriv f (p.1 * p.2)) (by fun_prop)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t s => s ^ m * f (t * s)) (F' := fun t s => s ^ (m + 1) * deriv f (t * s))
    (bound := fun _ => C) (Metric.closedBall_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun t => (by fun_prop : Continuous fun s => s ^ m * f (t * s)).aestronglyMeasurable
  · exact (by fun_prop : Continuous fun s => s ^ m * f (x * s)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun s => s ^ (m+1) * deriv f (x * s)).aestronglyMeasurable
  · refine Eventually.of_forall fun s hs t ht => hC (t, s) ⟨ht, ?_⟩
    rw [uIoc_of_le zero_le_one] at hs
    exact ⟨hs.1.le, hs.2⟩
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun s _ t _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => t * s) s t := by simpa using (hasDerivAt_id t).mul_const s
    have h2 := ((hd.1 (t * s)).hasDerivAt.comp t h1).const_mul (s ^ m)
    exact h2.congr_deriv (by ring)

lemma K_smooth (n : ℕ) : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ m : ℕ,
    ContDiff ℝ n (fun t : ℝ => ∫ s in (0:ℝ)..1, s ^ m * f (t * s)) := by
  induction n with
  | zero =>
    intro f hf m
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (K_deriv f hf m x).continuousAt)
  | succ n ih =>
    intro f hf m
    push_cast
    refine contDiff_succ_iff_deriv.2 ⟨fun x => (K_deriv f hf m x).differentiableAt, by simp, ?_⟩
    rw [funext fun x => (K_deriv f hf m x).deriv]
    exact ih _ (contDiff_infty_iff_deriv.1 hf).2 _

lemma hadamard (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (he : ∀ t, g (-t) = g t) :
    deriv g 0 = 0 ∧ ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ t, k (-t) = k t) ∧ ∀ t, deriv g t = t * k t := by
  have hd := contDiff_infty_iff_deriv.1 hg
  have hd2 := contDiff_infty_iff_deriv.1 hd.2
  have hodd : ∀ t, deriv g (-t) = - deriv g t := by
    intro t
    have h := deriv_comp_neg g t
    rw [funext he] at h
    linarith
  have h0 : deriv g 0 = 0 := by have := hodd 0; simp at this; linarith
  have heven : ∀ t, deriv (deriv g) (-t) = deriv (deriv g) t := by
    intro t
    have h := deriv_comp_neg (deriv g) t
    rw [funext hodd, deriv.fun_neg] at h
    linarith
  refine ⟨h0, fun t => ∫ s in (0:ℝ)..1, s ^ 0 * deriv (deriv g) (t * s), ?_, ?_, ?_⟩
  · exact contDiff_infty.2 fun n => K_smooth n _ hd2.2 0
  · intro t
    simp only [neg_mul, heven]
  · intro t
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun s => deriv g (t * s)) (f' := fun s => t * (s ^ 0 * deriv (deriv g) (t * s)))
      (fun s _ => by
        have h1 : HasDerivAt (fun s : ℝ => t * s) t s := by simpa using (hasDerivAt_id s).const_mul t
        exact ((hd2.1 (t * s)).hasDerivAt.comp s h1).congr_deriv (by ring))
      ((by have := hd2.2.continuous; fun_prop : Continuous fun s => t * (s ^ 0 * deriv (deriv g) (t * s))).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at h
    rw [h]; simp [h0]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma radial (n : ℕ) : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → (∀ t, g (-t) = g t) →
    ContDiff ℝ n (fun v : V => g ‖v‖) := by
  induction n with
  | zero =>
    intro g hg _
    exact contDiff_zero.2 (hg.continuous.comp continuous_norm)
  | succ n ih =>
    intro g hg he
    obtain ⟨h0, k, hk, hke, hgk⟩ := hadamard g hg he
    have hd := contDiff_infty_iff_deriv.1 hg
    push_cast
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨fun v => k ‖v‖ • innerSL ℝ v,
      (ih k hk hke).smul (innerSL ℝ).contDiff, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv
      have h := (hd.1 0).hasDerivAt
      rw [h0, hasDerivAt_iff_isLittleO] at h
      rw [hasFDerivAt_iff_isLittleO]
      have ht : Tendsto (fun v : V => ‖v‖) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_norm (E := V)).tendsto 0
      have h2 := h.comp_tendsto ht
      have h3 : (fun x : V => g ‖x‖ - g 0) =o[𝓝 0] fun v : V => ‖v‖ := by
        simpa [Function.comp_def] using h2
      simpa using h3.of_norm_right
    · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have h1 := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
      simp only [Real.sqrt_sq (norm_nonneg _)] at h1
      have h2 := (hd.1 ‖v‖).hasDerivAt.comp_hasFDerivAt v h1
      refine h2.congr_fderiv ?_
      ext w
      have e : (‖v‖ * k ‖v‖) * (1 / (2 * ‖v‖) * (2 * inner ℝ v w)) = k ‖v‖ * inner ℝ v w := by
        field_simp
      rw [hgk]
      simpa [two_smul, two_mul, mul_add] using e

end OMA_Helpers

open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_444126.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ _
    obtain ⟨u, hu⟩ := exists_norm_eq V (zero_le_one (α := ℝ))
    have horb : ∀ v w : V, (∃ e : V ≃ₗᵢ[ℝ] V, e v = w) ↔ ‖v‖ = ‖w‖ := by
      intro v w
      constructor
      · rintro ⟨e, rfl⟩
        exact (e.norm_map v).symm
      · intro h
        exact ⟨_, Submodule.reflection_sub h⟩
    refine ⟨horb, fun r hr => exists_norm_eq V hr, ?_, ?_⟩
    · intro F
      constructor
      · rintro ⟨hF, hinv⟩
        refine ⟨fun t => F (t • u), hF.comp (contDiff_id.smul contDiff_const), ?_, ?_⟩
        · intro t
          simpa using hinv (LinearIsometryEquiv.neg ℝ) (t • u)
        · intro v
          obtain ⟨e, he⟩ := (horb v (‖v‖ • u)).2 (by simp [norm_smul, hu])
          simp only [← he, hinv]
      · rintro ⟨g, hg, he, hF⟩
        refine ⟨?_, fun e v => by rw [hF, hF, e.norm_map]⟩
        rw [funext hF]
        exact contDiff_infty.2 fun n => OMA_Helpers.radial n g hg he
    · intro g h hg hh H
      have key : ∀ t, 0 ≤ t → g t = h t := by
        intro t ht
        obtain ⟨v, rfl⟩ := exists_norm_eq V ht
        exact H v
      funext t
      rcases le_total 0 t with ht | ht
      · exact key t ht
      · rw [← hg, ← hh]
        exact key _ (by linarith)
  · refine Finite.of_injective (β := ({1, -1} : Set ℝ)) (fun e => ⟨e 1, ?_⟩) ?_
    · have := e.norm_map 1
      rw [Real.norm_eq_abs, norm_one] at this
      simpa using eq_or_eq_neg_of_abs_eq this
    · intro e f h
      have h1 : e 1 = f 1 := congrArg Subtype.val h
      ext x
      have h2 : x = x • (1:ℝ) := by simp
      rw [h2, map_smul, map_smul, h1]
  · have : Infinite (Set.Ioc (-Real.pi) Real.pi) :=
      (Set.Ioc_infinite (by linarith [Real.pi_pos])).to_subtype
    refine Infinite.of_injective
      (fun x : Set.Ioc (-Real.pi) Real.pi => rotation (Circle.exp x)) ?_
    intro x y h
    have h1 := congrArg (fun z : Circle => Complex.arg z) (rotation_injective h)
    simp only [Circle.arg_exp x.2.1 x.2.2, Circle.arg_exp y.2.1 y.2.2] at h1
    exact Subtype.ext h1
