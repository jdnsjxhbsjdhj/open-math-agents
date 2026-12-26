import OMAStatements.S_mo_325617
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_325617
open scoped RealInnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma nh {a b u t : ℝ} (ht : t ∈ Set.Ioo a b) : (Set.univ ×ˢ Set.Ioo a b : Set (ℝ × ℝ)) ∈ nhds (u, t) :=
  (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ht⟩

lemma lineT (u t : ℝ) : HasDerivAt (fun s : ℝ => (u, s)) ((0 : ℝ), (1 : ℝ)) t :=
  (hasDerivAt_const t u).prodMk (hasDerivAt_id t)

lemma lineU (u t : ℝ) : HasDerivAt (fun x : ℝ => (x, t)) ((1 : ℝ), (0 : ℝ)) u :=
  (hasDerivAt_id u).prodMk (hasDerivAt_const u t)

lemma fd {F : ℝ → ℝ → E} {a b : ℝ}
    (hF : ContDiffOn ℝ 3 (Function.uncurry F) (Set.univ ×ˢ Set.Ioo a b)) {u t : ℝ}
    (ht : t ∈ Set.Ioo a b) : DifferentiableAt ℝ (Function.uncurry F) (u, t) :=
  (hF.contDiffAt (nh ht)).differentiableAt (by norm_num)

lemma sliceT {F : ℝ → ℝ → E} {a b : ℝ}
    (hF : ContDiffOn ℝ 3 (Function.uncurry F) (Set.univ ×ˢ Set.Ioo a b)) {u t : ℝ}
    (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun s => F u s) (fderiv ℝ (Function.uncurry F) (u, t) (0, 1)) t :=
  HasFDerivAt.comp_hasDerivAt (l := Function.uncurry F) t (fd hF ht).hasFDerivAt (lineT u t)

lemma sliceU {F : ℝ → ℝ → E} {a b : ℝ}
    (hF : ContDiffOn ℝ 3 (Function.uncurry F) (Set.univ ×ˢ Set.Ioo a b)) {u t : ℝ}
    (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun x => F x t) (fderiv ℝ (Function.uncurry F) (u, t) (1, 0)) u :=
  HasFDerivAt.comp_hasDerivAt (l := Function.uncurry F) (f := fun x : ℝ => (x, t)) u
    (fd hF ht).hasFDerivAt (lineU u t)

lemma mixed {F Fu Ft : ℝ → ℝ → E} {a b : ℝ}
    (hF : ContDiffOn ℝ 3 (Function.uncurry F) (Set.univ ×ˢ Set.Ioo a b))
    (h1 : ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun x => F x t) (Fu u t) u)
    (h2 : ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => F u s) (Ft u t) t)
    (u : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    ∃ X, HasDerivAt (fun s => Fu u s) X t ∧ HasDerivAt (fun x => Ft x t) X u := by
  have hc := hF.contDiffAt (nh (u := u) ht)
  have hs : IsSymmSndFDerivAt ℝ (Function.uncurry F) (u, t) :=
    hc.isSymmSndFDerivAt (by simp; norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry F)) (u, t) :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine ⟨fderiv ℝ (fderiv ℝ (Function.uncurry F)) (u, t) (0, 1) (1, 0), ?_, ?_⟩
  · have h := (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (u, s)) t hd.hasFDerivAt
      (lineT u t)).clm_apply (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))
    simp only [map_zero, add_zero] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (h1 u s hs).unique (sliceU hF hs)
  · have h := (HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, t)) u hd.hasFDerivAt
      (lineU u t)).clm_apply (hasDerivAt_const u ((0 : ℝ), (1 : ℝ)))
    simp only [map_zero, add_zero] at h
    rw [hs.eq (0, 1) (1, 0)]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards with x
    exact (h2 x t ht).unique (sliceT hF ht)
end

lemma frame_eqs {T N B : E3} (h : Orthonormal ℝ ![T, N, B]) :
    ⟪T, T⟫ = 1 ∧ ⟪N, N⟫ = 1 ∧ ⟪B, B⟫ = 1 ∧ ⟪T, N⟫ = 0 ∧ ⟪T, B⟫ = 0 ∧ ⟪N, B⟫ = 0 ∧
    ⟪N, T⟫ = 0 ∧ ⟪B, T⟫ = 0 ∧ ⟪B, N⟫ = 0 := by
  have h' := orthonormal_iff_ite.1 h
  exact ⟨by simpa using h' 0 0, by simpa using h' 1 1, by simpa using h' 2 2,
    by simpa using h' 0 1, by simpa using h' 0 2, by simpa using h' 1 2,
    by simpa using h' 1 0, by simpa using h' 2 0, by simpa using h' 2 1⟩

/-- derivative of a constant inner product along t -/
lemma const_inner {P Q : ℝ → E3} {P' Q' : E3} {a b t c : ℝ} (ht : t ∈ Set.Ioo a b)
    (hP : HasDerivAt P P' t) (hQ : HasDerivAt Q Q' t) (h : ∀ s ∈ Set.Ioo a b, ⟪P s, Q s⟫ = c) :
    ⟪P t, Q'⟫ + ⟪P', Q t⟫ = 0 := by
  refine (hP.inner ℝ hQ).unique ((hasDerivAt_const t c).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using h s hs

lemma key {a b : ℝ} {γ T N B : ℝ → ℝ → E3} {g κ τ : ℝ → ℝ → ℝ}
    (H : IsFlow a b γ T N B g κ τ) (u : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun s => √(τ u s)) (κ u t) t ∧
    HasDerivAt (fun s => g u s) (-(κ u t * (√(τ u t))⁻¹ * g u t)) t ∧
    ∃ Nt, HasDerivAt (fun s => N u s) Nt t ∧ ⟪Nt, B u t⟫ = 0 := by
  set Tt : ℝ → ℝ → E3 := fun u t => fderiv ℝ (Function.uncurry T) (u, t) (0, 1) with hTt
  set Bt : ℝ → ℝ → E3 := fun u t => fderiv ℝ (Function.uncurry B) (u, t) (0, 1) with hBt
  set Nt : ℝ → ℝ → E3 := fun u t => fderiv ℝ (Function.uncurry N) (u, t) (0, 1) with hNt
  have dT : ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => T u s) (Tt u t) t :=
    fun u t ht => sliceT H.smooth_T ht
  have dB : ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => B u s) (Bt u t) t :=
    fun u t ht => sliceT H.smooth_B ht
  have dN : ∀ u, ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => N u s) (Nt u t) t :=
    fun u t ht => sliceT H.smooth_N ht
  have fr := fun u t ht => frame_eqs (H.frame u t ht)
  -- first step
  have A : ∀ x, ∃ w gt, HasDerivAt (fun y => √(τ y t)) w x ∧ HasDerivAt (fun s => g x s) gt t ∧
      gt = -(κ x t * (√(τ x t))⁻¹ * g x t) ∧ g x t * ⟪Tt x t, N x t⟫ = - w / τ x t ∧
      ⟪Tt x t, B x t⟫ = √(τ x t) := by
    intro x
    have hτ := H.τ_pos x t ht
    have hq := Real.sqrt_pos.2 hτ
    have hg := H.g_pos x t ht
    have hw := (sliceU (u := x) H.smooth_τ ht).sqrt hτ.ne'
    have hgt := sliceT (u := x) H.smooth_g ht
    obtain ⟨X, h1, h2⟩ := mixed H.smooth_γ H.deriv_γ H.flow x ht
    have e1 := h1.unique (hgt.smul (dT x t ht))
    have e2 := h2.unique ((hw.inv hq.ne').smul (H.deriv_N x t ht))
    obtain ⟨tt, nn, bb, tn, tb, nb, nt, bt, bn⟩ := fr x t ht
    have t1 := const_inner ht (dT x t ht) (dT x t ht) (c := 1) (fun s hs => (fr x s hs).1)
    rw [real_inner_comm] at t1
    have t0 : ⟪Tt x t, T x t⟫ = 0 := by linarith
    have e := e1.symm.trans e2
    have eT := congrArg (fun v => ⟪v, T x t⟫) e
    have eN := congrArg (fun v => ⟪v, N x t⟫) e
    have eB := congrArg (fun v => ⟪v, B x t⟫) e
    simp only [inner_add_left, real_inner_smul_left, tt, nn, bb, tn, tb, nb, nt, bt, bn, t0,
      Pi.inv_apply, Real.sq_sqrt hτ.le] at eT eN eB
    refine ⟨_, _, hw, hgt, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · have hs := Real.mul_self_sqrt hτ.le
      apply mul_left_cancel₀ hg.ne'
      have : (√(τ x t))⁻¹ * τ x t = √(τ x t) := by
        field_simp; nlinarith
      rw [← this]; linarith
  -- second step : N_t is orthogonal to B
  have C : ∀ x, ⟪Nt x t, B x t⟫ = 0 := by
    intro x
    obtain ⟨w, gt, hw, hgt, -, a1, a2⟩ := A x
    have hτ := H.τ_pos x t ht
    have hg := H.g_pos x t ht
    have hκ := H.κ_pos x t ht
    obtain ⟨X, h1, h2⟩ := mixed H.smooth_T H.deriv_T dT x ht
    obtain ⟨tt, nn, bb, tn, tb, nb, nt, bt, bn⟩ := fr x t ht
    have e1 := h1.unique ((hgt.mul (sliceT (u := x) H.smooth_κ ht)).smul (dN x t ht))
    have e2 := (h2.inner ℝ (H.deriv_B x t ht)).unique
      (hw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (A y).choose_spec.choose_spec.2.2.2.2))
    have eB := congrArg (fun v => ⟪v, B x t⟫) e1
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, nb, Pi.mul_apply] at eB e2
    have : g x t * τ x t * ⟪Tt x t, N x t⟫ = -w := by
      calc _ = (g x t * ⟪Tt x t, N x t⟫) * τ x t := by ring
        _ = _ := by rw [a1]; field_simp
    have h0 : (g x t * κ x t) * ⟪Nt x t, B x t⟫ = 0 := by linarith
    exact (mul_eq_zero.1 h0).resolve_left (mul_pos hg hκ).ne'
  have D : ∀ x, ⟪Bt x t, N x t⟫ = 0 := by
    intro x
    have h := const_inner ht (dN x t ht) (dB x t ht) (fun s hs => (fr x s hs).2.2.2.2.2.1)
    rw [C x, real_inner_comm] at h
    linarith
  obtain ⟨w, gt, hw, hgt, a0, a1, a2⟩ := A u
  have hτ := H.τ_pos u t ht
  have hg := H.g_pos u t ht
  have hq := Real.sqrt_pos.2 hτ
  obtain ⟨tt, nn, bb, tn, tb, nb, nt, bt, bn⟩ := fr u t ht
  refine ⟨?_, a0 ▸ hgt, Nt u t, dN u t ht, C u⟩
  obtain ⟨X, h1, h2⟩ := mixed H.smooth_B H.deriv_B dB u ht
  have hτt := sliceT (u := u) H.smooth_τ ht
  have e1 := h1.unique ((hgt.mul hτt).neg.smul (dN u t ht))
  have e2 := (h2.inner ℝ (H.deriv_N u t ht)).unique
    ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall D))
  have b1 := const_inner ht (dB u t ht) (dB u t ht) (c := 1) (fun s hs => (fr u s hs).2.2.1)
  rw [real_inner_comm] at b1
  have b2 := const_inner ht (dT u t ht) (dB u t ht) (fun s hs => (fr u s hs).2.2.2.2.1)
  rw [a2, real_inner_comm] at b2
  have n1 := const_inner ht (dN u t ht) (dN u t ht) (c := 1) (fun s hs => (fr u s hs).2.1)
  rw [real_inner_comm] at n1
  have b0 : ⟪Bt u t, B u t⟫ = 0 := by linarith
  have n0 : ⟪Nt u t, N u t⟫ = 0 := by linarith
  have b3 : ⟪Bt u t, T u t⟫ = -√(τ u t) := by linarith
  have eN := congrArg (fun v => ⟪v, N u t⟫) e1
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    nn, n0, b0, b3] at eN e2
  have hs := Real.mul_self_sqrt hτ.le
  convert hτt.sqrt hτ.ne' using 1
  rw [eq_div_iff (by positivity)]
  apply mul_left_cancel₀ hg.ne'
  have h3 : gt * τ u t = -(κ u t * √(τ u t) * g u t) := by
    rw [a0]
    nth_rewrite 2 [← hs]
    field_simp
  linarith

lemma vec {f1 f2 f3 : ℝ → ℝ} {d1 d2 d3 x : ℝ} {v : E3} (h1 : HasDerivAt f1 d1 x)
    (h2 : HasDerivAt f2 d2 x) (h3 : HasDerivAt f3 d3 x) (e1 : v 0 = d1) (e2 : v 1 = d2)
    (e3 : v 2 = d3) :
    HasDerivAt (fun y => (!₂[f1 y, f2 y, f3 y] : E3)) v x := by
  have h : HasDerivAt (fun y => ![f1 y, f2 y, f3 y]) ![d1, d2, d3] x := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  have e : v = !₂[d1, d2, d3] := by
    ext i
    fin_cases i
    · exact e1
    · exact e2
    · exact e3
  rw [e]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt x h

lemma vecC {f1 f2 f3 : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 3 f1)
    (h2 : ContDiff ℝ 3 f2) (h3 : ContDiff ℝ 3 f3) (S : Set (ℝ × ℝ)) :
    ContDiffOn ℝ 3 (fun p => (!₂[f1 p, f2 p, f3 p] : E3)) S := by
  apply ContDiff.contDiffOn
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

lemma ex : ∃ (T N B : ℝ → ℝ → E3) (g κ τ : ℝ → ℝ → ℝ),
      IsFlow (-1) 0 (fun u t => !₂[Real.sinh (-t) * Real.cos u, Real.sinh (-t) * Real.sin u, u])
        T N B g κ τ := by
  have cne : ∀ t, Real.cosh t ≠ 0 := fun t => (Real.cosh_pos t).ne'
  have cs : ContDiff ℝ 3 (fun p : ℝ × ℝ => Real.sinh (-p.2)) := Real.contDiff_sinh.comp contDiff_snd.neg
  have cc : ContDiff ℝ 3 (fun p : ℝ × ℝ => Real.cosh p.2) := Real.contDiff_cosh.comp contDiff_snd
  have ci : ContDiff ℝ 3 (fun p : ℝ × ℝ => (Real.cosh p.2)⁻¹) := cc.inv fun p => cne _
  have co : ContDiff ℝ 3 (fun p : ℝ × ℝ => Real.cos p.1) := Real.contDiff_cos.comp contDiff_fst
  have si : ContDiff ℝ 3 (fun p : ℝ × ℝ => Real.sin p.1) := Real.contDiff_sin.comp contDiff_fst
  have hch : ∀ t, Real.cosh t ^ 2 = Real.sinh t ^ 2 + 1 := fun t => Real.cosh_sq t
  refine ⟨fun u t => !₂[-(Real.sinh (-t) * Real.sin u * (Real.cosh t)⁻¹),
      Real.sinh (-t) * Real.cos u * (Real.cosh t)⁻¹, (Real.cosh t)⁻¹],
    fun u t => !₂[-Real.cos u, -Real.sin u, 0],
    fun u t => !₂[Real.sin u * (Real.cosh t)⁻¹, -(Real.cos u * (Real.cosh t)⁻¹),
      Real.sinh (-t) * (Real.cosh t)⁻¹],
    fun u t => Real.cosh t, fun u t => Real.sinh (-t) * (Real.cosh t)⁻¹ ^ 2,
    fun u t => (Real.cosh t)⁻¹ ^ 2, ?_⟩
  constructor
  · exact vecC (cs.mul co) (cs.mul si) contDiff_fst _
  · exact vecC ((cs.mul si).mul ci).neg ((cs.mul co).mul ci) ci _
  · exact vecC co.neg si.neg contDiff_const _
  · exact vecC (si.mul ci) (co.mul ci).neg (cs.mul ci) _
  · exact cc.contDiffOn
  · exact (cs.mul (ci.pow 2)).contDiffOn
  · exact (ci.pow 2).contDiffOn
  · intro u t _
    have h1 := Real.sin_sq_add_cos_sq u
    have h2 := hch t
    have h3 := cne t
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [PiLp.inner_apply, Fin.sum_univ_three, -EuclideanSpace.norm_eq, -inner_self_eq_norm_sq_to_K] <;> field_simp <;> grind
  · intro u t _; exact Real.cosh_pos t
  · intro u t ht
    have := Real.sinh_pos_iff.2 (neg_pos.2 ht.2)
    have := Real.cosh_pos t
    positivity
  · intro u t _
    have := Real.cosh_pos t
    positivity
  · intro u t _
    have h3 := cne t
    refine vec ((Real.hasDerivAt_cos u).const_mul _) ((Real.hasDerivAt_sin u).const_mul _)
      (hasDerivAt_id u) ?_ ?_ ?_ <;> simp <;> field_simp
  · intro u t _
    have h3 := cne t
    refine vec (((Real.hasDerivAt_sin u).const_mul _).mul_const _).neg
      (((Real.hasDerivAt_cos u).const_mul _).mul_const _)
      (hasDerivAt_const u _) ?_ ?_ ?_ <;> simp <;> field_simp
  · intro u t _
    have h3 := cne t
    have h2 := hch t
    refine vec (Real.hasDerivAt_cos u).neg (Real.hasDerivAt_sin u).neg
      (hasDerivAt_const u _) ?_ ?_ ?_ <;> simp <;> field_simp <;> grind
  · intro u t _
    have h3 := cne t
    refine vec ((Real.hasDerivAt_sin u).mul_const _) ((Real.hasDerivAt_cos u).mul_const _).neg
      (hasDerivAt_const u _) ?_ ?_ ?_ <;> simp <;> field_simp
  · intro u t _
    have h3 := cne t
    have hs : HasDerivAt (fun s => Real.sinh (-s)) (-Real.cosh t) t := by
      simpa using (hasDerivAt_neg t).sinh
    have hq : √((Real.cosh t)⁻¹ ^ 2) = (Real.cosh t)⁻¹ :=
      Real.sqrt_sq (inv_nonneg.2 (Real.cosh_pos t).le)
    simp only [hq]
    refine vec (hs.mul_const _) (hs.mul_const _)
      (hasDerivAt_const t _) ?_ ?_ ?_ <;> simp

end OMA_Helpers

open OMA.S_mo_325617 OMA_Helpers in
open scoped RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_325617.main := by
  refine ⟨fun a b γ T N B g κ τ H => ⟨?_, fun u t ht => ⟨(key H u ht).1, (key H u ht).2.1⟩, ?_⟩, ex⟩
  · intro u t ht
    obtain ⟨tt, nn, bb, tn, tb, nb, nt, bt, bn⟩ := frame_eqs (H.frame u t ht)
    obtain ⟨hk, hg, Nt, hN, hNB⟩ := key H u ht
    have hτ := H.τ_pos u t ht
    have hq := Real.sqrt_pos.2 hτ
    have gp := H.g_pos u t ht
    have eu : ∀ x, Xu γ x t = g x t • T x t := fun x => (H.deriv_γ x t ht).deriv
    have et : ∀ s ∈ Set.Ioo a b, Xt γ u s = (√(τ u s))⁻¹ • N u s := fun s hs => (H.flow u s hs).deriv
    have euu : ⟪Xuu γ u t, B u t⟫ = 0 := by
      have h := (((sliceU (u := u) H.smooth_g ht).smul (H.deriv_T u t ht)).congr_of_eventuallyEq
        (f₁ := fun x => Xu γ x t) (Filter.Eventually.of_forall eu)).deriv
      have h2 : Xuu γ u t = deriv (fun x => Xu γ x t) u := rfl
      rw [h2, h]
      simp [inner_add_left, real_inner_smul_left, tb, nb]
    have ett : ⟪Xtt γ u t, B u t⟫ = 0 := by
      have h := (((hk.inv hq.ne').smul hN).congr_of_eventuallyEq (f₁ := fun s => Xt γ u s) (by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using et s hs)).deriv
      have h2 : Xtt γ u t = deriv (fun s => Xt γ u s) t := rfl
      rw [h2, h]
      simp [inner_add_left, real_inner_smul_left, hNB, nb]
    have f0 : ⟪Xu γ u t, Xt γ u t⟫ = 0 := by
      rw [eu, et t ht]; simp [real_inner_smul_left, real_inner_smul_right, tn]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold gram
      rw [f0, eu, et t ht]
      simp only [real_inner_smul_left, real_inner_smul_right, tt, nn]
      have : 0 < (√(τ u t))⁻¹ := inv_pos.2 hq
      have := mul_pos (mul_pos gp gp) (mul_pos this this)
      linarith
    · have := real_inner_self_eq_norm_sq (B u t)
      rw [bb] at this
      nlinarith [norm_nonneg (B u t)]
    · rw [eu]; simp [real_inner_smul_left, tb]
    · rw [et t ht]; simp [real_inner_smul_left, nb]
    · unfold meanCurv
      rw [euu, ett, f0]; simp
  · intro u s hs t ht hst
    have sub : ∀ r ∈ Set.Icc s t, r ∈ Set.Ioo a b := fun r hr =>
      ⟨hs.1.trans_le hr.1, hr.2.trans_lt ht.2⟩
    have hc : ContinuousOn (fun r => κ u r) (Set.uIcc s t) := by
      rw [Set.uIcc_of_le hst]
      intro r hr
      exact (sliceT H.smooth_κ (sub r hr)).continuousAt.continuousWithinAt
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => √(τ u r)) (f' := fun r => κ u r) (a := s) (b := t)
      (fun r hr => (key H u (sub r (by rwa [Set.uIcc_of_le hst] at hr))).1) hc.intervalIntegrable
    have hp : 0 ≤ ∫ r in s..t, κ u r :=
      intervalIntegral.integral_nonneg hst fun r hr => (H.κ_pos u r (sub r hr)).le
    refine ⟨?_, ?_, ?_⟩
    · rw [hI, add_sub_cancel, Real.sq_sqrt (H.τ_pos u t ht).le]
    · rw [hI] at hp
      exact (Real.sqrt_le_sqrt_iff (H.τ_pos u t ht).le).1 (sub_nonneg.1 hp)
    · have hg := fun r hr => (key H u (sub r hr)).2.1
      refine antitoneOn_of_deriv_nonpos (f := fun r => g u r) (convex_Icc s t)
        (fun r hr => (hg r hr).continuousAt.continuousWithinAt)
        (fun r hr => (hg r (interior_subset hr)).differentiableAt.differentiableWithinAt)
        (fun r hr => ?_) (Set.left_mem_Icc.2 hst) (Set.right_mem_Icc.2 hst) hst
      have hr' := interior_subset hr
      rw [(hg r hr').deriv]
      have h1 := H.κ_pos u r (sub r hr')
      have h2 := H.g_pos u r (sub r hr')
      have : 0 ≤ κ u r * (√(τ u r))⁻¹ * g u r := by positivity
      linarith
