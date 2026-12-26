import OMAStatements.S_mo_369181

open OMA.S_mo_369181
open Set Filter Topology

namespace Work369181

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma momentum (G : X → X →L[ℝ] X →L[ℝ] ℝ) (x : ℝ → X) (hG : ContDiff ℝ 1 G)
    (hx : ContDiff ℝ 2 x) (t : ℝ) :
    HasDerivAt (fun s => G (x s) (deriv x s))
      (fderiv ℝ G (x t) (deriv x t) (deriv x t) + G (x t) (deriv (deriv x) t)) t := by
  have h1 : HasDerivAt x (deriv x t) t := (hx.differentiable (by norm_num) t).hasDerivAt
  have h2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hx.deriv' (n := 1)).differentiable (by norm_num) t).hasDerivAt
  have h3 : HasDerivAt (fun s => G (x s)) (fderiv ℝ G (x t) (deriv x t)) t :=
    (hG.differentiable (by norm_num) (x t)).hasFDerivAt.comp_hasDerivAt t h1
  exact h3.clm_apply h2

lemma mom_apply (G : X → X →L[ℝ] X →L[ℝ] ℝ) (x : ℝ → X) (hG : ContDiff ℝ 1 G)
    (hx : ContDiff ℝ 2 x) (t : ℝ) (w : X) :
    deriv (fun s => G (x s) (deriv x s) w) t
      = fderiv ℝ G (x t) (deriv x t) (deriv x t) w + G (x t) (deriv (deriv x) t) w := by
  have := (momentum G x hG hx t).clm_apply (hasDerivAt_const t w)
  simpa using this.deriv

lemma main_aux : type_of% @OMA.S_mo_369181.main := by
  intro X _ _ G R V x hG hsym hV hx
  have h1 : ∀ t, HasDerivAt x (deriv x t) t := fun t =>
    (hx.differentiable (by norm_num) t).hasDerivAt
  have h2 : ∀ t, HasDerivAt (deriv x) (deriv (deriv x) t) t := fun t =>
    ((hx.deriv' (n := 1)).differentiable (by norm_num) t).hasDerivAt
  have hVx : ∀ t, HasDerivAt (fun s => V (x s)) (fderiv ℝ V (x t) (deriv x t)) t := fun t =>
    (hV.differentiable (by norm_num) (x t)).hasFDerivAt.comp_hasDerivAt t (h1 t)
  refine ⟨?_, ?_, ?_⟩
  · intro t hL
    have h := (((momentum G x hG hx t).clm_apply (h2 t)).div_const 2).add (hVx t)
    refine h.congr_deriv ?_
    have e := hL (deriv x t)
    rw [mom_apply G x hG hx] at e
    have s := hsym (x t) (deriv x t) (deriv (deriv x) t)
    simp only [add_apply]
    linarith
  · intro E τ I hI hlt hτ hE s hs
    set t := τ s with ht
    set k : ℝ → ℝ := fun q => E - V (x q) with hk
    have kpos : ∀ q ∈ I, 0 < k (τ q) := fun q hq => sub_pos.2 (hlt q hq)
    set y := x ∘ τ with hy
    have dy : ∀ q ∈ I, deriv y q = (1 / k (τ q)) • deriv x (τ q) := fun q hq =>
      ((h1 (τ q)).scomp q (hτ q hq)).deriv
    have kne : k t ≠ 0 := (kpos s hs).ne'
    have speed : G (x t) (deriv x t) (deriv x t) = 2 * k t := by
      have := hE s hs
      rw [← ht] at this
      simp only [hk]
      linarith
    have new_speed : k t * G (x t) (deriv y s) (deriv y s) = 2 := by
      rw [dy s hs, ← ht]
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [speed]
      field_simp
    refine ⟨?_, new_speed⟩
    have Hfd : ∀ q w, fderiv ℝ (fun q => (E - V q) • G q) q w (deriv y s) (deriv y s)
        = (E - V q) * fderiv ℝ G q w (deriv y s) (deriv y s)
          - fderiv ℝ V q w * G q (deriv y s) (deriv y s) := by
      intro q w
      have eqf : (fun q => (E - V q) • G q)
          = fun q => (G q).comp ((E - V q) • ContinuousLinearMap.id ℝ X) := by
        funext q
        ext a b
        simp
      have hc := ((hV.differentiable (by norm_num) q).hasFDerivAt.const_sub E).smul_const
        (ContinuousLinearMap.id ℝ X)
      have h := (hG.differentiable (by norm_num) q).hasFDerivAt.clm_comp hc
      rw [eqf, h.fderiv]
      simp [sub_eq_add_neg, add_comm]
    have lhs : ∀ w, deriv (fun q => ((E - V (y q)) • G (y q)) (deriv y q) w) s
        = deriv (fun q => G (x q) (deriv x q) w) t * (1 / k t) := by
      intro w
      have ev : (fun q => ((E - V (y q)) • G (y q)) (deriv y q) w)
          =ᶠ[𝓝 s] (fun q => G (x q) (deriv x q) w) ∘ τ := by
        filter_upwards [hI.mem_nhds hs] with q hq
        have : E - V (y q) = k (τ q) := rfl
        rw [this, dy q hq]
        simp only [map_smul, smul_apply, smul_eq_mul, Function.comp_apply]
        have : y q = x (τ q) := rfl
        rw [this]
        have := (kpos q hq).ne'
        field_simp
      rw [ev.deriv_eq]
      have d : DifferentiableAt ℝ (fun q => G (x q) (deriv x q) w) t :=
        ((momentum G x hG hx t).clm_apply (hasDerivAt_const t w)).differentiableAt
      have := d.hasDerivAt.comp s (hτ s hs)
      exact this.deriv
    have key : ∀ w,
        (deriv (fun q => ((E - V (y q)) • G (y q)) (deriv y q) w) s
          - fderiv ℝ (fun q => (E - V q) • G q) (y s) w (deriv y s) (deriv y s) / 2
          = -fderiv ℝ (fun _ : X => (0 : ℝ)) (y s) w - (0 : X →L[ℝ] X →L[ℝ] ℝ) (deriv y s) w)
        ↔ (deriv (fun q => G (x q) (deriv x q) w) t
          - fderiv ℝ G (x t) w (deriv x t) (deriv x t) / 2
          = -fderiv ℝ V (x t) w - (0 : X →L[ℝ] X →L[ℝ] ℝ) (deriv x t) w) := by
      intro w
      have ys : y s = x t := rfl
      rw [lhs w, Hfd, ys, dy s hs, ← ht]
      simp only [map_smul, smul_apply,
        smul_eq_mul, fderiv_fun_const, Pi.zero_apply, zero_apply,
        neg_zero, sub_zero]
      rw [speed]
      have e : (E - V (x t)) = k t := rfl
      rw [e]
      set a := deriv (fun q => G (x q) (deriv x q) w) t
      set b := fderiv ℝ G (x t) w (deriv x t) (deriv x t)
      set c := fderiv ℝ V (x t) w
      have id : a * (1 / k t) - (k t * (1 / k t * (1 / k t * b)) - c * (1 / k t * (1 / k t * (2 * k t)))) / 2
          = (a - b / 2 + c) * (1 / k t) := by
        field_simp
        ring
      rw [id, mul_zero, sub_zero, mul_eq_zero]
      have : (1 / k t) ≠ 0 := one_div_ne_zero kne
      constructor
      · rintro (h | h)
        · linarith
        · exact absurd h this
      · intro h; left; linarith
    exact forall_congr' key
  · intro E hlt
    set k : ℝ → ℝ := fun q => E - V (x q) with hk
    have kpos : ∀ t, 0 < k t := fun t => sub_pos.2 (hlt t)
    have kc : Continuous k := continuous_const.sub (hV.continuous.comp hx.continuous)
    set S : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, k u with hS
    have dS : ∀ t, HasStrictDerivAt S (k t) t := fun t => kc.integral_hasStrictDerivAt 0 t
    have smono : StrictMono S :=
      strictMono_of_deriv_pos fun t => by rw [(dS t).hasDerivAt.deriv]; exact kpos t
    set τ := Function.invFun S with hτ
    have left : ∀ t, τ (S t) = t := Function.leftInverse_invFun smono.injective
    have openI : IsOpen (range S) := by
      have : IsOpenMap S := isOpenMap_of_hasStrictDerivAt dS fun t => (kpos t).ne'
      exact this.isOpen_range
    refine ⟨τ, range S, openI, ?_, ?_, fun t => ⟨S t, ⟨t, rfl⟩, left t⟩⟩
    · exact eq_univ_of_forall fun t => ⟨S t, left t⟩
    · rintro s ⟨t, rfl⟩
      have := ((dS t).to_local_left_inverse (kpos t).ne'
        (Eventually.of_forall left)).hasDerivAt
      rw [left t, one_div]
      exact this

end Work369181

theorem OMA.solution : type_of% @OMA.S_mo_369181.main := Work369181.main_aux
