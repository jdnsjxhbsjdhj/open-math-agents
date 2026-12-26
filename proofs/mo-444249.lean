import OMAStatements.S_mo_444249
import Mathlib

namespace OMA_Helpers
open scoped RealInnerProductSpace
open Module

section Aux
variable {W H : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma d1 {F : W → H} (hF : ContDiff ℝ 3 F) : Differentiable ℝ (fderiv ℝ F) :=
  (hF.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)

lemma d2 {F : W → H} (hF : ContDiff ℝ 3 F) : Differentiable ℝ (fderiv ℝ (fderiv ℝ F)) :=
  ((hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
    (by norm_num)).differentiable (by norm_num)

lemma sym2 {F : W → H} (hF : ContDiff ℝ 3 F) (x a b : W) :
    fderiv ℝ (fderiv ℝ F) x a b = fderiv ℝ (fderiv ℝ F) x b a :=
  (hF.contDiffAt.isSymmSndFDerivAt (by simp; norm_num)).eq a b

lemma ap1 {F : W → H} (hF : ContDiff ℝ 3 F) (x u w : W) :
    fderiv ℝ (fun y => fderiv ℝ F y u) x w = fderiv ℝ (fderiv ℝ F) x w u := by
  rw [fderiv_clm_apply (d1 hF x) (by fun_prop)]; simp

lemma ap2 {F : W → H} (hF : ContDiff ℝ 3 F) (x u v w : W) :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ F) y u v) x w
      = fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x w u v := by
  have h := d2 hF
  rw [fderiv_clm_apply (by fun_prop) (by fun_prop), fderiv_clm_apply (h x) (by fun_prop)]
  simp

lemma sym3a {F : W → H} (hF : ContDiff ℝ 3 F) (x a b c : W) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x a c b := by
  rw [← ap2 hF, ← ap2 hF]
  congr 2
  ext y
  exact sym2 hF y b c

lemma sym3b {F : W → H} (hF : ContDiff ℝ 3 F) (x a b c : W) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x b a c := by
  have := ((hF.fderiv_right (m := 2) (by norm_num)).contDiffAt (x := x)).isSymmSndFDerivAt
    (by simp)
  rw [this.eq a b]

lemma g1 {F : W → H} (hF : ContDiff ℝ 3 F) (x u v w : W) :
    fderiv ℝ (fun y => ⟪fderiv ℝ F y u, fderiv ℝ F y v⟫) x w =
      ⟪fderiv ℝ F x u, fderiv ℝ (fderiv ℝ F) x w v⟫ +
        ⟪fderiv ℝ (fderiv ℝ F) x w u, fderiv ℝ F x v⟫ := by
  have h := d1 hF
  rw [fderiv_inner_apply ℝ (by fun_prop) (by fun_prop), ap1 hF, ap1 hF]

lemma g2 {F : W → H} (hF : ContDiff ℝ 3 F) (x u v w z : W) :
    fderiv ℝ (fun y => fderiv ℝ (fun y => ⟪fderiv ℝ F y u, fderiv ℝ F y v⟫) y w) x z =
      (⟪fderiv ℝ F x u, fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x z w v⟫ +
        ⟪fderiv ℝ (fderiv ℝ F) x z u, fderiv ℝ (fderiv ℝ F) x w v⟫) +
      (⟪fderiv ℝ (fderiv ℝ F) x w u, fderiv ℝ (fderiv ℝ F) x z v⟫ +
        ⟪fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x z w u, fderiv ℝ F x v⟫) := by
  have h := d1 hF
  have h' := d2 hF
  simp_rw [g1 hF]
  rw [fderiv_fun_add (DifferentiableAt.inner ℝ (by fun_prop) (by fun_prop))
      (DifferentiableAt.inner ℝ (by fun_prop) (by fun_prop)), ContinuousLinearMap.add_apply,
    fderiv_inner_apply ℝ (by fun_prop) (by fun_prop),
    fderiv_inner_apply ℝ (by fun_prop) (by fun_prop), ap1 hF, ap1 hF, ap2 hF, ap2 hF]

lemma koszul {F : W → H} (hF : ContDiff ℝ 3 F) (x u v w : W) :
    2 * ⟪fderiv ℝ (fderiv ℝ F) x u v, fderiv ℝ F x w⟫ =
      fderiv ℝ (fun y => ⟪fderiv ℝ F y v, fderiv ℝ F y w⟫) x u +
      fderiv ℝ (fun y => ⟪fderiv ℝ F y u, fderiv ℝ F y w⟫) x v -
      fderiv ℝ (fun y => ⟪fderiv ℝ F y u, fderiv ℝ F y v⟫) x w := by
  rw [g1 hF, g1 hF, g1 hF, sym2 hF x v u, sym2 hF x w v, sym2 hF x w u,
    real_inner_comm (fderiv ℝ F x v)]
  ring

lemma gauss {F : W → H} (hF : ContDiff ℝ 3 F) (x u v : W) :
    ⟪fderiv ℝ (fderiv ℝ F) x u u, fderiv ℝ (fderiv ℝ F) x v v⟫ -
      ⟪fderiv ℝ (fderiv ℝ F) x u v, fderiv ℝ (fderiv ℝ F) x u v⟫ =
    fderiv ℝ (fun y => fderiv ℝ (fun y => ⟪fderiv ℝ F y u, fderiv ℝ F y v⟫) y u) x v
    - 1 / 2 * fderiv ℝ (fun y => fderiv ℝ (fun y => ⟪fderiv ℝ F y u, fderiv ℝ F y u⟫) y v) x v
    - 1 / 2 * fderiv ℝ (fun y => fderiv ℝ (fun y => ⟪fderiv ℝ F y v, fderiv ℝ F y v⟫) y u) x u := by
  rw [g2 hF, g2 hF, g2 hF, sym2 hF x v u, sym3a hF x v u v, sym3b hF x v u u, sym3a hF x u v u,
    real_inner_comm (fderiv ℝ F x u), real_inner_comm (fderiv ℝ F x v)]
  ring

/-- second derivative test along a line -/
lemma maxtest {F : W → H} (hF : ContDiff ℝ 3 F) (c : H)
    (hm : ∀ w, ‖F w - c‖ ≤ ‖F 0 - c‖) (u : W) :
    ⟪fderiv ℝ (fderiv ℝ F) 0 u u, F 0 - c⟫ + ⟪fderiv ℝ F 0 u, fderiv ℝ F 0 u⟫ ≤ 0 := by
  have h0 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have h1 := d1 hF
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t • u) u t := fun t => by
    simpa using (hasDerivAt_id t).smul_const u
  have e1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (t • u) - c) (fderiv ℝ F (t • u) u) t := fun t =>
    ((h0 (t • u)).hasFDerivAt.comp_hasDerivAt t (hl t)).sub_const c
  have h3 : Differentiable ℝ (fun y => fderiv ℝ F y u) := by fun_prop
  have e2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => fderiv ℝ F (t • u) u)
      (fderiv ℝ (fderiv ℝ F) (t • u) u u) t := fun t => by
    have := (h3 (t • u)).hasFDerivAt.comp_hasDerivAt t (hl t)
    rw [ap1 hF] at this
    exact this
  set h : ℝ → ℝ := fun t => ⟪F (t • u) - c, F (t • u) - c⟫ with hh
  have k1 : ∀ t, HasDerivAt h (2 * ⟪fderiv ℝ F (t • u) u, F (t • u) - c⟫) t := fun t => by
    have := (e1 t).inner ℝ (e1 t)
    rw [real_inner_comm, ← two_mul] at this
    exact this
  have k1' : deriv h = fun t => 2 * ⟪fderiv ℝ F (t • u) u, F (t • u) - c⟫ :=
    funext fun t => (k1 t).deriv
  have k2 : deriv (deriv h) 0 = 2 * (⟪fderiv ℝ (fderiv ℝ F) 0 u u, F 0 - c⟫ +
      ⟪fderiv ℝ F 0 u, fderiv ℝ F 0 u⟫) := by
    rw [k1']
    have := (((e2 0).inner ℝ (e1 0)).const_mul 2).deriv
    rw [this]; simp only [zero_smul]; ring
  have hmax : IsLocalMax h 0 := Filter.Eventually.of_forall fun t => by
    simp only [hh, real_inner_self_eq_norm_sq, zero_smul]
    have := hm (t • u)
    gcongr
  by_contra hcon
  push Not at hcon
  have hpos : 0 < deriv (deriv h) 0 := by rw [k2]; linarith
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero (k1 0).continuousAt
  have hc : h =ᶠ[nhds 0] fun _ => h 0 := by
    filter_upwards [hmax, hmin] with t a b using le_antisymm a b
  have : deriv (deriv h) 0 = 0 := by
    rw [hc.deriv.deriv_eq]; simp
  linarith

lemma smallpoly {a b c e : ℝ} (h : ∀ t : ℝ, 0 ≤ a * t + b * t ^ 2 + c * t ^ 3 + e * t ^ 4) :
    a = 0 ∧ 0 ≤ b := by
  have key : ∀ (p q r s : ℝ), (∀ t : ℝ, 0 < t → 0 ≤ p + q * t + r * t ^ 2 + s * t ^ 3) →
      0 ≤ p := by
    intro p q r s hh
    have hc : Continuous fun t : ℝ => p + q * t + r * t ^ 2 + s * t ^ 3 := by fun_prop
    have ht : Filter.Tendsto (fun t : ℝ => p + q * t + r * t ^ 2 + s * t ^ 3)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds p) := by
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    exact ge_of_tendsto ht (by filter_upwards [self_mem_nhdsWithin] with t ht using hh t ht)
  have h1 : 0 ≤ a := key a b c e fun t ht => by
    have := h t
    by_contra hc
    push Not at hc
    nlinarith [mul_neg_of_pos_of_neg ht hc]
  have h2 : 0 ≤ -a := key (-a) b (-c) e fun t ht => by
    have := h (-t)
    by_contra hc
    push Not at hc
    nlinarith [mul_neg_of_pos_of_neg ht hc]
  have h3 : a = 0 := by linarith
  refine ⟨h3, key b c e 0 fun t ht => ?_⟩
  have := h t
  by_contra hc
  push Not at hc
  nlinarith [mul_neg_of_pos_of_neg (pow_pos ht 2) hc]

lemma otsuki [FiniteDimensional ℝ W] [FiniteDimensional ℝ H] (B : W →L[ℝ] W →L[ℝ] H)
    (L : W →L[ℝ] H) (hs : ∀ a b, B a b = B b a) (hL : Function.Injective L)
    (hN : ∀ a b c, ⟪B a b, L c⟫ = 0) (hd : finrank ℝ H < 2 * finrank ℝ W)
    (hB : ∀ u, ‖u‖ = 1 → B u u ≠ 0) :
    ∃ u v, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧ B u v = 0 ∧ ⟪B u u, B u u⟫ ≤ ⟪B u u, B v v⟫ := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : ProperSpace W := FiniteDimensional.proper_real W
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : W) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    (f := fun x => ⟪B x x, B x x⟫) (by fun_prop)
  have hu : ‖u‖ = 1 := by simpa using hu
  have hhom : ∀ x : W, ⟪B u u, B u u⟫ * ⟪x, x⟫ ^ 2 ≤ ⟪B x x, B x x⟫ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hx' : ‖x‖ ≠ 0 := by simpa using hx
    have h := hmin (a := ‖x‖⁻¹ • x) (by simp [norm_smul, hx'])
    simp only [Set.mem_setOf_eq, map_smul, ContinuousLinearMap.smul_apply, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real] at h
    rw [real_inner_self_eq_norm_sq x]
    have h2 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ‖x‖ ^ 4)
    calc _ = ⟪B u u, B u u⟫ * ‖x‖ ^ 4 := by ring
      _ ≤ _ := h2
      _ = _ := by field_simp
  -- kernel
  have hker : ∃ v, v ≠ 0 ∧ B u v = 0 := by
    have hle : (B u).toLinearMap.range ≤ (L.toLinearMap.range)ᗮ := by
      rintro _ ⟨b, rfl⟩
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨c, rfl⟩
      rw [real_inner_comm]
      exact hN u b c
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_add_finrank_orthogonal (L.toLinearMap.range)
    have h3 : finrank ℝ L.toLinearMap.range = finrank ℝ W := LinearMap.finrank_range_of_inj hL
    have h4 := (B u).toLinearMap.finrank_range_add_finrank_ker
    have h5 : 0 < finrank ℝ (B u).toLinearMap.ker := by omega
    have h6 := Module.nontrivial_of_finrank_pos h5
    obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : (B u).toLinearMap.ker)
    exact ⟨v, fun h => hv0 (Subtype.ext h), hv⟩
  obtain ⟨v0, hv0, hBv0⟩ := hker
  obtain ⟨v, hv, hBv⟩ : ∃ v, ‖v‖ = 1 ∧ B u v = 0 :=
    ⟨‖v0‖⁻¹ • v0, by simp [norm_smul, hv0], by simp [hBv0]⟩
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  set m := ⟪B u u, B u u⟫ with hm
  have hmpos : 0 < m := real_inner_self_pos.2 (hB u hu)
  set s := ⟪u, v⟫ with hsdef
  have hpoly : ∀ t : ℝ, 0 ≤ (-4 * m * s) * t + (2 * ⟪B u u, B v v⟫ - 2 * m - 4 * m * s ^ 2) * t ^ 2
      + (-4 * m * s) * t ^ 3 + (⟪B v v, B v v⟫ - m) * t ^ 4 := by
    intro t
    have h := hhom (u + t • v)
    have e1 : B (u + t • v) (u + t • v) = B u u + (t ^ 2) • B v v := by
      simp only [map_add, ContinuousLinearMap.add_apply, map_smul,
        ContinuousLinearMap.smul_apply, hs v u, hBv, smul_zero, add_zero, zero_add, smul_smul, sq]
    have e2 : ⟪u + t • v, u + t • v⟫ = 1 + 2 * t * s + t ^ 2 := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        huu, hvv, real_inner_comm u v]
      rw [← hsdef]; ring
    have e3 : ⟪B u u + (t ^ 2) • B v v, B u u + (t ^ 2) • B v v⟫ =
        m + 2 * t ^ 2 * ⟪B u u, B v v⟫ + t ^ 4 * ⟪B v v, B v v⟫ := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (B u u) (B v v)]
      rw [← hm]; ring
    rw [e1, e2, e3] at h
    nlinarith [h]
  obtain ⟨p1, p2⟩ := smallpoly hpoly
  have hs0 : s = 0 := by
    rcases mul_eq_zero.1 p1 with h | h
    · linarith
    · exact h
  refine ⟨u, v, hu, hv, hs0, hBv, ?_⟩
  rw [hs0] at p2
  linarith

lemma core [FiniteDimensional ℝ W] [FiniteDimensional ℝ H] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {F : W → H} {φ : W → K} (hF : ContDiff ℝ 3 F) (hφ : ContDiff ℝ 3 φ)
    (hiso : ∀ x u, ‖fderiv ℝ F x u‖ = ‖fderiv ℝ φ x u‖)
    (p0 : ∀ u, ‖fderiv ℝ φ 0 u‖ = ‖u‖)
    (e : K) (he : ‖e‖ = 1) (p1 : ∀ u, ⟪e, fderiv ℝ φ 0 u⟫ = 0)
    (p2 : ∀ u v, fderiv ℝ (fderiv ℝ φ) 0 u v = ⟪u, v⟫ • e)
    (c : H) (hm : ∀ w, ‖F w - c‖ ≤ ‖F 0 - c‖) (hr : ‖F 0 - c‖ < 1) :
    2 * finrank ℝ W ≤ finrank ℝ H := by
  by_contra hcon
  push Not at hcon
  have hin : ∀ u v, (fun x => ⟪fderiv ℝ F x u, fderiv ℝ F x v⟫) =
      fun x => ⟪fderiv ℝ φ x u, fderiv ℝ φ x v⟫ := by
    intro u v
    ext x
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← map_add, ← map_add, hiso, hiso, hiso]
  have hself : ∀ u : W, ‖u‖ = 1 → 1 ≤ - ⟪fderiv ℝ (fderiv ℝ F) 0 u u, F 0 - c⟫ := by
    intro u hu
    have := maxtest hF c hm u
    rw [real_inner_self_eq_norm_sq, hiso, p0, hu] at this
    linarith
  have hbig : ∀ u : W, ‖u‖ = 1 → 1 < ‖fderiv ℝ (fderiv ℝ F) 0 u u‖ := by
    intro u hu
    have h1 := hself u hu
    have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (fderiv ℝ (fderiv ℝ F) 0 u u) (F 0 - c))
    by_contra h3
    push Not at h3
    nlinarith [norm_nonneg (fderiv ℝ (fderiv ℝ F) 0 u u), norm_nonneg (F 0 - c)]
  obtain ⟨u, v, hu, hv, huv, hB, hle⟩ := otsuki (fderiv ℝ (fderiv ℝ F) 0) (fderiv ℝ F 0)
    (sym2 hF 0)
    ((injective_iff_map_eq_zero _).2 fun a ha => by
      have := hiso 0 a
      rw [ha, p0, norm_zero] at this
      exact norm_eq_zero.1 this.symm)
    (fun a b w => by
      have h1 := koszul hF 0 a b w
      have h2 := koszul hφ 0 a b w
      rw [hin, hin, hin, ← h2, p2, real_inner_smul_left, p1] at h1
      linarith)
    hcon (fun u hu h => by
      have := hbig u hu
      rw [h, norm_zero] at this
      linarith)
  have h1 := gauss hF 0 u v
  rw [hin, hin, hin, ← gauss hφ 0 u v, p2, p2, p2, hB, huv, real_inner_self_eq_norm_sq u,
    real_inner_self_eq_norm_sq v, hu, hv, one_pow, one_smul, zero_smul, inner_zero_left,
    inner_zero_left, real_inner_self_eq_norm_sq e, he] at h1
  have h3 := hbig u hu
  rw [real_inner_self_eq_norm_sq] at hle
  nlinarith

lemma comp1 {G : H → W} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (hG : ContDiff ℝ 3 G) (L : K →L[ℝ] H) (x a : K) :
    fderiv ℝ (fun y => G (L y)) x a = fderiv ℝ G (L x) (L a) := by
  have := ((hG.differentiable (by norm_num) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  exact congrArg (fun T => T a) this

lemma comp2 {G : H → W} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (hG : ContDiff ℝ 3 G) (L : K →L[ℝ] H) (x a b : K) :
    fderiv ℝ (fderiv ℝ (fun y => G (L y))) x a b = fderiv ℝ (fderiv ℝ G) (L x) (L a) (L b) := by
  have hc : ContDiff ℝ 3 (fun y => G (L y)) := hG.comp L.contDiff
  rw [← ap1 hc, ← ap1 hG]
  simp_rw [comp1 hG]
  have h := d1 hG
  have h2 : Differentiable ℝ fun y => fderiv ℝ G y (L b) := by fun_prop
  have := ((h2 (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  exact congrArg (fun T => T a) this

end Aux

section Sph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma aux1 (v : E) (x b : E) : fderiv ℝ (stereoInvFunAux v) x b =
    (‖x‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • b + (2 * ⟪x, b⟫) • v)
      - (2 * ⟪x, b⟫ * ((‖x‖ ^ 2 + 4)⁻¹) ^ 2) • ((4 : ℝ) • x + (‖x‖ ^ 2 - 4) • v) := by
  have hp : ‖x‖ ^ 2 + 4 ≠ 0 := by positivity
  have h0 : HasFDerivAt (fun w : E => ‖w‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h1 := (hasDerivAt_inv hp).comp_hasFDerivAt x (h0.add_const 4)
  have h2 := ((hasFDerivAt_id x).const_smul (4 : ℝ)).add ((h0.sub_const 4).smul_const v)
  have h3 := h1.smul h2
  have h4 : fderiv ℝ (stereoInvFunAux v) x = _ := h3.fderiv
  rw [h4]
  simp
  module

lemma aux2 (v : E) (a b : E) :
    fderiv ℝ (fderiv ℝ (stereoInvFunAux v)) 0 a b = ⟪a, b⟫ • v := by
  have hF : ContDiff ℝ 3 (stereoInvFunAux v) := contDiff_stereoInvFunAux
  rw [← ap1 hF]
  simp_rw [aux1]
  have h0 : HasFDerivAt (fun w : E => ‖w‖ ^ 2) (2 • innerSL ℝ (0 : E)) 0 :=
    (hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt
  have hp : ‖(0 : E)‖ ^ 2 + 4 ≠ 0 := by positivity
  have h1 := (hasDerivAt_inv hp).comp_hasFDerivAt (0 : E) (h0.add_const 4)
  have h2 := ((hasFDerivAt_id (0 : E)).const_smul (4 : ℝ)).add ((h0.sub_const 4).smul_const v)
  have h5 : HasFDerivAt (fun x : E => 2 * ⟪x, b⟫) ((2 : ℝ) • innerSL ℝ b) 0 := by
    have := ((innerSL ℝ b).hasFDerivAt (x := (0 : E))).const_mul 2
    simpa [real_inner_comm] using this
  have h6 := (h1.smul ((h5.smul_const v).const_add ((4 : ℝ) • b))).sub
    ((h5.mul (h1.pow 2)).smul h2)
  have h7 := congrArg (fun T => T a) h6.fderiv
  refine Eq.trans ?_ (h7.trans ?_)
  · rfl
  · simp [real_inner_comm]
    module

end Sph

open scoped Manifold ContDiff
open Metric OMA.S_mo_444249

lemma part1 (d : ℕ) (n : ℕ) (f : S d → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 3 f) (hi : IsRoundIsometric f)
    (hr : r < 1) (hb : ∀ p, f p ∈ closedBall c r) : 2 * d ≤ n := by
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (d + 1))
  have hne : Nonempty (S d) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hfc : Continuous f := hf.continuous
  obtain ⟨p, -, hp⟩ := (isCompact_univ (X := S d)).exists_isMaxOn Set.univ_nonempty
    (f := fun p => ‖f p - c‖) (by fun_prop)
  have hv : ‖(-p : S d).1‖ = 1 := by simpa using (-p : S d).2
  set v : EuclideanSpace ℝ (Fin (d + 1)) := (-p : S d).1 with hvdef
  have hv0 : v ≠ 0 := by rintro h; simp [h] at hv
  have hfin : finrank ℝ (ℝ ∙ v)ᗮ = d := Submodule.finrank_orthogonal_span_singleton hv0
  set L : (ℝ ∙ v)ᗮ →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := (ℝ ∙ v)ᗮ.subtypeL with hL
  have hG : ContDiff ℝ 3 (stereoInvFunAux v) := contDiff_stereoInvFunAux
  have hφ : ContDiff ℝ 3 (fun w => stereoInvFunAux v (L w)) := hG.comp L.contDiff
  have hψ : ContMDiff 𝓘(ℝ, (ℝ ∙ v)ᗮ) (𝓡 d) 3 (stereoInvFun hv) :=
    ContMDiff.codRestrict_sphere hφ.contMDiff (fun w => stereoInvFunAux_mem hv w.2)
  have hF : ContDiff ℝ 3 (fun w => f (stereoInvFun hv w)) :=
    contMDiff_iff_contDiff.1 (hf.comp hψ)
  have h0 : stereoInvFun hv 0 = p := by
    ext1
    simp [hvdef, smul_smul]
  have key := core hF hφ ?_ ?_ v hv ?_ ?_ c ?_ ?_
  · simpa [hfin] using key
  · intro x u
    have a1 := mfderiv_comp x (hf.mdifferentiable (by norm_num) (stereoInvFun hv x))
      (hψ.mdifferentiable (by norm_num) x)
    have a2 := mfderiv_comp x
      ((contMDiff_coe_sphere (m := 3) (E := EuclideanSpace ℝ (Fin (d + 1)))
        (n := d)).mdifferentiable (by norm_num) (stereoInvFun hv x))
      (hψ.mdifferentiable (by norm_num) x)
    have h := hi (stereoInvFun hv x) (mfderiv 𝓘(ℝ, (ℝ ∙ v)ᗮ) (𝓡 d) (stereoInvFun hv) x u)
    have b1 := congrArg (fun T => T u) a1
    have b2 := congrArg (fun T => T u) a2
    rw [mfderiv_eq_fderiv] at b1 b2
    exact (congrArg (norm (E := EuclideanSpace ℝ (Fin n))) b1).trans
      (h.trans (congrArg (norm (E := EuclideanSpace ℝ (Fin (d + 1)))) b2).symm)
  · intro u
    rw [comp1 hG, map_zero, (hasFDerivAt_stereoInvFunAux v).fderiv]
    rfl
  · intro u
    rw [comp1 hG, map_zero, (hasFDerivAt_stereoInvFunAux v).fderiv]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 u.2
  · intro a b
    rw [comp2 hG, map_zero, aux2]
    rfl
  · intro w
    rw [h0]
    exact hp (Set.mem_univ _)
  · rw [h0]
    have := hb p
    rw [mem_closedBall, dist_eq_norm] at this
    linarith

end OMA_Helpers

open OMA_Helpers OMA.S_mo_444249 in
theorem OMA.solution : type_of% @OMA.S_mo_444249.main := by
  intro d hd
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (d + 1))
  refine ⟨part1 d, ?_, ?_⟩
  · intro n h
    obtain ⟨f, h1, h2, -, h3⟩ := h (Metric.ball 0 (1 / 2)) Metric.isOpen_ball
      ⟨0, by simp⟩
    exact part1 d n f 0 (1 / 2) (contMDiff_infty.1 h1 3) h2
      (by norm_num) fun p => Metric.ball_subset_closedBall (h3 ⟨p, rfl⟩)
  · exact ⟨Subtype.val, contMDiff_coe_sphere, fun p v => rfl,
      fun p => Metric.sphere_subset_closedBall p.2⟩
