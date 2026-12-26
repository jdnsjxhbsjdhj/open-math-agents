import OMAStatements.S_mo_135113
import Mathlib

open OMA.S_mo_135113 MeasureTheory Set

namespace OMA_Helpers

lemma tre (z : GaussianInt) : z.toComplex.re = z.re := (GaussianInt.intCast_re z).symm
lemma tim (z : GaussianInt) : z.toComplex.im = z.im := (GaussianInt.intCast_im z).symm

noncomputable def M (g : Gam) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; starRingEnd ℂ g.1.toComplex, 1, 0; 0, 0, 1]

noncomputable def A (g : Gam) : E →L[ℂ] E := LinearMap.toContinuousLinearMap (Matrix.toLin' (M g))

lemma A_apply (g : Gam) (v : E) :
    A g v = ![v 0, starRingEnd ℂ g.1.toComplex * v 0 + v 1, v 2] := by
  ext i
  fin_cases i <;> simp [A, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma act_eq (g : Gam) :
    act g = fun p => A g p + ![g.1.toComplex, g.2.1.toComplex, g.2.2.toComplex] := by
  funext p
  ext i
  fin_cases i <;> simp [A_apply, act]
  ring

lemma act_hasC (g : Gam) (p : E) : HasFDerivAt (𝕜 := ℂ) (act g) (A g) p := by
  rw [act_eq]
  exact (A g).hasFDerivAt.add_const _

lemma act_fderivR (g : Gam) (p : E) : fderiv ℝ (act g) p = (A g).restrictScalars ℝ :=
  ((act_hasC g p).restrictScalars ℝ).fderiv

lemma A_det (g : Gam) : (A g).det = 1 := by
  have : (A g).det = LinearMap.det (Matrix.toLin' (M g)) := rfl
  rw [this, LinearMap.det_toLin', M, Matrix.det_fin_three]
  simp

lemma toC_inj {z : GaussianInt} (h : z.toComplex = 0) : z = 0 :=
  GaussianInt.toComplex_eq_zero.1 h

lemma fin_ball (R : ℝ) : {z : GaussianInt | ‖z.toComplex‖ ≤ R}.Finite := by
  have h : ((fun z : GaussianInt => (z.re, z.im)) ⁻¹'
      ((Icc (-⌈R⌉) ⌈R⌉) ×ˢ (Icc (-⌈R⌉) ⌈R⌉))).Finite := by
    apply Set.Finite.preimage
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Zsqrtd.ext hab.1 hab.2
    · exact (finite_Icc _ _).prod (finite_Icc _ _)
  refine h.subset ?_
  intro z hz
  have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hz)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hz)
  have hc := Int.le_ceil R
  simp only [tre, tim] at h1 h2
  simp only [mem_preimage, mem_prod, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> (rify; linarith)

lemma near (z : ℂ) : ∃ g : GaussianInt, ‖z + g.toComplex‖ ≤ 2 := by
  refine ⟨⟨-⌊z.re⌋, -⌊z.im⌋⟩, ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := Int.floor_le z.re
  have h2 := Int.lt_floor_add_one z.re
  have h3 := Int.floor_le z.im
  have h4 := Int.lt_floor_add_one z.im
  have e1 : |(z + GaussianInt.toComplex ⟨-⌊z.re⌋, -⌊z.im⌋⟩).re| ≤ 1 := by
    simp only [Complex.add_re, tre]
    push_cast
    rw [abs_le]; constructor <;> linarith
  have e2 : |(z + GaussianInt.toComplex ⟨-⌊z.re⌋, -⌊z.im⌋⟩).im| ≤ 1 := by
    simp only [Complex.add_im, tim]
    push_cast
    rw [abs_le]; constructor <;> linarith
  linarith

lemma cocpt (p : E) : ∃ g, act g p ∈ Metric.closedBall (0 : E) 2 := by
  obtain ⟨a, ha⟩ := near (p 0)
  obtain ⟨b, hb⟩ := near (p 1 + starRingEnd ℂ a.toComplex * p 0)
  obtain ⟨c, hc⟩ := near (p 2)
  refine ⟨(a, b, c), ?_⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i <;> simpa [act]

lemma pd (K : Set E) (hK : IsCompact K) : {g | (act g '' K ∩ K).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ((fin_ball (2 * R)).prod ((fin_ball (2 * R + 2 * R * R)).prod (fin_ball (2 * R)))).subset ?_
  rintro ⟨a, b, c⟩ ⟨_, ⟨p, hp, rfl⟩, hq⟩
  have h1 := fun i => (norm_le_pi_norm p i).trans (hR p hp)
  have h2 := fun i => (norm_le_pi_norm _ i).trans (hR _ hq)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (h1 0)
  have a0 := h2 0
  have a1 := h2 1
  have a2 := h2 2
  simp only [act, Matrix.cons_val] at a0 a1 a2
  have ha : ‖a.toComplex‖ ≤ 2 * R := by
    have := norm_sub_le (p 0 + a.toComplex) (p 0)
    rw [add_sub_cancel_left] at this
    linarith [h1 0]
  have hc : ‖c.toComplex‖ ≤ 2 * R := by
    have := norm_sub_le (p 2 + c.toComplex) (p 2)
    rw [add_sub_cancel_left] at this
    linarith [h1 2]
  refine ⟨ha, ?_, hc⟩
  have := norm_sub_le (p 1 + starRingEnd ℂ a.toComplex * p 0 + b.toComplex)
    (p 1 + starRingEnd ℂ a.toComplex * p 0)
  rw [add_sub_cancel_left] at this
  have h3 := norm_add_le (p 1) (starRingEnd ℂ a.toComplex * p 0)
  rw [norm_mul, RCLike.norm_conj] at h3
  have h4 : ‖a.toComplex‖ * ‖p 0‖ ≤ 2 * R * R := by gcongr; exact h1 0
  change ‖b.toComplex‖ ≤ _
  linarith [h1 1]

noncomputable def om : E [⋀^Fin 2]→L[ℝ] ℝ :=
  { toFun := fun v => (v 0 0 * v 1 1 - v 0 1 * v 1 0).re + (v 0 2).re * (v 1 2).im
      - (v 0 2).im * (v 1 2).re
    map_update_add' := by
      intro _ v i x y
      fin_cases i <;> simp [Function.update] <;> ring
    map_update_smul' := by
      intro _ v i c x
      fin_cases i <;> simp [Function.update] <;> ring
    cont := by fun_prop
    map_eq_zero_of_eq' := by
      intro v i j h hij
      have : v 0 = v 1 := by
        fin_cases i <;> fin_cases j <;> simp_all
      simp only [this]
      ring_nf
      simp }

lemma om_apply (v w : E) : om ![v, w] = (v 0 * w 1 - v 1 * w 0).re + (v 2).re * (w 2).im
      - (v 2).im * (w 2).re := rfl

lemma pull (o : E [⋀^Fin 2]→L[ℝ] ℝ) (g : Gam) (v w : E) :
    (o.compContinuousLinearMap ((A g).restrictScalars ℝ)) ![v, w] = o ![A g v, A g w] := by
  change o _ = _
  congr 1
  ext i; fin_cases i <;> rfl

lemma om_closed : ClosedForm (fun _ => om) := by
  refine ⟨contDiff_const, ?_, ?_⟩
  · funext p
    ext v
    rw [extDeriv_apply (differentiableAt_const _)]
    simp
  · intro g p
    ext v
    rw [act_fderivR]
    have e : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [e, pull, om_apply, om_apply, A_apply, A_apply]
    simp only [Matrix.cons_val]
    congr 3
    ring

lemma om_nd (v : E) (h : ∀ w, om ![v, w] = 0) : v = 0 := by
  have a1 := h ![0, 1, 0]
  have a2 := h ![0, Complex.I, 0]
  have a3 := h ![1, 0, 0]
  have a4 := h ![Complex.I, 0, 0]
  have a5 := h ![0, 0, 1]
  have a6 := h ![0, 0, Complex.I]
  simp [om_apply] at a1 a2 a3 a4 a5 a6
  ext i
  fin_cases i <;> apply Complex.ext <;> simp [*]

noncomputable def iota : (Fin 4 → ℝ) →L[ℝ] E := LinearMap.toContinuousLinearMap
  { toFun := fun q => ![q 0 + q 1 * Complex.I, q 2 + q 3 * Complex.I, 0]
    map_add' := by
      intro x y; ext i; fin_cases i <;> simp <;> ring
    map_smul' := by
      intro c x; ext i; fin_cases i <;> simp <;> ring }

lemma iota_apply (q : Fin 4 → ℝ) :
    iota q = ![q 0 + q 1 * Complex.I, q 2 + q 3 * Complex.I, 0] := rfl

abbrev ex : E := ![1, 0, 0]
abbrev ey : E := ![Complex.I, 0, 0]
abbrev eu : E := ![0, 1, 0]
abbrev ev : E := ![0, Complex.I, 0]

lemma i0 : iota (Pi.single 0 1) = ex := by
  rw [iota_apply]; ext i; fin_cases i <;> simp
lemma i1 : iota (Pi.single 1 1) = ey := by
  rw [iota_apply]; ext i; fin_cases i <;> simp
lemma i2 : iota (Pi.single 2 1) = eu := by
  rw [iota_apply]; ext i; fin_cases i <;> simp
lemma i3 : iota (Pi.single 3 1) = ev := by
  rw [iota_apply]; ext i; fin_cases i <;> simp

noncomputable def X (p : E) : E := ![1, starRingEnd ℂ (p 0), 0]
noncomputable def Y (p : E) : E := ![Complex.I, Complex.I * starRingEnd ℂ (p 0), 0]

lemma X_iota (q : Fin 4 → ℝ) : X (iota q) = ex + (q 0 • eu + (-q 1) • ev) := by
  ext i; fin_cases i <;> simp [X, iota_apply]
lemma Y_iota (q : Fin 4 → ℝ) : Y (iota q) = ey + (q 1 • eu + q 0 • ev) := by
  ext i; fin_cases i <;> simp [Y, iota_apply]
  apply Complex.ext <;> simp

section form
variable (o : E [⋀^Fin 2]→L[ℝ] ℝ)

lemma upd (x a c : E) : Function.update ![a, c] 0 x = ![x, c] := by
  ext i; fin_cases i <;> rfl
lemma add_left (a b c : E) : o ![a + b, c] = o ![a, c] + o ![b, c] := by
  have := o.map_update_add ![a, c] 0 a b
  rwa [upd, upd, upd] at this
lemma smul_left (r : ℝ) (b c : E) : o ![r • b, c] = r * o ![b, c] := by
  have := o.map_update_smul ![b, c] 0 r b
  rwa [upd, upd] at this
lemma anti (a b : E) : o ![b, a] = - o ![a, b] := by
  have := o.toAlternatingMap.map_swap ![a, b] (show (0 : Fin 2) ≠ 1 by decide)
  have e : ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a] := by
    ext i; fin_cases i <;> simp
  rw [e] at this
  exact this
lemma self0 (a : E) : o ![a, a] = 0 := by
  have := anti o a a
  linarith
lemma add_right (a b c : E) : o ![c, a + b] = o ![c, a] + o ![c, b] := by
  rw [anti o (a+b) c, add_left, anti o a c, anti o b c]; ring
lemma smul_right (r : ℝ) (b c : E) : o ![c, r • b] = r * o ![c, b] := by
  rw [anti o (r • b) c, smul_left, anti o b c]; ring

lemma exY (q : Fin 4 → ℝ) : o ![Y (iota q), eu] = o ![ey, eu] - q 0 * o ![eu, ev] := by
  rw [Y_iota]
  simp only [add_left, smul_left, self0, anti o eu ev]
  ring
lemma exX (q : Fin 4 → ℝ) : o ![X (iota q), eu] = o ![ex, eu] + q 1 * o ![eu, ev] := by
  rw [X_iota]
  simp only [add_left, smul_left, self0, anti o eu ev]
  ring
lemma exXY (q : Fin 4 → ℝ) : o ![X (iota q), Y (iota q)] =
    o ![ex, ey] + q 0 * o ![ex, ev] + q 1 * o ![ey, ev]
    - q 0 * o ![Y (iota q), eu] + q 1 * o ![X (iota q), eu] := by
  rw [exX, exY, Y_iota, X_iota]
  simp only [add_left, smul_left, add_right, smul_right, self0, anti o eu ev, anti o ey eu,
    anti o ey ev]
  ring
end form

lemma closed3 {ω : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hd : Differentiable ℝ ω) (h : extDeriv ω = 0)
    (p a b c : E) : fderiv ℝ (fun p => ω p ![b, c]) p a - fderiv ℝ (fun p => ω p ![a, c]) p b
      + fderiv ℝ (fun p => ω p ![a, b]) p c = 0 := by
  have h1 := extDeriv_apply (hd p) ![a, b, c]
  rw [h] at h1
  have r0 : (0 : Fin 3).removeNth ![a, b, c] = ![b, c] := by
    ext i; fin_cases i <;> rfl
  have r1 : (1 : Fin 3).removeNth ![a, b, c] = ![a, c] := by
    ext i; fin_cases i <;> rfl
  have r2 : (2 : Fin 3).removeNth ![a, b, c] = ![a, b] := by
    ext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_three, r0, r1, r2] at h1
  simp at h1
  linarith

lemma ibound {n : ℕ} (a b : Fin n → ℝ) (hab : a ≤ b) (f : (Fin n → ℝ) → ℝ) (C : ℝ)
    (h : ∀ x ∈ Icc a b, |f x| ≤ C) : |∫ x in Icc a b, f x| ≤ C * ∏ i, (b i - a i) := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc a b) (f := f) (C := C)
    isCompact_Icc.measure_lt_top h
  rwa [Measure.real, Real.volume_Icc_pi_toReal hab] at this

/-- key estimate -/
lemma key {ω : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) ω) (h : extDeriv ω = 0)
    (C c : ℝ) (hY : ∀ p, |ω p ![Y p, eu]| ≤ C) (hX : ∀ p, |ω p ![X p, eu]| ≤ C)
    (hXY : ∀ p, |ω p ![X p, Y p]| ≤ C) (hc : ∀ p, c ≤ ω p ![eu, ev]) (R : ℝ) (hR : 1 ≤ R) :
    c * R ≤ 8 * C := by
  have hd : Differentiable ℝ ω := hs.differentiable (by simp)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hX 0)
  have hsW : ∀ a b, ContDiff ℝ (⊤ : ℕ∞) (fun p => ω p ![a, b]) := fun a b =>
    ((ContinuousAlternatingMap.apply ℝ E ℝ ![a, b]).contDiff).comp hs
  let W : E → E → (Fin 4 → ℝ) → ℝ := fun a b q => ω (iota q) ![a, b]
  let D : E → E → (Fin 4 → ℝ) → ((Fin 4 → ℝ) →L[ℝ] ℝ) := fun a b q =>
    (fderiv ℝ (fun p => ω p ![a, b]) (iota q)).comp iota
  have hW : ∀ a b q, HasFDerivAt (W a b) (D a b q) q := fun a b q =>
    (((hsW a b).differentiable (by simp) (iota q)).hasFDerivAt).comp q iota.hasFDerivAt
  have hWc : ∀ a b, Continuous (W a b) := fun a b =>
    (hsW a b).continuous.comp iota.continuous
  let P : Fin 4 → ((Fin 4 → ℝ) →L[ℝ] ℝ) := fun i => ContinuousLinearMap.proj i
  have hP : ∀ i q, HasFDerivAt (fun q : Fin 4 → ℝ => q i) (P i) q := fun i q =>
    (P i).hasFDerivAt
  let f : Fin 4 → (Fin 4 → ℝ) → ℝ := ![
    fun q => W ey eu q - q 0 * W eu ev q,
    fun q => -W ex eu q - q 1 * W eu ev q,
    fun q => W ex ey q + q 0 * W ex ev q + q 1 * W ey ev q,
    fun q => -(q 1 * W ey eu q) - q 0 * W ex eu q]
  let f' : Fin 4 → (Fin 4 → ℝ) → ((Fin 4 → ℝ) →L[ℝ] ℝ) := ![
    fun q => D ey eu q - (q 0 • D eu ev q + W eu ev q • P 0),
    fun q => -D ex eu q - (q 1 • D eu ev q + W eu ev q • P 1),
    fun q => D ex ey q + (q 0 • D ex ev q + W ex ev q • P 0)
      + (q 1 • D ey ev q + W ey ev q • P 1),
    fun q => -(q 1 • D ey eu q + W ey eu q • P 1) - (q 0 • D ex eu q + W ex eu q • P 0)]
  have hf : ∀ i q, HasFDerivAt (f i) (f' i q) q := by
    intro i q
    fin_cases i
    · exact (hW _ _ q).sub ((hP 0 q).mul (hW _ _ q))
    · exact (hW _ _ q).neg.sub ((hP 1 q).mul (hW _ _ q))
    · exact ((hW _ _ q).add ((hP 0 q).mul (hW _ _ q))).add ((hP 1 q).mul (hW _ _ q))
    · exact ((hP 1 q).mul (hW _ _ q)).neg.sub ((hP 0 q).mul (hW _ _ q))
  have hdiv : (fun q => ∑ i, f' i q (Pi.single i 1)) = fun q => -2 * W eu ev q := by
    funext q
    have c1 := closed3 hd h (iota q) ex ey eu
    have c2 := closed3 hd h (iota q) ex eu ev
    have c3 := closed3 hd h (iota q) ey eu ev
    rw [Fin.sum_univ_four]
    simp only [f', D, P, Matrix.cons_val, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, i0, i1, i2, i3, ContinuousLinearMap.proj_apply, smul_eq_mul]
    simp only [Pi.single_eq_same, ne_eq, Fin.reduceEq, not_false_eq_true, Pi.single_eq_of_ne]
    linear_combination c1 - q 0 * c2 - q 1 * c3
  have hR0 : 0 ≤ R := by linarith
  let b : Fin 4 → ℝ := ![R, R, R^2, R^2]
  have hb : (0 : Fin 4 → ℝ) ≤ b := by
    intro i; fin_cases i <;> simp [b] <;> positivity
  have hWi : IntegrableOn (fun q => -2 * W eu ev q) (Icc 0 b) :=
    (continuous_const.mul (hWc _ _)).continuousOn.integrableOn_compact isCompact_Icc
  have hdt := integral_divergence_of_hasFDerivAt_off_countable' 0 b hb f f' ∅ countable_empty
    (fun i => fun q _ => (hf i q).continuousAt.continuousWithinAt) (fun q _ i => hf i q)
    (by rw [hdiv]; exact hWi)
  rw [hdiv] at hdt
  have hvol : (volume : Measure (Fin 4 → ℝ)).real (Icc 0 b) = R^6 := by
    rw [Measure.real, Real.volume_Icc_pi_toReal hb, Fin.prod_univ_four]
    simp [b]; ring
  have hlow : (∫ q in Icc 0 b, -2 * W eu ev q) ≤ -2 * c * R^6 := by
    have := setIntegral_mono_on hWi (integrableOn_const (C := -2 * c)
      (isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
      (fun q _ => by have := hc (iota q); simp only [W]; linarith)
    rw [setIntegral_const, hvol, smul_eq_mul] at this
    linarith
  have hbd : ∀ i, ∀ q ∈ Icc 0 b, |f i q| ≤ (![C, C, 3 * R * C, 3 * R * C] : Fin 4 → ℝ) i := by
    intro i q hq
    have y := hY (iota q)
    have x := hX (iota q)
    have xy := hXY (iota q)
    have q0 : 0 ≤ q 0 := hq.1 0
    have q1 : 0 ≤ q 1 := hq.1 1
    have r0 : q 0 ≤ R := hq.2 0
    have r1 : q 1 ≤ R := hq.2 1
    have t0 : |q 0 * ω (iota q) ![Y (iota q), eu]| ≤ R * C := by
      rw [abs_mul, abs_of_nonneg q0]; gcongr
    have t1 : |q 1 * ω (iota q) ![X (iota q), eu]| ≤ R * C := by
      rw [abs_mul, abs_of_nonneg q1]; gcongr
    have t2 : |q 1 * ω (iota q) ![Y (iota q), eu]| ≤ R * C := by
      rw [abs_mul, abs_of_nonneg q1]; gcongr
    have t3 : |q 0 * ω (iota q) ![X (iota q), eu]| ≤ R * C := by
      rw [abs_mul, abs_of_nonneg q0]; gcongr
    have hRC : C ≤ R * C := le_mul_of_one_le_left hC hR
    rw [abs_le] at y x xy t0 t1 t2 t3
    have ey := exY (ω (iota q)) q
    have ex := exX (ω (iota q)) q
    have exy := exXY (ω (iota q)) q
    fin_cases i
    · simp only [f, W, Fin.zero_eta, Matrix.cons_val]
      rw [abs_le]; constructor <;> linarith [y.1, y.2]
    · simp only [f, W, Fin.mk_one, Matrix.cons_val]
      rw [abs_le]; constructor <;> linarith [x.1, x.2]
    · simp only [f, W, Fin.reduceFinMk, Matrix.cons_val]
      rw [abs_le]; constructor <;> linarith [xy.1, xy.2, t0.1, t0.2, t1.1, t1.2]
    · simp only [f, W, Fin.reduceFinMk, Matrix.cons_val]
      rw [ey] at t2
      rw [ex] at t3
      rw [abs_le]; constructor <;> linarith [t2.1, t2.2, t3.1, t3.2]
  have hface : ∀ i : Fin 4, ∀ t ∈ Icc (0 : ℝ) (b i),
      |∫ x in Icc ((0 : Fin 4 → ℝ) ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth t x)| ≤
      (![C, C, 3 * R * C, 3 * R * C] : Fin 4 → ℝ) i * ∏ j, (b (i.succAbove j) - 0) := by
    intro i t ht
    refine ibound _ _ (fun j => hb _) _ _ ?_
    intro x hx
    apply hbd
    rw [Fin.insertNth_mem_Icc]
    exact ⟨ht, hx⟩
  have hT : ∀ i : Fin 4, -(2 * ((![C, C, 3 * R * C, 3 * R * C] : Fin 4 → ℝ) i *
      ∏ j, (b (i.succAbove j) - 0))) ≤
      (∫ x in Icc ((0 : Fin 4 → ℝ) ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth (b i) x)) -
      ∫ x in Icc ((0 : Fin 4 → ℝ) ∘ i.succAbove) (b ∘ i.succAbove),
        f i (i.insertNth ((0 : Fin 4 → ℝ) i) x) := by
    intro i
    have h1 := abs_le.1 (hface i (b i) ⟨hb i, le_rfl⟩)
    have h2 := abs_le.1 (hface i ((0 : Fin 4 → ℝ) i) ⟨le_rfl, hb i⟩)
    linarith [h1.1, h2.2]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hT i)
  rw [← hdt] at hsum
  have hfin := hsum.trans hlow
  rw [Fin.sum_univ_four] at hfin
  simp only [Fin.prod_univ_three] at hfin
  have s : ∀ i j, b (Fin.succAbove i j) = ![![R, R^2, R^2], ![R, R^2, R^2], ![R, R, R^2],
      ![R, R, R^2]] i j := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [s, Matrix.cons_val] at hfin
  have hp : 0 < R^5 := by positivity
  have : (c * R) * R^5 ≤ (8 * C) * R^5 := by nlinarith [hfin]
  exact le_of_mul_le_mul_right this hp

lemma inv {ω : E → E [⋀^Fin 2]→L[ℝ] ℝ} (h : ClosedForm ω) (V U : E → E)
    (hV : ∀ g p, A g (V p) = V (act g p)) (hU : ∀ g p, A g (U p) = U (act g p)) (g : Gam) (p : E) :
    ω (act g p) ![V (act g p), U (act g p)] = ω p ![V p, U p] := by
  rw [← h.2.2 g p, act_fderivR, pull, hV, hU]

lemma cts {ω : E → E [⋀^Fin 2]→L[ℝ] ℝ} (h : ClosedForm ω) (V U : E → E)
    (hV : Continuous V) (hU : Continuous U) : Continuous (fun p => ω p ![V p, U p]) := by
  have h1 : Continuous (fun p => ![V p, U p]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact hV
    · exact hU
  exact h.1.continuous.eval h1

lemma bdd {ω : E → E [⋀^Fin 2]→L[ℝ] ℝ} (h : ClosedForm ω) (V U : E → E)
    (hV : ∀ g p, A g (V p) = V (act g p)) (hU : ∀ g p, A g (U p) = U (act g p))
    (cV : Continuous V) (cU : Continuous U) : ∃ C, ∀ p, |ω p ![V p, U p]| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
    (cts h V U cV cU).continuousOn
  refine ⟨C, fun p => ?_⟩
  obtain ⟨g, hg⟩ := cocpt p
  rw [← inv h V U hV hU g p]
  exact hC _ hg

lemma X_inv (g : Gam) (p : E) : A g (X p) = X (act g p) := by
  rw [A_apply]; ext i; fin_cases i <;> simp [X, act]
  ring
lemma Y_inv (g : Gam) (p : E) : A g (Y p) = Y (act g p) := by
  rw [A_apply]; ext i; fin_cases i <;> simp [Y, act]
  ring
lemma u_inv (g : Gam) (p : E) : A g ((fun _ => eu) p) = (fun _ => eu) (act g p) := by
  rw [A_apply]; ext i; fin_cases i <;> simp
lemma v_inv (g : Gam) (p : E) : A g ((fun _ => ev) p) = (fun _ => ev) (act g p) := by
  rw [A_apply]; ext i; fin_cases i <;> simp
lemma X_cts : Continuous X := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [X] <;> fun_prop
lemma Y_cts : Continuous Y := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [Y] <;> fun_prop

lemma no_kahler : ¬ ∃ ω, ClosedForm ω ∧ ∀ p v, v ≠ 0 → 0 < ω p ![v, Complex.I • v] := by
  rintro ⟨ω, h, hpos⟩
  obtain ⟨C1, h1⟩ := bdd h Y (fun _ => eu) Y_inv u_inv Y_cts continuous_const
  obtain ⟨C2, h2⟩ := bdd h X (fun _ => eu) X_inv u_inv X_cts continuous_const
  obtain ⟨C3, h3⟩ := bdd h X Y X_inv Y_inv X_cts Y_cts
  obtain ⟨p0, _, hp0⟩ := (isCompact_closedBall (0 : E) 2).exists_isMinOn
    ⟨0, by simp⟩ (cts h (fun _ => eu) (fun _ => ev) continuous_const continuous_const).continuousOn
  have hv : Complex.I • eu = ev := by ext i; fin_cases i <;> simp
  have hu : eu ≠ 0 := fun h => by simpa using congrFun h 1
  have hc := hpos p0 eu hu
  rw [hv] at hc
  have hmin : ∀ p, ω p0 ![eu, ev] ≤ ω p ![eu, ev] := by
    intro p
    obtain ⟨g, hg⟩ := cocpt p
    rw [← inv h (fun _ => eu) (fun _ => ev) u_inv v_inv g p]
    exact hp0 hg
  set c := ω p0 ![eu, ev]
  have k := key h.1 h.2.1 (max C1 (max C2 C3)) c (fun p => (h1 p).trans (by simp))
    (fun p => (h2 p).trans (by simp)) (fun p => (h3 p).trans (by simp)) hmin
  have hC : 0 ≤ max C1 (max C2 C3) := ((abs_nonneg _).trans (h1 0)).trans (by simp)
  have := k (8 * max C1 (max C2 C3) / c + 1) (by
    have : 0 ≤ 8 * max C1 (max C2 C3) / c := by positivity
    linarith)
  rw [mul_add, mul_div_cancel₀ _ hc.ne'] at this
  linarith

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_135113.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, pd, ⟨_, isCompact_closedBall (0 : E) 2, cocpt⟩, ?_,
    ⟨fun _ => om, om_closed, fun _ v hv => om_nd v hv⟩, no_kahler⟩
  · intro p
    ext i; fin_cases i <;> simp [act]
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩
    refine ⟨(a + a', b + b' + star a * a', c + c'), fun p => ?_⟩
    ext i; fin_cases i <;> simp [act, GaussianInt.toComplex_star] <;> ring
  · rintro ⟨a, b, c⟩
    refine ⟨(-a, -b + star a * a, -c), fun p => ?_⟩
    ext i; fin_cases i <;> simp [act, GaussianInt.toComplex_star]
    ring
  · rintro ⟨a, b, c⟩ p h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [act, Matrix.cons_val, add_eq_left] at h0 h2
    have ha := toC_inj h0
    have hc := toC_inj h2
    subst ha hc
    simp [act] at h1
    simp [h1]
  · intro g
    refine ⟨fun p => (act_hasC g p).differentiableAt, fun p => ?_⟩
    rw [(act_hasC g p).fderiv, A_det]
