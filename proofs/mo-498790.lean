import OMAStatements.S_mo_498790
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_498790 Complex

lemma ne_of_half {X : Type} {f : X → ℂ} {x : X} (h : 0 < (f x).re) : f x ≠ 0 := by
  intro h0; rw [h0] at h; simp at h

lemma tpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero

lemma cont_log {X : Type} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f) :
    Continuous fun x : Half f => Complex.log (f x.1) :=
  (hf.comp continuous_subtype_val).clog fun x => Or.inl x.2

lemma cover_int {X : Type} {f : X → ℂ} (q : Cover f) (h : 0 < (f q.1.1).re) :
    ∃ k : ℤ, q.1.2 = Complex.log (f q.1.1) + k * (2 * Real.pi * Complex.I) := by
  apply Complex.exp_eq_exp_iff_exists_int.mp
  rw [Complex.exp_log (ne_of_half h)]; exact q.2.symm

lemma choose_eq {X : Type} {f : X → ℂ} (q : Cover f) (h : 0 < (f q.1.1).re) (k : ℤ)
    (e : q.1.2 = Complex.log (f q.1.1) + k * (2 * Real.pi * Complex.I)) :
    (cover_int q h).choose = k :=
  Int.cast_injective (α := ℂ) (mul_right_cancel₀ tpi
    (add_left_cancel ((cover_int q h).choose_spec.symm.trans e)))

noncomputable def homeo {X : Type} [TopologicalSpace X] (f : X → ℂ) (hf : Continuous f) :
    (Half f × ℤ) ≃ₜ {q : Cover f // 0 < (f q.1.1).re} where
  toFun p := ⟨⟨(p.1.1, Complex.log (f p.1.1) + p.2 * (2 * Real.pi * Complex.I)), by
    show f p.1.1 = _
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_log (ne_of_half p.1.2)]⟩, p.1.2⟩
  invFun q := (⟨q.1.1.1, q.2⟩, (cover_int q.1 q.2).choose)
  left_inv p := Prod.ext rfl (choose_eq _ p.1.2 _ rfl)
  right_inv q := by
    apply Subtype.ext; apply Subtype.ext
    exact Prod.ext rfl (cover_int q.1 q.2).choose_spec.symm
  continuous_toFun := by
    have h1 := (cont_log hf).comp (continuous_fst (X := Half f) (Y := ℤ))
    have h2 : Continuous fun p : Half f × ℤ => (p.2 : ℂ) :=
      continuous_of_discreteTopology.comp continuous_snd
    exact (((continuous_subtype_val.comp continuous_fst).prodMk
      (h1.add (h2.mul continuous_const))).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have hx : Continuous fun q : {q : Cover f // 0 < (f q.1.1).re} => (⟨q.1.1.1, q.2⟩ : Half f) :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    refine hx.prodMk ?_
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    have hw : Continuous fun q : {q : Cover f // 0 < (f q.1.1).re} =>
        ((q.1.1.2 - Complex.log (f q.1.1.1)) / (2 * Real.pi * Complex.I)).re :=
      Complex.continuous_re.comp (((continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val)).sub
        ((cont_log hf).comp hx)).div_const _)
    refine hw.congr fun q => ?_
    have h := (cover_int q.1 q.2).choose_spec
    have h3 : (q.1.1.2 - Complex.log (f q.1.1.1)) / (2 * Real.pi * Complex.I)
        = ((cover_int q.1 q.2).choose : ℂ) := by
      rw [div_eq_iff tpi]; exact sub_eq_iff_eq_add'.mpr h
    rw [h3]; simp

noncomputable def sec {X : Type} [TopologicalSpace X] (f : X → ℂ) (hf : Continuous f) :
    C(Half f, Cover f) where
  toFun x := ⟨(x.1, Complex.log (f x.1)), (Complex.exp_log (ne_of_half x.2)).symm⟩
  continuous_toFun := (continuous_subtype_val.prodMk (cont_log hf)).subtype_mk _

lemma part1 {X : Type} [TopologicalSpace X] (f : X → ℂ) (hf : Continuous f) :
    Topology.IsOpenEmbedding (sec f hf) := by
  have ho : IsOpen {q : Cover f | 0 < (f q.1.1).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp
      (hf.comp (continuous_fst.comp continuous_subtype_val)))
  have h0 : Topology.IsOpenEmbedding fun x : Half f => (x, (0 : ℤ)) := by
    refine .of_continuous_injective_isOpenMap (by fun_prop) (fun a b h => (Prod.ext_iff.mp h).1) ?_
    intro U hU
    have : (fun x : Half f => (x, (0 : ℤ))) '' U = U ×ˢ {0} := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨c, hc, h⟩
        cases h
        exact ⟨hc, rfl⟩
      · rintro ⟨ha, hb⟩
        obtain rfl : b = 0 := hb
        exact ⟨a, ha, rfl⟩
    rw [this]; exact hU.prod (isOpen_discrete _)
  have h := ho.isOpenEmbedding_subtypeVal.comp ((homeo f hf).isOpenEmbedding.comp h0)
  convert h using 1
  funext x
  apply Subtype.ext
  refine Prod.ext rfl ?_
  show Complex.log (f x.1) = Complex.log (f x.1) + ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
  simp

lemma re_pos (z : ℂ) (hz : 0 < z.re) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 < (Complex.exp ((-(t * z.arg) : ℝ) * Complex.I) * z).re := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have ha : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have e : Complex.exp ((-(t * z.arg) : ℝ) * Complex.I) * z
      = (‖z‖ : ℂ) * Complex.exp (((1 - t) * z.arg : ℝ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_left_comm, ← Complex.exp_add]
    simp only [Complex.norm_mul_exp_arg_mul_I]
    congr 2; push_cast; ring
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  refine mul_pos (norm_pos_iff.mpr hz0) (Real.cos_pos_of_mem_Ioo ?_)
  have : |(1 - t) * z.arg| < Real.pi / 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
    nlinarith [abs_nonneg z.arg]
  exact abs_lt.mp this

lemma part2 {X : Type} [TopologicalSpace X] (f : X → ℂ) (θ : ℝ × X → X) (hf : Continuous f)
    (hθ : Continuous θ) (h0 : ∀ x, θ (0, x) = x)
    (h : ∀ t x, f (θ (t, x)) = Complex.exp (t * Complex.I) * f x) :
    ∃ e : ContinuousMap.HomotopyEquiv (Half f) (Cover f),
        ∀ x, (e x).1 = (x.1, Complex.log (f x.1)) := by
  have key : ∀ q : Cover f, f (θ (-q.1.2.im, q.1.1)) = (Real.exp q.1.2.re : ℂ) := by
    intro q
    rw [h, q.2, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    apply Complex.ext <;> simp
  let g : C(Cover f, Half f) :=
    ⟨fun q => ⟨θ (-q.1.2.im, q.1.1), by
      rw [key, Complex.ofReal_re]; exact Real.exp_pos _⟩, by
      refine Continuous.subtype_mk (hθ.comp ?_) _
      fun_prop⟩
  have hlog := cont_log hf
  let H1 : (ContinuousMap.id (Half f)).Homotopy (g.comp (sec f hf)) :=
    { toFun := fun p => ⟨θ (-((p.1 : ℝ) * (Complex.log (f p.2.1)).im), p.2.1), by
        rw [h, Complex.log_im]; exact re_pos _ p.2.2 _ p.1.2.1 p.1.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (hθ.comp ?_) _
        have := Complex.continuous_im.comp (hlog.comp (continuous_snd (X := unitInterval)))
        exact (((continuous_subtype_val.comp continuous_fst).mul this).neg).prodMk
          (continuous_subtype_val.comp continuous_snd)
      map_zero_left := fun x => by apply Subtype.ext; simp [h0]
      map_one_left := fun x => by apply Subtype.ext; simp [g, sec] }
  let H2 : (ContinuousMap.id (Cover f)).Homotopy ((sec f hf).comp g) :=
    { toFun := fun p => ⟨(θ (-((p.1 : ℝ) * p.2.1.2.im), p.2.1.1),
          ((-((p.1 : ℝ) * p.2.1.2.im) : ℝ) : ℂ) * Complex.I + p.2.1.2), by
        show f (θ _) = _
        rw [h, Complex.exp_add, p.2.2]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk (hθ.comp ?_) ?_) _ <;> fun_prop
      map_zero_left := fun x => by apply Subtype.ext; simp [h0]
      map_one_left := fun x => by
        apply Subtype.ext
        refine Prod.ext (by simp [g, sec]) ?_
        show _ = Complex.log (f (θ (-x.1.2.im, x.1.1)))
        rw [key, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
        apply Complex.ext <;> simp }
  exact ⟨⟨sec f hf, g, ⟨H1.symm⟩, ⟨H2.symm⟩⟩, fun x => rfl⟩

lemma eval_smul {n m : ℕ} {w : Fin n → ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hp : MvPolynomial.IsWeightedHomogeneous w p m) (c : ℂ) (x : Fin n → ℂ) :
    MvPolynomial.eval (fun i => c ^ w i * x i) p = c ^ m * MvPolynomial.eval x p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hp (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  have : ∑ i, w i * d i = m := by rw [← hw]; simp [mul_comm]
  rw [this]; ring

lemma part3 (n m : ℕ) (w : Fin n → ℕ) (p : MvPolynomial (Fin n) ℂ) (r : ℝ) (hm : m ≠ 0)
    (hp : MvPolynomial.IsWeightedHomogeneous w p m) :
    ∃ e : ContinuousMap.HomotopyEquiv
          (Half fun x : {x : EuclideanSpace ℂ (Fin n) // ‖x‖ < r} => MvPolynomial.eval (fun i => x.1 i) p)
          (Cover fun x : {x : EuclideanSpace ℂ (Fin n) // ‖x‖ < r} => MvPolynomial.eval (fun i => x.1 i) p),
        ∀ x, (e x).1 = (x.1, Complex.log (MvPolynomial.eval (fun i => x.1.1 i) p)) := by
  have hn : ∀ (t : ℝ) (x : EuclideanSpace ℂ (Fin n)),
      ‖(WithLp.toLp 2 fun i => Complex.exp ((t / m : ℝ) * Complex.I) ^ w i * x i :
        EuclideanSpace ℂ (Fin n))‖ = ‖x‖ := by
    intro t x
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  refine part2 _ (fun q => ⟨WithLp.toLp 2 fun i =>
    Complex.exp ((q.1 / m : ℝ) * Complex.I) ^ w i * q.2.1 i, by rw [hn]; exact q.2.2⟩) ?_ ?_ ?_ ?_
  · exact (MvPolynomial.continuous_eval p).comp (by fun_prop)
  · refine Continuous.subtype_mk ?_ _
    fun_prop
  · intro x
    apply Subtype.ext
    ext i
    simp
  · intro t x
    show MvPolynomial.eval (fun i => Complex.exp ((t / m : ℝ) * Complex.I) ^ w i * x.1 i) p = _
    rw [eval_smul hp, ← Complex.exp_nat_mul]
    congr 2
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    push_cast
    field_simp

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_498790.main := by
  refine ⟨fun X _ f hf => ⟨⟨OMA_Helpers.sec f hf, fun _ => rfl, OMA_Helpers.part1 f hf⟩,
    OMA_Helpers.homeo f hf, fun _ _ => rfl⟩, ?_, ?_⟩
  · intro X _ f θ hf hθ h0 h
    exact OMA_Helpers.part2 f θ hf hθ h0 h
  · intro n m w p r hm hp
    exact OMA_Helpers.part3 n m w p r hm hp
