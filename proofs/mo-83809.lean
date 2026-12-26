import OMAStatements.S_mo_83809
import Mathlib

open MvPolynomial Topology OMA.S_mo_83809

namespace OMA_Helpers

def NZ {R : Type*} [CommRing R] (J : Ideal R) (g : R) : Prop := ∀ a, g * a ∈ J → a ∈ J

lemma mem1 {R : Type*} [CommRing R] (J : Ideal R) (x a : R) :
    a ∈ J ⊔ Ideal.span {x} ↔ ∃ r, a - r * x ∈ J := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    exact ⟨r, by simpa using hy⟩
  · rintro ⟨r, hr⟩
    exact ⟨_, hr, r * x, Ideal.mem_span_singleton'.2 ⟨r, rfl⟩, by ring⟩

lemma nz_pow {R : Type*} [CommRing R] {J : Ideal R} {g : R} (h : NZ J g) (k : ℕ) :
    NZ J (g ^ k) := by
  induction k with
  | zero => intro a ha; simpa using ha
  | succ k ih =>
    intro a ha
    exact h _ (ih _ (by rwa [← mul_assoc, ← pow_succ]))

lemma nz_mod_pow {R : Type*} [CommRing R] {J : Ideal R} {x g : R} (hx : NZ J x)
    (hg : NZ (J ⊔ Ideal.span {x}) g) (k : ℕ) : NZ (J ⊔ Ideal.span {x ^ k}) g := by
  induction k with
  | zero => intro a _; exact (mem1 _ _ _).2 ⟨a, by simp⟩
  | succ k ih =>
    intro a ha
    obtain ⟨r, hr⟩ := (mem1 _ _ _).1 ha
    obtain ⟨s, hs⟩ := (mem1 _ _ _).1 (ih a ((mem1 _ _ _).2
      ⟨r * x, by convert hr using 1; ring⟩))
    have h1 : x ^ k * (g * s - r * x) ∈ J := by
      convert J.sub_mem hr (J.mul_mem_left g hs) using 1; ring
    obtain ⟨t, ht⟩ := (mem1 _ _ _).1 (hg s ((mem1 _ _ _).2 ⟨r, nz_pow hx k _ h1⟩))
    refine (mem1 _ _ _).2 ⟨t, ?_⟩
    convert J.add_mem hs (J.mul_mem_left (x ^ k) ht) using 1; ring

lemma nz_swap {R : Type*} [CommRing R] {J : Ideal R} {x g : R} (hx : NZ J x)
    (hg : NZ (J ⊔ Ideal.span {x}) g) : NZ (J ⊔ Ideal.span {g}) x := by
  intro a ha
  obtain ⟨b, hb⟩ := (mem1 _ _ _).1 ha
  obtain ⟨c, hc⟩ := (mem1 _ _ _).1 (hg b ((mem1 _ _ _).2
    ⟨a, by convert J.neg_mem hb using 1; ring⟩))
  refine (mem1 _ _ _).2 ⟨c, hx _ ?_⟩
  convert J.add_mem hb (J.mul_mem_left g hc) using 1; ring

lemma comp_mul {n : ℕ} (c g : Poly n) (p q : ℕ) (hg : g.IsHomogeneous q) :
    homogeneousComponent (p + q) (c * g) = homogeneousComponent p c * g := by
  have key : ∀ i, homogeneousComponent (p + q) (homogeneousComponent i c * g) =
      if i = p then homogeneousComponent i c * g else 0 := by
    intro i
    have h := (homogeneousComponent_isHomogeneous i c).mul hg
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 h)]
    by_cases hi : i = p
    · simp [hi]
    · rw [if_neg hi, if_neg (by omega)]
  conv_lhs => rw [← sum_homogeneousComponent c]
  rw [Finset.sum_mul, map_sum, Finset.sum_congr rfl (fun i _ => key i), Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using h), zero_mul]

lemma comp_self {n : ℕ} {a : Poly n} {p : ℕ} (ha : a.IsHomogeneous p) :
    homogeneousComponent p a = a := by
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 ha), if_pos rfl]

lemma algebraic {n : ℕ} (I : Ideal (Poly n))
    (hI : ∀ F ∈ I, ∀ m : ℕ, homogeneousComponent m F ∈ I)
    (e : ℕ) (g0 g1 g2 : Poly n) (h0 : g0.IsHomogeneous e) (h1 : g1.IsHomogeneous e)
    (h2 : g2.IsHomogeneous e) (n0 : NZ I g0) (n1 : NZ (I ⊔ Ideal.span {g0}) g1)
    (n2 : NZ (I ⊔ Ideal.span {g0} ⊔ Ideal.span {g1}) g2) :
    (∀ a0 a1 : Poly n, a0.IsHomogeneous e → a1.IsHomogeneous e →
        a0 * g1 - a1 * g0 ∈ I → ∃ c : ℂ, a0 - C c * g0 ∈ I ∧ a1 - C c * g1 ∈ I) ∧
      (∀ a01 a02 a12 : Poly n, a01.IsHomogeneous (e + e) →
        a02.IsHomogeneous (e + e) → a12.IsHomogeneous (e + e) →
        a01 * g2 + a12 * g0 - a02 * g1 ∈ I →
        ∃ b0 b1 b2 : Poly n, b0.IsHomogeneous e ∧ b1.IsHomogeneous e ∧
          b2.IsHomogeneous e ∧ a01 - (b1 * g0 - b0 * g1) ∈ I ∧
          a02 - (b2 * g0 - b0 * g2) ∈ I ∧ a12 - (b2 * g1 - b1 * g2) ∈ I) := by
  constructor
  · intro a0 a1 ha0 ha1 h
    obtain ⟨r, hr⟩ := (mem1 _ _ _).1 (n1 a0 ((mem1 _ _ _).2
      ⟨a1, by convert h using 1; ring⟩))
    have hr' := hI _ hr (0 + e)
    rw [map_sub, comp_mul _ _ _ _ h0, zero_add, comp_self ha0, homogeneousComponent_zero] at hr'
    refine ⟨_, hr', n0 _ ?_⟩
    convert I.sub_mem (I.mul_mem_left g1 hr') h using 1; ring
  · intro a01 a02 a12 h01 h02 h12 h
    obtain ⟨s, hs⟩ := (mem1 _ _ _).1 (n2 a01 ((mem1 _ _ _).2 ⟨a02, (mem1 _ _ _).2
      ⟨-a12, by convert h using 1; ring⟩⟩))
    obtain ⟨r, hr⟩ := (mem1 _ _ _).1 hs
    have hr' := hI _ hr (e + e)
    rw [map_sub, map_sub, comp_mul _ _ _ _ h0, comp_mul _ _ _ _ h1, comp_self h01] at hr'
    set b1 := homogeneousComponent e r with hb1
    set t := homogeneousComponent e s with ht
    have hb1h : b1.IsHomogeneous e := homogeneousComponent_isHomogeneous _ _
    have hth : t.IsHomogeneous e := homogeneousComponent_isHomogeneous _ _
    obtain ⟨u, hu⟩ := (mem1 _ _ _).1 (n1 (a02 - t * g2) ((mem1 _ _ _).2
      ⟨a12 + b1 * g2, by
        convert I.sub_mem (I.mul_mem_left g2 hr') h using 1; ring⟩))
    have hu' := hI _ hu (e + e)
    rw [map_sub, comp_mul _ _ _ _ h0, comp_self (h02.sub (hth.mul h2))] at hu'
    refine ⟨-t, b1, homogeneousComponent e u, hth.neg, hb1h,
      homogeneousComponent_isHomogeneous _ _, ?_, ?_, n0 _ ?_⟩
    · convert hr' using 1; ring
    · convert hu' using 1; ring
    · convert I.add_mem (I.sub_mem h (I.mul_mem_left g2 hr')) (I.mul_mem_left g1 hu') using 1
      ring

lemma pt_quot {n : ℕ} (I : Ideal (Poly n)) : IsQuotientMap (pt : Cone I → X I) :=
  isQuotientMap_quot_mk

lemma holo_cont {n : ℕ} {I : Ideal (Poly n)} {U : Set (X I)} (hU : IsOpen U) {f : X I → ℂ}
    (hf : Holo U f) : ContinuousOn f U := by
  rw [(pt_quot I).continuousOn_isOpen_iff hU]
  intro v hv
  obtain ⟨g, hg, h⟩ := hf v hv
  have : ContinuousAt (fun w : Cone I => g w.1) v :=
    ContinuousAt.comp (f := fun w : Cone I => w.1) hg.continuousAt continuous_subtype_val.continuousAt
  exact (this.congr (h.mono fun w hw => hw.symm)).continuousWithinAt

lemma int_part {n : ℕ} (I : Ideal (Poly n)) (H : CechH1Zero (Holo (I := I)))
    (H0 : ∀ f : X I → ℂ, Holo Set.univ f → ∃ c, ∀ y, f y = c) :
    CechH1Zero (fun (U : Set (X I)) (c : X I → ℤ) => ContinuousOn c U) := by
  intro ι U hU hcov c hc hcc
  obtain ⟨b, hb, hbc⟩ := H ι U hU hcov (fun i j y => (c i j y : ℂ)) (by
    intro i j v hv
    refine ⟨fun _ => (c i j (pt v) : ℂ), analyticAt_const, ?_⟩
    have h1 : ContinuousAt (c i j) (pt v) := (hc i j).continuousAt (((hU i).inter (hU j)).mem_nhds hv)
    have h2 : ContinuousAt (fun w : Cone I => c i j (pt w)) v :=
      ContinuousAt.comp (f := pt) h1 (pt_quot I).continuous.continuousAt
    have h3 := h2.eventually (IsOpen.mem_nhds (isOpen_discrete {c i j (pt v)}) rfl)
    exact h3.mono fun w hw => congrArg (Int.cast : ℤ → ℂ) (Set.mem_singleton_iff.1 hw)) (by
    intro i j k y hy
    exact_mod_cast hcc i j k y hy)
  choose s hs using hcov
  have two : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have glue : ∀ i j y, y ∈ U i → y ∈ U j →
      Complex.exp (2 * Real.pi * Complex.I * b i y) = Complex.exp (2 * Real.pi * Complex.I * b j y) := by
    intro i j y hi hj
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-c i j y, ?_⟩
    have := hbc i j y ⟨hi, hj⟩
    push_cast
    rw [this]; ring
  obtain ⟨K, hK⟩ := H0 (fun y => Complex.exp (2 * Real.pi * Complex.I * b (s y) y)) (by
    intro v _
    obtain ⟨g, hg, h⟩ := hb (s (pt v)) v (hs _)
    refine ⟨fun z => Complex.exp (2 * Real.pi * Complex.I * g z),
      (analyticAt_const.mul hg).cexp, ?_⟩
    have h2 := (pt_quot I).continuous.continuousAt.eventually ((hU (s (pt v))).mem_nhds (hs (pt v)))
    filter_upwards [h, h2] with w hw hw2
    rw [← hw]
    exact glue _ _ _ (hs _) hw2)
  rcases isEmpty_or_nonempty (X I) with hE | ⟨⟨y0⟩⟩
  · exact ⟨fun _ _ => 0, fun i => continuousOn_const, fun i j y => hE.elim y⟩
  have hint : ∀ i, ∀ y ∈ U i, ∃ m : ℤ, b i y - b (s y0) y0 = m := by
    intro i y hy
    have h1 := (glue i (s y) y hy (hs y)).trans ((hK y).trans (hK y0).symm)
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨m, mul_left_cancel₀ two ?_⟩
    linear_combination hm
  have hr : ∀ i, ∀ y ∈ U i, ((round (b i y - b (s y0) y0).re : ℤ) : ℂ) = b i y - b (s y0) y0 := by
    intro i y hy
    obtain ⟨m, hm⟩ := hint i y hy
    rw [hm]; simp
  refine ⟨fun i y => round (b i y - b (s y0) y0).re, fun i => ?_, fun i j y hy => ?_⟩
  · show ContinuousOn _ _
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
    have h1 : ContinuousOn (fun y => (b i y - b (s y0) y0).re) (U i) :=
      Complex.continuous_re.comp_continuousOn ((holo_cont (hU i) (hb i)).sub continuousOn_const)
    refine h1.congr fun y hy => ?_
    have := congrArg Complex.re (hr i y hy)
    simpa using this
  · have h1 := hr i y hy.1
    have h2 := hr j y hy.2
    have h3 := hbc i j y hy
    have : (c i j y : ℂ) = ((round (b j y - b (s y0) y0).re - round (b i y - b (s y0) y0).re : ℤ) : ℂ) := by
      rw [Int.cast_sub, h1, h2, h3]; ring
    exact_mod_cast this

lemma lift_part {Y : Type} [TopologicalSpace Y]
    (H : CechH1Zero (fun (U : Set Y) (c : Y → ℤ) => ContinuousOn c U)) (h : C(Y, Circle)) :
    ∃ θ : C(Y, ℝ), ∀ y, h y = Circle.exp (θ y) := by
  let U : Y → Set Y := fun x => {y | ((h y / h x : Circle) : ℂ) ∈ Complex.slitPlane}
  let t : Y → Y → ℝ := fun x y => Complex.arg (h y / h x : Circle) + Complex.arg (h x)
  have hq : ∀ x, Continuous fun y => ((h y / h x : Circle) : ℂ) := fun x =>
    Continuous.comp (g := fun z : Circle => (z : ℂ)) (by fun_prop)
      (h.continuous.div' continuous_const)
  have hU : ∀ x, IsOpen (U x) := fun x => Complex.isOpen_slitPlane.preimage (hq x)
  have hx : ∀ x, x ∈ U x := fun x => by simp [U]
  have ht : ∀ x, ContinuousOn (t x) (U x) := fun x y hy =>
    (((Complex.continuousAt_arg hy).comp (f := fun y => ((h y / h x : Circle) : ℂ))
      (hq x).continuousAt).add continuousAt_const).continuousWithinAt
  have hexp : ∀ x y, Circle.exp (t x y) = h y := fun x y => by
    simp only [t, Circle.exp_add, Circle.exp_arg]; simp
  have hint : ∀ i j y, ((round ((t j y - t i y) / (2 * Real.pi)) : ℤ) : ℝ) =
      (t j y - t i y) / (2 * Real.pi) := by
    intro i j y
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hexp j y).trans (hexp i y).symm)
    have : (t j y - t i y) / (2 * Real.pi) = m := by
      rw [hm]; field_simp; ring
    rw [this]; simp
  obtain ⟨b, hb, hbc⟩ := H Y U hU (fun y => ⟨y, hx y⟩)
    (fun i j y => round ((t j y - t i y) / (2 * Real.pi))) (by
      intro i j
      show ContinuousOn _ _
      rw [Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
      refine ContinuousOn.congr (f := fun y => (t j y - t i y) / (2 * Real.pi)) ?_
        fun y _ => hint i j y
      exact (((ht j).mono Set.inter_subset_right).sub
        ((ht i).mono Set.inter_subset_left)).div_const _) (by
      intro i j k y _
      have : (((round ((t j y - t i y) / (2 * Real.pi)) + round ((t k y - t j y) / (2 * Real.pi)) : ℤ)) : ℝ)
          = ((round ((t k y - t i y) / (2 * Real.pi)) : ℤ) : ℝ) := by
        rw [Int.cast_add, hint, hint, hint]; ring
      exact_mod_cast this)
  have hglue : ∀ i j y, y ∈ U i → y ∈ U j →
      t i y - b i y * (2 * Real.pi) = t j y - b j y * (2 * Real.pi) := by
    intro i j y hi hj
    have h1 := hint i j y
    rw [hbc i j y ⟨hi, hj⟩] at h1
    push_cast at h1
    have hp := Real.pi_pos
    field_simp at h1
    linarith
  refine ⟨⟨fun y => t y y - b y y * (2 * Real.pi), ?_⟩, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro y0
    have hn := (hU y0).mem_nhds (hx y0)
    have h1 : ContinuousAt (fun y => (b y0 y : ℝ)) y0 :=
      ContinuousAt.comp (f := b y0) (continuous_of_discreteTopology (f := fun m : ℤ => (m : ℝ))).continuousAt
        ((hb y0).continuousAt hn)
    have h2 := ((ht y0).continuousAt hn).sub (h1.mul (continuousAt_const (y := 2 * Real.pi)))
    refine h2.congr ?_
    filter_upwards [hn] with y hy
    exact hglue y0 y y hy (hx y)
  · intro y
    show h y = Circle.exp (t y y - b y y * (2 * Real.pi))
    exact (hexp y y).symm.trans (Circle.exp_eq_exp.2 ⟨b y y, by ring⟩)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_83809.main := by
  intro n I hI
  refine ⟨?_, fun H H0 => ⟨int_part I H H0, lift_part (int_part I H H0)⟩⟩
  intro d f0 f1 f2 h0 h1 h2 r0 r1 r2 k
  have hs : ∀ f : Poly n, f.IsHomogeneous d → (f ^ k).IsHomogeneous (k * d) := fun f hf => by
    rw [mul_comm]; exact hf.pow k
  have n0 : NZ I f0 := r0
  have n1 : NZ (I ⊔ Ideal.span {f0}) f1 := r1
  have n2 : NZ (I ⊔ Ideal.span {f0} ⊔ Ideal.span {f1}) f2 := by
    rw [sup_assoc, ← Ideal.span_insert]; exact r2
  have m2 := nz_mod_pow n1 n2 k
  rw [sup_right_comm] at m2
  have m3 := nz_mod_pow (nz_swap n0 (nz_pow n1 k)) m2 k
  rw [sup_right_comm] at m3
  exact algebraic I hI (k * d) _ _ _ (hs _ h0) (hs _ h1) (hs _ h2) (nz_pow n0 k)
    (nz_pow (nz_mod_pow n0 n1 k) k) (nz_pow m3 k)
