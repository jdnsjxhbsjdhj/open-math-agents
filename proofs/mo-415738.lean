import OMAStatements.S_mo_415738

open OMA.S_mo_415738 Set Topology

namespace OMA.P415738

/-- Laurent polynomials of modulus one on the circle are monomials. -/
lemma pol_monomial (γ : C(Circle, Circle)) (h : IsPol γ) :
    ∃ (c : Circle) (n : ℤ), ∀ z, γ z = c * z ^ n := by
  obtain ⟨s, a, hs⟩ := h
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ∈ s, k.natAbs ≤ N := ⟨s.sup Int.natAbs, fun k hk => Finset.le_sup hk⟩
  let P : Polynomial ℂ := ∑ k ∈ s, Polynomial.C (a k) * Polynomial.X ^ (k + N).toNat
  let Q : Polynomial ℂ := ∑ k ∈ s, Polynomial.C (star (a k)) * Polynomial.X ^ (N - k).toNat
  have hz0 : ∀ z : Circle, (z : ℂ) ≠ 0 := fun z => z.coe_ne_zero
  have hP : ∀ z : Circle, P.eval (z : ℂ) = (z : ℂ) ^ N * γ z := by
    intro z
    rw [hs, Finset.mul_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h1 : (0 : ℤ) ≤ k + N := by have := hN k hk; omega
    rw [Polynomial.eval_C_mul, Polynomial.eval_pow, Polynomial.eval_X, ← zpow_natCast,
      Int.toNat_of_nonneg h1, zpow_add₀ (hz0 z), zpow_natCast]
    ring
  have hQ : ∀ z : Circle, Q.eval (z : ℂ) = (z : ℂ) ^ N * star (γ z : ℂ) := by
    intro z
    rw [hs, star_sum, Finset.mul_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h1 : (0 : ℤ) ≤ N - k := by have := hN k hk; omega
    have h2 : star ((z : ℂ) ^ k) = (z : ℂ) ^ (-k) := by
      rw [star_zpow₀, zpow_neg, ← inv_zpow]
      congr 1
      exact (Circle.coe_inv_eq_conj z).symm
    rw [Polynomial.eval_C_mul, Polynomial.eval_pow, Polynomial.eval_X, ← zpow_natCast,
      Int.toNat_of_nonneg h1, star_mul', h2, sub_eq_add_neg, zpow_add₀ (hz0 z), zpow_natCast]
    ring
  have hinf : (Set.range (fun z : Circle => (z : ℂ))).Infinite := by
    haveI : Infinite Circle := by
      have h1 : Function.Injective (fun x : Icc (0 : ℝ) 1 => Circle.exp x) := by
        intro x y hxy
        exact Subtype.ext (Circle.exp_injOn_Icc (a := 0) (b := 1) (by linarith [Real.pi_gt_three]) x.2 y.2 hxy)
      haveI := (Set.Icc_infinite (zero_lt_one (α := ℝ))).to_subtype
      exact Infinite.of_injective _ h1
    exact Set.infinite_range_of_injective Subtype.val_injective
  have hPQ : P * Q = Polynomial.X ^ (2 * N) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono ?_)
    rintro _ ⟨z, rfl⟩
    show Polynomial.eval (z : ℂ) (P * Q) = Polynomial.eval (z : ℂ) (Polynomial.X ^ (2 * N))
    rw [Polynomial.eval_mul, hP, hQ, Polynomial.eval_pow, Polynomial.eval_X]
    have h1 : (γ z : ℂ) * star (γ z : ℂ) = 1 := by
      have := Circle.coe_inv_eq_conj (γ z)
      rw [show star (γ z : ℂ) = _ from this.symm]
      exact mul_inv_cancel₀ (hz0 _)
    calc (z : ℂ) ^ N * γ z * ((z : ℂ) ^ N * star (γ z : ℂ))
        = (z : ℂ) ^ (2 * N) * ((γ z : ℂ) * star (γ z : ℂ)) := by ring
      _ = _ := by rw [h1, mul_one]
  obtain ⟨i, -, u, hu⟩ := (dvd_prime_pow Polynomial.prime_X (2 * N)).1 ⟨Q, hPQ.symm⟩
  obtain ⟨w, hw, hw'⟩ := Polynomial.isUnit_iff.1 u.isUnit
  have hw0 : w ≠ 0 := hw.ne_zero
  have h3 : ∀ z : Circle, (z : ℂ) ^ N * γ z * w = (z : ℂ) ^ i := by
    intro z
    have := congrArg (Polynomial.eval (z : ℂ)) hu
    rw [← hw', Polynomial.eval_mul, Polynomial.eval_C, hP, Polynomial.eval_pow,
      Polynomial.eval_X] at this
    exact this
  have h4 : (γ 1 : ℂ) * w = 1 := by
    have := h3 1
    simpa using this
  refine ⟨γ 1, (i : ℤ) - N, fun z => ?_⟩
  apply Subtype.ext
  show (γ z : ℂ) = (γ 1 : ℂ) * (z : ℂ) ^ ((i : ℤ) - N)
  rw [zpow_sub₀ (hz0 z), zpow_natCast, zpow_natCast, ← h3 z]
  have hzN : (z : ℂ) ^ N ≠ 0 := pow_ne_zero _ (hz0 z)
  field_simp
  linear_combination (-1 : ℂ) * h4

lemma monomial_pol (γ : C(Circle, Circle)) (c : Circle) (n : ℤ) (h : ∀ z, γ z = c * z ^ n) :
    IsPol γ := by
  refine ⟨{n}, fun _ => c, fun z => ?_⟩
  rw [h, Finset.sum_singleton]
  rfl

/-- Every loop in the circle is a power times the exponential of a real function. -/
lemma rep (γ : C(Circle, Circle)) :
    ∃ p : ℤ × C(Circle, ℝ), ∀ z, γ z = z ^ p.1 * Circle.exp (p.2 z) := by
  let g : C(ℝ, Circle) := γ.comp Circle.exp
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0
    (Circle.exp_surjective (g 0)).choose (Circle.exp_surjective (g 0)).choose_spec
  have hF' : ∀ t, Circle.exp (F t) = γ (Circle.exp t) := fun t => congrFun hF t
  obtain ⟨n, hn⟩ : ∃ n : ℤ, F (0 + 2 * Real.pi) = F 0 + n * (2 * Real.pi) := by
    apply Circle.exp_eq_exp.1
    rw [hF', hF', Circle.periodic_exp]
  have hper : ∀ t, F (t + 2 * Real.pi) = F t + n * (2 * Real.pi) := by
    have := Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun t => F (t + 2 * Real.pi)) (g₂ := fun t => F t + n * (2 * Real.pi))
      (by fun_prop) (by fun_prop) (by
        funext t
        show Circle.exp _ = Circle.exp _
        rw [hF', Circle.periodic_exp, Circle.exp_add, hF', Circle.exp_int_mul_two_pi, mul_one])
      0 hn
    exact fun t => congrFun this t
  have hP : Function.Periodic (fun t => F t - n * t) (2 * Real.pi) := by
    intro t
    show F (t + 2 * Real.pi) - n * (t + 2 * Real.pi) = F t - n * t
    rw [hper]; ring
  let f0 : AddCircle (2 * Real.pi) → ℝ := hP.lift
  have hf0 : Continuous f0 :=
    continuous_quot_lift _ (F.continuous.sub (continuous_const.mul continuous_id))
  let f : C(Circle, ℝ) := ⟨fun z => f0 (AddCircle.homeomorphCircle'.symm z),
    hf0.comp AddCircle.homeomorphCircle'.symm.continuous⟩
  have hf : ∀ t, f (Circle.exp t) = F t - n * t := by
    intro t
    show f0 (AddCircle.homeomorphCircle'.symm (Circle.exp t)) = _
    rw [← AddCircle.homeomorphCircle'_apply_mk, Homeomorph.symm_apply_apply]
    rfl
  refine ⟨(n, f), fun z => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  show _ = Circle.exp t ^ n * Circle.exp (f (Circle.exp t))
  rw [hf, ← Circle.exp_intCast_mul, ← Circle.exp_add, ← hF']
  congr 1
  ring

lemma rep_unique {n m : ℤ} {f g : C(Circle, ℝ)}
    (h : ∀ z, z ^ n * Circle.exp (f z) = z ^ m * Circle.exp (g z)) :
    n = m ∧ ∃ k : ℤ, ∀ z, f z = g z + k * (2 * Real.pi) := by
  have h1 : ∀ t : ℝ, Circle.exp (n * t + f (Circle.exp t)) =
      Circle.exp (m * t + g (Circle.exp t)) := by
    intro t
    rw [Circle.exp_add, Circle.exp_add, Circle.exp_intCast_mul, Circle.exp_intCast_mul]
    exact h _
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (h1 0)
  have h2 : (fun t : ℝ => n * t + f (Circle.exp t)) =
      fun t : ℝ => m * t + g (Circle.exp t) + k * (2 * Real.pi) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 hk
    funext t
    show Circle.exp _ = Circle.exp _
    rw [h1, Circle.exp_add _ (k * (2 * Real.pi)), Circle.exp_int_mul_two_pi, mul_one]
  have h3 := congrFun h2 (2 * Real.pi)
  have h4 := congrFun h2 0
  simp only [Circle.exp_two_pi, Circle.exp_zero, mul_zero, zero_add] at h3 h4
  have h5 : n = m := by
    have h6 : (n : ℝ) * (2 * Real.pi) = m * (2 * Real.pi) := by linarith
    exact_mod_cast mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h6
  refine ⟨h5, k, fun z => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have h7 := congrFun h2 t
  simp only [h5] at h7
  linarith

/-- The straight-line deformation of the logarithm to its value at `1`. -/
noncomputable def W (n : ℤ) (f : C(Circle, ℝ)) (s : ℝ) : C(Circle, Circle) :=
  ⟨fun z => z ^ n * Circle.exp ((1 - s) * f z + s * f 1), by fun_prop⟩

noncomputable def Hc (s : ℝ) (γ : C(Circle, Circle)) : C(Circle, Circle) :=
  W (rep γ).choose.1 (rep γ).choose.2 s

lemma Hc_eq {γ : C(Circle, Circle)} {n : ℤ} {f : C(Circle, ℝ)}
    (h : ∀ z, γ z = z ^ n * Circle.exp (f z)) (s : ℝ) : Hc s γ = W n f s := by
  obtain ⟨h1, k, hk⟩ := rep_unique (fun z => ((rep γ).choose_spec z).symm.trans (h z))
  ext z
  have e1 : Hc s γ z = z ^ (rep γ).choose.1 *
      Circle.exp ((1 - s) * (rep γ).choose.2 z + s * (rep γ).choose.2 1) := rfl
  have e2 : W n f s z = z ^ n * Circle.exp ((1 - s) * f z + s * f 1) := rfl
  rw [e1, e2, h1, hk, hk, show (1 - s) * (f z + k * (2 * Real.pi)) + s * (f 1 + k * (2 * Real.pi)) =
    (1 - s) * f z + s * f 1 + k * (2 * Real.pi) by ring, Circle.exp_add _ (k * (2 * Real.pi)),
    Circle.exp_int_mul_two_pi, mul_one]

lemma Hc_cont : Continuous (fun p : ℝ × C(Circle, Circle) => Hc p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s0, γ0⟩
  obtain ⟨⟨n, f0⟩, h0⟩ := rep γ0
  let S : Set Circle := {w | (w : ℂ) ∈ Complex.slitPlane}
  have hS : IsOpen S := Complex.isOpen_slitPlane.preimage continuous_subtype_val
  let V : Set (ℝ × C(Circle, Circle)) := {p | MapsTo (p.2 / γ0) univ S}
  have hV : IsOpen V := (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hS).preimage
    (continuous_snd.div' continuous_const)
  have hmem : (s0, γ0) ∈ V := by
    intro z _
    show ((γ0 z / γ0 z : Circle) : ℂ) ∈ Complex.slitPlane
    rw [div_self']
    exact Complex.one_mem_slitPlane
  have harg : ∀ p : V, Continuous (fun z : Circle => Complex.arg ((p.1.2 z / γ0 z : Circle) : ℂ)) := by
    intro p
    rw [continuous_iff_continuousAt]
    intro z
    refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (p.2 (mem_univ z))) ?_
    exact (continuous_subtype_val.comp (p.1.2.continuous.div' γ0.continuous)).continuousAt
  let G : V → C(Circle, ℝ) := fun p => ⟨fun z => f0 z + Complex.arg ((p.1.2 z / γ0 z : Circle) : ℂ),
    f0.continuous.add (harg p)⟩
  have hG : ∀ p : V, Hc p.1.1 p.1.2 = W n (G p) p.1.1 := by
    intro p
    apply Hc_eq
    intro z
    show _ = z ^ n * Circle.exp (f0 z + Complex.arg _)
    rw [Circle.exp_add, Circle.exp_arg, ← mul_assoc, ← h0 z, mul_div_cancel]
  have hGc : Continuous (fun q : V × Circle => G q.1 q.2) := by
    show Continuous (fun q : V × Circle => f0 q.2 + Complex.arg ((q.1.1.2 q.2 / γ0 q.2 : Circle) : ℂ))
    refine (f0.continuous.comp continuous_snd).add ?_
    rw [continuous_iff_continuousAt]
    intro q
    refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (q.1.2 (mem_univ q.2))) ?_
    refine (continuous_subtype_val.comp (Continuous.div' ?_ ?_)).continuousAt
    · exact (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).eval continuous_snd
    · exact γ0.continuous.comp continuous_snd
  have hcont : Continuous (fun p : V => W n (G p) p.1.1) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    show Continuous (fun q : V × Circle => q.2 ^ n *
      Circle.exp ((1 - q.1.1.1) * G q.1 q.2 + q.1.1.1 * G q.1 1))
    have c1 : Continuous (fun q : V × Circle => q.1.1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have c2 : Continuous (fun q : V × Circle => G q.1 1) :=
      hGc.comp (continuous_fst.prodMk continuous_const)
    exact (continuous_snd.zpow n).mul (Circle.exp.continuous.comp
      (((continuous_const.sub c1).mul hGc).add (c1.mul c2)))
  have hon : ContinuousOn (fun p : ℝ × C(Circle, Circle) => Hc p.1 p.2) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hcont.congr fun p => (hG p).symm
  exact hon.continuousAt (hV.mem_nhds hmem)

/-- A continuous real function with smooth exponential is smooth. -/
lemma smooth_log (F : ℝ → ℝ) (hF : Continuous F)
    (h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (Circle.exp (F t) : ℂ))) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := by
  rw [contDiff_iff_contDiffAt]
  intro t0
  let u : ℝ → ℂ := fun t => (Circle.exp (F t) : ℂ) * (Circle.exp (-F t0) : ℂ)
  have hu : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u t0 := (h.mul contDiff_const).contDiffAt
  have hu' : ∀ t, u t = Complex.exp ((F t - F t0 : ℝ) * Complex.I) := by
    intro t
    show (Circle.exp (F t) : ℂ) * (Circle.exp (-F t0) : ℂ) = _
    rw [← Circle.coe_mul, ← Circle.exp_add, Circle.coe_exp, sub_eq_add_neg]
  have hu0 : u t0 ∈ Complex.slitPlane := by
    rw [hu', sub_self]
    simp
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (Complex.log (u t)).im + F t0) t0 :=
    (Complex.imCLM.contDiff.contDiffAt.comp t0 (((Complex.contDiffAt_log hu0).restrict_scalars ℝ).comp t0 hu)).add contDiffAt_const
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ t in 𝓝 t0, |F t - F t0| < Real.pi := by
    have := Metric.continuousAt_iff'.1 (hF.continuousAt (x := t0)) Real.pi Real.pi_pos
    exact this
  filter_upwards [h2] with t ht
  rw [abs_lt] at ht
  rw [hu', Complex.log_im, Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2]
  · ring
  · constructor <;> linarith [ht.1, ht.2]

lemma smooth_exp (F : ℝ → ℝ) (h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (Circle.exp (F t) : ℂ)) := by
  simp only [Circle.coe_exp]
  exact ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const).cexp

lemma Hc_smooth (s : ℝ) (γ : C(Circle, Circle)) (h : IsSmooth γ) : IsSmooth (Hc s γ) := by
  obtain ⟨⟨n, f⟩, hf⟩ := rep γ
  have hf : ∀ z, γ z = z ^ n * Circle.exp (f z) := hf
  rw [Hc_eq hf]
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => f (Circle.exp t)) := by
    apply smooth_log _ (by fun_prop)
    have h2 : (fun t : ℝ => (Circle.exp (f (Circle.exp t)) : ℂ)) =
        fun t : ℝ => (Circle.exp (-(n * t)) : ℂ) * (γ (Circle.exp t) : ℂ) := by
      funext t
      rw [← Circle.coe_mul, hf, ← Circle.exp_intCast_mul, ← mul_assoc, ← Circle.exp_add]
      simp
    rw [h2]
    exact (smooth_exp _ (contDiff_const.mul contDiff_id).neg).mul h
  have h3 : (fun t : ℝ => (W n f s (Circle.exp t) : ℂ)) = fun t : ℝ =>
      (Circle.exp (n * t + ((1 - s) * f (Circle.exp t) + s * f 1)) : ℂ) := by
    funext t
    rw [Circle.exp_add, Circle.exp_intCast_mul]
    rfl
  show ContDiff ℝ _ (fun t : ℝ => (W n f s (Circle.exp t) : ℂ))
  rw [h3]
  exact smooth_exp _ ((contDiff_const.mul contDiff_id).add
    ((contDiff_const.mul h1).add contDiff_const))

lemma Hc_zero (γ : C(Circle, Circle)) : Hc 0 γ = γ := by
  obtain ⟨⟨n, f⟩, hf⟩ := rep γ
  rw [Hc_eq hf]
  ext z
  rw [hf]
  show ((z ^ n * Circle.exp _ : Circle) : ℂ) = _
  congr 3
  ring

lemma Hc_one (γ : C(Circle, Circle)) : ∃ (c : Circle) (n : ℤ), ∀ z, Hc 1 γ z = c * z ^ n := by
  obtain ⟨⟨n, f⟩, hf⟩ := rep γ
  refine ⟨Circle.exp (f 1), n, fun z => ?_⟩
  rw [Hc_eq hf]
  show z ^ n * Circle.exp ((1 - 1) * f z + 1 * f 1) = _
  rw [sub_self, zero_mul, zero_add, one_mul, mul_comm]

lemma Hc_fix (s : ℝ) (γ : C(Circle, Circle)) (c : Circle) (n : ℤ) (h : ∀ z, γ z = c * z ^ n) :
    Hc s γ = γ := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective c
  rw [Hc_eq (n := n) (f := ContinuousMap.const _ θ) (fun z => by rw [h, mul_comm]; rfl)]
  ext z
  rw [h]
  show ((z ^ n * Circle.exp ((1 - s) * θ + s * θ) : Circle) : ℂ) = _
  rw [show (1 - s) * θ + s * θ = θ by ring, mul_comm]

lemma mem_pol {r : ℕ} (γ : C(Circle, Fin r → Circle)) : γ ∈ polLoops r ↔
      ∃ (c : Fin r → Circle) (n : Fin r → ℤ), ∀ z j, γ z j = c j * z ^ n j := by
  constructor
  · intro h
    choose c n hcn using fun j => pol_monomial _ (h j)
    exact ⟨c, n, fun z j => hcn j z⟩
  · rintro ⟨c, n, h⟩ j
    exact monomial_pol _ (c j) (n j) fun z => h z j

lemma coord_cont {r : ℕ} (j : Fin r) : Continuous (coord (r := r) j) :=
  ContinuousMap.continuous_postcomp (⟨fun x => x j, continuous_apply j⟩ : C(Fin r → Circle, Circle))

/-- The deformation for the torus. -/
noncomputable def Ht (r : ℕ) :
    C(unitInterval × C(Circle, Fin r → Circle), C(Circle, Fin r → Circle)) :=
  ⟨fun p => ⟨fun z j => Hc p.1 (coord j p.2) z, continuous_pi fun j => (Hc _ _).continuous⟩, by
    refine ContinuousMap.continuous_of_continuous_uncurry _ (continuous_pi fun j => ?_)
    have h1 : Continuous (fun q : (unitInterval × C(Circle, Fin r → Circle)) × Circle =>
        Hc q.1.1 (coord j q.1.2)) :=
      Hc_cont.comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        ((coord_cont j).comp (continuous_snd.comp continuous_fst)))
    exact h1.eval continuous_snd⟩

lemma coord_Ht {r : ℕ} (j : Fin r) (p) : coord j (Ht r p) = Hc p.1 (coord j p.2) := rfl

lemma ext_coord {r : ℕ} {γ δ : C(Circle, Fin r → Circle)} (h : ∀ j, coord j γ = coord j δ) :
    γ = δ := by
  apply ContinuousMap.ext
  intro z
  funext j
  exact DFunLike.congr_fun (h j) z

lemma Ht_zero {r : ℕ} (γ) : Ht r (0, γ) = γ :=
  ext_coord fun j => by rw [coord_Ht]; exact Hc_zero _

lemma Ht_one {r : ℕ} (γ) : Ht r (1, γ) ∈ polLoops r := by
  intro j
  rw [coord_Ht]
  obtain ⟨c, n, h⟩ := Hc_one (coord j γ)
  exact monomial_pol _ c n h

lemma Ht_fix {r : ℕ} (t) (γ) (h : γ ∈ polLoops r) : Ht r (t, γ) = γ :=
  ext_coord fun j => by
    rw [coord_Ht]
    obtain ⟨c, n, h⟩ := pol_monomial _ (h j)
    exact Hc_fix _ _ c n h

lemma Ht_smooth {r : ℕ} (t) (γ) (h : γ ∈ smoothLoops r) : Ht r (t, γ) ∈ smoothLoops r := by
  intro j
  rw [coord_Ht]
  exact Hc_smooth _ _ (h j)

lemma pol_smooth {r : ℕ} : polLoops r ⊆ smoothLoops r := by
  intro γ h j
  obtain ⟨c, n, h⟩ := pol_monomial _ (h j)
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective c
  have h1 : (fun t : ℝ => (coord j γ (Circle.exp t) : ℂ)) =
      fun t : ℝ => (Circle.exp (θ + n * t) : ℂ) := by
    funext t
    rw [h, Circle.exp_add, Circle.exp_intCast_mul]
  show ContDiff ℝ _ (fun t : ℝ => (coord j γ (Circle.exp t) : ℂ))
  rw [h1]
  exact smooth_exp _ (contDiff_const.add (contDiff_const.mul contDiff_id))

/-- The torus case. -/
noncomputable def torusHE (r : ℕ) : ContinuousMap.HomotopyEquiv (polLoops r) (smoothLoops r) where
  toFun := ⟨fun γ => ⟨γ.1, pol_smooth γ.2⟩, by fun_prop⟩
  invFun := ⟨fun γ => ⟨Ht r (1, γ.1), Ht_one _⟩, by fun_prop⟩
  left_inv := by
    have : (⟨fun γ => ⟨Ht r (1, γ.1), Ht_one _⟩, by fun_prop⟩ : C(smoothLoops r, polLoops r)).comp
        ⟨fun γ => ⟨γ.1, pol_smooth γ.2⟩, by fun_prop⟩ = ContinuousMap.id (polLoops r) := by
      apply ContinuousMap.ext
      intro γ
      exact Subtype.ext (Ht_fix 1 γ.1 γ.2)
    rw [this]
  right_inv := by
    refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => ⟨Ht r (p.1, p.2.1), Ht_smooth _ _ p.2.2⟩,
      by fun_prop⟩, ?_, ?_⟩⟩
    · intro γ
      exact Subtype.ext (Ht_zero γ.1)
    · intro γ
      rfl

/-- Loops in a product, with a condition on each factor. -/
noncomputable def prodHomeo {r : ℕ} {K : Type} [TopologicalSpace K] (P : Set C(Circle, Fin r → Circle))
    (A : Set C(Circle, K)) : prodLoops P A ≃ₜ P × A where
  toFun γ := (⟨ContinuousMap.fst.comp γ.1, γ.2.1⟩, ⟨ContinuousMap.snd.comp γ.1, γ.2.2⟩)
  invFun p := ⟨p.1.1.prodMk p.2.1, p.1.2, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact (ContinuousMap.continuous_postcomp _).comp continuous_subtype_val
    · exact (ContinuousMap.continuous_postcomp _).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).eval continuous_snd
    · exact (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).eval continuous_snd

end OMA.P415738

open OMA.P415738 in
theorem OMA.solution : type_of% @OMA.S_mo_415738.main := by
  intro r
  refine ⟨mem_pol, ⟨Ht r, Ht_zero, Ht_one, Ht_fix, Ht_smooth⟩, ?_⟩
  rintro K _ A B ⟨e, he⟩
  refine ⟨((prodHomeo (polLoops r) A).toHomotopyEquiv.trans ((torusHE r).prodCongr e)).trans
    (prodHomeo (smoothLoops r) B).symm.toHomotopyEquiv, ?_⟩
  intro γ
  apply ContinuousMap.ext
  intro z
  refine Prod.ext rfl ?_
  exact DFunLike.congr_fun (he ⟨ContinuousMap.snd.comp γ.1, γ.2.2⟩) z
