import OMAStatements.S_mo_293223

namespace OMA.P_mo_293223

open OMA.S_mo_293223 Complex

section form

variable {V : Type} [AddCommGroup V] [Module ℂ V] (H : HermitianForm V)

lemma add_right (u v w : V) : H.toFun u (v + w) = H.toFun u v + H.toFun u w := by
  rw [← H.conj_symm, H.add_left, map_add, H.conj_symm, H.conj_symm]

lemma smul_right (c : ℂ) (v w : V) : H.toFun v (c • w) = starRingEnd ℂ c * H.toFun v w := by
  rw [← H.conj_symm, H.smul_left, map_mul, H.conj_symm]

lemma self_im (v : V) : (H.toFun v v).im = 0 := Complex.conj_eq_iff_im.1 (H.conj_symm v v)

lemma re_symm (v w : V) : (H.toFun v w).re = (H.toFun w v).re := by
  rw [← H.conj_symm w v, Complex.conj_re]

lemma im_symm (v w : V) : (H.toFun v w).im = -(H.toFun w v).im := by
  rw [← H.conj_symm w v, Complex.conj_im]

/-- The real quadratic form. -/
lemma q_add (v w : V) : (H.toFun (v + w) (v + w)).re = (H.toFun v v).re + 2 * (H.toFun v w).re + (H.toFun w w).re := by
  rw [H.add_left, add_right, add_right, Complex.add_re, Complex.add_re, Complex.add_re, re_symm H w v]
  ring

lemma q_smul (c : ℂ) (w : V) : (H.toFun (c • w) (c • w)).re = Complex.normSq c * (H.toFun w w).re := by
  rw [H.smul_left, smul_right, ← mul_assoc, Complex.mul_conj, Complex.re_ofReal_mul]

/-- The kernel of the form. -/
def ker : Submodule ℂ V where
  carrier := {v | ∀ w, H.toFun v w = 0}
  add_mem' := by
    intro a b ha hb w
    rw [H.add_left, ha w, hb w, add_zero]
  zero_mem' := by
    intro w
    have := H.smul_left 0 0 w
    rwa [zero_smul, zero_mul] at this
  smul_mem' := by
    intro c x hx w
    rw [H.smul_left, hx w, mul_zero]

/-- An isotropic vector of a semidefinite form is in the kernel. -/
lemma mem_ker_of_isotropic (hp : ∀ v, 0 ≤ (H.toFun v v).re) {v : V} (hv : (H.toFun v v).re = 0) : v ∈ ker H := by
  have hre : ∀ w, (H.toFun v w).re = 0 := by
    intro w
    by_contra hne
    set a := (H.toFun v w).re with ha
    set d := (H.toFun w w).re with hd
    have key : ∀ t : ℝ, 0 ≤ 2 * t * a + d := by
      intro t
      have h := hp (((t : ℂ) • v) + w)
      rw [q_add, q_smul, hv, mul_zero, H.smul_left, Complex.re_ofReal_mul, zero_add] at h
      linarith
    have h := key (-(d + 1) / (2 * a))
    have e : 2 * (-(d + 1) / (2 * a)) * a = -(d + 1) := by field_simp
    rw [e] at h
    linarith
  intro w
  refine Complex.ext (hre w) ?_
  have h := hre (Complex.I • w)
  rw [smul_right, Complex.conj_I] at h
  simpa using h

end form

section lattice

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type} [Finite ι] (b : Module.Basis ι ℝ V) (H : HermitianForm V)

lemma re_smul_left (r : ℝ) (v w : V) : H.toFun (r • v) w = r * H.toFun v w := by
  rw [← H.smul_left]; rfl

/-- The imaginary part as a real linear map in the first variable. -/
def imL (w : V) : V →ₗ[ℝ] ℝ where
  toFun v := (H.toFun v w).im
  map_add' u v := by rw [H.add_left, Complex.add_im]
  map_smul' r v := by rw [re_smul_left, Complex.im_ofReal_mul]; rfl

/-- The imaginary part as a real linear map in the second variable. -/
def imR (v : V) : V →ₗ[ℝ] ℝ where
  toFun w := (H.toFun v w).im
  map_add' u w := by rw [add_right, Complex.add_im]
  map_smul' r w := by
    have : H.toFun v (r • w) = r * H.toFun v w := by
      have h := smul_right H (r : ℂ) v w
      rw [Complex.conj_ofReal] at h
      exact h
    rw [this, Complex.im_ofReal_mul]; rfl

lemma mem_ker_iff (v : V) : v ∈ ker H ↔ ∀ j, (H.toFun v (b j)).im = 0 := by
  constructor
  · intro h j; rw [h (b j)]; rfl
  · intro h
    have h0 : imR H v = 0 := b.ext h
    have him : ∀ w, (H.toFun v w).im = 0 := fun w => LinearMap.congr_fun h0 w
    intro w
    refine Complex.ext ?_ (him w)
    have h1 := him (Complex.I • w)
    rw [smul_right, Complex.conj_I] at h1
    simpa using h1

/-- The kernel of a form which is integral on the lattice is spanned by lattice vectors. -/
lemma ker_span (hint : ∀ i j, ∃ n : ℤ, (H.toFun (b i) (b j)).im = n) (v : V) (hv : v ∈ ker H) :
    v ∈ Submodule.span ℝ {l : V | l ∈ Submodule.span ℤ (Set.range b) ∧ l ∈ ker H} := by
  classical
  haveI := Fintype.ofFinite ι
  choose n hn using hint
  let e := Module.Basis.ofVectorSpace ℚ ℝ
  -- the rational coordinate vectors
  let c : Module.Basis.ofVectorSpaceIndex ℚ ℝ → ι → ℚ := fun k i => e.repr (b.repr v i) k
  have hrel : ∀ j, ∑ i, b.repr v i * (n i j : ℝ) = 0 := by
    intro j
    have h1 := (mem_ker_iff b H v).1 hv j
    have h2 : (H.toFun v (b j)).im = imL H (b j) v := rfl
    rw [h2, ← b.sum_repr v, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    exact (hn i j).symm
  have hc : ∀ k j, ∑ i, c k i * (n i j : ℚ) = 0 := by
    intro k j
    have h1 : e.repr (∑ i, b.repr v i * (n i j : ℝ)) k = 0 := by rw [hrel j, map_zero]; rfl
    rw [map_sum, Finsupp.finset_sum_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : b.repr v i * (n i j : ℝ) = (n i j : ℚ) • b.repr v i := by
      rw [Rat.smul_def]; push_cast; ring
    rw [h2, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  -- a vector with rational coordinates in the kernel is a real multiple of a lattice vector in the kernel
  have hrat : ∀ k, (∑ i, ((c k i : ℚ) : ℝ) • b i) ∈
      Submodule.span ℝ {l : V | l ∈ Submodule.span ℤ (Set.range b) ∧ l ∈ ker H} := by
    intro k
    let D : ℕ := ∏ i, (c k i).den
    have hD : (D : ℝ) ≠ 0 := by
      have : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (c k i).den_nz
      exact_mod_cast this
    have hz : ∀ i, ∃ z : ℤ, (z : ℝ) = D * ((c k i : ℚ) : ℝ) := by
      intro i
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun i => (c k i).den) (Finset.mem_univ i)
      refine ⟨(c k i).num * d, ?_⟩
      have h1 : (D : ℚ) = (c k i).den * d := by
        have : D = (c k i).den * d := hd
        rw [this]; push_cast; ring
      have h2 : (((c k i).num * d : ℤ) : ℚ) = D * c k i := by
        rw [h1]
        have h3 := Rat.mul_den_eq_num (c k i)
        push_cast
        rw [← h3]; ring
      exact_mod_cast h2
    choose z hz using hz
    let l : V := ∑ i, z i • b i
    have hl : l = (D : ℝ) • ∑ i, ((c k i : ℚ) : ℝ) • b i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← hz i, Int.cast_smul_eq_zsmul]
    have hlL : l ∈ Submodule.span ℤ (Set.range b) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hlk : l ∈ ker H := by
      rw [mem_ker_iff b]
      intro j
      have h1 : (H.toFun l (b j)).im = imL H (b j) l := rfl
      rw [h1, hl, map_smul, map_sum]
      have h2 : ∑ i, imL H (b j) (((c k i : ℚ) : ℝ) • b i) = ((∑ i, c k i * (n i j : ℚ) : ℚ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul]
        congr 1
        exact hn i j
      rw [h2, hc k j]
      simp
    have : (∑ i, ((c k i : ℚ) : ℝ) • b i) = (D : ℝ)⁻¹ • l := by
      rw [hl, smul_smul, inv_mul_cancel₀ hD, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hlL, hlk⟩)
  -- v is a finite real combination of these vectors
  let S : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℝ) := Finset.univ.biUnion fun i => (e.repr (b.repr v i)).support
  have hx : ∀ i, b.repr v i = ∑ k ∈ S, ((c k i : ℚ) : ℝ) * e k := by
    intro i
    conv_lhs => rw [← e.linearCombination_repr (b.repr v i)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (s := S)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Rat.smul_def]
    · exact Finset.subset_biUnion_of_mem (fun i => (e.repr (b.repr v i)).support) (Finset.mem_univ i)
    · intro k _; rw [zero_smul]
  have hv' : v = ∑ k ∈ S, e k • ∑ i, ((c k i : ℚ) : ℝ) • b i := by
    conv_lhs => rw [← b.sum_repr v]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx i, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_comm]
  rw [hv']
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hrat k)

end lattice

section theta

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {ι : Type} [Finite ι] (b : Module.Basis ι ℝ V) (H : HermitianForm V)

lemma cont_q : Continuous fun v : V => (H.toFun v v).re := by
  haveI : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun v w => (H.toFun v w).re)
    (fun u v w => by rw [H.add_left, Complex.add_re])
    (fun r v w => by rw [re_smul_left, Complex.re_ofReal_mul]; rfl)
    (fun u v w => by rw [add_right, Complex.add_re])
    (fun r v w => by
      have h := smul_right H (r : ℂ) v w
      rw [Complex.conj_ofReal] at h
      have h' : H.toFun v (r • w) = r * H.toFun v w := h
      rw [h', Complex.re_ofReal_mul]; rfl)
  let B' : V →ₗ[ℝ] V →L[ℝ] ℝ := (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ)).toLinearMap ∘ₗ B
  have hB : Continuous B' := B'.continuous_of_finiteDimensional
  exact hB.clm_apply continuous_id

/-- The norm of a theta function is bounded by a Gaussian. -/
lemma theta_bound {chi f : V → ℂ} (hf : IsTheta (Submodule.span ℤ (Set.range b)) H chi f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖f v‖ ≤ C * Real.exp (Real.pi / 2 * (H.toFun v v).re) := by
  haveI := Fintype.ofFinite ι
  haveI : ProperSpace V := FiniteDimensional.proper ℂ V
  let g : V → ℝ := fun v => ‖f v‖ * Real.exp (-(Real.pi / 2 * (H.toFun v v).re))
  have hg : Continuous g :=
    hf.holomorphic.continuous.norm.mul (Real.continuous_exp.comp ((continuous_const.mul (cont_q H)).neg))
  have hper : ∀ l ∈ Submodule.span ℤ (Set.range b), ∀ v, g (v + l) = g v := by
    intro l hl v
    show ‖f (v + l)‖ * Real.exp _ = ‖f v‖ * Real.exp _
    rw [hf.quasi_periodic l hl v, norm_mul, norm_mul, hf.unitary l hl, one_mul, Complex.norm_exp, q_add]
    have e : (Real.pi * H.toFun v l + Real.pi * H.toFun l l / 2 : ℂ).re =
        Real.pi * (H.toFun v l).re + Real.pi * (H.toFun l l).re / 2 := by
      rw [Complex.add_re, Complex.re_ofReal_mul]
      congr 1
      rw [show (Real.pi * H.toFun l l / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * H.toFun l l by push_cast; ring,
        Complex.re_ofReal_mul]
      ring
    rw [e, mul_comm (Real.exp _) ‖f v‖, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hK : IsCompact (closure (ZSpan.fundamentalDomain b)) := (ZSpan.fundamentalDomain_isBounded b).isCompact_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun v => ?_⟩
  have h1 : g v = g (ZSpan.fract b v) := by
    have h2 := hper (ZSpan.floor b v : V) (ZSpan.floor b v).2 (ZSpan.fract b v)
    rw [← h2]
    congr 1
    rw [ZSpan.fract_apply]
    abel
  have h3 : g v ≤ max C 0 := by
    rw [h1]
    exact (le_abs_self _).trans ((hC _ (subset_closure (ZSpan.fract_mem_fundamentalDomain b v))).trans (le_max_left _ _))
  have h4 : ‖f v‖ = g v * Real.exp (Real.pi / 2 * (H.toFun v v).re) := by
    show _ = ‖f v‖ * Real.exp _ * Real.exp _
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [h4]
  exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-- The form of a nonzero theta function is positive semidefinite. -/
lemma semidefinite {chi f : V → ℂ} (hf : IsTheta (Submodule.span ℤ (Set.range b)) H chi f) (hne : ∃ v, f v ≠ 0) (w : V) :
    0 ≤ (H.toFun w w).re := by
  by_contra hw
  rw [not_le] at hw
  obtain ⟨v, hv⟩ := hne
  obtain ⟨C, hC0, hC⟩ := theta_bound b H hf
  set d := -(H.toFun w w).re with hd
  have hd0 : 0 < d := by linarith
  set a := (H.toFun v v).re
  set m := ‖H.toFun v w‖
  have hm : 0 ≤ m := norm_nonneg _
  have hquad : ∀ z : ℂ, (H.toFun (v + z • w) (v + z • w)).re ≤ a + 2 * ‖z‖ * m - ‖z‖ ^ 2 * d := by
    intro z
    rw [q_add, q_smul, smul_right H z v w, Complex.normSq_eq_norm_sq]
    have h1 : (starRingEnd ℂ z * H.toFun v w).re ≤ ‖z‖ * m := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
    have h2 : (H.toFun w w).re = -d := by rw [hd]; ring
    rw [h2]
    linarith
  let F : ℂ → ℂ := fun z => f (v + z • w)
  have hF : Differentiable ℂ F := by
    have h : Differentiable ℂ fun z : ℂ => v + z • w := by fun_prop
    exact hf.holomorphic.comp h
  have hbd : ∀ z : ℂ, (H.toFun (v + z • w) (v + z • w)).re ≤ a + m ^ 2 / d := by
    intro z
    refine (hquad z).trans ?_
    have : 0 ≤ (‖z‖ * d - m) ^ 2 / d := by positivity
    have e : (‖z‖ * d - m) ^ 2 / d = ‖z‖ ^ 2 * d - 2 * ‖z‖ * m + m ^ 2 / d := by field_simp; ring
    linarith
  have hb : Bornology.IsBounded (Set.range F) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C * Real.exp (Real.pi / 2 * (a + m ^ 2 / d)), ?_⟩
    rintro _ ⟨z, rfl⟩
    refine (hC _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0)
    exact mul_le_mul_of_nonneg_left (hbd z) (by positivity)
  have hconst : ∀ z, F z = f v := by
    intro z
    have h := hF.apply_eq_apply_of_bounded hb z 0
    rw [h]
    show f (v + (0 : ℂ) • w) = f v
    rw [zero_smul, add_zero]
  have hle : ∀ t : ℝ, 0 ≤ t → ‖f v‖ ≤ C * Real.exp (Real.pi / 2 * (a + 2 * t * m - t ^ 2 * d)) := by
    intro t ht
    rw [← hconst (t : ℂ)]
    refine (hC _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0)
    have h := hquad ((t : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at h
    exact mul_le_mul_of_nonneg_left h (by positivity)
  -- choose t with exponent at most -s for each s
  have hfin : ∀ s : ℝ, 0 ≤ s → ‖f v‖ ≤ C * Real.exp (-s) := by
    intro s hs
    let t : ℝ := (2 * m + |a| + s + 1) / d + 1
    have ht1 : 1 ≤ t := by
      have : 0 ≤ (2 * m + |a| + s + 1) / d := by positivity
      show 1 ≤ (2 * m + |a| + s + 1) / d + 1
      linarith
    have htd : 2 * m + |a| + s + 1 ≤ t * d := by
      show _ ≤ ((2 * m + |a| + s + 1) / d + 1) * d
      rw [add_mul, div_mul_cancel₀ _ hd0.ne']
      linarith
    refine (hle t (by linarith)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0)
    have h1 : a + 2 * t * m - t ^ 2 * d ≤ -s := by
      have h2 : t * (2 * m + |a| + s + 1) ≤ t * (t * d) := mul_le_mul_of_nonneg_left htd (by linarith)
      have h3 : |a| + s + 1 ≤ t * (|a| + s + 1) := le_mul_of_one_le_left (by positivity) ht1
      have h4 := le_abs_self a
      nlinarith
    have hpi := Real.pi_gt_three
    nlinarith
  have hzero : ‖f v‖ ≤ 0 := by
    have ht : Filter.Tendsto (fun s : ℝ => C * Real.exp (-s)) Filter.atTop (nhds (C * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
    rw [mul_zero] at ht
    exact ge_of_tendsto ht ((Filter.eventually_ge_atTop 0).mono hfin)
  exact hv (norm_le_zero_iff.1 hzero)

end theta

end OMA.P_mo_293223

open OMA.S_mo_293223 OMA.P_mo_293223 in
theorem OMA.solution : type_of% @OMA.S_mo_293223.main := by
  intro V _ _ _ ι _ b hsimple H hint chi f hf hne hz v hv
  refine ⟨?_, self_im H v⟩
  have hp := semidefinite b H hf hne
  refine lt_of_le_of_ne (hp v) fun h0 => ?_
  have hker := mem_ker_of_isotropic H hp h0.symm
  have hW := hsimple (ker H) fun w hw => ker_span b H
    (fun i j => hint _ (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨j, rfl⟩)) w hw
  rcases hW with hW | hW
  · rw [hW] at hker
    exact hv ((Submodule.mem_bot ℂ).1 hker)
  · obtain ⟨C, hC0, hC⟩ := theta_bound b H hf
    have hb : Bornology.IsBounded (Set.range f) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨C, ?_⟩
      rintro _ ⟨x, rfl⟩
      have h1 : x ∈ ker H := by rw [hW]; trivial
      have h2 := hC x
      rw [show H.toFun x x = 0 from h1 x] at h2
      simpa using h2
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy⟩ := hz
    exact hx ((hf.holomorphic.apply_eq_apply_of_bounded hb x y).trans hy)
