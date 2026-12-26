import OMAStatements.S_mo_299383

open OMA.S_mo_299383

section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The inverse of the absolute value. -/
lemma exists_R (F : A) (hF : IsSelfAdjoint F) (c : ℝ) (hc : 0 < c)
    (hg : algebraMap ℝ A c ≤ F * F) :
    ∃ R : A, IsSelfAdjoint R ∧ R * R * (F * F) = 1 ∧ IsUnit (R + 1) ∧
      (∀ a : A, Commute a (F * F) → Commute a R) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (1 + algebraMap ℝ A t * (R - 1)) := by
  have hP : IsSelfAdjoint (F * F) := by
    rw [IsSelfAdjoint, star_mul, hF.star_eq]
  have hs : ∀ x ∈ spectrum ℝ (F * F), c ≤ x := (algebraMap_le_iff_le_spectrum hP).1 hg
  have hpos : ∀ x ∈ spectrum ℝ (F * F), 0 < √x := fun x hx =>
    Real.sqrt_pos.2 (hc.trans_le (hs x hx))
  have hcont : ContinuousOn (fun x : ℝ => (√x)⁻¹) (spectrum ℝ (F * F)) :=
    Real.continuous_sqrt.continuousOn.inv₀ fun x hx => (hpos x hx).ne'
  have hid : cfc (fun x : ℝ => x) (F * F) = F * F := cfc_id' ℝ (F * F)
  refine ⟨cfc (fun x : ℝ => (√x)⁻¹) (F * F), cfc_predicate _ _, ?_, ?_, ?_, ?_⟩
  · have hc2 : ContinuousOn (fun x : ℝ => (√x)⁻¹ * (√x)⁻¹) (spectrum ℝ (F * F)) := hcont.mul hcont
    rw [← cfc_mul _ _ _ hcont hcont]
    have h0 : cfc (fun x : ℝ => (√x)⁻¹ * (√x)⁻¹) (F * F) * (F * F)
        = cfc (fun x : ℝ => (√x)⁻¹ * (√x)⁻¹ * x) (F * F) := by
      rw [cfc_mul (fun x : ℝ => (√x)⁻¹ * (√x)⁻¹) (fun x => x) _ hc2 continuousOn_id, hid]
    rw [h0, cfc_congr (g := fun _ => (1 : ℝ)), cfc_const_one ℝ (F * F)]
    intro x hx
    have h1 := hpos x hx
    have h2 : √x * √x = x := Real.mul_self_sqrt (hc.trans_le (hs x hx)).le
    simp only
    nth_rw 3 [← h2]
    field_simp
  · rw [← cfc_const_one ℝ (F * F), ← cfc_add _ _ _ hcont continuousOn_const]
    have hc2 : ContinuousOn (fun x : ℝ => (√x)⁻¹ + 1) (spectrum ℝ (F * F)) :=
      hcont.add continuousOn_const
    rw [isUnit_cfc_iff _ _ hc2]
    intro x hx
    have := inv_pos.2 (hpos x hx)
    positivity
  · intro a ha
    exact (ha.symm.cfc_real _).symm
  · intro t ht
    have hc3 : ContinuousOn (fun x : ℝ => t * (√x)⁻¹) (spectrum ℝ (F * F)) :=
      continuousOn_const.mul hcont
    have hc4 : ContinuousOn (fun x : ℝ => (1 - t) + t * (√x)⁻¹) (spectrum ℝ (F * F)) :=
      continuousOn_const.add hc3
    have : 1 + algebraMap ℝ A t * (cfc (fun x : ℝ => (√x)⁻¹) (F * F) - 1)
        = cfc (fun x : ℝ => (1 - t) + t * (√x)⁻¹) (F * F) := by
      rw [cfc_const_add _ _ _ hc3, cfc_const_mul _ _ _ hcont,
        Algebra.smul_def, map_sub, map_one]
      noncomm_ring
    rw [this, isUnit_cfc_iff _ _ hc4]
    intro x hx
    have h1 := inv_pos.2 (hpos x hx)
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; norm_num
    · have := ht.2
      have : 0 < t * (√x)⁻¹ := mul_pos h h1
      apply ne_of_gt
      linarith

lemma path_exists (J : Ideal A) [J.IsTwoSided] (F : A) (hF : IsSelfAdjoint F)
    (hFJ : F * F - 1 ∈ J) (c : ℝ) (hc : 0 < c) (hg : algebraMap ℝ A c ≤ F * F) :
    ∃ Φ : ℝ → A, Continuous Φ ∧ Φ 0 = F ∧ Φ 1 * Φ 1 = 1 ∧
      (∀ t, IsSelfAdjoint (Φ t) ∧ Φ t * Φ t - 1 ∈ J ∧ Φ t - F ∈ J) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (Φ t)) ∧
      (∀ a : A, Commute a F → ∀ t, Commute a (Φ t)) ∧
      ∀ a : A, a * F = -(F * a) → ∀ t, a * Φ t = -(Φ t * a) := by
  obtain ⟨R, hRs, hR, hR1, hRc, hRu⟩ := exists_R F hF c hc hg
  have hFR : Commute F R := hRc F (by simp [Commute, SemiconjBy, mul_assoc])
  have hRJ : R - 1 ∈ J := by
    obtain ⟨u, hu⟩ := hR1
    have h1 : R - 1 = ↑u⁻¹ * (R * R * (1 - F * F)) := by
      rw [mul_sub, hR, mul_one, show R * R - 1 = (R + 1) * (R - 1) by noncomm_ring, ← hu,
        ← mul_assoc, Units.inv_mul, one_mul]
    rw [h1]
    refine J.mul_mem_left _ (J.mul_mem_left _ ?_)
    rw [← neg_sub]
    exact J.neg_mem hFJ
  have hK : ∀ t : ℝ, IsSelfAdjoint (1 + algebraMap ℝ A t * (R - 1)) := by
    intro t
    rw [← Algebra.smul_def]
    exact (IsSelfAdjoint.one A).add ((IsSelfAdjoint.all t).smul (hRs.sub (IsSelfAdjoint.one A)))
  have hKc : ∀ a : A, Commute a R → ∀ t : ℝ, Commute a (1 + algebraMap ℝ A t * (R - 1)) := by
    intro a ha t
    exact (Commute.one_right a).add_right
      (Commute.mul_right (Algebra.commutes t a).symm (ha.sub_right (Commute.one_right a)))
  have hdiff : ∀ t : ℝ, F * (1 + algebraMap ℝ A t * (R - 1)) - F ∈ J := by
    intro t
    rw [show F * (1 + algebraMap ℝ A t * (R - 1)) - F = F * (algebraMap ℝ A t * (R - 1)) by
      noncomm_ring]
    exact J.mul_mem_left _ (J.mul_mem_left _ hRJ)
  refine ⟨fun t => F * (1 + algebraMap ℝ A t * (R - 1)), ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · have : Continuous (algebraMap ℝ A) := continuous_algebraMap ℝ A
    fun_prop
  · have : F * R * (F * R) = 1 := by
      rw [← hR, mul_assoc, ← mul_assoc R F R, ← hFR.eq, mul_assoc F R R, ← mul_assoc F F]
      exact ((hRc _ (Commute.refl _)).mul_right (hRc _ (Commute.refl _))).eq
    simpa using this
  · intro t
    refine ⟨?_, ?_, hdiff t⟩
    · rw [IsSelfAdjoint, star_mul, hF.star_eq, (hK t).star_eq]
      exact (hKc F hFR t).eq.symm
    · set G := F * (1 + algebraMap ℝ A t * (R - 1)) with hG
      rw [show G * G - 1 = (G - F) * G + F * (G - F) + (F * F - 1) by noncomm_ring]
      exact J.add_mem (J.add_mem (J.mul_mem_right _ (hdiff t)) (J.mul_mem_left _ (hdiff t))) hFJ
  · intro t ht
    refine IsUnit.mul ?_ (hRu t ht)
    have hc1 : R * R * (F * F) = F * F * (R * R) :=
      ((hRc _ (Commute.refl _)).mul_right (hRc _ (Commute.refl _))).eq.symm
    have e1 : F * (F * (R * R)) = 1 := by rw [← mul_assoc, ← hc1, hR]
    have e2 : R * R * F * F = 1 := by rw [mul_assoc, hR]
    have e3 : R * R * F = F * (R * R) := left_inv_eq_right_inv e2 e1
    exact ⟨⟨F, F * (R * R), e1, by rw [← e3, e2]⟩, rfl⟩
  · intro a ha t
    exact ha.mul_right (hKc a (hRc a (ha.mul_right ha)) t)
  · intro a ha t
    have h2 : Commute a (F * F) := by
      rw [Commute, SemiconjBy, ← mul_assoc, ha, neg_mul, mul_assoc, ha, mul_neg, neg_neg, mul_assoc]
    have h3 := (hKc a (hRc a h2) t).eq
    show a * (F * _) = -(F * _ * a)
    rw [← mul_assoc, ha, neg_mul, mul_assoc, h3, mul_assoc]
end

section
variable {A : Type} [CStarAlgebra A]

lemma pow_sub_mem (J : Ideal A) [J.IsTwoSided] {x y : A} (h : x - y ∈ J) (n : ℕ) :
    x ^ n - y ^ n ∈ J := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x ^ (n + 1) - y ^ (n + 1) = (x ^ n - y ^ n) * x + y ^ n * (x - y) by
      rw [pow_succ, pow_succ]; noncomm_ring]
    exact J.add_mem (J.mul_mem_right _ ih) (J.mul_mem_left _ h)

lemma csmul_mem (J : Ideal A) (z : ℂ) {x : A} (h : x ∈ J) : z • x ∈ J := by
  rw [Algebra.smul_def]
  exact J.mul_mem_left _ h

lemma exp_sub_mem (J : Ideal A) [J.IsTwoSided] (hJ : IsClosed (J : Set A)) {x y : A}
    (h : x - y ∈ J) : NormedSpace.exp x - NormedSpace.exp y ∈ J := by
  have hx := (NormedSpace.expSeries_summable' (𝕂 := ℂ) x).hasSum
  have hy := (NormedSpace.expSeries_summable' (𝕂 := ℂ) y).hasSum
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine hJ.mem_of_tendsto (hx.sub hy) (Filter.Eventually.of_forall fun s => ?_)
  refine J.sum_mem fun n _ => ?_
  rw [← smul_sub]
  exact csmul_mem J _ (pow_sub_mem J h n)

lemma odd_symm (S : A) (hS : IsSelfAdjoint S) (h1 : S * S = 1) : oddIndexUnitary S = 1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · exact Subsingleton.elim _ _
  have hn : IsStarNormal (Complex.I • (Real.pi • S)) := by
    constructor
    simp only [Commute, SemiconjBy, star_smul, hS.star_eq, smul_mul_smul_comm, smul_mul_assoc,
      mul_smul_comm]
    simp only [← Complex.coe_smul, smul_smul]
    congr 1
    simp
  have hsq : (Complex.I • (Real.pi • S)) ^ 2 = algebraMap ℂ A (-(Real.pi : ℂ) ^ 2) := by
    rw [Algebra.algebraMap_eq_smul_one, ← h1, sq, ← Complex.coe_smul, smul_smul, smul_mul_smul_comm]
    congr 1
    ring_nf
    rw [Complex.I_sq]; ring
  have hsp : ∀ x ∈ spectrum ℂ (Complex.I • (Real.pi • S)), Complex.exp x = -1 := by
    intro x hx
    have h2 := spectrum.pow_mem_pow _ 2 hx
    rw [hsq, spectrum.scalar_eq, Set.mem_singleton_iff] at h2
    have h3 : (x - Real.pi * Complex.I) * (x + Real.pi * Complex.I) = 0 := by
      ring_nf
      rw [h2, Complex.I_sq]; ring
    rcases mul_eq_zero.1 h3 with h4 | h4
    · rw [sub_eq_zero.1 h4, Complex.exp_pi_mul_I]
    · rw [eq_neg_of_add_eq_zero_left h4, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have : NormedSpace.exp (Complex.I • (Real.pi • S)) = -1 := by
    rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ) (a := Complex.I • (Real.pi • S)) hn]
    rw [cfc_congr (g := fun _ => (-1 : ℂ)), cfc_const _ _ hn]
    · simp
    · intro x hx
      rw [← Complex.exp_eq_exp_ℂ]
      exact hsp x hx
  rw [oddIndexUnitary, this, neg_neg]

lemma odd_unitary (F : A) (hF : IsSelfAdjoint F) : oddIndexUnitary F ∈ unitary A := by
  have h := (selfAdjoint.expUnitary (⟨Real.pi • F, (IsSelfAdjoint.all Real.pi).smul hF⟩ :
    selfAdjoint A)).2
  rw [selfAdjoint.expUnitary_coe] at h
  rw [Unitary.mem_iff] at h ⊢
  simpa [oddIndexUnitary] using h

lemma odd_cont : Continuous (oddIndexUnitary : A → A) := by
  unfold oddIndexUnitary
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have : Continuous (NormedSpace.exp : A → A) := NormedSpace.exp_continuous
  fun_prop
end

theorem OMA.solution : type_of% @OMA.S_mo_299383.main := by
  intro A _ _ _ J _ hJ
  constructor
  · intro n γ e _ F hF c hc hg
    obtain ⟨Φ, h1, h2, h3, h4, h5, h6, h7⟩ := path_exists J F hF.1 hF.2.1 c hc hg
    refine ⟨Φ, h1, h2, h3, fun t ht => ⟨⟨(h4 t).1, (h4 t).2.1, h7 γ hF.2.2.1 t,
      fun i => h7 (e i) (hF.2.2.2 i) t⟩, h5 t ht, (h4 t).2.2⟩, h6⟩
  · intro F hF hFJ c hc hg
    obtain ⟨Φ, h1, h2, h3, h4, h5, h6, h7⟩ := path_exists J F hF hFJ c hc hg
    have hone : oddIndexUnitary (Φ 1) = 1 := odd_symm _ (h4 1).1 h3
    refine ⟨fun t => oddIndexUnitary (Φ t), odd_cont.comp h1, by simp only [h2], hone,
      fun t _ => ⟨odd_unitary _ (h4 t).1, ?_⟩⟩
    show oddIndexUnitary (Φ t) - 1 ∈ J
    rw [← hone]
    have h8 : Φ t - Φ 1 ∈ J := by
      have := J.sub_mem (h4 t).2.2 (h4 1).2.2
      simpa using this
    have h9 : Complex.I • (Real.pi • Φ t) - Complex.I • (Real.pi • Φ 1) ∈ J := by
      rw [← smul_sub, ← smul_sub, ← Complex.coe_smul]
      exact csmul_mem J _ (csmul_mem J _ h8)
    have := J.neg_mem (exp_sub_mem J hJ h9)
    unfold oddIndexUnitary
    convert this using 1
    abel
