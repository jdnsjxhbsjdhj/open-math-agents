import OMAStatements.S_mo_273824

/-!
Group algebra valued inner product on compactly supported vectors and the averaging formula.
-/

namespace OMA.S_mo_273824

open scoped InnerProductSpace ZeroAtInfty

variable {G X H : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Translate of a function by a group element. -/
noncomputable def tr [ContinuousConstSMul G X] (g : G) (f : C₀(X, ℂ)) : C₀(X, ℂ) where
  toFun x := f (g⁻¹ • x)
  continuous_toFun := f.continuous.comp (continuous_const_smul _)
  zero_at_infty' :=
    (zero_at_infty f).comp (Homeomorph.smul (g⁻¹ : G)).isClosedEmbedding.tendsto_cocompact

@[simp] lemma tr_apply [ContinuousConstSMul G X] (g : G) (f : C₀(X, ℂ)) (x : X) :
    tr g f x = f (g⁻¹ • x) := rfl

lemma tr_cpt [ContinuousConstSMul G X] (g : G) (f : C₀(X, ℂ)) (hf : HasCompactSupport f) :
    HasCompactSupport (tr g f) :=
  hf.comp_homeomorph (Homeomorph.smul (g⁻¹ : G))

lemma U_rep [ContinuousConstSMul G X] (S : Covariant G X H) (g : G) (f : C₀(X, ℂ)) (v : H) :
    S.U g (S.rep f v) = S.rep (tr g f) (S.U g v) := S.cov g f _ (fun _ => rfl) v

lemma U_mul (S : Covariant G X H) (g h : G) (v : H) : S.U (g * h) v = S.U g (S.U h v) := by
  rw [map_mul]; rfl

lemma U_one (S : Covariant G X H) (v : H) : S.U 1 v = v := by rw [map_one]; rfl

lemma U_inv_inner (S : Covariant G X H) (g : G) (v w : H) :
    ⟪S.U g⁻¹ v, w⟫_ℂ = ⟪v, S.U g w⟫_ℂ := by
  rw [← (S.U g).inner_map_map, ← U_mul, mul_inv_cancel, U_one]

/-- Only finitely many translates of one compactly supported function meet another one. -/
lemma fin_tr [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X] (f f' : C₀(X, ℂ))
    (hf : HasCompactSupport f) (hf' : HasCompactSupport f') :
    {g : G | ∃ x, f x ≠ 0 ∧ f' (g⁻¹ • x) ≠ 0}.Finite := by
  refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G) hf' hf).subset ?_
  rintro g ⟨x, h1, h2⟩
  exact ⟨x, ⟨g⁻¹ • x, subset_tsupport _ h2, by simp⟩, subset_tsupport _ h1⟩

lemma core_U [ContinuousConstSMul G X] (S : Covariant G X H) (g : G) :
    ∀ ξ ∈ core S, S.U g ξ ∈ core S := by
  intro ξ hξ
  refine Submodule.span_induction (p := fun v _ => S.U g v ∈ core S) ?_ ?_ ?_ ?_ hξ
  · rintro _ ⟨f, w, hf, rfl⟩
    exact Submodule.subset_span ⟨tr g f, S.U g w, tr_cpt g f hf, U_rep S g f w⟩
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ _ ha

lemma fin_rep [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X] (S : Covariant G X H)
    (f : C₀(X, ℂ)) (hf : HasCompactSupport f) (ζ : H) (hζ : ζ ∈ core S) :
    {g : G | S.rep f (S.U g⁻¹ ζ) ≠ 0}.Finite := by
  refine Submodule.span_induction
    (p := fun v _ => {g : G | S.rep f (S.U g⁻¹ v) ≠ 0}.Finite) ?_ ?_ ?_ ?_ hζ
  · rintro _ ⟨f', w, hf', rfl⟩
    refine (fin_tr (G := G) f' f hf' hf).subset ?_
    intro g hg
    by_contra hcon
    apply hg
    have hz : tr g f * f' = 0 := by
      ext x
      simp only [ZeroAtInftyContinuousMap.coe_mul, Pi.mul_apply, tr_apply,
        ZeroAtInftyContinuousMap.coe_zero, Pi.zero_apply, mul_eq_zero]
      by_contra hx
      push Not at hx
      exact hcon ⟨x, hx.2, hx.1⟩
    have h2 : S.U g (S.rep f (S.U g⁻¹ (S.rep f' w))) = 0 := by
      rw [U_rep, ← U_mul, mul_inv_cancel, U_one, ← ContinuousLinearMap.mul_apply, ← map_mul, hz]
      simp
    exact (map_eq_zero_iff _ (S.U g).injective).1 h2
  · simp
  · intro a b _ _ ha hb
    refine (ha.union hb).subset fun g hg => ?_
    by_contra hcon
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hcon
    apply hg
    rw [map_add, map_add, hcon.1, hcon.2, add_zero]
  · intro c a _ ha
    refine ha.subset fun g hg h0 => hg ?_
    rw [map_smul, map_smul, h0, smul_zero]

lemma fin_inner [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X] (S : Covariant G X H)
    (ξ η : H) (hξ : ξ ∈ core S) (hη : η ∈ core S) : {g : G | ⟪ξ, S.U g η⟫_ℂ ≠ 0}.Finite := by
  refine Submodule.span_induction
    (p := fun v _ => {g : G | ⟪v, S.U g η⟫_ℂ ≠ 0}.Finite) ?_ ?_ ?_ ?_ hξ
  · rintro _ ⟨f, w, hf, rfl⟩
    have hs : HasCompactSupport (star f : C₀(X, ℂ)) := by
      refine hf.mono ?_
      intro x hx hx0
      apply hx
      simp [hx0]
    have h := fin_rep S (star f) hs η hη
    refine (h.preimage (inv_injective.injOn (s := (fun g : G => g⁻¹) ⁻¹' _))).subset ?_
    intro g hg h0
    simp only [ne_eq, inv_inv] at h0
    apply hg
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, h0, inner_zero_right]
  · simp
  · intro a b _ _ ha hb
    refine (ha.union hb).subset fun g hg => ?_
    by_contra hcon
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hcon
    apply hg
    rw [inner_add_left, hcon.1, hcon.2, add_zero]
  · intro c a _ ha
    refine ha.subset fun g hg h0 => hg ?_
    rw [inner_smul_left, h0, mul_zero]

/-- The group algebra valued inner product. -/
noncomputable def ipd [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X]
    (S : Covariant G X H) (ξ η : core S) : MonoidAlgebra ℂ G :=
  MonoidAlgebra.ofCoeff
    (Finsupp.ofSupportFinite (fun g => ⟪(ξ : H), S.U g η⟫_ℂ) (fin_inner S ξ η ξ.2 η.2))

lemma ipd_apply [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X]
    (S : Covariant G X H) (ξ η : core S) (g : G) :
    (ipd S ξ η).coeff g = ⟪(ξ : H), S.U g η⟫_ℂ := rfl

lemma quad_ipd [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X]
    (S : Covariant G X H) (ξ : core S) (a : MonoidAlgebra ℂ G) :
    quad (ipd S ξ ξ) a =
      ((‖∑ g ∈ a.coeff.support, a.coeff g • S.U g (ξ : H)‖ ^ 2 : ℝ) : ℂ) := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ g ∈ a.coeff.support, a.coeff g • S.U g (ξ : H))
  have h2 : ((‖∑ g ∈ a.coeff.support, a.coeff g • S.U g (ξ : H)‖ ^ 2 : ℝ) : ℂ) =
      ⟪∑ g ∈ a.coeff.support, a.coeff g • S.U g (ξ : H),
        ∑ g ∈ a.coeff.support, a.coeff g • S.U g (ξ : H)⟫_ℂ := by
    rw [h]; push_cast; rfl
  rw [h2, sum_inner]
  unfold quad
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_left, inner_smul_right, ipd_apply, U_mul, ← U_inv_inner, inv_inv]
  ring

/-- Averaging a cutoff function recovers the identity on compactly supported vectors. -/
lemma average [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X] (S : Covariant G X H)
    (c : C₀(X, ℂ)) (hc : HasCompactSupport c) (h1 : ∀ x, ∑ᶠ g : G, c (g⁻¹ • x) = 1)
    (ζ : H) (hζ : ζ ∈ core S) : ζ = ∑ᶠ g : G, S.U g (S.rep c (S.U g⁻¹ ζ)) := by
  have hfin : ∀ v ∈ core S, (Function.support fun g : G => S.U g (S.rep c (S.U g⁻¹ v))).Finite := by
    intro v hv
    refine (fin_rep S c hc v hv).subset fun g hg h0 => hg ?_
    simp only [h0, map_zero]
  refine Submodule.span_induction
    (p := fun v _ => v = ∑ᶠ g : G, S.U g (S.rep c (S.U g⁻¹ v))) ?_ ?_ ?_ ?_ hζ
  · rintro _ ⟨f, w, hf, rfl⟩
    have hs := fin_tr (G := G) f c hf hc
    have he : ∀ g : G, S.U g (S.rep c (S.U g⁻¹ (S.rep f w))) = S.rep (tr g c * f) w := by
      intro g
      rw [U_rep, ← U_mul, mul_inv_cancel, U_one, ← ContinuousLinearMap.mul_apply, ← map_mul]
    have hz : ∀ g : G, g ∉ hs.toFinset → tr g c * f = 0 := by
      intro g hg
      ext x
      simp only [ZeroAtInftyContinuousMap.coe_mul, Pi.mul_apply, tr_apply,
        ZeroAtInftyContinuousMap.coe_zero, Pi.zero_apply, mul_eq_zero]
      by_contra hx
      push Not at hx
      exact hg (hs.mem_toFinset.2 ⟨x, hx.2, hx.1⟩)
    simp only [he]
    rw [finsum_eq_sum_of_support_subset (s := hs.toFinset)]
    · have hsum : f = ∑ g ∈ hs.toFinset, tr g c * f := by
        ext x
        have hev : (∑ g ∈ hs.toFinset, tr g c * f) x = ∑ g ∈ hs.toFinset, c (g⁻¹ • x) * f x := by
          let ev : C₀(X, ℂ) →+ ℂ := ⟨⟨fun k => k x, rfl⟩, fun _ _ => rfl⟩
          exact map_sum ev (fun g => tr g c * f) hs.toFinset
        rw [hev, ← Finset.sum_mul]
        by_cases hx : f x = 0
        · simp [hx]
        · rw [← finsum_eq_sum_of_support_subset, h1 x, one_mul]
          intro g hg
          simp only [Set.Finite.coe_toFinset]
          exact ⟨x, hx, hg⟩
      conv_lhs => rw [hsum, map_sum]
      simp
    · intro g hg
      by_contra hcon
      apply hg
      simp only [hz g (by simpa using hcon), map_zero, ContinuousLinearMap.zero_apply]
  · simp
  · intro a b ha hb iha ihb
    have : (∑ᶠ g : G, S.U g (S.rep c (S.U g⁻¹ (a + b)))) =
        ∑ᶠ g : G, (S.U g (S.rep c (S.U g⁻¹ a)) + S.U g (S.rep c (S.U g⁻¹ b))) := by
      simp only [map_add]
    rw [this, finsum_add_distrib (hfin a ha) (hfin b hb), ← iha, ← ihb]
  · intro z a ha iha
    have : (∑ᶠ g : G, S.U g (S.rep c (S.U g⁻¹ (z • a)))) =
        ∑ᶠ g : G, z • S.U g (S.rep c (S.U g⁻¹ a)) := by
      simp only [map_smul]
    rw [this, ← smul_finsum' z (hfin a ha), ← iha]

lemma average_T [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X] (S : Covariant G X H)
    (c : C₀(X, ℂ)) (hc : HasCompactSupport c) (h1 : ∀ x, ∑ᶠ g : G, c (g⁻¹ • x) = 1)
    (T : H →L[ℂ] H) (hT : ∀ g v, T (S.U g v) = S.U g (T v))
    (ζ : H) (hζ : ζ ∈ core S) : T ζ = ∑ᶠ g : G, S.U g (T (S.rep c (S.U g⁻¹ ζ))) := by
  have hf : (Function.support fun g : G => S.U g (S.rep c (S.U g⁻¹ ζ))).Finite := by
    refine (fin_rep S c hc ζ hζ).subset fun g hg h0 => hg ?_
    simp only [h0, map_zero]
  conv_lhs => rw [average S c hc h1 ζ hζ]
  have := (T : H →ₗ[ℂ] H).toAddMonoidHom.map_finsum hf
  simp only [← hT]
  exact this

end OMA.S_mo_273824

open OMA.S_mo_273824 in
open scoped InnerProductSpace ZeroAtInfty in
theorem OMA.solution : type_of% @OMA.S_mo_273824.main := by
  intro G X H _ _ _ _ _ _ _ _ _ S
  refine ⟨core_U S, ipd S, ipd_apply S, ?_, ?_, ?_, quad_ipd S, ?_, ?_⟩
  · intro ξ η g
    rw [ipd_apply, ipd_apply, ← U_inv_inner, inner_conj_symm]
  · intro ξ η η' h hη
    apply MonoidAlgebra.coeff_injective
    ext g
    rw [ipd_apply, MonoidAlgebra.coeff_mul_single_apply, ipd_apply, hη, U_mul, mul_one]
  · intro ξ h
    have h1 : (ipd S ξ ξ).coeff 1 = 0 := by rw [h]; rfl
    rw [ipd_apply, U_one, inner_self_eq_zero] at h1
    exact Subtype.ext h1
  · intro F hF h1 h2
    constructor
    · intro ξ η
      apply MonoidAlgebra.coeff_injective
      ext g
      rw [ipd_apply, ipd_apply, ← U_inv_inner, ← U_inv_inner, ContinuousLinearMap.adjoint_inner_right,
        hF]
    · intro ξ a
      rw [quad_ipd, quad_ipd, Complex.ofReal_re, Complex.ofReal_re, ← mul_pow]
      have : ∑ g ∈ a.coeff.support, a.coeff g • S.U g (F (ξ : H)) =
          F (∑ g ∈ a.coeff.support, a.coeff g • S.U g (ξ : H)) := by
        simp only [map_sum, map_smul, hF]
      simp only [this]
      exact pow_le_pow_left₀ (norm_nonneg _) (F.le_opNorm _) 2
  · intro c hc h1 T hT
    refine ⟨fun ζ hζ => ⟨fin_rep S c hc ζ hζ, average_T S c hc h1 T hT ζ hζ⟩, ?_⟩
    intro m x y hfr ζ
    rw [average_T S c hc h1 T hT ζ ζ.2]
    have e1 : ∀ g : G, S.U g (T (S.rep c (S.U g⁻¹ (ζ : H)))) =
        ∑ i, (ipd S (y i) ζ).coeff g⁻¹ • S.U g (x i : H) := by
      intro g
      simp only [hfr, map_sum, map_smul, ipd_apply]
    simp only [e1]
    have hs : ∀ i, (Function.support fun g : G =>
        (ipd S (y i) ζ).coeff g⁻¹ • S.U g (x i : H)).Finite := by
      intro i
      have hh := (ipd S (y i) ζ).coeff.finite_support
      refine (hh.preimage (inv_injective.injOn (s := (fun g : G => g⁻¹) ⁻¹' _))).subset ?_
      intro g hg h0
      apply hg
      have h0' : (ipd S (y i) ζ).coeff g⁻¹ = 0 := h0
      change (ipd S (y i) ζ).coeff g⁻¹ • S.U g (x i : H) = 0
      rw [h0', zero_smul]
    rw [finsum_sum_comm _ _ (fun i _ => hs i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← finsum_comp_equiv (Equiv.inv G)]
    simp only [Equiv.inv_apply, inv_inv]
    rw [Finsupp.sum, finsum_eq_sum_of_support_subset]
    intro g hg
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    apply hg
    simp only [h0, zero_smul]
