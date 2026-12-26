import OMAStatements.S_mo_127450

open CategoryTheory AlgebraicGeometry OMA.S_mo_127450

private theorem projectiveSpace_proper (n : ℕ) : IsProper (projectiveSpace n).hom := by
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  let : GradedAlgebra A := MvPolynomial.gradedAlgebra
  have ht : IsScalarTower ℂ (A 0) (MvPolynomial (Fin (n + 1)) ℂ) := by
    constructor
    intro z p q
    change (z • p.val) * q = z • (p.val * q)
    exact smul_mul_assoc z p.val q
  have hft : Algebra.FiniteType (A 0) (MvPolynomial (Fin (n + 1)) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  -- 零次齐次多项式全是常数。
  let c := CommRingCat.ofHom (algebraMap ℂ (A 0))
  have hc : IsClosedImmersion (Spec.map c) := by
    apply IsClosedImmersion.spec_of_surjective
    intro p
    have hp : p.val ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0 := p.property
    rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hp
    obtain ⟨z, hz⟩ := hp
    exact ⟨z, Subtype.ext hz⟩
  change IsProper (Proj.toSpecZero A ≫ Spec.map c)
  infer_instance

private theorem proper_of_projective {X : Scheme.{0}} {p : X ⟶ Spec (.of ℂ)}
    (h : ProjectiveOverC p) : IsProper p := by
  obtain ⟨n, i, hi, rfl⟩ := h
  have hn := projectiveSpace_proper n
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_127450.main := by
  intro F E B f π b hloc hf hb
  have hπ : IsProper π := by
    apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsProper)
    intro x
    obtain ⟨U, hx, t, hs⟩ := hloc x
    exact ⟨U, hx, MorphismProperty.of_isPullback (P := @IsProper) hs (proper_of_projective hf)⟩
  have hb' := proper_of_projective hb
  have hE : IsProper (π ≫ b) := inferInstance
  refine ⟨hπ, hE, ?_, ?_⟩
  · rintro ⟨n, i, hi, he⟩
    -- 射影空间分离，所以来自固有概形的浸入是固有态射，像必闭。
    have hn := projectiveSpace_proper n
    have hcomp : IsProper (i ≫ (projectiveSpace n).hom) := he.symm ▸ hE
    have hi' : IsProper i := IsProper.of_comp i (projectiveSpace n).hom
    exact ⟨n, i, IsClosedImmersion.of_isPreimmersion i i.isClosedMap.isClosed_range, he⟩
  · rintro ⟨n, i, hi, he⟩
    exact ⟨n, i, inferInstance, he⟩
