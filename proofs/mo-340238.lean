import OMAStatements.S_mo_340238
import Mathlib

namespace OMA_Helpers

open TopologicalSpace Polynomial
open scoped TensorProduct

theorem zariski (S : Type) [TopologicalSpace S] [IrreducibleSpace S] (G : Type) [Group G]
    (ι : Type) (U : ι → Opens S) (g : ι → ι → S → G) (hc : ∀ x, ∃ i, x ∈ U i)
    (hl : ∀ i j, IsLocallyConstant fun x : (U i ⊓ U j : Opens S) => g i j x)
    (hg : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g i j x * g j k x = g i k x) :
    ∃ h : ι → G, ∀ i j x, x ∈ U i → x ∈ U j → g i j x = h i * (h j)⁻¹ := by
  classical
  have key : ∀ i j x y, x ∈ U i → x ∈ U j → y ∈ U i → y ∈ U j → g i j x = g i j y := by
    intro i j x y hx hx' hy hy'
    have h1 : IsPreirreducible ((U i ⊓ U j : Opens S) : Set S) :=
      (PreirreducibleSpace.isPreirreducible_univ (X := S)).open_subset
        (U i ⊓ U j).isOpen (Set.subset_univ _)
    haveI : PreirreducibleSpace (U i ⊓ U j : Opens S) := Subtype.preirreducibleSpace h1
    exact (hl i j).apply_eq_of_preconnectedSpace ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
  obtain ⟨x0⟩ : Nonempty S := inferInstance
  obtain ⟨o, ho⟩ := hc x0
  have hne : ∀ i x, x ∈ U i → ∃ y, y ∈ U i ∧ y ∈ U o := fun i x hx =>
    nonempty_preirreducible_inter (U i).isOpen (U o).isOpen ⟨x, hx⟩ ⟨x0, ho⟩
  refine ⟨fun i => if h : ∃ y, y ∈ U i ∧ y ∈ U o then g i o h.choose else 1, ?_⟩
  intro i j x hi hj
  obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := nonempty_preirreducible_inter (U i ⊓ U j).isOpen (U o).isOpen
    ⟨x, hi, hj⟩ ⟨x0, ho⟩
  have a := hne i x hi
  have b := hne j x hj
  simp only [dif_pos a, dif_pos b]
  rw [key i o _ y a.choose_spec.1 a.choose_spec.2 hy1 hy3,
    key j o _ y b.choose_spec.1 b.choose_spec.2 hy2 hy3, key i j x y hi hj hy1 hy2,
    ← hg i j o y hy1 hy2 hy3, mul_inv_cancel_right]

section
variable {R : Type} [CommRing R] (t u h : R)

theorem monic : (X ^ 2 - C t : R[X]).Monic := monic_X_pow_sub_C t two_ne_zero

theorem root_sq : AdjoinRoot.root (X ^ 2 - C t) * AdjoinRoot.root (X ^ 2 - C t)
    = algebraMap R _ t := by
  have := AdjoinRoot.eval₂_root (X ^ 2 - C t)
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at this
  exact (sq _).symm.trans this

theorem etale (hu : u * t = 1) (hh : 2 * h = 1) : Algebra.Etale R (AdjoinRoot (X ^ 2 - C t)) := by
  let P : StandardEtalePair R :=
    { f := X ^ 2 - C t
      monic_f := monic t
      g := 1
      cond := ⟨C (h * u) * X, - C u, 0, by
        have h1 : (C u * C t : R[X]) = 1 := by rw [← C_mul, hu, C_1]
        have h2 : (C 2 * C h : R[X]) = 1 := by
          rw [← C_1, ← hh, C_mul]
        simp only [derivative_sub, derivative_X_pow, derivative_C, C_mul]
        norm_num
        linear_combination (C u * X ^ 2) * h2 + h1⟩ }
  have hm : P.HasMap (AdjoinRoot.root (X ^ 2 - C t)) :=
    ⟨by change aeval _ (X ^ 2 - C t) = 0; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self],
     by change IsUnit (aeval _ (1 : R[X])); simp⟩
  let f : AdjoinRoot (X ^ 2 - C t) →ₐ[R] P.Ring :=
    AdjoinRoot.liftAlgHom (X ^ 2 - C t) (Algebra.ofId R P.Ring) P.X P.hasMap_X.1
  have hf : f (AdjoinRoot.root (X ^ 2 - C t)) = P.X := AdjoinRoot.liftAlgHom_root _ _ _ _
  let e : P.Ring ≃ₐ[R] AdjoinRoot (X ^ 2 - C t) :=
    AlgEquiv.ofAlgHom (P.lift _ hm) f
      (by apply AdjoinRoot.algHom_ext; rw [AlgHom.comp_apply, hf, P.lift_X]; rfl)
      (by apply P.hom_ext; rw [AlgHom.comp_apply, P.lift_X, hf]; rfl)
  exact Algebra.Etale.of_equiv e

theorem flat [IsDomain R] : Module.FaithfullyFlat R (AdjoinRoot (X ^ 2 - C t)) := by
  haveI := (monic t).free_adjoinRoot
  haveI : Nontrivial (AdjoinRoot (X ^ 2 - C t)) := AdjoinRoot.nontrivial _ (by
    rw [degree_X_pow_sub_C two_pos]; decide)
  infer_instance

theorem torsor [Nontrivial R] (hu : u * t = 1) (hh : 2 * h = 1) :
    ∃ σ : AdjoinRoot (X ^ 2 - C t) ≃ₐ[R] AdjoinRoot (X ^ 2 - C t),
      σ (AdjoinRoot.root (X ^ 2 - C t)) = -AdjoinRoot.root (X ^ 2 - C t) ∧
      ∃ Ψ : (AdjoinRoot (X ^ 2 - C t) ⊗[R] AdjoinRoot (X ^ 2 - C t)) ≃ₐ[R]
        AdjoinRoot (X ^ 2 - C t) × AdjoinRoot (X ^ 2 - C t),
        ∀ b c, Ψ (b ⊗ₜ c) = (b * c, b * σ c) := by
  haveI := (monic t).free_adjoinRoot
  haveI := (monic t).finite_adjoinRoot
  have hr := root_sq t
  let s : AdjoinRoot (X ^ 2 - C t) →ₐ[R] AdjoinRoot (X ^ 2 - C t) :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (-AdjoinRoot.root (X ^ 2 - C t)) (by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, neg_sq, sub_eq_zero]
      exact (sq _).trans hr)
  have hs : s (AdjoinRoot.root (X ^ 2 - C t)) = -AdjoinRoot.root (X ^ 2 - C t) :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  have hss : s.comp s = AlgHom.id R _ := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, hs, map_neg, hs, neg_neg]; rfl
  let σ := AlgEquiv.ofAlgHom s s hss hss
  refine ⟨σ, hs, ?_⟩
  let F : (AdjoinRoot (X ^ 2 - C t) ⊗[R] AdjoinRoot (X ^ 2 - C t)) →ₐ[R]
      AdjoinRoot (X ^ 2 - C t) × AdjoinRoot (X ^ 2 - C t) :=
    AlgHom.prod (Algebra.TensorProduct.lift (AlgHom.id R _) (AlgHom.id R _) fun _ _ => .all _ _)
      (Algebra.TensorProduct.lift (AlgHom.id R _) s fun _ _ => .all _ _)
  have hF : ∀ b c, F (b ⊗ₜ c) = (b * c, b * s c) := fun b c => rfl
  have hsurj : Function.Surjective F := by
    rintro ⟨b, c⟩
    have hu' : algebraMap R (AdjoinRoot (X ^ 2 - C t)) u * algebraMap R _ t = 1 := by
      rw [← map_mul, hu, map_one]
    have hh' : 2 * algebraMap R (AdjoinRoot (X ^ 2 - C t)) h = 1 := by
      have := congrArg (algebraMap R (AdjoinRoot (X ^ 2 - C t))) hh
      simpa only [map_mul, map_one, map_ofNat] using this
    have hsu := s.commutes u
    refine ⟨(b * algebraMap R _ h) ⊗ₜ 1
      + (b * algebraMap R _ h * AdjoinRoot.root _) ⊗ₜ (algebraMap R _ u * AdjoinRoot.root _)
      + (c * algebraMap R _ h) ⊗ₜ 1
      - (c * algebraMap R _ h * AdjoinRoot.root _) ⊗ₜ (algebraMap R _ u * AdjoinRoot.root _), ?_⟩
    rw [map_sub, map_add, map_add, hF, hF, hF, hF, map_mul s, map_one s, hs, hsu]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sub]
      linear_combination (b - c) * algebraMap R _ h * algebraMap R _ u * hr
        + (b - c) * algebraMap R _ h * hu' + b * hh'
    · simp only [Prod.snd_add, Prod.snd_sub]
      linear_combination (c - b) * algebraMap R _ h * algebraMap R _ u * hr
        + (c - b) * algebraMap R _ h * hu' + c * hh'
  have hbij : Function.Bijective F :=
    OrzechProperty.bijective_of_surjective_of_finrank_le F.toLinearMap hsurj (by
      rw [Module.finrank_tensorProduct, Module.finrank_prod,
        (AdjoinRoot.powerBasis' (monic t)).finrank, AdjoinRoot.powerBasis'_dim,
        natDegree_X_pow_sub_C])
  exact ⟨AlgEquiv.ofBijective F hbij, hF⟩

end

theorem no_sqrt (p : LaurentPolynomial ℂ) (hp : p * p = LaurentPolynomial.T 1) : False := by
  obtain ⟨n, f, hf⟩ := p.exists_T_pow
  have h : f * f = X ^ (2 * n + 1) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hf, Polynomial.toLaurent_X_pow, mul_mul_mul_comm, hp, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.T_add]
    congr 1
    push_cast
    ring
  have h2 := congrArg natDegree h
  rw [← sq, natDegree_pow, natDegree_X_pow] at h2
  omega

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_340238.main := by
  have hu : (LaurentPolynomial.T (-1) : LaurentPolynomial ℂ) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  have hh : (2 : LaurentPolynomial ℂ) * algebraMap ℂ _ (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℂ (LaurentPolynomial ℂ)) 2, ← map_mul]; norm_num
  refine ⟨zariski, inferInstance, etale _ _ _ hu hh, flat _, torsor _ _ _ hu hh, ⟨fun φ => ?_⟩⟩
  refine no_sqrt (φ (AdjoinRoot.root _)) ?_
  rw [← map_mul, root_sq, φ.commutes]
  rfl
