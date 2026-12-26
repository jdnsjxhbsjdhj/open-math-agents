import OMAStatements.S_mo_249992

open OMA.S_mo_249992
open scoped TensorProduct

namespace W_mo_249992

theorem split (K A : Type) [CommRing K] [CommRing A] [Algebra K A] (s : A →ₐ[K] K)
    (M : Type) [AddCommGroup M] (c : LocallyConstant (PrimeSpectrum (A ⊗[K] A)) M)
    (hc : IsCocycle K A c) : IsCoboundary K A c := by
  let σ : A ⊗[K] A →ₐ[K] A :=
    Algebra.TensorProduct.lift ((Algebra.ofId K A).comp s) (AlgHom.id K A) (fun _ _ => Commute.all _ _)
  refine ⟨pb σ.toRingHom c, ?_⟩
  let τ : A ⊗[K] (A ⊗[K] A) →ₐ[K] A ⊗[K] A :=
    Algebra.TensorProduct.lift ((Algebra.ofId K (A ⊗[K] A)).comp s) (AlgHom.id K _)
      (fun _ _ => Commute.all _ _)
  have h12 : τ.toRingHom.comp (p12 K A)
      = (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A).toRingHom.comp σ.toRingHom := by
    have : τ.comp (Algebra.TensorProduct.map (AlgHom.id K A)
          (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A))
        = (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A).comp σ := by
      apply Algebra.TensorProduct.ext'
      intro a b
      simp [τ, σ, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul', Algebra.TensorProduct.one_def]
    exact congrArg AlgHom.toRingHom this
  have h23 : τ.toRingHom.comp (p23 K A) = RingHom.id _ := by
    apply RingHom.ext
    intro x
    change τ (Algebra.TensorProduct.includeRight x) = x
    simp [τ, ← Algebra.TensorProduct.one_def]
  have h13 : τ.toRingHom.comp (p13 K A)
      = (Algebra.TensorProduct.includeRight : A →ₐ[K] A ⊗[K] A).toRingHom.comp σ.toRingHom := by
    have : τ.comp (Algebra.TensorProduct.map (AlgHom.id K A)
          (Algebra.TensorProduct.includeRight : A →ₐ[K] A ⊗[K] A))
        = (Algebra.TensorProduct.includeRight : A →ₐ[K] A ⊗[K] A).comp σ := by
      apply Algebra.TensorProduct.ext'
      intro a b
      simp [τ, σ, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, Algebra.TensorProduct.one_def]
    exact congrArg AlgHom.toRingHom this
  apply LocallyConstant.ext
  intro y
  have key := congrArg (fun f : LocallyConstant _ M => f (PrimeSpectrum.comap τ.toRingHom y)) hc
  change c (PrimeSpectrum.comap (p12 K A) (PrimeSpectrum.comap τ.toRingHom y))
    + c (PrimeSpectrum.comap (p23 K A) (PrimeSpectrum.comap τ.toRingHom y))
    = c (PrimeSpectrum.comap (p13 K A) (PrimeSpectrum.comap τ.toRingHom y)) at key
  simp only [← PrimeSpectrum.comap_comp_apply] at key
  rw [h12, h23, h13] at key
  simp only [PrimeSpectrum.comap_comp_apply, PrimeSpectrum.comap_id] at key
  change c y = c (PrimeSpectrum.comap σ.toRingHom (PrimeSpectrum.comap
      (Algebra.TensorProduct.includeRight : A →ₐ[K] A ⊗[K] A).toRingHom y))
    - c (PrimeSpectrum.comap σ.toRingHom (PrimeSpectrum.comap
      (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A).toRingHom y))
  rw [← key]
  simp

theorem exists_g (K L D : Type) [Field K] [Field L] [Algebra K L] [Normal K L]
    [CommRing D] [IsDomain D] [Algebra K D] (i j : L →ₐ[K] D) :
    ∃ g : L ≃ₐ[K] L, ∀ b, j b = i (g b) := by
  let F := FractionRing D
  let i' : L →ₐ[K] F := (IsScalarTower.toAlgHom K D F).comp i
  let j' : L →ₐ[K] F := (IsScalarTower.toAlgHom K D F).comp j
  letI : Algebra L F := i'.toRingHom.toAlgebra
  haveI : IsScalarTower K L F := IsScalarTower.of_algebraMap_eq' i'.comp_algebraMap.symm
  let g := j'.restrictNormal L
  refine ⟨AlgEquiv.ofBijective g (Normal.toIsAlgebraic.algHom_bijective g), fun b => ?_⟩
  have h := j'.restrictNormal_commutes L b
  apply IsFractionRing.injective D F
  exact h.symm

theorem nonsplit (K L : Type) [Field K] [Field L] [Finite K] [Algebra K L] [FiniteDimensional K L]
    (hn : 1 < Module.finrank K L) :
    IsEmpty (L →ₐ[K] K) ∧
      ∃ c : LocallyConstant (PrimeSpectrum (L ⊗[K] L)) (ZMod (Module.finrank K L)),
        IsCocycle K L c ∧ ¬ IsCoboundary K L c := by
  haveI : Finite L := Module.finite_of_finite K
  refine ⟨⟨fun f => ?_⟩, ?_⟩
  · have h := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) f.toRingHom.injective
    rw [Module.finrank_self] at h
    omega
  have hcard : Nat.card (L ≃ₐ[K] L) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  have e : (L ≃ₐ[K] L) ≃* Multiplicative (ZMod (Module.finrank K L)) := by
    rw [← hcard]
    exact (zmodCyclicMulEquiv (inferInstance : IsCyclic (L ≃ₐ[K] L))).symm
  -- every prime of L ⊗ L is attached to a unique automorphism
  have hex : ∀ P : PrimeSpectrum (L ⊗[K] L), ∃ g : L ≃ₐ[K] L, ∀ b : L,
      (1 : L) ⊗ₜ[K] b - (g b) ⊗ₜ[K] (1 : L) ∈ P.asIdeal := by
    intro P
    let q := Ideal.Quotient.mkₐ K P.asIdeal
    obtain ⟨g, hg⟩ := exists_g K L ((L ⊗[K] L) ⧸ P.asIdeal)
      (q.comp Algebra.TensorProduct.includeLeft) (q.comp Algebra.TensorProduct.includeRight)
    refine ⟨g, fun b => ?_⟩
    rw [← Ideal.Quotient.eq]
    exact hg b
  have huniq : ∀ (P : PrimeSpectrum (L ⊗[K] L)) (g g' : L ≃ₐ[K] L),
      (∀ b : L, (1 : L) ⊗ₜ[K] b - (g b) ⊗ₜ[K] (1 : L) ∈ P.asIdeal) →
      (∀ b : L, (1 : L) ⊗ₜ[K] b - (g' b) ⊗ₜ[K] (1 : L) ∈ P.asIdeal) → g = g' := by
    intro P g g' h h'
    apply AlgEquiv.ext
    intro b
    by_contra hne
    have hm : (Algebra.TensorProduct.includeLeft : L →ₐ[K] L ⊗[K] L) (g b - g' b) ∈ P.asIdeal := by
      have := P.asIdeal.sub_mem (h' b) (h b)
      rw [map_sub]
      simpa using this
    have hu : IsUnit ((Algebra.TensorProduct.includeLeft : L →ₐ[K] L ⊗[K] L) (g b - g' b)) :=
      (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hne)).map _
    exact P.isPrime.ne_top (P.asIdeal.eq_top_of_isUnit_mem hm hu)
  choose G hG using hex
  haveI : Finite (L ⊗[K] L) := Module.finite_of_finite L
  haveI : IsArtinianRing (L ⊗[K] L) := inferInstance
  let c : LocallyConstant (PrimeSpectrum (L ⊗[K] L)) (ZMod (Module.finrank K L)) :=
    ⟨fun P => Multiplicative.toAdd (e (G P)), IsLocallyConstant.of_discrete _⟩
  refine ⟨c, ?_, ?_⟩
  · apply LocallyConstant.ext
    intro Q
    change Multiplicative.toAdd (e (G (PrimeSpectrum.comap (p12 K L) Q)))
      + Multiplicative.toAdd (e (G (PrimeSpectrum.comap (p23 K L) Q)))
      = Multiplicative.toAdd (e (G (PrimeSpectrum.comap (p13 K L) Q)))
    rw [← toAdd_mul, ← map_mul]
    congr 2
    set g := G (PrimeSpectrum.comap (p12 K L) Q) with hg
    set h := G (PrimeSpectrum.comap (p23 K L) Q) with hh
    apply huniq (PrimeSpectrum.comap (p13 K L) Q)
    · intro b
      have h1 : p12 K L ((1 : L) ⊗ₜ[K] (h b) - (g (h b)) ⊗ₜ[K] (1 : L)) ∈ Q.asIdeal :=
        hG (PrimeSpectrum.comap (p12 K L) Q) (h b)
      have h2 : p23 K L ((1 : L) ⊗ₜ[K] b - (h b) ⊗ₜ[K] (1 : L)) ∈ Q.asIdeal :=
        hG (PrimeSpectrum.comap (p23 K L) Q) b
      change p13 K L ((1 : L) ⊗ₜ[K] b - ((g * h) b) ⊗ₜ[K] (1 : L)) ∈ Q.asIdeal
      have := Q.asIdeal.add_mem h1 h2
      convert this using 1
      simp [p12, p13, p23, Algebra.TensorProduct.one_def, AlgEquiv.mul_apply, TensorProduct.tmul_sub]
    · exact hG _
  · rintro ⟨b, hb⟩
    have h0 : c = 0 := by
      rw [hb]
      apply LocallyConstant.ext
      intro P
      change b _ - b _ = 0
      rw [sub_eq_zero]
      exact congrArg b (Subsingleton.elim _ _)
    haveI : Nontrivial (L ≃ₐ[K] L) := by
      rw [← Finite.one_lt_card_iff_nontrivial, hcard]
      exact hn
    obtain ⟨g, hg⟩ := exists_ne (1 : L ≃ₐ[K] L)
    let m : L ⊗[K] L →ₐ[K] L :=
      Algebra.TensorProduct.lift (AlgHom.id K L) g.toAlgHom (fun _ _ => Commute.all _ _)
    let P : PrimeSpectrum (L ⊗[K] L) := ⟨RingHom.ker m.toRingHom, RingHom.ker_isPrime _⟩
    have hP : G P = g := by
      apply huniq P
      · exact hG P
      · intro x
        change m ((1 : L) ⊗ₜ[K] x - (g x) ⊗ₜ[K] (1 : L)) = 0
        simp [m]
    have h1 : Multiplicative.toAdd (e (G P)) = 0 := by
      change c P = 0
      rw [h0]
      rfl
    rw [hP, toAdd_eq_zero, MulEquiv.map_eq_one_iff] at h1
    exact hg h1

end W_mo_249992

open W_mo_249992 in
theorem OMA.solution : type_of% @OMA.S_mo_249992.main := by
  refine ⟨fun K A _ _ _ s M _ c hc => split K A s M c hc,
    fun K L _ _ _ _ _ hn => nonsplit K L hn, fun p l _ hl => GaloisField.finrank p hl⟩
