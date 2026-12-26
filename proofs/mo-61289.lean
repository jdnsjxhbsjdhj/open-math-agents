import OMAStatements.S_mo_61289
import Mathlib

open TensorProduct IsLocalRing

universe u

namespace OMA_Helpers

variable {A : Type u} [CommRing A]

lemma flat_ker {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module A M] [Module A N] [Module A P] [Module.Flat A N] [Module.Flat A P]
    (f : N →ₗ[A] P) (hf : Function.Surjective f) (g : M →ₗ[A] N) (hg : Function.Injective g)
    (H : Function.Exact g f) : Module.Flat A M := by
  rw [Module.Flat.iff_rTensor_injective']
  intro I
  have h1 := LinearMap.lTensor_injective_of_exact_of_flat f hf g hg H I
  have h2 := Module.Flat.rTensor_preserves_injective_linearMap (M := N) I.subtype
    I.subtype_injective
  have h3 : (g.lTensor A) ∘ₗ (I.subtype.rTensor M) = (I.subtype.rTensor N) ∘ₗ (g.lTensor I) := by
    ext; simp
  apply Function.Injective.of_comp (f := g.lTensor A)
  rw [← LinearMap.coe_comp, h3, LinearMap.coe_comp]
  exact h2.comp h1

variable {R S : Type u} [AddCommGroup R] [AddCommGroup S] [Module A R] [Module A S]

lemma coker_flat [Module.Flat A R] [Module.Flat A S] (d : R →ₗ[A] S)
    (h : ∀ (M : Type u) [AddCommGroup M] [Module A M],
      LinearMap.ker (d.lTensor M) ≤ LinearMap.range ((LinearMap.ker d).subtype.lTensor M)) :
    Module.Flat A (S ⧸ LinearMap.range d) := by
  rw [Module.Flat.iff_rTensor_injective']
  intro I
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hq := Submodule.mkQ_surjective (LinearMap.range d)
  have hE : Function.Exact d (LinearMap.range d).mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
  obtain ⟨s, rfl⟩ := LinearMap.lTensor_surjective I hq z
  have h1 : (LinearMap.range d).mkQ.lTensor A (I.subtype.rTensor S s) = 0 := by
    rw [← hz, ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  obtain ⟨ρ, hρ⟩ := (lTensor_exact A hE hq _).mp h1
  have h2 : d.lTensor (A ⧸ I) (I.mkQ.rTensor R ρ) = 0 := by
    have : d.lTensor (A ⧸ I) (I.mkQ.rTensor R ρ) = I.mkQ.rTensor S (d.lTensor A ρ) := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        LinearMap.rTensor_comp_lTensor]
    rw [this, hρ, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    have h0 : I.mkQ ∘ₗ I.subtype = 0 := by
      ext x
      exact Ideal.Quotient.eq_zero_iff_mem.mpr x.2
    rw [h0]; simp
  obtain ⟨η, hη⟩ := h _ h2
  obtain ⟨θ, rfl⟩ := LinearMap.rTensor_surjective _ I.mkQ_surjective η
  have hsub : I.mkQ.rTensor R (ρ - (LinearMap.ker d).subtype.lTensor A θ) = 0 := by
    rw [map_sub, ← hη, sub_eq_zero, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  obtain ⟨ρ', hρ'⟩ := (rTensor_exact R (LinearMap.exact_subtype_mkQ I) I.mkQ_surjective _).mp hsub
  have h3 : I.subtype.rTensor S (d.lTensor I ρ') = I.subtype.rTensor S s := by
    have : I.subtype.rTensor S (d.lTensor I ρ') = d.lTensor A (I.subtype.rTensor R ρ') := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        LinearMap.rTensor_comp_lTensor]
    rw [this, hρ', map_sub, hρ, ← LinearMap.comp_apply (d.lTensor A), ← LinearMap.lTensor_comp]
    have h0 : d ∘ₗ (LinearMap.ker d).subtype = 0 := by ext x; simp
    rw [h0]; simp
  have h4 := Module.Flat.rTensor_preserves_injective_linearMap (M := S) I.subtype
    I.subtype_injective h3
  rw [← h4]
  exact (lTensor_exact I hE hq _).mpr ⟨_, rfl⟩

lemma field_step (K : Type u) [Field K] [Algebra A K] (d : R →ₗ[A] S)
    (hK : LinearMap.ker (d.lTensor K) ≤ LinearMap.range ((LinearMap.ker d).subtype.lTensor K))
    (V : Type u) [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V] :
    LinearMap.ker (d.lTensor V) ≤ LinearMap.range ((LinearMap.ker d).subtype.lTensor V) := by
  have e : Function.Exact (AlgebraTensorModule.lTensor K K (LinearMap.ker d).subtype)
      (AlgebraTensorModule.lTensor K K d) := by
    intro x
    constructor
    · intro hx
      exact hK hx
    · rintro ⟨y, rfl⟩
      change d.lTensor K ((LinearMap.ker d).subtype.lTensor K y) = 0
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have h0 : d ∘ₗ (LinearMap.ker d).subtype = 0 := by ext x; simp
      rw [h0]; simp
  have E := Module.Flat.lTensor_exact V e
  intro x hx
  obtain ⟨y, rfl⟩ := (AlgebraTensorModule.cancelBaseChange A K K V R).surjective x
  have h1 : (AlgebraTensorModule.lTensor K K d).lTensor V y = 0 := by
    apply (AlgebraTensorModule.cancelBaseChange A K K V S).injective
    rw [map_zero]
    exact (LinearMap.congr_fun
      (AlgebraTensorModule.lTensor_comp_cancelBaseChange A K K (M := V) d) y).symm.trans hx
  obtain ⟨z, rfl⟩ := (E y).mp h1
  exact ⟨AlgebraTensorModule.cancelBaseChange A K K V _ z, LinearMap.congr_fun
      (AlgebraTensorModule.lTensor_comp_cancelBaseChange A K K (M := V)
        (LinearMap.ker d).subtype) z⟩

lemma quot_step [IsLocalRing A] (d : R →ₗ[A] S)
    (hK : LinearMap.ker (d.lTensor (ResidueField A)) ≤
      LinearMap.range ((LinearMap.ker d).subtype.lTensor (ResidueField A)))
    (M : Type u) [AddCommGroup M] [Module A M] :
    LinearMap.ker (d.lTensor (M ⧸ maximalIdeal A • (⊤ : Submodule A M))) ≤
      LinearMap.range ((LinearMap.ker d).subtype.lTensor
        (M ⧸ maximalIdeal A • (⊤ : Submodule A M))) :=
  @field_step A _ R S _ _ _ _ (ResidueField A) _ _ d hK
    (M ⧸ maximalIdeal A • (⊤ : Submodule A M)) _ _
    (inferInstance : Module (A ⧸ maximalIdeal A) (M ⧸ maximalIdeal A • (⊤ : Submodule A M)))
    (inferInstance : IsScalarTower A (A ⧸ maximalIdeal A)
      (M ⧸ maximalIdeal A • (⊤ : Submodule A M)))

lemma surj_all [IsLocalRing A] (hm : IsNilpotent (maximalIdeal A)) [Module.Flat A S]
    (d : R →ₗ[A] S)
    (hK : LinearMap.ker (d.lTensor (ResidueField A)) ≤
      LinearMap.range ((LinearMap.ker d).subtype.lTensor (ResidueField A)))
    (M : Type u) [AddCommGroup M] [Module A M] :
    LinearMap.ker (d.lTensor M) ≤ LinearMap.range ((LinearMap.ker d).subtype.lTensor M) := by
  obtain ⟨n, hn⟩ := hm
  have key : ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module A M],
      (maximalIdeal A ^ n • (⊤ : Submodule A M) = ⊥) →
      LinearMap.ker (d.lTensor M) ≤ LinearMap.range ((LinearMap.ker d).subtype.lTensor M) := by
    intro n
    induction n with
    | zero =>
      intro M _ _ h x _
      have : Subsingleton M := by
        rw [← Submodule.subsingleton_iff A, ← subsingleton_iff_bot_eq_top]
        simpa using h.symm
      exact ⟨0, Subsingleton.elim _ _⟩
    | succ n ih =>
      intro M _ _ h x hx
      have hq := quot_step d hK M
      obtain ⟨N, hNdef⟩ : ∃ N : Submodule A M, N = maximalIdeal A • ⊤ := ⟨_, rfl⟩
      rw [← hNdef] at hq
      have hN : maximalIdeal A ^ n • (⊤ : Submodule A N) = ⊥ := by
        apply Submodule.map_injective_of_injective N.subtype_injective
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Submodule.map_bot,
          ← h, pow_succ, Submodule.mul_smul, hNdef]
      have h1 : d.lTensor (M ⧸ N) (N.mkQ.rTensor R x) = 0 := by
        have : d.lTensor (M ⧸ N) (N.mkQ.rTensor R x) = N.mkQ.rTensor S (d.lTensor M x) := by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
            LinearMap.rTensor_comp_lTensor]
        rw [this, show d.lTensor M x = 0 from hx, map_zero]
      obtain ⟨η, hη⟩ := hq h1
      obtain ⟨θ, rfl⟩ := LinearMap.rTensor_surjective _ N.mkQ_surjective η
      have h0 : d ∘ₗ (LinearMap.ker d).subtype = 0 := by ext x; simp
      have hsub : N.mkQ.rTensor R (x - (LinearMap.ker d).subtype.lTensor M θ) = 0 := by
        rw [map_sub, ← hη, sub_eq_zero, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
          LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
      obtain ⟨y, hy⟩ :=
        (rTensor_exact R (LinearMap.exact_subtype_mkQ N) N.mkQ_surjective _).mp hsub
      have h3 : d.lTensor N y = 0 := by
        apply Module.Flat.rTensor_preserves_injective_linearMap (M := S) N.subtype
          N.subtype_injective
        have : N.subtype.rTensor S (d.lTensor N y) = d.lTensor M (N.subtype.rTensor R y) := by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
            LinearMap.rTensor_comp_lTensor]
        rw [this, hy, map_sub, show d.lTensor M x = 0 from hx,
          ← LinearMap.comp_apply (d.lTensor M), ← LinearMap.lTensor_comp, h0]
        simp
      obtain ⟨w, rfl⟩ := ih N hN h3
      refine ⟨N.subtype.rTensor _ w + θ, ?_⟩
      rw [map_add, ← eq_sub_iff_add_eq, ← hy, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  exact key n M (by rw [hn]; simp)

lemma ker_nil [IsLocalRing A] (hm : IsNilpotent (maximalIdeal A)) (B : Type u) [CommRing B]
    [Algebra A B] (x : B) (hx : (1 : ResidueField A) ⊗ₜ[A] x = 0) : IsNilpotent x := by
  have h : x ∈ (maximalIdeal A) • (⊤ : Submodule A B) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    exact (TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (maximalIdeal A) x).symm.trans
      ((congrArg (TensorProduct.quotTensorEquivQuotSMul B (maximalIdeal A)) hx).trans
        (LinearEquiv.map_zero (TensorProduct.quotTensorEquivQuotSMul B (maximalIdeal A))))
  rw [Ideal.smul_top_eq_map] at h
  obtain ⟨n, hn⟩ := hm
  refine ⟨n, ?_⟩
  have h2 := Ideal.pow_mem_pow (show x ∈ (maximalIdeal A).map (algebraMap A B) from h) n
  rw [← Ideal.map_pow, hn] at h2
  simpa using h2

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_61289.main := by
  intro A _ _ hm R S _ _ _ _ _ _ r s hsp
  let d : R →ₗ[A] S := r.toLinearMap - s.toLinearMap
  have hd (x : ResidueField A ⊗[A] R) : d.lTensor (ResidueField A) x =
      Algebra.TensorProduct.map (AlgHom.id A (ResidueField A)) r x -
        Algebra.TensorProduct.map (AlgHom.id A (ResidueField A)) s x := by
    rw [LinearMap.lTensor_sub]; rfl
  have hK : LinearMap.ker (d.lTensor (ResidueField A)) ≤
      LinearMap.range ((LinearMap.ker d).subtype.lTensor (ResidueField A)) := by
    intro x hx
    have hx' := hsp x (sub_eq_zero.mp ((hd x).symm.trans hx))
    change x ∈ LinearMap.range
      (AlgebraTensorModule.lTensor (ResidueField A) (ResidueField A) (LinearMap.ker d).subtype)
    refine (Submodule.span_le.mpr ?_) hx'
    rintro e ⟨he, hrs⟩
    let f : R →+* ResidueField A ⊗[A] R :=
      (Algebra.TensorProduct.includeRight : R →ₐ[A] ResidueField A ⊗[A] R).toRingHom
    have hsurj : Function.Surjective f :=
      TensorProduct.mk_surjective A R (ResidueField A) Ideal.Quotient.mk_surjective
    obtain ⟨e', he', rfl⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent f
      (fun x hx => ker_nil hm R x hx) e (hsurj e) he
    have h1 : r e' = s e' := by
      refine eq_of_isNilpotent_sub_of_isIdempotentElem_of_commute (he'.map r) (he'.map s)
        (ker_nil hm S _ ?_) (Commute.all _ _)
      rw [TensorProduct.tmul_sub, sub_eq_zero]
      simpa [f] using hrs
    exact ⟨1 ⊗ₜ ⟨e', by simp [d, h1]⟩, rfl⟩
  have hs := surj_all hm d hK
  have hC := coker_flat d (fun M _ _ => hs M)
  have hI : Module.Flat A (LinearMap.range d) := flat_ker (LinearMap.range d).mkQ
    (Submodule.mkQ_surjective _) (LinearMap.range d).subtype (Submodule.subtype_injective _)
    (LinearMap.exact_subtype_mkQ _)
  have hE : Function.Exact (LinearMap.ker d).subtype d.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  refine ⟨flat_ker d.rangeRestrict d.surjective_rangeRestrict (LinearMap.ker d).subtype
    (Submodule.subtype_injective _) hE, fun M _ _ => ⟨?_, le_antisymm ?_ (hs M)⟩⟩
  · exact LinearMap.lTensor_injective_of_exact_of_flat d.rangeRestrict
      d.surjective_rangeRestrict _ (Submodule.subtype_injective _) hE M
  · rintro _ ⟨y, rfl⟩
    change d.lTensor M ((LinearMap.ker d).subtype.lTensor M y) = 0
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have h0 : d ∘ₗ (LinearMap.ker d).subtype = 0 := by ext x; simp
    rw [h0]; simp
