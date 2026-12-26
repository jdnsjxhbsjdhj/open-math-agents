import OMAStatements.S_mo_505947
import Mathlib

open TensorProduct

namespace OMA_Helpers
open OMA.S_mo_505947

lemma free_of_rank {R C : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [AddCommGroup C]
    [Module R C] [Module.Finite R C] :
    Module.finrank (FractionRing R) (FractionRing R ⊗[R] C) ≤
      Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] C) ∧
    (Module.finrank (FractionRing R) (FractionRing R ⊗[R] C) =
      Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] C) →
      Module.Free R C) := by
  let b := Module.finBasis (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] C)
  have hs : Function.Surjective (TensorProduct.mk R (IsLocalRing.ResidueField R) C 1) :=
    TensorProduct.mk_surjective R C _ IsLocalRing.residue_surjective
  choose f hf using fun i => hs (b i)
  have hspan := IsLocalRing.span_eq_top_of_tmul_eq_basis f b hf
  let g := Fintype.linearCombination R f
  have hg : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hspan]
  have hgK : Function.Surjective (g.baseChange (FractionRing R)) :=
    LinearMap.lTensor_surjective _ hg
  have hd : Module.finrank (FractionRing R) (FractionRing R ⊗[R]
      (Fin (Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] C)) → R))
      = Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] C) := by
    rw [Module.finrank_baseChange, Module.finrank_fin_fun]
  constructor
  · have := LinearMap.finrank_le_finrank_of_surjective hgK
    rwa [hd] at this
  · intro h
    have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hd.trans h.symm)).2 hgK
    have hg' : Function.Injective g := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have h1 : (1 : FractionRing R) ⊗ₜ[R] x = 0 := by
        apply hinj
        rw [LinearMap.baseChange_tmul, hx, tmul_zero, map_zero]
      have h2 := Module.Flat.rTensor_preserves_injective_linearMap (M := Fin (Module.finrank
        (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] C)) → R)
        (Algebra.linearMap R (FractionRing R)) (IsFractionRing.injective R (FractionRing R))
      have h3 : (1 : R) ⊗ₜ[R] x = 0 := by
        apply h2
        simpa using h1
      simpa using congrArg (TensorProduct.lid R _) h3
    exact Module.Free.of_equiv (LinearEquiv.ofBijective g ⟨hg', hg⟩)

lemma rank_coker {R F U V : Type} [CommRing R] [Field F] [Algebra R F] [AddCommGroup U]
    [Module R U] [AddCommGroup V] [Module R V] [Module.Finite R V] (f : U →ₗ[R] V) :
    Module.finrank F (F ⊗[R] (V ⧸ LinearMap.range f)) +
      Module.finrank F (LinearMap.range (f.baseChange F)) = Module.finrank F (F ⊗[R] V) := by
  have hs : Function.Surjective ((LinearMap.range f).mkQ.baseChange F) :=
    LinearMap.lTensor_surjective _ (Submodule.mkQ_surjective _)
  have hex : Function.Exact (f.baseChange F) ((LinearMap.range f).mkQ.baseChange F) :=
    lTensor_exact F (LinearMap.exact_map_mkQ_range f) (Submodule.mkQ_surjective _)
  rw [← LinearMap.finrank_range_add_finrank_ker ((LinearMap.range f).mkQ.baseChange F),
    LinearMap.range_eq_top.2 hs, finrank_top, hex.linearMap_ker_eq]

lemma rank_coh {F U V W : Type} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] [Module.Finite F V]
    (d : U →ₗ[F] V) (e : V →ₗ[F] W) (h : e ∘ₗ d = 0) :
    Module.finrank F (Coh d e) + Module.finrank F (LinearMap.range d) +
      Module.finrank F (LinearMap.range e) = Module.finrank F V := by
  have hle : LinearMap.range d ≤ LinearMap.ker e := LinearMap.range_le_ker_iff.2 h
  have h1 := Submodule.finrank_quotient_add_finrank
    (Submodule.comap (LinearMap.ker e).subtype (LinearMap.range d))
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker e
  show Module.finrank F (↥(LinearMap.ker e) ⧸ _) + _ + _ = _
  omega

lemma exists_reg {R U V : Type} [CommRing R] [AddCommGroup U]
    [Module R U] [AddCommGroup V] [Module R V] [Module.Projective R V] (f : U →ₗ[R] V)
    [Module.Projective R (V ⧸ LinearMap.range f)] : ∃ t : V →ₗ[R] U, ∀ u, f (t (f u)) = f u := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (LinearMap.range f).mkQ LinearMap.id
    (Submodule.mkQ_surjective _)
  have hσ' : ∀ x, (LinearMap.range f).mkQ (σ x) = x := fun x => LinearMap.congr_fun hσ x
  let p : V →ₗ[R] LinearMap.range f :=
    (LinearMap.id - σ ∘ₗ (LinearMap.range f).mkQ).codRestrict _ (fun v => by
      refine (Submodule.Quotient.mk_eq_zero _).1 ?_
      show (LinearMap.range f).mkQ (v - σ ((LinearMap.range f).mkQ v)) = 0
      rw [map_sub, hσ', sub_self])
  obtain ⟨t, ht⟩ := Module.projective_lifting_property f.rangeRestrict p
    f.surjective_rangeRestrict
  refine ⟨t, fun u => ?_⟩
  have h1 : f (t (f u)) = f u - σ ((LinearMap.range f).mkQ (f u)) :=
    congrArg Subtype.val (LinearMap.congr_fun ht (f u))
  have h2 : (LinearMap.range f).mkQ (f u) = 0 := by simp
  rw [h1, h2, map_zero, sub_zero]

section
variable {R U V W : Type} [CommRing R] [AddCommGroup U] [Module R U] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] (d : U →ₗ[R] V) (e : V →ₗ[R] W)

lemma exists_split (h : ∀ u, e (d u) = 0) (t : V →ₗ[R] U) (s : W →ₗ[R] V)
    (ht : ∀ u, d (t (d u)) = d u) (hs : ∀ v, e (s (e v)) = e v) :
    ∃ (i : Coh d e →ₗ[R] V) (p : V →ₗ[R] Coh d e), (∀ x, p (i x) = x) ∧
      (∀ v, i (p v) = (v - s (e v)) - d (t (v - s (e v)))) ∧
      (∀ z : LinearMap.ker e, i (Submodule.Quotient.mk z) = z - d (t z)) := by
  let i : Coh d e →ₗ[R] V := Submodule.liftQ _
    ((LinearMap.id - d ∘ₗ t) ∘ₗ (LinearMap.ker e).subtype) (by
      rintro ⟨z, hz⟩ ⟨u, hu⟩
      have hu' : d u = z := hu
      subst hu'
      simp [ht])
  let q : V →ₗ[R] LinearMap.ker e := (LinearMap.id - s ∘ₗ e).codRestrict _ (fun v => by simp [hs])
  let p : V →ₗ[R] Coh d e := (Submodule.mkQ _) ∘ₗ q
  have hi : ∀ z : LinearMap.ker e, i (Submodule.Quotient.mk z) = z - d (t z) := fun z => rfl
  refine ⟨i, p, fun x => ?_, fun v => rfl, hi⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [hi]
  refine (Submodule.Quotient.eq _).2 ⟨-t z, ?_⟩
  have hz : e z = 0 := z.2
  show d (-t z) = ((z : V) - d (t z) - s (e (z - d (t z)))) - z
  simp [h, hz]
end

end OMA_Helpers

open OMA_Helpers OMA.S_mo_505947 in
theorem OMA.solution : type_of% @OMA.S_mo_505947.main := by
  intro R _ _ _ a b c d e hed hconst
  have hbc : ∀ (A : Type) [CommRing A] [Algebra R A],
      e.baseChange A ∘ₗ d.baseChange A = 0 := by
    intro A _ _
    rw [← LinearMap.baseChange_comp, hed, LinearMap.baseChange_zero]
  have hv : ∀ (F : Type) [Field F] [Algebra R F] (n : ℕ),
      Module.finrank F (F ⊗[R] (Fin n → R)) = n := by
    intro F _ _ n
    rw [Module.finrank_baseChange, Module.finrank_fin_fun]
  have k1 := rank_coh _ _ (hbc (IsLocalRing.ResidueField R))
  have k2 := rank_coh _ _ (hbc (FractionRing R))
  have d1 := rank_coker (F := IsLocalRing.ResidueField R) d
  have d2 := rank_coker (F := FractionRing R) d
  have e1 := rank_coker (F := IsLocalRing.ResidueField R) e
  have e2 := rank_coker (F := FractionRing R) e
  rw [hv] at k1 k2 d1 d2 e1 e2
  obtain ⟨ld, fd⟩ := free_of_rank (R := R) (C := (Fin b → R) ⧸ LinearMap.range d)
  obtain ⟨le, fe⟩ := free_of_rank (R := R) (C := (Fin c → R) ⧸ LinearMap.range e)
  have := fd (by omega)
  have := fe (by omega)
  clear k1 k2 d1 d2 e1 e2 ld fd le fe hconst
  obtain ⟨t, ht⟩ := exists_reg d
  obtain ⟨s, hs⟩ := exists_reg e
  obtain ⟨i, p, hpi, hip, hi⟩ := exists_split d e (fun u => LinearMap.congr_fun hed u) t s ht hs
  have hproj : Module.Projective R (Coh d e) :=
    Module.Projective.of_split i p (LinearMap.ext hpi)
  have hfin : Module.Finite R (Coh d e) := Module.Finite.of_surjective p (fun x => ⟨i x, hpi x⟩)
  have hfree : Module.Free R (Coh d e) := Module.free_of_flat_of_isLocalRing
  have key : ∀ (A : Type) [CommRing A] [Algebra R A],
      ∃ φ : A ⊗[R] Coh d e ≃ₗ[A] Coh (d.baseChange A) (e.baseChange A),
        ∀ (z : LinearMap.ker e)
          (h : (1 : A) ⊗ₜ[R] (z : Fin b → R) ∈ LinearMap.ker (e.baseChange A)),
          φ (1 ⊗ₜ Submodule.Quotient.mk z) =
            Submodule.Quotient.mk ⟨(1 : A) ⊗ₜ (z : Fin b → R), h⟩ := by
    intro A _ _
    have ht' : ∀ u, d.baseChange A (t.baseChange A (d.baseChange A u)) = d.baseChange A u := by
      intro u
      have : d ∘ₗ t ∘ₗ d = d := LinearMap.ext ht
      have := LinearMap.congr_fun (congrArg (LinearMap.baseChange A) this) u
      simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply] using this
    have hs' : ∀ u, e.baseChange A (s.baseChange A (e.baseChange A u)) = e.baseChange A u := by
      intro u
      have : e ∘ₗ s ∘ₗ e = e := LinearMap.ext hs
      have := LinearMap.congr_fun (congrArg (LinearMap.baseChange A) this) u
      simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply] using this
    obtain ⟨i', p', hpi', hip', hi'⟩ := exists_split (d.baseChange A) (e.baseChange A)
      (fun u => LinearMap.congr_fun (hbc A) u) _ _ ht' hs'
    have hpiA : ∀ x, p.baseChange A (i.baseChange A x) = x := by
      intro x
      have : p ∘ₗ i = LinearMap.id := LinearMap.ext hpi
      have := LinearMap.congr_fun (congrArg (LinearMap.baseChange A) this) x
      simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply, LinearMap.baseChange_id,
        LinearMap.id_apply] using this
    have hipA : ∀ v, i.baseChange A (p.baseChange A v) = i' (p' v) := by
      intro v
      have : i ∘ₗ p = (LinearMap.id - s ∘ₗ e) - d ∘ₗ t ∘ₗ (LinearMap.id - s ∘ₗ e) :=
        LinearMap.ext hip
      have := LinearMap.congr_fun (congrArg (LinearMap.baseChange A) this) v
      rw [hip']
      simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply, LinearMap.baseChange_id,
        LinearMap.id_apply, LinearMap.baseChange_sub, LinearMap.sub_apply] using this
    refine ⟨LinearEquiv.ofLinear (p' ∘ₗ i.baseChange A) (p.baseChange A ∘ₗ i') ?_ ?_, ?_⟩
    · refine LinearMap.ext fun x => ?_
      show p' (i.baseChange A (p.baseChange A (i' x))) = x
      rw [hipA, hpi', hpi']
    · refine LinearMap.ext fun x => ?_
      show p.baseChange A (i' (p' (i.baseChange A x))) = x
      rw [← hipA, hpiA, hpiA]
    · intro z h
      show p' (i.baseChange A (1 ⊗ₜ Submodule.Quotient.mk z)) = _
      rw [← hpi' (Submodule.Quotient.mk ⟨(1 : A) ⊗ₜ (z : Fin b → R), h⟩), hi',
        LinearMap.baseChange_tmul, hi, tmul_sub]
      rfl
  refine ⟨hfree, ?_, key⟩
  obtain ⟨φ, -⟩ := key (IsLocalRing.ResidueField R)
  rw [← φ.finrank_eq, Module.finrank_baseChange]
