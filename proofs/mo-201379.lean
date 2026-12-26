import OMAStatements.S_mo_201379
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Triangulated.Triangulated
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Disproof of MO 201379: Functor of points of a tensor triangulated category

We construct two rigid idempotent-complete symmetric monoidal triangulated categories
`T₁ = FusionCat fusionF5Prod` (the product of two copies of graded `ZMod 5`-vector spaces)
and `T₂ = FusionCat fusionVer5` (the graded Verlinde category `Ver₅` over `ZMod 5` containing
a Fibonacci object `X` with `X ⊗ X ≅ 𝟙 ⊞ X`), together with two non-isomorphic symmetric
monoidal triangulated functors `F = projEmbed 0` and `G = projEmbed 1` from `T₁` to `T₂`.

Over any nontrivial commutative ring `R`, no bounded perfect `R`-complex `K` satisfies
`Q(K ⊗ K) ≅ R[0] ⊞ Q(K)` in `DerivedCategory (ModuleCat.{0} R)` (detected via base change
to a residue field `κ = R ⧸ m` and the Euler characteristic parity obstruction
`χ² = 1 + χ` in `ℤ`), so `T₂` admits no `R`-points. Over a zero ring `R`, `DerivedCategory`
is zero so `F ⋙ P ≅ G ⋙ P` trivially. Hence `F` and `G` induce identical maps on all
`R`-points without being naturally isomorphic.
-/

open CategoryTheory Limits Pretriangulated Preadditive ZeroObject

noncomputable section

namespace ModA

open MonoidalCategory OMA.S_mo_201379

private def signZ (n : ℤ) : ℤ :=
  if Even n then 1 else -1

private lemma signZ_zero : signZ 0 = 1 := by
  simp [signZ]

private lemma signZ_add_one (n : ℤ) : signZ (n + 1) = -signZ n := by
  unfold signZ
  by_cases h : Even n
  · have h1 : ¬ Even (n + 1) := by rw [Int.even_add]; simp [h]
    simp [h, h1]
  · have h1 : Even (n + 1) := by rw [Int.even_add]; simp [h]
    simp [h, h1]

private lemma signZ_add (p q : ℤ) : signZ (p + q) = signZ p * signZ q := by
  unfold signZ
  by_cases hp : Even p <;> by_cases hq : Even q
  · have : Even (p + q) := by rw [Int.even_add]; simp [hp, hq]
    simp [hp, hq, this]
  · have : ¬ Even (p + q) := by rw [Int.even_add]; simp [hp, hq]
    simp [hp, hq, this]
  · have : ¬ Even (p + q) := by rw [Int.even_add]; simp [hp, hq]
    simp [hp, hq, this]
  · have : Even (p + q) := by rw [Int.even_add]; simp [hp, hq]
    simp [hp, hq, this]

private lemma sum_Icc_sub_pred (g : ℤ → ℤ) (A B : ℤ) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Icc A B, (g n - g (n - 1)) = g B - g (A - 1) := by
  have hlen : ∃ k : ℕ, B = A + (k : ℤ) := ⟨(B - A).toNat, by omega⟩
  obtain ⟨k, rfl⟩ := hlen
  clear hAB
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc A (A + ((k + 1 : ℕ) : ℤ)) =
        insert (A + ((k + 1 : ℕ) : ℤ)) (Finset.Icc A (A + (k : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : A + ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc A (A + (k : ℤ)) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    have hprev : A + ((k + 1 : ℕ) : ℤ) - 1 = A + (k : ℤ) := by push_cast; omega
    rw [hprev]
    ring

private lemma subsingleton_module_of_subsingleton_ring (R : Type*) {M : Type*} [Ring R]
    [Subsingleton R] [AddCommGroup M] [Module R M] : Subsingleton M := by
  refine ⟨fun x y => ?_⟩
  have hz : ∀ z : M, z = 0 := fun z => by
    rw [← one_smul R z, Subsingleton.elim (1 : R) 0, zero_smul]
  rw [hz x, hz y]

private lemma isZero_biprod {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {X Y : C} (hX : IsZero X) (hY : IsZero Y) : IsZero (X ⊞ Y) := by
  refine ⟨fun Z => ⟨⟨⟨0⟩, fun f => ?_⟩⟩, fun Z => ⟨⟨⟨0⟩, fun f => ?_⟩⟩⟩
  · apply Limits.biprod.hom_ext'
    · exact hX.eq_of_src _ _
    · exact hY.eq_of_src _ _
  · apply Limits.biprod.hom_ext
    · exact hX.eq_of_tgt _ _
    · exact hY.eq_of_tgt _ _

/-- Any additive functor preserves binary biproducts explicitly. -/
noncomputable def additiveMapBiprod {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (G : C ⥤ D) [G.Additive] (X Y : C) : G.obj (X ⊞ Y) ≅ G.obj X ⊞ G.obj Y where
  hom := biprod.lift (G.map biprod.fst) (G.map biprod.snd)
  inv := biprod.desc (G.map biprod.inl) (G.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_add, biprod.total, CategoryTheory.Functor.map_id]
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp [← CategoryTheory.Functor.map_comp]
      · simp [← CategoryTheory.Functor.map_comp]
    · apply biprod.hom_ext
      · simp [← CategoryTheory.Functor.map_comp]
      · simp [← CategoryTheory.Functor.map_comp]

private lemma module_projective_of_subsingleton (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Subsingleton M] :
    Module.Projective R M :=
  Module.Projective.of_lifting_property' fun _ _ _ =>
    ⟨0, LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

private lemma module_projective_pi {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Projective R (M i)] :
    Module.Projective R (∀ i : ι, M i) := by
  refine Module.Projective.of_lifting_property' fun {P Q} _ _ _ _ f g hf => ?_
  have hlift : ∀ i : ι, ∃ h : M i →ₗ[R] P, f.comp h = g.comp (LinearMap.single R M i) := fun i =>
    Module.projective_lifting_property f (g.comp (LinearMap.single R M i)) hf
  choose h hh using hlift
  refine ⟨∑ i : ι, (h i).comp (LinearMap.proj (R := R) (φ := M) i), ?_⟩
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply, map_sum]
  have hterm : ∀ i : ι, f (h i (v i)) = g (LinearMap.single R M i (v i)) := fun i => by
    have := LinearMap.congr_fun (hh i) (v i)
    simpa using this
  simp_rw [hterm]
  rw [← map_sum]
  congr 1
  ext j
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    exact Pi.single_eq_of_ne (Ne.symm hij) (v i)
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Zero-ring case: every object of `DerivedCategory (ModuleCat.{0} R)` is zero. -/
private lemma derivedCategory_isZero_of_subsingleton (R : Type) [CommRing R] [Subsingleton R]
    (X : DerivedCategory (ModuleCat.{0} R)) : IsZero X := by
  have e : DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage X) ≅ X :=
    DerivedCategory.Q.objObjPreimageIso X
  have hK : IsZero (DerivedCategory.Q.objPreimage X) := by
    refine ⟨fun L => ⟨⟨⟨0⟩, fun f => ?_⟩⟩, fun L => ⟨⟨⟨0⟩, fun f => ?_⟩⟩⟩
    · apply HomologicalComplex.hom_ext; intro n
      have hsub : Subsingleton ((DerivedCategory.Q.objPreimage X).X n) :=
        subsingleton_module_of_subsingleton_ring R
      exact (ModuleCat.isZero_iff_subsingleton.mpr hsub).eq_of_src _ _
    · apply HomologicalComplex.hom_ext; intro n
      have hsub : Subsingleton ((DerivedCategory.Q.objPreimage X).X n) :=
        subsingleton_module_of_subsingleton_ring R
      exact (ModuleCat.isZero_iff_subsingleton.mpr hsub).eq_of_tgt _ _
  exact (DerivedCategory.Q.map_isZero hK).of_iso e.symm

/-- Any two functors into `DerivedCategory (ModuleCat.{0} R)` for a zero ring are isomorphic. -/
lemma natIso_of_subsingleton (R : Type) [CommRing R] [Subsingleton R]
    {C : Type*} [Category* C]
    (F G : C ⥤ DerivedCategory (ModuleCat.{0} R)) : Nonempty (F ≅ G) :=
  ⟨NatIso.ofComponents
    (fun X => (derivedCategory_isZero_of_subsingleton R (F.obj X)).iso
      (derivedCategory_isZero_of_subsingleton R (G.obj X)))
    (fun {_ _} _ => (derivedCategory_isZero_of_subsingleton R _).eq_of_tgt _ _)⟩

/-- Homotopy equivalence from derived-category isomorphism between K-projective complexes. -/
private lemma nonempty_homotopyEquiv_of_Q_iso {R : Type} [CommRing R]
    {K L : CochainComplex (ModuleCat.{0} R) ℤ} [K.IsKProjective] [L.IsKProjective]
    (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L) :
    Nonempty (HomotopyEquiv K L) := by
  let q := HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)
  have eQh : DerivedCategory.Qh.obj (q.obj K) ≅ DerivedCategory.Qh.obj (q.obj L) :=
    (DerivedCategory.quotientCompQhIso (ModuleCat.{0} R)).symm.app K ≪≫ e ≪≫
      (DerivedCategory.quotientCompQhIso (ModuleCat.{0} R)).app L
  obtain ⟨f, hf⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K (q.obj L)).surjective eQh.hom
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective L (q.obj K)).surjective eQh.inv
  have hfg : f ≫ g = 𝟙 (q.obj K) :=
    (CochainComplex.IsKProjective.Qh_map_bijective K (q.obj K)).injective (by
      rw [CategoryTheory.Functor.map_comp, hf, hg, eQh.hom_inv_id, CategoryTheory.Functor.map_id])
  have hgf : g ≫ f = 𝟙 (q.obj L) :=
    (CochainComplex.IsKProjective.Qh_map_bijective L (q.obj L)).injective (by
      rw [CategoryTheory.Functor.map_comp, hg, hf, eQh.inv_hom_id, CategoryTheory.Functor.map_id])
  obtain ⟨f0, rfl⟩ := q.map_surjective f
  obtain ⟨g0, rfl⟩ := q.map_surjective g
  have h1 : q.map (f0 ≫ g0) = q.map (𝟙 K) := by
    rw [CategoryTheory.Functor.map_comp, hfg, CategoryTheory.Functor.map_id]
  have h2 : q.map (g0 ≫ f0) = q.map (𝟙 L) := by
    rw [CategoryTheory.Functor.map_comp, hgf, CategoryTheory.Functor.map_id]
  exact ⟨{
    hom := f0
    inv := g0
    homotopyHomInvId := HomotopyCategory.homotopyOfEq _ _ h1
    homotopyInvHomId := HomotopyCategory.homotopyOfEq _ _ h2
  }⟩

/-- A `HomotopyEquiv` induces isomorphisms on all homology objects. -/
private lemma homology_iso_of_homotopyEquiv {κ : Type} [Field κ]
    {C₁ C₂ : CochainComplex (ModuleCat.{0} κ) ℤ} (h : HomotopyEquiv C₁ C₂) (n : ℤ) :
    Nonempty (C₁.homology n ≅ C₂.homology n) := by
  refine ⟨{
    hom := HomologicalComplex.homologyMap h.hom n
    inv := HomologicalComplex.homologyMap h.inv n
    hom_inv_id := by
      rw [← HomologicalComplex.homologyMap_comp,
        Homotopy.homologyMap_eq h.homotopyHomInvId n, HomologicalComplex.homologyMap_id]
    inv_hom_id := by
      rw [← HomologicalComplex.homologyMap_comp,
        Homotopy.homologyMap_eq h.homotopyInvHomId n, HomologicalComplex.homologyMap_id]
  }⟩

private lemma finrank_ker_d_eq {κ : Type} [Field κ]
    (C : CochainComplex (ModuleCat.{0} κ) ℤ) (n m₁ m₂ : ℤ) (h : m₁ = m₂) :
    Module.finrank κ (LinearMap.ker (C.d n m₁).hom) =
      Module.finrank κ (LinearMap.ker (C.d n m₂).hom) := by
  subst h; rfl

private lemma finrank_range_d_eq {κ : Type} [Field κ]
    (C : CochainComplex (ModuleCat.{0} κ) ℤ) (m₁ m₂ n₁ n₂ : ℤ) (h1 : m₁ = m₂) (h2 : n₁ = n₂) :
    Module.finrank κ (LinearMap.range (C.d m₁ n₁).hom) =
      Module.finrank κ (LinearMap.range (C.d m₂ n₂).hom) := by
  subst h1; subst h2; rfl

/-- Euler-Poincaré formula for a bounded cochain complex of finite-dimensional `κ`-vector spaces. -/
private lemma eulerChar_eq_homology {κ : Type} [Field κ]
    (C : CochainComplex (ModuleCat.{0} κ) ℤ)
    (A B : ℤ) (hAB : A ≤ B)
    (hsupp : ∀ n : ℤ, (n < A ∨ B < n) → IsZero (C.X n))
    (hfd : ∀ n : ℤ, Module.Finite κ (C.X n)) :
    ∑ n ∈ Finset.Icc A B, signZ n * (Module.finrank κ (C.X n) : ℤ) =
      ∑ n ∈ Finset.Icc A B, signZ n * (Module.finrank κ (C.homology n) : ℤ) := by
  have _ : ∀ n : ℤ, Module.Finite κ (C.X n) := hfd
  let d (n : ℤ) : C.X n →ₗ[κ] C.X (n + 1) := (C.d n (n + 1)).hom
  have hrk : ∀ n : ℤ, (Module.finrank κ (C.X n) : ℤ) =
      (Module.finrank κ (LinearMap.ker (d n)) : ℤ) +
        (Module.finrank κ (LinearMap.range (d n)) : ℤ) := by
    intro n
    have h := LinearMap.finrank_range_add_finrank_ker (d n)
    omega
  have hhom : ∀ n : ℤ, (Module.finrank κ (C.homology n) : ℤ) +
      (Module.finrank κ (LinearMap.range (d (n - 1))) : ℤ) =
      (Module.finrank κ (LinearMap.ker (d n)) : ℤ) := by
    intro n
    let S := C.sc n
    have _ : FiniteDimensional κ S.X₂ := hfd n
    have _ : Module.Finite κ (LinearMap.ker S.g.hom) :=
      FiniteDimensional.finiteDimensional_submodule (LinearMap.ker S.g.hom)
    have hdimH : Module.finrank κ (C.homology n) =
        Module.finrank κ (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
      LinearEquiv.finrank_eq S.moduleCatHomologyIso.toLinearEquiv
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range S.moduleCatToCycles)
    have hsub_inj : Function.Injective (LinearMap.ker S.g.hom).subtype := Subtype.val_injective
    have hmap_eq : (LinearMap.range S.moduleCatToCycles).map (LinearMap.ker S.g.hom).subtype =
        LinearMap.range S.f.hom := by
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨S.moduleCatToCycles x, ⟨x, rfl⟩, rfl⟩
    have hran_cyc : Module.finrank κ (LinearMap.range S.moduleCatToCycles) =
        Module.finrank κ (LinearMap.range S.f.hom) := by
      rw [← hmap_eq]
      exact LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective _ hsub_inj (LinearMap.range S.moduleCatToCycles))
    have hnext : (ComplexShape.up ℤ).next n = n + 1 :=
      ComplexShape.next_eq' (ComplexShape.up ℤ) (rfl : n + 1 = n + 1)
    have hprev : (ComplexShape.up ℤ).prev n = n - 1 :=
      ComplexShape.prev_eq' (ComplexShape.up ℤ) (show n - 1 + 1 = n by omega)
    have hker_eq : Module.finrank κ (LinearMap.ker S.g.hom) =
        Module.finrank κ (LinearMap.ker (d n)) :=
      finrank_ker_d_eq C n ((ComplexShape.up ℤ).next n) (n + 1) hnext
    have hran_eq : Module.finrank κ (LinearMap.range S.f.hom) =
        Module.finrank κ (LinearMap.range (d (n - 1))) :=
      finrank_range_d_eq C ((ComplexShape.up ℤ).prev n) (n - 1) n (n - 1 + 1) hprev (by omega)
    rw [← hdimH, hran_cyc, hker_eq, hran_eq] at hq
    omega
  have hr_zero_left : (Module.finrank κ (LinearMap.range (d (A - 1))) : ℤ) = 0 := by
    have hz : IsZero (C.X (A - 1)) := hsupp (A - 1) (Or.inl (by omega))
    have _ : Subsingleton (C.X (A - 1)) := ModuleCat.isZero_iff_subsingleton.mp hz
    have hbot : LinearMap.range (d (A - 1)) = ⊥ := by
      ext x
      simp only [LinearMap.mem_range, Submodule.mem_bot]
      constructor
      · rintro ⟨y, rfl⟩; rw [Subsingleton.elim y 0, map_zero]
      · rintro rfl; exact ⟨0, map_zero _⟩
    rw [hbot]; simp
  have hr_zero_right : (Module.finrank κ (LinearMap.range (d B)) : ℤ) = 0 := by
    have hz : IsZero (C.X (B + 1)) := hsupp (B + 1) (Or.inr (by omega))
    have _ : Subsingleton (C.X (B + 1)) := ModuleCat.isZero_iff_subsingleton.mp hz
    have hbot : LinearMap.range (d B) = ⊥ := by
      ext x; simp [Subsingleton.elim x 0]
    rw [hbot]; simp
  have hdiff : ∀ n : ℤ,
      signZ n * (Module.finrank κ (C.X n) : ℤ) -
        signZ n * (Module.finrank κ (C.homology n) : ℤ) =
      signZ n * (Module.finrank κ (LinearMap.range (d n)) : ℤ) -
        signZ (n - 1) * (Module.finrank κ (LinearMap.range (d (n - 1))) : ℤ) := by
    intro n
    have h1 := hrk n
    have h2 := hhom n
    have hs : signZ n = -signZ (n - 1) := by
      have := signZ_add_one (n - 1)
      have hsub : n - 1 + 1 = n := by omega
      rw [hsub] at this
      exact this
    rw [h1, ← h2]
    have hs' : signZ (n - 1) = -signZ n := by linarith
    rw [hs']
    ring
  have htel := sum_Icc_sub_pred
    (fun m => signZ m * (Module.finrank κ (LinearMap.range (d m)) : ℤ)) A B hAB
  have hsum : ∑ n ∈ Finset.Icc A B,
      (signZ n * (Module.finrank κ (C.X n) : ℤ) -
        signZ n * (Module.finrank κ (C.homology n) : ℤ)) = 0 := by
    rw [Finset.sum_congr rfl (fun n _ => hdiff n), htel, hr_zero_left, hr_zero_right]
    ring
  rw [Finset.sum_sub_distrib] at hsum
  linarith

private lemma eqToHom_id_comp {C : Type*} [Category* C] {X Y : C} (h : X = X) (f : X ⟶ Y) :
    eqToHom h ≫ f = f := by
  rw [eqToHom_refl, Category.id_comp]

/-- Explicit finite-product isomorphism for degree `n` of `K.tensorObj K` when `K` is
supported in `[a, b]`. -/
private noncomputable def tensorObjX_iso_pi {R : Type} [CommRing R]
    (K : CochainComplex (ModuleCat.{0} R) ℤ) (a b n : ℤ)
    (hsupp : ∀ m : ℤ, (m < a ∨ b < m) → IsZero (K.X m)) :
    (K.tensorObj K).X n ≅
      ModuleCat.of R (∀ i : Finset.Icc a b, (K.X i.1 ⊗ K.X (n - i.1) : ModuleCat.{0} R)) :=
  let fam (i : Finset.Icc a b) : Type := (K.X i.1 ⊗ K.X (n - i.1) : ModuleCat.{0} R)
  let M : ModuleCat.{0} R := ModuleCat.of R (∀ i : Finset.Icc a b, fam i)
  let singleMap (i : Finset.Icc a b) :
      (K.X i.1 ⊗ K.X (n - i.1) : ModuleCat.{0} R) ⟶ M :=
    ModuleCat.ofHom (LinearMap.single R fam i)
  let projMap (i : Finset.Icc a b) :
      M ⟶ (K.X i.1 ⊗ K.X (n - i.1) : ModuleCat.{0} R) :=
    ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fam) i)
  let B := (((curriedTensor (ModuleCat.{0} R)).mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj K
  let homF : (K.tensorObj K).X n ⟶ M :=
    B.totalDesc (fun i₁ i₂ (hi : i₁ + i₂ = n) =>
      if h : i₁ ∈ Finset.Icc a b then
        (eqToHom (by rw [show i₂ = n - i₁ by omega]; rfl)) ≫ singleMap ⟨i₁, h⟩
      else 0)
  let invF : M ⟶ (K.tensorObj K).X n :=
    ∑ i : Finset.Icc a b,
      projMap i ≫ HomologicalComplex.ιTensorObj K K i.1 (n - i.1) n (by omega)
  { hom := homF
    inv := invF
    hom_inv_id := by
      apply GradedObject.mapObj_ext
      rintro ⟨i₁, i₂⟩ (hi : i₁ + i₂ = n)
      change B.ιTotal (ComplexShape.up ℤ) i₁ i₂ n hi ≫ (homF ≫ invF) =
        B.ιTotal (ComplexShape.up ℤ) i₁ i₂ n hi ≫ 𝟙 _
      rw [Category.comp_id, ← Category.assoc]
      dsimp only [homF]
      rw [HomologicalComplex₂.ι_totalDesc]
      by_cases h : i₁ ∈ Finset.Icc a b
      · rw [dif_pos h]
        have hi2 : i₂ = n - i₁ := by omega
        subst hi2
        have htriv :
            (eqToHom (by rw [show n - i₁ = n - i₁ from rfl]; rfl :
              (B.X i₁).X (n - i₁) = K.X i₁ ⊗ K.X (n - i₁)) ≫ singleMap ⟨i₁, h⟩) ≫ invF =
            singleMap ⟨i₁, h⟩ ≫ invF := by
          erw [eqToHom_refl, Category.id_comp]
          rfl
        rw [htriv]
        change singleMap ⟨i₁, h⟩ ≫ invF =
          HomologicalComplex.ιTensorObj K K i₁ (n - i₁) n hi
        dsimp only [invF]
        rw [Preadditive.comp_sum]
        rw [Finset.sum_eq_single (⟨i₁, h⟩ : Finset.Icc a b)]
        · have hsp : singleMap ⟨i₁, h⟩ ≫ projMap ⟨i₁, h⟩ = 𝟙 _ := by
            apply ModuleCat.hom_ext
            refine LinearMap.ext fun x => ?_
            change Pi.single (M := fam) ⟨i₁, h⟩ x ⟨i₁, h⟩ = x
            exact Pi.single_eq_same (M := fam) ⟨i₁, h⟩ x
          rw [← Category.assoc, hsp, Category.id_comp]
        · intro j _ hji
          have hsp : singleMap ⟨i₁, h⟩ ≫ projMap j = 0 := by
            apply ModuleCat.hom_ext
            refine LinearMap.ext fun x => ?_
            change Pi.single (M := fam) ⟨i₁, h⟩ x j = 0
            exact Pi.single_eq_of_ne (M := fam) hji x
          rw [← Category.assoc, hsp, Limits.zero_comp]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [dif_neg h, Limits.zero_comp]
        have hzero1 : IsZero (K.X i₁) := hsupp i₁ (by rw [Finset.mem_Icc] at h; omega)
        have hzero : IsZero ((B.X i₁).X i₂) :=
          ((curriedTensor (ModuleCat.{0} R)).flip.obj (K.X i₂)).map_isZero hzero1
        exact hzero.eq_of_src _ _
    inv_hom_id := by
      dsimp only [invF]
      rw [Preadditive.sum_comp]
      have hterm : ∀ i : Finset.Icc a b,
          (projMap i ≫ HomologicalComplex.ιTensorObj K K i.1 (n - i.1) n (by omega)) ≫ homF =
          projMap i ≫ singleMap i := by
        intro i
        rw [Category.assoc]
        congr 1
        dsimp only [homF]
        have hadd : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
            (i.1, n - i.1) = n := by
          change i.1 + (n - i.1) = n
          omega
        change B.ιTotal (ComplexShape.up ℤ) i.1 (n - i.1) n hadd ≫ _ = _
        rw [HomologicalComplex₂.ι_totalDesc, dif_pos i.2]
        exact eqToHom_id_comp _ _
      simp_rw [hterm]
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun f => funext fun j => ?_
      simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply, Finset.sum_apply,
        projMap, singleMap, ModuleCat.hom_ofHom, LinearMap.proj_apply]
      rw [Finset.sum_eq_single j]
      · exact Pi.single_eq_same (M := fam) j (f j)
      · intro i _ hij; exact Pi.single_eq_of_ne (M := fam) (Ne.symm hij) (f i)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem }

/-- `ModuleCat.extendScalars φ` is an additive functor. -/
private lemma extendScalars_additive {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    (ModuleCat.extendScalars φ).Additive := by
  open scoped ChangeOfRings in
  refine ⟨fun {X Y f g} => ?_⟩
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change (1 : S) ⊗ₜ[R, φ] (f m + g m) = (1 : S) ⊗ₜ[R, φ] f m + (1 : S) ⊗ₜ[R, φ] g m
  exact @TensorProduct.tmul_add R _ _ _ _ _ (Module.compHom S φ) _ (1 : S) (f m) (g m)

/-- `ModuleCat.extendScalars φ` preserves `Module.Finite`. -/
private lemma extendScalars_finite {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : ModuleCat.{0} R) [Module.Finite R M] :
    Module.Finite S ((ModuleCat.extendScalars φ).obj M) := by
  let _ : Algebra R S := φ.toAlgebra
  let e : TensorProduct R S M ≃ₗ[S] ((ModuleCat.extendScalars φ).obj M) :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e

private def piProj {R : Type} [CommRing R] {ι : Type} (N : ι → ModuleCat.{0} R) (i : ι) :
    ModuleCat.of R (∀ j, N j) ⟶ N i :=
  ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun j => (N j : Type)) i)

private def piSingle {R : Type} [CommRing R] {ι : Type} [DecidableEq ι]
    (N : ι → ModuleCat.{0} R) (i : ι) :
    N i ⟶ ModuleCat.of R (∀ j, N j) :=
  ModuleCat.ofHom (LinearMap.single R (fun j => (N j : Type)) i)

private lemma piSingle_comp_piProj_same {R : Type} [CommRing R] {ι : Type} [DecidableEq ι]
    (N : ι → ModuleCat.{0} R) (i : ι) :
    piSingle N i ≫ piProj N i = 𝟙 (N i) := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  change Pi.single (M := fun j => (N j : Type)) i x i = x
  exact Pi.single_eq_same (M := fun j => (N j : Type)) i x

private lemma piSingle_comp_piProj_ne {R : Type} [CommRing R] {ι : Type} [DecidableEq ι]
    (N : ι → ModuleCat.{0} R) {i j : ι} (h : j ≠ i) :
    piSingle N i ≫ piProj N j = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  change Pi.single (M := fun j => (N j : Type)) i x j = 0
  exact Pi.single_eq_of_ne (M := fun j => (N j : Type)) h x

private lemma sum_piProj_comp_piSingle {R : Type} [CommRing R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (N : ι → ModuleCat.{0} R) :
    (∑ i : ι, piProj N i ≫ piSingle N i) = 𝟙 (ModuleCat.of R (∀ j, N j)) := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun f => funext fun j => ?_
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · exact Pi.single_eq_same (M := fun j => (N j : Type)) j (f j)
  · intro i _ hij
    exact Pi.single_eq_of_ne (M := fun j => (N j : Type)) (Ne.symm hij) (f i)
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Base change of a finite product of `R`-modules along `R →+* κ` has `finrank` equal to the
sum of `finrank`s of the base-changed factors. -/
private lemma finrank_extendScalars_pi {R κ : Type} [CommRing R] [Field κ] (φ : R →+* κ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → ModuleCat.{0} R)
    [∀ i, Module.Finite κ ((ModuleCat.extendScalars φ).obj (M i))] :
    Module.Finite κ ((ModuleCat.extendScalars φ).obj (ModuleCat.of R (∀ i, M i))) ∧
      Module.finrank κ ((ModuleCat.extendScalars φ).obj (ModuleCat.of R (∀ i, M i))) =
        ∑ i : ι, Module.finrank κ ((ModuleCat.extendScalars φ).obj (M i)) := by
  let F := ModuleCat.extendScalars φ
  have _ : F.Additive := extendScalars_additive φ
  let N : ι → ModuleCat.{0} κ := fun i => F.obj (M i)
  let target : ModuleCat.{0} κ := ModuleCat.of κ (∀ i : ι, N i)
  have e : F.obj (ModuleCat.of R (∀ j, M j)) ≅ target :=
    { hom := ∑ i : ι, F.map (piProj M i) ≫ piSingle N i
      inv := ∑ i : ι, piProj N i ≫ F.map (piSingle M i)
      hom_inv_id := by
        rw [Preadditive.sum_comp]
        have h1 : ∀ i : ι,
            (F.map (piProj M i) ≫ piSingle N i) ≫ ∑ j : ι, piProj N j ≫ F.map (piSingle M j) =
            F.map (piProj M i ≫ piSingle M i) := by
          intro i
          rw [Preadditive.comp_sum, Finset.sum_eq_single i]
          · rw [Category.assoc, ← Category.assoc (piSingle N i), piSingle_comp_piProj_same,
              Category.id_comp, ← CategoryTheory.Functor.map_comp]
          · intro j _ hji
            rw [Category.assoc, ← Category.assoc (piSingle N i), piSingle_comp_piProj_ne N hji,
              Limits.zero_comp, Limits.comp_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [h1]
        rw [← CategoryTheory.Functor.map_sum, sum_piProj_comp_piSingle,
          CategoryTheory.Functor.map_id]
      inv_hom_id := by
        rw [Preadditive.sum_comp]
        have h1 : ∀ i : ι,
            (piProj N i ≫ F.map (piSingle M i)) ≫ ∑ j : ι, F.map (piProj M j) ≫ piSingle N j =
            piProj N i ≫ piSingle N i := by
          intro i
          rw [Preadditive.comp_sum, Finset.sum_eq_single i]
          · rw [Category.assoc, ← Category.assoc (F.map _), ← CategoryTheory.Functor.map_comp,
              piSingle_comp_piProj_same, CategoryTheory.Functor.map_id, Category.id_comp]
          · intro j _ hji
            rw [Category.assoc, ← Category.assoc (F.map _), ← CategoryTheory.Functor.map_comp,
              piSingle_comp_piProj_ne M hji, CategoryTheory.Functor.map_zero, Limits.zero_comp,
              Limits.comp_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [h1]
        exact sum_piProj_comp_piSingle N }
  have _ : Module.Finite κ target := inferInstance
  refine ⟨Module.Finite.equiv e.symm.toLinearEquiv, ?_⟩
  rw [LinearEquiv.finrank_eq e.toLinearEquiv]
  exact Module.finrank_pi_fintype κ

/-- Main obstruction: over any nontrivial commutative ring `R`, no perfect complex `K`
satisfies `Q(K ⊗ K) ≅ R[0] ⊞ Q(K)` in `DerivedCategory (ModuleCat.{0} R)`. -/
lemma not_iso_tensor_self_biprod_unit
    (R : Type) [CommRing R] [Nontrivial R]
    (K : CochainComplex (ModuleCat.{0} R) ℤ) (hK : IsPerfectComplex R K)
    (e : DerivedCategory.Q.obj (K.tensorObj K) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R) ⊞
        DerivedCategory.Q.obj K) : False := by
  obtain ⟨⟨a, b, hsupp⟩, hfp⟩ := hK
  let b' := max a b
  have hsupp' : ∀ n : ℤ, (n < a ∨ b' < n) → IsZero (K.X n) := by
    intro n hn
    apply hsupp n
    rcases hn with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (lt_of_le_of_lt (le_max_right a b) h2)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have _ : m.IsMaximal := hm
  let κ := R ⧸ m
  let _ : Field κ := Ideal.Quotient.field m
  let φ : R →+* κ := Ideal.Quotient.mk m
  let F := ModuleCat.extendScalars φ
  have _ : F.Additive := extendScalars_additive φ
  let S0 : CochainComplex (ModuleCat.{0} R) ℤ :=
    (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj (ModuleCat.of R R)
  let L₁ : CochainComplex (ModuleCat.{0} R) ℤ := K.tensorObj K
  let L₂ : CochainComplex (ModuleCat.{0} R) ℤ := S0 ⊞ K
  have hK_proj : ∀ n : ℤ, Module.Projective R (K.X n) := fun n => (hfp n).2
  have hL1_supp : ∀ n : ℤ, (n < 2 * a ∨ 2 * b' < n) → IsZero (L₁.X n) := by
    intro n hn
    have ePi := tensorObjX_iso_pi K a b' n hsupp'
    have hzeroPi : IsZero (ModuleCat.of R
        (∀ i : Finset.Icc a b', (K.X i.1 ⊗ K.X (n - i.1) : ModuleCat.{0} R))) := by
      rw [ModuleCat.isZero_iff_subsingleton]
      refine ⟨fun f g => funext fun i => ?_⟩
      have hi := Finset.mem_Icc.mp i.2
      have hni : n - i.1 < a ∨ b' < n - i.1 := by omega
      have hz : IsZero (K.X (n - i.1)) := hsupp' (n - i.1) hni
      have hzT : IsZero (K.X i.1 ⊗ K.X (n - i.1)) :=
        ((curriedTensor (ModuleCat.{0} R)).obj (K.X i.1)).map_isZero hz
      have _ : Subsingleton (K.X i.1 ⊗ K.X (n - i.1) : ModuleCat.{0} R) :=
        ModuleCat.isZero_iff_subsingleton.mp hzT
      exact Subsingleton.elim _ _
    exact hzeroPi.of_iso ePi
  have _ : L₁.IsStrictlyLE (2 * b') := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro n hn
    exact hL1_supp n (Or.inr hn)
  have _ : ∀ n : ℤ, CategoryTheory.Projective (L₁.X n) := by
    intro n
    have ePi := tensorObjX_iso_pi K a b' n hsupp'
    have _ : ∀ i : Finset.Icc a b',
        Module.Projective R (K.X i.1 ⊗ K.X (n - i.1) : ModuleCat.{0} R) := fun i => by
      have _ := hK_proj i.1
      have _ := hK_proj (n - i.1)
      exact Module.Projective.tensorProduct
    have _ : Module.Projective R
        (∀ i : Finset.Icc a b', (K.X i.1 ⊗ K.X (n - i.1) : ModuleCat.{0} R)) :=
      module_projective_pi (fun i : Finset.Icc a b' => (K.X i.1 ⊗ K.X (n - i.1) : ModuleCat.{0} R))
    exact CategoryTheory.Projective.of_iso ePi.symm inferInstance
  have _ : L₁.IsKProjective := CochainComplex.isKProjective_of_projective L₁ (2 * b')
  have hS0_supp : ∀ n : ℤ, n ≠ 0 → IsZero (S0.X n) := fun n hn =>
    HomologicalComplex.isZero_single_obj_X _ _ _ _ hn
  have _ : L₂.IsStrictlyLE (max 0 b') := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro n hn
    have h1 : IsZero (S0.X n) := hS0_supp n (by omega)
    have h2 : IsZero (K.X n) := hsupp' n (Or.inr (by omega))
    have eB : L₂.X n ≅ S0.X n ⊞ K.X n :=
      (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n).mapBiprod S0 K
    exact (isZero_biprod h1 h2).of_iso eB
  have _ : ∀ n : ℤ, CategoryTheory.Projective (L₂.X n) := by
    intro n
    have eB : L₂.X n ≅ S0.X n ⊞ K.X n :=
      (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n).mapBiprod S0 K
    have _ : CategoryTheory.Projective (S0.X n) := by
      by_cases hn : n = 0
      · subst hn
        have e0 : S0.X 0 ≅ ModuleCat.of R R :=
          HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R R)
        exact CategoryTheory.Projective.of_iso e0.symm inferInstance
      · have _ : Subsingleton (S0.X n) := ModuleCat.isZero_iff_subsingleton.mp (hS0_supp n hn)
        have _ : Module.Projective R (S0.X n) := module_projective_of_subsingleton R (S0.X n)
        infer_instance
    have _ := hK_proj n
    exact CategoryTheory.Projective.of_iso eB.symm inferInstance
  have _ : L₂.IsKProjective := CochainComplex.isKProjective_of_projective L₂ (max 0 b')
  have eQL : DerivedCategory.Q.obj L₁ ≅ DerivedCategory.Q.obj L₂ :=
    e ≪≫ (additiveMapBiprod DerivedCategory.Q S0 K).symm
  obtain ⟨heq⟩ := nonempty_homotopyEquiv_of_Q_iso eQL
  let FC := F.mapHomologicalComplex (ComplexShape.up ℤ)
  have heqK : HomotopyEquiv (FC.obj L₁) (FC.obj L₂) := F.mapHomotopyEquiv heq
  let A : ℤ := min 0 (min a (2 * a))
  let B : ℤ := max 0 (max b' (2 * b'))
  have hAB : A ≤ B := le_trans (min_le_left _ _) (le_max_left _ _)
  have hFK_fd : ∀ n : ℤ, Module.Finite κ (F.obj (K.X n)) := fun n => by
    have _ : Module.Finite R (K.X n) := (hfp n).1
    exact extendScalars_finite φ (K.X n)
  have hFL1_dim : ∀ n : ℤ,
      Module.Finite κ ((FC.obj L₁).X n) ∧
        Module.finrank κ ((FC.obj L₁).X n) =
          ∑ i ∈ Finset.Icc a b',
            Module.finrank κ (F.obj (K.X i)) * Module.finrank κ (F.obj (K.X (n - i))) := by
    intro n
    have ePi := tensorObjX_iso_pi K a b' n hsupp'
    have eFPi : (FC.obj L₁).X n ≅
        F.obj (ModuleCat.of R
          (∀ i : Finset.Icc a b', (K.X i.1 ⊗ K.X (n - i.1) : ModuleCat.{0} R))) :=
      F.mapIso ePi
    have hFT_dim : ∀ i : Finset.Icc a b',
        Module.Finite κ (F.obj (K.X i.1 ⊗ K.X (n - i.1))) ∧
          Module.finrank κ (F.obj (K.X i.1 ⊗ K.X (n - i.1))) =
            Module.finrank κ (F.obj (K.X i.1)) * Module.finrank κ (F.obj (K.X (n - i.1))) := by
      intro i
      have eT : F.obj (K.X i.1 ⊗ K.X (n - i.1)) ≅ F.obj (K.X i.1) ⊗ F.obj (K.X (n - i.1)) :=
        (Functor.Monoidal.μIso F (K.X i.1) (K.X (n - i.1))).symm
      have _ := hFK_fd i.1
      have _ := hFK_fd (n - i.1)
      have _ : Module.Finite κ (F.obj (K.X i.1) ⊗ F.obj (K.X (n - i.1)) : ModuleCat.{0} κ) :=
        Module.Finite.tensorProduct κ _ _
      refine ⟨Module.Finite.equiv eT.symm.toLinearEquiv, ?_⟩
      rw [LinearEquiv.finrank_eq eT.toLinearEquiv]
      exact Module.finrank_tensorProduct
    have _ : ∀ i : Finset.Icc a b', Module.Finite κ (F.obj (K.X i.1 ⊗ K.X (n - i.1))) :=
      fun i => (hFT_dim i).1
    obtain ⟨_, hfrPi⟩ := finrank_extendScalars_pi φ
      (fun i : Finset.Icc a b' => (K.X i.1 ⊗ K.X (n - i.1) : ModuleCat.{0} R))
    refine ⟨Module.Finite.equiv eFPi.symm.toLinearEquiv, ?_⟩
    rw [LinearEquiv.finrank_eq eFPi.toLinearEquiv, hfrPi]
    have hcongr : (∑ i : Finset.Icc a b', Module.finrank κ (F.obj (K.X i.1 ⊗ K.X (n - i.1)))) =
        ∑ i : Finset.Icc a b',
          Module.finrank κ (F.obj (K.X i.1)) * Module.finrank κ (F.obj (K.X (n - i.1))) :=
      Finset.sum_congr rfl (fun i _ => (hFT_dim i).2)
    rw [hcongr]
    exact Finset.sum_coe_sort (Finset.Icc a b')
      (fun i => Module.finrank κ (F.obj (K.X i)) * Module.finrank κ (F.obj (K.X (n - i))))
  have hFL2_dim : ∀ n : ℤ,
      Module.Finite κ ((FC.obj L₂).X n) ∧
        Module.finrank κ ((FC.obj L₂).X n) =
          (if n = 0 then 1 else 0) + Module.finrank κ (F.obj (K.X n)) := by
    intro n
    have eB : (FC.obj L₂).X n ≅ F.obj (S0.X n) ⊞ F.obj (K.X n) :=
      F.mapIso ((HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n).mapBiprod S0 K) ≪≫
        additiveMapBiprod F (S0.X n) (K.X n)
    have eBProd : F.obj (S0.X n) ⊞ F.obj (K.X n) ≅
        ModuleCat.of κ (F.obj (S0.X n) × F.obj (K.X n)) :=
      ModuleCat.biprodIsoProd (F.obj (S0.X n)) (F.obj (K.X n))
    have eAll := eB ≪≫ eBProd
    have hS0_dim : Module.Finite κ (F.obj (S0.X n)) ∧
        Module.finrank κ (F.obj (S0.X n)) = if n = 0 then 1 else 0 := by
      by_cases hn : n = 0
      · subst hn
        have e0 : F.obj (S0.X 0) ≅ ModuleCat.of κ κ :=
          F.mapIso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R R)) ≪≫
            (Functor.Monoidal.εIso F).symm
        refine ⟨Module.Finite.equiv e0.symm.toLinearEquiv, ?_⟩
        rw [LinearEquiv.finrank_eq e0.toLinearEquiv]
        simp
      · have hz : IsZero (F.obj (S0.X n)) := F.map_isZero (hS0_supp n hn)
        have _ : Subsingleton (F.obj (S0.X n)) := ModuleCat.isZero_iff_subsingleton.mp hz
        refine ⟨inferInstance, ?_⟩
        simp [hn, Module.finrank_zero_of_subsingleton]
    have _ := hS0_dim.1
    have _ := hFK_fd n
    refine ⟨Module.Finite.equiv eAll.symm.toLinearEquiv, ?_⟩
    rw [LinearEquiv.finrank_eq eAll.toLinearEquiv, Module.finrank_prod, hS0_dim.2]
  have hFL1_supp : ∀ n : ℤ, (n < A ∨ B < n) → IsZero ((FC.obj L₁).X n) := by
    intro n hn
    apply F.map_isZero
    apply hL1_supp n
    rcases hn with h1 | h2
    · exact Or.inl (lt_of_lt_of_le h1 (le_trans (min_le_right _ _) (min_le_right _ _)))
    · exact Or.inr (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) h2)
  have hFL2_supp : ∀ n : ℤ, (n < A ∨ B < n) → IsZero ((FC.obj L₂).X n) := by
    intro n hn
    apply F.map_isZero
    have eB : L₂.X n ≅ S0.X n ⊞ K.X n :=
      (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n).mapBiprod S0 K
    have h1 : IsZero (S0.X n) := hS0_supp n (by
      rcases hn with h1 | h2
      · have : A ≤ 0 := min_le_left _ _; omega
      · have : 0 ≤ B := le_max_left _ _; omega)
    have h2 : IsZero (K.X n) := hsupp' n (by
      rcases hn with h1 | h2
      · exact Or.inl (lt_of_lt_of_le h1 (le_trans (min_le_right _ _) (min_le_left _ _)))
      · exact Or.inr (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) h2))
    exact (isZero_biprod h1 h2).of_iso eB
  have hχ_eq :
      ∑ n ∈ Finset.Icc A B, signZ n * (Module.finrank κ ((FC.obj L₁).X n) : ℤ) =
        ∑ n ∈ Finset.Icc A B, signZ n * (Module.finrank κ ((FC.obj L₂).X n) : ℤ) := by
    rw [eulerChar_eq_homology (FC.obj L₁) A B hAB hFL1_supp (fun n => (hFL1_dim n).1),
      eulerChar_eq_homology (FC.obj L₂) A B hAB hFL2_supp (fun n => (hFL2_dim n).1)]
    refine Finset.sum_congr rfl fun n _ => ?_
    obtain ⟨eh⟩ := homology_iso_of_homotopyEquiv heqK n
    rw [LinearEquiv.finrank_eq eh.toLinearEquiv]
  let χ : ℤ := ∑ i ∈ Finset.Icc a b', signZ i * (Module.finrank κ (F.obj (K.X i)) : ℤ)
  have hFK_zero : ∀ m : ℤ, m ∉ Finset.Icc a b' → (Module.finrank κ (F.obj (K.X m)) : ℤ) = 0 := by
    intro m hm
    have hz : IsZero (F.obj (K.X m)) :=
      F.map_isZero (hsupp' m (by rw [Finset.mem_Icc] at hm; omega))
    have _ : Subsingleton (F.obj (K.X m)) := ModuleCat.isZero_iff_subsingleton.mp hz
    simp [Module.finrank_zero_of_subsingleton]
  have hRHS :
      ∑ n ∈ Finset.Icc A B, signZ n * (Module.finrank κ ((FC.obj L₂).X n) : ℤ) = 1 + χ := by
    have h1 : ∀ n ∈ Finset.Icc A B,
        signZ n * (Module.finrank κ ((FC.obj L₂).X n) : ℤ) =
          (if n = 0 then (1 : ℤ) else 0) + signZ n * (Module.finrank κ (F.obj (K.X n)) : ℤ) := by
      intro n _
      rw [(hFL2_dim n).2]
      push_cast
      by_cases hn : n = 0
      · subst hn; simp [signZ_zero]
      · simp [hn]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    have h0mem : (0 : ℤ) ∈ Finset.Icc A B := by
      rw [Finset.mem_Icc]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    have hsum0 : ∑ n ∈ Finset.Icc A B, (if n = 0 then (1 : ℤ) else 0) = 1 := by
      simp [h0mem]
    have hsub : Finset.Icc a b' ⊆ Finset.Icc A B := by
      intro x hx
      rw [Finset.mem_Icc] at hx ⊢
      exact ⟨le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) hx.1,
        le_trans hx.2 (le_trans (le_max_left _ _) (le_max_right _ _))⟩
    have hsumK : ∑ n ∈ Finset.Icc A B, signZ n * (Module.finrank κ (F.obj (K.X n)) : ℤ) = χ := by
      symm
      apply Finset.sum_subset hsub
      intro x _ hx
      rw [hFK_zero x hx, mul_zero]
    rw [hsum0, hsumK]
  have hLHS :
      ∑ n ∈ Finset.Icc A B, signZ n * (Module.finrank κ ((FC.obj L₁).X n) : ℤ) = χ * χ := by
    have h1 : ∀ n ∈ Finset.Icc A B,
        signZ n * (Module.finrank κ ((FC.obj L₁).X n) : ℤ) =
          ∑ i ∈ Finset.Icc a b',
            (signZ i * (Module.finrank κ (F.obj (K.X i)) : ℤ)) *
              (signZ (n - i) * (Module.finrank κ (F.obj (K.X (n - i))) : ℤ)) := by
      intro n _
      rw [(hFL1_dim n).2]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : signZ n = signZ i * signZ (n - i) := by
        rw [← signZ_add, add_sub_cancel]
      rw [hs]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have hinner : ∀ i ∈ Finset.Icc a b',
        ∑ n ∈ Finset.Icc A B,
          (signZ i * (Module.finrank κ (F.obj (K.X i)) : ℤ)) *
            (signZ (n - i) * (Module.finrank κ (F.obj (K.X (n - i))) : ℤ)) =
        (signZ i * (Module.finrank κ (F.obj (K.X i)) : ℤ)) * χ := by
      intro i hi
      rw [← Finset.mul_sum]
      congr 1
      dsimp only [χ]
      have hsub : Finset.Icc (i + a) (i + b') ⊆ Finset.Icc A B := by
        intro x hx
        rw [Finset.mem_Icc] at hi hx ⊢
        have hA2 : A ≤ 2 * a := le_trans (min_le_right _ _) (min_le_right _ _)
        have hB2 : 2 * b' ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
        omega
      rw [← Finset.sum_subset hsub (fun n _ hn => by
        have hni : n - i ∉ Finset.Icc a b' := by
          rw [Finset.mem_Icc] at hn ⊢; omega
        rw [hFK_zero (n - i) hni, mul_zero])]
      refine Finset.sum_bij (fun n _ => n - i) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
      · intro n₁ _ n₂ _ h; omega
      · intro j hj; refine ⟨i + j, ?_, by omega⟩; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro n _; rfl
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  rw [hLHS, hRHS] at hχ_eq
  rcases Int.even_or_odd χ with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk] at hχ_eq
    have : 2 * (2 * k * k - k) = 1 := by linarith
    omega
  · rw [hk] at hχ_eq
    have : 2 * (2 * k * k + k) = 1 := by linarith
    omega

end ModA

namespace ModB

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Every linear map between vector spaces over a field admits a linear section on its range. -/
private lemma exists_linear_section {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) :
    ∃ s : LinearMap.range f →ₗ[K] V, ∀ y : LinearMap.range f, f (s y) = y.1 := by
  have hsurj : Function.Surjective f.rangeRestrict := LinearMap.surjective_rangeRestrict f
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨s, fun y => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hs y)

/-- Objects of `GrVec`: finitely supported `ℤ`-graded dimensions over `ZMod 5`. -/
structure GrVec where
  dim : ℤ →₀ ℕ

namespace GrVec

/-- The degree-`n` finite-dimensional `ZMod 5`-vector space of `X : GrVec`. -/
abbrev V (X : GrVec) (n : ℤ) : Type := Fin (X.dim n) → ZMod 5

/-- Morphisms in `GrVec`: degreewise `ZMod 5`-linear maps. -/
structure Hom (X Y : GrVec) where
  f : ∀ n : ℤ, X.V n →ₗ[ZMod 5] Y.V n

lemma Hom.ext {X Y : GrVec} {g h : Hom X Y} (H : ∀ n, g.f n = h.f n) : g = h := by
  cases g; cases h; congr; funext n; exact H n

instance : Category.{0} GrVec where
  Hom := Hom
  id _ := ⟨fun _ => LinearMap.id⟩
  comp g h := ⟨fun n => (h.f n).comp (g.f n)⟩
  id_comp _ := Hom.ext fun _ => LinearMap.comp_id _
  comp_id _ := Hom.ext fun _ => LinearMap.id_comp _
  assoc _ _ _ := Hom.ext fun _ => rfl

@[simp] lemma id_f (X : GrVec) (n : ℤ) : (𝟙 X : X ⟶ X).f n = LinearMap.id := rfl
@[simp] lemma comp_f {X Y Z : GrVec} (g : X ⟶ Y) (h : Y ⟶ Z) (n : ℤ) :
    (g ≫ h).f n = (h.f n).comp (g.f n) := rfl

instance : Preadditive GrVec where
  homGroup _ _ :=
    { add := fun g h => ⟨fun n => g.f n + h.f n⟩
      zero := ⟨fun _ => 0⟩
      neg := fun g => ⟨fun n => -g.f n⟩
      sub := fun g h => ⟨fun n => g.f n - h.f n⟩
      nsmul := fun k g => ⟨fun n => k • g.f n⟩
      zsmul := fun k g => ⟨fun n => k • g.f n⟩
      add_assoc := fun _ _ _ => Hom.ext fun _ => add_assoc _ _ _
      zero_add := fun _ => Hom.ext fun _ => zero_add _
      add_zero := fun _ => Hom.ext fun _ => add_zero _
      nsmul_zero := fun _ => Hom.ext fun _ => zero_nsmul _
      nsmul_succ := fun _ _ => Hom.ext fun _ => succ_nsmul _ _
      zsmul_zero' := fun _ => Hom.ext fun _ => zero_zsmul _
      zsmul_succ' := fun _ _ => Hom.ext fun _ => SubNegMonoid.zsmul_succ' _ _
      zsmul_neg' := fun _ _ => Hom.ext fun _ => SubNegMonoid.zsmul_neg' _ _
      neg_add_cancel := fun _ => Hom.ext fun _ => neg_add_cancel _
      add_comm := fun _ _ => Hom.ext fun _ => add_comm _ _
      sub_eq_add_neg := fun _ _ => Hom.ext fun _ => sub_eq_add_neg _ _ }
  add_comp _ _ _ _ _ _ := Hom.ext fun _ => LinearMap.comp_add _ _ _
  comp_add _ _ _ _ _ _ := Hom.ext fun _ => LinearMap.add_comp _ _ _

@[simp] lemma zero_f (X Y : GrVec) (n : ℤ) : (0 : X ⟶ Y).f n = 0 := rfl
@[simp] lemma add_f {X Y : GrVec} (g h : X ⟶ Y) (n : ℤ) : (g + h).f n = g.f n + h.f n := rfl
@[simp] lemma neg_f {X Y : GrVec} (g : X ⟶ Y) (n : ℤ) : (-g).f n = -g.f n := rfl
@[simp] lemma sub_f {X Y : GrVec} (g h : X ⟶ Y) (n : ℤ) : (g - h).f n = g.f n - h.f n := rfl

/-- Zero object of `GrVec`. -/
def zeroObj : GrVec := ⟨0⟩

lemma isZero_zeroObj : IsZero zeroObj := by
  refine ⟨fun Y => ⟨⟨⟨0⟩, fun g => Hom.ext fun n => ?_⟩⟩,
    fun Y => ⟨⟨⟨0⟩, fun g => Hom.ext fun n => ?_⟩⟩⟩
  · refine LinearMap.ext fun v => ?_
    have hv : v = 0 := funext fun i => Fin.elim0 i
    rw [hv, map_zero, map_zero]
  · refine LinearMap.ext fun v => funext fun i => Fin.elim0 i

instance : HasZeroObject GrVec := ⟨⟨zeroObj, isZero_zeroObj⟩⟩

/-- Degreewise linear maps for binary biproducts. -/
def sumInl (a b : ℕ) : (Fin a → ZMod 5) →ₗ[ZMod 5] (Fin (a + b) → ZMod 5) where
  toFun v k := match finSumFinEquiv.symm k with
    | Sum.inl i => v i
    | Sum.inr _ => 0
  map_add' v w := funext fun k => by cases h : finSumFinEquiv.symm k <;> simp [h]
  map_smul' r v := funext fun k => by cases h : finSumFinEquiv.symm k <;> simp [h]

def sumInr (a b : ℕ) : (Fin b → ZMod 5) →ₗ[ZMod 5] (Fin (a + b) → ZMod 5) where
  toFun v k := match finSumFinEquiv.symm k with
    | Sum.inl _ => 0
    | Sum.inr j => v j
  map_add' v w := funext fun k => by cases h : finSumFinEquiv.symm k <;> simp [h]
  map_smul' r v := funext fun k => by cases h : finSumFinEquiv.symm k <;> simp [h]

def sumFst (a b : ℕ) : (Fin (a + b) → ZMod 5) →ₗ[ZMod 5] (Fin a → ZMod 5) where
  toFun v i := v (finSumFinEquiv (Sum.inl i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sumSnd (a b : ℕ) : (Fin (a + b) → ZMod 5) →ₗ[ZMod 5] (Fin b → ZMod 5) where
  toFun v j := v (finSumFinEquiv (Sum.inr j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit binary bicone in `GrVec`. -/
def biprodBicone (X Y : GrVec) : BinaryBicone X Y where
  pt := ⟨X.dim + Y.dim⟩
  fst := ⟨fun n => sumFst (X.dim n) (Y.dim n)⟩
  snd := ⟨fun n => sumSnd (X.dim n) (Y.dim n)⟩
  inl := ⟨fun n => sumInl (X.dim n) (Y.dim n)⟩
  inr := ⟨fun n => sumInr (X.dim n) (Y.dim n)⟩
  inl_fst := Hom.ext fun n => LinearMap.ext fun v => funext fun i => by
    change sumInl (X.dim n) (Y.dim n) v (finSumFinEquiv (Sum.inl i)) = v i
    simp [sumInl]
  inl_snd := Hom.ext fun n => LinearMap.ext fun v => funext fun j => by
    change sumInl (X.dim n) (Y.dim n) v (finSumFinEquiv (Sum.inr j)) = 0
    simp [sumInl]
  inr_fst := Hom.ext fun n => LinearMap.ext fun v => funext fun i => by
    change sumInr (X.dim n) (Y.dim n) v (finSumFinEquiv (Sum.inl i)) = 0
    simp [sumInr]
  inr_snd := Hom.ext fun n => LinearMap.ext fun v => funext fun j => by
    change sumInr (X.dim n) (Y.dim n) v (finSumFinEquiv (Sum.inr j)) = v j
    simp [sumInr]

lemma biprodBicone_total (X Y : GrVec) :
    (biprodBicone X Y).fst ≫ (biprodBicone X Y).inl +
      (biprodBicone X Y).snd ≫ (biprodBicone X Y).inr = 𝟙 (biprodBicone X Y).pt := by
  apply Hom.ext; intro n; refine LinearMap.ext fun v => funext fun k => ?_
  let k' : Fin (X.dim n + Y.dim n) := k
  change sumInl (X.dim n) (Y.dim n) (sumFst (X.dim n) (Y.dim n) v) k' +
      sumInr (X.dim n) (Y.dim n) (sumSnd (X.dim n) (Y.dim n) v) k' = v k'
  simp only [sumFst, sumSnd, sumInl, sumInr, LinearMap.coe_mk, AddHom.coe_mk]
  cases h : finSumFinEquiv.symm k' with
  | inl i =>
    have hk : finSumFinEquiv (Sum.inl i) = k' := by rw [← h, Equiv.apply_symm_apply]
    simp [hk]
  | inr j =>
    have hk : finSumFinEquiv (Sum.inr j) = k' := by rw [← h, Equiv.apply_symm_apply]
    simp [hk]

instance : HasBinaryBiproducts GrVec where
  has_binary_biproduct X Y :=
    ⟨⟨biprodBicone X Y, isBinaryBilimitOfTotal (biprodBicone X Y) (biprodBicone_total X Y)⟩⟩

/-- Every idempotent in `GrVec` splits. -/
instance : IsIdempotentComplete GrVec := by
  refine ⟨fun X e he => ?_⟩
  let rdim : ℤ →₀ ℕ :=
    { support := X.dim.support.filter
        (fun n => Module.finrank (ZMod 5) (LinearMap.range (e.f n)) ≠ 0)
      toFun := fun n => Module.finrank (ZMod 5) (LinearMap.range (e.f n))
      mem_support_toFun := fun n => by
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, ne_eq, and_iff_right_iff_imp]
        intro hne h0
        apply hne
        have _ : Subsingleton (X.V n) := by rw [V, h0]; infer_instance
        have _ : Subsingleton (LinearMap.range (e.f n)) := inferInstance
        exact Module.finrank_zero_of_subsingleton }
  let Y : GrVec := ⟨rdim⟩
  have hcard : ∀ n : ℤ,
      Module.finrank (ZMod 5) (LinearMap.range (e.f n)) = Module.finrank (ZMod 5) (Y.V n) := by
    intro n
    change Module.finrank (ZMod 5) (LinearMap.range (e.f n)) =
      Module.finrank (ZMod 5) (Fin (Module.finrank (ZMod 5) (LinearMap.range (e.f n))) → ZMod 5)
    rw [Module.finrank_fin_fun]
  let eqv (n : ℤ) : LinearMap.range (e.f n) ≃ₗ[ZMod 5] Y.V n :=
    LinearEquiv.ofFinrankEq _ _ (hcard n)
  let p : X ⟶ Y := ⟨fun n => (eqv n).toLinearMap.comp (LinearMap.rangeRestrict (e.f n))⟩
  let i : Y ⟶ X := ⟨fun n => (LinearMap.range (e.f n)).subtype.comp (eqv n).symm.toLinearMap⟩
  refine ⟨Y, i, p, ?_, ?_⟩
  · apply Hom.ext; intro n; refine LinearMap.ext fun v => ?_
    change (eqv n) (LinearMap.rangeRestrict (e.f n) (((eqv n).symm v).1)) = v
    obtain ⟨x, hx⟩ := ((eqv n).symm v).2
    have hee : e.f n ((eqv n).symm v).1 = ((eqv n).symm v).1 := by
      rw [← hx]
      have := congrArg (fun g : X ⟶ X => g.f n x) he
      simpa using this
    have hrr : LinearMap.rangeRestrict (e.f n) ((eqv n).symm v).1 = (eqv n).symm v :=
      Subtype.ext hee
    rw [hrr, LinearEquiv.apply_symm_apply]
  · apply Hom.ext; intro n; refine LinearMap.ext fun v => ?_
    change ((eqv n).symm ((eqv n) (LinearMap.rangeRestrict (e.f n) v))).1 = e.f n v
    rw [LinearEquiv.symm_apply_apply]
    rfl

/-- Linear cast along equality of dimensions `Fin a → ZMod 5` and `Fin b → ZMod 5`. -/
def castV {a b : ℕ} (h : a = b) : (Fin a → ZMod 5) →ₗ[ZMod 5] (Fin b → ZMod 5) where
  toFun v i := v (Fin.cast h.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma castV_apply {a b : ℕ} (h : a = b) (v : Fin a → ZMod 5) (i : Fin b) :
    castV h v i = v (Fin.cast h.symm i) := rfl

@[simp] lemma castV_comp_castV {a b c : ℕ} (h1 : a = b) (h2 : b = c) :
    (castV h2).comp (castV h1) = castV (h1.trans h2) := rfl

@[simp] lemma castV_refl (a : ℕ) : castV (rfl : a = a) = LinearMap.id := rfl

lemma castV_nat {X Y : GrVec} (g : X ⟶ Y) {m₁ m₂ : ℤ} (hm : m₁ = m₂) :
    (g.f m₂).comp (castV (congrArg X.dim hm)) =
      (castV (congrArg Y.dim hm)).comp (g.f m₁) := by
  subst hm; rfl

/-- Definitionally exact shift: `(shiftDim d k) n = d (n + k)` definitionally. -/
def shiftDim (d : ℤ →₀ ℕ) (k : ℤ) : ℤ →₀ ℕ where
  support := d.support.map (Equiv.subRight k).toEmbedding
  toFun n := d (n + k)
  mem_support_toFun n := by
    simp only [Finset.mem_map, Finsupp.mem_support_iff, Equiv.toEmbedding_apply,
      Equiv.subRight_apply]
    constructor
    · rintro ⟨m, hm, hmk⟩
      have : m = n + k := by omega
      rw [← this]; exact hm
    · intro h
      exact ⟨n + k, h, by omega⟩

/-- Shift functor on `GrVec`: `(shiftF k).obj X` has `(X⟦k⟧).V n = X.V (n + k)` definitionally. -/
def shiftF (k : ℤ) : GrVec ⥤ GrVec where
  obj X := ⟨shiftDim X.dim k⟩
  map g := ⟨fun n => g.f (n + k)⟩
  map_id _ := Hom.ext fun _ => rfl
  map_comp _ _ := Hom.ext fun _ => rfl

private lemma eqToHom_f_castV {X Y : GrVec} (h : X = Y) (n : ℤ) :
    (eqToHom h).f n = castV (congrArg (fun Z : GrVec => Z.dim n) h) := by
  subst h; rfl

def shiftZeroIso (X : GrVec) : (shiftF 0).obj X ≅ X where
  hom := ⟨fun n => castV (congrArg X.dim (add_zero n))⟩
  inv := ⟨fun n => castV (congrArg X.dim (add_zero n).symm)⟩
  hom_inv_id := Hom.ext fun _ => rfl
  inv_hom_id := Hom.ext fun _ => rfl

def shiftAddIso (X : GrVec) (a b : ℤ) :
    (shiftF (a + b)).obj X ≅ (shiftF b).obj ((shiftF a).obj X) where
  hom := ⟨fun n => castV (congrArg X.dim (show n + (a + b) = n + b + a by omega))⟩
  inv := ⟨fun n => castV (congrArg X.dim (show n + b + a = n + (a + b) by omega))⟩
  hom_inv_id := Hom.ext fun _ => rfl
  inv_hom_id := Hom.ext fun _ => rfl

lemma eqToHom_shiftF_f (X : GrVec) {k₁ k₂ : ℤ} (h : k₁ = k₂) (n : ℤ) :
    (eqToHom (congrArg (fun k => (shiftF k).obj X) h)).f n =
      castV (congrArg (fun k => X.dim (n + k)) h) := by
  subst h; rfl

/-- `ShiftMkCore` for `GrVec` with shift by `ℤ`. -/
def shiftMkCore : ShiftMkCore GrVec ℤ where
  F := shiftF
  zero := NatIso.ofComponents shiftZeroIso
    (fun {X Y} g => Hom.ext fun n => (castV_nat g (add_zero n)).symm)
  add a b := NatIso.ofComponents (fun X => shiftAddIso X a b)
    (fun {X Y} g => Hom.ext fun n => (castV_nat g (show n + (a + b) = n + b + a by omega)).symm)
  assoc_hom_app a b c X := by
    apply Hom.ext; intro n
    change (shiftAddIso X a b).hom.f (n + c) ∘ₗ (shiftAddIso X (a + b) c).hom.f n =
      ((shiftAddIso ((shiftF a).obj X) b c).hom.f n ∘ₗ (shiftAddIso X a (b + c)).hom.f n) ∘ₗ
        (eqToHom (congrArg (fun k => (shiftF k).obj X) (add_assoc a b c))).f n
    rw [eqToHom_shiftF_f X (add_assoc a b c) n]
    rfl
  zero_add_hom_app m X := by
    apply Hom.ext; intro n
    change (shiftAddIso X 0 m).hom.f n =
      (shiftZeroIso X).inv.f (n + m) ∘ₗ
        (eqToHom (congrArg (fun k => (shiftF k).obj X) (zero_add m))).f n
    rw [eqToHom_shiftF_f X (zero_add m) n]
    rfl
  add_zero_hom_app m X := by
    apply Hom.ext; intro n
    change (shiftAddIso X m 0).hom.f n =
      (shiftZeroIso ((shiftF m).obj X)).inv.f n ∘ₗ
        (eqToHom (congrArg (fun k => (shiftF k).obj X) (add_zero m))).f n
    rw [eqToHom_shiftF_f X (add_zero m) n]
    rfl

instance : HasShift GrVec ℤ := hasShiftMk GrVec ℤ shiftMkCore

private lemma shiftFunctor_eq (k : ℤ) : shiftFunctor GrVec k = shiftF k := rfl

instance (k : ℤ) : (shiftFunctor GrVec k).Additive where
  map_add := by
    intro X Y g h
    rw [shiftFunctor_eq]
    exact Hom.ext fun _ => rfl

/-- View a morphism `Z ⟶ X⟦1⟧` as a degreewise linear map `Z.V n →ₗ X.V (n + 1)`. -/
def shiftMor {Z X : GrVec} (h : Z ⟶ X⟦(1 : ℤ)⟧) (n : ℤ) : Z.V n →ₗ[ZMod 5] X.V (n + 1) :=
  (h ≫ eqToHom (congrArg (fun F : GrVec ⥤ GrVec => F.obj X) (shiftFunctor_eq 1))).f n

/-- Construct a morphism `Z ⟶ X⟦1⟧` from degreewise linear maps `Z.V n →ₗ X.V (n + 1)`. -/
def mkShiftMor {Z X : GrVec} (hf : ∀ n : ℤ, Z.V n →ₗ[ZMod 5] X.V (n + 1)) : Z ⟶ X⟦(1 : ℤ)⟧ :=
  (⟨hf⟩ : Z ⟶ (shiftF 1).obj X) ≫
    eqToHom (congrArg (fun F : GrVec ⥤ GrVec => F.obj X) (shiftFunctor_eq 1)).symm

@[simp] lemma shiftMor_mkShiftMor {Z X : GrVec}
    (hf : ∀ n : ℤ, Z.V n →ₗ[ZMod 5] X.V (n + 1)) (n : ℤ) :
    shiftMor (mkShiftMor hf) n = hf n := by
  dsimp only [shiftMor, mkShiftMor]
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

@[simp] lemma shiftMor_comp {W Z X : GrVec} (g : W ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧) (n : ℤ) :
    shiftMor (g ≫ h) n = (shiftMor h n).comp (g.f n) := by
  dsimp only [shiftMor]
  rw [Category.assoc, comp_f]
  rfl

@[simp] lemma shiftMor_comp_shiftMap {Z X Y : GrVec} (h : Z ⟶ X⟦(1 : ℤ)⟧) (a : X ⟶ Y) (n : ℤ) :
    shiftMor (h ≫ a⟦(1 : ℤ)⟧') n = (a.f (n + 1)).comp (shiftMor h n) := by
  dsimp only [shiftMor]
  have hnat : ∀ (F G : GrVec ⥤ GrVec) (e : F = G),
      F.map a ≫ eqToHom (congrArg (fun H : GrVec ⥤ GrVec => H.obj Y) e) =
      eqToHom (congrArg (fun H : GrVec ⥤ GrVec => H.obj X) e) ≫ G.map a := by
    intro F G e; subst e; simp
  rw [Category.assoc, hnat _ _ (shiftFunctor_eq 1), ← Category.assoc, comp_f]
  rfl

@[simp] lemma shiftMor_zero (Z X : GrVec) (n : ℤ) :
    shiftMor (0 : Z ⟶ X⟦(1 : ℤ)⟧) n = 0 := by
  dsimp only [shiftMor]
  rw [Limits.zero_comp, zero_f]
  rfl

@[simp] lemma shiftMor_neg {Z X : GrVec} (h : Z ⟶ X⟦(1 : ℤ)⟧) (n : ℤ) :
    shiftMor (-h) n = -(shiftMor h n) := by
  dsimp only [shiftMor]
  rw [Preadditive.neg_comp, neg_f]
  rfl

/-- Exactness of a triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` in `GrVec`. -/
def IsExactTriangle (T : Triangle GrVec) : Prop :=
  ∀ n : ℤ,
    LinearMap.range (T.mor₁.f n) = LinearMap.ker (T.mor₂.f n) ∧
    LinearMap.range (T.mor₂.f n) = LinearMap.ker (shiftMor T.mor₃ n) ∧
    LinearMap.range (shiftMor T.mor₃ n) = LinearMap.ker (T.mor₁.f (n + 1))

private lemma isZero_V_subsingleton {X : GrVec} (h : IsZero X) (n : ℤ) : Subsingleton (X.V n) := by
  have hid : (𝟙 X : X ⟶ X) = 0 := h.eq_of_src _ _
  refine ⟨fun u v => ?_⟩
  have hu : u = 0 := by
    have := LinearMap.congr_fun (congrArg (fun g : X ⟶ X => g.f n) hid) u
    simpa using this
  have hv : v = 0 := by
    have := LinearMap.congr_fun (congrArg (fun g : X ⟶ X => g.f n) hid) v
    simpa using this
  rw [hu, hv]

private lemma exact_of_iso_pair {V₁ V₂ V₃ W₁ W₂ W₃ : Type*}
    [AddCommGroup V₁] [Module (ZMod 5) V₁] [AddCommGroup V₂] [Module (ZMod 5) V₂]
    [AddCommGroup V₃] [Module (ZMod 5) V₃] [AddCommGroup W₁] [Module (ZMod 5) W₁]
    [AddCommGroup W₂] [Module (ZMod 5) W₂] [AddCommGroup W₃] [Module (ZMod 5) W₃]
    {f : V₁ →ₗ[ZMod 5] V₂} {g : V₂ →ₗ[ZMod 5] V₃}
    {f' : W₁ →ₗ[ZMod 5] W₂} {g' : W₂ →ₗ[ZMod 5] W₃}
    {e₁ : V₁ →ₗ[ZMod 5] W₁} {e₁i : W₁ →ₗ[ZMod 5] V₁}
    {e₂ : V₂ →ₗ[ZMod 5] W₂} {e₂i : W₂ →ₗ[ZMod 5] V₂}
    {e₃ : V₃ →ₗ[ZMod 5] W₃} {e₃i : W₃ →ₗ[ZMod 5] V₃}
    (h1i : e₁.comp e₁i = LinearMap.id)
    (h2i : e₂i.comp e₂ = LinearMap.id)
    (h3i : e₃i.comp e₃ = LinearMap.id)
    (hc1 : e₂.comp f = f'.comp e₁) (hc2 : e₃.comp g = g'.comp e₂)
    (hex : LinearMap.range f' = LinearMap.ker g') :
    LinearMap.range f = LinearMap.ker g := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    have hy : e₂ (f x) ∈ LinearMap.ker g' := by
      rw [← hex]
      exact ⟨e₁ x, by have := LinearMap.congr_fun hc1 x; simpa using this.symm⟩
    have hg' : g' (e₂ (f x)) = 0 := hy
    have he3 : e₃ (g (f x)) = 0 := by
      have := LinearMap.congr_fun hc2 (f x)
      simpa [hg'] using this
    have := congrArg e₃i he3
    have hinv := LinearMap.congr_fun h3i (g (f x))
    simpa [map_zero] using hinv.symm.trans this
  · intro hgy
    have hy : e₂ y ∈ LinearMap.ker g' := by
      change g' (e₂ y) = 0
      have := LinearMap.congr_fun hc2 y
      simpa [hgy, map_zero] using this.symm
    rw [← hex] at hy
    obtain ⟨w, hw⟩ := hy
    refine ⟨e₁i w, ?_⟩
    have h1 : e₂ (f (e₁i w)) = e₂ y := by
      have hc := LinearMap.congr_fun hc1 (e₁i w)
      have h1w := LinearMap.congr_fun h1i w
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hc h1w
      rw [hc, h1w, hw]
    have := congrArg e₂i h1
    have hl := LinearMap.congr_fun h2i (f (e₁i w))
    have hr := LinearMap.congr_fun h2i y
    exact hl.symm.trans (this.trans hr)

/-- Helper: complete a triangle morphism at a single degree. -/
private lemma complete_triangle_at_deg
    {A₁ B₁ C₁ A₁' B₁' A₂ B₂ C₂ A₂' B₂' : Type*}
    [AddCommGroup A₁] [Module (ZMod 5) A₁] [AddCommGroup B₁] [Module (ZMod 5) B₁]
    [AddCommGroup C₁] [Module (ZMod 5) C₁] [AddCommGroup A₁'] [Module (ZMod 5) A₁']
    [AddCommGroup B₁'] [Module (ZMod 5) B₁']
    [AddCommGroup A₂] [Module (ZMod 5) A₂] [AddCommGroup B₂] [Module (ZMod 5) B₂]
    [AddCommGroup C₂] [Module (ZMod 5) C₂] [AddCommGroup A₂'] [Module (ZMod 5) A₂']
    [AddCommGroup B₂'] [Module (ZMod 5) B₂']
    (u₁ : A₁ →ₗ[ZMod 5] B₁) (v₁ : B₁ →ₗ[ZMod 5] C₁) (w₁ : C₁ →ₗ[ZMod 5] A₁')
    (u₂ : A₂ →ₗ[ZMod 5] B₂) (v₂ : B₂ →ₗ[ZMod 5] C₂) (w₂ : C₂ →ₗ[ZMod 5] A₂')
    (u₁n : A₁' →ₗ[ZMod 5] B₁') (u₂n : A₂' →ₗ[ZMod 5] B₂')
    (h1a : LinearMap.range u₁ = LinearMap.ker v₁)
    (h1b : LinearMap.range v₁ = LinearMap.ker w₁)
    (h1c : LinearMap.range w₁ = LinearMap.ker u₁n)
    (h2a : LinearMap.range u₂ = LinearMap.ker v₂)
    (h2c : LinearMap.range w₂ = LinearMap.ker u₂n)
    (h2vw : ∀ b, w₂ (v₂ b) = 0)
    (a : A₁ →ₗ[ZMod 5] A₂) (b : B₁ →ₗ[ZMod 5] B₂) (a' : A₁' →ₗ[ZMod 5] A₂')
    (b' : B₁' →ₗ[ZMod 5] B₂')
    (hsq : b.comp u₁ = u₂.comp a) (hsq' : b'.comp u₁n = u₂n.comp a') :
    ∃ c : C₁ →ₗ[ZMod 5] C₂, c.comp v₁ = v₂.comp b ∧ w₂.comp c = a'.comp w₁ := by
  obtain ⟨σ₁, hσ₁⟩ := exists_linear_section w₁
  obtain ⟨σ₂, hσ₂⟩ := exists_linear_section w₂
  obtain ⟨τ₁, hτ₁⟩ := exists_linear_section v₁
  have hproj : ∀ z : C₁, z - σ₁ (w₁.rangeRestrict z) ∈ LinearMap.range v₁ := fun z => by
    rw [h1b, LinearMap.mem_ker, map_sub, hσ₁]
    exact sub_self (w₁ z)
  let proj : C₁ →ₗ[ZMod 5] LinearMap.range v₁ :=
    { toFun := fun z => ⟨z - σ₁ (w₁.rangeRestrict z), hproj z⟩
      map_add' := fun x y => Subtype.ext (by simp [sub_add_sub_comm])
      map_smul' := fun r x => Subtype.ext (by simp [smul_sub]) }
  have ha'mem : ∀ z : C₁, a' (w₁ z) ∈ LinearMap.range w₂ := fun z => by
    rw [h2c, LinearMap.mem_ker]
    have h1 : w₁ z ∈ LinearMap.ker u₁n := by rw [← h1c]; exact ⟨z, rfl⟩
    have h2 := LinearMap.congr_fun hsq' (w₁ z)
    simp only [LinearMap.comp_apply] at h2
    rw [← h2, LinearMap.mem_ker.mp h1, map_zero]
  let a'w : C₁ →ₗ[ZMod 5] LinearMap.range w₂ :=
    { toFun := fun z => ⟨a' (w₁ z), ha'mem z⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun r x => Subtype.ext (by simp) }
  let c : C₁ →ₗ[ZMod 5] C₂ := (v₂.comp (b.comp (τ₁.comp proj))) + (σ₂.comp a'w)
  refine ⟨c, ?_, ?_⟩
  · refine LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, c, LinearMap.add_apply]
    have hwv : w₁ (v₁ y) = 0 := by
      have : v₁ y ∈ LinearMap.ker w₁ := by rw [← h1b]; exact ⟨y, rfl⟩
      exact this
    have ha0 : a'w (v₁ y) = 0 := Subtype.ext (by simp [a'w, hwv])
    rw [ha0, map_zero, add_zero]
    have hpr : (proj (v₁ y)).1 = v₁ y := by
      have hrr : w₁.rangeRestrict (v₁ y) = 0 := Subtype.ext hwv
      simp [proj, hrr]
    have hdiff : τ₁ (proj (v₁ y)) - y ∈ LinearMap.ker v₁ := by
      rw [LinearMap.mem_ker, map_sub, hτ₁, hpr, sub_self]
    rw [← h1a] at hdiff
    obtain ⟨x, hx⟩ := hdiff
    have hbd : b (τ₁ (proj (v₁ y))) - b y ∈ LinearMap.ker v₂ := by
      rw [← map_sub, ← hx, ← h2a]
      exact ⟨a x, by have := LinearMap.congr_fun hsq x; simpa using this.symm⟩
    have := LinearMap.mem_ker.mp hbd
    rw [map_sub, sub_eq_zero] at this
    exact this
  · refine LinearMap.ext fun z => ?_
    simp only [LinearMap.comp_apply, c, LinearMap.add_apply, map_add, h2vw, zero_add]
    exact hσ₂ (a'w z)

instance : Pretriangulated GrVec where
  distinguishedTriangles := { T | IsExactTriangle T }
  isomorphic_distinguished T₁ hT₁ T₂ e := by
    intro n
    have h1 := hT₁ n
    have h1i : ∀ m, (e.hom.hom₁.f m).comp (e.inv.hom₁.f m) = LinearMap.id := fun m =>
      congrArg (fun g : T₁.obj₁ ⟶ T₁.obj₁ => g.f m) (congrArg TriangleMorphism.hom₁ e.inv_hom_id)
    have h1j : ∀ m, (e.inv.hom₁.f m).comp (e.hom.hom₁.f m) = LinearMap.id := fun m =>
      congrArg (fun g : T₂.obj₁ ⟶ T₂.obj₁ => g.f m) (congrArg TriangleMorphism.hom₁ e.hom_inv_id)
    have h2i : ∀ m, (e.hom.hom₂.f m).comp (e.inv.hom₂.f m) = LinearMap.id := fun m =>
      congrArg (fun g : T₁.obj₂ ⟶ T₁.obj₂ => g.f m) (congrArg TriangleMorphism.hom₂ e.inv_hom_id)
    have h2j : ∀ m, (e.inv.hom₂.f m).comp (e.hom.hom₂.f m) = LinearMap.id := fun m =>
      congrArg (fun g : T₂.obj₂ ⟶ T₂.obj₂ => g.f m) (congrArg TriangleMorphism.hom₂ e.hom_inv_id)
    have h3i : (e.hom.hom₃.f n).comp (e.inv.hom₃.f n) = LinearMap.id :=
      congrArg (fun g : T₁.obj₃ ⟶ T₁.obj₃ => g.f n) (congrArg TriangleMorphism.hom₃ e.inv_hom_id)
    have h3j : (e.inv.hom₃.f n).comp (e.hom.hom₃.f n) = LinearMap.id :=
      congrArg (fun g : T₂.obj₃ ⟶ T₂.obj₃ => g.f n) (congrArg TriangleMorphism.hom₃ e.hom_inv_id)
    have hc1 : ∀ m, (e.hom.hom₂.f m).comp (T₂.mor₁.f m) = (T₁.mor₁.f m).comp (e.hom.hom₁.f m) :=
      fun m => congrArg (fun g => g.f m) e.hom.comm₁
    have hc2 : (e.hom.hom₃.f n).comp (T₂.mor₂.f n) = (T₁.mor₂.f n).comp (e.hom.hom₂.f n) :=
      congrArg (fun g => g.f n) e.hom.comm₂
    have hc3 : (e.hom.hom₁.f (n + 1)).comp (shiftMor T₂.mor₃ n) =
        (shiftMor T₁.mor₃ n).comp (e.hom.hom₃.f n) := by
      have hcomm := congrArg (fun g => shiftMor g n) e.hom.comm₃
      rw [shiftMor_comp_shiftMap, shiftMor_comp] at hcomm
      exact hcomm
    refine ⟨?_, ?_, ?_⟩
    · exact exact_of_iso_pair (h1i n) (h2j n) h3j (hc1 n) hc2 h1.1
    · exact exact_of_iso_pair (h2i n) h3j (h1j (n + 1)) hc2 hc3 h1.2.1
    · exact exact_of_iso_pair h3i (h1j (n + 1)) (h2j (n + 1)) hc3 (hc1 (n + 1)) h1.2.2
  contractible_distinguished X := by
    intro n
    change LinearMap.range ((𝟙 X : X ⟶ X).f n) = LinearMap.ker ((0 : X ⟶ (0 : GrVec)).f n) ∧
      LinearMap.range ((0 : X ⟶ (0 : GrVec)).f n) =
        LinearMap.ker (shiftMor (0 : (0 : GrVec) ⟶ X⟦(1 : ℤ)⟧) n) ∧
      LinearMap.range (shiftMor (0 : (0 : GrVec) ⟶ X⟦(1 : ℤ)⟧) n) =
        LinearMap.ker ((𝟙 X : X ⟶ X).f (n + 1))
    have hsub : Subsingleton ((0 : GrVec).V n) := isZero_V_subsingleton (isZero_zero GrVec) n
    refine ⟨?_, ?_, ?_⟩
    · ext y; simp
    · ext y; simp [Subsingleton.elim y 0]
    · ext y; simp
  distinguished_cocone_triangle {X Y} f := by
    let qdim (n : ℤ) : ℕ :=
      Module.finrank (ZMod 5) (Y.V n ⧸ LinearMap.range (f.f n)) +
        Module.finrank (ZMod 5) (LinearMap.ker (f.f (n + 1)))
    let supp : Finset ℤ :=
      Y.dim.support ∪ X.dim.support.map (Equiv.subRight (1 : ℤ)).toEmbedding
    let zdim : ℤ →₀ ℕ :=
      { support := supp.filter (fun n => qdim n ≠ 0)
        toFun := qdim
        mem_support_toFun := fun n => by
          simp only [Finset.mem_filter, ne_eq, and_iff_right_iff_imp]
          intro hne
          simp only [supp, Finset.mem_union, Finsupp.mem_support_iff, Finset.mem_map,
            Equiv.toEmbedding_apply, Equiv.subRight_apply]
          by_contra h
          push Not at h
          apply hne
          have hY0 : Y.dim n = 0 := h.1
          have hX0 : X.dim (n + 1) = 0 := by
            by_contra hXne
            exact h.2 (n + 1) hXne (by omega)
          have _ : Subsingleton (Y.V n) := by rw [V, hY0]; infer_instance
          have _ : Subsingleton (X.V (n + 1)) := by rw [V, hX0]; infer_instance
          have _ : Subsingleton (Y.V n ⧸ LinearMap.range (f.f n)) := inferInstance
          have _ : Subsingleton (LinearMap.ker (f.f (n + 1))) := inferInstance
          simp only [qdim, Module.finrank_zero_of_subsingleton, add_zero] }
    let Z : GrVec := ⟨zdim⟩
    have hcard : ∀ n : ℤ,
        Module.finrank (ZMod 5) ((Y.V n ⧸ LinearMap.range (f.f n)) × LinearMap.ker (f.f (n + 1))) =
          Module.finrank (ZMod 5) (Z.V n) := fun n => by
      rw [Module.finrank_prod]
      change qdim n = Module.finrank (ZMod 5) (Fin (qdim n) → ZMod 5)
      rw [Module.finrank_fin_fun]
    let eqv (n : ℤ) :
        ((Y.V n ⧸ LinearMap.range (f.f n)) × LinearMap.ker (f.f (n + 1))) ≃ₗ[ZMod 5] Z.V n :=
      LinearEquiv.ofFinrankEq _ _ (hcard n)
    let g : Y ⟶ Z :=
      ⟨fun n => (eqv n).toLinearMap.comp
        ((LinearMap.inl (ZMod 5) _ _).comp (LinearMap.range (f.f n)).mkQ)⟩
    let h : Z ⟶ X⟦(1 : ℤ)⟧ :=
      mkShiftMor fun n => (LinearMap.ker (f.f (n + 1))).subtype.comp
        ((LinearMap.snd (ZMod 5) _ _).comp (eqv n).symm.toLinearMap)
    refine ⟨Z, g, h, fun n => ?_⟩
    change LinearMap.range (f.f n) = LinearMap.ker (g.f n) ∧
      LinearMap.range (g.f n) = LinearMap.ker (shiftMor h n) ∧
      LinearMap.range (shiftMor h n) = LinearMap.ker (f.f (n + 1))
    refine ⟨?_, ?_, ?_⟩
    · ext y
      simp only [g, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.inl_apply, map_eq_zero_iff _ (eqv n).injective, Prod.mk_eq_zero,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, and_true]
    · ext z
      simp only [g, h, shiftMor_mkShiftMor, LinearMap.mem_range, LinearMap.mem_ker,
        LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype, LinearMap.snd_apply,
        LinearMap.inl_apply]
      constructor
      · rintro ⟨y, rfl⟩; simp
      · intro hz
        obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ ((eqv n).symm z).1
        refine ⟨y, ?_⟩
        apply (eqv n).symm.injective
        rw [LinearEquiv.symm_apply_apply]
        exact Prod.ext hy (Subtype.ext hz.symm)
    · ext x
      simp only [h, shiftMor_mkShiftMor, LinearMap.mem_range, LinearMap.mem_ker,
        LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype, LinearMap.snd_apply]
      constructor
      · rintro ⟨z, rfl⟩; exact (((eqv n).symm z).2).2
      · intro hx; exact ⟨eqv n (0, ⟨x, hx⟩), by simp⟩
  rotate_distinguished_triangle T := by
    change IsExactTriangle T ↔ IsExactTriangle T.rotate
    have hsm : ∀ {Z X : GrVec} (h : Z ⟶ X⟦(1 : ℤ)⟧) (n : ℤ),
        shiftMor h n = (h.f n : Z.V n →ₗ[ZMod 5] X.V (n + 1)) := by
      intro Z X h n
      change (h ≫ eqToHom (rfl : X⟦(1 : ℤ)⟧ = (shiftF 1).obj X)).f n = h.f n
      have h1 : (h ≫ eqToHom (rfl : X⟦(1 : ℤ)⟧ = (shiftF 1).obj X)) = h := by
        rw [eqToHom_refl, Category.comp_id]
      exact congrArg (fun g : Z ⟶ (shiftF 1).obj X => g.f n) h1
    have hrot : ∀ n : ℤ,
        shiftMor T.rotate.mor₃ n = -(T.mor₁.f (n + 1)) := by
      intro n
      change shiftMor (-T.mor₁⟦(1 : ℤ)⟧') n = -(T.mor₁.f (n + 1))
      rw [shiftMor_neg, hsm]
      rfl
    have hker_neg : ∀ {A B : Type} [AddCommGroup A] [Module (ZMod 5) A]
        [AddCommGroup B] [Module (ZMod 5) B] (g : A →ₗ[ZMod 5] B),
        LinearMap.ker (-g) = LinearMap.ker g := fun g => by
      ext x; simp only [LinearMap.mem_ker, LinearMap.neg_apply, neg_eq_zero]
    have hran_neg : ∀ {A B : Type} [AddCommGroup A] [Module (ZMod 5) A]
        [AddCommGroup B] [Module (ZMod 5) B] (g : A →ₗ[ZMod 5] B),
        LinearMap.range (-g) = LinearMap.range g := fun g => by
      ext y; simp only [LinearMap.mem_range, LinearMap.neg_apply]
      exact ⟨fun ⟨x, hx⟩ => ⟨-x, by rw [map_neg]; exact hx⟩,
        fun ⟨x, hx⟩ => ⟨-x, by rw [map_neg, neg_neg]; exact hx⟩⟩
    have hker_rot : ∀ n : ℤ,
        LinearMap.ker (shiftMor T.rotate.mor₃ n) = LinearMap.ker (T.mor₁.f (n + 1)) := fun n => by
      rw [hrot n]; exact hker_neg (T.mor₁.f (n + 1))
    have hran_rot : ∀ n : ℤ,
        LinearMap.range (shiftMor T.rotate.mor₃ n) = LinearMap.range (T.mor₁.f (n + 1)) :=
      fun n => by
      rw [hrot n]; exact hran_neg (T.mor₁.f (n + 1))
    constructor
    · intro hT n
      refine ⟨(hT n).2.1, ?_, ?_⟩
      · change LinearMap.range (T.mor₃.f n) = LinearMap.ker (shiftMor T.rotate.mor₃ n)
        rw [hker_rot n, ← hsm T.mor₃ n]
        exact (hT n).2.2
      · change LinearMap.range (shiftMor T.rotate.mor₃ n) = LinearMap.ker (T.mor₂.f (n + 1))
        rw [hran_rot n]
        exact (hT (n + 1)).1
    · intro hR n
      have hsub : n - 1 + 1 = n := by omega
      refine ⟨?_, (hR n).1, ?_⟩
      · have h0 := (hR (n - 1)).2.2
        change LinearMap.range (shiftMor T.rotate.mor₃ (n - 1)) =
          LinearMap.ker (T.mor₂.f (n - 1 + 1)) at h0
        rw [hran_rot (n - 1)] at h0
        have hcast : ∀ {m₁ m₂ : ℤ}, m₁ = m₂ →
            LinearMap.range (T.mor₁.f m₁) = LinearMap.ker (T.mor₂.f m₁) →
            LinearMap.range (T.mor₁.f m₂) = LinearMap.ker (T.mor₂.f m₂) := by
          intro m₁ m₂ hm h; subst hm; exact h
        exact hcast hsub h0
      · have h21 := (hR n).2.1
        change LinearMap.range (T.mor₃.f n) = LinearMap.ker (shiftMor T.rotate.mor₃ n) at h21
        rw [hker_rot n, ← hsm T.mor₃ n] at h21
        exact h21
  complete_distinguished_triangle_morphism T₁ T₂ hT₁ hT₂ a b hsq := by
    have hex : ∀ n : ℤ, ∃ c : T₁.obj₃.V n →ₗ[ZMod 5] T₂.obj₃.V n,
        c.comp (T₁.mor₂.f n) = (T₂.mor₂.f n).comp (b.f n) ∧
        (shiftMor T₂.mor₃ n).comp c = (a.f (n + 1)).comp (shiftMor T₁.mor₃ n) := by
      intro n
      have h2vw : ∀ y : T₂.obj₂.V n, shiftMor T₂.mor₃ n (T₂.mor₂.f n y) = 0 := fun y => by
        have : T₂.mor₂.f n y ∈ LinearMap.ker (shiftMor T₂.mor₃ n) := by
          rw [← (hT₂ n).2.1]; exact ⟨y, rfl⟩
        exact this
      exact complete_triangle_at_deg (T₁.mor₁.f n) (T₁.mor₂.f n) (shiftMor T₁.mor₃ n)
        (T₂.mor₁.f n) (T₂.mor₂.f n) (shiftMor T₂.mor₃ n) (T₁.mor₁.f (n + 1)) (T₂.mor₁.f (n + 1))
        (hT₁ n).1 (hT₁ n).2.1 (hT₁ n).2.2 (hT₂ n).1 (hT₂ n).2.2 h2vw
        (a.f n) (b.f n) (a.f (n + 1)) (b.f (n + 1))
        (congrArg (fun g => g.f n) hsq) (congrArg (fun g => g.f (n + 1)) hsq)
    choose cf hcf using hex
    exact ⟨⟨cf⟩, Hom.ext fun n => (hcf n).1, Hom.ext fun n => (hcf n).2.symm⟩

/-- Degreewise octahedral axiom (TR4) for `GrVec`. -/
private lemma octahedron_at_deg
    {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : GrVec}
    {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃} (comm : u₁₂ ≫ u₂₃ = u₁₃)
    {v₁₂ : X₂ ⟶ Z₁₂} {w₁₂ : Z₁₂ ⟶ X₁⟦(1 : ℤ)⟧} (h₁₂ : IsExactTriangle (Triangle.mk u₁₂ v₁₂ w₁₂))
    {v₂₃ : X₃ ⟶ Z₂₃} {w₂₃ : Z₂₃ ⟶ X₂⟦(1 : ℤ)⟧} (h₂₃ : IsExactTriangle (Triangle.mk u₂₃ v₂₃ w₂₃))
    {v₁₃ : X₃ ⟶ Z₁₃} {w₁₃ : Z₁₃ ⟶ X₁⟦(1 : ℤ)⟧} (h₁₃ : IsExactTriangle (Triangle.mk u₁₃ v₁₃ w₁₃)) :
    Nonempty (Triangulated.Octahedron comm h₁₂ h₂₃ h₁₃) := by
  have hcomm_f : ∀ n : ℤ, (u₂₃.f n).comp (u₁₂.f n) = u₁₃.f n := fun n =>
    congrArg (fun g => g.f n) comm
  let W₁₂ (n : ℤ) := shiftMor w₁₂ n
  let W₁₃ (n : ℤ) := shiftMor w₁₃ n
  let W₂₃ (n : ℤ) := shiftMor w₂₃ n
  have h₁₂' : ∀ n : ℤ,
      LinearMap.range (u₁₂.f n) = LinearMap.ker (v₁₂.f n) ∧
      LinearMap.range (v₁₂.f n) = LinearMap.ker (W₁₂ n) ∧
      LinearMap.range (W₁₂ n) = LinearMap.ker (u₁₂.f (n + 1)) := h₁₂
  have h₂₃' : ∀ n : ℤ,
      LinearMap.range (u₂₃.f n) = LinearMap.ker (v₂₃.f n) ∧
      LinearMap.range (v₂₃.f n) = LinearMap.ker (W₂₃ n) ∧
      LinearMap.range (W₂₃ n) = LinearMap.ker (u₂₃.f (n + 1)) := h₂₃
  have h₁₃' : ∀ n : ℤ,
      LinearMap.range (u₁₃.f n) = LinearMap.ker (v₁₃.f n) ∧
      LinearMap.range (v₁₃.f n) = LinearMap.ker (W₁₃ n) ∧
      LinearMap.range (W₁₃ n) = LinearMap.ker (u₁₃.f (n + 1)) := h₁₃
  have hex_sec : ∀ n : ℤ,
      ∃ (σ₁₂ : LinearMap.range (W₁₂ n) →ₗ[ZMod 5] Z₁₂.V n)
        (σ₁₃ : LinearMap.range (W₁₃ n) →ₗ[ZMod 5] Z₁₃.V n)
        (σ₂₃ : LinearMap.range (W₂₃ n) →ₗ[ZMod 5] Z₂₃.V n)
        (τ₁₂ : LinearMap.range (v₁₂.f n) →ₗ[ZMod 5] X₂.V n)
        (τ₁₃ : LinearMap.range (v₁₃.f n) →ₗ[ZMod 5] X₃.V n),
        (∀ y, W₁₂ n (σ₁₂ y) = y.1) ∧ (∀ y, W₁₃ n (σ₁₃ y) = y.1) ∧
        (∀ y, W₂₃ n (σ₂₃ y) = y.1) ∧ (∀ y, v₁₂.f n (τ₁₂ y) = y.1) ∧
        (∀ y, v₁₃.f n (τ₁₃ y) = y.1) := fun n => by
    obtain ⟨σ₁₂, h1⟩ := exists_linear_section (W₁₂ n)
    obtain ⟨σ₁₃, h2⟩ := exists_linear_section (W₁₃ n)
    obtain ⟨σ₂₃, h3⟩ := exists_linear_section (W₂₃ n)
    obtain ⟨τ₁₂, h4⟩ := exists_linear_section (v₁₂.f n)
    obtain ⟨τ₁₃, h5⟩ := exists_linear_section (v₁₃.f n)
    exact ⟨σ₁₂, σ₁₃, σ₂₃, τ₁₂, τ₁₃, h1, h2, h3, h4, h5⟩
  choose σ₁₂ σ₁₃ σ₂₃ τ₁₂ τ₁₃ hσ₁₂ hσ₁₃ hσ₂₃ hτ₁₂ hτ₁₃ using hex_sec
  have hw12_sub : ∀ (n : ℤ) (z : Z₁₂.V n), W₁₂ n z ∈ LinearMap.range (W₁₃ n) := fun n z => by
    rw [(h₁₃' n).2.2, LinearMap.mem_ker, ← hcomm_f (n + 1), LinearMap.comp_apply]
    have hz : W₁₂ n z ∈ LinearMap.ker (u₁₂.f (n + 1)) := by
      rw [← (h₁₂' n).2.2]; exact ⟨z, rfl⟩
    rw [LinearMap.mem_ker.mp hz, map_zero]
  have hw13_sub : ∀ (n : ℤ) (z : Z₁₃.V n),
      u₁₂.f (n + 1) (W₁₃ n z) ∈ LinearMap.range (W₂₃ n) := fun n z => by
    rw [(h₂₃' n).2.2, LinearMap.mem_ker]
    have hz : W₁₃ n z ∈ LinearMap.ker (u₁₃.f (n + 1)) := by
      rw [← (h₁₃' n).2.2]; exact ⟨z, rfl⟩
    have hc := LinearMap.congr_fun (hcomm_f (n + 1)) (W₁₃ n z)
    simpa [LinearMap.mem_ker.mp hz] using hc
  let p₁₂ (n : ℤ) : Z₁₂.V n →ₗ[ZMod 5] LinearMap.range (v₁₂.f n) :=
    { toFun := fun z => ⟨z - σ₁₂ n ((W₁₂ n).rangeRestrict z), by
        rw [(h₁₂' n).2.1, LinearMap.mem_ker, map_sub, hσ₁₂ n]; exact sub_self (W₁₂ n z)⟩
      map_add' := fun x y => Subtype.ext (by simp [sub_add_sub_comm])
      map_smul' := fun r x => Subtype.ext (by simp [smul_sub]) }
  let q₁₂ (n : ℤ) : Z₁₂.V n →ₗ[ZMod 5] LinearMap.range (W₁₃ n) :=
    { toFun := fun z => ⟨W₁₂ n z, hw12_sub n z⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun r x => Subtype.ext (by simp) }
  let p₁₃ (n : ℤ) : Z₁₃.V n →ₗ[ZMod 5] LinearMap.range (v₁₃.f n) :=
    { toFun := fun z => ⟨z - σ₁₃ n ((W₁₃ n).rangeRestrict z), by
        rw [(h₁₃' n).2.1, LinearMap.mem_ker, map_sub, hσ₁₃ n]; exact sub_self (W₁₃ n z)⟩
      map_add' := fun x y => Subtype.ext (by simp [sub_add_sub_comm])
      map_smul' := fun r x => Subtype.ext (by simp [smul_sub]) }
  let q₁₃ (n : ℤ) : Z₁₃.V n →ₗ[ZMod 5] LinearMap.range (W₂₃ n) :=
    { toFun := fun z => ⟨u₁₂.f (n + 1) (W₁₃ n z), hw13_sub n z⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun r x => Subtype.ext (by simp) }
  let m₁ : Z₁₂ ⟶ Z₁₃ :=
    ⟨fun n => ((v₁₃.f n).comp ((u₂₃.f n).comp ((τ₁₂ n).comp (p₁₂ n)))) + (σ₁₃ n).comp (q₁₂ n)⟩
  let m₃ : Z₁₃ ⟶ Z₂₃ :=
    ⟨fun n => ((v₂₃.f n).comp ((τ₁₃ n).comp (p₁₃ n))) + (σ₂₃ n).comp (q₁₃ n)⟩
  have hv12_w12 : ∀ (n : ℤ) (x : X₂.V n), W₁₂ n (v₁₂.f n x) = 0 := fun n x => by
    have : v₁₂.f n x ∈ LinearMap.ker (W₁₂ n) := by rw [← (h₁₂' n).2.1]; exact ⟨x, rfl⟩
    exact this
  have hv13_w13 : ∀ (n : ℤ) (x : X₃.V n), W₁₃ n (v₁₃.f n x) = 0 := fun n x => by
    have : v₁₃.f n x ∈ LinearMap.ker (W₁₃ n) := by rw [← (h₁₃' n).2.1]; exact ⟨x, rfl⟩
    exact this
  have hv23_w23 : ∀ (n : ℤ) (x : X₃.V n), W₂₃ n (v₂₃.f n x) = 0 := fun n x => by
    have : v₂₃.f n x ∈ LinearMap.ker (W₂₃ n) := by rw [← (h₂₃' n).2.1]; exact ⟨x, rfl⟩
    exact this
  have hc1 : v₁₂ ≫ m₁ = u₂₃ ≫ v₁₃ := by
    apply Hom.ext; intro n; refine LinearMap.ext fun x => ?_
    simp only [comp_f, m₁, LinearMap.comp_apply, LinearMap.add_apply]
    have hq0 : q₁₂ n (v₁₂.f n x) = 0 := Subtype.ext (hv12_w12 n x)
    rw [hq0, map_zero, add_zero]
    have hp : (p₁₂ n (v₁₂.f n x)).1 = v₁₂.f n x := by
      have hr : (W₁₂ n).rangeRestrict (v₁₂.f n x) = 0 := Subtype.ext (hv12_w12 n x)
      simp [p₁₂, hr]
    have hd : τ₁₂ n (p₁₂ n (v₁₂.f n x)) - x ∈ LinearMap.ker (v₁₂.f n) := by
      rw [LinearMap.mem_ker, map_sub, hτ₁₂ n, hp, sub_self]
    rw [← (h₁₂' n).1] at hd
    obtain ⟨a, ha⟩ := hd
    have hu : u₂₃.f n (τ₁₂ n (p₁₂ n (v₁₂.f n x))) - u₂₃.f n x ∈ LinearMap.ker (v₁₃.f n) := by
      rw [← map_sub, ← ha, ← (h₁₃' n).1]
      exact ⟨a, (LinearMap.congr_fun (hcomm_f n) a).symm⟩
    have := LinearMap.mem_ker.mp hu
    rw [map_sub, sub_eq_zero] at this
    exact this
  have hc2 : m₁ ≫ w₁₃ = w₁₂ := by
    apply Hom.ext; intro n; refine LinearMap.ext fun z => ?_
    change W₁₃ n (m₁.f n z) = W₁₂ n z
    simp only [m₁, LinearMap.comp_apply, LinearMap.add_apply, map_add, hv13_w13, zero_add]
    exact hσ₁₃ n (q₁₂ n z)
  have hc3 : v₁₃ ≫ m₃ = v₂₃ := by
    apply Hom.ext; intro n; refine LinearMap.ext fun x => ?_
    simp only [comp_f, m₃, LinearMap.comp_apply, LinearMap.add_apply]
    have hq0 : q₁₃ n (v₁₃.f n x) = 0 := Subtype.ext (by simp [q₁₃, hv13_w13 n x])
    rw [hq0, map_zero, add_zero]
    have hp : (p₁₃ n (v₁₃.f n x)).1 = v₁₃.f n x := by
      have hr : (W₁₃ n).rangeRestrict (v₁₃.f n x) = 0 := Subtype.ext (hv13_w13 n x)
      simp [p₁₃, hr]
    have hd : τ₁₃ n (p₁₃ n (v₁₃.f n x)) - x ∈ LinearMap.ker (v₁₃.f n) := by
      rw [LinearMap.mem_ker, map_sub, hτ₁₃ n, hp, sub_self]
    rw [← (h₁₃' n).1] at hd
    obtain ⟨a, ha⟩ := hd
    have hu : τ₁₃ n (p₁₃ n (v₁₃.f n x)) - x ∈ LinearMap.ker (v₂₃.f n) := by
      rw [← ha, ← (h₂₃' n).1]
      exact ⟨u₁₂.f n a, LinearMap.congr_fun (hcomm_f n) a⟩
    have := LinearMap.mem_ker.mp hu
    rw [map_sub, sub_eq_zero] at this
    exact this
  have hc4 : w₁₃ ≫ u₁₂⟦(1 : ℤ)⟧' = m₃ ≫ w₂₃ := by
    apply Hom.ext; intro n; refine LinearMap.ext fun z => ?_
    change u₁₂.f (n + 1) (W₁₃ n z) = W₂₃ n (m₃.f n z)
    simp only [m₃, LinearMap.comp_apply, LinearMap.add_apply, map_add, hv23_w23, zero_add]
    exact (hσ₂₃ n (q₁₃ n z)).symm
  refine ⟨{ m₁ := m₁, m₃ := m₃, comm₁ := hc1, comm₂ := hc2, comm₃ := hc3, comm₄ := hc4, mem := ?_ }⟩
  intro n
  change LinearMap.range (m₁.f n) = LinearMap.ker (m₃.f n) ∧
    LinearMap.range (m₃.f n) = LinearMap.ker (shiftMor (w₂₃ ≫ v₁₂⟦(1 : ℤ)⟧') n) ∧
    LinearMap.range (shiftMor (w₂₃ ≫ v₁₂⟦(1 : ℤ)⟧') n) = LinearMap.ker (m₁.f (n + 1))
  refine ⟨?_, ?_, ?_⟩
  · -- range m₁ = ker m₃
    ext z
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      have hdecomp : m₁.f n y = v₁₃.f n (u₂₃.f n (τ₁₂ n (p₁₂ n y))) + σ₁₃ n (q₁₂ n y) := rfl
      rw [hdecomp, map_add]
      have ht1 : m₃.f n (v₁₃.f n (u₂₃.f n (τ₁₂ n (p₁₂ n y)))) = 0 := by
        have h3 := LinearMap.congr_fun (congrArg (fun g => g.f n) hc3) (u₂₃.f n (τ₁₂ n (p₁₂ n y)))
        simp only [comp_f, LinearMap.comp_apply] at h3
        rw [h3]
        have : u₂₃.f n (τ₁₂ n (p₁₂ n y)) ∈ LinearMap.ker (v₂₃.f n) := by
          rw [← (h₂₃' n).1]; exact ⟨_, rfl⟩
        exact this
      have ht2 : m₃.f n (σ₁₃ n (q₁₂ n y)) = 0 := by
        simp only [m₃, LinearMap.add_apply, LinearMap.comp_apply]
        have hp0 : p₁₃ n (σ₁₃ n (q₁₂ n y)) = 0 := Subtype.ext (by
          have hw : (W₁₃ n).rangeRestrict (σ₁₃ n (q₁₂ n y)) = q₁₂ n y :=
            Subtype.ext (hσ₁₃ n (q₁₂ n y))
          simp [p₁₃, hw])
        have hq0 : q₁₃ n (σ₁₃ n (q₁₂ n y)) = 0 := Subtype.ext (by
          change u₁₂.f (n + 1) (W₁₃ n (σ₁₃ n (q₁₂ n y))) = 0
          rw [hσ₁₃ n]
          have : W₁₂ n y ∈ LinearMap.ker (u₁₂.f (n + 1)) := by
            rw [← (h₁₂' n).2.2]; exact ⟨y, rfl⟩
          exact this)
        rw [hp0, hq0, map_zero, map_zero, map_zero, add_zero]
      rw [ht1, ht2, add_zero]
    · intro hz
      have hwm : W₂₃ n (m₃.f n z) = 0 := by rw [hz, map_zero]
      have hu12 : u₁₂.f (n + 1) (W₁₃ n z) = 0 := by
        have h4 := LinearMap.congr_fun (congrArg (fun g => shiftMor g n) hc4) z
        simp only [shiftMor_comp, LinearMap.comp_apply] at h4
        exact h4.trans hwm
      have hw12 : W₁₃ n z ∈ LinearMap.range (W₁₂ n) := by
        rw [(h₁₂' n).2.2]; exact hu12
      have hq0 : q₁₃ n z = 0 := Subtype.ext hu12
      have hv23_0 : v₂₃.f n (τ₁₃ n (p₁₃ n z)) = 0 := by
        have hm3 : m₃.f n z = v₂₃.f n (τ₁₃ n (p₁₃ n z)) + σ₂₃ n (q₁₃ n z) := rfl
        rw [hm3, hq0, map_zero, add_zero] at hz
        exact hz
      have hτ : τ₁₃ n (p₁₃ n z) ∈ LinearMap.range (u₂₃.f n) := by
        rw [(h₂₃' n).1]; exact hv23_0
      obtain ⟨x₂, hx₂⟩ := hτ
      refine ⟨v₁₂.f n x₂ + σ₁₂ n ⟨W₁₃ n z, hw12⟩, ?_⟩
      rw [map_add]
      have ht1 : m₁.f n (v₁₂.f n x₂) = v₁₃.f n (u₂₃.f n x₂) := by
        have h1 := LinearMap.congr_fun (congrArg (fun g => g.f n) hc1) x₂
        simpa [comp_f] using h1
      have ht2 : m₁.f n (σ₁₂ n ⟨W₁₃ n z, hw12⟩) = σ₁₃ n ((W₁₃ n).rangeRestrict z) := by
        simp only [m₁, LinearMap.add_apply, LinearMap.comp_apply]
        have hp0 : p₁₂ n (σ₁₂ n ⟨W₁₃ n z, hw12⟩) = 0 := Subtype.ext (by
          have hw : (W₁₂ n).rangeRestrict (σ₁₂ n ⟨W₁₃ n z, hw12⟩) = ⟨W₁₃ n z, hw12⟩ :=
            Subtype.ext (hσ₁₂ n _)
          simp [p₁₂, hw])
        have hqeq : q₁₂ n (σ₁₂ n ⟨W₁₃ n z, hw12⟩) = (W₁₃ n).rangeRestrict z :=
          Subtype.ext (hσ₁₂ n _)
        rw [hp0, hqeq, map_zero, map_zero, map_zero, zero_add]
      rw [ht1, ht2, hx₂, hτ₁₃ n]
      change (z - σ₁₃ n ((W₁₃ n).rangeRestrict z)) + σ₁₃ n ((W₁₃ n).rangeRestrict z) = z
      abel
  · -- range m₃ = ker (w₂₃ ≫ v₁₂⟦1⟧')
    ext z
    simp only [shiftMor_comp_shiftMap, LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply]
    constructor
    · rintro ⟨y, rfl⟩
      have h4 := LinearMap.congr_fun (congrArg (fun g => shiftMor g n) hc4) y
      simp only [shiftMor_comp, LinearMap.comp_apply] at h4
      change v₁₂.f (n + 1) (W₂₃ n (m₃.f n y)) = 0
      rw [← h4]
      have : u₁₂.f (n + 1) (W₁₃ n y) ∈ LinearMap.ker (v₁₂.f (n + 1)) := by
        rw [← (h₁₂' (n + 1)).1]; exact ⟨_, rfl⟩
      exact this
    · intro hz
      have hw : W₂₃ n z ∈ LinearMap.range (u₁₂.f (n + 1)) := by
        rw [(h₁₂' (n + 1)).1]; exact hz
      obtain ⟨a, ha⟩ := hw
      have ha_ker : a ∈ LinearMap.range (W₁₃ n) := by
        rw [(h₁₃' n).2.2, LinearMap.mem_ker, ← hcomm_f (n + 1), LinearMap.comp_apply, ha]
        have : W₂₃ n z ∈ LinearMap.ker (u₂₃.f (n + 1)) := by
          rw [← (h₂₃' n).2.2]; exact ⟨z, rfl⟩
        exact this
      have hsub : z - σ₂₃ n ((W₂₃ n).rangeRestrict z) ∈ LinearMap.range (v₂₃.f n) := by
        rw [(h₂₃' n).2.1, LinearMap.mem_ker, map_sub, hσ₂₃ n]; exact sub_self (W₂₃ n z)
      obtain ⟨x₃, hx₃⟩ := hsub
      refine ⟨v₁₃.f n x₃ + σ₁₃ n ⟨a, ha_ker⟩, ?_⟩
      rw [map_add]
      have ht1 : m₃.f n (v₁₃.f n x₃) = v₂₃.f n x₃ := by
        have h3 := LinearMap.congr_fun (congrArg (fun g => g.f n) hc3) x₃
        simpa [comp_f] using h3
      have ht2 : m₃.f n (σ₁₃ n ⟨a, ha_ker⟩) = σ₂₃ n ((W₂₃ n).rangeRestrict z) := by
        simp only [m₃, LinearMap.add_apply, LinearMap.comp_apply]
        have hp0 : p₁₃ n (σ₁₃ n ⟨a, ha_ker⟩) = 0 := Subtype.ext (by
          have hw' : (W₁₃ n).rangeRestrict (σ₁₃ n ⟨a, ha_ker⟩) = ⟨a, ha_ker⟩ :=
            Subtype.ext (hσ₁₃ n _)
          simp [p₁₃, hw'])
        have hqeq : q₁₃ n (σ₁₃ n ⟨a, ha_ker⟩) = (W₂₃ n).rangeRestrict z := Subtype.ext (by
          change u₁₂.f (n + 1) (W₁₃ n (σ₁₃ n ⟨a, ha_ker⟩)) = W₂₃ n z
          rw [hσ₁₃ n]; exact ha)
        rw [hp0, hqeq, map_zero, map_zero, zero_add]
      rw [ht1, ht2, hx₃]
      abel
  · -- range (w₂₃ ≫ v₁₂⟦1⟧') = ker m₁(n+1)
    ext z
    simp only [shiftMor_comp_shiftMap, LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply]
    constructor
    · rintro ⟨y, rfl⟩
      change m₁.f (n + 1) (v₁₂.f (n + 1) (W₂₃ n y)) = 0
      have h1 := LinearMap.congr_fun (congrArg (fun g => g.f (n + 1)) hc1) (W₂₃ n y)
      simp only [comp_f, LinearMap.comp_apply] at h1
      rw [h1]
      have : W₂₃ n y ∈ LinearMap.ker (u₂₃.f (n + 1)) := by
        rw [← (h₂₃' n).2.2]; exact ⟨y, rfl⟩
      rw [LinearMap.mem_ker.mp this, map_zero]
    · intro hz
      have hw12_0 : W₁₂ (n + 1) z = 0 := by
        have h2 := LinearMap.congr_fun (congrArg (fun g => shiftMor g (n + 1)) hc2) z
        simp only [shiftMor_comp, LinearMap.comp_apply] at h2
        rw [← h2, hz, map_zero]
      have hz_v12 : z ∈ LinearMap.range (v₁₂.f (n + 1)) := by
        rw [(h₁₂' (n + 1)).2.1]; exact hw12_0
      obtain ⟨x₂, rfl⟩ := hz_v12
      have hu23_v13 : v₁₃.f (n + 1) (u₂₃.f (n + 1) x₂) = 0 := by
        have h1 := LinearMap.congr_fun (congrArg (fun g => g.f (n + 1)) hc1) x₂
        simp only [comp_f, LinearMap.comp_apply] at h1
        exact h1.symm.trans hz
      have hu23 : u₂₃.f (n + 1) x₂ ∈ LinearMap.range (u₁₃.f (n + 1)) := by
        rw [(h₁₃' (n + 1)).1]; exact hu23_v13
      obtain ⟨a, ha⟩ := hu23
      have hdiff : x₂ - u₁₂.f (n + 1) a ∈ LinearMap.range (W₂₃ n) := by
        rw [(h₂₃' n).2.2, LinearMap.mem_ker, map_sub]
        have hc := LinearMap.congr_fun (hcomm_f (n + 1)) a
        simp only [LinearMap.comp_apply] at hc
        rw [hc, ha, sub_self]
      obtain ⟨y, hy⟩ := hdiff
      refine ⟨y, ?_⟩
      change v₁₂.f (n + 1) (W₂₃ n y) = v₁₂.f (n + 1) x₂
      rw [hy, map_sub]
      have : u₁₂.f (n + 1) a ∈ LinearMap.ker (v₁₂.f (n + 1)) := by
        rw [← (h₁₂' (n + 1)).1]; exact ⟨a, rfl⟩
      rw [LinearMap.mem_ker.mp this, sub_zero]

instance : IsTriangulated GrVec where
  octahedron_axiom := @octahedron_at_deg

end GrVec

end ModB

namespace ModC

open MonoidalCategory BraidedCategory

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Sign `(-1)^k` in `ZMod 5` for `k : ℤ`. -/
def sign5 (k : ℤ) : ZMod 5 :=
  if Even k then 1 else -1

@[simp] lemma sign5_zero : sign5 0 = 1 := by simp [sign5]

lemma sign5_add (p q : ℤ) : sign5 (p + q) = sign5 p * sign5 q := by
  unfold sign5
  by_cases hp : Even p <;> by_cases hq : Even q
  · have : Even (p + q) := by rw [Int.even_add]; simp [hp, hq]
    simp [hp, hq, this]
  · have : ¬ Even (p + q) := by rw [Int.even_add]; simp [hp, hq]
    simp [hp, hq, this]
  · have : ¬ Even (p + q) := by rw [Int.even_add]; simp [hp, hq]
    simp [hp, hq, this]
  · have : Even (p + q) := by rw [Int.even_add]; simp [hp, hq]
    simp [hp, hq, this]

lemma sign5_mul_self (k : ℤ) : sign5 k * sign5 k = 1 := by
  unfold sign5
  split_ifs <;> decide

/-- Unified finite symmetric rigid fusion datum on 2 simple objects `{0, 1}` over `ZMod 5`. -/
structure FusionData where
  N : Fin 2 → Fin 2 → Fin 2 → Bool
  U : Fin 2 → Bool
  uIdx : Fin 2 → Fin 2
  F : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ZMod 5
  Finv : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ZMod 5
  R : Fin 2 → Fin 2 → Fin 2 → ZMod 5
  u : Fin 2 → ZMod 5
  v : Fin 2 → ZMod 5
  unitL : ∀ j i l, (U j && N j i l) = ((i == l) && (j == uIdx i))
  unitR : ∀ j i l, (U j && N i j l) = ((i == l) && (j == uIdx i))
  dualU : ∀ i j l, (U l && N i j l) = ((i == j) && (l == uIdx i))
  Finv_left : ∀ i j k l m m',
    N i j m = true → N m k l = true → N i j m' = true → N m' k l = true →
    (∑ n : Fin 2, if N j k n && N i n l then F i j k l m n * Finv i j k l n m' else 0) =
      if m = m' then 1 else 0
  Finv_right : ∀ i j k l n n',
    N j k n = true → N i n l = true → N j k n' = true → N i n' l = true →
    (∑ m : Fin 2, if N i j m && N m k l then Finv i j k l n m * F i j k l m n' else 0) =
      if n = n' then 1 else 0
  pentagon : ∀ i j k p q m₁ m₂ n₁ n₂,
    N i j m₁ = true → N m₁ k m₂ = true → N m₂ p q = true →
    N k p n₁ = true → N j n₁ n₂ = true → N i n₂ q = true →
    F m₁ k p q m₂ n₁ * F i j n₁ q m₁ n₂ =
      ∑ s : Fin 2, if N j k s && N i s m₂ && N s p n₂ then
        F i j k m₂ m₁ s * F i s p q m₂ n₂ * F j k p n₂ s n₁ else 0
  uIdx_eq : ∀ i k l, N i k l = true → uIdx i = uIdx k ∧ uIdx i = uIdx l
  triangle : ∀ i k l, N i k l = true → F i (uIdx i) k l i k = 1
  N_symm : ∀ i j k, N i j k = N j i k
  R_symm : ∀ i j k, N i j k = true → R i j k * R j i k = 1
  hexagon : ∀ i j k l m n,
    N i j m = true → N m k l = true → N k i n = true → N j n l = true →
    (∑ s : Fin 2, if N j k s && N i s l then F i j k l m s * R i s l * F j k i l s n else 0) =
      R i j m * F j i k l m n * R i k n
  rigid_unit : ∀ i, U (uIdx i) = true ∧ N i i (uIdx i) = true
  rigid_F : ∀ i, u i * F i i i i (uIdx i) (uIdx i) * v i = 1
  rigid_Finv : ∀ i, u i * Finv i i i i (uIdx i) (uIdx i) * v i = 1
  F_zero : ∀ i j k l m n, (N i j m && N m k l && N j k n && N i n l) = false → F i j k l m n = 0

/-- Fusion datum `D₁` for `D^b(𝔽₅ × 𝔽₅)`. -/
def fusionF5Prod : FusionData where
  N i j k := (i == j) && (j == k)
  U _ := true
  uIdx i := i
  F i j k l m n :=
    if (i == j) && (j == m) && (m == k) && (k == l) && (j == k) && (k == n) && (i == n)
    then 1 else 0
  Finv i j k l n m :=
    if (j == k) && (k == n) && (i == n) && (n == l) && (i == j) && (j == m) && (m == k)
    then 1 else 0
  R i j k := if (i == j) && (j == k) then 1 else 0
  u _ := 1
  v _ := 1
  unitL := by decide
  unitR := by decide
  dualU := by decide
  Finv_left := by decide
  Finv_right := by decide
  pentagon := by decide
  uIdx_eq := by decide
  triangle := by decide
  N_symm := by decide
  R_symm := by decide
  hexagon := by decide
  rigid_unit := by decide
  rigid_F := by decide
  rigid_Finv := by decide
  F_zero := by decide

/-- Fusion datum `D₂` for `D^b(Ver₅⁺)` (Ostrik's symmetric Fibonacci fusion category over `𝔽₅`). -/
def fusionVer5 : FusionData where
  N i j k := match i, j, k with
    | 0, 0, 0 => true
    | 0, 1, 1 => true
    | 1, 0, 1 => true
    | 1, 1, 0 => true
    | 1, 1, 1 => true
    | _, _, _ => false
  U i := i == 0
  uIdx _ := 0
  F i j k l m n :=
    let N' : Fin 2 → Fin 2 → Fin 2 → Bool := fun a b c => match a, b, c with
      | 0, 0, 0 => true | 0, 1, 1 => true | 1, 0, 1 => true | 1, 1, 0 => true | 1, 1, 1 => true
      | _, _, _ => false
    if N' i j m && N' m k l && N' j k n && N' i n l then
      if i == 1 && j == 1 && k == 1 && l == 1 then
        match n, m with
        | 0, 0 => 2
        | 0, 1 => 1
        | 1, 0 => 2
        | 1, 1 => 3
      else 1
    else 0
  Finv i j k l n m :=
    let N' : Fin 2 → Fin 2 → Fin 2 → Bool := fun a b c => match a, b, c with
      | 0, 0, 0 => true | 0, 1, 1 => true | 1, 0, 1 => true | 1, 1, 0 => true | 1, 1, 1 => true
      | _, _, _ => false
    if N' j k n && N' i n l && N' i j m && N' m k l then
      if i == 1 && j == 1 && k == 1 && l == 1 then
        match m, n with
        | 0, 0 => 2
        | 0, 1 => 1
        | 1, 0 => 2
        | 1, 1 => 3
      else 1
    else 0
  R i j k :=
    let N' : Fin 2 → Fin 2 → Fin 2 → Bool := fun a b c => match a, b, c with
      | 0, 0, 0 => true | 0, 1, 1 => true | 1, 0, 1 => true | 1, 1, 0 => true | 1, 1, 1 => true
      | _, _, _ => false
    if N' i j k then
      if i == 1 && j == 1 && k == 1 then 4 else 1
    else 0
  u _ := 1
  v i := if i == 0 then 1 else 3
  unitL := by decide
  unitR := by decide
  dualU := by decide
  Finv_left := by decide
  Finv_right := by decide
  pentagon := by decide
  uIdx_eq := by decide
  triangle := by decide
  N_symm := by decide
  R_symm := by decide
  hexagon := by decide
  rigid_unit := by decide
  rigid_F := by decide
  rigid_Finv := by decide
  F_zero := by decide

private lemma FusionData.unitL_eq (D : FusionData) {j i l : Fin 2}
    (hU : D.U j = true) (hN : D.N j i l = true) : i = l ∧ j = D.uIdx i := by
  have h := D.unitL j i l
  rw [hU, hN] at h
  simpa using h.symm

private lemma FusionData.unitR_eq (D : FusionData) {j i l : Fin 2}
    (hU : D.U j = true) (hN : D.N i j l = true) : i = l ∧ j = D.uIdx i := by
  have h := D.unitR j i l
  rw [hU, hN] at h
  simpa using h.symm

private lemma FusionData.dualU_eq (D : FusionData) {i j l : Fin 2}
    (hU : D.U l = true) (hN : D.N i j l = true) : i = j ∧ l = D.uIdx i := by
  have h := D.dualU i j l
  rw [hU, hN] at h
  simpa using h.symm

private lemma FusionData.N_uIdx_left (D : FusionData) (i : Fin 2) :
    D.N (D.uIdx i) i i = true := by
  have h := D.unitL (D.uIdx i) i i
  simp only [beq_self_eq_true, Bool.and_self, Bool.and_eq_true] at h
  exact h.2

private lemma FusionData.N_uIdx_right (D : FusionData) (i : Fin 2) :
    D.N i (D.uIdx i) i = true := by
  have h := D.unitR (D.uIdx i) i i
  simp only [beq_self_eq_true, Bool.and_self, Bool.and_eq_true] at h
  exact h.2

open ModB

/-- Objects of the tensor triangulated category `FusionCat D`: pairs of graded vector spaces. -/
structure FusionCat (D : FusionData) where
  c : Fin 2 → GrVec

namespace FusionCat

variable {D : FusionData}

/-- Morphisms in `FusionCat D`: componentwise morphisms in `GrVec`. -/
structure Hom (X Y : FusionCat D) where
  c : ∀ i : Fin 2, X.c i ⟶ Y.c i

lemma Hom.ext {X Y : FusionCat D} {g h : Hom X Y} (H : ∀ i, g.c i = h.c i) : g = h := by
  cases g; cases h; congr; funext i; exact H i

instance : Category.{0} (FusionCat D) where
  Hom := Hom
  id _ := ⟨fun _ => 𝟙 _⟩
  comp g h := ⟨fun i => g.c i ≫ h.c i⟩
  id_comp _ := Hom.ext fun _ => Category.id_comp _
  comp_id _ := Hom.ext fun _ => Category.comp_id _
  assoc _ _ _ := Hom.ext fun _ => Category.assoc _ _ _

@[simp] lemma id_c (X : FusionCat D) (i : Fin 2) : (𝟙 X : X ⟶ X).c i = 𝟙 (X.c i) := rfl
@[simp] lemma comp_c {X Y Z : FusionCat D} (g : X ⟶ Y) (h : Y ⟶ Z) (i : Fin 2) :
    (g ≫ h).c i = g.c i ≫ h.c i := rfl

instance : Preadditive (FusionCat D) where
  homGroup _ _ :=
    { add := fun g h => ⟨fun i => g.c i + h.c i⟩
      zero := ⟨fun _ => 0⟩
      neg := fun g => ⟨fun i => -g.c i⟩
      sub := fun g h => ⟨fun i => g.c i - h.c i⟩
      nsmul := fun k g => ⟨fun i => k • g.c i⟩
      zsmul := fun k g => ⟨fun i => k • g.c i⟩
      add_assoc := fun _ _ _ => Hom.ext fun _ => add_assoc _ _ _
      zero_add := fun _ => Hom.ext fun _ => zero_add _
      add_zero := fun _ => Hom.ext fun _ => add_zero _
      nsmul_zero := fun _ => Hom.ext fun _ => zero_nsmul _
      nsmul_succ := fun _ _ => Hom.ext fun _ => succ_nsmul _ _
      zsmul_zero' := fun _ => Hom.ext fun _ => zero_zsmul _
      zsmul_succ' := fun _ _ => Hom.ext fun _ => SubNegMonoid.zsmul_succ' _ _
      zsmul_neg' := fun _ _ => Hom.ext fun _ => SubNegMonoid.zsmul_neg' _ _
      neg_add_cancel := fun _ => Hom.ext fun _ => neg_add_cancel _
      add_comm := fun _ _ => Hom.ext fun _ => add_comm _ _
      sub_eq_add_neg := fun _ _ => Hom.ext fun _ => sub_eq_add_neg _ _ }
  add_comp _ _ _ _ _ _ := Hom.ext fun _ => Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := Hom.ext fun _ => Preadditive.comp_add _ _ _ _ _ _

@[simp] lemma zero_c (X Y : FusionCat D) (i : Fin 2) : (0 : X ⟶ Y).c i = 0 := rfl
@[simp] lemma add_c {X Y : FusionCat D} (g h : X ⟶ Y) (i : Fin 2) :
    (g + h).c i = g.c i + h.c i := rfl
@[simp] lemma neg_c {X Y : FusionCat D} (g : X ⟶ Y) (i : Fin 2) : (-g).c i = -g.c i := rfl

/-- Zero object of `FusionCat D`. -/
def zeroObj (D : FusionData) : FusionCat D := ⟨fun _ => GrVec.zeroObj⟩

lemma isZero_zeroObj (D : FusionData) : IsZero (zeroObj D) := by
  refine ⟨fun Y => ⟨⟨⟨0⟩, fun g => Hom.ext fun i => GrVec.isZero_zeroObj.eq_of_src _ _⟩⟩,
    fun Y => ⟨⟨⟨0⟩, fun g => Hom.ext fun i => GrVec.isZero_zeroObj.eq_of_tgt _ _⟩⟩⟩

instance : HasZeroObject (FusionCat D) := ⟨⟨zeroObj D, isZero_zeroObj D⟩⟩

private lemma isZero_comp_of_isZero {X : FusionCat D} (h : IsZero X) (i : Fin 2) :
    IsZero (X.c i) := by
  rw [IsZero.iff_id_eq_zero] at h ⊢
  exact congrArg (fun g : X ⟶ X => g.c i) h

/-- Componentwise binary bicone in `FusionCat D`. -/
def biprodBicone (X Y : FusionCat D) : BinaryBicone X Y where
  pt := ⟨fun i => (GrVec.biprodBicone (X.c i) (Y.c i)).pt⟩
  fst := ⟨fun i => (GrVec.biprodBicone (X.c i) (Y.c i)).fst⟩
  snd := ⟨fun i => (GrVec.biprodBicone (X.c i) (Y.c i)).snd⟩
  inl := ⟨fun i => (GrVec.biprodBicone (X.c i) (Y.c i)).inl⟩
  inr := ⟨fun i => (GrVec.biprodBicone (X.c i) (Y.c i)).inr⟩
  inl_fst := Hom.ext fun i => (GrVec.biprodBicone (X.c i) (Y.c i)).inl_fst
  inl_snd := Hom.ext fun i => (GrVec.biprodBicone (X.c i) (Y.c i)).inl_snd
  inr_fst := Hom.ext fun i => (GrVec.biprodBicone (X.c i) (Y.c i)).inr_fst
  inr_snd := Hom.ext fun i => (GrVec.biprodBicone (X.c i) (Y.c i)).inr_snd

private lemma biprodBicone_total (X Y : FusionCat D) :
    (biprodBicone X Y).fst ≫ (biprodBicone X Y).inl +
      (biprodBicone X Y).snd ≫ (biprodBicone X Y).inr = 𝟙 (biprodBicone X Y).pt :=
  Hom.ext fun i => GrVec.biprodBicone_total (X.c i) (Y.c i)

instance : HasBinaryBiproducts (FusionCat D) where
  has_binary_biproduct X Y :=
    ⟨⟨biprodBicone X Y, isBinaryBilimitOfTotal (biprodBicone X Y) (biprodBicone_total X Y)⟩⟩

instance : IsIdempotentComplete (FusionCat D) where
  idempotents_split X e he := by
    have hsplit : ∀ i : Fin 2, ∃ (Y : GrVec) (ι : Y ⟶ X.c i) (π : X.c i ⟶ Y),
        ι ≫ π = 𝟙 Y ∧ π ≫ ι = e.c i := fun i =>
      IsIdempotentComplete.idempotents_split (X.c i) (e.c i)
        (congrArg (fun g : X ⟶ X => g.c i) he)
    let Y : FusionCat D := ⟨fun i => (hsplit i).choose⟩
    let ι : Y ⟶ X := ⟨fun i => (hsplit i).choose_spec.choose⟩
    let π : X ⟶ Y := ⟨fun i => (hsplit i).choose_spec.choose_spec.choose⟩
    refine ⟨Y, ι, π, Hom.ext fun i => (hsplit i).choose_spec.choose_spec.choose_spec.1,
      Hom.ext fun i => (hsplit i).choose_spec.choose_spec.choose_spec.2⟩

/-- Componentwise shift functor on `FusionCat D`. -/
def shiftF (D : FusionData) (k : ℤ) : FusionCat D ⥤ FusionCat D where
  obj X := ⟨fun i => (GrVec.shiftF k).obj (X.c i)⟩
  map g := ⟨fun i => (GrVec.shiftF k).map (g.c i)⟩
  map_id _ := Hom.ext fun _ => rfl
  map_comp _ _ := Hom.ext fun _ => rfl

private def shiftZeroIso (X : FusionCat D) : (shiftF D 0).obj X ≅ X where
  hom := ⟨fun i => (GrVec.shiftZeroIso (X.c i)).hom⟩
  inv := ⟨fun i => (GrVec.shiftZeroIso (X.c i)).inv⟩
  hom_inv_id := Hom.ext fun i => (GrVec.shiftZeroIso (X.c i)).hom_inv_id
  inv_hom_id := Hom.ext fun i => (GrVec.shiftZeroIso (X.c i)).inv_hom_id

private def shiftAddIso (X : FusionCat D) (a b : ℤ) :
    (shiftF D (a + b)).obj X ≅ (shiftF D b).obj ((shiftF D a).obj X) where
  hom := ⟨fun i => (GrVec.shiftAddIso (X.c i) a b).hom⟩
  inv := ⟨fun i => (GrVec.shiftAddIso (X.c i) a b).inv⟩
  hom_inv_id := Hom.ext fun i => (GrVec.shiftAddIso (X.c i) a b).hom_inv_id
  inv_hom_id := Hom.ext fun i => (GrVec.shiftAddIso (X.c i) a b).inv_hom_id

private lemma eqToHom_shiftF_c (X : FusionCat D) {k₁ k₂ : ℤ} (h : k₁ = k₂) (i : Fin 2) :
    (eqToHom (congrArg (fun k => (shiftF D k).obj X) h)).c i =
      eqToHom (congrArg (fun k => (GrVec.shiftF k).obj (X.c i)) h) := by
  subst h; rfl

/-- Core shift structure on `FusionCat D`. -/
def shiftMkCore (D : FusionData) : ShiftMkCore (FusionCat D) ℤ where
  F := shiftF D
  zero := NatIso.ofComponents shiftZeroIso
    (fun {X Y} g => Hom.ext fun i =>
      GrVec.Hom.ext fun n => (GrVec.castV_nat (g.c i) (add_zero n)).symm)
  add a b := NatIso.ofComponents (fun X => shiftAddIso X a b)
    (fun {X Y} g => Hom.ext fun i =>
      GrVec.Hom.ext fun n =>
        (GrVec.castV_nat (g.c i) (show n + (a + b) = n + b + a by omega)).symm)
  assoc_hom_app a b c X := Hom.ext fun i => GrVec.Hom.ext fun n => by
    change (GrVec.shiftAddIso (X.c i) a b).hom.f (n + c) ∘ₗ
        (GrVec.shiftAddIso (X.c i) (a + b) c).hom.f n =
      ((GrVec.shiftAddIso ((GrVec.shiftF a).obj (X.c i)) b c).hom.f n ∘ₗ
        (GrVec.shiftAddIso (X.c i) a (b + c)).hom.f n) ∘ₗ
        ((eqToHom (congrArg (fun k => (shiftF D k).obj X) (add_assoc a b c))).c i).f n
    rw [eqToHom_shiftF_c X (add_assoc a b c) i, GrVec.eqToHom_shiftF_f (X.c i) (add_assoc a b c) n]
    rfl
  zero_add_hom_app m X := Hom.ext fun i => GrVec.Hom.ext fun n => by
    change (GrVec.shiftAddIso (X.c i) 0 m).hom.f n =
      (GrVec.shiftZeroIso (X.c i)).inv.f (n + m) ∘ₗ
        ((eqToHom (congrArg (fun k => (shiftF D k).obj X) (zero_add m))).c i).f n
    rw [eqToHom_shiftF_c X (zero_add m) i, GrVec.eqToHom_shiftF_f (X.c i) (zero_add m) n]
    rfl
  add_zero_hom_app m X := Hom.ext fun i => GrVec.Hom.ext fun n => by
    change (GrVec.shiftAddIso (X.c i) m 0).hom.f n =
      (GrVec.shiftZeroIso ((GrVec.shiftF m).obj (X.c i))).inv.f n ∘ₗ
        ((eqToHom (congrArg (fun k => (shiftF D k).obj X) (add_zero m))).c i).f n
    rw [eqToHom_shiftF_c X (add_zero m) i, GrVec.eqToHom_shiftF_f (X.c i) (add_zero m) n]
    rfl

instance : HasShift (FusionCat D) ℤ := hasShiftMk (FusionCat D) ℤ (shiftMkCore D)

private lemma shiftFunctor_eq (D : FusionData) (k : ℤ) :
    shiftFunctor (FusionCat D) k = shiftF D k := rfl

instance (k : ℤ) : (shiftFunctor (FusionCat D) k).Additive where
  map_add := fun {_ _} _ _ => by
    rw [shiftFunctor_eq]
    exact Hom.ext fun _ => GrVec.Hom.ext fun _ => rfl

/-- Project a triangle in `FusionCat D` to its `i`-th `GrVec` component. -/
def projTri (i : Fin 2) (T : Triangle (FusionCat D)) : Triangle GrVec :=
  Triangle.mk (T.mor₁.c i) (T.mor₂.c i) (T.mor₃.c i)

/-- Project a triangle isomorphism to its `i`-th `GrVec` component. -/
def projTriIso (i : Fin 2) {T₁ T₂ : Triangle (FusionCat D)} (e : T₁ ≅ T₂) :
    projTri i T₁ ≅ projTri i T₂ where
  hom :=
    { hom₁ := e.hom.hom₁.c i
      hom₂ := e.hom.hom₂.c i
      hom₃ := e.hom.hom₃.c i
      comm₁ := congrArg (fun g => g.c i) e.hom.comm₁
      comm₂ := congrArg (fun g => g.c i) e.hom.comm₂
      comm₃ := congrArg (fun g => g.c i) e.hom.comm₃ }
  inv :=
    { hom₁ := e.inv.hom₁.c i
      hom₂ := e.inv.hom₂.c i
      hom₃ := e.inv.hom₃.c i
      comm₁ := congrArg (fun g => g.c i) e.inv.comm₁
      comm₂ := congrArg (fun g => g.c i) e.inv.comm₂
      comm₃ := congrArg (fun g => g.c i) e.inv.comm₃ }
  hom_inv_id := by
    ext
    · exact congrArg (fun g => g.c i) (congrArg TriangleMorphism.hom₁ e.hom_inv_id)
    · exact congrArg (fun g => g.c i) (congrArg TriangleMorphism.hom₂ e.hom_inv_id)
    · exact congrArg (fun g => g.c i) (congrArg TriangleMorphism.hom₃ e.hom_inv_id)
  inv_hom_id := by
    ext
    · exact congrArg (fun g => g.c i) (congrArg TriangleMorphism.hom₁ e.inv_hom_id)
    · exact congrArg (fun g => g.c i) (congrArg TriangleMorphism.hom₂ e.inv_hom_id)
    · exact congrArg (fun g => g.c i) (congrArg TriangleMorphism.hom₃ e.inv_hom_id)

instance : Pretriangulated (FusionCat D) where
  distinguishedTriangles := { T | ∀ i : Fin 2, projTri i T ∈ distTriang GrVec }
  isomorphic_distinguished T₁ hT₁ T₂ e i :=
    Pretriangulated.isomorphic_distinguished (projTri i T₁) (hT₁ i) (projTri i T₂)
      (projTriIso i e)
  contractible_distinguished X i := by
    have hz : IsZero ((0 : FusionCat D).c i) := isZero_comp_of_isZero (isZero_zero _) i
    let ez : (0 : GrVec) ≅ (0 : FusionCat D).c i := (isZero_zero GrVec).iso hz
    let eTri : contractibleTriangle (X.c i) ≅ projTri i (contractibleTriangle X) :=
      Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) ez
        (by change 𝟙 (X.c i) ≫ 𝟙 (X.c i) = 𝟙 (X.c i) ≫ (𝟙 X : Hom X X).c i; rw [id_c])
        (hz.eq_of_tgt _ _)
        ((isZero_zero GrVec).eq_of_src _ _)
    exact Pretriangulated.isomorphic_distinguished _ (contractible_distinguished (X.c i)) _
      eTri.symm
  distinguished_cocone_triangle f := by
    have h := fun i : Fin 2 => Pretriangulated.distinguished_cocone_triangle (f.c i)
    let Z : FusionCat D := ⟨fun i => (h i).choose⟩
    let g : _ ⟶ Z := ⟨fun i => (h i).choose_spec.choose⟩
    let w : Z ⟶ _⟦(1 : ℤ)⟧ := ⟨fun i => (h i).choose_spec.choose_spec.choose⟩
    exact ⟨Z, g, w, fun i => (h i).choose_spec.choose_spec.choose_spec⟩
  rotate_distinguished_triangle T := by
    change (∀ i : Fin 2, projTri i T ∈ distTriang GrVec) ↔
      (∀ i : Fin 2, projTri i T.rotate ∈ distTriang GrVec)
    constructor
    · intro h i
      exact (Pretriangulated.rotate_distinguished_triangle (projTri i T)).mp (h i)
    · intro h i
      exact (Pretriangulated.rotate_distinguished_triangle (projTri i T)).mpr (h i)
  complete_distinguished_triangle_morphism T₁ T₂ hT₁ hT₂ a b hsq := by
    have hc := fun i : Fin 2 =>
      Pretriangulated.complete_distinguished_triangle_morphism
        (projTri i T₁) (projTri i T₂) (hT₁ i) (hT₂ i) (a.c i) (b.c i)
        (congrArg (fun g => g.c i) hsq)
    refine ⟨⟨fun i => (hc i).choose⟩,
      Hom.ext fun i => (hc i).choose_spec.1,
      Hom.ext fun i => (hc i).choose_spec.2⟩

instance : IsTriangulated (FusionCat D) where
  octahedron_axiom := fun {_ _ _ _ _ _ _ _ _} comm {_ _} h₁₂ {_ _} h₂₃ {_ _} h₁₃ => by
    have ho := fun i : Fin 2 =>
      IsTriangulated.octahedron_axiom
        (congrArg (fun g => g.c i) comm) (h₁₂ i) (h₂₃ i) (h₁₃ i)
    refine ⟨{
      m₁ := ⟨fun i => (ho i).some.m₁⟩
      m₃ := ⟨fun i => (ho i).some.m₃⟩
      comm₁ := Hom.ext fun i => (ho i).some.comm₁
      comm₂ := Hom.ext fun i => (ho i).some.comm₂
      comm₃ := Hom.ext fun i => (ho i).some.comm₃
      comm₄ := Hom.ext fun i => (ho i).some.comm₄
      mem := fun i => (ho i).some.mem }⟩

/-! ### Tensor Product, Associator, Unitors, Braiding, Rigidity -/

/-- Basis index set for `((X ⊗ Y).c l).V n`. -/
abbrev TIdx (D : FusionData) (X Y : FusionCat D) (n : ℤ) (l : Fin 2) : Type :=
  Σ (i : Fin 2) (j : Fin 2) (_ : PLift (D.N i j l = true))
    (p : (X.c i).dim.support),
    Fin ((X.c i).dim p.1) × Fin ((Y.c j).dim (n - p.1))

/-- Construct an element of `TIdx D X Y n l`. -/
def mkTIdx {X Y : FusionCat D} {n : ℤ} {l i j : Fin 2}
    (h : D.N i j l = true) (p : ℤ)
    (a : Fin ((X.c i).dim p)) (b : Fin ((Y.c j).dim (n - p))) :
    TIdx D X Y n l :=
  ⟨i, j, ⟨h⟩, ⟨p, Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (Fin.pos a))⟩, (a, b)⟩

/-- Finitely supported degreewise dimension of `(X ⊗ Y).c l`. -/
def tensorDim (D : FusionData) (X Y : FusionCat D) (l : Fin 2) : ℤ →₀ ℕ where
  support :=
    ((((Finset.univ : Finset (Fin 2)).biUnion fun i => (X.c i).dim.support) ×ˢ
      ((Finset.univ : Finset (Fin 2)).biUnion fun j => (Y.c j).dim.support)).image
      fun pq => pq.1 + pq.2).filter fun n => Fintype.card (TIdx D X Y n l) ≠ 0
  toFun n := Fintype.card (TIdx D X Y n l)
  mem_support_toFun n := by
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_univ, true_and, ne_eq, and_iff_right_iff_imp]
    intro hne
    have hpos : 0 < Fintype.card (TIdx D X Y n l) := Nat.pos_of_ne_zero hne
    obtain ⟨⟨i, j, _, ⟨p, hp⟩, ⟨_, b⟩⟩⟩ := Fintype.card_pos_iff.mp hpos
    refine ⟨(p, n - p), ⟨⟨i, hp⟩, ⟨j, ?_⟩⟩, by omega⟩
    exact Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (Fin.pos b))

/-- Tensor product of objects in `FusionCat D`. -/
def tensorObj (D : FusionData) (X Y : FusionCat D) : FusionCat D :=
  ⟨fun l => ⟨tensorDim D X Y l⟩⟩

/-- Canonical enumeration of `TIdx D X Y n l`. -/
def tEquiv (D : FusionData) (X Y : FusionCat D) (n : ℤ) (l : Fin 2) :
    TIdx D X Y n l ≃ Fin (((tensorObj D X Y).c l).dim n) :=
  Fintype.equivFin (TIdx D X Y n l)

/-- Convenience shorthand for a basis index inside `X ⊗ Y`. -/
def tIdxFin {X Y : FusionCat D} {n : ℤ} {l i j : Fin 2}
    (h : D.N i j l = true) (p : ℤ)
    (a : Fin ((X.c i).dim p)) (b : Fin ((Y.c j).dim (n - p))) :
    Fin (((tensorObj D X Y).c l).dim n) :=
  tEquiv D X Y n l (mkTIdx h p a b)

/-- Basis vector of `((tensorObj D X Y).c l).V n`. -/
def tBasis {X Y : FusionCat D} {n : ℤ} {l i j : Fin 2}
    (h : D.N i j l = true) (p : ℤ)
    (a : Fin ((X.c i).dim p)) (b : Fin ((Y.c j).dim (n - p))) :
    ((tensorObj D X Y).c l).V n :=
  Pi.single (tIdxFin h p a b) 1

private lemma tBasis_eq {X Y : FusionCat D} {n : ℤ} {l i j : Fin 2}
    {h₁ h₂ : D.N i j l = true} {p₁ p₂ : ℤ} (hp : p₁ = p₂)
    {a₁ : Fin ((X.c i).dim p₁)} {a₂ : Fin ((X.c i).dim p₂)} (ha : a₁.1 = a₂.1)
    {b₁ : Fin ((Y.c j).dim (n - p₁))} {b₂ : Fin ((Y.c j).dim (n - p₂))} (hb : b₁.1 = b₂.1) :
    tBasis h₁ p₁ a₁ b₁ = tBasis h₂ p₂ a₂ b₂ := by
  subst hp
  have ha' : a₁ = a₂ := Fin.ext ha
  have hb' : b₁ = b₂ := Fin.ext hb
  subst ha'; subst hb'; rfl

private lemma tIdxFin_eq {X Y : FusionCat D} {n₁ n₂ : ℤ} (hn : n₁ = n₂) {l i j : Fin 2}
    {h₁ h₂ : D.N i j l = true} {p₁ p₂ : ℤ} (hp : p₁ = p₂)
    {a₁ : Fin ((X.c i).dim p₁)} {a₂ : Fin ((X.c i).dim p₂)} (ha : a₁.1 = a₂.1)
    {b₁ : Fin ((Y.c j).dim (n₁ - p₁))} {b₂ : Fin ((Y.c j).dim (n₂ - p₂))} (hb : b₁.1 = b₂.1) :
    (tIdxFin h₁ p₁ a₁ b₁).1 = (tIdxFin h₂ p₂ a₂ b₂).1 := by
  subst hn; subst hp
  have ha' : a₁ = a₂ := Fin.ext ha
  have hb' : b₁ = b₂ := Fin.ext hb
  subst ha'; subst hb'; rfl

/-- Universal linear map out of `((tensorObj D X Y).c l).V n` defined on `tBasis`. -/
def tLift {X Y : FusionCat D} {n : ℤ} {l : Fin 2} {W : Type*}
    [AddCommGroup W] [Module (ZMod 5) W]
    (val : ∀ (i j : Fin 2) (_ : D.N i j l = true) (p : ℤ),
      Fin ((X.c i).dim p) → Fin ((Y.c j).dim (n - p)) → W) :
    ((tensorObj D X Y).c l).V n →ₗ[ZMod 5] W where
  toFun v := ∑ idx : TIdx D X Y n l,
    v (tEquiv D X Y n l idx) •
      val idx.1 idx.2.1 idx.2.2.1.down idx.2.2.2.1.1 idx.2.2.2.2.1 idx.2.2.2.2.2
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

@[simp] lemma tLift_tBasis {X Y : FusionCat D} {n : ℤ} {l i j : Fin 2} {W : Type*}
    [AddCommGroup W] [Module (ZMod 5) W]
    (val : ∀ (i j : Fin 2) (_ : D.N i j l = true) (p : ℤ),
      Fin ((X.c i).dim p) → Fin ((Y.c j).dim (n - p)) → W)
    (h : D.N i j l = true) (p : ℤ)
    (a : Fin ((X.c i).dim p)) (b : Fin ((Y.c j).dim (n - p))) :
    tLift val (tBasis h p a b) = val i j h p a b := by
  dsimp only [tLift, tBasis, tIdxFin, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∀ idx : TIdx D X Y n l,
      (Pi.single (M := fun _ => ZMod 5) (tEquiv D X Y n l (mkTIdx h p a b)) (1 : ZMod 5))
        (tEquiv D X Y n l idx) •
          val idx.1 idx.2.1 idx.2.2.1.down idx.2.2.2.1.1 idx.2.2.2.2.1 idx.2.2.2.2.2 =
        if idx = mkTIdx h p a b then
          val idx.1 idx.2.1 idx.2.2.1.down idx.2.2.2.1.1 idx.2.2.2.2.1 idx.2.2.2.2.2
        else 0 := by
    intro idx
    by_cases he : idx = mkTIdx h p a b
    · subst he; simp
    · have hne : tEquiv D X Y n l idx ≠ tEquiv D X Y n l (mkTIdx h p a b) :=
        (tEquiv D X Y n l).injective.ne he
      rw [Pi.single_eq_of_ne hne, zero_smul, if_neg he]
  simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

private lemma vec_eq_sum_tBasis {X Y : FusionCat D} {n : ℤ} {l : Fin 2}
    (v : ((tensorObj D X Y).c l).V n) :
    v = ∑ idx : TIdx D X Y n l,
      v (tEquiv D X Y n l idx) •
        tBasis idx.2.2.1.down idx.2.2.2.1.1 idx.2.2.2.2.1 idx.2.2.2.2.2 := by
  funext k
  rw [Finset.sum_apply]
  have hk : ∀ idx : TIdx D X Y n l,
      (v (tEquiv D X Y n l idx) •
        tBasis idx.2.2.1.down idx.2.2.2.1.1 idx.2.2.2.2.1 idx.2.2.2.2.2) k =
        if idx = (tEquiv D X Y n l).symm k then v k else 0 := by
    intro idx
    change v (tEquiv D X Y n l idx) *
      (Pi.single (M := fun _ => ZMod 5) (tEquiv D X Y n l idx) (1 : ZMod 5)) k = _
    by_cases h : idx = (tEquiv D X Y n l).symm k
    · subst h; simp
    · have hne : k ≠ tEquiv D X Y n l idx := fun heq => h ((Equiv.symm_apply_eq _).mpr heq).symm
      rw [Pi.single_eq_of_ne hne, mul_zero, if_neg h]
  simp_rw [hk, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma tBasis_ext {X Y : FusionCat D} {n : ℤ} {l : Fin 2} {W : Type*}
    [AddCommGroup W] [Module (ZMod 5) W]
    {φ ψ : ((tensorObj D X Y).c l).V n →ₗ[ZMod 5] W}
    (H : ∀ (i j : Fin 2) (h : D.N i j l = true) (p : ℤ)
      (a : Fin ((X.c i).dim p)) (b : Fin ((Y.c j).dim (n - p))),
      φ (tBasis h p a b) = ψ (tBasis h p a b)) :
    φ = ψ := by
  refine LinearMap.ext fun v => ?_
  rw [vec_eq_sum_tBasis v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [map_smul, map_smul, H]

private lemma vec_eq_sum_single {m : ℕ} (x : Fin m → ZMod 5) :
    x = ∑ a : Fin m, x a • Pi.single (M := fun _ => ZMod 5) a (1 : ZMod 5) := by
  funext k
  rw [Finset.sum_apply]
  have hk : ∀ a : Fin m,
      (x a • Pi.single (M := fun _ => ZMod 5) a (1 : ZMod 5)) k = if a = k then x k else 0 := by
    intro a
    change x a * (Pi.single (M := fun _ => ZMod 5) a (1 : ZMod 5)) k = _
    by_cases h : a = k
    · subst h; simp
    · rw [Pi.single_eq_of_ne (Ne.symm h), mul_zero, if_neg h]
  simp_rw [hk, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma linearMap_single_ext {m : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod 5) W]
    {φ ψ : (Fin m → ZMod 5) →ₗ[ZMod 5] W}
    (H : ∀ a : Fin m, φ (Pi.single a 1) = ψ (Pi.single a 1)) : φ = ψ := by
  refine LinearMap.ext fun x => ?_
  rw [vec_eq_sum_single x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_smul, H a]

/-- Bilinear pure tensor `x ⊗ y` in `((tensorObj D X Y).c l).V n`. -/
def tPure {X Y : FusionCat D} {n : ℤ} {l i j : Fin 2}
    (h : D.N i j l = true) {p q : ℤ} (hpq : p + q = n)
    (x : (X.c i).V p) (y : (Y.c j).V q) : ((tensorObj D X Y).c l).V n :=
  ∑ a : Fin ((X.c i).dim p), ∑ b : Fin ((Y.c j).dim q),
    (x a * y b) • tBasis h p a (Fin.cast (congrArg (Y.c j).dim (show q = n - p by omega)) b)

private lemma tPure_single {X Y : FusionCat D} {n : ℤ} {l i j : Fin 2}
    (h : D.N i j l = true) {p q : ℤ} (hpq : p + q = n)
    (a : Fin ((X.c i).dim p)) (b : Fin ((Y.c j).dim q)) :
    tPure h hpq (Pi.single a 1) (Pi.single b 1) =
      tBasis h p a (Fin.cast (congrArg (Y.c j).dim (show q = n - p by omega)) b) := by
  unfold tPure
  have ha : ∀ a' : Fin ((X.c i).dim p),
      (∑ b' : Fin ((Y.c j).dim q),
        ((Pi.single (M := fun _ => ZMod 5) a (1 : ZMod 5)) a' *
          (Pi.single (M := fun _ => ZMod 5) b (1 : ZMod 5)) b') •
          tBasis h p a' (Fin.cast (congrArg (Y.c j).dim (show q = n - p by omega)) b')) =
        if a' = a then
          tBasis h p a' (Fin.cast (congrArg (Y.c j).dim (show q = n - p by omega)) b)
        else 0 := by
    intro a'
    by_cases h1 : a' = a
    · subst h1
      have hb : ∀ b' : Fin ((Y.c j).dim q),
          ((Pi.single (M := fun _ => ZMod 5) a' (1 : ZMod 5)) a' *
            (Pi.single (M := fun _ => ZMod 5) b (1 : ZMod 5)) b') •
            tBasis h p a' (Fin.cast (congrArg (Y.c j).dim (show q = n - p by omega)) b') =
            if b' = b then
              tBasis h p a' (Fin.cast (congrArg (Y.c j).dim (show q = n - p by omega)) b')
            else 0 := by
        intro b'
        by_cases h2 : b' = b
        · subst h2; simp
        · rw [Pi.single_eq_of_ne h2, mul_zero, zero_smul, if_neg h2]
      simp_rw [hb, Finset.sum_ite_eq', Finset.mem_univ]
    · rw [if_neg h1]
      refine Finset.sum_eq_zero fun b' _ => ?_
      rw [Pi.single_eq_of_ne h1, zero_mul, zero_smul]
  simp_rw [ha, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma tPure_single_sub {X Y : FusionCat D} {n : ℤ} {l i j : Fin 2}
    (h : D.N i j l = true) (p : ℤ)
    (a : Fin ((X.c i).dim p)) (b : Fin ((Y.c j).dim (n - p))) :
    tPure h (add_sub_cancel p n) (Pi.single a 1) (Pi.single b 1) = tBasis h p a b := by
  rw [tPure_single]
  exact tBasis_eq rfl rfl (by simp)

private lemma tPure_zero_left {X Y : FusionCat D} {n : ℤ} {l i j : Fin 2}
    (h : D.N i j l = true) {p q : ℤ} (hpq : p + q = n) (y : (Y.c j).V q) :
    tPure h hpq (0 : (X.c i).V p) y = 0 := by
  simp [tPure]

private lemma tPure_zero_right {X Y : FusionCat D} {n : ℤ} {l i j : Fin 2}
    (h : D.N i j l = true) {p q : ℤ} (hpq : p + q = n) (x : (X.c i).V p) :
    tPure h hpq x (0 : (Y.c j).V q) = 0 := by
  simp [tPure]

private lemma tPure_add_left {X Y : FusionCat D} {n : ℤ} {l i j : Fin 2}
    (h : D.N i j l = true) {p q : ℤ} (hpq : p + q = n)
    (x₁ x₂ : (X.c i).V p) (y : (Y.c j).V q) :
    tPure h hpq (x₁ + x₂) y = tPure h hpq x₁ y + tPure h hpq x₂ y := by
  simp [tPure, add_mul, add_smul, Finset.sum_add_distrib]

private lemma tPure_add_right {X Y : FusionCat D} {n : ℤ} {l i j : Fin 2}
    (h : D.N i j l = true) {p q : ℤ} (hpq : p + q = n)
    (x : (X.c i).V p) (y₁ y₂ : (Y.c j).V q) :
    tPure h hpq x (y₁ + y₂) = tPure h hpq x y₁ + tPure h hpq x y₂ := by
  simp [tPure, mul_add, add_smul, Finset.sum_add_distrib]

private lemma tPure_smul_left {X Y : FusionCat D} {n : ℤ} {l i j : Fin 2}
    (h : D.N i j l = true) {p q : ℤ} (hpq : p + q = n)
    (r : ZMod 5) (x : (X.c i).V p) (y : (Y.c j).V q) :
    tPure h hpq (r • x) y = r • tPure h hpq x y := by
  simp [tPure, mul_assoc, mul_smul, Finset.smul_sum]

private lemma tPure_smul_right {X Y : FusionCat D} {n : ℤ} {l i j : Fin 2}
    (h : D.N i j l = true) {p q : ℤ} (hpq : p + q = n)
    (r : ZMod 5) (x : (X.c i).V p) (y : (Y.c j).V q) :
    tPure h hpq x (r • y) = r • tPure h hpq x y := by
  simp only [tPure, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, ← mul_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring_nf

private lemma tPure_sum_left {α : Type*} {X Y : FusionCat D} {n : ℤ} {l i j : Fin 2}
    (h : D.N i j l = true) {p q : ℤ} (hpq : p + q = n)
    (s : Finset α) (u : α → (X.c i).V p) (y : (Y.c j).V q) :
    tPure h hpq (∑ k ∈ s, u k) y = ∑ k ∈ s, tPure h hpq (u k) y := by
  induction s using Finset.cons_induction with
  | empty => simp [tPure_zero_left]
  | cons a s ha ih => rw [Finset.sum_cons, tPure_add_left, ih, Finset.sum_cons]

private lemma tPure_sum_right {α : Type*} {X Y : FusionCat D} {n : ℤ} {l i j : Fin 2}
    (h : D.N i j l = true) {p q : ℤ} (hpq : p + q = n)
    (x : (X.c i).V p) (s : Finset α) (v : α → (Y.c j).V q) :
    tPure h hpq x (∑ k ∈ s, v k) = ∑ k ∈ s, tPure h hpq x (v k) := by
  induction s using Finset.cons_induction with
  | empty => simp [tPure_zero_right]
  | cons a s ha ih => rw [Finset.sum_cons, tPure_add_right, ih, Finset.sum_cons]

private lemma tPure_cast_right {X Y : FusionCat D} {n : ℤ} {l i j : Fin 2}
    (h : D.N i j l = true) {p q₁ q₂ : ℤ} (hq : q₁ = q₂) (hpq : p + q₂ = n)
    (x : (X.c i).V p) (y : (Y.c j).V q₁) :
    tPure h hpq x (GrVec.castV (congrArg (Y.c j).dim hq) y) =
      tPure h (hq ▸ hpq) x y := by
  subst hq; rfl

private lemma castV_tBasis_p {X Y : FusionCat D} {l i j : Fin 2}
    (hN : D.N i j l = true) {m₁ m₂ p₁ p₂ : ℤ} (hm : m₁ = m₂) (hp : p₁ = p₂)
    (a : Fin ((X.c i).dim p₁)) (b : Fin ((Y.c j).dim (m₁ - p₁))) :
    GrVec.castV (congrArg ((tensorObj D X Y).c l).dim hm) (tBasis hN p₁ a b) =
      tBasis hN p₂ (Fin.cast (congrArg (X.c i).dim hp) a)
        (Fin.cast (congrArg (Y.c j).dim (show m₁ - p₁ = m₂ - p₂ by omega)) b) := by
  subst hm; subst hp; rfl

/-- Tensor product of morphisms in `FusionCat D`. -/
def tensorHom {X₁ Y₁ X₂ Y₂ : FusionCat D} (g : X₁ ⟶ Y₁) (h : X₂ ⟶ Y₂) :
    tensorObj D X₁ X₂ ⟶ tensorObj D Y₁ Y₂ :=
  ⟨fun _l => ⟨fun n => tLift fun i j hN p a b =>
    tPure hN (add_sub_cancel p n)
      ((g.c i).f p (Pi.single a 1)) ((h.c j).f (n - p) (Pi.single b 1))⟩⟩

@[simp] lemma tensorHom_tBasis {X₁ Y₁ X₂ Y₂ : FusionCat D}
    (g : X₁ ⟶ Y₁) (h : X₂ ⟶ Y₂) {n : ℤ} {l i j : Fin 2}
    (hN : D.N i j l = true) (p : ℤ)
    (a : Fin ((X₁.c i).dim p)) (b : Fin ((X₂.c j).dim (n - p))) :
    ((tensorHom g h).c l).f n (tBasis hN p a b) =
      tPure hN (add_sub_cancel p n)
        ((g.c i).f p (Pi.single a 1)) ((h.c j).f (n - p) (Pi.single b 1)) :=
  tLift_tBasis _ hN p a b

private lemma tensorHom_tPure {X₁ Y₁ X₂ Y₂ : FusionCat D}
    (g : X₁ ⟶ Y₁) (h : X₂ ⟶ Y₂) {n : ℤ} {l i j : Fin 2}
    (hN : D.N i j l = true) {p q : ℤ} (hpq : p + q = n)
    (x : (X₁.c i).V p) (y : (X₂.c j).V q) :
    ((tensorHom g h).c l).f n (tPure hN hpq x y) =
      tPure hN hpq ((g.c i).f p x) ((h.c j).f q y) := by
  have hq : q = n - p := by omega
  subst hq
  conv_rhs => rw [vec_eq_sum_single x, vec_eq_sum_single y]
  rw [map_sum, map_sum, tPure_sum_left]
  conv_lhs => unfold tPure
  simp only [Fin.cast_eq_self]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, tPure_sum_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, map_smul, map_smul, tensorHom_tBasis, tPure_smul_left, tPure_smul_right, mul_smul]

/-- Tensor unit `𝟙_ (FusionCat D)`. -/
def tensorUnit (D : FusionData) : FusionCat D :=
  ⟨fun i => ⟨if D.U i then Finsupp.single 0 1 else 0⟩⟩

private lemma unit_dim_pos {i : Fin 2} {p : ℤ} (a : Fin (((tensorUnit D).c i).dim p)) :
    D.U i = true ∧ p = 0 := by
  have hpos : 0 < ((tensorUnit D).c i).dim p := Fin.pos a
  dsimp only [tensorUnit] at hpos
  cases hU : D.U i
  · simp [hU] at hpos
  · simp only [hU, ↓reduceIte] at hpos
    by_cases hp : p = 0
    · exact ⟨rfl, hp⟩
    · simp [hp] at hpos

private lemma unit_dim_eq_one {i : Fin 2} (hU : D.U i = true) :
    ((tensorUnit D).c i).dim 0 = 1 := by
  dsimp only [tensorUnit]
  simp [hU]

/-- Canonical unit basis index in `Fin (((tensorUnit D).c i).dim 0)` when `D.U i = true`. -/
def unitFin {i : Fin 2} (hU : D.U i = true) : Fin (((tensorUnit D).c i).dim 0) :=
  ⟨0, by rw [unit_dim_eq_one hU]; exact Nat.zero_lt_one⟩

private lemma unit_fin_eq {i : Fin 2} (hU : D.U i = true)
    (a : Fin (((tensorUnit D).c i).dim 0)) : a = unitFin hU := by
  apply Fin.ext
  have ha : a.1 < 1 := by rw [← unit_dim_eq_one hU]; exact a.2
  dsimp only [unitFin]
  omega

/-- Left unitor `𝟙 ⊗ X ≅ X`. -/
def leftUnitor (X : FusionCat D) : tensorObj D (tensorUnit D) X ≅ X where
  hom := ⟨fun l => ⟨fun n => tLift fun i j hN p a b =>
    let hp : p = 0 := (unit_dim_pos a).2
    let hj : j = l := (D.unitL_eq (unit_dim_pos a).1 hN).1
    Pi.single (Fin.cast (by rw [hj, hp, sub_zero]) b) (1 : ZMod 5)⟩⟩
  inv := ⟨fun l => ⟨fun n =>
    { toFun := fun x =>
        ∑ b : Fin ((X.c l).dim n),
          x b • tBasis (D.N_uIdx_left l) 0 (unitFin (D.rigid_unit l).1)
            (Fin.cast (congrArg (X.c l).dim (sub_zero n).symm) b)
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by simp [mul_smul, Finset.smul_sum] }⟩⟩
  hom_inv_id := Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => by
    obtain ⟨hU, rfl⟩ := unit_dim_pos a
    obtain ⟨rfl, rfl⟩ := D.unitL_eq hU hN
    simp only [comp_c, id_c, GrVec.comp_f, GrVec.id_f, LinearMap.comp_apply, LinearMap.id_apply,
      tLift_tBasis]
    change ∑ b' : Fin ((X.c j).dim n),
      (Pi.single (M := fun _ => ZMod 5) (Fin.cast (by simp) b) (1 : ZMod 5)) b' •
        tBasis (D.N_uIdx_left j) 0 (unitFin (D.rigid_unit j).1)
          (Fin.cast (congrArg (X.c j).dim (sub_zero n).symm) b') = tBasis hN 0 a b
    have hsum : ∀ b' : Fin ((X.c j).dim n),
        (Pi.single (M := fun _ => ZMod 5) (Fin.cast (by simp) b) (1 : ZMod 5)) b' •
          tBasis (D.N_uIdx_left j) 0 (unitFin (D.rigid_unit j).1)
            (Fin.cast (congrArg (X.c j).dim (sub_zero n).symm) b') =
          if b' = Fin.cast (by simp) b then
            tBasis (D.N_uIdx_left j) 0 (unitFin (D.rigid_unit j).1)
              (Fin.cast (congrArg (X.c j).dim (sub_zero n).symm) b')
          else 0 := by
      intro b'; by_cases h : b' = Fin.cast (by simp) b
      · subst h; simp
      · rw [Pi.single_eq_of_ne h, zero_smul, if_neg h]
    simp_rw [hsum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact tBasis_eq rfl (by rw [unit_fin_eq hU a]) (by simp)
  inv_hom_id := Hom.ext fun l => GrVec.Hom.ext fun n => linearMap_single_ext fun b => by
    simp only [comp_c, id_c, GrVec.comp_f, GrVec.id_f, LinearMap.comp_apply, LinearMap.id_apply]
    change (tLift _) (∑ b' : Fin ((X.c l).dim n),
      (Pi.single (M := fun _ => ZMod 5) b (1 : ZMod 5)) b' •
        tBasis (D.N_uIdx_left l) 0 (unitFin (D.rigid_unit l).1)
          (Fin.cast (congrArg (X.c l).dim (sub_zero n).symm) b')) = Pi.single b 1
    have hsum : ∀ b' : Fin ((X.c l).dim n),
        (Pi.single (M := fun _ => ZMod 5) b (1 : ZMod 5)) b' •
          tBasis (D.N_uIdx_left l) 0 (unitFin (D.rigid_unit l).1)
            (Fin.cast (congrArg (X.c l).dim (sub_zero n).symm) b') =
          if b' = b then
            tBasis (D.N_uIdx_left l) 0 (unitFin (D.rigid_unit l).1)
              (Fin.cast (congrArg (X.c l).dim (sub_zero n).symm) b')
          else 0 := by
      intro b'; by_cases h : b' = b
      · subst h; simp
      · rw [Pi.single_eq_of_ne h, zero_smul, if_neg h]
    simp_rw [hsum, Finset.sum_ite_eq', Finset.mem_univ, if_true, tLift_tBasis]
    rfl

@[simp] lemma leftUnitor_hom_tBasis (X : FusionCat D) {n : ℤ} {l i j : Fin 2}
    (hN : D.N i j l = true) (p : ℤ)
    (a : Fin (((tensorUnit D).c i).dim p)) (b : Fin ((X.c j).dim (n - p))) :
    ((leftUnitor X).hom.c l).f n (tBasis hN p a b) =
      Pi.single (Fin.cast (by
        rw [(D.unitL_eq (unit_dim_pos a).1 hN).1, (unit_dim_pos a).2, sub_zero]) b) 1 :=
  tLift_tBasis _ hN p a b

/-- Right unitor `X ⊗ 𝟙 ≅ X`. -/
def rightUnitor (X : FusionCat D) : tensorObj D X (tensorUnit D) ≅ X where
  hom := ⟨fun l => ⟨fun n => tLift fun i j hN p a b =>
    let hnp : n - p = 0 := (unit_dim_pos b).2
    let hi : i = l := (D.unitR_eq (unit_dim_pos b).1 hN).1
    Pi.single (Fin.cast (by rw [hi, show p = n by omega]) a) (1 : ZMod 5)⟩⟩
  inv := ⟨fun l => ⟨fun n =>
    { toFun := fun x =>
        ∑ a : Fin ((X.c l).dim n),
          x a • tBasis (D.N_uIdx_right l) n a
            (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx l)).dim (sub_self n).symm)
              (unitFin (D.rigid_unit l).1))
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by simp [mul_smul, Finset.smul_sum] }⟩⟩
  hom_inv_id := Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => by
    obtain ⟨hU, hnp⟩ := unit_dim_pos b
    obtain ⟨rfl, rfl⟩ := D.unitR_eq hU hN
    have hp : p = n := by omega
    subst hp
    simp only [comp_c, id_c, GrVec.comp_f, GrVec.id_f, LinearMap.comp_apply, LinearMap.id_apply,
      tLift_tBasis]
    change ∑ a' : Fin ((X.c i).dim p),
      (Pi.single (M := fun _ => ZMod 5) (Fin.cast rfl a) (1 : ZMod 5)) a' •
        tBasis (D.N_uIdx_right i) p a'
          (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx i)).dim (sub_self p).symm)
            (unitFin (D.rigid_unit i).1)) = tBasis hN p a b
    have hsum : ∀ a' : Fin ((X.c i).dim p),
        (Pi.single (M := fun _ => ZMod 5) a (1 : ZMod 5)) a' •
          tBasis (D.N_uIdx_right i) p a'
            (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx i)).dim (sub_self p).symm)
              (unitFin (D.rigid_unit i).1)) =
          if a' = a then
            tBasis (D.N_uIdx_right i) p a'
              (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx i)).dim (sub_self p).symm)
                (unitFin (D.rigid_unit i).1))
          else 0 := by
      intro a'; by_cases h : a' = a
      · subst h; simp
      · rw [Pi.single_eq_of_ne h, zero_smul, if_neg h]
    simp only [Fin.cast_eq_self]
    simp_rw [hsum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine tBasis_eq rfl rfl ?_
    have h1 : ((tensorUnit D).c (D.uIdx i)).dim (p - p) = 1 := by
      rw [sub_self]; exact unit_dim_eq_one hU
    have hb1 : b.1 < 1 := by rw [← h1]; exact b.2
    simp only [Fin.val_cast, unitFin]
    omega
  inv_hom_id := Hom.ext fun l => GrVec.Hom.ext fun n => linearMap_single_ext fun a => by
    simp only [comp_c, id_c, GrVec.comp_f, GrVec.id_f, LinearMap.comp_apply, LinearMap.id_apply]
    change (tLift _) (∑ a' : Fin ((X.c l).dim n),
      (Pi.single (M := fun _ => ZMod 5) a (1 : ZMod 5)) a' •
        tBasis (D.N_uIdx_right l) n a'
          (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx l)).dim (sub_self n).symm)
            (unitFin (D.rigid_unit l).1))) = Pi.single a 1
    have hsum : ∀ a' : Fin ((X.c l).dim n),
        (Pi.single (M := fun _ => ZMod 5) a (1 : ZMod 5)) a' •
          tBasis (D.N_uIdx_right l) n a'
            (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx l)).dim (sub_self n).symm)
              (unitFin (D.rigid_unit l).1)) =
          if a' = a then
            tBasis (D.N_uIdx_right l) n a'
              (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx l)).dim (sub_self n).symm)
                (unitFin (D.rigid_unit l).1))
          else 0 := by
      intro a'; by_cases h : a' = a
      · subst h; simp
      · rw [Pi.single_eq_of_ne h, zero_smul, if_neg h]
    simp_rw [hsum, Finset.sum_ite_eq', Finset.mem_univ, if_true, tLift_tBasis]
    rfl

@[simp] lemma rightUnitor_hom_tBasis (X : FusionCat D) {n : ℤ} {l i j : Fin 2}
    (hN : D.N i j l = true) (p : ℤ)
    (a : Fin ((X.c i).dim p)) (b : Fin (((tensorUnit D).c j).dim (n - p))) :
    ((rightUnitor X).hom.c l).f n (tBasis hN p a b) =
      Pi.single (Fin.cast (by
        have hnp : n - p = 0 := (unit_dim_pos b).2
        rw [(D.unitR_eq (unit_dim_pos b).1 hN).1, show p = n by omega]) a) 1 :=
  tLift_tBasis _ hN p a b

/-- Value of `(associator X Y Z).hom` on a decoded basis triple `(idx, c)`. -/
def assocHomVal {X Y Z : FusionCat D} {n : ℤ} {l m k : Fin 2} {p_xy : ℤ}
    (idx : TIdx D X Y p_xy m) (c : Fin ((Z.c k).dim (n - p_xy))) :
    ((tensorObj D X (tensorObj D Y Z)).c l).V n :=
  ∑ n' : Fin 2,
    if h : D.N idx.2.1 k n' = true ∧ D.N idx.1 n' l = true then
      D.F idx.1 idx.2.1 k l m n' •
        tBasis h.2 idx.2.2.2.1.1 idx.2.2.2.2.1
          (tIdxFin h.1 (p_xy - idx.2.2.2.1.1) idx.2.2.2.2.2
            (Fin.cast (congrArg (Z.c k).dim
              (show n - p_xy = n - idx.2.2.2.1.1 - (p_xy - idx.2.2.2.1.1) by omega)) c))
    else 0

/-- Value of `(associator X Y Z).inv` on a decoded basis triple `(a, idx)`. -/
def assocInvVal {X Y Z : FusionCat D} {n : ℤ} {l i n' : Fin 2} {p_x : ℤ}
    (a : Fin ((X.c i).dim p_x)) (idx : TIdx D Y Z (n - p_x) n') :
    ((tensorObj D (tensorObj D X Y) Z).c l).V n :=
  ∑ m : Fin 2,
    if h : D.N i idx.1 m = true ∧ D.N m idx.2.1 l = true then
      D.Finv i idx.1 idx.2.1 l n' m •
        tBasis h.2 (p_x + idx.2.2.2.1.1)
          (tIdxFin h.1 p_x a
            (Fin.cast (congrArg (Y.c idx.1).dim
              (show idx.2.2.2.1.1 = p_x + idx.2.2.2.1.1 - p_x by omega)) idx.2.2.2.2.1))
          (Fin.cast (congrArg (Z.c idx.2.1).dim
            (show n - p_x - idx.2.2.2.1.1 = n - (p_x + idx.2.2.2.1.1) by omega)) idx.2.2.2.2.2)
    else 0

/-- Associator `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)`. -/
def associator (X Y Z : FusionCat D) :
    tensorObj D (tensorObj D X Y) Z ≅ tensorObj D X (tensorObj D Y Z) where
  hom := ⟨fun l => ⟨fun n => tLift fun m k _ p_xy ab c =>
    assocHomVal (l := l) ((tEquiv D X Y p_xy m).symm ab) c⟩⟩
  inv := ⟨fun l => ⟨fun n => tLift fun i n' _ p_x a bc =>
    assocInvVal (l := l) a ((tEquiv D Y Z (n - p_x) n').symm bc)⟩⟩
  hom_inv_id := Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun m k h_mkl p_xy ab c => by
    simp only [comp_c, id_c, GrVec.comp_f, GrVec.id_f, LinearMap.comp_apply, LinearMap.id_apply,
      tLift_tBasis]
    set idx := (tEquiv D X Y p_xy m).symm ab with hidx
    rcases idx with ⟨i, j, ⟨h_ijm⟩, ⟨p_x, hp_x⟩, ⟨a, b⟩⟩
    dsimp only at a b
    have hab : ab = tIdxFin h_ijm p_x a b :=
      (Equiv.symm_apply_eq (tEquiv D X Y p_xy m)).mp hidx.symm
    dsimp only [assocHomVal]
    rw [map_sum]
    have hstep : ∀ n' : Fin 2,
        (tLift fun i' n'' _ p_x' a' bc' =>
          assocInvVal (l := l) a' ((tEquiv D Y Z (n - p_x') n'').symm bc'))
          (if h : D.N j k n' = true ∧ D.N i n' l = true then
            D.F i j k l m n' •
              tBasis h.2 p_x a
                (tIdxFin h.1 (p_xy - p_x) b
                  (Fin.cast (congrArg (Z.c k).dim (show n - p_xy = n - p_x - (p_xy - p_x) by omega))
                    c))
          else 0) =
        ∑ m' : Fin 2,
          if hm' : D.N i j m' = true ∧ D.N m' k l = true then
            (if D.N j k n' && D.N i n' l then
              D.F i j k l m n' * D.Finv i j k l n' m' else 0) •
              tBasis hm'.2 p_xy (tIdxFin hm'.1 p_x a b) c
          else 0 := by
      intro n'
      by_cases h : D.N j k n' = true ∧ D.N i n' l = true
      · simp only [h, and_self, ↓reduceDIte, Bool.and_self, ↓reduceIte, map_smul, tLift_tBasis]
        dsimp only [tIdxFin]
        rw [Equiv.symm_apply_apply]
        dsimp only [assocInvVal, mkTIdx]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun m' _ => ?_
        by_cases hm' : D.N i j m' = true ∧ D.N m' k l = true
        · simp only [hm', and_self, ↓reduceDIte, ← mul_smul]
          congr 1
          exact tBasis_eq (by omega) (tIdxFin_eq (by omega) rfl rfl (by simp)) (by simp)
        · simp [hm']
      · have hbool : (D.N j k n' && D.N i n' l) = false := by
          cases h1 : D.N j k n' <;> cases h2 : D.N i n' l <;> simp_all
        simp [h, hbool]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hfin : ∀ m' : Fin 2,
        (∑ n' : Fin 2,
          if hm' : D.N i j m' = true ∧ D.N m' k l = true then
            (if D.N j k n' && D.N i n' l then
              D.F i j k l m n' * D.Finv i j k l n' m' else 0) •
              tBasis hm'.2 p_xy (tIdxFin hm'.1 p_x a b) c
          else 0) =
        if m' = m then tBasis h_mkl p_xy ab c else 0 := by
      intro m'
      by_cases hm' : D.N i j m' = true ∧ D.N m' k l = true
      · simp only [hm', and_self, ↓reduceDIte, ← Finset.sum_smul]
        rw [D.Finv_left i j k l m m' h_ijm h_mkl hm'.1 hm'.2]
        by_cases heq : m = m'
        · subst heq; simp [hab]
        · simp [heq, Ne.symm heq]
      · have hne : m' ≠ m := fun heq => hm' (heq ▸ ⟨h_ijm, h_mkl⟩)
        simp [hm', hne]
    simp_rw [hfin, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  inv_hom_id := Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i n' h_inl p_x a bc => by
    simp only [comp_c, id_c, GrVec.comp_f, GrVec.id_f, LinearMap.comp_apply, LinearMap.id_apply,
      tLift_tBasis]
    set idx := (tEquiv D Y Z (n - p_x) n').symm bc with hidx
    rcases idx with ⟨j, k, ⟨h_jkn⟩, ⟨p_y, hp_y⟩, ⟨b, c⟩⟩
    dsimp only at b c
    have hbc : bc = tIdxFin h_jkn p_y b c :=
      (Equiv.symm_apply_eq (tEquiv D Y Z (n - p_x) n')).mp hidx.symm
    dsimp only [assocInvVal]
    rw [map_sum]
    have hstep : ∀ m : Fin 2,
        (tLift fun m' k' _ p_xy' ab' c' =>
          assocHomVal (l := l) ((tEquiv D X Y p_xy' m').symm ab') c')
          (if h : D.N i j m = true ∧ D.N m k l = true then
            D.Finv i j k l n' m •
              tBasis h.2 (p_x + p_y)
                (tIdxFin h.1 p_x a
                  (Fin.cast (congrArg (Y.c j).dim (show p_y = p_x + p_y - p_x by omega)) b))
                (Fin.cast (congrArg (Z.c k).dim (show n - p_x - p_y = n - (p_x + p_y) by omega)) c)
          else 0) =
        ∑ n'' : Fin 2,
          if hn'' : D.N j k n'' = true ∧ D.N i n'' l = true then
            (if D.N i j m && D.N m k l then
              D.Finv i j k l n' m * D.F i j k l m n'' else 0) •
              tBasis hn''.2 p_x a (tIdxFin hn''.1 p_y b c)
          else 0 := by
      intro m
      by_cases h : D.N i j m = true ∧ D.N m k l = true
      · simp only [h, and_self, ↓reduceDIte, Bool.and_self, ↓reduceIte, map_smul, tLift_tBasis]
        dsimp only [tIdxFin]
        rw [Equiv.symm_apply_apply]
        dsimp only [assocHomVal, mkTIdx]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun n'' _ => ?_
        by_cases hn'' : D.N j k n'' = true ∧ D.N i n'' l = true
        · simp only [hn'', and_self, ↓reduceDIte, ← mul_smul]
          congr 1
          exact tBasis_eq rfl rfl (tIdxFin_eq rfl (by omega) (by simp) (by simp))
        · simp [hn'']
      · have hbool : (D.N i j m && D.N m k l) = false := by
          cases h1 : D.N i j m <;> cases h2 : D.N m k l <;> simp_all
        simp [h, hbool]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hfin : ∀ n'' : Fin 2,
        (∑ m : Fin 2,
          if hn'' : D.N j k n'' = true ∧ D.N i n'' l = true then
            (if D.N i j m && D.N m k l then
              D.Finv i j k l n' m * D.F i j k l m n'' else 0) •
              tBasis hn''.2 p_x a (tIdxFin hn''.1 p_y b c)
          else 0) =
        if n'' = n' then tBasis h_inl p_x a bc else 0 := by
      intro n''
      by_cases hn'' : D.N j k n'' = true ∧ D.N i n'' l = true
      · simp only [hn'', and_self, ↓reduceDIte, ← Finset.sum_smul]
        rw [D.Finv_right i j k l n' n'' h_jkn h_inl hn''.1 hn''.2]
        by_cases heq : n' = n''
        · subst heq; simp [hbc]
        · simp [heq, Ne.symm heq]
      · have hne : n'' ≠ n' := fun heq => hn'' (heq ▸ ⟨h_jkn, h_inl⟩)
        simp [hn'', hne]
    simp_rw [hfin, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma associator_hom_tBasis {X Y Z : FusionCat D} {n : ℤ} {l m i j k : Fin 2}
    (h_ijm : D.N i j m = true) (h_mkl : D.N m k l = true) (p_x p_xy : ℤ)
    (a : Fin ((X.c i).dim p_x)) (b : Fin ((Y.c j).dim (p_xy - p_x)))
    (c : Fin ((Z.c k).dim (n - p_xy))) :
    ((associator X Y Z).hom.c l).f n (tBasis h_mkl p_xy (tIdxFin h_ijm p_x a b) c) =
      ∑ n' : Fin 2,
        if h : D.N j k n' = true ∧ D.N i n' l = true then
          D.F i j k l m n' •
            tBasis h.2 p_x a
              (tIdxFin h.1 (p_xy - p_x) b
                (Fin.cast (congrArg (Z.c k).dim
                  (show n - p_xy = n - p_x - (p_xy - p_x) by omega)) c))
        else 0 := by
  change (tLift fun m' k' _ p_xy' ab' c' =>
    assocHomVal (l := l) ((tEquiv D X Y p_xy' m').symm ab') c')
    (tBasis h_mkl p_xy (tIdxFin h_ijm p_x a b) c) = _
  rw [tLift_tBasis]
  dsimp only [tIdxFin]
  rw [Equiv.symm_apply_apply]
  rfl

private lemma associator_inv_tBasis {X Y Z : FusionCat D} {n : ℤ} {l i j k n' : Fin 2}
    (h_jkn : D.N j k n' = true) (h_inl : D.N i n' l = true) (p_x p_y : ℤ)
    (a : Fin ((X.c i).dim p_x)) (b : Fin ((Y.c j).dim p_y))
    (c : Fin ((Z.c k).dim (n - p_x - p_y))) :
    ((associator X Y Z).inv.c l).f n (tBasis h_inl p_x a (tIdxFin h_jkn p_y b c)) =
      ∑ m : Fin 2,
        if h : D.N i j m = true ∧ D.N m k l = true then
          D.Finv i j k l n' m •
            tBasis h.2 (p_x + p_y)
              (tIdxFin h.1 p_x a
                (Fin.cast (congrArg (Y.c j).dim (show p_y = p_x + p_y - p_x by omega)) b))
              (Fin.cast (congrArg (Z.c k).dim
                (show n - p_x - p_y = n - (p_x + p_y) by omega)) c)
        else 0 := by
  change (tLift fun i' n'' _ p_x' a' bc' =>
    assocInvVal (l := l) a' ((tEquiv D Y Z (n - p_x') n'').symm bc'))
    (tBasis h_inl p_x a (tIdxFin h_jkn p_y b c)) = _
  rw [tLift_tBasis]
  dsimp only [tIdxFin]
  rw [Equiv.symm_apply_apply]
  rfl

private lemma associator_hom_tPure {X Y Z : FusionCat D} {n : ℤ} {l m i j k : Fin 2}
    (h_ijm : D.N i j m = true) (h_mkl : D.N m k l = true) {p q r : ℤ}
    (hpqr : p + q + r = n)
    (x : (X.c i).V p) (y : (Y.c j).V q) (z : (Z.c k).V r) :
    ((associator X Y Z).hom.c l).f n
        (tPure h_mkl hpqr (tPure h_ijm (rfl : p + q = p + q) x y) z) =
      ∑ n' : Fin 2,
        if h : D.N j k n' = true ∧ D.N i n' l = true then
          D.F i j k l m n' •
            tPure h.2 (show p + (q + r) = n by omega) x
              (tPure h.1 (rfl : q + r = q + r) y z)
        else 0 := by
  have hr : r = n - (p + q) := by omega
  subst hr
  have h1 : ∀ (a : Fin ((X.c i).dim p)) (b : Fin ((Y.c j).dim q))
      (c : Fin ((Z.c k).dim (n - (p + q)))),
      ((associator X Y Z).hom.c l).f n
          (tPure h_mkl hpqr
            (tPure h_ijm (rfl : p + q = p + q) (Pi.single a 1) (Pi.single b 1))
            (Pi.single c 1)) =
        ∑ n' : Fin 2,
          if h : D.N j k n' = true ∧ D.N i n' l = true then
            D.F i j k l m n' •
              tPure h.2 (show p + (q + (n - (p + q))) = n by omega)
                (Pi.single a 1)
                (tPure h.1 (rfl : q + (n - (p + q)) = q + (n - (p + q)))
                  (Pi.single b 1) (Pi.single c 1))
          else 0 := by
    intro a b c
    rw [tPure_single h_ijm rfl a b]
    change ((associator X Y Z).hom.c l).f n
      (tPure h_mkl hpqr (Pi.single (tIdxFin h_ijm p a _) 1) (Pi.single c 1)) = _
    rw [tPure_single h_mkl hpqr, associator_hom_tBasis]
    refine Finset.sum_congr rfl fun n' _ => ?_
    by_cases h : D.N j k n' = true ∧ D.N i n' l = true
    · simp only [h, and_self, ↓reduceDIte]
      rw [tPure_single h.1 rfl b c]
      change D.F i j k l m n' • _ =
        D.F i j k l m n' • tPure h.2 _ (Pi.single a 1) (Pi.single (tIdxFin h.1 q b _) 1)
      rw [tPure_single h.2]
      congr 1
      refine tBasis_eq rfl rfl ?_
      rw [Fin.val_cast]
      exact tIdxFin_eq (by omega) (by omega) (by simp) (by simp)
    · simp [h]
  conv_lhs => rw [vec_eq_sum_single x, vec_eq_sum_single y, vec_eq_sum_single z]
  conv_rhs => rw [vec_eq_sum_single x, vec_eq_sum_single y, vec_eq_sum_single z]
  rw [tPure_sum_left, tPure_sum_left, map_sum]
  simp_rw [tPure_sum_right, tPure_sum_left, map_sum,
    tPure_smul_left, tPure_smul_right, tPure_smul_left, map_smul, h1]
  simp only [Finset.smul_sum]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n' _ => ?_
  by_cases h : D.N j k n' = true ∧ D.N i n' l = true
  · simp only [h, and_self, ↓reduceDIte]
    simp_rw [tPure_sum_right, Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs => arg 2; ext a; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [tPure_smul_right, ← mul_smul]
    congr 1; ring
  · simp [h]

private lemma castV_single {m₁ m₂ : ℕ} (hm : m₁ = m₂) (a : Fin m₁) :
    GrVec.castV hm (Pi.single (M := fun _ => ZMod 5) a (1 : ZMod 5)) =
      Pi.single (Fin.cast hm a) 1 := by
  subst hm; rfl

instance : MonoidalCategory (FusionCat D) where
  tensorObj := tensorObj D
  whiskerLeft X {_ _} h := tensorHom (𝟙 X) h
  whiskerRight {_ _} g Y := tensorHom g (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := tensorUnit D
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor
  tensorHom_def g h := Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => by
    simp only [comp_c, GrVec.comp_f, LinearMap.comp_apply, tensorHom_tBasis, tensorHom_tPure,
      id_c, GrVec.id_f, LinearMap.id_apply]
  id_tensorHom_id X Y := Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => by
    simp only [tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply, tPure_single_sub]
  tensorHom_comp_tensorHom g₁ h₁ g₂ h₂ :=
    Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => by
      simp only [comp_c, GrVec.comp_f, LinearMap.comp_apply, tensorHom_tBasis, tensorHom_tPure]
  whiskerLeft_id X Y := Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => by
    simp only [tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply, tPure_single_sub]
  id_whiskerRight X Y := Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => by
    simp only [tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply, tPure_single_sub]
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ :=
    Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun m k h_mkl p_xy ab c => by
      set idx := (tEquiv D X₁ X₂ p_xy m).symm ab with hidx
      rcases idx with ⟨i, j, ⟨h_ijm⟩, ⟨p_x, hp_x⟩, ⟨a, b⟩⟩
      dsimp only at a b
      have hab : ab = tIdxFin h_ijm p_x a b :=
        (Equiv.symm_apply_eq (tEquiv D X₁ X₂ p_xy m)).mp hidx.symm
      rw [hab]
      simp only [comp_c, GrVec.comp_f, LinearMap.comp_apply]
      rw [tensorHom_tBasis, associator_hom_tBasis]
      change ((associator Y₁ Y₂ Y₃).hom.c l).f n
          (tPure h_mkl (add_sub_cancel p_xy n)
            (((tensorHom f₁ f₂).c m).f p_xy (tBasis h_ijm p_x a b))
            ((f₃.c k).f (n - p_xy) (Pi.single c 1))) = _
      rw [tensorHom_tBasis]
      have hpqr : p_x + (p_xy - p_x) + (n - p_xy) = n := by omega
      have hL : ∀ {s₁ s₂ : ℤ} (hs : s₁ = s₂)
          (h1a : p_x + (p_xy - p_x) = s₁) (h1b : s₁ + (n - p_xy) = n)
          (h2a : p_x + (p_xy - p_x) = s₂) (h2b : s₂ + (n - p_xy) = n)
          (u : (Y₁.c i).V p_x) (v : (Y₂.c j).V (p_xy - p_x)) (w : (Y₃.c k).V (n - p_xy)),
          tPure h_mkl h1b (tPure h_ijm h1a u v) w =
          tPure h_mkl h2b (tPure h_ijm h2a u v) w := by
        intro s₁ s₂ hs _ _ _ _ u v w; subst hs; rfl
      rw [hL (show p_xy = p_x + (p_xy - p_x) by omega)
        (add_sub_cancel p_x p_xy) (add_sub_cancel p_xy n) rfl hpqr,
        associator_hom_tPure h_ijm h_mkl hpqr, map_sum]
      refine Finset.sum_congr rfl fun n' _ => ?_
      by_cases h : D.N j k n' = true ∧ D.N i n' l = true
      · simp only [h, and_self, ↓reduceDIte, map_smul, tensorHom_tBasis]
        congr 1
        change _ = tPure h.2 (add_sub_cancel p_x n) ((f₁.c i).f p_x (Pi.single a 1))
          (((tensorHom f₂ f₃).c n').f (n - p_x)
            (tBasis h.1 (p_xy - p_x) b
              (Fin.cast (congrArg (X₃.c k).dim (show n - p_xy = n - p_x - (p_xy - p_x) by omega))
                c)))
        rw [tensorHom_tBasis]
        have hsub : (p_xy - p_x) + (n - p_xy) = n - p_x := by omega
        have hR : ∀ {s₁ s₂ : ℤ} (hs : s₁ = s₂)
            (h1a : (p_xy - p_x) + (n - p_xy) = s₁) (h1b : p_x + s₁ = n)
            (h2a : (p_xy - p_x) + (n - p_xy) = s₂) (h2b : p_x + s₂ = n)
            (u : (Y₂.c j).V (p_xy - p_x)) (v : (Y₃.c k).V (n - p_xy)),
            tPure h.2 h1b ((f₁.c i).f p_x (Pi.single a 1)) (tPure h.1 h1a u v) =
            tPure h.2 h2b ((f₁.c i).f p_x (Pi.single a 1)) (tPure h.1 h2a u v) := by
          intro s₁ s₂ hs _ _ _ _ u v; subst hs; rfl
        rw [hR hsub rfl (by omega) hsub (add_sub_cancel p_x n)]
        have hsub2 : n - p_x - (p_xy - p_x) = n - p_xy := by omega
        have hcast_f : (f₃.c k).f (n - p_x - (p_xy - p_x))
            (Pi.single (Fin.cast (congrArg (X₃.c k).dim hsub2.symm) c) 1) =
            GrVec.castV (congrArg (Y₃.c k).dim hsub2.symm)
              ((f₃.c k).f (n - p_xy) (Pi.single c 1)) := by
          have := LinearMap.congr_fun (GrVec.castV_nat (f₃.c k) hsub2.symm) (Pi.single c 1)
          simp only [LinearMap.comp_apply] at this
          rw [← this, castV_single]
        rw [hcast_f, tPure_cast_right h.1 hsub2.symm]
      · simp [h]
  leftUnitor_naturality {X Y} f :=
    Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => by
      obtain ⟨hU, rfl⟩ := unit_dim_pos a
      obtain ⟨rfl, rfl⟩ := D.unitL_eq hU hN
      simp only [comp_c, GrVec.comp_f, LinearMap.comp_apply, tensorHom_tBasis, id_c, GrVec.id_f,
        LinearMap.id_apply, leftUnitor_hom_tBasis]
      have h0 : n - 0 = n := sub_zero n
      have hcast : ∀ {s : ℤ} (hs : s = n) (b' : Fin ((X.c j).dim s)),
          ((leftUnitor Y).hom.c j).f n
            (tPure hN (show 0 + s = n by omega) (Pi.single a 1) ((f.c j).f s (Pi.single b' 1))) =
          (f.c j).f n (Pi.single (Fin.cast (congrArg (X.c j).dim hs) b') 1) := by
        intro s hs b'; subst hs
        set y := (f.c j).f s (Pi.single b' 1)
        unfold tPure; rw [map_sum]
        have ha : ∀ a' : Fin (((tensorUnit D).c (D.uIdx j)).dim 0),
            ((leftUnitor Y).hom.c j).f s (∑ b'' : Fin ((Y.c j).dim s),
              ((Pi.single (M := fun _ => ZMod 5) a (1 : ZMod 5)) a' * y b'') •
                tBasis hN 0 a' (Fin.cast (congrArg (Y.c j).dim (sub_zero s).symm) b'')) =
            if a' = a then y else 0 := by
          intro a'
          by_cases ha' : a' = a
          · subst ha'
            rw [map_sum]
            have hb : ∀ b'' : Fin ((Y.c j).dim s),
                ((leftUnitor Y).hom.c j).f s
                  (((Pi.single (M := fun _ => ZMod 5) a' (1 : ZMod 5)) a' * y b'') •
                    tBasis hN 0 a' (Fin.cast (congrArg (Y.c j).dim (sub_zero s).symm) b'')) =
                y b'' • Pi.single (M := fun _ => ZMod 5) b'' (1 : ZMod 5) := by
              intro b''
              rw [map_smul, leftUnitor_hom_tBasis, Pi.single_eq_same, one_mul]
              congr 1
            rw [if_pos rfl]
            simp_rw [hb]
            exact (vec_eq_sum_single y).symm
          · rw [if_neg ha']
            rw [map_sum]
            refine Finset.sum_eq_zero fun b'' _ => ?_
            rw [Pi.single_eq_of_ne ha', zero_mul, zero_smul, map_zero]
        simp_rw [ha, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rfl
      exact hcast h0 b
  rightUnitor_naturality {X Y} f :=
    Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => by
      obtain ⟨hU, hnp⟩ := unit_dim_pos b
      obtain ⟨rfl, rfl⟩ := D.unitR_eq hU hN
      have hp : p = n := by omega
      subst hp
      simp only [comp_c, GrVec.comp_f, LinearMap.comp_apply, tensorHom_tBasis, id_c, GrVec.id_f,
        LinearMap.id_apply, rightUnitor_hom_tBasis]
      set x := (f.c i).f p (Pi.single a 1)
      unfold tPure
      simp only [Fin.cast_eq_self]
      rw [map_sum]
      have ha : ∀ a' : Fin ((Y.c i).dim p),
          ((rightUnitor Y).hom.c i).f p
            (∑ b' : Fin (((tensorUnit D).c (D.uIdx i)).dim (p - p)),
              (x a' * (Pi.single (M := fun _ => ZMod 5) b (1 : ZMod 5)) b') •
                tBasis hN p a' b') =
          x a' • Pi.single (M := fun _ => ZMod 5) a' (1 : ZMod 5) := by
        intro a'; rw [map_sum]
        have hb : ∀ b' : Fin (((tensorUnit D).c (D.uIdx i)).dim (p - p)),
            ((rightUnitor Y).hom.c i).f p
              ((x a' * (Pi.single (M := fun _ => ZMod 5) b (1 : ZMod 5)) b') •
                tBasis hN p a' b') =
            if b' = b then x a' • Pi.single (M := fun _ => ZMod 5) a' (1 : ZMod 5) else 0 := by
          intro b'
          by_cases hb' : b' = b
          · subst hb'
            rw [map_smul, rightUnitor_hom_tBasis, Pi.single_eq_same, mul_one, if_pos rfl]
            congr 1
          · rw [Pi.single_eq_of_ne hb', mul_zero, zero_smul, map_zero, if_neg hb']
        simp_rw [hb, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp_rw [ha]
      exact (vec_eq_sum_single x).symm
  pentagon W X Y Z :=
    Hom.ext fun q => GrVec.Hom.ext fun deg => tBasis_ext fun m₂ p h_m2pq p_wxy wxy d => by
      set idx2 := (tEquiv D (tensorObj D W X) Y p_wxy m₂).symm wxy with hidx2
      rcases idx2 with ⟨m₁, k, ⟨h_m1km2⟩, ⟨p_wx, hp_wx⟩, ⟨wx, c⟩⟩
      dsimp only at wx c
      have hwxy : wxy = tIdxFin h_m1km2 p_wx wx c :=
        (Equiv.symm_apply_eq (tEquiv D (tensorObj D W X) Y p_wxy m₂)).mp hidx2.symm
      set idx1 := (tEquiv D W X p_wx m₁).symm wx with hidx1
      rcases idx1 with ⟨i, j, ⟨h_ijm1⟩, ⟨p_w, hp_w⟩, ⟨a, b⟩⟩
      dsimp only at a b
      have hwx : wx = tIdxFin h_ijm1 p_w a b :=
        (Equiv.symm_apply_eq (tEquiv D W X p_wx m₁)).mp hidx1.symm
      rw [hwxy, hwx]
      simp only [comp_c, GrVec.comp_f, LinearMap.comp_apply]
      rw [tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
      change ((tensorHom (𝟙 W) (associator X Y Z).hom).c q).f deg
        (((associator W (tensorObj D X Y) Z).hom.c q).f deg
          (tPure h_m2pq (add_sub_cancel p_wxy deg)
            (((associator W X Y).hom.c m₂).f p_wxy (tBasis h_m1km2 p_wx (tIdxFin h_ijm1 p_w a b) c))
            (Pi.single d 1))) = _
      rw [associator_hom_tBasis, tPure_sum_left, map_sum, map_sum, associator_hom_tBasis, map_sum]
      have hLterm : ∀ s : Fin 2,
          ((tensorHom (𝟙 W) (associator X Y Z).hom).c q).f deg
            (((associator W (tensorObj D X Y) Z).hom.c q).f deg
              (tPure h_m2pq (add_sub_cancel p_wxy deg)
                (if hs : D.N j k s = true ∧ D.N i s m₂ = true then
                  D.F i j k m₂ m₁ s •
                    tBasis hs.2 p_w a
                      (tIdxFin hs.1 (p_wx - p_w) b
                        (Fin.cast (congrArg (Y.c k).dim
                          (show p_wxy - p_wx = p_wxy - p_w - (p_wx - p_w) by omega)) c))
                else 0) (Pi.single d 1))) =
          ∑ n₁ : Fin 2, ∑ n₂ : Fin 2,
            if hn : D.N k p n₁ = true ∧ D.N j n₁ n₂ = true ∧ D.N i n₂ q = true then
              (if D.N j k s && D.N i s m₂ && D.N s p n₂ then
                D.F i j k m₂ m₁ s * D.F i s p q m₂ n₂ * D.F j k p n₂ s n₁ else 0) •
                tBasis hn.2.2 p_w a
                  (tIdxFin hn.2.1 (p_wx - p_w) b
                    (tIdxFin hn.1 (p_wxy - p_wx)
                      (Fin.cast (congrArg (Y.c k).dim rfl) c)
                      (Fin.cast (congrArg (Z.c p).dim
                        (show deg - p_wxy = deg - p_w - (p_wx - p_w) - (p_wxy - p_wx) by omega))
                        d)))
            else 0 := by
        intro s
        by_cases hs : D.N j k s = true ∧ D.N i s m₂ = true
        · simp only [hs, and_self, ↓reduceDIte, tPure_smul_left, map_smul]
          change D.F i j k m₂ m₁ s •
            ((tensorHom (𝟙 W) (associator X Y Z).hom).c q).f deg
              (((associator W (tensorObj D X Y) Z).hom.c q).f deg
                (tPure h_m2pq (add_sub_cancel p_wxy deg)
                  (Pi.single (tIdxFin hs.2 p_w a _) 1) (Pi.single d 1))) = _
          rw [tPure_single_sub, associator_hom_tBasis, map_sum, Finset.smul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun n₂ _ => ?_
          by_cases h2 : D.N s p n₂ = true ∧ D.N i n₂ q = true
          · simp only [h2, and_self, ↓reduceDIte, map_smul, tensorHom_tBasis, id_c, GrVec.id_f,
              LinearMap.id_apply]
            change D.F i j k m₂ m₁ s • (D.F i s p q m₂ n₂ •
              tPure h2.2 (add_sub_cancel p_w deg) (Pi.single a 1)
                (((associator X Y Z).hom.c n₂).f (deg - p_w)
                  (tBasis h2.1 (p_wxy - p_w) (tIdxFin hs.1 (p_wx - p_w) b _) _))) = _
            rw [associator_hom_tBasis, tPure_sum_right, Finset.smul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun n₁ _ => ?_
            by_cases h1 : D.N k p n₁ = true ∧ D.N j n₁ n₂ = true
            · simp only [h1.1, h1.2, and_self, ↓reduceDIte,
                Bool.and_self, ↓reduceIte, tPure_smul_right, ← mul_smul]
              change (D.F i j k m₂ m₁ s * (D.F i s p q m₂ n₂ * D.F j k p n₂ s n₁)) •
                tPure h2.2 (add_sub_cancel p_w deg) (Pi.single a 1)
                  (Pi.single (tIdxFin h1.2 (p_wx - p_w) b _) 1) = _
              rw [tPure_single_sub]
              congr 1
              · ring
              · exact tBasis_eq rfl rfl (tIdxFin_eq rfl rfl rfl
                  (tIdxFin_eq rfl (by omega) (by simp) (by simp)))
            · simp [h1, tPure_zero_right]
          · simp only [h2, ↓reduceDIte, map_zero, smul_zero]
            symm
            refine Finset.sum_eq_zero fun n₁ _ => ?_
            by_cases hn : D.N k p n₁ = true ∧ D.N j n₁ n₂ = true ∧ D.N i n₂ q = true
            · have hsp : D.N s p n₂ = false := by
                cases hsp' : D.N s p n₂
                · rfl
                · exact False.elim (h2 ⟨hsp', hn.2.2⟩)
              simp [hn, hsp]
            · simp [hn]
        · have hbool : (D.N j k s && D.N i s m₂) = false := by
            cases h1 : D.N j k s <;> cases h2 : D.N i s m₂ <;> simp_all
          simp [hs, hbool, tPure_zero_left]
      have hRterm : ∀ n₁ : Fin 2,
          ((associator W X (tensorObj D Y Z)).hom.c q).f deg
            (if h1 : D.N k p n₁ = true ∧ D.N m₁ n₁ q = true then
              D.F m₁ k p q m₂ n₁ •
                tBasis h1.2 p_wx (tIdxFin h_ijm1 p_w a b)
                  (tIdxFin h1.1 (p_wxy - p_wx) c
                    (Fin.cast (congrArg (Z.c p).dim
                      (show deg - p_wxy = deg - p_wx - (p_wxy - p_wx) by omega)) d))
            else 0) =
          ∑ n₂ : Fin 2,
            if hn : D.N k p n₁ = true ∧ D.N j n₁ n₂ = true ∧ D.N i n₂ q = true then
              (D.F m₁ k p q m₂ n₁ * D.F i j n₁ q m₁ n₂) •
                tBasis hn.2.2 p_w a
                  (tIdxFin hn.2.1 (p_wx - p_w) b
                    (tIdxFin hn.1 (p_wxy - p_wx)
                      (Fin.cast (congrArg (Y.c k).dim rfl) c)
                      (Fin.cast (congrArg (Z.c p).dim
                        (show deg - p_wxy = deg - p_w - (p_wx - p_w) - (p_wxy - p_wx) by omega))
                        d)))
            else 0 := by
        intro n₁
        by_cases h1 : D.N k p n₁ = true ∧ D.N m₁ n₁ q = true
        · simp only [h1, and_self, ↓reduceDIte, map_smul, associator_hom_tBasis, Finset.smul_sum]
          refine Finset.sum_congr rfl fun n₂ _ => ?_
          by_cases h2 : D.N j n₁ n₂ = true ∧ D.N i n₂ q = true
          · simp only [h2.1, h2.2, and_self, ↓reduceDIte, ← mul_smul]
            congr 1
            exact tBasis_eq rfl rfl (tIdxFin_eq rfl rfl rfl
              (by rw [Fin.val_cast]; exact tIdxFin_eq (by omega) rfl (by simp) (by simp)))
          · simp [h2]
        · simp only [h1, ↓reduceDIte, map_zero]
          symm
          refine Finset.sum_eq_zero fun n₂ _ => ?_
          by_cases hn : D.N k p n₁ = true ∧ D.N j n₁ n₂ = true ∧ D.N i n₂ q = true
          · have hm1n1 : D.N m₁ n₁ q = false := by
              cases hh : D.N m₁ n₁ q
              · rfl
              · exact False.elim (h1 ⟨hn.1, hh⟩)
            have hFz : D.F m₁ k p q m₂ n₁ = 0 :=
              D.F_zero m₁ k p q m₂ n₁ (by simp [hm1n1])
            simp [hn, hFz]
          · simp [hn]
      simp_rw [hLterm, hRterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      by_cases hn : D.N k p n₁ = true ∧ D.N j n₁ n₂ = true ∧ D.N i n₂ q = true
      · simp only [hn, and_self, ↓reduceDIte, ← Finset.sum_smul]
        rw [D.pentagon i j k p q m₁ m₂ n₁ n₂ h_ijm1 h_m1km2 h_m2pq hn.1 hn.2.1 hn.2.2]
      · simp [hn]
  triangle X Y :=
    Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun m k h_mkl p_xu xu c => by
      set idx := (tEquiv D X (tensorUnit D) p_xu m).symm xu with hidx
      rcases idx with ⟨i, j, ⟨h_ijm⟩, ⟨p_x, hp_x⟩, ⟨a, u⟩⟩
      dsimp only at a u
      have hxu : xu = tIdxFin h_ijm p_x a u :=
        (Equiv.symm_apply_eq (tEquiv D X (tensorUnit D) p_xu m)).mp hidx.symm
      obtain ⟨hU, hpu⟩ := unit_dim_pos u
      obtain ⟨rfl, rfl⟩ := D.unitR_eq hU h_ijm
      have hpx : p_x = p_xu := by omega
      subst hpx
      rw [hxu]
      simp only [comp_c, GrVec.comp_f, LinearMap.comp_apply, associator_hom_tBasis,
        tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply, map_sum]
      change _ = tPure h_mkl (add_sub_cancel p_x n)
        (((rightUnitor X).hom.c i).f p_x (tBasis h_ijm p_x a u)) (Pi.single c 1)
      rw [rightUnitor_hom_tBasis, tPure_single_sub]
      have hR : tBasis h_mkl p_x (Fin.cast rfl a) c = tBasis h_mkl p_x a c :=
        tBasis_eq rfl (by simp) rfl
      rw [hR]
      have hterm : ∀ n' : Fin 2,
          ((tensorHom (𝟙 X) (leftUnitor Y).hom).c l).f n
            (if h : D.N (D.uIdx i) k n' = true ∧ D.N i n' l = true then
              D.F i (D.uIdx i) k l i n' •
                tBasis h.2 p_x a
                  (tIdxFin h.1 (p_x - p_x) u
                    (Fin.cast (congrArg (Y.c k).dim
                      (show n - p_x = n - p_x - (p_x - p_x) by omega)) c))
            else 0) =
          if n' = k then tBasis h_mkl p_x a c else 0 := by
        intro n'
        by_cases h : D.N (D.uIdx i) k n' = true ∧ D.N i n' l = true
        · have hkn : k = n' := (D.unitL_eq hU h.1).1
          subst hkn
          simp only [h, and_self, ↓reduceDIte, map_smul, tensorHom_tBasis, id_c, GrVec.id_f,
            LinearMap.id_apply, ↓reduceIte]
          rw [D.triangle i k l h_mkl, one_smul]
          change tPure h.2 (add_sub_cancel p_x n) (Pi.single a 1)
            (((leftUnitor Y).hom.c k).f (n - p_x) (tBasis h.1 (p_x - p_x) u _)) = _
          rw [leftUnitor_hom_tBasis, tPure_single_sub]
          exact tBasis_eq rfl rfl (by simp)
        · have hne : n' ≠ k := fun heq => by
            subst heq
            have huik : D.uIdx i = D.uIdx n' := (D.uIdx_eq i n' l h_mkl).1
            exact h ⟨huik ▸ D.N_uIdx_left n', h_mkl⟩
          simp [h, hne]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]

instance : MonoidalPreadditive (FusionCat D) where
  whiskerLeft_zero := Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => by
    change ((tensorHom (𝟙 _) 0).c l).f n (tBasis hN p a b) = 0
    rw [tensorHom_tBasis, zero_c, GrVec.zero_f, LinearMap.zero_apply, tPure_zero_right]
  zero_whiskerRight := Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => by
    change ((tensorHom 0 (𝟙 _)).c l).f n (tBasis hN p a b) = 0
    rw [tensorHom_tBasis, zero_c, GrVec.zero_f, LinearMap.zero_apply, tPure_zero_left]
  whiskerLeft_add g h := Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => by
    change ((tensorHom (𝟙 _) (g + h)).c l).f n (tBasis hN p a b) =
      ((tensorHom (𝟙 _) g).c l).f n (tBasis hN p a b) +
      ((tensorHom (𝟙 _) h).c l).f n (tBasis hN p a b)
    rw [tensorHom_tBasis, tensorHom_tBasis, tensorHom_tBasis, add_c, GrVec.add_f,
      LinearMap.add_apply, tPure_add_right]
  add_whiskerRight g h := Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => by
    change ((tensorHom (g + h) (𝟙 _)).c l).f n (tBasis hN p a b) =
      ((tensorHom g (𝟙 _)).c l).f n (tBasis hN p a b) +
      ((tensorHom h (𝟙 _)).c l).f n (tBasis hN p a b)
    rw [tensorHom_tBasis, tensorHom_tBasis, tensorHom_tBasis, add_c, GrVec.add_f,
      LinearMap.add_apply, tPure_add_left]

/-! ### Symmetric Braiding -/

/-- Koszul-signed symmetric braiding `X ⊗ Y ≅ Y ⊗ X`. -/
def braidHom (X Y : FusionCat D) : X ⊗ Y ⟶ Y ⊗ X :=
  ⟨fun l => ⟨fun n => tLift fun i j hN p a b =>
    (sign5 (p * (n - p)) * D.R i j l) •
      tBasis (D.N_symm i j l ▸ hN) (n - p) b
        (Fin.cast (congrArg (X.c i).dim (show p = n - (n - p) by omega)) a)⟩⟩

private lemma braidHom_tBasis (X Y : FusionCat D) {n : ℤ} {l i j : Fin 2}
    (hN : D.N i j l = true) (p : ℤ)
    (a : Fin ((X.c i).dim p)) (b : Fin ((Y.c j).dim (n - p))) :
    ((braidHom X Y).c l).f n (tBasis hN p a b) =
      (sign5 (p * (n - p)) * D.R i j l) •
        tBasis (D.N_symm i j l ▸ hN) (n - p) b
          (Fin.cast (congrArg (X.c i).dim (show p = n - (n - p) by omega)) a) :=
  tLift_tBasis _ hN p a b

private lemma braidHom_tPure (X Y : FusionCat D) {n : ℤ} {l i j : Fin 2}
    (hN : D.N i j l = true) {p q : ℤ} (hpq : p + q = n)
    (x : (X.c i).V p) (y : (Y.c j).V q) :
    ((braidHom X Y).c l).f n (tPure hN hpq x y) =
      (sign5 (p * q) * D.R i j l) •
        tPure (D.N_symm i j l ▸ hN) (add_comm p q ▸ hpq) y x := by
  have hq : q = n - p := by omega
  subst hq
  unfold tPure
  simp only [Fin.cast_eq_self]
  rw [map_sum, Finset.smul_sum]
  have hpush : ∀ b : Fin ((Y.c j).dim (n - p)),
      (sign5 (p * (n - p)) * D.R i j l) •
        ∑ a : Fin ((X.c i).dim p),
          (y b * x a) • tBasis (D.N_symm i j l ▸ hN) (n - p) b
            (Fin.cast (congrArg (X.c i).dim (show p = n - (n - p) by omega)) a) =
      ∑ a : Fin ((X.c i).dim p),
        (sign5 (p * (n - p)) * D.R i j l) •
          ((y b * x a) • tBasis (D.N_symm i j l ▸ hN) (n - p) b
            (Fin.cast (congrArg (X.c i).dim (show p = n - (n - p) by omega)) a)) :=
    fun _ => Finset.smul_sum
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, braidHom_tBasis, ← mul_smul, ← mul_smul]
  congr 1; ring

private lemma braidHom_symm (X Y : FusionCat D) :
    braidHom X Y ≫ braidHom Y X = 𝟙 (X ⊗ Y) :=
  Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => by
    simp only [comp_c, GrVec.comp_f, id_c, GrVec.id_f, LinearMap.comp_apply, LinearMap.id_apply]
    rw [braidHom_tBasis, map_smul, braidHom_tBasis, ← mul_smul]
    have hdeg : n - (n - p) = p := by omega
    have hsign : (sign5 (p * (n - p)) * D.R i j l) *
        (sign5 ((n - p) * (n - (n - p))) * D.R j i l) = 1 := by
      rw [hdeg, mul_comm (n - p) p]
      calc (sign5 (p * (n - p)) * D.R i j l) * (sign5 (p * (n - p)) * D.R j i l)
          = (sign5 (p * (n - p)) * sign5 (p * (n - p))) * (D.R i j l * D.R j i l) := by ring
        _ = 1 * 1 := by rw [sign5_mul_self, D.R_symm i j l hN]
        _ = 1 := one_mul 1
    rw [hsign, one_smul]
    exact tBasis_eq hdeg (by simp) (by simp)

/-- Braiding isomorphism `X ⊗ Y ≅ Y ⊗ X`. -/
def braiding (X Y : FusionCat D) : X ⊗ Y ≅ Y ⊗ X where
  hom := braidHom X Y
  inv := braidHom Y X
  hom_inv_id := braidHom_symm X Y
  inv_hom_id := braidHom_symm Y X

private lemma braiding_hexagon_forward (X Y Z : FusionCat D) :
    (α_ X Y Z).hom ≫ (braiding X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((braiding X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (braiding X Z).hom) :=
  Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun m k h_mkl p_xy ab c => by
    set idx := (tEquiv D X Y p_xy m).symm ab with hidx
    rcases idx with ⟨i, j, ⟨h_ijm⟩, ⟨p_x, hp_x⟩, ⟨a, b⟩⟩
    dsimp only at a b
    have hab : ab = tIdxFin h_ijm p_x a b :=
      (Equiv.symm_apply_eq (tEquiv D X Y p_xy m)).mp hidx.symm
    rw [hab]
    simp only [comp_c, GrVec.comp_f, LinearMap.comp_apply]
    change (((associator Y Z X).hom.c l).f n
        (((braidHom X (Y ⊗ Z)).c l).f n
          (((associator X Y Z).hom.c l).f n (tBasis h_mkl p_xy (tIdxFin h_ijm p_x a b) c)))) =
      ((tensorHom (𝟙 Y) (braidHom X Z)).c l).f n
        (((associator Y X Z).hom.c l).f n
          (((tensorHom (braidHom X Y) (𝟙 Z)).c l).f n
            (tBasis h_mkl p_xy (tIdxFin h_ijm p_x a b) c)))
    rw [associator_hom_tBasis, map_sum, map_sum]
    have hL : ∀ s : Fin 2,
        ((associator Y Z X).hom.c l).f n (((braidHom X (Y ⊗ Z)).c l).f n
          (if h : D.N j k s = true ∧ D.N i s l = true then
            D.F i j k l m s •
              tBasis h.2 p_x a
                (tIdxFin h.1 (p_xy - p_x) b
                  (Fin.cast (congrArg (Z.c k).dim (show n - p_xy = n - p_x - (p_xy - p_x) by omega))
                    c))
          else 0)) =
        ∑ n' : Fin 2,
          if hn' : D.N k i n' = true ∧ D.N j n' l = true then
            (sign5 (p_x * (n - p_x)) *
              (if D.N j k s && D.N i s l then
                D.F i j k l m s * D.R i s l * D.F j k i l s n' else 0)) •
              tBasis hn'.2 (p_xy - p_x) b
                (tIdxFin hn'.1 (n - p_xy) c
                  (Fin.cast (congrArg (X.c i).dim
                    (show p_x = n - (p_xy - p_x) - (n - p_xy) by omega)) a))
          else 0 := by
      intro s
      by_cases h : D.N j k s = true ∧ D.N i s l = true
      · simp only [h, and_self, ↓reduceDIte, Bool.and_self, ↓reduceIte, map_smul, braidHom_tBasis,
          associator_hom_tBasis, Finset.smul_sum]
        refine Finset.sum_congr rfl fun n' _ => ?_
        by_cases hn' : D.N k i n' = true ∧ D.N j n' l = true
        · simp only [hn', and_self, ↓reduceDIte, ← mul_smul]
          congr 1
          · ring
          · exact tBasis_eq rfl rfl (tIdxFin_eq rfl (by omega) (by simp) (by simp))
        · simp [hn']
      · have hbool : (D.N j k s && D.N i s l) = false := by
          cases h1 : D.N j k s <;> cases h2 : D.N i s l <;> simp_all
        simp [h, hbool]
    simp_rw [hL]
    rw [Finset.sum_comm]
    rw [tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
    change _ = ((tensorHom (𝟙 Y) (braidHom X Z)).c l).f n
      (((associator Y X Z).hom.c l).f n
        (tPure h_mkl (add_sub_cancel p_xy n)
          (((braidHom X Y).c m).f p_xy (tBasis h_ijm p_x a b))
          (Pi.single c 1)))
    rw [braidHom_tBasis, tPure_smul_left, map_smul, map_smul]
    change _ = (sign5 (p_x * (p_xy - p_x)) * D.R i j m) •
      ((tensorHom (𝟙 Y) (braidHom X Z)).c l).f n
        (((associator Y X Z).hom.c l).f n
          (tPure h_mkl (add_sub_cancel p_xy n)
            (Pi.single (tIdxFin (D.N_symm i j m ▸ h_ijm) (p_xy - p_x) b _) 1)
            (Pi.single c 1)))
    rw [tPure_single_sub, associator_hom_tBasis, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n' _ => ?_
    by_cases hn' : D.N k i n' = true ∧ D.N j n' l = true
    · have hik : D.N i k n' = true := D.N_symm k i n' ▸ hn'.1
      simp only [hn', hik, and_self, ↓reduceDIte, map_smul, tensorHom_tBasis, id_c, GrVec.id_f,
        LinearMap.id_apply, ← Finset.sum_smul, ← mul_smul]
      change _ = ((sign5 (p_x * (p_xy - p_x)) * D.R i j m) * D.F j i k l m n') •
        tPure hn'.2 (add_sub_cancel (p_xy - p_x) n) (Pi.single b 1)
          (((braidHom X Z).c n').f (n - (p_xy - p_x))
            (tBasis hik (p_xy - (p_xy - p_x)) _ _))
      rw [braidHom_tBasis, tPure_smul_right, ← mul_smul]
      change _ = _ • tPure hn'.2 (add_sub_cancel (p_xy - p_x) n) (Pi.single b 1)
        (Pi.single (tIdxFin _ _ _ _) 1)
      rw [tPure_single_sub]
      have hsum_sign :
          (∑ s : Fin 2, sign5 (p_x * (n - p_x)) *
            if D.N j k s && D.N i s l then
              D.F i j k l m s * D.R i s l * D.F j k i l s n' else 0) =
          sign5 (p_x * (n - p_x)) *
            (∑ s : Fin 2, if D.N j k s && D.N i s l then
              D.F i j k l m s * D.R i s l * D.F j k i l s n' else 0) :=
        (Finset.mul_sum _ _ _).symm
      rw [hsum_sign, D.hexagon i j k l m n' h_ijm h_mkl hn'.1 hn'.2]
      have hpx1 : p_xy - (p_xy - p_x) = p_x := by omega
      have hpx2 : n - (p_xy - p_x) - p_x = n - p_xy := by omega
      have hsign : sign5 (p_x * (n - p_x)) =
          sign5 (p_x * (p_xy - p_x)) *
            sign5 ((p_xy - (p_xy - p_x)) * (n - (p_xy - p_x) - (p_xy - (p_xy - p_x)))) := by
        rw [hpx1, hpx2, ← sign5_add, ← mul_add]
        congr 1; ring
      rw [hsign]
      congr 1
      · ring
      · exact tBasis_eq rfl rfl (tIdxFin_eq rfl (by omega) (by simp) (by simp))
    · have hik : ¬ (D.N i k n' = true ∧ D.N j n' l = true) :=
        fun hh => hn' ⟨D.N_symm i k n' ▸ hh.1, hh.2⟩
      simp [hn', hik]

instance : SymmetricCategory (FusionCat D) where
  braiding := braiding
  braiding_naturality_right X {Y Z} f :=
    Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => by
      simp only [comp_c, GrVec.comp_f, LinearMap.comp_apply]
      change ((braidHom X Z).c l).f n (((tensorHom (𝟙 X) f).c l).f n (tBasis hN p a b)) =
        ((tensorHom f (𝟙 X)).c l).f n (((braidHom X Y).c l).f n (tBasis hN p a b))
      rw [tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply, braidHom_tPure,
        braidHom_tBasis, map_smul, tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
      congr 1
      have hp : p = n - (n - p) := by omega
      rw [← castV_single (congrArg (X.c i).dim hp),
        tPure_cast_right (D.N_symm i j l ▸ hN) hp]
  braiding_naturality_left {X Y} f Z :=
    Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => by
      simp only [comp_c, GrVec.comp_f, LinearMap.comp_apply]
      change ((braidHom Y Z).c l).f n (((tensorHom f (𝟙 Z)).c l).f n (tBasis hN p a b)) =
        ((tensorHom (𝟙 Z) f).c l).f n (((braidHom X Z).c l).f n (tBasis hN p a b))
      rw [tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply, braidHom_tPure,
        braidHom_tBasis, map_smul, tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
      congr 1
      have hp : p = n - (n - p) := by omega
      have hcast_f : (f.c i).f (n - (n - p))
          (Pi.single (Fin.cast (congrArg (X.c i).dim hp) a) 1) =
          GrVec.castV (congrArg (Y.c i).dim hp) ((f.c i).f p (Pi.single a 1)) := by
        have := LinearMap.congr_fun (GrVec.castV_nat (f.c i) hp) (Pi.single a 1)
        simp only [LinearMap.comp_apply] at this
        rw [← this, castV_single]
      rw [hcast_f, tPure_cast_right (D.N_symm i j l ▸ hN) hp]
  hexagon_forward := braiding_hexagon_forward
  hexagon_reverse X Y Z := by
    have hfwd := braiding_hexagon_forward Z X Y
    have h1 : ((α_ Z X Y).hom ≫ (braiding Z (X ⊗ Y)).hom ≫ (α_ X Y Z).hom) ≫
        ((α_ X Y Z).inv ≫ (braiding (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv) = 𝟙 _ := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc ((braiding Z (X ⊗ Y)).hom)]
      have hb : (braiding Z (X ⊗ Y)).hom ≫ (braiding (X ⊗ Y) Z).hom = 𝟙 _ :=
        braidHom_symm Z (X ⊗ Y)
      rw [hb, Category.id_comp, Iso.hom_inv_id]
    have h2 : (((braiding Z X).hom ▷ Y) ≫ (α_ X Z Y).hom ≫ (X ◁ (braiding Z Y).hom)) ≫
        ((X ◁ (braiding Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((braiding X Z).hom ▷ Y)) = 𝟙 _ := by
      rw [Category.assoc, Category.assoc, ← Category.assoc (X ◁ (braiding Z Y).hom),
        ← MonoidalCategory.whiskerLeft_comp]
      have hb1 : (braiding Z Y).hom ≫ (braiding Y Z).hom = 𝟙 _ := braidHom_symm Z Y
      have hb2 : (braiding Z X).hom ≫ (braiding X Z).hom = 𝟙 _ := braidHom_symm Z X
      rw [hb1, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
        ← MonoidalCategory.comp_whiskerRight, hb2, MonoidalCategory.id_whiskerRight]
    rw [← cancel_epi ((α_ Z X Y).hom ≫ (braiding Z (X ⊗ Y)).hom ≫ (α_ X Y Z).hom), h1, hfwd, h2]
  symmetry := braidHom_symm

/-! ### Rigid Structure -/

/-- Dual degreewise dimension: `(dualDim d) n = d (-n)`. -/
def dualDim (d : ℤ →₀ ℕ) : ℤ →₀ ℕ where
  support := d.support.map (Equiv.neg ℤ).toEmbedding
  toFun n := d (-n)
  mem_support_toFun n := by
    simp only [Finset.mem_map, Finsupp.mem_support_iff, Equiv.toEmbedding_apply, Equiv.neg_apply]
    exact ⟨fun ⟨m, hm, hmn⟩ => by rw [← hmn, neg_neg]; exact hm,
      fun h => ⟨-n, h, neg_neg n⟩⟩

/-- Dual object in `FusionCat D`. -/
def dualObj (X : FusionCat D) : FusionCat D :=
  ⟨fun i => ⟨dualDim (X.c i).dim⟩⟩

/-- Non-class wrapper for exact pairing data. -/
private structure DualPairing (X Y : FusionCat D) where
  coevaluation' : 𝟙_ (FusionCat D) ⟶ X ⊗ Y
  evaluation' : Y ⊗ X ⟶ 𝟙_ (FusionCat D)
  evaluation_coevaluation' :
    (coevaluation' ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ evaluation') = (λ_ X).hom ≫ (ρ_ X).inv
  coevaluation_evaluation' :
    (Y ◁ coevaluation') ≫ (α_ Y X Y).inv ≫ (evaluation' ▷ Y) = (ρ_ Y).hom ≫ (λ_ Y).inv

/-- Evaluation morphism `Y ⊗ X ⟶ 𝟙` for dual objects. -/
private def dualEv (X Y : FusionCat D) : Y ⊗ X ⟶ 𝟙_ (FusionCat D) :=
  ⟨fun l => ⟨fun n => tLift fun i _ _ _ ay ax =>
    if h : D.U l = true ∧ n = 0 then
      if ay.1 = ax.1 then
        D.v i • Pi.single (Fin.cast (congrArg ((tensorUnit D).c l).dim h.2.symm) (unitFin h.1)) 1
      else 0
    else 0⟩⟩

/-- Coevaluation morphism `𝟙 ⟶ X ⊗ Y` for dual objects. -/
private def dualCoev (X Y : FusionCat D)
    (hdim : ∀ i n, (Y.c i).dim n = (X.c i).dim (-n)) : 𝟙_ (FusionCat D) ⟶ X ⊗ Y :=
  ⟨fun l => ⟨fun n =>
    { toFun := fun v =>
        if h : D.U l = true ∧ n = 0 then
          v (Fin.cast (congrArg ((tensorUnit D).c l).dim h.2.symm) (unitFin h.1)) •
            ∑ i : Fin 2,
              if hi : D.uIdx i = l then
                D.u i • ∑ p : (X.c i).dim.support, ∑ a : Fin ((X.c i).dim p.1),
                  tBasis (hi ▸ (D.rigid_unit i).2) p.1 a
                    (Fin.cast (by rw [hdim i (n - p.1), h.2]; congr 1; omega) a)
              else 0
        else 0
      map_add' := fun u v => by
        split_ifs
        · simp only [Pi.add_apply, add_smul]
        · simp
      map_smul' := fun r v => by
        split_ifs
        · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        · simp }⟩⟩

private lemma dual_ev_coev (X Y : FusionCat D)
    (hdim : ∀ i n, (Y.c i).dim n = (X.c i).dim (-n)) :
    (dualCoev X Y hdim ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ dualEv X Y) = (λ_ X).hom ≫ (ρ_ X).inv :=
    Hom.ext fun l => GrVec.Hom.ext fun deg => tBasis_ext fun i_u i hN p_u u a => by
      obtain ⟨hU, rfl⟩ := unit_dim_pos u
      obtain ⟨rfl, rfl⟩ := D.unitL_eq hU hN
      have hdeg0 : deg - 0 = deg := sub_zero deg
      simp only [comp_c, GrVec.comp_f, LinearMap.comp_apply]
      have hRHS : (((rightUnitor X).inv.c i).f deg (((leftUnitor X).hom.c i).f deg
          (tBasis hN 0 u a))) =
          tBasis (D.N_uIdx_right i) deg (Fin.cast (congrArg (X.c i).dim hdeg0) a)
            (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx i)).dim (sub_self deg).symm)
              (unitFin (D.rigid_unit i).1)) := by
        rw [leftUnitor_hom_tBasis]
        change ∑ a' : Fin ((X.c i).dim deg),
          (Pi.single (M := fun _ => ZMod 5) (Fin.cast (congrArg (X.c i).dim hdeg0) a)
            (1 : ZMod 5)) a' • _ = _
        have hs : ∀ a' : Fin ((X.c i).dim deg),
            (Pi.single (M := fun _ => ZMod 5) (Fin.cast (congrArg (X.c i).dim hdeg0) a)
              (1 : ZMod 5)) a' •
              tBasis (D.N_uIdx_right i) deg a'
                (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx i)).dim (sub_self deg).symm)
                  (unitFin (D.rigid_unit i).1)) =
            if a' = Fin.cast (congrArg (X.c i).dim hdeg0) a then
              tBasis (D.N_uIdx_right i) deg a'
                (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx i)).dim (sub_self deg).symm)
                  (unitFin (D.rigid_unit i).1))
            else 0 := by
          intro a'; by_cases h : a' = Fin.cast (congrArg (X.c i).dim hdeg0) a
          · subst h; simp
          · rw [Pi.single_eq_of_ne h, zero_smul, if_neg h]
        simp_rw [hs, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      change _ =
        ((rightUnitor X).inv.c i).f deg (((leftUnitor X).hom.c i).f deg (tBasis hN 0 u a))
      dsimp only [MonoidalCategoryStruct.whiskerRight, MonoidalCategoryStruct.whiskerLeft]
      rw [hRHS, tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
      have hu_eq : u = unitFin hU := unit_fin_eq hU u
      have hcoev : ∀ (v : ((tensorUnit D).c (D.uIdx i)).V 0),
          (if h : D.U (D.uIdx i) = true ∧ (0 : ℤ) = 0 then
            v (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx i)).dim h.2.symm) (unitFin h.1)) •
              ∑ k : Fin 2,
                if hk : D.uIdx k = D.uIdx i then
                  D.u k • ∑ q : (X.c k).dim.support, ∑ b : Fin ((X.c k).dim q.1),
                    tBasis (hk ▸ (D.rigid_unit k).2) q.1 b
                      (Fin.cast (by rw [hdim k (0 - q.1)]; congr 1; omega) b)
                else 0
          else 0) =
          v (unitFin hU) • ∑ k : Fin 2,
            if hk : D.uIdx k = D.uIdx i then
              D.u k • ∑ q : (X.c k).dim.support, ∑ b : Fin ((X.c k).dim q.1),
                tBasis (hk ▸ (D.rigid_unit k).2) q.1 b
                  (Fin.cast (by rw [hdim k (0 - q.1)]; congr 1; omega) b)
            else 0 := fun v => by simp [hU]
      change ((tensorHom (𝟙 X) (dualEv X Y)).c i).f deg (((associator X Y X).hom.c i).f deg
        (tPure hN (add_sub_cancel 0 deg) _ (Pi.single a 1))) = _
      dsimp only [dualCoev, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hcoev, hu_eq, Pi.single_eq_same, one_smul, tPure_sum_left, map_sum, map_sum]
      have hk_term : ∀ k : Fin 2,
          ((tensorHom (𝟙 X) (dualEv X Y)).c i).f deg (((associator X Y X).hom.c i).f deg
            (tPure hN (add_sub_cancel 0 deg)
              (if hk : D.uIdx k = D.uIdx i then
                D.u k • ∑ q : (X.c k).dim.support, ∑ b : Fin ((X.c k).dim q.1),
                  tBasis (hk ▸ (D.rigid_unit k).2) q.1 b
                    (Fin.cast (by rw [hdim k (0 - q.1)]; congr 1; omega) b)
              else 0) (Pi.single a 1))) =
          if k = i then
            tBasis (D.N_uIdx_right i) deg (Fin.cast (congrArg (X.c i).dim hdeg0) a)
              (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx i)).dim (sub_self deg).symm)
                (unitFin (D.rigid_unit i).1))
          else 0 := by
        intro k
        by_cases hk : D.uIdx k = D.uIdx i
        · simp only [hk, ↓reduceDIte, tPure_smul_left, map_smul, tPure_sum_left, map_sum]
          have hq_term : ∀ q : (X.c k).dim.support,
              (∑ b : Fin ((X.c k).dim q.1),
                ((tensorHom (𝟙 X) (dualEv X Y)).c i).f deg (((associator X Y X).hom.c i).f deg
                  (tPure hN (add_sub_cancel 0 deg)
                    (tBasis (hk ▸ (D.rigid_unit k).2) q.1 b
                      (Fin.cast (by rw [hdim k (0 - q.1)]; congr 1; omega) b))
                    (Pi.single a 1)))) =
              if k = i ∧ q.1 = deg then
                (D.F i i i i (D.uIdx i) (D.uIdx i) * D.v i) •
                  tBasis (D.N_uIdx_right i) deg (Fin.cast (congrArg (X.c i).dim hdeg0) a)
                    (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx i)).dim (sub_self deg).symm)
                      (unitFin (D.rigid_unit i).1))
              else 0 := by
            intro q
            have hb_term : ∀ b : Fin ((X.c k).dim q.1),
                ((tensorHom (𝟙 X) (dualEv X Y)).c i).f deg (((associator X Y X).hom.c i).f deg
                  (tPure hN (add_sub_cancel 0 deg)
                    (tBasis (hk ▸ (D.rigid_unit k).2) q.1 b
                      (Fin.cast (by rw [hdim k (0 - q.1)]; congr 1; omega) b))
                    (Pi.single a 1))) =
                if k = i ∧ q.1 = deg ∧ b.1 = a.1 then
                  (D.F i i i i (D.uIdx i) (D.uIdx i) * D.v i) •
                    tBasis (D.N_uIdx_right i) deg (Fin.cast (congrArg (X.c i).dim hdeg0) a)
                      (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx i)).dim (sub_self deg).symm)
                        (unitFin (D.rigid_unit i).1))
                else 0 := by
              intro b
              change ((tensorHom (𝟙 X) (dualEv X Y)).c i).f deg (((associator X Y X).hom.c i).f deg
                (tPure hN (add_sub_cancel 0 deg)
                  (Pi.single (tIdxFin (hk ▸ (D.rigid_unit k).2) q.1 b _) 1) (Pi.single a 1))) = _
              rw [tPure_single_sub, associator_hom_tBasis, map_sum]
              have hn'_term : ∀ n' : Fin 2,
                  ((tensorHom (𝟙 X) (dualEv X Y)).c i).f deg
                    (if hn' : D.N k i n' = true ∧ D.N k n' i = true then
                      D.F k k i i (D.uIdx i) n' •
                        tBasis hn'.2 q.1 b
                          (tIdxFin hn'.1 (0 - q.1)
                            (Fin.cast (by rw [hdim k (0 - q.1)]; congr 1; omega) b)
                            (Fin.cast (congrArg (X.c i).dim
                              (show deg - 0 = deg - q.1 - (0 - q.1) by omega)) a))
                    else 0) =
                  if n' = D.uIdx i ∧ k = i ∧ q.1 = deg ∧ b.1 = a.1 then
                    (D.F i i i i (D.uIdx i) (D.uIdx i) * D.v i) •
                      tBasis (D.N_uIdx_right i) deg (Fin.cast (congrArg (X.c i).dim hdeg0) a)
                        (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx i)).dim (sub_self deg).symm)
                          (unitFin (D.rigid_unit i).1))
                  else 0 := by
                intro n'
                by_cases hn' : D.N k i n' = true ∧ D.N k n' i = true
                · simp only [hn', and_self, ↓reduceDIte, map_smul, tensorHom_tBasis, id_c,
                    GrVec.id_f, LinearMap.id_apply]
                  change D.F k k i i (D.uIdx i) n' •
                    tPure hn'.2 (add_sub_cancel q.1 deg) (Pi.single b 1)
                      ((tLift _) (tBasis hn'.1 (0 - q.1) _ _)) = _
                  rw [tLift_tBasis]
                  by_cases hU' : D.U n' = true ∧ deg - q.1 = 0
                  · obtain ⟨rfl, rfl⟩ := D.dualU_eq hU'.1 hn'.1
                    have hqdeg : q.1 = deg := by omega
                    simp only [hU', and_self, ↓reduceDIte, Fin.val_cast]
                    by_cases hba : b.1 = a.1
                    · simp only [hba, ↓reduceIte, hqdeg, true_and, tPure_smul_right, ← mul_smul]
                      rw [tPure_single_sub]
                      congr 1
                      exact tBasis_eq hqdeg (by simpa using hba) (by simp [unitFin])
                    · simp [hba, tPure_zero_right]
                  · simp only [hU', ↓reduceDIte, tPure_zero_right, smul_zero]
                    have hnot : ¬ (n' = D.uIdx i ∧ k = i ∧ q.1 = deg ∧ b.1 = a.1) := by
                      rintro ⟨rfl, rfl, hqd, _⟩
                      exact hU' ⟨(D.rigid_unit k).1, by omega⟩
                    simp [hnot]
                · simp only [hn', ↓reduceDIte, map_zero]
                  have hnot : ¬ (n' = D.uIdx i ∧ k = i ∧ q.1 = deg ∧ b.1 = a.1) := by
                    rintro ⟨rfl, rfl, _, _⟩
                    exact hn' ⟨(D.rigid_unit k).2, D.N_uIdx_right k⟩
                  simp [hnot]
              simp_rw [hn'_term]
              by_cases hcond : k = i ∧ q.1 = deg ∧ b.1 = a.1
              · simp only [hcond, and_true, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              · simp only [hcond, and_false, ↓reduceIte, Finset.sum_const_zero]
            simp_rw [hb_term]
            by_cases hki : k = i ∧ q.1 = deg
            · obtain ⟨rfl, hqd⟩ := hki
              have hfin : ∀ b : Fin ((X.c k).dim q.1),
                  (if k = k ∧ q.1 = deg ∧ b.1 = a.1 then
                    (D.F k k k k (D.uIdx k) (D.uIdx k) * D.v k) •
                      tBasis (D.N_uIdx_right k) deg (Fin.cast (congrArg (X.c k).dim hdeg0) a)
                        (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx k)).dim (sub_self deg).symm)
                          (unitFin (D.rigid_unit k).1))
                  else 0) =
                  if b = Fin.cast (congrArg (X.c k).dim (show deg - 0 = q.1 by omega)) a then
                    (D.F k k k k (D.uIdx k) (D.uIdx k) * D.v k) •
                      tBasis (D.N_uIdx_right k) deg (Fin.cast (congrArg (X.c k).dim hdeg0) a)
                        (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx k)).dim (sub_self deg).symm)
                          (unitFin (D.rigid_unit k).1))
                  else 0 := by
                intro b
                by_cases hba : b.1 = a.1
                · have hb' : b = Fin.cast (congrArg (X.c k).dim (show deg - 0 = q.1 by omega)) a :=
                    Fin.ext (by simpa using hba)
                  simp [hqd, hb']
                · have hb' : b ≠ Fin.cast (congrArg (X.c k).dim (show deg - 0 = q.1 by omega)) a :=
                    fun he => hba (by simpa using congrArg Fin.val he)
                  simp [hqd, hba, hb']
              rw [Finset.sum_congr rfl fun b _ => hfin b, Finset.sum_ite_eq',
                if_pos (Finset.mem_univ _)]
              simp [hqd]
            · have hnot : ∀ b : Fin ((X.c k).dim q.1), ¬ (k = i ∧ q.1 = deg ∧ b.1 = a.1) :=
                fun _ hh => hki ⟨hh.1, hh.2.1⟩
              simp [hki, hnot]
          simp_rw [hq_term]
          by_cases hki : k = i
          · subst hki
            have hdeg_supp : deg ∈ (X.c k).dim.support := by
              rw [Finsupp.mem_support_iff]
              exact Nat.pos_iff_ne_zero.mp (Fin.pos (Fin.cast (congrArg (X.c k).dim hdeg0) a))
            have hqs : ∀ q : (X.c k).dim.support,
                (if k = k ∧ q.1 = deg then
                  (D.F k k k k (D.uIdx k) (D.uIdx k) * D.v k) •
                    tBasis (D.N_uIdx_right k) deg (Fin.cast (congrArg (X.c k).dim hdeg0) a)
                      (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx k)).dim (sub_self deg).symm)
                        (unitFin (D.rigid_unit k).1))
                else 0) =
                if q = ⟨deg, hdeg_supp⟩ then
                  (D.F k k k k (D.uIdx k) (D.uIdx k) * D.v k) •
                    tBasis (D.N_uIdx_right k) deg (Fin.cast (congrArg (X.c k).dim hdeg0) a)
                      (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx k)).dim (sub_self deg).symm)
                        (unitFin (D.rigid_unit k).1))
                else 0 := by
              intro q
              by_cases hq : q.1 = deg
              · have hq' : q = ⟨deg, hdeg_supp⟩ := Subtype.ext hq
                simp [hq']
              · have hq' : q ≠ ⟨deg, hdeg_supp⟩ := fun he => hq (congrArg Subtype.val he)
                simp [hq, hq']
            rw [Finset.sum_congr rfl fun q _ => hqs q, Finset.sum_ite_eq',
              if_pos (Finset.mem_univ _), ← mul_smul]
            have hrf : D.u k * (D.F k k k k (D.uIdx k) (D.uIdx k) * D.v k) = 1 := by
              rw [← mul_assoc]; exact D.rigid_F k
            rw [hrf, one_smul]
            simp
          · simp [hki]
        · have hne : k ≠ i := fun heq => hk (heq ▸ rfl)
          simp [hk, hne, tPure_zero_left]
      simp_rw [hk_term, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma dual_coev_ev (X Y : FusionCat D)
    (hdim : ∀ i n, (Y.c i).dim n = (X.c i).dim (-n)) :
    (Y ◁ dualCoev X Y hdim) ≫ (α_ Y X Y).inv ≫ (dualEv X Y ▷ Y) = (ρ_ Y).hom ≫ (λ_ Y).inv :=
    Hom.ext fun l => GrVec.Hom.ext fun deg => tBasis_ext fun i i_u hN p_y ay u => by
      obtain ⟨hU, hpu⟩ := unit_dim_pos u
      obtain ⟨rfl, rfl⟩ := D.unitR_eq hU hN
      have hpy : p_y = deg := by omega
      subst hpy
      simp only [comp_c, GrVec.comp_f, LinearMap.comp_apply]
      have hRHS : (((leftUnitor Y).inv.c i).f p_y (((rightUnitor Y).hom.c i).f p_y
          (tBasis hN p_y ay u))) =
          tBasis (D.N_uIdx_left i) 0 (unitFin (D.rigid_unit i).1)
            (Fin.cast (congrArg (Y.c i).dim (sub_zero p_y).symm) ay) := by
        rw [rightUnitor_hom_tBasis]
        change ∑ b' : Fin ((Y.c i).dim p_y),
          (Pi.single (M := fun _ => ZMod 5) (Fin.cast rfl ay) (1 : ZMod 5)) b' • _ = _
        have hs : ∀ b' : Fin ((Y.c i).dim p_y),
            (Pi.single (M := fun _ => ZMod 5) ay (1 : ZMod 5)) b' •
              tBasis (D.N_uIdx_left i) 0 (unitFin (D.rigid_unit i).1)
                (Fin.cast (congrArg (Y.c i).dim (sub_zero p_y).symm) b') =
            if b' = ay then
              tBasis (D.N_uIdx_left i) 0 (unitFin (D.rigid_unit i).1)
                (Fin.cast (congrArg (Y.c i).dim (sub_zero p_y).symm) b')
            else 0 := by
          intro b'; by_cases h : b' = ay
          · subst h; simp
          · rw [Pi.single_eq_of_ne h, zero_smul, if_neg h]
        simp only [Fin.cast_eq_self]
        simp_rw [hs, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      change _ =
        ((leftUnitor Y).inv.c i).f p_y (((rightUnitor Y).hom.c i).f p_y (tBasis hN p_y ay u))
      dsimp only [MonoidalCategoryStruct.whiskerRight, MonoidalCategoryStruct.whiskerLeft]
      rw [hRHS, tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
      have hu_eq : u = Fin.cast (congrArg ((tensorUnit D).c (D.uIdx i)).dim (sub_self p_y).symm)
          (unitFin hU) := by
        apply Fin.ext
        have h1 : ((tensorUnit D).c (D.uIdx i)).dim (p_y - p_y) = 1 := by
          rw [sub_self]; exact unit_dim_eq_one hU
        have hu1 : u.1 < 1 := by rw [← h1]; exact u.2
        simp only [Fin.val_cast, unitFin]; omega
      have hcoev : ∀ (v : ((tensorUnit D).c (D.uIdx i)).V (p_y - p_y)),
          (if h : D.U (D.uIdx i) = true ∧ p_y - p_y = 0 then
            v (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx i)).dim h.2.symm) (unitFin h.1)) •
              ∑ k : Fin 2,
                if hk : D.uIdx k = D.uIdx i then
                  D.u k • ∑ q : (X.c k).dim.support, ∑ b : Fin ((X.c k).dim q.1),
                    tBasis (hk ▸ (D.rigid_unit k).2) q.1 b
                      (Fin.cast (by rw [hdim k (p_y - p_y - q.1), h.2]; congr 1; omega) b)
                else 0
          else 0) =
          v (Fin.cast (congrArg ((tensorUnit D).c (D.uIdx i)).dim (sub_self p_y).symm)
              (unitFin hU)) •
            ∑ k : Fin 2,
              if hk : D.uIdx k = D.uIdx i then
                D.u k • ∑ q : (X.c k).dim.support, ∑ b : Fin ((X.c k).dim q.1),
                  tBasis (hk ▸ (D.rigid_unit k).2) q.1 b
                    (Fin.cast (by rw [hdim k (p_y - p_y - q.1), sub_self]; congr 1; omega) b)
              else 0 := fun v => by simp [hU, sub_self]
      change ((tensorHom (dualEv X Y) (𝟙 Y)).c i).f p_y (((associator Y X Y).inv.c i).f p_y
        (tPure hN (add_sub_cancel p_y p_y) (Pi.single ay 1) _)) = _
      dsimp only [dualCoev, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hcoev, hu_eq, Pi.single_eq_same, one_smul, tPure_sum_right, map_sum, map_sum]
      have hk_term : ∀ k : Fin 2,
          ((tensorHom (dualEv X Y) (𝟙 Y)).c i).f p_y (((associator Y X Y).inv.c i).f p_y
            (tPure hN (add_sub_cancel p_y p_y) (Pi.single ay 1)
              (if hk : D.uIdx k = D.uIdx i then
                D.u k • ∑ q : (X.c k).dim.support, ∑ b : Fin ((X.c k).dim q.1),
                  tBasis (hk ▸ (D.rigid_unit k).2) q.1 b
                    (Fin.cast (by rw [hdim k (p_y - p_y - q.1), sub_self]; congr 1; omega) b)
              else 0))) =
          if k = i then
            tBasis (D.N_uIdx_left i) 0 (unitFin (D.rigid_unit i).1)
              (Fin.cast (congrArg (Y.c i).dim (sub_zero p_y).symm) ay)
          else 0 := by
        intro k
        by_cases hk : D.uIdx k = D.uIdx i
        · simp only [hk, ↓reduceDIte, tPure_smul_right, map_smul, tPure_sum_right, map_sum]
          have hq_term : ∀ q : (X.c k).dim.support,
              (∑ b : Fin ((X.c k).dim q.1),
                ((tensorHom (dualEv X Y) (𝟙 Y)).c i).f p_y (((associator Y X Y).inv.c i).f p_y
                  (tPure hN (add_sub_cancel p_y p_y) (Pi.single ay 1)
                    (tBasis (hk ▸ (D.rigid_unit k).2) q.1 b
                      (Fin.cast
                        (by rw [hdim k (p_y - p_y - q.1), sub_self]; congr 1; omega) b))))) =
              if k = i ∧ q.1 = -p_y then
                (D.Finv i i i i (D.uIdx i) (D.uIdx i) * D.v i) •
                  tBasis (D.N_uIdx_left i) 0 (unitFin (D.rigid_unit i).1)
                    (Fin.cast (congrArg (Y.c i).dim (sub_zero p_y).symm) ay)
              else 0 := by
            intro q
            have hb_term : ∀ b : Fin ((X.c k).dim q.1),
                ((tensorHom (dualEv X Y) (𝟙 Y)).c i).f p_y (((associator Y X Y).inv.c i).f p_y
                  (tPure hN (add_sub_cancel p_y p_y) (Pi.single ay 1)
                    (tBasis (hk ▸ (D.rigid_unit k).2) q.1 b
                      (Fin.cast (by rw [hdim k (p_y - p_y - q.1), sub_self]; congr 1; omega) b)))) =
                if k = i ∧ q.1 = -p_y ∧ ay.1 = b.1 then
                  (D.Finv i i i i (D.uIdx i) (D.uIdx i) * D.v i) •
                    tBasis (D.N_uIdx_left i) 0 (unitFin (D.rigid_unit i).1)
                      (Fin.cast (congrArg (Y.c i).dim (sub_zero p_y).symm) ay)
                else 0 := by
              intro b
              change ((tensorHom (dualEv X Y) (𝟙 Y)).c i).f p_y (((associator Y X Y).inv.c i).f p_y
                (tPure hN (add_sub_cancel p_y p_y) (Pi.single ay 1)
                  (Pi.single (tIdxFin (hk ▸ (D.rigid_unit k).2) q.1 b _) 1))) = _
              rw [tPure_single_sub, associator_inv_tBasis, map_sum]
              have hm_term : ∀ m : Fin 2,
                  ((tensorHom (dualEv X Y) (𝟙 Y)).c i).f p_y
                    (if hm : D.N i k m = true ∧ D.N m k i = true then
                      D.Finv i k k i (D.uIdx i) m •
                        tBasis hm.2 (p_y + q.1)
                          (tIdxFin hm.1 p_y ay
                            (Fin.cast (congrArg (X.c k).dim (show q.1 = p_y + q.1 - p_y by omega))
                              b))
                          (Fin.cast (congrArg (Y.c k).dim
                            (show p_y - p_y - q.1 = p_y - (p_y + q.1) by omega))
                            (Fin.cast
                              (by rw [hdim k (p_y - p_y - q.1), sub_self]; congr 1; omega) b))
                    else 0) =
                  if m = D.uIdx i ∧ k = i ∧ q.1 = -p_y ∧ ay.1 = b.1 then
                    (D.Finv i i i i (D.uIdx i) (D.uIdx i) * D.v i) •
                      tBasis (D.N_uIdx_left i) 0 (unitFin (D.rigid_unit i).1)
                        (Fin.cast (congrArg (Y.c i).dim (sub_zero p_y).symm) ay)
                  else 0 := by
                intro m
                by_cases hm : D.N i k m = true ∧ D.N m k i = true
                · simp only [hm, and_self, ↓reduceDIte, map_smul, tensorHom_tBasis, id_c,
                    GrVec.id_f, LinearMap.id_apply]
                  change D.Finv i k k i (D.uIdx i) m •
                    tPure hm.2 (add_sub_cancel (p_y + q.1) p_y)
                      ((tLift _) (tBasis hm.1 p_y ay _)) (Pi.single _ 1) = _
                  rw [tLift_tBasis]
                  by_cases hU' : D.U m = true ∧ p_y + q.1 = 0
                  · obtain ⟨rfl, rfl⟩ := D.dualU_eq hU'.1 hm.1
                    have hqp : q.1 = -p_y := by omega
                    simp only [hU', and_self, ↓reduceDIte, Fin.val_cast]
                    by_cases hba : ay.1 = b.1
                    · simp only [hba, ↓reduceIte, hqp, true_and, tPure_smul_left, ← mul_smul]
                      rw [tPure_single_sub]
                      congr 1
                      exact tBasis_eq hU'.2 (by simp [unitFin]) (by simpa using hba.symm)
                    · simp [hba, tPure_zero_left]
                  · simp only [hU', ↓reduceDIte, tPure_zero_left, smul_zero]
                    have hnot : ¬ (m = D.uIdx i ∧ k = i ∧ q.1 = -p_y ∧ ay.1 = b.1) := by
                      rintro ⟨rfl, rfl, hqp, _⟩
                      exact hU' ⟨(D.rigid_unit k).1, by omega⟩
                    simp [hnot]
                · simp only [hm, ↓reduceDIte, map_zero]
                  have hnot : ¬ (m = D.uIdx i ∧ k = i ∧ q.1 = -p_y ∧ ay.1 = b.1) := by
                    rintro ⟨rfl, rfl, _, _⟩
                    exact hm ⟨(D.rigid_unit k).2, D.N_uIdx_left k⟩
                  simp [hnot]
              simp_rw [hm_term]
              by_cases hcond : k = i ∧ q.1 = -p_y ∧ ay.1 = b.1
              · simp only [hcond, and_true, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              · simp only [hcond, and_false, ↓reduceIte, Finset.sum_const_zero]
            simp_rw [hb_term]
            by_cases hki : k = i ∧ q.1 = -p_y
            · obtain ⟨rfl, hqp⟩ := hki
              have hfin : ∀ b : Fin ((X.c k).dim q.1),
                  (if k = k ∧ q.1 = -p_y ∧ ay.1 = b.1 then
                    (D.Finv k k k k (D.uIdx k) (D.uIdx k) * D.v k) •
                      tBasis (D.N_uIdx_left k) 0 (unitFin (D.rigid_unit k).1)
                        (Fin.cast (congrArg (Y.c k).dim (sub_zero p_y).symm) ay)
                  else 0) =
                  if b = Fin.cast (by rw [hdim k p_y, hqp]) ay then
                    (D.Finv k k k k (D.uIdx k) (D.uIdx k) * D.v k) •
                      tBasis (D.N_uIdx_left k) 0 (unitFin (D.rigid_unit k).1)
                        (Fin.cast (congrArg (Y.c k).dim (sub_zero p_y).symm) ay)
                  else 0 := by
                intro b
                by_cases hba : ay.1 = b.1
                · have hb' : b = Fin.cast (by rw [hdim k p_y, hqp]) ay :=
                    Fin.ext (by simpa using hba.symm)
                  simp only [hqp, hba, hb', and_self, ↓reduceIte]
                · have hb' : b ≠ Fin.cast (by rw [hdim k p_y, hqp]) ay :=
                    fun he => hba (by simpa using (congrArg Fin.val he).symm)
                  simp only [hqp, hba, hb', and_false, ↓reduceIte]
              rw [Finset.sum_congr rfl fun b _ => hfin b, Finset.sum_ite_eq',
                if_pos (Finset.mem_univ _)]
              simp [hqp]
            · have hnot : ∀ b : Fin ((X.c k).dim q.1), ¬ (k = i ∧ q.1 = -p_y ∧ ay.1 = b.1) :=
                fun _ hh => hki ⟨hh.1, hh.2.1⟩
              simp [hki, hnot]
          simp_rw [hq_term]
          by_cases hki : k = i
          · subst hki
            have hneg_supp : -p_y ∈ (X.c k).dim.support := by
              rw [Finsupp.mem_support_iff, ← hdim k p_y]
              exact Nat.pos_iff_ne_zero.mp (Fin.pos ay)
            have hqs : ∀ q : (X.c k).dim.support,
                (if k = k ∧ q.1 = -p_y then
                  (D.Finv k k k k (D.uIdx k) (D.uIdx k) * D.v k) •
                    tBasis (D.N_uIdx_left k) 0 (unitFin (D.rigid_unit k).1)
                      (Fin.cast (congrArg (Y.c k).dim (sub_zero p_y).symm) ay)
                else 0) =
                if q = ⟨-p_y, hneg_supp⟩ then
                  (D.Finv k k k k (D.uIdx k) (D.uIdx k) * D.v k) •
                    tBasis (D.N_uIdx_left k) 0 (unitFin (D.rigid_unit k).1)
                      (Fin.cast (congrArg (Y.c k).dim (sub_zero p_y).symm) ay)
                else 0 := by
              intro q
              by_cases hq : q.1 = -p_y
              · have hq' : q = ⟨-p_y, hneg_supp⟩ := Subtype.ext hq
                simp [hq']
              · have hq' : q ≠ ⟨-p_y, hneg_supp⟩ := fun he => hq (congrArg Subtype.val he)
                simp [hq, hq']
            rw [Finset.sum_congr rfl fun q _ => hqs q, Finset.sum_ite_eq',
              if_pos (Finset.mem_univ _), ← mul_smul]
            have hrf : D.u k * (D.Finv k k k k (D.uIdx k) (D.uIdx k) * D.v k) = 1 := by
              rw [← mul_assoc]; exact D.rigid_Finv k
            rw [hrf, one_smul]
            simp
          · simp [hki]
        · have hne : k ≠ i := fun heq => hk (heq ▸ rfl)
          simp [hk, hne, tPure_zero_right]
      simp_rw [hk_term, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Exact pairing between any two objects whose dimensions are negatives of each other. -/
private def exactPairingDual (X Y : FusionCat D)
    (hdim : ∀ i n, (Y.c i).dim n = (X.c i).dim (-n)) : DualPairing X Y where
  coevaluation' := dualCoev X Y hdim
  evaluation' := dualEv X Y
  evaluation_coevaluation' := dual_ev_coev X Y hdim
  coevaluation_evaluation' := dual_coev_ev X Y hdim

instance : RightRigidCategory (FusionCat D) where
  rightDual X :=
    let p := exactPairingDual X (dualObj X) fun _ _ => rfl
    { rightDual := dualObj X
      exact :=
        { coevaluation' := p.coevaluation'
          evaluation' := p.evaluation'
          evaluation_coevaluation' := p.evaluation_coevaluation'
          coevaluation_evaluation' := p.coevaluation_evaluation' } }

instance : LeftRigidCategory (FusionCat D) where
  leftDual X :=
    let p := exactPairingDual (dualObj X) X fun i n => by
      change (X.c i).dim n = (X.c i).dim (- -n)
      rw [neg_neg]
    { leftDual := dualObj X
      exact :=
        { coevaluation' := p.coevaluation'
          evaluation' := p.evaluation'
          evaluation_coevaluation' := p.evaluation_coevaluation'
          coevaluation_evaluation' := p.coevaluation_evaluation' } }

instance : RigidCategory (FusionCat D) where

/-! ### `CommShift` and `IsTriangulated` for `tensorLeft` and `tensorRight` -/

private lemma shiftF_dim (X : FusionCat D) (k : ℤ) (i : Fin 2) (n : ℤ) :
    (((shiftF D k).obj X).c i).dim n = (X.c i).dim (n + k) := rfl

private lemma sum_cast_tBasis {X Y : FusionCat D} {n : ℤ} {l i j : Fin 2}
    (hN : D.N i j l = true) (p : ℤ) (a a' : Fin ((X.c i).dim p))
    {m₁ : ℕ} (hm : m₁ = (Y.c j).dim (n - p)) (y' : Fin m₁ → ZMod 5) :
    (∑ b : Fin m₁,
      ((Pi.single (M := fun _ => ZMod 5) a (1 : ZMod 5)) a' * y' b) •
        tBasis (X := X) (Y := Y) (n := n) hN p a' (Fin.cast hm b)) =
    ∑ b : Fin ((Y.c j).dim (n - p)),
      ((Pi.single (M := fun _ => ZMod 5) a (1 : ZMod 5)) a' * GrVec.castV hm y' b) •
        tBasis (X := X) (Y := Y) (n := n) hN p a' b := by
  subst hm; rfl

/-- Shift commutation morphism `X ⊗ Y⟦k⟧ ⟶ (X ⊗ Y)⟦k⟧`. -/
def tensorLeftShiftHom (X : FusionCat D) (k : ℤ) (Y : FusionCat D) :
    tensorObj D X ((shiftF D k).obj Y) ⟶ (shiftF D k).obj (tensorObj D X Y) :=
  ⟨fun l => ⟨fun n => tLift fun i j hN p a b =>
    tBasis (X := X) (Y := Y) (n := n + k) hN p a
      (Fin.cast ((shiftF_dim Y k j (n - p)).trans
        (congrArg (Y.c j).dim (show n - p + k = n + k - p by omega))) b)⟩⟩

/-- Inverse shift commutation morphism `(X ⊗ Y)⟦k⟧ ⟶ X ⊗ Y⟦k⟧`. -/
def tensorLeftShiftInv (X : FusionCat D) (k : ℤ) (Y : FusionCat D) :
    (shiftF D k).obj (tensorObj D X Y) ⟶ tensorObj D X ((shiftF D k).obj Y) :=
  ⟨fun l => ⟨fun n => tLift (X := X) (Y := Y) (n := n + k) fun i j hN p a b =>
    tBasis (X := X) (Y := (shiftF D k).obj Y) (n := n) hN p a
      (Fin.cast ((congrArg (Y.c j).dim (show n + k - p = n - p + k by omega)).trans
        (shiftF_dim Y k j (n - p)).symm) b)⟩⟩

private lemma tensorLeftShiftHom_tBasis (X : FusionCat D) (k : ℤ) (Y : FusionCat D)
    {n : ℤ} {l i j : Fin 2} (hN : D.N i j l = true) (p : ℤ)
    (a : Fin ((X.c i).dim p)) (b : Fin ((((shiftF D k).obj Y).c j).dim (n - p))) :
    ((tensorLeftShiftHom X k Y).c l).f n (tBasis hN p a b) =
      tBasis (X := X) (Y := Y) (n := n + k) hN p a
        (Fin.cast ((shiftF_dim Y k j (n - p)).trans
          (congrArg (Y.c j).dim (show n - p + k = n + k - p by omega))) b) :=
  tLift_tBasis _ hN p a b

private lemma tensorLeftShiftInv_tBasis (X : FusionCat D) (k : ℤ) (Y : FusionCat D)
    {n : ℤ} {l i j : Fin 2} (hN : D.N i j l = true) (p : ℤ)
    (a : Fin ((X.c i).dim p)) (b : Fin ((Y.c j).dim (n + k - p))) :
    ((tensorLeftShiftInv X k Y).c l).f n (tBasis (X := X) (Y := Y) (n := n + k) hN p a b) =
      tBasis (X := X) (Y := (shiftF D k).obj Y) (n := n) hN p a
        (Fin.cast ((congrArg (Y.c j).dim (show n + k - p = n - p + k by omega)).trans
          (shiftF_dim Y k j (n - p)).symm) b) :=
  tLift_tBasis (X := X) (Y := Y) (n := n + k) _ hN p a b

/-- Commutation isomorphism `X ⊗ Y⟦k⟧ ≅ (X ⊗ Y)⟦k⟧`. -/
def tensorLeftShiftIso (X : FusionCat D) (k : ℤ) (Y : FusionCat D) :
    tensorObj D X ((shiftF D k).obj Y) ≅ (shiftF D k).obj (tensorObj D X Y) where
  hom := tensorLeftShiftHom X k Y
  inv := tensorLeftShiftInv X k Y
  hom_inv_id := Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => by
    change ((tensorLeftShiftInv X k Y).c l).f n
        (((tensorLeftShiftHom X k Y).c l).f n
          (tBasis (X := X) (Y := (shiftF D k).obj Y) hN p a b)) =
      tBasis (X := X) (Y := (shiftF D k).obj Y) hN p a b
    rw [tensorLeftShiftHom_tBasis, tensorLeftShiftInv_tBasis]
    exact tBasis_eq rfl rfl (by simp)
  inv_hom_id := Hom.ext fun l => GrVec.Hom.ext fun n =>
    tBasis_ext (X := X) (Y := Y) (n := n + k) fun i j hN p a b => by
      change ((tensorLeftShiftHom X k Y).c l).f n
          (((tensorLeftShiftInv X k Y).c l).f n
            (tBasis (X := X) (Y := Y) (n := n + k) hN p a b)) =
        tBasis (X := X) (Y := Y) (n := n + k) hN p a b
      rw [tensorLeftShiftInv_tBasis, tensorLeftShiftHom_tBasis]
      exact tBasis_eq rfl rfl (by simp)

/-- Shift commutation morphism `X⟦k⟧ ⊗ Y ⟶ (X ⊗ Y)⟦k⟧`. -/
def tensorRightShiftHom (Y : FusionCat D) (k : ℤ) (X : FusionCat D) :
    tensorObj D ((shiftF D k).obj X) Y ⟶ (shiftF D k).obj (tensorObj D X Y) :=
  ⟨fun l => ⟨fun n => tLift fun i j hN p a b =>
    tBasis (X := X) (Y := Y) (n := n + k) hN (p + k) (Fin.cast (shiftF_dim X k i p) a)
      (Fin.cast (congrArg (Y.c j).dim (show n - p = n + k - (p + k) by omega)) b)⟩⟩

/-- Inverse shift commutation morphism `(X ⊗ Y)⟦k⟧ ⟶ X⟦k⟧ ⊗ Y`. -/
def tensorRightShiftInv (Y : FusionCat D) (k : ℤ) (X : FusionCat D) :
    (shiftF D k).obj (tensorObj D X Y) ⟶ tensorObj D ((shiftF D k).obj X) Y :=
  ⟨fun l => ⟨fun n => tLift (X := X) (Y := Y) (n := n + k) fun i j hN p a b =>
    tBasis (X := (shiftF D k).obj X) (Y := Y) (n := n) hN (p - k)
      (Fin.cast ((congrArg (X.c i).dim (show p = p - k + k by omega)).trans
        (shiftF_dim X k i (p - k)).symm) a)
      (Fin.cast (congrArg (Y.c j).dim (show n + k - p = n - (p - k) by omega)) b)⟩⟩

private lemma tensorRightShiftHom_tBasis (Y : FusionCat D) (k : ℤ) (X : FusionCat D)
    {n : ℤ} {l i j : Fin 2} (hN : D.N i j l = true) (p : ℤ)
    (a : Fin ((((shiftF D k).obj X).c i).dim p)) (b : Fin ((Y.c j).dim (n - p))) :
    ((tensorRightShiftHom Y k X).c l).f n (tBasis hN p a b) =
      tBasis (X := X) (Y := Y) (n := n + k) hN (p + k) (Fin.cast (shiftF_dim X k i p) a)
        (Fin.cast (congrArg (Y.c j).dim (show n - p = n + k - (p + k) by omega)) b) :=
  tLift_tBasis _ hN p a b

private lemma tensorRightShiftInv_tBasis (Y : FusionCat D) (k : ℤ) (X : FusionCat D)
    {n : ℤ} {l i j : Fin 2} (hN : D.N i j l = true) (p : ℤ)
    (a : Fin ((X.c i).dim p)) (b : Fin ((Y.c j).dim (n + k - p))) :
    ((tensorRightShiftInv Y k X).c l).f n (tBasis (X := X) (Y := Y) (n := n + k) hN p a b) =
      tBasis (X := (shiftF D k).obj X) (Y := Y) (n := n) hN (p - k)
        (Fin.cast ((congrArg (X.c i).dim (show p = p - k + k by omega)).trans
          (shiftF_dim X k i (p - k)).symm) a)
        (Fin.cast (congrArg (Y.c j).dim (show n + k - p = n - (p - k) by omega)) b) :=
  tLift_tBasis (X := X) (Y := Y) (n := n + k) _ hN p a b

/-- Commutation isomorphism `X⟦k⟧ ⊗ Y ≅ (X ⊗ Y)⟦k⟧`. -/
def tensorRightShiftIso (Y : FusionCat D) (k : ℤ) (X : FusionCat D) :
    tensorObj D ((shiftF D k).obj X) Y ≅ (shiftF D k).obj (tensorObj D X Y) where
  hom := tensorRightShiftHom Y k X
  inv := tensorRightShiftInv Y k X
  hom_inv_id := Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => by
    change ((tensorRightShiftInv Y k X).c l).f n
        (((tensorRightShiftHom Y k X).c l).f n
          (tBasis (X := (shiftF D k).obj X) (Y := Y) hN p a b)) =
      tBasis (X := (shiftF D k).obj X) (Y := Y) hN p a b
    rw [tensorRightShiftHom_tBasis, tensorRightShiftInv_tBasis]
    exact tBasis_eq (by omega) (by simp) (by simp)
  inv_hom_id := Hom.ext fun l => GrVec.Hom.ext fun n =>
    tBasis_ext (X := X) (Y := Y) (n := n + k) fun i j hN p a b => by
      change ((tensorRightShiftHom Y k X).c l).f n
          (((tensorRightShiftInv Y k X).c l).f n
            (tBasis (X := X) (Y := Y) (n := n + k) hN p a b)) =
        tBasis (X := X) (Y := Y) (n := n + k) hN p a b
      rw [tensorRightShiftInv_tBasis, tensorRightShiftHom_tBasis]
      exact tBasis_eq (by omega) (by simp) (by simp)

instance instTensorLeftCommShift (X : FusionCat D) :
    (MonoidalCategory.tensorLeft X).CommShift ℤ where
  commShiftIso k := NatIso.ofComponents (tensorLeftShiftIso X k) fun {Y₁ Y₂} g =>
    Hom.ext fun l => GrVec.Hom.ext fun n => by
      change (((tensorHom (𝟙 X) ((shiftF D k).map g) ≫ tensorLeftShiftHom X k Y₂).c l).f n) =
        (((tensorLeftShiftHom X k Y₁ ≫ (shiftF D k).map (tensorHom (𝟙 X) g)).c l).f n)
      refine tBasis_ext fun i j hN p a b => ?_
      rw [comp_c, comp_c, GrVec.comp_f, GrVec.comp_f, LinearMap.comp_apply, LinearMap.comp_apply,
        tensorHom_tBasis, tensorLeftShiftHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
      change ((tensorLeftShiftHom X k Y₂).c l).f n _ =
        ((tensorHom (𝟙 X) g).c l).f (n + k) (tBasis hN p a _)
      rw [tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
      have hsub : n - p + k = n + k - p := by omega
      have hnat : (g.c j).f (n + k - p)
          (Pi.single (Fin.cast ((shiftF_dim Y₁ k j (n - p)).trans
            (congrArg (Y₁.c j).dim hsub)) b) 1) =
          GrVec.castV ((shiftF_dim Y₂ k j (n - p)).trans (congrArg (Y₂.c j).dim hsub))
            ((((shiftF D k).map g).c j).f (n - p) (Pi.single b 1)) := by
        have h := LinearMap.congr_fun (GrVec.castV_nat (g.c j) hsub)
          (Pi.single (Fin.cast (shiftF_dim Y₁ k j (n - p)) b) 1)
        simp only [LinearMap.comp_apply] at h
        rw [castV_single, Fin.cast_cast] at h
        rw [h]
        rfl
      rw [hnat]
      set y := (((shiftF D k).map g).c j).f (n - p) (Pi.single b 1)
      unfold tPure
      simp only [Fin.cast_eq_self]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [map_sum]
      simp_rw [map_smul, tensorLeftShiftHom_tBasis]
      exact sum_cast_tBasis (n := n + k) hN p a a'
        ((shiftF_dim Y₂ k j (n - p)).trans (congrArg (Y₂.c j).dim hsub)) y
  commShiftIso_zero := by
    apply Iso.ext; ext Y : 2; apply Hom.ext; intro l; apply GrVec.Hom.ext; intro n
    change ((tensorLeftShiftHom X 0 Y).c l).f n =
      (((tensorHom (𝟙 X) (shiftZeroIso Y).hom ≫ (shiftZeroIso (tensorObj D X Y)).inv).c l).f n)
    refine tBasis_ext fun i j hN p a b => ?_
    rw [comp_c, GrVec.comp_f, LinearMap.comp_apply, tensorLeftShiftHom_tBasis,
      tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
    have hcv : ((shiftZeroIso Y).hom.c j).f (n - p) (Pi.single b 1) =
        Pi.single (Fin.cast ((shiftF_dim Y 0 j (n - p)).trans
          (congrArg (Y.c j).dim (add_zero (n - p)))) b) 1 :=
      castV_single ((shiftF_dim Y 0 j (n - p)).trans (congrArg (Y.c j).dim (add_zero (n - p)))) b
    rw [hcv, tPure_single_sub]
    change tBasis (X := X) (Y := Y) (n := n + 0) hN p a _ =
      GrVec.castV (congrArg ((tensorObj D X Y).c l).dim (add_zero n).symm) (tBasis hN p a _)
    rw [castV_tBasis_p hN (add_zero n).symm rfl]
    exact tBasis_eq rfl rfl (by simp)
  commShiftIso_add a b := by
    apply Iso.ext; ext Y : 2; apply Hom.ext; intro l; apply GrVec.Hom.ext; intro n
    change ((tensorLeftShiftHom X (a + b) Y).c l).f n =
      (((tensorHom (𝟙 X) (shiftAddIso Y a b).hom ≫
        tensorLeftShiftHom X b ((shiftF D a).obj Y) ≫
        (shiftF D b).map (tensorLeftShiftHom X a Y) ≫
        (shiftAddIso (tensorObj D X Y) a b).inv).c l).f n)
    refine tBasis_ext fun i j hN p ax by_ => ?_
    rw [comp_c, comp_c, comp_c, GrVec.comp_f, GrVec.comp_f, GrVec.comp_f,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      tensorLeftShiftHom_tBasis, tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
    have hdim_eq : (((shiftF D (a + b)).obj Y).c j).dim (n - p) =
        (((shiftF D b).obj ((shiftF D a).obj Y)).c j).dim (n - p) :=
      (shiftF_dim Y (a + b) j (n - p)).trans
        (congrArg (Y.c j).dim (show n - p + (a + b) = n - p + b + a by omega))
    have hcv : (((shiftAddIso Y a b).hom.c j).f (n - p)) (Pi.single by_ 1) =
        Pi.single (Fin.cast hdim_eq by_) 1 :=
      castV_single hdim_eq by_
    rw [hcv, tPure_single_sub, tensorLeftShiftHom_tBasis]
    change tBasis (X := X) (Y := Y) (n := n + (a + b)) hN p ax _ =
      GrVec.castV (congrArg ((tensorObj D X Y).c l).dim (show n + b + a = n + (a + b) by omega))
        (((tensorLeftShiftHom X a Y).c l).f (n + b) (tBasis hN p ax _))
    rw [tensorLeftShiftHom_tBasis,
      castV_tBasis_p hN (show n + b + a = n + (a + b) by omega) rfl]
    exact tBasis_eq rfl rfl (by simp)

instance instTensorRightCommShift (Y : FusionCat D) :
    (MonoidalCategory.tensorRight Y).CommShift ℤ where
  commShiftIso k := NatIso.ofComponents (tensorRightShiftIso Y k) fun {X₁ X₂} g =>
    Hom.ext fun l => GrVec.Hom.ext fun n => by
      change (((tensorHom ((shiftF D k).map g) (𝟙 Y) ≫ tensorRightShiftHom Y k X₂).c l).f n) =
        (((tensorRightShiftHom Y k X₁ ≫ (shiftF D k).map (tensorHom g (𝟙 Y))).c l).f n)
      refine tBasis_ext fun i j hN p a b => ?_
      rw [comp_c, comp_c, GrVec.comp_f, GrVec.comp_f, LinearMap.comp_apply, LinearMap.comp_apply,
        tensorHom_tBasis, tensorRightShiftHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
      change ((tensorRightShiftHom Y k X₂).c l).f n _ =
        ((tensorHom g (𝟙 Y)).c l).f (n + k) (tBasis hN (p + k) _ _)
      rw [tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
      set x := (((shiftF D k).map g).c i).f p (Pi.single a 1)
      have hx : (g.c i).f (p + k) (Pi.single (Fin.cast (shiftF_dim X₁ k i p) a) 1) =
          GrVec.castV (shiftF_dim X₂ k i p) x := rfl
      rw [hx, vec_eq_sum_single x, tPure_sum_left, map_sum]
      simp_rw [tPure_smul_left, map_smul, tPure_single_sub, tensorRightShiftHom_tBasis]
      rw [map_sum, tPure_sum_left]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [map_smul, castV_single, tPure_smul_left, tPure_single_sub]
      rfl
  commShiftIso_zero := by
    apply Iso.ext; ext X : 2; apply Hom.ext; intro l; apply GrVec.Hom.ext; intro n
    change ((tensorRightShiftHom Y 0 X).c l).f n =
      (((tensorHom (shiftZeroIso X).hom (𝟙 Y) ≫ (shiftZeroIso (tensorObj D X Y)).inv).c l).f n)
    refine tBasis_ext fun i j hN p a b => ?_
    rw [comp_c, GrVec.comp_f, LinearMap.comp_apply, tensorRightShiftHom_tBasis,
      tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
    have hcv : ((shiftZeroIso X).hom.c i).f p (Pi.single a 1) =
        Pi.single (Fin.cast ((shiftF_dim X 0 i p).trans
          (congrArg (X.c i).dim (add_zero p))) a) 1 :=
      castV_single ((shiftF_dim X 0 i p).trans (congrArg (X.c i).dim (add_zero p))) a
    rw [hcv, tPure_single_sub]
    change tBasis (X := X) (Y := Y) (n := n + 0) hN (p + 0) _ _ =
      GrVec.castV (congrArg ((tensorObj D X Y).c l).dim (add_zero n).symm) (tBasis hN p _ b)
    rw [castV_tBasis_p hN (add_zero n).symm (add_zero p).symm]
    exact tBasis_eq rfl (by simp) (by simp)
  commShiftIso_add a b := by
    apply Iso.ext; ext X : 2; apply Hom.ext; intro l; apply GrVec.Hom.ext; intro n
    change ((tensorRightShiftHom Y (a + b) X).c l).f n =
      (((tensorHom (shiftAddIso X a b).hom (𝟙 Y) ≫
        tensorRightShiftHom Y b ((shiftF D a).obj X) ≫
        (shiftF D b).map (tensorRightShiftHom Y a X) ≫
        (shiftAddIso (tensorObj D X Y) a b).inv).c l).f n)
    refine tBasis_ext fun i j hN p ax by_ => ?_
    rw [comp_c, comp_c, comp_c, GrVec.comp_f, GrVec.comp_f, GrVec.comp_f,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      tensorRightShiftHom_tBasis, tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
    have hdim_eq : (((shiftF D (a + b)).obj X).c i).dim p =
        (((shiftF D b).obj ((shiftF D a).obj X)).c i).dim p :=
      (shiftF_dim X (a + b) i p).trans
        (congrArg (X.c i).dim (show p + (a + b) = p + b + a by omega))
    have hcv : (((shiftAddIso X a b).hom.c i).f p) (Pi.single ax 1) =
        Pi.single (Fin.cast hdim_eq ax) 1 :=
      castV_single hdim_eq ax
    rw [hcv, tPure_single_sub, tensorRightShiftHom_tBasis]
    change tBasis (X := X) (Y := Y) (n := n + (a + b)) hN (p + (a + b)) _ _ =
      GrVec.castV (congrArg ((tensorObj D X Y).c l).dim (show n + b + a = n + (a + b) by omega))
        (((tensorRightShiftHom Y a X).c l).f (n + b) (tBasis hN (p + b) _ _))
    rw [tensorRightShiftHom_tBasis,
      castV_tBasis_p hN (show n + b + a = n + (a + b) by omega)
        (show p + b + a = p + (a + b) by omega)]
    exact tBasis_eq rfl (by simp) (by simp)

/-- Block index for `tensorLeft X` at component `l`. -/
abbrev LBlk (D : FusionData) (X : FusionCat D) (l : Fin 2) : Type :=
  Σ (i : Fin 2) (j : Fin 2) (_ : PLift (D.N i j l = true))
    (p : (X.c i).dim.support), Fin ((X.c i).dim p.1)

def lProj {X Y : FusionCat D} {n : ℤ} {l : Fin 2} (k : LBlk D X l) :
    ((tensorObj D X Y).c l).V n →ₗ[ZMod 5] (Y.c k.2.1).V (n - k.2.2.2.1.1) where
  toFun v b := v (tIdxFin k.2.2.1.down k.2.2.2.1.1 k.2.2.2.2 b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lInj {X Y : FusionCat D} {n : ℤ} {l : Fin 2} (k : LBlk D X l) :
    (Y.c k.2.1).V (n - k.2.2.2.1.1) →ₗ[ZMod 5] ((tensorObj D X Y).c l).V n where
  toFun y := tPure k.2.2.1.down (add_sub_cancel k.2.2.2.1.1 n) (Pi.single k.2.2.2.2 1) y
  map_add' _ _ := tPure_add_right _ _ _ _ _
  map_smul' _ _ := tPure_smul_right _ _ _ _ _

private lemma lProj_lSum {X Y : FusionCat D} {n : ℤ} {l : Fin 2}
    (v : ((tensorObj D X Y).c l).V n) :
    (∑ k : LBlk D X l, lInj k (lProj k v)) = v := by
  have hv := vec_eq_sum_tBasis v
  conv_rhs => rw [hv]
  have hterm : ∀ k : LBlk D X l,
      lInj k (lProj k v) =
        ∑ b : Fin ((Y.c k.2.1).dim (n - k.2.2.2.1.1)),
          v (tIdxFin k.2.2.1.down k.2.2.2.1.1 k.2.2.2.2 b) •
            tBasis k.2.2.1.down k.2.2.2.1.1 k.2.2.2.2 b := by
    intro k
    change tPure k.2.2.1.down (add_sub_cancel k.2.2.2.1.1 n)
      (Pi.single k.2.2.2.2 1) (lProj k v) = _
    unfold tPure
    simp only [Fin.cast_eq_self]
    have ha : ∀ a' : Fin ((X.c k.1).dim k.2.2.2.1.1),
        (∑ b : Fin ((Y.c k.2.1).dim (n - k.2.2.2.1.1)),
          ((Pi.single (M := fun _ => ZMod 5) k.2.2.2.2 (1 : ZMod 5)) a' * lProj k v b) •
            tBasis k.2.2.1.down k.2.2.2.1.1 a' b) =
        if a' = k.2.2.2.2 then
          ∑ b : Fin ((Y.c k.2.1).dim (n - k.2.2.2.1.1)),
            v (tIdxFin k.2.2.1.down k.2.2.2.1.1 a' b) •
              tBasis k.2.2.1.down k.2.2.2.1.1 a' b
        else 0 := by
      intro a'
      by_cases ha' : a' = k.2.2.2.2
      · rw [ha', if_pos rfl]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Pi.single_eq_same, one_mul, lProj, LinearMap.coe_mk, AddHom.coe_mk]
      · rw [if_neg ha']
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [Pi.single_eq_of_ne ha', zero_mul, zero_smul]
    simp_rw [ha, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp_rw [hterm]
  let e : (Σ k : LBlk D X l, Fin ((Y.c k.2.1).dim (n - k.2.2.2.1.1))) ≃ TIdx D X Y n l :=
    { toFun := fun ⟨⟨i, j, h, p, a⟩, b⟩ => ⟨i, j, h, p, (a, b)⟩
      invFun := fun ⟨i, j, h, p, (a, b)⟩ => ⟨⟨i, j, h, p, a⟩, b⟩
      left_inv := fun ⟨⟨_, _, _, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, (_, _)⟩ => rfl }
  let g : (Σ k : LBlk D X l, Fin ((Y.c k.2.1).dim (n - k.2.2.2.1.1))) →
      ((tensorObj D X Y).c l).V n :=
    fun p => v (tIdxFin p.1.2.2.1.down p.1.2.2.2.1.1 p.1.2.2.2.2 p.2) •
      tBasis p.1.2.2.1.down p.1.2.2.2.1.1 p.1.2.2.2.2 p.2
  change (∑ k : LBlk D X l, ∑ b : Fin ((Y.c k.2.1).dim (n - k.2.2.2.1.1)), g ⟨k, b⟩) = _
  rw [← Fintype.sum_sigma]
  exact Fintype.sum_equiv e _ _ fun ⟨⟨_, _, _, _, _⟩, _⟩ => rfl

private lemma lProj_inj {X Y : FusionCat D} {n : ℤ} {l : Fin 2}
    (w : ((tensorObj D X Y).c l).V n) (h : ∀ k : LBlk D X l, lProj k w = 0) : w = 0 := by
  rw [← lProj_lSum w]
  simp [h]

private lemma lProj_lInj {X Y : FusionCat D} {n : ℤ} {l : Fin 2}
    (k k' : LBlk D X l) (z : (Y.c k'.2.1).V (n - k'.2.2.2.1.1)) :
    lProj k (lInj k' z) = if hk : k' = k then hk ▸ z else 0 := by
  funext b
  change (tPure k'.2.2.1.down (add_sub_cancel k'.2.2.2.1.1 n) (Pi.single k'.2.2.2.2 1) z)
    (tIdxFin k.2.2.1.down k.2.2.2.1.1 k.2.2.2.2 b) = _
  unfold tPure
  simp only [Fin.cast_eq_self]
  rw [Finset.sum_apply]
  by_cases hk : k' = k
  · subst hk
    simp only [↓reduceDIte]
    have ha : ∀ a' : Fin ((X.c k'.1).dim k'.2.2.2.1.1),
        (∑ b' : Fin ((Y.c k'.2.1).dim (n - k'.2.2.2.1.1)),
          ((Pi.single (M := fun _ => ZMod 5) k'.2.2.2.2 (1 : ZMod 5)) a' * z b') •
            tBasis k'.2.2.1.down k'.2.2.2.1.1 a' b')
          (tIdxFin k'.2.2.1.down k'.2.2.2.1.1 k'.2.2.2.2 b) =
        if a' = k'.2.2.2.2 then z b else 0 := by
      intro a'; rw [Finset.sum_apply]
      by_cases ha' : a' = k'.2.2.2.2
      · rw [ha', if_pos rfl]
        have hb : ∀ b' : Fin ((Y.c k'.2.1).dim (n - k'.2.2.2.1.1)),
            (((Pi.single (M := fun _ => ZMod 5) k'.2.2.2.2 (1 : ZMod 5)) k'.2.2.2.2 * z b') •
              tBasis k'.2.2.1.down k'.2.2.2.1.1 k'.2.2.2.2 b')
              (tIdxFin k'.2.2.1.down k'.2.2.2.1.1 k'.2.2.2.2 b) =
            if b' = b then z b else 0 := by
          intro b'
          rw [Pi.single_eq_same, one_mul]
          change z b' * (Pi.single (M := fun _ => ZMod 5)
            (tIdxFin k'.2.2.1.down k'.2.2.2.1.1 k'.2.2.2.2 b') (1 : ZMod 5))
            (tIdxFin k'.2.2.1.down k'.2.2.2.1.1 k'.2.2.2.2 b) = _
          by_cases hb' : b' = b
          · subst hb'; simp
          · have hne : tIdxFin k'.2.2.1.down k'.2.2.2.1.1 k'.2.2.2.2 b ≠
                tIdxFin k'.2.2.1.down k'.2.2.2.1.1 k'.2.2.2.2 b' := by
              intro he
              have hm := (tEquiv D X Y n l).injective he
              have : (k'.2.2.2.2, b) = (k'.2.2.2.2, b') := by
                injection hm with _ h2; injection h2 with _ h3
                injection h3 with _ h4; injection h4 with _ h5
              exact hb' (Prod.mk.inj this).2.symm
            rw [Pi.single_eq_of_ne hne, mul_zero, if_neg hb']
        simp_rw [hb, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      · rw [if_neg ha']
        refine Finset.sum_eq_zero fun b' _ => ?_
        rw [Pi.single_eq_of_ne ha', zero_mul, zero_smul, Pi.zero_apply]
    simp_rw [ha, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · simp only [hk, ↓reduceDIte, Pi.zero_apply]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun b' _ => ?_
    by_cases ha' : a' = k'.2.2.2.2
    · rw [ha']
      change (_ * _) * (Pi.single (M := fun _ => ZMod 5)
        (tIdxFin k'.2.2.1.down k'.2.2.2.1.1 k'.2.2.2.2 b') (1 : ZMod 5))
        (tIdxFin k.2.2.1.down k.2.2.2.1.1 k.2.2.2.2 b) = 0
      have hne : tIdxFin k.2.2.1.down k.2.2.2.1.1 k.2.2.2.2 b ≠
          tIdxFin k'.2.2.1.down k'.2.2.2.1.1 k'.2.2.2.2 b' := by
        intro he
        have hm := (tEquiv D X Y n l).injective he
        rcases k with ⟨i1, j1, ⟨h1⟩, ⟨p1, hp1⟩, a1⟩
        rcases k' with ⟨i2, j2, ⟨h2⟩, ⟨p2, hp2⟩, a2⟩
        dsimp only [mkTIdx] at hm
        cases hm; exact hk rfl
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · rw [Pi.single_eq_of_ne ha', zero_mul, zero_smul, Pi.zero_apply]

private lemma lInj_whiskerLeft {X Y₁ Y₂ : FusionCat D} (g : Y₁ ⟶ Y₂) {n : ℤ} {l : Fin 2}
    (k : LBlk D X l) (y : (Y₁.c k.2.1).V (n - k.2.2.2.1.1)) :
    ((tensorHom (𝟙 X) g).c l).f n (lInj k y) = lInj k ((g.c k.2.1).f (n - k.2.2.2.1.1) y) := by
  change ((tensorHom (𝟙 X) g).c l).f n
    (tPure k.2.2.1.down (add_sub_cancel k.2.2.2.1.1 n) (Pi.single k.2.2.2.2 1) y) = _
  rw [tensorHom_tPure, id_c, GrVec.id_f, LinearMap.id_apply]
  rfl

private lemma lProj_whiskerLeft {X Y₁ Y₂ : FusionCat D} (g : Y₁ ⟶ Y₂) {n : ℤ} {l : Fin 2}
    (k : LBlk D X l) (v : ((tensorObj D X Y₁).c l).V n) :
    lProj k (((tensorHom (𝟙 X) g).c l).f n v) = (g.c k.2.1).f (n - k.2.2.2.1.1) (lProj k v) := by
  conv_lhs => rw [← lProj_lSum v, map_sum, map_sum]
  have h1 : ∀ k' : LBlk D X l,
      lProj k (((tensorHom (𝟙 X) g).c l).f n (lInj k' (lProj k' v))) =
        if hk : k' = k then
          hk ▸ (g.c k'.2.1).f (n - k'.2.2.2.1.1) (lProj k' v)
        else 0 := fun k' => by
    rw [lInj_whiskerLeft, lProj_lInj]
  simp_rw [h1, Finset.sum_dite_eq', Finset.mem_univ]
  simp

private lemma shiftMor_tensorLeft_comm {X Z Y₁ : FusionCat D} (w : Z ⟶ Y₁⟦(1 : ℤ)⟧)
    {n : ℤ} {l : Fin 2} (k : LBlk D X l) :
    (∀ v : ((tensorObj D X Z).c l).V n,
      lProj (n := n + 1) k
        (GrVec.shiftMor (X := (tensorObj D X Y₁).c l)
          (((tensorHom (𝟙 X) w) ≫ tensorLeftShiftHom X 1 Y₁).c l) n v) =
        GrVec.castV (congrArg (Y₁.c k.2.1).dim
          (show n - k.2.2.2.1.1 + 1 = n + 1 - k.2.2.2.1.1 by omega))
          (GrVec.shiftMor (w.c k.2.1) (n - k.2.2.2.1.1) (lProj k v))) ∧
    (∀ y : (Z.c k.2.1).V (n - k.2.2.2.1.1),
      GrVec.shiftMor (X := (tensorObj D X Y₁).c l)
        (((tensorHom (𝟙 X) w) ≫ tensorLeftShiftHom X 1 Y₁).c l) n (lInj k y) =
        lInj (n := n + 1) k
          (GrVec.castV (congrArg (Y₁.c k.2.1).dim
            (show n - k.2.2.2.1.1 + 1 = n + 1 - k.2.2.2.1.1 by omega))
            (GrVec.shiftMor (w.c k.2.1) (n - k.2.2.2.1.1) y))) := by
  have hinj_any : ∀ (k' : LBlk D X l) (y : (Z.c k'.2.1).V (n - k'.2.2.2.1.1)),
      GrVec.shiftMor (X := (tensorObj D X Y₁).c l)
        (((tensorHom (𝟙 X) w) ≫ tensorLeftShiftHom X 1 Y₁).c l) n (lInj k' y) =
        lInj (n := n + 1) k'
          (GrVec.castV (congrArg (Y₁.c k'.2.1).dim
            (show n - k'.2.2.2.1.1 + 1 = n + 1 - k'.2.2.2.1.1 by omega))
            (GrVec.shiftMor (w.c k'.2.1) (n - k'.2.2.2.1.1) y)) := by
    intro k' y
    change ((tensorLeftShiftHom X 1 Y₁).c l).f n (((tensorHom (𝟙 X) w).c l).f n (lInj k' y)) =
      lInj (n := n + 1) k'
        (GrVec.castV (congrArg (Y₁.c k'.2.1).dim
          (show n - k'.2.2.2.1.1 + 1 = n + 1 - k'.2.2.2.1.1 by omega))
          ((w.c k'.2.1).f (n - k'.2.2.2.1.1) y))
    rw [lInj_whiskerLeft]
    set z := (w.c k'.2.1).f (n - k'.2.2.2.1.1) y
    change ((tensorLeftShiftHom X 1 Y₁).c l).f n
      (tPure (X := X) (Y := (shiftF D 1).obj Y₁)
        k'.2.2.1.down (add_sub_cancel k'.2.2.2.1.1 n) (Pi.single k'.2.2.2.2 1) z) =
      tPure k'.2.2.1.down (add_sub_cancel k'.2.2.2.1.1 (n + 1)) (Pi.single k'.2.2.2.2 1)
        (GrVec.castV ((shiftF_dim Y₁ 1 k'.2.1 (n - k'.2.2.2.1.1)).trans
          (congrArg (Y₁.c k'.2.1).dim
            (show n - k'.2.2.2.1.1 + 1 = n + 1 - k'.2.2.2.1.1 by omega))) z)
    unfold tPure
    simp only [Fin.cast_eq_self]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [map_sum]
    simp_rw [map_smul, tensorLeftShiftHom_tBasis]
    exact sum_cast_tBasis (n := n + 1) k'.2.2.1.down k'.2.2.2.1.1 k'.2.2.2.2 a'
      ((shiftF_dim Y₁ 1 k'.2.1 (n - k'.2.2.2.1.1)).trans
        (congrArg (Y₁.c k'.2.1).dim
          (show n - k'.2.2.2.1.1 + 1 = n + 1 - k'.2.2.2.1.1 by omega))) z
  refine ⟨fun v => ?_, hinj_any k⟩
  conv_lhs => rw [← lProj_lSum v, map_sum, map_sum]
  have h1 : ∀ k' : LBlk D X l,
      lProj (n := n + 1) k
        (GrVec.shiftMor (X := (tensorObj D X Y₁).c l)
          (((tensorHom (𝟙 X) w) ≫ tensorLeftShiftHom X 1 Y₁).c l) n (lInj k' (lProj k' v))) =
        if hk : k' = k then
          hk ▸ GrVec.castV (congrArg (Y₁.c k'.2.1).dim
            (show n - k'.2.2.2.1.1 + 1 = n + 1 - k'.2.2.2.1.1 by omega))
            (GrVec.shiftMor (w.c k'.2.1) (n - k'.2.2.2.1.1) (lProj k' v))
        else 0 := fun k' => by
    rw [hinj_any k', lProj_lInj]
  simp_rw [h1, Finset.sum_dite_eq', Finset.mem_univ]
  simp

private lemma tensorLeft_exact₁ (X : FusionCat D) (T : Triangle (FusionCat D))
    (hT : T ∈ distTriang (FusionCat D)) (l : Fin 2) (n : ℤ) :
    LinearMap.range (((tensorHom (𝟙 X) T.mor₁).c l).f n) =
      LinearMap.ker (((tensorHom (𝟙 X) T.mor₂).c l).f n) := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    apply lProj_inj; intro k
    rw [lProj_whiskerLeft, lProj_whiskerLeft]
    have h := (hT k.2.1 (n - k.2.2.2.1.1)).1
    change LinearMap.range ((T.mor₁.c k.2.1).f (n - k.2.2.2.1.1)) =
      LinearMap.ker ((T.mor₂.c k.2.1).f (n - k.2.2.2.1.1)) at h
    have hmem : (T.mor₁.c k.2.1).f (n - k.2.2.2.1.1) (lProj k x) ∈
        LinearMap.ker ((T.mor₂.c k.2.1).f (n - k.2.2.2.1.1)) := by
      rw [← h]; exact ⟨lProj k x, rfl⟩
    exact hmem
  · intro hgy
    have hpre : ∀ k : LBlk D X l, ∃ u : (T.obj₁.c k.2.1).V (n - k.2.2.2.1.1),
        (T.mor₁.c k.2.1).f (n - k.2.2.2.1.1) u = lProj k y := fun k => by
      have h := (hT k.2.1 (n - k.2.2.2.1.1)).1
      change LinearMap.range ((T.mor₁.c k.2.1).f (n - k.2.2.2.1.1)) =
        LinearMap.ker ((T.mor₂.c k.2.1).f (n - k.2.2.2.1.1)) at h
      have hmem : lProj k y ∈ LinearMap.range ((T.mor₁.c k.2.1).f (n - k.2.2.2.1.1)) := by
        rw [h, LinearMap.mem_ker, ← lProj_whiskerLeft, hgy, map_zero]
      exact hmem
    refine ⟨∑ k : LBlk D X l, lInj k (hpre k).choose, ?_⟩
    rw [map_sum]
    have h1 : ∀ k : LBlk D X l,
        ((tensorHom (𝟙 X) T.mor₁).c l).f n (lInj k (hpre k).choose) = lInj k (lProj k y) :=
      fun k => by rw [lInj_whiskerLeft, (hpre k).choose_spec]
    simp_rw [h1, lProj_lSum]

private lemma tensorLeft_exact₂ (X : FusionCat D) (T : Triangle (FusionCat D))
    (hT : T ∈ distTriang (FusionCat D)) (l : Fin 2) (n : ℤ) :
    LinearMap.range (((tensorHom (𝟙 X) T.mor₂).c l).f n) =
      LinearMap.ker (GrVec.shiftMor (X := (tensorObj D X T.obj₁).c l)
        (((tensorHom (𝟙 X) T.mor₃) ≫ tensorLeftShiftHom X 1 T.obj₁).c l) n) := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    apply lProj_inj; intro k
    rw [(shiftMor_tensorLeft_comm T.mor₃ k).1, lProj_whiskerLeft]
    have hmem : (T.mor₂.c k.2.1).f (n - k.2.2.2.1.1) (lProj k x) ∈
        LinearMap.ker (GrVec.shiftMor (T.mor₃.c k.2.1) (n - k.2.2.2.1.1)) := by
      have h := (hT k.2.1 (n - k.2.2.2.1.1)).2.1
      change LinearMap.range ((T.mor₂.c k.2.1).f (n - k.2.2.2.1.1)) =
        LinearMap.ker (GrVec.shiftMor (T.mor₃.c k.2.1) (n - k.2.2.2.1.1)) at h
      rw [← h]; exact ⟨lProj k x, rfl⟩
    rw [LinearMap.mem_ker.mp hmem, map_zero]
  · intro hgy
    have hpre : ∀ k : LBlk D X l, ∃ u : (T.obj₂.c k.2.1).V (n - k.2.2.2.1.1),
        (T.mor₂.c k.2.1).f (n - k.2.2.2.1.1) u = lProj k y := fun k => by
      have h := (hT k.2.1 (n - k.2.2.2.1.1)).2.1
      change LinearMap.range ((T.mor₂.c k.2.1).f (n - k.2.2.2.1.1)) =
        LinearMap.ker (GrVec.shiftMor (T.mor₃.c k.2.1) (n - k.2.2.2.1.1)) at h
      have h0 : GrVec.castV (congrArg (T.obj₁.c k.2.1).dim
          (show n - k.2.2.2.1.1 + 1 = n + 1 - k.2.2.2.1.1 by omega))
          (GrVec.shiftMor (T.mor₃.c k.2.1) (n - k.2.2.2.1.1) (lProj k y)) = 0 := by
        rw [← (shiftMor_tensorLeft_comm T.mor₃ k).1, hgy, map_zero]
      have hker : GrVec.shiftMor (T.mor₃.c k.2.1) (n - k.2.2.2.1.1) (lProj k y) = 0 := by
        have hinv : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (v : Fin m₁ → ZMod 5),
            GrVec.castV hm v = 0 → v = 0 := fun hm v hv => by subst hm; exact hv
        exact hinv _ _ h0
      have hmem : lProj k y ∈ LinearMap.range ((T.mor₂.c k.2.1).f (n - k.2.2.2.1.1)) := by
        rw [h, LinearMap.mem_ker]; exact hker
      exact hmem
    refine ⟨∑ k : LBlk D X l, lInj k (hpre k).choose, ?_⟩
    rw [map_sum]
    have h1 : ∀ k : LBlk D X l,
        ((tensorHom (𝟙 X) T.mor₂).c l).f n (lInj k (hpre k).choose) = lInj k (lProj k y) :=
      fun k => by rw [lInj_whiskerLeft, (hpre k).choose_spec]
    simp_rw [h1, lProj_lSum]

private lemma tensorLeft_exact₃ (X : FusionCat D) (T : Triangle (FusionCat D))
    (hT : T ∈ distTriang (FusionCat D)) (l : Fin 2) (n : ℤ) :
    LinearMap.range (GrVec.shiftMor (X := (tensorObj D X T.obj₁).c l)
        (((tensorHom (𝟙 X) T.mor₃) ≫ tensorLeftShiftHom X 1 T.obj₁).c l) n) =
      LinearMap.ker (((tensorHom (𝟙 X) T.mor₁).c l).f (n + 1)) := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    apply lProj_inj; intro k
    rw [lProj_whiskerLeft, (shiftMor_tensorLeft_comm T.mor₃ k).1]
    have heq : n - k.2.2.2.1.1 + 1 = n + 1 - k.2.2.2.1.1 := by omega
    have h := (hT k.2.1 (n - k.2.2.2.1.1)).2.2
    change LinearMap.range (GrVec.shiftMor (T.mor₃.c k.2.1) (n - k.2.2.2.1.1)) =
      LinearMap.ker ((T.mor₁.c k.2.1).f (n - k.2.2.2.1.1 + 1)) at h
    have h0 : (T.mor₁.c k.2.1).f (n - k.2.2.2.1.1 + 1)
        (GrVec.shiftMor (T.mor₃.c k.2.1) (n - k.2.2.2.1.1) (lProj k x)) = 0 := by
      have hmem : GrVec.shiftMor (T.mor₃.c k.2.1) (n - k.2.2.2.1.1) (lProj k x) ∈
          LinearMap.ker ((T.mor₁.c k.2.1).f (n - k.2.2.2.1.1 + 1)) := by
        rw [← h]; exact ⟨lProj k x, rfl⟩
      exact hmem
    have hnat := LinearMap.congr_fun (GrVec.castV_nat (T.mor₁.c k.2.1) heq)
      (GrVec.shiftMor (T.mor₃.c k.2.1) (n - k.2.2.2.1.1) (lProj k x))
    simp only [LinearMap.comp_apply] at hnat
    exact hnat.trans (by rw [h0, map_zero])
  · intro hgy
    have hpre : ∀ k : LBlk D X l, ∃ u : (T.obj₃.c k.2.1).V (n - k.2.2.2.1.1),
        GrVec.castV (congrArg (T.obj₁.c k.2.1).dim
          (show n - k.2.2.2.1.1 + 1 = n + 1 - k.2.2.2.1.1 by omega))
          (GrVec.shiftMor (T.mor₃.c k.2.1) (n - k.2.2.2.1.1) u) = lProj (n := n + 1) k y :=
      fun k => by
        have heq : n - k.2.2.2.1.1 + 1 = n + 1 - k.2.2.2.1.1 := by omega
        have h := (hT k.2.1 (n - k.2.2.2.1.1)).2.2
        change LinearMap.range (GrVec.shiftMor (T.mor₃.c k.2.1) (n - k.2.2.2.1.1)) =
          LinearMap.ker ((T.mor₁.c k.2.1).f (n - k.2.2.2.1.1 + 1)) at h
        have hy0 : (T.mor₁.c k.2.1).f (n + 1 - k.2.2.2.1.1) (lProj (n := n + 1) k y) = 0 := by
          rw [← lProj_whiskerLeft, hgy, map_zero]
        have hy_pre : (T.mor₁.c k.2.1).f (n - k.2.2.2.1.1 + 1)
            (GrVec.castV (congrArg (T.obj₁.c k.2.1).dim heq.symm)
              (lProj (n := n + 1) k y)) = 0 := by
          have hnat := LinearMap.congr_fun (GrVec.castV_nat (T.mor₁.c k.2.1) heq.symm)
            (lProj (n := n + 1) k y)
          simp only [LinearMap.comp_apply] at hnat
          rw [hnat, hy0, map_zero]
        have hmem : GrVec.castV (congrArg (T.obj₁.c k.2.1).dim heq.symm) (lProj (n := n + 1) k y) ∈
            LinearMap.range (GrVec.shiftMor (T.mor₃.c k.2.1) (n - k.2.2.2.1.1)) := by
          rw [h, LinearMap.mem_ker]; exact hy_pre
        obtain ⟨u, hu⟩ := hmem
        refine ⟨u, ?_⟩
        rw [hu]
        have hcc : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (v : Fin m₂ → ZMod 5),
            GrVec.castV hm (GrVec.castV hm.symm v) = v := fun hm v => by subst hm; rfl
        exact hcc _ _
    refine ⟨∑ k : LBlk D X l, lInj k (hpre k).choose, ?_⟩
    rw [map_sum]
    have h1 : ∀ k : LBlk D X l,
        GrVec.shiftMor (X := (tensorObj D X T.obj₁).c l)
          (((tensorHom (𝟙 X) T.mor₃) ≫ tensorLeftShiftHom X 1 T.obj₁).c l) n
          (lInj k (hpre k).choose) = lInj (n := n + 1) k (lProj (n := n + 1) k y) :=
      fun k => by rw [(shiftMor_tensorLeft_comm T.mor₃ k).2, (hpre k).choose_spec]
    simp_rw [h1, lProj_lSum]

instance instTensorLeftTriangulated (X : FusionCat D) :
    (MonoidalCategory.tensorLeft X).IsTriangulated where
  map_distinguished T hT l n :=
    ⟨tensorLeft_exact₁ X T hT l n, tensorLeft_exact₂ X T hT l n, tensorLeft_exact₃ X T hT l n⟩

/-- Unsigned swap morphism `Y ⊗ X ⟶ X ⊗ Y` for `tensorRight` triangulatedness. -/
def swapHom (Y X : FusionCat D) : tensorObj D Y X ⟶ tensorObj D X Y :=
  ⟨fun l => ⟨fun n => tLift fun i j hN p b a =>
    tBasis (D.N_symm i j l ▸ hN) (n - p) a
      (Fin.cast (congrArg (Y.c i).dim (show p = n - (n - p) by omega)) b)⟩⟩

private lemma swapHom_tBasis (Y X : FusionCat D) {n : ℤ} {l i j : Fin 2}
    (hN : D.N i j l = true) (p : ℤ)
    (b : Fin ((Y.c i).dim p)) (a : Fin ((X.c j).dim (n - p))) :
    ((swapHom Y X).c l).f n (tBasis hN p b a) =
      tBasis (D.N_symm i j l ▸ hN) (n - p) a
        (Fin.cast (congrArg (Y.c i).dim (show p = n - (n - p) by omega)) b) :=
  tLift_tBasis _ hN p b a

/-- Unsigned swap isomorphism `Y ⊗ X ≅ X ⊗ Y`. -/
def swapIso (Y X : FusionCat D) : tensorObj D Y X ≅ tensorObj D X Y where
  hom := swapHom Y X
  inv := swapHom X Y
  hom_inv_id := Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p b a => by
    rw [comp_c, id_c, GrVec.comp_f, GrVec.id_f, LinearMap.comp_apply, LinearMap.id_apply,
      swapHom_tBasis, swapHom_tBasis]
    exact tBasis_eq (by omega) (by simp) (by simp)
  inv_hom_id := Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun j i hN p a b => by
    rw [comp_c, id_c, GrVec.comp_f, GrVec.id_f, LinearMap.comp_apply, LinearMap.id_apply,
      swapHom_tBasis, swapHom_tBasis]
    exact tBasis_eq (by omega) (by simp) (by simp)

instance instTensorRightTriangulated (Y : FusionCat D) :
    (MonoidalCategory.tensorRight Y).IsTriangulated where
  map_distinguished T hT := by
    have hL := (instTensorLeftTriangulated Y).map_distinguished T hT
    have hnat : ∀ {X₁ X₂ : FusionCat D} (f : X₁ ⟶ X₂),
        (Y ◁ f) ≫ (swapIso Y X₂).hom = (swapIso Y X₁).hom ≫ (f ▷ Y) := by
      intro X₁ X₂ f
      refine Hom.ext fun l => GrVec.Hom.ext fun n => tBasis_ext fun i j hN p b a => ?_
      rw [comp_c, comp_c, GrVec.comp_f, GrVec.comp_f, LinearMap.comp_apply, LinearMap.comp_apply]
      change ((swapHom Y X₂).c l).f n (((tensorHom (𝟙 Y) f).c l).f n (tBasis hN p b a)) =
        ((tensorHom f (𝟙 Y)).c l).f n (((swapHom Y X₁).c l).f n (tBasis hN p b a))
      rw [tensorHom_tBasis, swapHom_tBasis, tensorHom_tBasis]
      simp only [id_c, GrVec.id_f, LinearMap.id_apply]
      set z := (f.c j).f (n - p) (Pi.single a 1)
      unfold tPure
      simp only [Fin.cast_eq_self]
      rw [map_sum]
      simp_rw [map_sum]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      have hb1 : ∀ b' : Fin ((Y.c i).dim p),
          ((swapHom Y X₂).c l).f n (((Pi.single (M := fun _ => ZMod 5) b (1 : ZMod 5)) b' * z a') •
            tBasis hN p b' a') =
          if b' = b then
            z a' • tBasis (D.N_symm i j l ▸ hN) (n - p) a'
              (Fin.cast (congrArg (Y.c i).dim (show p = n - (n - p) by omega)) b)
          else 0 := by
        intro b'
        by_cases hb' : b' = b
        · subst hb'; rw [map_smul, swapHom_tBasis]; simp
        · rw [Pi.single_eq_of_ne hb', zero_mul, zero_smul, map_zero, if_neg hb']
      have hb2 : ∀ b' : Fin ((Y.c i).dim (n - (n - p))),
          (z a' * (Pi.single (M := fun _ => ZMod 5)
            (Fin.cast (congrArg (Y.c i).dim (show p = n - (n - p) by omega)) b)
            (1 : ZMod 5)) b') •
            tBasis (D.N_symm i j l ▸ hN) (n - p) a' b' =
          if b' = Fin.cast (congrArg (Y.c i).dim (show p = n - (n - p) by omega)) b then
            z a' • tBasis (D.N_symm i j l ▸ hN) (n - p) a'
              (Fin.cast (congrArg (Y.c i).dim (show p = n - (n - p) by omega)) b)
          else 0 := by
        intro b'
        by_cases hb' : b' = Fin.cast (congrArg (Y.c i).dim (show p = n - (n - p) by omega)) b
        · subst hb'; simp
        · rw [Pi.single_eq_of_ne hb', mul_zero, zero_smul, if_neg hb']
      simp_rw [hb1, hb2, Finset.sum_ite_eq', Finset.mem_univ]
    have hshift :
        ((MonoidalCategory.tensorLeft Y).commShiftIso 1).hom.app T.obj₁ ≫
          (swapIso Y T.obj₁).hom⟦(1 : ℤ)⟧' =
        (swapIso Y (T.obj₁⟦(1 : ℤ)⟧)).hom ≫
          ((MonoidalCategory.tensorRight Y).commShiftIso 1).hom.app T.obj₁ :=
      Hom.ext fun l => GrVec.Hom.ext fun n => by
        change (((tensorLeftShiftHom Y 1 T.obj₁ ≫ (shiftF D 1).map (swapHom Y T.obj₁)).c l).f n) =
          (((swapHom Y ((shiftF D 1).obj T.obj₁) ≫ tensorRightShiftHom Y 1 T.obj₁).c l).f n)
        refine tBasis_ext fun i j hN p b a => ?_
        rw [comp_c, comp_c, GrVec.comp_f, GrVec.comp_f, LinearMap.comp_apply, LinearMap.comp_apply,
          tensorLeftShiftHom_tBasis, swapHom_tBasis, tensorRightShiftHom_tBasis]
        change ((swapHom Y T.obj₁).c l).f (n + 1) (tBasis hN p b _) = _
        rw [swapHom_tBasis]
        exact tBasis_eq (by omega) (by simp) (by simp)
    let eTri : (MonoidalCategory.tensorLeft Y).mapTriangle.obj T ≅
        (MonoidalCategory.tensorRight Y).mapTriangle.obj T :=
      Triangle.isoMk _ _ (swapIso Y T.obj₁) (swapIso Y T.obj₂) (swapIso Y T.obj₃)
        (hnat T.mor₁) (hnat T.mor₂)
        (by
          change ((Y ◁ T.mor₃) ≫ ((MonoidalCategory.tensorLeft Y).commShiftIso 1).hom.app T.obj₁) ≫
              (swapIso Y T.obj₁).hom⟦(1 : ℤ)⟧' =
            (swapIso Y T.obj₃).hom ≫
              ((T.mor₃ ▷ Y) ≫ ((MonoidalCategory.tensorRight Y).commShiftIso 1).hom.app T.obj₁)
          rw [Category.assoc, hshift, ← Category.assoc, hnat T.mor₃, Category.assoc])
    exact Pretriangulated.isomorphic_distinguished _ hL _ eTri.symm

/-! ### Golden Ratio Isomorphism in `FusionCat fusionVer5` -/

/-- The Fibonacci simple object (component `1`, degree `0`, dim `1`) in `FusionCat fusionVer5`. -/
def fibObj : FusionCat fusionVer5 :=
  ⟨fun i => match i.1 with
    | 0 => GrVec.zeroObj
    | _ => ⟨Finsupp.single 0 1⟩⟩

/-- Dimension equality `((fibObj ⊗ fibObj).c l).dim n = ((biprodBicone 𝟙 fibObj).pt.c l).dim n`. -/
private lemma fibObj_tensor_dim (l : Fin 2) (n : ℤ) :
    ((fibObj ⊗ fibObj).c l).dim n =
      ((biprodBicone (𝟙_ (FusionCat fusionVer5)) fibObj).pt.c l).dim n := by
  change Fintype.card (TIdx fusionVer5 fibObj fibObj n l) =
    ((tensorUnit fusionVer5).c l).dim n + (fibObj.c l).dim n
  have hRHS : ((tensorUnit fusionVer5).c l).dim n + (fibObj.c l).dim n =
      if n = 0 then 1 else 0 := by
    fin_cases l
    · dsimp only [tensorUnit, fibObj, GrVec.zeroObj, fusionVer5]
      by_cases hn : n = 0 <;> simp [hn]
    · dsimp only [tensorUnit, fibObj, GrVec.zeroObj, fusionVer5]
      by_cases hn : n = 0 <;> simp [hn]
  rw [hRHS]
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte]
    have hN : fusionVer5.N 1 1 l = true := by fin_cases l <;> rfl
    have hsupp : (0 : ℤ) ∈ (fibObj.c 1).dim.support := by simp [fibObj]
    have hdim1 : (fibObj.c 1).dim 0 = 1 := by simp [fibObj]
    let a0 : Fin ((fibObj.c 1).dim 0) := ⟨0, by rw [hdim1]; exact Nat.zero_lt_one⟩
    have huniq : ∀ idx : TIdx fusionVer5 fibObj fibObj 0 l,
        idx = ⟨1, 1, ⟨hN⟩, ⟨0, hsupp⟩, (a0, a0)⟩ := by
      rintro ⟨i, j, ⟨hij⟩, ⟨p, hp⟩, ⟨a, b⟩⟩
      dsimp only at a b
      have hi : i = 1 := by
        fin_cases i
        · have := Fin.pos a; simp [fibObj, GrVec.zeroObj] at this
        · rfl
      subst hi
      have hj : j = 1 := by
        fin_cases j
        · have := Fin.pos b; simp [fibObj, GrVec.zeroObj] at this
        · rfl
      subst hj
      have hp0 : p = 0 := by
        have := Fin.pos a; dsimp only [fibObj] at this
        by_contra hne; simp [hne] at this
      subst hp0
      have ha : a = a0 := by
        apply Fin.ext
        have hlt : a.1 < 1 := by simpa [hdim1] using a.2
        dsimp only [a0]; omega
      have hb : b = a0 := by
        apply Fin.ext
        have hlt : b.1 < 1 := by simpa [hdim1] using b.2
        dsimp only [a0]; omega
      subst ha; subst hb; rfl
    exact Fintype.card_eq_one_iff.mpr ⟨⟨1, 1, ⟨hN⟩, ⟨0, hsupp⟩, (a0, a0)⟩, huniq⟩
  · simp only [hn, ↓reduceIte]
    refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨i, j, _, ⟨p, _⟩, ⟨a, b⟩⟩ => ?_⟩
    dsimp only at a b
    have hi : i = 1 := by
      fin_cases i
      · have := Fin.pos a; simp [fibObj, GrVec.zeroObj] at this
      · rfl
    subst hi
    have hj : j = 1 := by
      fin_cases j
      · have := Fin.pos b; simp [fibObj, GrVec.zeroObj] at this
      · rfl
    subst hj
    have hp0 : p = 0 := by
      have := Fin.pos a; dsimp only [fibObj] at this
      by_contra hne; simp [hne] at this
    subst hp0
    have hnp0 : n = 0 := by
      have := Fin.pos b; dsimp only [fibObj] at this
      rw [sub_zero] at this
      by_contra hne; simp [hne] at this
    exact hn hnp0

/-- Golden-ratio isomorphism `fibObj ⊗ fibObj ≅ 𝟙 ⊞ fibObj` in `FusionCat fusionVer5`. -/
def fibGoldenIso : fibObj ⊗ fibObj ≅ (𝟙_ (FusionCat fusionVer5)) ⊞ fibObj :=
  let b := biprodBicone (𝟙_ (FusionCat fusionVer5)) fibObj
  let isoPt : fibObj ⊗ fibObj ≅ b.pt :=
    { hom := ⟨fun l => ⟨fun n => GrVec.castV (fibObj_tensor_dim l n)⟩⟩
      inv := ⟨fun l => ⟨fun n => GrVec.castV (fibObj_tensor_dim l n).symm⟩⟩
      hom_inv_id := Hom.ext fun _ => GrVec.Hom.ext fun _ => rfl
      inv_hom_id := Hom.ext fun _ => GrVec.Hom.ext fun _ => rfl }
  let isoBip : b.pt ≅ (𝟙_ (FusionCat fusionVer5)) ⊞ fibObj :=
    { hom := biprod.lift b.fst b.snd
      inv := biprod.desc b.inl b.inr
      hom_inv_id := by rw [biprod.lift_desc]; exact biprodBicone_total _ _
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp [b.inl_fst, b.inl_snd, b.inr_fst, b.inr_snd] }
  isoPt ≪≫ isoBip

/-! ### The Two Tensor Triangulated Functors `projEmbed 0` and `projEmbed 1` -/

/-- Embed a `GrVec` into component `0` of `FusionCat fusionVer5`. -/
def embed0 (A : GrVec) : FusionCat fusionVer5 :=
  ⟨fun i => match i.1 with
    | 0 => A
    | _ => GrVec.zeroObj⟩

/-- Embed a `GrVec` morphism into component `0` of `FusionCat fusionVer5`. -/
def embed0Map {A B : GrVec} (g : A ⟶ B) : embed0 A ⟶ embed0 B :=
  ⟨fun i => match i with
    | ⟨0, _⟩ => g
    | ⟨1, _⟩ => 0⟩

/-- Tensor triangulated functor projecting component `k₀ : Fin 2` of `FusionCat fusionF5Prod`
into component `0` of `FusionCat fusionVer5`. -/
def projEmbed (k₀ : Fin 2) : FusionCat fusionF5Prod ⥤ FusionCat fusionVer5 where
  obj X := embed0 (X.c k₀)
  map g := embed0Map (g.c k₀)
  map_id X := Hom.ext fun i => by
    fin_cases i
    · rfl
    · exact GrVec.isZero_zeroObj.eq_of_src _ _
  map_comp f g := Hom.ext fun i => by
    fin_cases i
    · rfl
    · exact GrVec.isZero_zeroObj.eq_of_src _ _

instance instProjEmbedAdditive (k₀ : Fin 2) : (projEmbed k₀).Additive where
  map_add := fun {_ _} _ _ => Hom.ext fun i => by
    fin_cases i
    · rfl
    · exact GrVec.isZero_zeroObj.eq_of_src _ _

private lemma isZero_shift_zeroObj (k : ℤ) : IsZero ((GrVec.shiftF k).obj GrVec.zeroObj) := by
  refine ⟨fun Y => ⟨⟨⟨0⟩, fun g => GrVec.Hom.ext fun n => LinearMap.ext fun v => ?_⟩⟩,
    fun Y => ⟨⟨⟨0⟩, fun g => GrVec.Hom.ext fun n => LinearMap.ext fun _ => funext fun i =>
      Fin.elim0 i⟩⟩⟩
  have hv : v = 0 := funext fun i => Fin.elim0 i
  rw [hv, map_zero, map_zero]

/-- Shift commutation iso for `projEmbed k₀`. -/
def projEmbedShiftIso (k₀ : Fin 2) (k : ℤ) (X : FusionCat fusionF5Prod) :
    ((shiftFunctor (FusionCat fusionF5Prod) k ⋙ projEmbed k₀).obj X) ≅
      ((projEmbed k₀ ⋙ shiftFunctor (FusionCat fusionVer5) k).obj X) where
  hom := ⟨fun i => match i with
    | ⟨0, _⟩ => 𝟙 _
    | ⟨1, _⟩ => 0⟩
  inv := ⟨fun i => match i with
    | ⟨0, _⟩ => 𝟙 _
    | ⟨1, _⟩ => 0⟩
  hom_inv_id := Hom.ext fun i => by
    fin_cases i
    · exact Category.id_comp _
    · exact GrVec.isZero_zeroObj.eq_of_src _ _
  inv_hom_id := Hom.ext fun i => by
    fin_cases i
    · exact Category.id_comp _
    · exact (isZero_shift_zeroObj k).eq_of_src _ _

instance instProjEmbedCommShift (k₀ : Fin 2) : (projEmbed k₀).CommShift ℤ where
  commShiftIso k := NatIso.ofComponents (projEmbedShiftIso k₀ k) fun {X Y} g =>
    Hom.ext fun i => by
      fin_cases i
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · exact GrVec.isZero_zeroObj.eq_of_src _ _
  commShiftIso_zero := by
    apply Iso.ext; ext X : 2; apply Hom.ext; intro i
    fin_cases i
    · change 𝟙 _ = (GrVec.shiftZeroIso (X.c k₀)).hom ≫ (GrVec.shiftZeroIso (X.c k₀)).inv
      exact ((GrVec.shiftZeroIso (X.c k₀)).hom_inv_id).symm
    · exact GrVec.isZero_zeroObj.eq_of_src _ _
  commShiftIso_add a b := by
    apply Iso.ext; ext X : 2; apply Hom.ext; intro i
    fin_cases i
    · change 𝟙 _ = (GrVec.shiftAddIso (X.c k₀) a b).hom ≫ 𝟙 _ ≫
        (GrVec.shiftF b).map (𝟙 _) ≫ (GrVec.shiftAddIso (X.c k₀) a b).inv
      simp [(GrVec.shiftAddIso (X.c k₀) a b).hom_inv_id]
    · exact GrVec.isZero_zeroObj.eq_of_src _ _

instance instProjEmbedTriangulated (k₀ : Fin 2) : (projEmbed k₀).IsTriangulated where
  map_distinguished T hT l := by
    fin_cases l
    · change projTri 0 ((projEmbed k₀).mapTriangle.obj T) ∈ distTriang GrVec
      let eTri : projTri k₀ T ≅ projTri 0 ((projEmbed k₀).mapTriangle.obj T) :=
        Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by change T.mor₁.c k₀ ≫ 𝟙 _ = 𝟙 _ ≫ T.mor₁.c k₀; simp)
          (by change T.mor₂.c k₀ ≫ 𝟙 _ = 𝟙 _ ≫ T.mor₂.c k₀; simp)
          (by exact GrVec.Hom.ext fun _ => LinearMap.ext fun _ => rfl)
      exact Pretriangulated.isomorphic_distinguished _ (hT k₀) _ eTri
    · dsimp only
      intro n
      have hs1 : Subsingleton (GrVec.zeroObj.V n) := ⟨fun u v => funext fun i => Fin.elim0 i⟩
      have hs2 : Subsingleton (GrVec.zeroObj.V (n + 1)) := ⟨fun u v => funext fun i => Fin.elim0 i⟩
      refine ⟨?_, ?_, ?_⟩
      · ext x; have hx : x = 0 := hs1.elim x 0; subst hx
        simp only [LinearMap.mem_range, LinearMap.mem_ker, map_zero, iff_true]
        exact ⟨0, map_zero _⟩
      · ext x; have hx : x = 0 := hs1.elim x 0; subst hx
        simp only [LinearMap.mem_range, LinearMap.mem_ker, map_zero, iff_true]
        exact ⟨0, map_zero _⟩
      · ext x; have hx : x = 0 := hs2.elim x 0; subst hx
        simp only [LinearMap.mem_range, LinearMap.mem_ker, map_zero, iff_true]
        exact ⟨0, map_zero _⟩

private lemma embed0_tensor_zero_c1 {k₀ : Fin 2} (X Y : FusionCat fusionF5Prod) (n : ℤ) :
    ((embed0 (X.c k₀) ⊗ embed0 (Y.c k₀)).c 1).dim n = 0 := by
  change Fintype.card (TIdx fusionVer5 (embed0 (X.c k₀)) (embed0 (Y.c k₀)) n 1) = 0
  refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨i, j, ⟨hN⟩, _, ⟨a, b⟩⟩ => ?_⟩
  have hi : i = 0 := by
    fin_cases i
    · rfl
    · have := Fin.pos a; simp [embed0, GrVec.zeroObj] at this
  have hj : j = 0 := by
    fin_cases j
    · rfl
    · have := Fin.pos b; simp [embed0, GrVec.zeroObj] at this
  subst hi; subst hj
  exact Bool.false_ne_true hN

private lemma isZero_embed0_tensor_c1 {k₀ : Fin 2} (X Y : FusionCat fusionF5Prod) :
    IsZero ((embed0 (X.c k₀) ⊗ embed0 (Y.c k₀)).c 1) := by
  refine ⟨fun Z => ⟨⟨⟨0⟩, fun g => GrVec.Hom.ext fun n => LinearMap.ext fun v => ?_⟩⟩,
    fun Z => ⟨⟨⟨0⟩, fun g => GrVec.Hom.ext fun n => LinearMap.ext fun _ => funext fun i => by
      have := Fin.pos i; rw [embed0_tensor_zero_c1] at this; exact (Nat.not_lt_zero _ this).elim⟩⟩⟩
  have hv : v = 0 := funext fun i => by
    have := Fin.pos i; rw [embed0_tensor_zero_c1] at this; exact (Nat.not_lt_zero _ this).elim
  rw [hv, map_zero, map_zero]

private lemma fusionF5Prod_N_self (k₀ : Fin 2) : fusionF5Prod.N k₀ k₀ k₀ = true := by
  fin_cases k₀ <;> rfl

/-- Tensorator `(projEmbed k₀).obj X ⊗ (projEmbed k₀).obj Y ⟶ (projEmbed k₀).obj (X ⊗ Y)`. -/
def projEmbedMuHom (k₀ : Fin 2) (X Y : FusionCat fusionF5Prod) :
    tensorObj fusionVer5 (embed0 (X.c k₀)) (embed0 (Y.c k₀)) ⟶
      embed0 ((tensorObj fusionF5Prod X Y).c k₀) :=
  ⟨fun l => match l with
    | ⟨0, _⟩ => ⟨fun n => tLift fun i j _ p a b =>
        if hi : i = 0 then
          if hj : j = 0 then
            tBasis (fusionF5Prod_N_self k₀) p
              (Fin.cast (by subst hi; rfl) a)
              (Fin.cast (by subst hj; rfl) b)
          else 0
        else 0⟩
    | ⟨1, _⟩ => 0⟩

/-- Inverse tensorator for `projEmbed k₀`. -/
def projEmbedMuInv (k₀ : Fin 2) (X Y : FusionCat fusionF5Prod) :
    embed0 ((tensorObj fusionF5Prod X Y).c k₀) ⟶
      tensorObj fusionVer5 (embed0 (X.c k₀)) (embed0 (Y.c k₀)) :=
  ⟨fun l => match l with
    | ⟨0, _⟩ => ⟨fun n => tLift fun i j _ p a b =>
        if hi : i = k₀ then
          if hj : j = k₀ then
            tBasis (rfl : fusionVer5.N 0 0 0 = true) p
              (Fin.cast (by subst hi; rfl) a)
              (Fin.cast (by subst hj; rfl) b)
          else 0
        else 0⟩
    | ⟨1, _⟩ => 0⟩

private lemma fusionVer5_N_000 : fusionVer5.N 0 0 0 = true := rfl

private lemma embed0_c0_dim (V : GrVec) (n : ℤ) : ((embed0 V).c 0).dim n = V.dim n := rfl

@[simp] lemma projEmbedMuHom_tBasis (k₀ : Fin 2) (X Y : FusionCat fusionF5Prod)
    {n : ℤ} (hN : fusionVer5.N 0 0 0 = true) (p : ℤ)
    (a : Fin (((embed0 (X.c k₀)).c 0).dim p))
    (b : Fin (((embed0 (Y.c k₀)).c 0).dim (n - p))) :
    ((projEmbedMuHom k₀ X Y).c 0).f n (tBasis (X := embed0 (X.c k₀)) (Y := embed0 (Y.c k₀))
        hN p a b) =
      tBasis (X := X) (Y := Y) (fusionF5Prod_N_self k₀) p
        (Fin.cast (embed0_c0_dim (X.c k₀) p) a)
        (Fin.cast (embed0_c0_dim (Y.c k₀) (n - p)) b) := by
  change (tLift _) (tBasis hN p a b) = _
  rw [tLift_tBasis]
  simp only [↓reduceDIte]
  rfl

@[simp] lemma projEmbedMuInv_tBasis (k₀ : Fin 2) (X Y : FusionCat fusionF5Prod)
    {n : ℤ} (hN : fusionF5Prod.N k₀ k₀ k₀ = true) (p : ℤ)
    (a : Fin ((X.c k₀).dim p)) (b : Fin ((Y.c k₀).dim (n - p))) :
    ((projEmbedMuInv k₀ X Y).c 0).f n (tBasis (X := X) (Y := Y) hN p a b) =
      tBasis (X := embed0 (X.c k₀)) (Y := embed0 (Y.c k₀))
        fusionVer5_N_000 p
        (Fin.cast (embed0_c0_dim (X.c k₀) p).symm a)
        (Fin.cast (embed0_c0_dim (Y.c k₀) (n - p)).symm b) := by
  change (tLift _) (tBasis hN p a b) = _
  rw [tLift_tBasis]
  simp only [↓reduceDIte]

private lemma projEmbedMuHom_tPure (k₀ : Fin 2) (X Y : FusionCat fusionF5Prod) {n : ℤ}
    (hN : fusionVer5.N 0 0 0 = true) {p q : ℤ} (hpq : p + q = n)
    (x : ((embed0 (X.c k₀)).c 0).V p) (y : ((embed0 (Y.c k₀)).c 0).V q) :
    ((projEmbedMuHom k₀ X Y).c 0).f n
      (tPure (X := embed0 (X.c k₀)) (Y := embed0 (Y.c k₀)) hN hpq x y) =
    tPure (X := X) (Y := Y) (fusionF5Prod_N_self k₀) hpq
      (GrVec.castV (embed0_c0_dim (X.c k₀) p) x)
      (GrVec.castV (embed0_c0_dim (Y.c k₀) q) y) := by
  have hq : q = n - p := by omega
  subst hq
  unfold tPure
  simp only [Fin.cast_eq_self]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [map_smul, projEmbedMuHom_tBasis]
  rfl

private lemma projEmbed_mu_nat_left (k₀ : Fin 2) {X Y : FusionCat fusionF5Prod} (f : X ⟶ Y)
    (X' : FusionCat fusionF5Prod) :
    ((projEmbed k₀).map f ▷ (projEmbed k₀).obj X') ≫ projEmbedMuHom k₀ Y X' =
      projEmbedMuHom k₀ X X' ≫ (projEmbed k₀).map (f ▷ X') :=
  Hom.ext fun l => by
    fin_cases l
    · refine GrVec.Hom.ext fun n => by
        change (((tensorHom (embed0Map (f.c k₀)) (𝟙 (embed0 (X'.c k₀))) ≫
            projEmbedMuHom k₀ Y X').c 0).f n) =
          (((projEmbedMuHom k₀ X X' ≫ embed0Map ((tensorHom f (𝟙 X')).c k₀)).c 0).f n)
        refine tBasis_ext fun i j hN p a b => ?_
        have hi : i = 0 := by
          fin_cases i
          · rfl
          · have := Fin.pos a; simp [embed0, GrVec.zeroObj] at this
        have hj : j = 0 := by
          fin_cases j
          · rfl
          · have := Fin.pos b; simp [embed0, GrVec.zeroObj] at this
        subst hi; subst hj
        rw [comp_c, comp_c, GrVec.comp_f, GrVec.comp_f, LinearMap.comp_apply, LinearMap.comp_apply,
          tensorHom_tBasis, projEmbedMuHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply,
          projEmbedMuHom_tPure]
        change tPure _ _ _ _ = ((tensorHom f (𝟙 X')).c k₀).f n (tBasis _ p _ _)
        rw [tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
        rfl
    · dsimp only [projEmbed, embed0]
      exact GrVec.isZero_zeroObj.eq_of_tgt _ _

private lemma projEmbed_mu_nat_right (k₀ : Fin 2) (X' : FusionCat fusionF5Prod)
    {X Y : FusionCat fusionF5Prod} (f : X ⟶ Y) :
    ((projEmbed k₀).obj X' ◁ (projEmbed k₀).map f) ≫ projEmbedMuHom k₀ X' Y =
      projEmbedMuHom k₀ X' X ≫ (projEmbed k₀).map (X' ◁ f) :=
  Hom.ext fun l => by
    fin_cases l
    · refine GrVec.Hom.ext fun n => by
        change (((tensorHom (𝟙 (embed0 (X'.c k₀))) (embed0Map (f.c k₀)) ≫
            projEmbedMuHom k₀ X' Y).c 0).f n) =
          (((projEmbedMuHom k₀ X' X ≫ embed0Map ((tensorHom (𝟙 X') f).c k₀)).c 0).f n)
        refine tBasis_ext fun i j hN p a b => ?_
        have hi : i = 0 := by
          fin_cases i
          · rfl
          · have := Fin.pos a; simp [embed0, GrVec.zeroObj] at this
        have hj : j = 0 := by
          fin_cases j
          · rfl
          · have := Fin.pos b; simp [embed0, GrVec.zeroObj] at this
        subst hi; subst hj
        rw [comp_c, comp_c, GrVec.comp_f, GrVec.comp_f, LinearMap.comp_apply, LinearMap.comp_apply,
          tensorHom_tBasis, projEmbedMuHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply,
          projEmbedMuHom_tPure]
        change tPure _ _ _ _ = ((tensorHom (𝟙 X') f).c k₀).f n (tBasis _ p _ _)
        rw [tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
        rfl
    · dsimp only [projEmbed, embed0]
      exact GrVec.isZero_zeroObj.eq_of_tgt _ _

private lemma projEmbed_associativity (k₀ : Fin 2) (X Y Z : FusionCat fusionF5Prod) :
    (projEmbedMuHom k₀ X Y ▷ (projEmbed k₀).obj Z) ≫ projEmbedMuHom k₀ (X ⊗ Y) Z ≫
        (projEmbed k₀).map (α_ X Y Z).hom =
      (α_ ((projEmbed k₀).obj X) ((projEmbed k₀).obj Y) ((projEmbed k₀).obj Z)).hom ≫
        ((projEmbed k₀).obj X ◁ projEmbedMuHom k₀ Y Z) ≫ projEmbedMuHom k₀ X (Y ⊗ Z) :=
  Hom.ext fun l => by
    fin_cases l
    · refine GrVec.Hom.ext fun n => by
        change (((tensorHom (projEmbedMuHom k₀ X Y) (𝟙 (embed0 (Z.c k₀))) ≫
            projEmbedMuHom k₀ (X ⊗ Y) Z ≫ embed0Map ((associator X Y Z).hom.c k₀)).c 0).f n) =
          ((((associator (embed0 (X.c k₀)) (embed0 (Y.c k₀)) (embed0 (Z.c k₀))).hom ≫
            tensorHom (𝟙 (embed0 (X.c k₀))) (projEmbedMuHom k₀ Y Z) ≫
            projEmbedMuHom k₀ X (Y ⊗ Z)).c 0).f n)
        refine tBasis_ext fun m k h_mkl p_xy ab c => ?_
        have hm : m = 0 := by
          fin_cases m
          · rfl
          · have hpos := Fin.pos ab
            change 0 < ((embed0 (X.c k₀) ⊗ embed0 (Y.c k₀)).c 1).dim p_xy at hpos
            rw [embed0_tensor_zero_c1] at hpos
            exact (Nat.not_lt_zero _ hpos).elim
        have hk : k = 0 := by
          fin_cases k
          · rfl
          · have := Fin.pos c; simp [embed0, GrVec.zeroObj] at this
        subst hm; subst hk
        set idx := (tEquiv fusionVer5 (embed0 (X.c k₀)) (embed0 (Y.c k₀)) p_xy 0).symm ab with hidx
        rcases idx with ⟨i, j, ⟨h_ijm⟩, ⟨p_x, hp_x⟩, ⟨a, b⟩⟩
        dsimp only at a b
        have hi : i = 0 := by
          fin_cases i
          · rfl
          · have := Fin.pos a; simp [embed0, GrVec.zeroObj] at this
        have hj : j = 0 := by
          fin_cases j
          · rfl
          · have := Fin.pos b; simp [embed0, GrVec.zeroObj] at this
        subst hi; subst hj
        have hab : ab = tIdxFin h_ijm p_x a b :=
          (Equiv.symm_apply_eq (tEquiv fusionVer5 (embed0 (X.c k₀)) (embed0 (Y.c k₀)) p_xy 0)).mp
            hidx.symm
        rw [hab]
        let a₀ : Fin ((X.c k₀).dim p_x) := Fin.cast (embed0_c0_dim (X.c k₀) p_x) a
        let b₀ : Fin ((Y.c k₀).dim (p_xy - p_x)) := Fin.cast (embed0_c0_dim (Y.c k₀) (p_xy - p_x)) b
        let c₀ : Fin ((Z.c k₀).dim (n - p_xy)) := Fin.cast (embed0_c0_dim (Z.c k₀) (n - p_xy)) c
        change ((associator X Y Z).hom.c k₀).f n
            (((projEmbedMuHom k₀ (X ⊗ Y) Z).c 0).f n
              (((tensorHom (projEmbedMuHom k₀ X Y) (𝟙 (embed0 (Z.c k₀)))).c 0).f n
                (tBasis h_mkl p_xy (tIdxFin h_ijm p_x a b) c))) =
          ((projEmbedMuHom k₀ X (Y ⊗ Z)).c 0).f n
            (((tensorHom (𝟙 (embed0 (X.c k₀))) (projEmbedMuHom k₀ Y Z)).c 0).f n
              (((associator (embed0 (X.c k₀)) (embed0 (Y.c k₀)) (embed0 (Z.c k₀))).hom.c 0).f n
                (tBasis h_mkl p_xy (tIdxFin h_ijm p_x a b) c)))
        rw [tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
        change ((associator X Y Z).hom.c k₀).f n
            (((projEmbedMuHom k₀ (X ⊗ Y) Z).c 0).f n
              (tPure h_mkl (add_sub_cancel p_xy n)
                (((projEmbedMuHom k₀ X Y).c 0).f p_xy (tBasis h_ijm p_x a b))
                (Pi.single c 1))) = _
        rw [projEmbedMuHom_tBasis]
        change ((associator X Y Z).hom.c k₀).f n
            (((projEmbedMuHom k₀ (X ⊗ Y) Z).c 0).f n
              (tPure h_mkl (add_sub_cancel p_xy n)
                (Pi.single (Fin.cast (embed0_c0_dim ((X ⊗ Y).c k₀) p_xy).symm
                  (tIdxFin (fusionF5Prod_N_self k₀) p_x a₀ b₀)) 1) (Pi.single c 1))) = _
        rw [tPure_single_sub, projEmbedMuHom_tBasis]
        simp only [Fin.cast_cast, Fin.cast_eq_self]
        rw [associator_hom_tBasis]
        have hLHS : (∑ n' : Fin 2,
            if h : fusionF5Prod.N k₀ k₀ n' = true ∧ fusionF5Prod.N k₀ n' k₀ = true then
              fusionF5Prod.F k₀ k₀ k₀ k₀ k₀ n' •
                tBasis h.2 p_x a₀
                  (tIdxFin h.1 (p_xy - p_x) b₀
                    (Fin.cast (congrArg (Z.c k₀).dim
                      (show n - p_xy = n - p_x - (p_xy - p_x) by omega))
                      c₀))
            else 0) =
            tBasis (fusionF5Prod_N_self k₀) p_x a₀
              (tIdxFin (fusionF5Prod_N_self k₀) (p_xy - p_x) b₀
                (Fin.cast (congrArg (Z.c k₀).dim (show n - p_xy = n - p_x - (p_xy - p_x) by omega))
                  c₀)) := by
          have ht : ∀ n' : Fin 2,
              (if h : fusionF5Prod.N k₀ k₀ n' = true ∧ fusionF5Prod.N k₀ n' k₀ = true then
                fusionF5Prod.F k₀ k₀ k₀ k₀ k₀ n' •
                  tBasis h.2 p_x a₀
                    (tIdxFin h.1 (p_xy - p_x) b₀
                      (Fin.cast (congrArg (Z.c k₀).dim
                        (show n - p_xy = n - p_x - (p_xy - p_x) by omega)) c₀))
              else 0) =
              if n' = k₀ then
                tBasis (fusionF5Prod_N_self k₀) p_x a₀
                  (tIdxFin (fusionF5Prod_N_self k₀) (p_xy - p_x) b₀
                    (Fin.cast (congrArg (Z.c k₀).dim
                      (show n - p_xy = n - p_x - (p_xy - p_x) by omega)) c₀))
              else 0 := by
            intro n'
            have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
            rcases hfin2 k₀ with rfl | rfl <;> rcases hfin2 n' with rfl | rfl
            · simp [fusionF5Prod]; exact one_smul _ _
            · simp [fusionF5Prod]; rfl
            · simp [fusionF5Prod]; rfl
            · simp [fusionF5Prod]; exact one_smul _ _
          simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [hLHS, associator_hom_tBasis, map_sum, map_sum]
        have hRHS : ∀ n' : Fin 2,
            (((projEmbedMuHom k₀ X (Y ⊗ Z)).c 0).f n
              (((tensorHom (𝟙 (embed0 (X.c k₀))) (projEmbedMuHom k₀ Y Z)).c 0).f n
                (if h : fusionVer5.N 0 0 n' = true ∧ fusionVer5.N 0 n' 0 = true then
                  fusionVer5.F 0 0 0 0 0 n' •
                    tBasis h.2 p_x a
                      (tIdxFin h.1 (p_xy - p_x) b
                        (Fin.cast (congrArg ((embed0 (Z.c k₀)).c 0).dim
                          (show n - p_xy = n - p_x - (p_xy - p_x) by omega)) c))
                else 0)) : ((tensorObj fusionF5Prod X (Y ⊗ Z)).c k₀).V n) =
            if n' = 0 then
              tBasis (fusionF5Prod_N_self k₀) p_x a₀
                (tIdxFin (fusionF5Prod_N_self k₀) (p_xy - p_x) b₀
                  (Fin.cast (congrArg (Z.c k₀).dim
                    (show n - p_xy = n - p_x - (p_xy - p_x) by omega)) c₀))
            else 0 := by
          intro n'
          have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
          rcases hfin2 n' with rfl | rfl
          · have hF0 : fusionVer5.F 0 0 0 0 0 0 = 1 := rfl
            have h0 : fusionVer5.N 0 0 0 = true ∧ fusionVer5.N 0 0 0 = true :=
              ⟨fusionVer5_N_000, fusionVer5_N_000⟩
            simp only [hF0, one_smul, h0, and_self, ↓reduceDIte, ↓reduceIte, tensorHom_tBasis,
              id_c, GrVec.id_f, LinearMap.id_apply]
            change ((projEmbedMuHom k₀ X (Y ⊗ Z)).c 0).f n
              (tPure fusionVer5_N_000 (add_sub_cancel p_x n) (Pi.single a 1)
                (((projEmbedMuHom k₀ Y Z).c 0).f (n - p_x)
                  (tBasis fusionVer5_N_000 (p_xy - p_x) b _))) = _
            rw [projEmbedMuHom_tBasis]
            change ((projEmbedMuHom k₀ X (Y ⊗ Z)).c 0).f n
              (tPure fusionVer5_N_000 (add_sub_cancel p_x n) (Pi.single a 1)
                (Pi.single (Fin.cast (embed0_c0_dim ((Y ⊗ Z).c k₀) (n - p_x)).symm
                  (tIdxFin (fusionF5Prod_N_self k₀) (p_xy - p_x) b₀ _)) 1)) = _
            rw [tPure_single_sub, projEmbedMuHom_tBasis]
            exact tBasis_eq rfl (by simp [a₀])
              (by simp only [Fin.val_cast]; exact tIdxFin_eq rfl rfl (by simp [b₀]) (by simp [c₀]))
          · have h1 : ¬ (fusionVer5.N 0 0 1 = true ∧ fusionVer5.N 0 1 0 = true) := by decide
            simp [h1]; rfl
        have hsum :
            (∑ n' : Fin 2,
              if n' = 0 then
                tBasis (fusionF5Prod_N_self k₀) p_x a₀
                  (tIdxFin (fusionF5Prod_N_self k₀) (p_xy - p_x) b₀
                    (Fin.cast (congrArg (Z.c k₀).dim
                      (show n - p_xy = n - p_x - (p_xy - p_x) by omega)) c₀))
              else 0) =
            tBasis (fusionF5Prod_N_self k₀) p_x a₀
              (tIdxFin (fusionF5Prod_N_self k₀) (p_xy - p_x) b₀
                (Fin.cast (congrArg (Z.c k₀).dim
                  (show n - p_xy = n - p_x - (p_xy - p_x) by omega)) c₀)) := by
          rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
        refine hsum.symm.trans ?_
        exact Finset.sum_congr rfl fun n' _ => (hRHS n').symm
    · dsimp only [projEmbed, embed0]
      exact GrVec.isZero_zeroObj.eq_of_tgt _ _

private def projEmbedEpsIso (k₀ : Fin 2) :
    tensorUnit fusionVer5 ≅ embed0 ((tensorUnit fusionF5Prod).c k₀) where
  hom := ⟨fun i => match i with
    | ⟨0, _⟩ => ⟨fun _ => GrVec.castV (by
        dsimp only [tensorUnit, projEmbed, embed0, fusionVer5, fusionF5Prod]; rfl)⟩
    | ⟨1, _⟩ => 0⟩
  inv := ⟨fun i => match i with
    | ⟨0, _⟩ => ⟨fun _ => GrVec.castV (by
        dsimp only [tensorUnit, projEmbed, embed0, fusionVer5, fusionF5Prod]; rfl)⟩
    | ⟨1, _⟩ => 0⟩
  hom_inv_id := Hom.ext fun i => by
    fin_cases i
    · exact GrVec.Hom.ext fun _ => rfl
    · dsimp only [tensorUnit, fusionVer5, projEmbed, embed0]
      exact GrVec.isZero_zeroObj.eq_of_src _ _
  inv_hom_id := Hom.ext fun i => by
    fin_cases i
    · exact GrVec.Hom.ext fun _ => rfl
    · dsimp only [tensorUnit, fusionVer5, projEmbed, embed0]
      exact GrVec.isZero_zeroObj.eq_of_src _ _

private lemma projEmbed_left_unitality (k₀ : Fin 2) (X : FusionCat fusionF5Prod) :
    (λ_ ((projEmbed k₀).obj X)).hom =
      ((projEmbedEpsIso k₀).hom ▷ (projEmbed k₀).obj X) ≫
        projEmbedMuHom k₀ (𝟙_ (FusionCat fusionF5Prod)) X ≫ (projEmbed k₀).map (λ_ X).hom :=
  Hom.ext fun l => by
    fin_cases l
    · refine GrVec.Hom.ext fun n => by
        change ((leftUnitor (embed0 (X.c k₀))).hom.c 0).f n =
          (((tensorHom (projEmbedEpsIso k₀).hom (𝟙 (embed0 (X.c k₀))) ≫
            projEmbedMuHom k₀ (tensorUnit fusionF5Prod) X ≫
            embed0Map ((leftUnitor X).hom.c k₀)).c 0).f n)
        refine tBasis_ext fun i j hN p a b => ?_
        obtain ⟨hU, rfl⟩ := unit_dim_pos a
        have hL := fusionVer5.unitL_eq hU hN
        have hj0 : j = 0 := hL.1
        have hi0 : i = 0 := by rw [hL.2, hj0]; rfl
        subst hi0; subst hj0
        rw [comp_c, comp_c, GrVec.comp_f, GrVec.comp_f, LinearMap.comp_apply, LinearMap.comp_apply,
          leftUnitor_hom_tBasis, tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
        have heps : ((tensorUnit fusionVer5).c 0).dim 0 =
            ((embed0 ((tensorUnit fusionF5Prod).c k₀)).c 0).dim 0 := by
          dsimp only [tensorUnit, embed0, fusionVer5, fusionF5Prod]; rfl
        have hEps : ((projEmbedEpsIso k₀).hom.c 0).f 0 (Pi.single a (1 : ZMod 5)) =
            Pi.single (Fin.cast heps a) 1 := by
          funext x
          change (Pi.single (M := fun _ => ZMod 5) a (1 : ZMod 5)) (Fin.cast heps.symm x) = _
          by_cases hx : x = Fin.cast heps a
          · subst hx; simp
          · have hx' : Fin.cast heps.symm x ≠ a := fun h => hx (by rw [← h]; simp)
            rw [Pi.single_eq_of_ne hx', Pi.single_eq_of_ne hx]
        rw [hEps]
        have hmu : GrVec.castV
            (embed0_c0_dim ((tensorObj fusionF5Prod (tensorUnit fusionF5Prod) X).c k₀) n)
            (((projEmbedMuHom k₀ (tensorUnit fusionF5Prod) X).c 0).f n
              (tPure (X := embed0 ((tensorUnit fusionF5Prod).c k₀)) (Y := embed0 (X.c k₀))
                hN (add_sub_cancel 0 n) (Pi.single (Fin.cast heps a) 1) (Pi.single b 1))) =
            tBasis (X := tensorUnit fusionF5Prod) (Y := X) (fusionF5Prod_N_self k₀) 0
              (Fin.cast (embed0_c0_dim ((tensorUnit fusionF5Prod).c k₀) 0) (Fin.cast heps a))
              (Fin.cast (embed0_c0_dim (X.c k₀) (n - 0)) b) := by
          rw [tPure_single_sub, projEmbedMuHom_tBasis]; rfl
        change (Pi.single (Fin.cast (congrArg (X.c k₀).dim (sub_zero n))
            (Fin.cast (embed0_c0_dim (X.c k₀) (n - 0)) b)) 1 : (X.c k₀).V n) =
          ((leftUnitor X).hom.c k₀).f n
            (GrVec.castV
              (embed0_c0_dim ((tensorObj fusionF5Prod (tensorUnit fusionF5Prod) X).c k₀) n)
              (((projEmbedMuHom k₀ (tensorUnit fusionF5Prod) X).c 0).f n
                (tPure hN (add_sub_cancel 0 n) (Pi.single (Fin.cast heps a) 1) (Pi.single b 1))))
        rw [hmu, leftUnitor_hom_tBasis]
    · dsimp only [projEmbed, embed0]
      exact GrVec.isZero_zeroObj.eq_of_tgt _ _

private lemma projEmbed_right_unitality (k₀ : Fin 2) (X : FusionCat fusionF5Prod) :
    (ρ_ ((projEmbed k₀).obj X)).hom =
      ((projEmbed k₀).obj X ◁ (projEmbedEpsIso k₀).hom) ≫
        projEmbedMuHom k₀ X (𝟙_ (FusionCat fusionF5Prod)) ≫ (projEmbed k₀).map (ρ_ X).hom :=
  Hom.ext fun l => by
    fin_cases l
    · refine GrVec.Hom.ext fun n => by
        change ((rightUnitor (embed0 (X.c k₀))).hom.c 0).f n =
          (((tensorHom (𝟙 (embed0 (X.c k₀))) (projEmbedEpsIso k₀).hom ≫
            projEmbedMuHom k₀ X (tensorUnit fusionF5Prod) ≫
            embed0Map ((rightUnitor X).hom.c k₀)).c 0).f n)
        refine tBasis_ext fun i j hN p a b => ?_
        obtain ⟨hU, hnp⟩ := unit_dim_pos b
        have hR := fusionVer5.unitR_eq hU hN
        have hi0 : i = 0 := hR.1
        have hj0 : j = 0 := by rw [hR.2, hi0]; rfl
        subst hi0; subst hj0
        have hp : p = n := by omega
        subst hp
        rw [comp_c, comp_c, GrVec.comp_f, GrVec.comp_f, LinearMap.comp_apply, LinearMap.comp_apply,
          rightUnitor_hom_tBasis, tensorHom_tBasis, id_c, GrVec.id_f, LinearMap.id_apply]
        have heps : ((tensorUnit fusionVer5).c 0).dim (p - p) =
            ((embed0 ((tensorUnit fusionF5Prod).c k₀)).c 0).dim (p - p) := by
          dsimp only [tensorUnit, embed0, fusionVer5, fusionF5Prod]; rfl
        have hEps : ((projEmbedEpsIso k₀).hom.c 0).f (p - p) (Pi.single b (1 : ZMod 5)) =
            Pi.single (Fin.cast heps b) 1 := by
          funext x
          change (Pi.single (M := fun _ => ZMod 5) b (1 : ZMod 5)) (Fin.cast heps.symm x) = _
          by_cases hx : x = Fin.cast heps b
          · subst hx; simp
          · have hx' : Fin.cast heps.symm x ≠ b := fun h => hx (by rw [← h]; simp)
            rw [Pi.single_eq_of_ne hx', Pi.single_eq_of_ne hx]
        rw [hEps]
        have hmu : GrVec.castV
            (embed0_c0_dim ((tensorObj fusionF5Prod X (tensorUnit fusionF5Prod)).c k₀) p)
            (((projEmbedMuHom k₀ X (tensorUnit fusionF5Prod)).c 0).f p
              (tPure (X := embed0 (X.c k₀)) (Y := embed0 ((tensorUnit fusionF5Prod).c k₀))
                hN (add_sub_cancel p p) (Pi.single a 1) (Pi.single (Fin.cast heps b) 1))) =
            tBasis (X := X) (Y := tensorUnit fusionF5Prod) (fusionF5Prod_N_self k₀) p
              (Fin.cast (embed0_c0_dim (X.c k₀) p) a)
              (Fin.cast (embed0_c0_dim ((tensorUnit fusionF5Prod).c k₀) (p - p))
                (Fin.cast heps b)) := by
          rw [tPure_single_sub, projEmbedMuHom_tBasis]; rfl
        change (Pi.single (Fin.cast (embed0_c0_dim (X.c k₀) p) a) 1 : (X.c k₀).V p) =
          ((rightUnitor X).hom.c k₀).f p
            (GrVec.castV
              (embed0_c0_dim ((tensorObj fusionF5Prod X (tensorUnit fusionF5Prod)).c k₀) p)
              (((projEmbedMuHom k₀ X (tensorUnit fusionF5Prod)).c 0).f p
                (tPure hN (add_sub_cancel p p) (Pi.single a 1) (Pi.single (Fin.cast heps b) 1))))
        rw [hmu, rightUnitor_hom_tBasis, Fin.cast_eq_self]
    · dsimp only [projEmbed, embed0]
      exact GrVec.isZero_zeroObj.eq_of_tgt _ _

/-- Core monoidal structure for `projEmbed k₀`. -/
def projEmbedCoreMonoidal (k₀ : Fin 2) : (projEmbed k₀).CoreMonoidal where
  εIso := projEmbedEpsIso k₀
  μIso X Y :=
    { hom := projEmbedMuHom k₀ X Y
      inv := projEmbedMuInv k₀ X Y
      hom_inv_id := Hom.ext fun l => by
        fin_cases l
        · dsimp only [projEmbed]
          refine GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => ?_
          have hi : i = 0 := by
            fin_cases i
            · rfl
            · have := Fin.pos a; simp [embed0, GrVec.zeroObj] at this
          have hj : j = 0 := by
            fin_cases j
            · rfl
            · have := Fin.pos b; simp [embed0, GrVec.zeroObj] at this
          subst hi; subst hj
          change ((projEmbedMuInv k₀ X Y).c 0).f n (((projEmbedMuHom k₀ X Y).c 0).f n
            (tBasis hN p a b)) = tBasis hN p a b
          rw [projEmbedMuHom_tBasis, projEmbedMuInv_tBasis]
          exact tBasis_eq rfl (by simp) (by simp)
        · dsimp only [projEmbed, embed0]
          exact (isZero_embed0_tensor_c1 X Y).eq_of_src _ _
      inv_hom_id := Hom.ext fun l => by
        fin_cases l
        · dsimp only [projEmbed]
          refine GrVec.Hom.ext fun n => tBasis_ext fun i j hN p a b => ?_
          have hij : i = k₀ ∧ j = k₀ := by
            fin_cases k₀ <;> fin_cases i <;> fin_cases j <;> simp [fusionF5Prod] at hN <;> trivial
          rcases hij with ⟨hi, hj⟩
          subst i; subst j
          change ((projEmbedMuHom k₀ X Y).c 0).f n (((projEmbedMuInv k₀ X Y).c 0).f n
            (tBasis hN p a b)) = tBasis hN p a b
          rw [projEmbedMuInv_tBasis, projEmbedMuHom_tBasis]
          exact tBasis_eq rfl (by simp) (by simp)
        · dsimp only [projEmbed, embed0]
          exact GrVec.isZero_zeroObj.eq_of_src _ _ }
  μIso_hom_natural_left f X' := projEmbed_mu_nat_left k₀ f X'
  μIso_hom_natural_right X' f := projEmbed_mu_nat_right k₀ X' f
  associativity X Y Z := projEmbed_associativity k₀ X Y Z
  left_unitality X := projEmbed_left_unitality k₀ X
  right_unitality X := projEmbed_right_unitality k₀ X

instance instProjEmbedMonoidal (k₀ : Fin 2) : (projEmbed k₀).Monoidal :=
  (projEmbedCoreMonoidal k₀).toMonoidal

instance instProjEmbedBraided (k₀ : Fin 2) : (projEmbed k₀).Braided where
  braided X Y := Hom.ext fun l => by
    fin_cases l
    · refine GrVec.Hom.ext fun n => by
        change (((projEmbedMuHom k₀ X Y ≫ embed0Map ((braidHom X Y).c k₀)).c 0).f n) =
          (((braidHom (embed0 (X.c k₀)) (embed0 (Y.c k₀)) ≫ projEmbedMuHom k₀ Y X).c 0).f n)
        refine tBasis_ext fun i j hN p a b => ?_
        have hi : i = 0 := by
          fin_cases i
          · rfl
          · have := Fin.pos a; simp [embed0, GrVec.zeroObj] at this
        have hj : j = 0 := by
          fin_cases j
          · rfl
          · have := Fin.pos b; simp [embed0, GrVec.zeroObj] at this
        subst hi; subst hj
        rw [comp_c, comp_c, GrVec.comp_f, GrVec.comp_f, LinearMap.comp_apply, LinearMap.comp_apply,
          projEmbedMuHom_tBasis, braidHom_tBasis]
        change ((braidHom X Y).c k₀).f n (tBasis _ p _ _) =
          ((projEmbedMuHom k₀ Y X).c 0).f n (_ • tBasis _ _ _ _)
        rw [braidHom_tBasis, map_smul, projEmbedMuHom_tBasis]
        have hR1 : fusionF5Prod.R k₀ k₀ k₀ = 1 := by fin_cases k₀ <;> rfl
        have hR2 : fusionVer5.R 0 0 0 = 1 := rfl
        rw [hR1, hR2]
        exact congrArg (_ • ·) (tBasis_eq rfl (by simp) (by simp))
    · dsimp only [projEmbed, embed0]
      exact GrVec.isZero_zeroObj.eq_of_tgt _ _

/-- `projEmbed 0` and `projEmbed 1` are NOT naturally isomorphic. -/
lemma not_natIso_projEmbed : ¬ Nonempty (projEmbed 0 ≅ projEmbed 1) := by
  rintro ⟨e⟩
  let E : FusionCat fusionF5Prod :=
    ⟨fun i => match i.1 with
      | 0 => ⟨Finsupp.single 0 1⟩
      | _ => GrVec.zeroObj⟩
  have h1 : (e.hom.app E ≫ e.inv.app E).c 0 = 𝟙 (((projEmbed 0).obj E).c 0) :=
    congrArg (fun g => g.c 0) (e.hom_inv_id_app E)
  have h0 : (e.hom.app E).c 0 = 0 :=
    GrVec.isZero_zeroObj.eq_of_tgt _ _
  have h2 : (𝟙 (((projEmbed 0).obj E).c 0) : _ ⟶ _) = 0 := by
    rw [← h1, comp_c, h0, Limits.zero_comp]
  have hdim : (((projEmbed 0).obj E).c 0).dim 0 = 1 := by
    simp [projEmbed, embed0, E]
  let idx0 : Fin ((((projEmbed 0).obj E).c 0).dim 0) := ⟨0, by rw [hdim]; exact Nat.zero_lt_one⟩
  have hval := congrFun (LinearMap.congr_fun (congrArg (fun g => g.f 0) h2) (fun _ => 1)) idx0
  change (1 : ZMod 5) = 0 at hval
  exact absurd hval (by decide)

end FusionCat

end ModC

end

private lemma rpoint_additive {T : OMA.S_mo_201379.TensorTriangulatedCat}
    {R : Type} [CommRing R] (P : OMA.S_mo_201379.RPoint T R) : P.functor.Additive := by
  let _ := P.commShift
  have _ := P.triangulated
  infer_instance

open MonoidalCategory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201379.main) := by
  intro hmain
  let T₁ : OMA.S_mo_201379.TensorTriangulatedCat :=
    { Obj := ModC.FusionCat ModC.fusionF5Prod }
  let T₂ : OMA.S_mo_201379.TensorTriangulatedCat :=
    { Obj := ModC.FusionCat ModC.fusionVer5 }
  let F : OMA.S_mo_201379.TTFunctor T₁ T₂ :=
    { functor := ModC.FusionCat.projEmbed 0 }
  let G : OMA.S_mo_201379.TTFunctor T₁ T₂ :=
    { functor := ModC.FusionCat.projEmbed 1 }
  have hpts : ∀ (R : Type) [CommRing R] (P : OMA.S_mo_201379.RPoint T₂ R),
      Nonempty (F.functor ⋙ P.functor ≅ G.functor ⋙ P.functor) := by
    intro R _ P
    by_cases hnt : Nontrivial R
    · have _ : Nontrivial R := hnt
      have _ : P.functor.Additive := rpoint_additive P
      obtain ⟨K, hKperf, ⟨eK⟩⟩ := P.perfect ModC.FusionCat.fibObj
      obtain ⟨eUnit⟩ := P.preservesUnit
      obtain ⟨eTen⟩ := P.preservesTensor ModC.FusionCat.fibObj ModC.FusionCat.fibObj K K
        hKperf hKperf ⟨eK⟩ ⟨eK⟩
      have eFib : P.functor.obj (ModC.FusionCat.fibObj ⊗ ModC.FusionCat.fibObj) ≅
          P.functor.obj (𝟙_ (ModC.FusionCat ModC.fusionVer5)) ⊞
            P.functor.obj ModC.FusionCat.fibObj :=
        P.functor.mapIso ModC.FusionCat.fibGoldenIso ≪≫
          ModA.additiveMapBiprod P.functor _ _
      have eEq : DerivedCategory.Q.obj (K.tensorObj K) ≅
          (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R) ⊞
            DerivedCategory.Q.obj K :=
        eTen.symm ≪≫ eFib ≪≫ biprod.mapIso eUnit eK
      exact False.elim (ModA.not_iso_tensor_self_biprod_unit R K hKperf eEq)
    · have _ : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
      exact ModA.natIso_of_subsingleton R (F.functor ⋙ P.functor) (G.functor ⋙ P.functor)
  exact ModC.FusionCat.not_natIso_projEmbed (hmain T₁ T₂ F G hpts)
