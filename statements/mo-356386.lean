import Mathlib

/-!
# Unbounded complexes as infinite towers of deloopings of connective complexes

Source: https://mathoverflow.net/questions/356386

The post recalls that connective chain complexes have a geometric meaning, since by the Dold-Kan correspondence they are simplicial abelian groups, and asks in Question 1 for an interpretation in the same spirit
of an individual complex that is neither connective nor coconnective, or of a general spectrum. One precise answer is proved here:
an unbounded complex is the same thing as a connective complex with a choice of all its deloopings.

For a connective complex K let Loop K be the connective complex with K_1 -> K_0 replaced by its kernel in degree 0, so (Loop K)_i = K_(i+1) for i > 0. Under the
Dold-Kan correspondence this is the object of loops. An Omega-spectrum is a family of connective complexes E_n, for n an integer, with isomorphisms between E_n and Loop E_(n+1).

1. The category of Omega-spectra in an abelian category C is equivalent to the category of all complexes in C indexed by the integers. The equivalence sends E to the complex with
(E_(n+1))_1 in cohomological degree n.

2. The cohomology in degree n of the complex attached to E is H_0(E_n), and H_i(E_n) is isomorphic to H_(i+1)(E_(n+1)). So the cohomology in positive degrees n, which is not seen by the
connective complex E_0, is the group of connected components of the n-fold delooping E_n.
-/

open CategoryTheory Limits

namespace OMA.S_mo_356386

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The objects of Loop K. -/
noncomputable def loopX (K : ChainComplex C ℕ) : ℕ → C
  | 0 => kernel (K.d 1 0)
  | i + 1 => K.X (i + 2)

/-- The canonical map (Loop K)_i -> K_(i+1). -/
noncomputable def loopIncl (K : ChainComplex C ℕ) : ∀ i : ℕ, loopX K i ⟶ K.X (i + 1)
  | 0 => kernel.ι (K.d 1 0)
  | i + 1 => 𝟙 (K.X (i + 2))

/-- The differential of Loop K. -/
noncomputable def loopD (K : ChainComplex C ℕ) : ∀ i : ℕ, loopX K (i + 1) ⟶ loopX K i
  | 0 => kernel.lift (K.d 1 0) (K.d 2 1) (K.d_comp_d 2 1 0)
  | i + 1 => K.d (i + 3) (i + 2)

/-- The connective complex Loop K. -/
noncomputable def loop (K : ChainComplex C ℕ) : ChainComplex C ℕ :=
  ChainComplex.of (loopX K) (loopD K) (fun i => by
    cases i with
    | zero =>
      refine (cancel_mono (kernel.ι (K.d 1 0))).1 ?_
      refine (Category.assoc _ _ _).trans ((congrArg (K.d 3 2 ≫ ·) (kernel.lift_ι (K.d 1 0) (K.d 2 1) (K.d_comp_d 2 1 0))).trans ?_)
      exact (K.d_comp_d 3 2 1).trans zero_comp.symm
    | succ i => exact K.d_comp_d _ _ _)

/-- The canonical monomorphism (Loop K)_i -> K_(i+1), as a map out of the complex Loop K. -/
noncomputable def incl (K : ChainComplex C ℕ) (i : ℕ) : (loop K).X i ⟶ K.X (i + 1) := loopIncl K i

variable (C) in
/-- An Omega-spectrum of connective complexes: E_n is isomorphic to Loop E_(n+1) by the structure map, for all integers n. -/
structure OmegaSpectrum where
  /-- the connective complexes E_n -/
  obj : ℤ → ChainComplex C ℕ
  /-- the structure maps -/
  str : ∀ n, obj n ⟶ loop (obj (n + 1))
  isIso_str : ∀ n, IsIso (str n)

/-- The structure map in degree i, as a map (E_n)_i -> (E_(n+1))_(i+1). -/
noncomputable def OmegaSpectrum.shift (E : OmegaSpectrum C) (n : ℤ) (i : ℕ) : (E.obj n).X i ⟶ (E.obj (n + 1)).X (i + 1) :=
  (E.str n).f i ≫ incl (E.obj (n + 1)) i

/-- Morphisms of Omega-spectra are families of chain maps compatible with the structure maps. Since the maps (Loop K)_i -> K_(i+1) are monomorphisms, the compatibility
can be stated after composition with them. -/
structure OmegaSpectrum.Hom (E F : OmegaSpectrum C) where
  /-- the chain maps E_n -> F_n -/
  app : ∀ n, E.obj n ⟶ F.obj n
  comm : ∀ n i, E.shift n i ≫ (app (n + 1)).f (i + 1) = (app n).f i ≫ F.shift n i

instance : Category (OmegaSpectrum C) where
  Hom := OmegaSpectrum.Hom
  id E := ⟨fun n => 𝟙 _, fun n i => by rw [HomologicalComplex.id_f, HomologicalComplex.id_f, Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨fun n => f.app n ≫ g.app n, fun n i => by
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc, f.comm, Category.assoc, g.comm, Category.assoc]⟩
  id_comp f := by simp only [Category.id_comp]
  comp_id f := by simp only [Category.comp_id]
  assoc f g h := by simp only [Category.assoc]

/-- The composition (E_(n+1))_1 -> (E_(n+1))_0 -> (E_(n+2))_1. -/
noncomputable def cplxD (E : OmegaSpectrum C) (n : ℤ) : (E.obj (n + 1)).X 1 ⟶ (E.obj (n + 1 + 1)).X 1 := (E.obj (n + 1)).d 1 0 ≫ E.shift (n + 1) 0

/-- The unbounded complex attached to an Omega-spectrum, with (E_(n+1))_1 in cohomological degree n. -/
noncomputable def cplx (E : OmegaSpectrum C) : CochainComplex C ℤ :=
  CochainComplex.of (fun n => (E.obj (n + 1)).X 1) (cplxD E) (fun n => by
    have h : E.shift (n + 1) 0 ≫ (E.obj (n + 1 + 1)).d 1 0 = 0 := by
      rw [OmegaSpectrum.shift, Category.assoc]
      exact (congrArg ((E.str (n + 1)).f 0 ≫ ·) (kernel.condition ((E.obj (n + 1 + 1)).d 1 0))).trans comp_zero
    rw [cplxD, cplxD, Category.assoc, ← Category.assoc (E.shift (n + 1) 0), h, zero_comp, comp_zero])

/-- The functor from Omega-spectra to unbounded complexes. -/
noncomputable def toComplex : OmegaSpectrum C ⥤ CochainComplex C ℤ where
  obj E := cplx E
  map {E F} f := CochainComplex.ofHom (X := cplx E) (Y := cplx F) (fun n => (f.app (n + 1)).f 1) (fun n => by
    have h : (f.app (n + 1)).f 1 ≫ cplxD F n = cplxD E n ≫ (f.app (n + 1 + 1)).f 1 := by
      rw [cplxD, cplxD, Category.assoc, f.comm, ← Category.assoc, ← Category.assoc, (f.app (n + 1)).comm]
    refine (congrArg ((f.app (n + 1)).f 1 ≫ ·) (CochainComplex.of_d (fun n => (F.obj (n + 1)).X 1) (cplxD F) n)).trans (h.trans ?_)
    exact (congrArg (· ≫ (f.app (n + 1 + 1)).f 1) (CochainComplex.of_d (fun n => (E.obj (n + 1)).X 1) (cplxD E) n)).symm)
  map_id E := by ext n; rfl
  map_comp f g := by ext n; rfl

theorem main :
    ∀ (C : Type u) [Category.{v} C] [Abelian C], (toComplex (C := C)).IsEquivalence ∧
      (∀ (E : OmegaSpectrum C) (n : ℤ), Nonempty ((toComplex.obj E).homology n ≅ (E.obj n).homology 0)) ∧
      (∀ (E : OmegaSpectrum C) (n : ℤ) (i : ℕ), Nonempty ((E.obj n).homology i ≅ (E.obj (n + 1)).homology (i + 1))) := by
  sorry

end OMA.S_mo_356386
