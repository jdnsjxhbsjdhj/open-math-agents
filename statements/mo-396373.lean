import Mathlib

/-!
# A Bloch-Ogus theory is not determined by its values on the base field

Source: https://mathoverflow.net/questions/396373

The post asks whether a Bloch-Ogus cohomology theory h^i(X, j) on smooth k-schemes whose values on Spec k vanish in all degrees and weights
is trivial. We show that this fails: every theory can be twisted by a quadratic character of the Galois group, and the twist vanishes on
Spec k without being zero.

`Sm k` is the category of smooth separated quasi-compact k-schemes. `Theory k` is a bigraded contravariant functor to rational vector spaces
with the properties named in the post:
* additivity for disjoint unions and homotopy invariance;
* purity in the form of the Gysin long exact sequence
  H^i(Z, j) -> H^(i+2c)(X, j+c) -> H^(i+2c)(U, j+c) -> H^(i+1)(Z, j) -> ...
  for a smooth closed subscheme Z of X of codimension c with open complement U, natural for etale base change;
* transfers for finite flat morphisms, functorial, compatible with arbitrary cartesian squares, and with the degree formula.

Theorem: let L/k be a finite separable extension with an automorphism t of order two, and let H be a theory such that t acts trivially on
H(Spec L) and H(Spec L) is not zero. Then there is a theory h with h(Spec k) = 0 in all degrees and weights and h not zero.
The hypotheses hold for rational motivic cohomology over a finite field k and its quadratic extension L: by Quillen the K-groups
of finite fields in positive degree are torsion, so H(Spec L) is Q in bidegree (0,0) with trivial Galois action.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_mo_396373

/-- Smooth separated quasi-compact schemes over a field k. -/
structure Sm (k : Type) [Field k] where
  /-- the scheme -/
  X : Scheme.{0}
  /-- the structure morphism -/
  s : X ⟶ Spec (CommRingCat.of k)
  smooth : Smooth s
  sep : IsSeparated s
  qc : QuasiCompact s

section
variable {k : Type} [Field k]

noncomputable instance : Category.{0} (Sm k) where
  Hom X Y := {f : X.X ⟶ Y.X // f ≫ Y.s = X.s}
  id X := ⟨𝟙 X.X, Category.id_comp _⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [Category.assoc, g.2, f.2]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The projection p is a pullback of the affine line over k: Y is the product of X and the affine line. -/
def IsAffineLine {X Y : Sm k} (p : Y ⟶ X) : Prop :=
  ∃ t : Y.X ⟶ Spec (CommRingCat.of (Polynomial k)),
    IsPullback p.1 t X.s (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)))

/-- z is the inclusion of a smooth closed subscheme of codimension c and u is the inclusion of its open complement. -/
structure IsPair (c : ℕ) {Z X U : Sm k} (z : Z ⟶ X) (u : U ⟶ X) : Prop where
  closed : IsClosedImmersion z.1
  opn : IsOpenImmersion u.1
  compl : Set.range u.1 = (Set.range z.1)ᶜ
  dims : ∃ d : ℕ, SmoothOfRelativeDimension d Z.s ∧ SmoothOfRelativeDimension (d + c) X.s

/-- A cartesian square of schemes, with p after f equal to g after q. -/
def Cart {A B C D : Sm k} (f : A ⟶ B) (q : A ⟶ C) (p : B ⟶ D) (g : C ⟶ D) : Prop :=
  IsPullback f.1 q.1 p.1 g.1

end

/-- A cohomology theory of Bloch-Ogus type on smooth k-schemes with rational coefficients. -/
structure Theory (k : Type) [Field k] where
  /-- the group in degree i and weight j -/
  H : ℤ → ℤ → Sm k → Type
  [grp : ∀ i j X, AddCommGroup (H i j X)]
  [mod : ∀ i j X, Module ℚ (H i j X)]
  /-- contravariant functoriality -/
  res : ∀ i j {X Y : Sm k} (_ : X ⟶ Y), H i j Y →ₗ[ℚ] H i j X
  res_id : ∀ i j (X : Sm k) x, res i j (𝟙 X) x = x
  res_comp : ∀ i j {X Y Z : Sm k} (f : X ⟶ Y) (g : Y ⟶ Z) x, res i j (f ≫ g) x = res i j f (res i j g x)
  empty : ∀ i j (X : Sm k), IsEmpty X.X → Subsingleton (H i j X)
  additive : ∀ i j {A B X : Sm k} (a : A ⟶ X) (b : B ⟶ X), IsOpenImmersion a.1 → IsOpenImmersion b.1 →
    IsCompl (Set.range a.1) (Set.range b.1) → Function.Bijective (fun x => (res i j a x, res i j b x))
  homotopy : ∀ i j {X Y : Sm k} (p : Y ⟶ X), IsAffineLine p → Function.Bijective (res i j p)
  /-- the Gysin map -/
  gys : ∀ i j {c : ℕ} {Z X U : Sm k} {z : Z ⟶ X} {u : U ⟶ X} (_ : IsPair c z u), H i j Z →ₗ[ℚ] H (i + 2 * c) (j + c) X
  /-- the residue map -/
  bd : ∀ i j {c : ℕ} {Z X U : Sm k} {z : Z ⟶ X} {u : U ⟶ X} (_ : IsPair c z u), H (i + 2 * c) (j + c) U →ₗ[ℚ] H (i + 1) j Z
  exact_X : ∀ i j {c : ℕ} {Z X U : Sm k} {z : Z ⟶ X} {u : U ⟶ X} (h : IsPair c z u) x,
    res _ _ u x = 0 ↔ ∃ a, gys i j h a = x
  exact_U : ∀ i j {c : ℕ} {Z X U : Sm k} {z : Z ⟶ X} {u : U ⟶ X} (h : IsPair c z u) y,
    bd i j h y = 0 ↔ ∃ x, res _ _ u x = y
  exact_Z : ∀ i j {c : ℕ} {Z X U : Sm k} {z : Z ⟶ X} {u : U ⟶ X} (h : IsPair c z u) a,
    gys (i + 1) j h a = 0 ↔ ∃ y, bd i j h y = a
  gys_nat : ∀ i j {c : ℕ} {Z X U Z' X' U' : Sm k} {z : Z ⟶ X} {u : U ⟶ X} {z' : Z' ⟶ X'} {u' : U' ⟶ X'} (h : IsPair c z u)
    (h' : IsPair c z' u') (f : X' ⟶ X) (fZ : Z' ⟶ Z), Etale f.1 → Cart z' fZ f z →
    ∀ a, res _ _ f (gys i j h a) = gys i j h' (res _ _ fZ a)
  bd_nat : ∀ i j {c : ℕ} {Z X U Z' X' U' : Sm k} {z : Z ⟶ X} {u : U ⟶ X} {z' : Z' ⟶ X'} {u' : U' ⟶ X'} (h : IsPair c z u)
    (h' : IsPair c z' u') (f : X' ⟶ X) (fZ : Z' ⟶ Z) (fU : U' ⟶ U), Etale f.1 → Cart z' fZ f z → Cart u' fU f u →
    ∀ y, res _ _ fZ (bd i j h y) = bd i j h' (res _ _ fU y)
  /-- transfers -/
  tr : ∀ i j {X Y : Sm k} (f : Y ⟶ X), IsFinite f.1 → Flat f.1 → (H i j Y →ₗ[ℚ] H i j X)
  tr_id : ∀ i j (X : Sm k) (h : IsFinite (𝟙 X : X ⟶ X).1) (h' : Flat (𝟙 X : X ⟶ X).1) x, tr i j (𝟙 X) h h' x = x
  tr_comp : ∀ i j {X Y Z : Sm k} (f : Z ⟶ Y) (g : Y ⟶ X) (h1 : IsFinite f.1) (h2 : Flat f.1) (h3 : IsFinite g.1) (h4 : Flat g.1)
    (h5 : IsFinite (f ≫ g).1) (h6 : Flat (f ≫ g).1) x, tr i j (f ≫ g) h5 h6 x = tr i j g h3 h4 (tr i j f h1 h2 x)
  tr_base : ∀ i j {X Y X' Y' : Sm k} (f' : Y' ⟶ X') (q : Y' ⟶ Y) (p : X' ⟶ X) (f : Y ⟶ X), Cart f' q p f →
    ∀ (h1 : IsFinite f.1) (h2 : Flat f.1) (h3 : IsFinite f'.1) (h4 : Flat f'.1) x,
    res i j p (tr i j f h1 h2 x) = tr i j f' h3 h4 (res i j q x)
  tr_degree : ∀ i j {X Y : Sm k} (f : Y ⟶ X) (h1 : IsFinite f.1) (h2 : Flat f.1) (d : ℕ), (∀ x, f.1.finrank x = d) →
    ∀ x, tr i j f h1 h2 (res i j f x) = (d : ℚ) • x

/-- The point Spec k. -/
noncomputable def pt (k : Type) [Field k] : Sm k where
  X := Spec (CommRingCat.of k)
  s := 𝟙 _
  smooth := inferInstance
  sep := inferInstance
  qc := inferInstance

section
variable (k L : Type) [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [Algebra.IsSeparable k L]

/-- The scheme Spec L for a finite separable extension L of k. -/
noncomputable def specL : Sm k where
  X := Spec (CommRingCat.of L)
  s := Spec.map (CommRingCat.ofHom (algebraMap k L))
  smooth := by
    have h1 : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable k L
    have h2 : Algebra.Etale k L := { finitePresentation := Algebra.FinitePresentation.of_finiteType.1 inferInstance }
    have h3 : Etale (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
      HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 h2)
    infer_instance
  sep := inferInstance
  qc := inferInstance

variable {k L}

/-- The action of an automorphism of L over k on Spec L. -/
noncomputable def specAut (t : L ≃ₐ[k] L) : specL k L ⟶ specL k L :=
  ⟨Spec.map (CommRingCat.ofHom (t : L →+* L)), by
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    ext x
    exact t.commutes x⟩

end

theorem main :
    ∀ (k L : Type) [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [Algebra.IsSeparable k L] (t : L ≃ₐ[k] L),
      t ≠ 1 → t * t = 1 → ∀ H : Theory k, (∀ i j x, H.res i j (specAut t) x = x) →
      (∃ i j, ∃ x : H.H i j (specL k L), letI := H.grp i j (specL k L); x ≠ 0) →
      ∃ h : Theory k, (∀ i j, Subsingleton (h.H i j (pt k))) ∧
        ∃ i j, ∃ X : Sm k, ∃ x : h.H i j X, letI := h.grp i j X; x ≠ 0 := by
  sorry

end OMA.S_mo_396373
