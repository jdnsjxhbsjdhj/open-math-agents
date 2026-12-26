import Mathlib

/-!
# The nonabelian Gauss-Manin connection from crystals

Source: https://mathoverflow.net/questions/230721

The question asks how the functor of Simpson, which sends T ⟶ S to the set of isomorphism classes of bundles with integrable connection on
X_T / T, becomes a crystal on S, given that such bundles are crystals, and how this yields the Gauss-Manin connection on the
moduli scheme M that universally corepresents it. The post suggests that one must compare crystals on X₀ / S with
crystals on X₀ / S₀.

Here crystals are defined on the infinitesimal site with values in any category V over schemes, for example vector bundles of
rank n. The theorem gives the lemma of Grothendieck and then, for any two morphisms f, g : T ⟶ S that agree on some T₀
of which T is a thickening, a canonical bijection between crystals on X_f / T and on X_g / T. It is the identity on
restrictions to X₀ / T, satisfies the cocycle condition and commutes with base change. No comparison of T with T₀ is needed. The same data
are obtained on every scheme M that universally corepresents the functor. The first clause shows that the comparison suggested in the post
fails for the multiplicative group over the dual numbers.
-/

open CategoryTheory Limits AlgebraicGeometry

namespace OMA.S_mo_230721

abbrev Sch := Scheme.{0}

/-- Thickenings: closed immersions that are surjective. For noetherian schemes the ideal is then nilpotent. -/
def Thickening : MorphismProperty Sch := fun _ _ f => IsClosedImmersion f ∧ Surjective f

/-- An object of the infinitesimal site of Y / S: a scheme T over S, a thickening i : U ⟶ T (P is the class of
thickenings) and an S-morphism U ⟶ Y. -/
structure Thick (P : MorphismProperty Sch) {Y S : Sch} (y : Y ⟶ S) where
  U : Sch
  T : Sch
  i : U ⟶ T
  hi : P i
  u : U ⟶ Y
  t : T ⟶ S
  w : u ≫ y = i ≫ t

/-- Morphisms are S-morphisms of the schemes T that restrict to Y-morphisms of the schemes U
(the restriction is unique when i is a monomorphism). -/
instance (P : MorphismProperty Sch) {Y S : Sch} (y : Y ⟶ S) : Category (Thick P y) where
  Hom A B := {b : A.T ⟶ B.T // b ≫ B.t = A.t ∧ ∃ a : A.U ⟶ B.U, a ≫ B.i = A.i ≫ b ∧ a ≫ B.u = A.u}
  id A := ⟨𝟙 _, by simp, 𝟙 _, by simp, by simp⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [Category.assoc, g.2.1, f.2.1], by
    obtain ⟨a, h1, h2⟩ := f.2.2
    obtain ⟨a', h1', h2'⟩ := g.2.2
    exact ⟨a ≫ a', by rw [Category.assoc, h1', ← Category.assoc, h1, Category.assoc],
      by rw [Category.assoc, h2', h2]⟩⟩

variable (P : MorphismProperty Sch) {V : Type 1} [Category.{0} V] (p : V ⥤ Sch)

/-- A crystal on Y / S with values in a category V over schemes, for example pairs of a scheme and a vector bundle of rank n:
an object of V over T for every object (U, T) of the site, with cartesian transition maps. -/
structure Crystal {Y S : Sch} (y : Y ⟶ S) where
  F : Thick P y ⥤ V
  cart : ∀ {A B : Thick P y} (f : A ⟶ B), p.IsStronglyCartesian f.1 (F.map f)

/-- Isomorphism of crystals: over every T it is an isomorphism over the identity of T. -/
def Iso {Y S : Sch} {y : Y ⟶ S} (E E' : Crystal P p y) : Prop :=
  ∃ e : E.F ≅ E'.F, ∀ A : Thick P y, p.IsHomLift (𝟙 A.T) (e.hom.app A)

/-- The set of isomorphism classes of crystals on Y / S. -/
def Cris {Y S : Sch} (y : Y ⟶ S) : Type 1 := Quot (Iso P p (y := y))

/-- A commutative square from Y' / S' to Y / S induces a functor of sites. -/
def push {Y S Y' S' : Sch} {y : Y ⟶ S} {y' : Y' ⟶ S'} (g : Y' ⟶ Y) (h : S' ⟶ S) (sq : g ≫ y = y' ≫ h) :
    Thick P y' ⥤ Thick P y where
  obj A := ⟨A.U, A.T, A.i, A.hi, A.u ≫ g, A.t ≫ h, by
    rw [Category.assoc, sq, ← Category.assoc, A.w, Category.assoc]⟩
  map {A B} f := ⟨f.1, by
    change f.1 ≫ B.t ≫ h = A.t ≫ h
    rw [← Category.assoc, f.2.1], by
    obtain ⟨a, h1, h2⟩ := f.2.2
    refine ⟨a, h1, ?_⟩
    change a ≫ B.u ≫ g = A.u ≫ g
    rw [← Category.assoc, h2]⟩

variable {P p} in
/-- Pull back of a crystal along a commutative square. -/
def Crystal.pull {Y S Y' S' : Sch} {y : Y ⟶ S} {y' : Y' ⟶ S'} (E : Crystal P p y) (g : Y' ⟶ Y) (h : S' ⟶ S)
    (sq : g ≫ y = y' ≫ h) : Crystal P p y' where
  F := push P g h sq ⋙ E.F
  cart f := E.cart ((push P g h sq).map f)

/-- Pull back of isomorphism classes of crystals. -/
def pull {Y S Y' S' : Sch} {y : Y ⟶ S} {y' : Y' ⟶ S'} (g : Y' ⟶ Y) (h : S' ⟶ S) (sq : g ≫ y = y' ≫ h) :
    Cris P p y → Cris P p y' :=
  Quot.map (fun E => E.pull g h sq) (by
    rintro E E' ⟨e, he⟩
    exact ⟨Functor.isoWhiskerLeft (push P g h sq) e, fun A => he ((push P g h sq).obj A)⟩)

/-- The functor of Simpson at f : T ⟶ S: isomorphism classes of crystals on X_f / T, where X_f is the base change of X. -/
abbrev MdR {X S T : Sch} (π : X ⟶ S) (f : T ⟶ S) : Type 1 := Cris P p (pullback.snd π f)

/-- The morphism X_f' ⟶ X_f for f' = k ≫ f. -/
noncomputable def bcX {X S T W : Sch} (π : X ⟶ S) (k : W ⟶ T) (f : T ⟶ S) (f' : W ⟶ S) (e : k ≫ f = f') :
    pullback π f' ⟶ pullback π f :=
  pullback.lift (pullback.fst π f') (pullback.snd π f' ≫ k) (by rw [pullback.condition, Category.assoc, e])

/-- Functoriality of MdR in T. -/
noncomputable def bc {X S T W : Sch} (π : X ⟶ S) (k : W ⟶ T) (f : T ⟶ S) (f' : W ⟶ S) (e : k ≫ f = f') :
    MdR P p π f → MdR P p π f' :=
  pull P p (bcX π k f f' e) k (by rw [bcX]; exact pullback.lift_snd _ _ _)

/-- Restriction from crystals on X_f / T to crystals on X_0 / T, where X_0 is the base change along i ≫ f : T_0 ⟶ T ⟶ S. -/
noncomputable def red {X S T W : Sch} (π : X ⟶ S) (i : W ⟶ T) (f : T ⟶ S) (f' : W ⟶ S) (e : i ≫ f = f') :
    MdR P p π f → Cris P p (pullback.snd π f' ≫ i) :=
  pull P p (bcX π i f f' e) (𝟙 T) (by rw [Category.comp_id, bcX]; exact pullback.lift_snd _ _ _)

/-- Two morphisms f, g : T ⟶ S are infinitesimally close if they agree on some T_0 of which T is a thickening. -/
def Close {S T : Sch} (f g : T ⟶ S) : Prop := ∃ (T₀ : Sch) (i : T₀ ⟶ T), P i ∧ i ≫ f = i ≫ g

/-- The S-scheme M universally corepresents MdR: there is a natural map from MdR to the points of M, and after every
base change f : T ⟶ S it is universal among natural maps to the points of T-schemes N. -/
structure UnivCorep {X S M : Sch} (π : X ⟶ S) (m : M ⟶ S) where
  κ : ∀ {T : Sch} (f : T ⟶ S), MdR P p π f → (T ⟶ M)
  lies : ∀ {T : Sch} (f : T ⟶ S) (E : MdR P p π f), κ f E ≫ m = f
  nat : ∀ {W T : Sch} (k : W ⟶ T) (f : T ⟶ S) (f' : W ⟶ S) (e : k ≫ f = f') (E : MdR P p π f),
    κ f' (bc P p π k f f' e E) = k ≫ κ f E
  univ : ∀ {T N : Sch} (f : T ⟶ S) (n : N ⟶ T) (β : ∀ {W : Sch} (h : W ⟶ T), MdR P p π (h ≫ f) → (W ⟶ N)),
    (∀ {W : Sch} (h : W ⟶ T) E, β h E ≫ n = h) →
    (∀ {W' W : Sch} (k : W' ⟶ W) (h : W ⟶ T) E,
      β (k ≫ h) (bc P p π k (h ≫ f) ((k ≫ h) ≫ f) (Category.assoc _ _ _).symm E) = k ≫ β h E) →
    ∃! θ : pullback m f ⟶ N, θ ≫ n = pullback.snd m f ∧
      ∀ {W : Sch} (h : W ⟶ T) E, pullback.lift (κ (h ≫ f) E) h (lies _ E) ≫ θ = β h E

/-- The connections d + a dt/t and d + a' dt/t on the trivial line bundle of the multiplicative group over R are isomorphic: there is
an invertible function u with t du/dt = (a - a') u. The coefficient of t ^ n in t du/dt is n times that of u. -/
def GaugeEquiv {R : Type} [CommRing R] (a a' : LaurentPolynomial R) : Prop :=
  ∃ u : LaurentPolynomial R, IsUnit u ∧ ∀ n : ℤ, (n : R) * u.coeff n = ((a - a') * u).coeff n

theorem main :     -- crystals on X₀ / S and on X₀ / S₀ differ: over the dual numbers the connections d and d + ε dt/t on the multiplicative
    -- group have the same reduction, as ε has zero constant part, but they are not isomorphic
    (∀ (k : Type) [Field k] [CharZero k],
      (∀ n : ℤ, ((LaurentPolynomial.C (DualNumber.eps : DualNumber k)).coeff n).fst = 0) ∧
      ¬ GaugeEquiv (0 : LaurentPolynomial (DualNumber k)) (LaurentPolynomial.C DualNumber.eps)) ∧
    -- the hypotheses below hold for thickenings; they also hold for closed immersions with nilpotent ideal
    (Thickening.IsStableUnderBaseChange ∧ Thickening.IsStableUnderComposition ∧
      Thickening ≤ MorphismProperty.monomorphisms Sch) ∧
    ∀ (P : MorphismProperty Sch) [P.IsStableUnderBaseChange] [P.IsStableUnderComposition],
    P ≤ MorphismProperty.monomorphisms Sch → ∀ (V : Type 1) [Category.{0} V] (p : V ⥤ Sch),
    -- the lemma of Grothendieck: crystals on Y / S and on Y₀ / S are the same
    (∀ {Y₀ Y S : Sch} (j : Y₀ ⟶ Y) (y : Y ⟶ S) (sq : j ≫ y = (j ≫ y) ≫ 𝟙 S), P j →
      Function.Bijective (pull P p (y := y) (y' := j ≫ y) j (𝟙 S) sq)) ∧
    ∀ {X S : Sch} (π : X ⟶ S),
      -- the functor MdR is a crystal of sets on S
      ∃ ε : ∀ {T : Sch} (f g : T ⟶ S), Close P f g → (MdR P p π f ≃ MdR P p π g),
        (∀ {T T₀ : Sch} (i : T₀ ⟶ T) (f g : T ⟶ S) (f₀ : T₀ ⟶ S) (e : i ≫ f = f₀) (e' : i ≫ g = f₀)
          (h : Close P f g) (E : MdR P p π f), red P p π i g f₀ e' (ε f g h E) = red P p π i f f₀ e E) ∧
        (∀ {T : Sch} (f : T ⟶ S) (h : Close P f f) (E : MdR P p π f), ε f f h E = E) ∧
        (∀ {T : Sch} (f₁ f₂ f₃ : T ⟶ S) (h₁₂ : Close P f₁ f₂) (h₂₃ : Close P f₂ f₃) (h₁₃ : Close P f₁ f₃)
          (E : MdR P p π f₁), ε f₂ f₃ h₂₃ (ε f₁ f₂ h₁₂ E) = ε f₁ f₃ h₁₃ E) ∧
        (∀ {T W : Sch} (k : W ⟶ T) (f g : T ⟶ S) (f' g' : W ⟶ S) (e : k ≫ f = f') (e' : k ≫ g = g')
          (h : Close P f g) (h' : Close P f' g') (E : MdR P p π f),
          bc P p π k g g' e' (ε f g h E) = ε f' g' h' (bc P p π k f f' e E)) ∧
        -- and so is every scheme M that universally corepresents it: this is the Gauss-Manin connection
        ∀ {M : Sch} (m : M ⟶ S) (C : UnivCorep P p π m),
          ∃ Φ : ∀ {T : Sch} (f g : T ⟶ S), Close P f g → (pullback m f ≅ pullback m g),
            (∀ {T : Sch} (f g : T ⟶ S) (h : Close P f g) (θ : pullback m f ⟶ pullback m g),
              θ = (Φ f g h).hom ↔ θ ≫ pullback.snd m g = pullback.snd m f ∧
                ∀ {W : Sch} (k : W ⟶ T) (hk : Close P (k ≫ f) (k ≫ g)) (E : MdR P p π (k ≫ f)),
                  pullback.lift (C.κ (k ≫ f) E) k (C.lies _ E) ≫ θ =
                    pullback.lift (C.κ (k ≫ g) (ε _ _ hk E)) k (C.lies _ _)) ∧
            (∀ {T : Sch} (f : T ⟶ S) (h : Close P f f), (Φ f f h).hom = 𝟙 _) ∧
            (∀ {T : Sch} (f₁ f₂ f₃ : T ⟶ S) (h₁₂ : Close P f₁ f₂) (h₂₃ : Close P f₂ f₃) (h₁₃ : Close P f₁ f₃),
              (Φ f₁ f₂ h₁₂).hom ≫ (Φ f₂ f₃ h₂₃).hom = (Φ f₁ f₃ h₁₃).hom) ∧
            (∀ {T W : Sch} (k : W ⟶ T) (f g : T ⟶ S) (h : Close P f g) (h' : Close P (k ≫ f) (k ≫ g)),
              bcX m k f (k ≫ f) rfl ≫ (Φ f g h).hom = (Φ (k ≫ f) (k ≫ g) h').hom ≫ bcX m k g (k ≫ g) rfl) := by
  sorry

end OMA.S_mo_230721
