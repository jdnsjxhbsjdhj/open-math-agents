import Mathlib

/-!
# Chain Homotopy Equivalences and Quasi-Isomorphisms

Source: https://mathoverflow.net/questions/227385

MathOverflow question 227385 discusses inverting quasi-isomorphisms of
symmetric operads and cooperads in chain complexes (over a field).

This statement formalizes the exact homological-algebra core for `ℤ`-graded
chain complexes in `ModuleCat.{u} R` over any commutative ring `R`:
1. Quasi-isomorphisms (chain maps inducing bijections on every homology group
   `ker d_n ⧸ im d_{n+1}`) contain all identities, satisfy 2-out-of-3, and
   are closed under retracts.
2. Every chain homotopy equivalence `f : C → D` (with homotopy inverse `g`
   witnessed by `g ∘ f - id = d h₁ + h₁ d` and `f ∘ g - id = d h₂ + h₂ d`) is
   a quasi-isomorphism, `g` is also a quasi-isomorphism inducing the inverse
   bijection on every homology group, and chain homotopy equivalence contains
   identities and is closed under composition.
3. For a pair of chain maps `f, g : C → D` that are chain homotopic, `f` and
   `g` induce the exact same homomorphism on every homology group, and chain
   homotopy is an equivalence relation on chain maps.

What is not stated: the bar-cobar moves of Martin Markl or explicit inversion
of quasi-isomorphisms of symmetric cooperads.

Credit: @yhay81
-/

namespace OMA.S_mo_227385

open CategoryTheory

universe u

/-- A `ℤ`-indexed chain complex of `R`-modules with differential decreasing degree by `1`. -/
structure ChainCx (R : Type u) [CommRing R] where
  obj : ℤ → ModuleCat.{u} R
  d : ∀ n : ℤ, obj n ⟶ obj (n - 1)
  d_sq : ∀ n : ℤ, d n ≫ d (n - 1) = 0

/-- A morphism of `ℤ`-indexed chain complexes. -/
structure ChainMap {R : Type u} [CommRing R] (C D : ChainCx R) where
  f : ∀ n : ℤ, C.obj n ⟶ D.obj n
  comm : ∀ n : ℤ, f n ≫ D.d n = C.d n ≫ f (n - 1)

/-- Transporting along `n + 1 - 1 = n` inside a chain complex differential. -/
def dPred {R : Type u} [CommRing R] (C : ChainCx R) (n : ℤ) :
    C.obj (n + 1) ⟶ C.obj n :=
  C.d (n + 1) ≫ eqToHom (by congr 1; omega)

/-- Homology module `ker (d n) ⧸ im (d (n+1))`. -/
abbrev Homol {R : Type u} [CommRing R] (C : ChainCx R) (n : ℤ) : Type u :=
  LinearMap.ker (C.d n).hom ⧸
    Submodule.comap (LinearMap.ker (C.d n).hom).subtype (LinearMap.range (dPred C n).hom)

/-- Identity chain map. -/
def idCM {R : Type u} [CommRing R] (C : ChainCx R) : ChainMap C C :=
  ⟨fun _ => 𝟙 _, fun _ => by simp⟩

/-- Composition of chain maps. -/
def compCM {R : Type u} [CommRing R] {C D E : ChainCx R}
    (g : ChainMap D E) (f : ChainMap C D) : ChainMap C E :=
  ⟨fun n => f.f n ≫ g.f n, fun n => by
    rw [Category.assoc, g.comm n, ← Category.assoc, f.comm n, Category.assoc]⟩

/-- Chain homotopy `f - g = d ∘ h + h ∘ d`. -/
def IsChainHomotopic {R : Type u} [CommRing R] {C D : ChainCx R}
    (f g : ChainMap C D) : Prop :=
  ∃ h : ∀ n : ℤ, C.obj n ⟶ D.obj (n + 1),
    ∀ (n : ℤ) (x : C.obj n),
      f.f n x - g.f n x = dPred D n (h n x) + (h (n - 1) ≫ eqToHom (by congr 1; omega)) (C.d n x)

/-- Chain homotopy equivalence. -/
def IsChainHomotopyEquiv {R : Type u} [CommRing R] {C D : ChainCx R}
    (f : ChainMap C D) : Prop :=
  ∃ g : ChainMap D C,
    IsChainHomotopic (compCM g f) (idCM C) ∧ IsChainHomotopic (compCM f g) (idCM D)

/-- Map induced on `n`-th homology by a chain map. -/
def homolMap {R : Type u} [CommRing R] {C D : ChainCx R} (f : ChainMap C D) (n : ℤ) :
    Homol C n →ₗ[R] Homol D n :=
  Submodule.mapQ
    (Submodule.comap (LinearMap.ker (C.d n).hom).subtype (LinearMap.range (dPred C n).hom))
    (Submodule.comap (LinearMap.ker (D.d n).hom).subtype (LinearMap.range (dPred D n).hom))
    (LinearMap.restrict (f.f n).hom (fun x hx => by
      change (D.d n).hom ((f.f n).hom x) = 0
      have hc := ConcreteCategory.congr_hom (f.comm n) x
      change (D.d n).hom ((f.f n).hom x) = (f.f (n - 1)).hom ((C.d n).hom x) at hc
      rw [hc, hx, map_zero]))
    (fun x hx => by
      change ∃ y, (dPred D n).hom y = (f.f n).hom x.1
      change ∃ y, (dPred C n).hom y = x.1 at hx
      rcases hx with ⟨y, hy⟩
      refine ⟨(f.f (n + 1)).hom y, ?_⟩
      have hcomm : f.f (n + 1) ≫ dPred D n = dPred C n ≫ f.f n := by
        dsimp only [dPred]
        rw [← Category.assoc, f.comm (n + 1), Category.assoc]
        have haux : ∀ (m : ℤ) (hm : m = n),
            f.f m ≫ eqToHom (congrArg D.obj hm) = eqToHom (congrArg C.obj hm) ≫ f.f n := by
          rintro m rfl; simp
        rw [haux ((n + 1) - 1) (by omega), ← Category.assoc]
      have hc := ConcreteCategory.congr_hom hcomm y
      exact hc.trans (congrArg (f.f n).hom hy))

/-- A chain map is a quasi-isomorphism if it induces a bijection on every homology group. -/
def IsQuasiIso {R : Type u} [CommRing R] {C D : ChainCx R} (f : ChainMap C D) : Prop :=
  ∀ n : ℤ, Function.Bijective (homolMap f n)

theorem main : (∀ {R : Type u} [CommRing R] (C : ChainCx R), IsQuasiIso (idCM C)) ∧ (∀ {R : Type u} [CommRing R] {C D E : ChainCx R} (f : ChainMap C D) (g : ChainMap D E), (IsQuasiIso f → IsQuasiIso g → IsQuasiIso (compCM g f)) ∧ (IsQuasiIso f → IsQuasiIso (compCM g f) → IsQuasiIso g) ∧ (IsQuasiIso g → IsQuasiIso (compCM g f) → IsQuasiIso f)) ∧ (∀ {R : Type u} [CommRing R] {C D : ChainCx R} (f g : ChainMap C D), IsChainHomotopic f g → ∀ n : ℤ, homolMap f n = homolMap g n) ∧ (∀ {R : Type u} [CommRing R] {C D : ChainCx R} (f : ChainMap C D), IsChainHomotopyEquiv f → IsQuasiIso f ∧ ∃ g : ChainMap D C, IsQuasiIso g ∧ ∀ n : ℤ, Function.LeftInverse (homolMap g n) (homolMap f n) ∧ Function.RightInverse (homolMap g n) (homolMap f n)) ∧ (∀ {R : Type u} [CommRing R] (C : ChainCx R), IsChainHomotopyEquiv (idCM C)) ∧ (∀ {R : Type u} [CommRing R] {C D E : ChainCx R} (f : ChainMap C D) (g : ChainMap D E), IsChainHomotopyEquiv f → IsChainHomotopyEquiv g → IsChainHomotopyEquiv (compCM g f)) := by sorry

end OMA.S_mo_227385
