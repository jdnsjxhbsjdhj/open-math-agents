import Mathlib

/-!
# Functorial formality of the de Rham complex descends from C to Q

Source: https://mathoverflow.net/questions/371244

Second question of the post: is there a chain of quasi-isomorphisms, compatible with all maps of
rational projective varieties, between the rational de Rham cohomology and the rational de Rham complex?
Over C Hodge theory provides one (through the kernel of d^c). The theorem below is the descent step, for
the additive structure, for any field extension L / K and any category D of varieties.

F is a diagram on D of cochain complexes over K (rational de Rham complexes); P is another such diagram
(a termwise model of the cohomology diagram, for instance a projective resolution of it in the category
of diagrams). Given a natural chain map between the L-linear extensions that sends rational cohomology
classes to rational ones, there is a natural chain map P → F over K with the same effect on rational
classes, and it is a quasi-isomorphism if the given one is.
-/

open CategoryTheory TensorProduct

namespace OMA.S_mo_371244

/-- Diagrams of cochain complexes of K-vector spaces. -/
abbrev Diag (K : Type) [Field K] (D : Type) [SmallCategory D] :=
  D ⥤ CochainComplex (ModuleCat.{0} K) ℤ

section
variable {K : Type} [Field K] {D : Type} [SmallCategory D]

/-- The degree n term at X. -/
abbrev term (F : Diag K D) (X : D) (n : ℤ) : ModuleCat.{0} K := (F.obj X).X n

/-- The differential over K. -/
abbrev dK (F : Diag K D) (X : D) (i j : ℤ) : term F X i →ₗ[K] term F X j := ((F.obj X).d i j).hom

/-- The transition map of the diagram over K. -/
abbrev trK (F : Diag K D) {X Y : D} (f : X ⟶ Y) (n : ℤ) : term F X n →ₗ[K] term F Y n :=
  ((F.map f).f n).hom

/-- A natural chain map between the scalar extensions to L of two diagrams. -/
structure ExtMap (L : Type) [Field L] [Algebra K L] (P F : Diag K D) where
  app : ∀ X n, L ⊗[K] term P X n →ₗ[L] L ⊗[K] term F X n
  comm : ∀ X i j t, app X j ((dK P X i j).baseChange L t) = (dK F X i j).baseChange L (app X i t)
  nat : ∀ {X Y : D} (f : X ⟶ Y) n t,
    app Y n ((trK P f n).baseChange L t) = (trK F f n).baseChange L (app X n t)

variable {L : Type} [Field L] [Algebra K L] {P F : Diag K D}

/-- The class of the cocycle x is sent to the rational class of y. -/
def SendsTo (Φ : ExtMap L P F) (X : D) (n : ℤ) (x : term P X n) (y : term F X n) : Prop :=
  ∃ u, Φ.app X n (1 ⊗ₜ x) = 1 ⊗ₜ y + (dK F X (n - 1) n).baseChange L u

/-- Every rational class is sent to a rational class. -/
def PreservesRational (Φ : ExtMap L P F) : Prop :=
  ∀ X n x, dK P X n (n + 1) x = 0 → ∃ y, dK F X n (n + 1) y = 0 ∧ SendsTo Φ X n x y

/-- Bijectivity on cohomology over L, spelled out on cocycles. -/
def ExtQuasiIso (Φ : ExtMap L P F) : Prop :=
  (∀ X n z, (dK P X n (n + 1)).baseChange L z = 0 →
    (∃ u, Φ.app X n z = (dK F X (n - 1) n).baseChange L u) →
      ∃ v, z = (dK P X (n - 1) n).baseChange L v) ∧
  (∀ X n w, (dK F X n (n + 1)).baseChange L w = 0 →
    ∃ z u, (dK P X n (n + 1)).baseChange L z = 0 ∧
      w = Φ.app X n z + (dK F X (n - 1) n).baseChange L u)

/-- Bijectivity on cohomology over K, spelled out on cocycles. -/
def RatQuasiIso (φ : P ⟶ F) : Prop :=
  (∀ X n x, dK P X n (n + 1) x = 0 → (∃ u, ((φ.app X).f n).hom x = dK F X (n - 1) n u) →
      ∃ v, x = dK P X (n - 1) n v) ∧
  (∀ X n w, dK F X n (n + 1) w = 0 →
    ∃ x u, dK P X n (n + 1) x = 0 ∧ w = ((φ.app X).f n).hom x + dK F X (n - 1) n u)

end

theorem main :
    ∀ (K L D : Type) [Field K] [Field L] [Algebra K L] [SmallCategory D] (P F : Diag K D)
      (Φ : ExtMap L P F),
      ∃ φ : P ⟶ F,
        (∀ X n x y, SendsTo Φ X n x y →
          ∃ u, ((φ.app X).f n).hom x = y + dK F X (n - 1) n u) ∧
        (PreservesRational Φ → ExtQuasiIso Φ → RatQuasiIso φ) := by
  sorry

end OMA.S_mo_371244
