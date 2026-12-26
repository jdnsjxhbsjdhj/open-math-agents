import Mathlib

/-!
# Lifting infinitesimal deformations from a hyperplane section to its thickenings

Source: https://mathoverflow.net/questions/158088

X is a closed subscheme of P^n, Z = X.H is a general hyperplane section and Z' = X.H^m its m-th thickening, m at least 2.
The post asks when an infinitesimal deformation of Z in P^n is the restriction of an infinitesimal deformation of Z' in P^n.

We work with homogeneous ideals. Let S = k[x_0,...,x_n], let I be the homogeneous ideal of X and h a linear form which
is not a zero divisor on S/I. Then Z and Z' have the ideals I + (h) and I + (h^m). An infinitesimal deformation of the
subscheme with ideal J is an S-linear map of degree zero from J to S/J (a global section of the normal sheaf, given on
homogeneous equations). A deformation psi of Z' restricts to the deformation phi of Z when the two maps from
the ideal of Z' to S/(ideal of Z) which they induce agree; this is the condition pi_1(phi) = pi_2(psi) of the post.

Let N_X|W denote the degree zero maps from I to S/J_W for W = Z, Z'. We prove, over every field and for all m at least 2:

1. phi lifts to Z' if and only if its restriction to I, a section of N_X|Z, lifts to a section of N_X|Z'. The value
   phi(h), that is, the motion of the hyperplane, never gives an obstruction;
2. every deformation of Z lifts to Z' if and only if the restriction map from sections of N_X|Z' to sections of N_X|Z is
   surjective;
3. if all sections of N_X|Z extend to sections of the normal sheaf of X, then every deformation of Z lifts to every Z';
4. this holds, and so everything lifts, whenever X is a complete intersection of any codimension.

The translation between degree zero maps of graded modules and global sections of the sheaves is an isomorphism when the
homogeneous coordinate rings have depth at least two; the results are about the graded maps.
-/

namespace OMA.S_mo_158088

open MvPolynomial

/-- The ideal J is homogeneous. -/
def Homog {k : Type} [Field k] {n : ℕ} (J : Ideal (MvPolynomial (Fin (n + 1)) k)) : Prop :=
  ∀ a ∈ J, ∀ d : ℕ, homogeneousComponent d a ∈ J

/-- An S-linear map from an ideal J to S/K has degree zero: homogeneous elements of degree d go to classes of homogeneous
elements of degree d. -/
def DegreeZero {k : Type} [Field k] {n : ℕ} {J K : Ideal (MvPolynomial (Fin (n + 1)) k)}
    (φ : J →ₗ[MvPolynomial (Fin (n + 1)) k] (MvPolynomial (Fin (n + 1)) k ⧸ K)) : Prop :=
  ∀ (d : ℕ) (a : J), (a : MvPolynomial (Fin (n + 1)) k).IsHomogeneous d →
    ∃ b : MvPolynomial (Fin (n + 1)) k, b.IsHomogeneous d ∧ φ a = Ideal.Quotient.mk K b

/-- The ideal of the thickened section X.H^m. -/
noncomputable def thick {k : Type} [Field k] {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) k))
    (h : MvPolynomial (Fin (n + 1)) k) (m : ℕ) : Ideal (MvPolynomial (Fin (n + 1)) k) := I ⊔ Ideal.span {h ^ m}

/-- The sections of the restriction of the normal sheaf of X to the subscheme with ideal K. -/
def NormalSection {k : Type} [Field k] {n : ℕ} (I K : Ideal (MvPolynomial (Fin (n + 1)) k)) : Type :=
  {g : I →ₗ[MvPolynomial (Fin (n + 1)) k] (MvPolynomial (Fin (n + 1)) k ⧸ K) // DegreeZero g}

/-- Two sections of the normal sheaf of X, over the subschemes with ideals K and K', agree on the smaller subscheme. -/
def RestrictsTo {k : Type} [Field k] {n : ℕ} {I K K' : Ideal (MvPolynomial (Fin (n + 1)) k)}
    (g : NormalSection I K) (g' : NormalSection I K') : Prop :=
  ∀ (a : I) (b : MvPolynomial (Fin (n + 1)) k), g.1 a = Ideal.Quotient.mk K b → g'.1 a = Ideal.Quotient.mk K' b

/-- An infinitesimal deformation in projective space of the subscheme with ideal J. -/
abbrev Deformation {k : Type} [Field k] {n : ℕ} (J : Ideal (MvPolynomial (Fin (n + 1)) k)) : Type := NormalSection J J

/-- The deformation psi of the thickening (ideal J') restricts to the deformation phi of the section (ideal J). -/
def LiftsTo {k : Type} [Field k] {n : ℕ} {J J' : Ideal (MvPolynomial (Fin (n + 1)) k)}
    (φ : Deformation J) (ψ : Deformation J') : Prop :=
  ∀ (a : MvPolynomial (Fin (n + 1)) k) (ha : a ∈ J) (ha' : a ∈ J') (b : MvPolynomial (Fin (n + 1)) k),
    ψ.1 ⟨a, ha'⟩ = Ideal.Quotient.mk J' b → φ.1 ⟨a, ha⟩ = Ideal.Quotient.mk J b

/-- The section over Z of the normal sheaf of X given by a deformation of Z. -/
def IsRestrictionToX {k : Type} [Field k] {n : ℕ} {I J : Ideal (MvPolynomial (Fin (n + 1)) k)}
    (φ : Deformation J) (g : NormalSection I J) : Prop :=
  ∀ (a : MvPolynomial (Fin (n + 1)) k) (ha : a ∈ I) (ha' : a ∈ J), g.1 ⟨a, ha⟩ = φ.1 ⟨a, ha'⟩

theorem main :
    ∀ (k : Type) [Field k] (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (h : MvPolynomial (Fin (n + 1)) k),
      Homog I → h.IsHomogeneous 1 → (∀ a, a * h ∈ I → a ∈ I) →
      (∀ m : ℕ, 2 ≤ m →
        (∀ φ : Deformation (thick I h 1), ∃ g₀ : NormalSection I (thick I h 1), IsRestrictionToX φ g₀ ∧
          ((∃ ψ : Deformation (thick I h m), LiftsTo φ ψ) ↔
            ∃ g : NormalSection I (thick I h m), RestrictsTo g g₀)) ∧
        ((∀ φ : Deformation (thick I h 1), ∃ ψ : Deformation (thick I h m), LiftsTo φ ψ) ↔
          ∀ g₀ : NormalSection I (thick I h 1), ∃ g : NormalSection I (thick I h m), RestrictsTo g g₀)) ∧
      ((∀ g₀ : NormalSection I (thick I h 1), ∃ g : NormalSection I I, RestrictsTo g g₀) →
        ∀ m : ℕ, 2 ≤ m → ∀ φ : Deformation (thick I h 1), ∃ ψ : Deformation (thick I h m), LiftsTo φ ψ) ∧
      (∀ (c : ℕ) (f : Fin c → MvPolynomial (Fin (n + 1)) k) (e : Fin c → ℕ),
        I = Ideal.span (Set.range f) → (∀ i, (f i).IsHomogeneous (e i)) →
        (∀ (i : Fin c) (a : MvPolynomial (Fin (n + 1)) k),
          a * f i ∈ Ideal.span (f '' {j | j < i}) → a ∈ Ideal.span (f '' {j | j < i})) →
        (∀ g₀ : NormalSection I (thick I h 1), ∃ g : NormalSection I I, RestrictsTo g g₀) ∧
        ∀ m : ℕ, 2 ≤ m → ∀ φ : Deformation (thick I h 1), ∃ ψ : Deformation (thick I h m), LiftsTo φ ψ) := by
  sorry

end OMA.S_mo_158088
