import Mathlib

/- A Koszul resolution of the D module pushforward of O along the zero section, for a line bundle chart: M is the plane with coordinates x along W and y along the fibre. The Weyl algebra of M is written in its normal form basis x y xi eta, with functions on the left and derivations xi (for d/dx) and eta (for d/dy) on the right. Right multiplication by y sends a symbol f to y f plus the eta derivative of f, and right multiplication by d/dx sends f to f xi. These two operators commute and give an exact sequence 0 to D to D squared to D to C[x, eta] to 0. The last module is the pushforward, spanned by x powers times normal derivatives of the delta function. All terms before it are free over D, hence over O, and the maps commute with left multiplication by functions. -/
namespace OMA.S_mo_91747

open Polynomial

noncomputable section

abbrev B := Polynomial ℂ
abbrev E := Polynomial B
abbrev D := Polynomial (Polynomial E)

instance : CommRing E := inferInstanceAs (CommRing (Polynomial (Polynomial ℂ)))
instance : CommRing (Polynomial E) := Polynomial.commRing
instance : CommRing D := Polynomial.commRing

def dEta : Polynomial E →ₗ[B] Polynomial E :=
  lsum fun n => (monomial n : E →ₗ[E] Polynomial E).restrictScalars B ∘ₗ derivative

def ry0 (g : Polynomial E) : Polynomial E := X * g + dEta g

def Ry (f : D) : D := f.sum fun n g => monomial n (ry0 g)

def Rx (f : D) : D := X * f

def Reta (f : D) : D := C (C X) * f

def Q (f : D) : E := (f.coeff 0).sum fun b c => ((-(derivative : E →ₗ[B] E)) ^ b) c

theorem main :
    (∀ f : D, Ry (Reta f) - Reta (Ry f) = f) ∧
    (∀ f : D, Ry (Rx f) = Rx (Ry f)) ∧
    (∀ f : D, Ry (C X * f) = C X * Ry f) ∧
    (∀ f : D, Ry (C (C (C X)) * f) = C (C (C X)) * Ry f) ∧
    Function.Injective (fun P : D => (Rx P, -Ry P)) ∧
    (∀ A K : D, Ry A + Rx K = 0 ↔ ∃ P : D, A = Rx P ∧ K = -Ry P) ∧
    (∀ f : D, Q f = 0 ↔ ∃ A K : D, f = Ry A + Rx K) ∧
    Function.Surjective Q := by
  sorry

end
end OMA.S_mo_91747
