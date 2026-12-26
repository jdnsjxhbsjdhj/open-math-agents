import Mathlib

/- Lattice polarised mirror symmetry for abelian surfaces. The second cohomology of an abelian surface is three copies of the hyperbolic plane U, with form B. For a polarisation lattice M of rank r, the Dolgachev recipe asks for a splitting of the orthogonal complement of M as U plus a mirror lattice N. For M of rank 1, 2, 3 such splittings are given explicitly: M = span of a class of square 2n has N = U plus a class of square minus 2n, M = U has N = U, and M = U plus a class of square minus 2n has N spanned by a class of square 2n. So the mirror of rank r has rank 4 - r. For the rank 4 example the complement is positive definite and no copy of U fits. The last clause treats Shioda Inose surfaces: adding an orthogonal nondegenerate summand E to the lattice and to M leaves the orthogonal complement unchanged, so the K3 mirror of the Shioda Inose surface is polarised by the rank 4 - r lattice N. -/
namespace OMA.S_mo_187542

def B (v w : Fin 6 → ℤ) : ℤ :=
  v 0 * w 1 + v 1 * w 0 + v 2 * w 3 + v 3 * w 2 + v 4 * w 5 + v 5 * w 4

def hyp (a b : Fin 2 → ℤ) : ℤ := a 0 * b 1 + a 1 * b 0

def Orth (S : Set (Fin 6 → ℤ)) : Set (Fin 6 → ℤ) := {v | ∀ m ∈ S, B m v = 0}

def M1 (n : ℤ) : Set (Fin 6 → ℤ) := {![1, n, 0, 0, 0, 0]}

def M2 : Set (Fin 6 → ℤ) := {![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0]}

def M3 (n : ℤ) : Set (Fin 6 → ℤ) :=
  {![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, -n, 0, 0]}

def Splits (S : Set (Fin 6 → ℤ)) {r : ℕ} (C : (Fin r → ℤ) → (Fin r → ℤ) → ℤ) : Prop :=
  ∃ f : ((Fin 2 → ℤ) × (Fin r → ℤ)) →ₗ[ℤ] (Fin 6 → ℤ),
    Function.Injective f ∧ Set.range f = Orth S ∧
      ∀ x y, B (f x) (f y) = hyp x.1 y.1 + C x.2 y.2

theorem main :
    (∀ n : ℤ, Splits (M1 n) (r := 3) (fun a b => hyp ![a 0, a 1] ![b 0, b 1] - 2 * n * a 2 * b 2)) ∧
    Splits M2 (r := 2) hyp ∧
    (∀ n : ℤ, Splits (M3 n) (r := 1) (fun a b => 2 * n * a 0 * b 0)) ∧
    (∀ n m : ℤ, 0 < n → 0 < m →
      ∀ v ∈ Orth (M3 n ∪ {![0, 0, 0, 0, 1, -m]}), B v v = 0 → v = 0) ∧
    (∀ (E : Type) [AddCommGroup E] (β : E → E → ℤ), (∀ e, β 0 e = 0) → (∀ e, β e 0 = 0) →
      (∀ e, (∀ x, β x e = 0) → e = 0) →
      ∀ S : Set (Fin 6 → ℤ),
        {p : (Fin 6 → ℤ) × E | ∀ m ∈ S, ∀ x : E, B m p.1 + β x p.2 = 0} =
          {p | p.1 ∈ Orth S ∧ p.2 = 0} ∨ S = ∅) := by
  sorry

end OMA.S_mo_187542
