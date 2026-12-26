import Mathlib

/- Local algebra of second order operators behind the map from quadratic symbols to deformations. An operator is a double sum of a i j d i d j plus first order and zeroth order terms, over a commutative ring with commuting derivations and coordinates. Changing the trivialisation of the line bundle by a unit g changes the first order part by twice the contraction of the symbol with the logarithmic derivative of g, which is the cup product with the first Chern class. The formal adjoint keeps the symbol, and for every symbol there is a self adjoint lift, unique up to order zero terms. So on the half canonical bundle local lifts chosen self adjoint differ by functions and their first order symbol cocycle vanishes. Sheaf cohomology and the coordinate invariance of the adjoint are not formalised. -/
namespace OMA.S_mo_287168

variable {A : Type} [CommRing A] {n : ℕ}

def op (δ : Fin n → Derivation ℤ A A) (a : Fin n → Fin n → A) (b : Fin n → A) (c f : A) : A :=
  (∑ i, ∑ j, a i j * δ i (δ j f)) + (∑ i, b i * δ i f) + c * f

def adj (δ : Fin n → Derivation ℤ A A) (a : Fin n → Fin n → A) (b : Fin n → A) (c f : A) : A :=
  (∑ i, ∑ j, δ i (δ j (a i j * f))) - (∑ i, δ i (b i * f)) + c * f

theorem main : ∀ (A : Type) [CommRing A] (n : ℕ) (δ : Fin n → Derivation ℤ A A) (x : Fin n → A),
    (∀ i j f, δ i (δ j f) = δ j (δ i f)) → (∀ i j, δ i (x j) = if i = j then 1 else 0) →
    IsUnit (2 : A) →
    ∀ (a : Fin n → Fin n → A), (∀ i j, a i j = a j i) →
    (∀ (g : Aˣ) (b : Fin n → A) (c : A), ∃ c' : A, ∀ f : A,
      (↑g⁻¹ : A) * op δ a b c (g * f) =
        op δ a (fun i => b i + 2 * ∑ j, a i j * ((↑g⁻¹ : A) * δ j g)) c' f) ∧
    (∀ (b : Fin n → A) (c f : A),
      adj δ a b c f = op δ a (fun i => 2 * (∑ j, δ j (a i j)) - b i)
        ((∑ i, ∑ j, δ i (δ j (a i j))) - (∑ i, δ i (b i)) + c) f) ∧
    (∀ (b : Fin n → A) (c : A), (∀ f, adj δ a b c f = op δ a b c f) ↔
      ∀ i, b i = ∑ j, δ j (a i j)) ∧
    (∀ (b b' : Fin n → A) (c c' : A), (∀ f, adj δ a b c f = op δ a b c f) →
      (∀ f, adj δ a b' c' f = op δ a b' c' f) →
      b = b' ∧ ∀ f, op δ a b c f - op δ a b' c' f = (c - c') * f) := by
  sorry

end OMA.S_mo_287168
