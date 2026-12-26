import Mathlib

namespace OMA.S_mo_378105

open MvPolynomial

variable (k : Type) [Field k]

abbrev A := MvPolynomial (Fin 2) k

/- Vanishing of the first Koszul homology of the pair (f, g). -/
def H1Vanishes (f g : A k) : Prop := ∀ a b : A k, a * f = b * g → ∃ c, a = c * g ∧ b = c * f

/- The ideal of the fat point of length three. -/
noncomputable def fat : Ideal (A k) := Ideal.span {(X 0 : A k) ^ 2, X 0 * X 1, (X 1 : A k) ^ 2}

theorem main :
    ∀ (k : Type) [Field k],
      (∀ f g : A k, FiniteDimensional k (A k ⧸ Ideal.span {f, g}) →
        H1Vanishes k f g ∧ (∀ c : A k, c * g = 0 → c * f = 0 → c = 0)) ∧
      (∀ f g h : A k, g ≠ 0 → h ∣ f → h ∣ g → ¬ IsUnit h → ¬ H1Vanishes k f g) ∧
      ¬ FiniteDimensional k (A k ⧸ Ideal.span {(X 0 : A k), X 0}) ∧
      FiniteDimensional k (A k ⧸ fat k) ∧
      (∀ a b : A k, Ideal.span {a, b} ≠ fat k) := by
  sorry

end OMA.S_mo_378105
