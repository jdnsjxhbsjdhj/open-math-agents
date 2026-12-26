import Mathlib

/- Degree one rational cohomology of the pure braid group of a closed surface of genus g on n strands, computed in the Kriz-Totaro (Bezrukavnikov) rational model, which is taken as the definition and not derived here. The model gives H^1 as H^1 of the n-fold product plus the kernel of the differential sending each generator G_ij to the class of the diagonal in H^2 of the product. For positive genus the diagonal classes are independent and the first Betti number is 2gn. For the sphere and n at least 3 the kernel is the cycle space of the complete graph and the first Betti number is n(n-3)/2. -/
namespace OMA.S_mo_509837

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/- Basis of H^2 of the n-fold product: a fibre class for each factor, and for each pair of factors the products of two degree one classes (handle index, a or b type). -/
abbrev Basis2 (n g : ℕ) := Fin n ⊕ (Pair n × (Fin g × Bool) × (Fin g × Bool))

/- Kunneth expansion of the diagonal class of factors i < j: w_i + w_j + sum over handles of (a_i b_j - b_i a_j). -/
def diag (n g : ℕ) (p : Pair n) : Basis2 n g → ℚ
  | Sum.inl i => if i = p.1.1 ∨ i = p.1.2 then 1 else 0
  | Sum.inr (q, x, y) =>
      if q = p ∧ x.1 = y.1 then
        (if x.2 = false ∧ y.2 = true then 1 else if x.2 = true ∧ y.2 = false then -1 else 0)
      else 0

def differential (n g : ℕ) : (Pair n → ℚ) →ₗ[ℚ] (Basis2 n g → ℚ) :=
  Fintype.linearCombination ℚ (diag n g)

abbrev modelH1 (n g : ℕ) := (Fin n × Fin g × Bool → ℚ) × LinearMap.ker (differential n g)

theorem main :
    (∀ n g : ℕ, 0 < g →
      Function.Injective (differential n g) ∧ Module.finrank ℚ (modelH1 n g) = 2 * g * n) ∧
    (∀ n : ℕ, 3 ≤ n → 2 * Module.finrank ℚ (modelH1 n 0) = n * (n - 3)) := by
  sorry

end OMA.S_mo_509837
