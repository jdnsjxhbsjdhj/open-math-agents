import Mathlib

/- Restricted product criterion for an adelic graded piece. For independent local additive groups with integral subgroups, local denominator clearing and integrality away from finitely many indices are equivalent to one positive common denominator, assuming each fixed denominator is a unit almost everywhere. No rational cohomology algebra is constructed. -/
namespace OMA.S_mo_328053

theorem main : ∀ (I : Type) (V : I → Type) [∀ i, AddCommGroup (V i)]
    (L : ∀ i, AddSubgroup (V i)) (x : ∀ i, V i),
    (∀ i, ∃ n : ℕ, n ≠ 0 ∧ n • x i ∈ L i) →
    (∀ n : ℕ, n ≠ 0 → ∃ S : Finset I, ∀ i ∉ S, n • x i ∈ L i → x i ∈ L i) →
    ((∃ S : Finset I, ∀ i ∉ S, x i ∈ L i) ↔
      ∃ n : ℕ, n ≠ 0 ∧ ∀ i, n • x i ∈ L i) := by
  sorry

end OMA.S_mo_328053
