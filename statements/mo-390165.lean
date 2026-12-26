import Mathlib

namespace OMA.S_mo_390165

/- For a finite abelian class group model with prime-order Galois action and trivial product of conjugates, coprimality with the degree forces class number congruent to one modulo the degree. This isolates a cyclic obstruction only. No density statement or non-Galois extension is treated. -/

theorem main : ∀ (p : ℕ) [Fact p.Prime] (G A : Type) [Group G] [Fintype G]
    [CommGroup A] [Finite A] [MulDistribMulAction G A],
    Fintype.card G = p → Nat.Coprime p (Nat.card A) →
    (∀ x : A, ∏ g : G, g • x = 1) → Nat.card A ≡ 1 [MOD p] := by sorry

end OMA.S_mo_390165
