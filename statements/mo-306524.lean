import Mathlib

/-!
# p-Kazhdan-Lusztig combinatorics for two columns: where the characteristic p answer leaves the classical one

Source: https://mathoverflow.net/questions/306524
Credit: @Kay0k1

The post asks for which partitions the tilting characters T(μ), for all μ below λ, are given by ordinary Kazhdan-Lusztig
polynomials, whether being in the first p²-alcove is necessary for this, and how deep into that alcove one can go.
main answers this for partitions with at most two columns, that is for SL₂, where all characters are known.

* weyl n is the character of the Weyl module of highest weight n, a Laurent polynomial.
* small p r is the character of the tilting module of highest weight p - 1 + r, for r < p.
* tilt p n is the character of the indecomposable tilting module T(n) in characteristic p, given by the tensor product
  theorem of Donkin: T(p - 1 + r + p b) is T(p - 1 + r) tensored with the Frobenius twist of T(b).
* quant p n is the character of the tilting module of the quantum group at a p-th root of unity in characteristic 0.  There the
  second factor is the twist of a Weyl module.  This is the character given by the ordinary Kazhdan-Lusztig polynomials.

The two formulas of the last items are taken as definitions.
-/

namespace OMA.S_mo_306524

open LaurentPolynomial

/-- The Weyl character of highest weight n. -/
noncomputable def weyl (n : ℕ) : ℤ[T;T⁻¹] :=
  ∑ i ∈ Finset.range (n + 1), T ((n : ℤ) - 2 * (i : ℤ))

/-- The Frobenius twist, which sends T to its p-th power. -/
noncomputable def frob (p : ℕ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (p : ℤ))

/-- The tilting character of highest weight p - 1 + r, for r < p. -/
noncomputable def small (p r : ℕ) : ℤ[T;T⁻¹] :=
  if r = 0 then weyl (p - 1) else weyl (p - 1 + r) + weyl (p - 1 - r)

/-- The tilting character of highest weight n in characteristic p. -/
noncomputable def tilt (p n : ℕ) : ℤ[T;T⁻¹] :=
  if h : n < p ∨ p < 2 then weyl n
  else small p ((n + 1) % p) * frob p (tilt p ((n + 1) / p - 1))
termination_by n
decreasing_by
  have h1 : (n + 1) / p < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
  omega

/-- The tilting character of highest weight n for the quantum group at a p-th root of unity. -/
noncomputable def quant (p n : ℕ) : ℤ[T;T⁻¹] :=
  if n < p then weyl n else small p ((n + 1) % p) * frob p (weyl ((n + 1) / p - 1))

theorem main :
    ∀ p : ℕ, p.Prime →
      -- one weight: the characters agree if and only if only the top and the last p-adic digit of n + 1 are not zero
      (∀ n, tilt p n = quant p n ↔ ∃ c k r, c < p ∧ 1 ≤ k ∧ r < p ∧ n + 1 = c * p ^ k + r) ∧
      -- all weights below n: the characters agree if and only if n < p ^ 2 + p - 1
      (∀ n, (∀ m ≤ n, tilt p m = quant p m) ↔ n < p ^ 2 + p - 1) ∧
      -- the first weight where they differ
      quant p (p ^ 2 + p - 1) = weyl (p ^ 2 + p - 1) ∧
      tilt p (p ^ 2 + p - 1) = weyl (p ^ 2 + p - 1) + weyl (p ^ 2 - p - 1) := by
  sorry

end OMA.S_mo_306524
