import Mathlib

/-!
# Frobenius Linearity and Finite-Field Power Sums for the Goss Zeta Function

Source: https://mathoverflow.net/questions/469858 (question body on Goss's
function-field analytic zeta function, whose building blocks are the
characteristic-`p` power sums `S_d(k) = ∑_{deg f = d, monic} f^{-k}`).

This statement formalizes two exact characteristic-`p` pillars:
1. **Frobenius power-sum identity:** in any commutative ring `R` of prime
   characteristic `p` (`CharP R p`), for any finite set `s : Finset ι`, function
   `f : ι → R`, and `m : ℕ`,
   `(∑ x ∈ s, f x) ^ (p ^ m) = ∑ x ∈ s, (f x) ^ (p ^ m)` (in particular for
   `f(a) = a ^ (-k)`, `S_d(k * p^m) = S_d(k)^(p^m)`).
2. **Carlitz–Goss finite-field power-sum lemma:** for every finite field `F`
   of cardinality `q = Fintype.card F` and every `k : ℕ` with `1 ≤ k`:
   - if `¬ (q - 1) ∣ k`, then `∑ c : F, c ^ k = 0`;
   - if `k = q - 1`, then `∑ c : F, c ^ (q - 1) = -1`.

What is not formalized: the full Goss zeta function on `S_∞ = C_∞ˣ × ℤ_p`,
special values at negative integers, or Goss `L`-series.

Credit: @yhay81
-/

namespace OMA.S_mo_469858

theorem main : (∀ (R ι : Type) [CommRing R] (p : ℕ) [CharP R p] (s : Finset ι) (f : ι → R) (m : ℕ), Nat.Prime p → (∑ x ∈ s, f x) ^ (p ^ m) = ∑ x ∈ s, (f x) ^ (p ^ m)) ∧ (∀ (F : Type) [Field F] [Fintype F] (k : ℕ), 1 ≤ k → (¬ (Fintype.card F - 1) ∣ k → (∑ c : F, c ^ k) = 0) ∧ (∑ c : F, c ^ (Fintype.card F - 1)) = -1) := by sorry

end OMA.S_mo_469858
