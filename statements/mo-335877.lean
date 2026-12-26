import Mathlib

/-!
# Iterated Frobenius `F^e` in Characteristic `p`: Degree Scaling and Factorization

Source: https://mathoverflow.net/questions/335877 (question body asking for a
smooth projective surface fibration `f : X → C` over a DVR whose special fiber
`f_k` factors through an iterate of the `k`-linear Frobenius `F^e : C_k → C_k`).

For any prime `p : ℕ` (`[Fact p.Prime]`), commutative ring `R` with `CharP R p`,
and `e : ℕ`, this statement formalizes the exact algebraic properties of the
`e`-th Frobenius iterate `F^e = (frobenius R p) ^ e`:
1. **Explicit formula and factorization:** for every `x : R`,
   `((frobenius R p) ^ e) x = x ^ (p ^ e)`, and whenever `1 ≤ e`,
   `(frobenius R p) ^ e = (frobenius R p).comp ((frobenius R p) ^ (e - 1))`.
2. **Degree scaling on `Polynomial R`:** for any polynomial `g : Polynomial R`,
   `(g ^ (p ^ e)).natDegree = p ^ e * g.natDegree`, and whenever `1 ≤ e`,
   `Polynomial.derivative (g ^ (p ^ e)) = 0` (so any morphism factoring through
   `F^e` with `e ≥ 1` has identically vanishing differential!).
3. **Multiplicativity of degree in a factorization `g = h ^ (p ^ e)`:** if
   `g = h ^ (p ^ e)` with `h ∈ Polynomial R`, then `p ^ e ∣ g.natDegree`
   (and for `1 ≤ e`, `Polynomial.derivative g = 0`).

What is not formalized: smooth projective fibrations over DVRs with `f_* 𝒪_X = 𝒪_C`
whose special fiber factors through `F^e`.

Credit: @yhay81
-/

namespace OMA.S_mo_335877

theorem main : ∀ (p : ℕ) [Fact (Nat.Prime p)] (R : Type) [CommRing R] [IsReduced R] [CharP R p], (∀ (e : ℕ) (x : R), ((frobenius R p) ^ e) x = x ^ (p ^ e)) ∧ (∀ (e : ℕ), 1 ≤ e → (frobenius R p) ^ e = (frobenius R p).comp ((frobenius R p) ^ (e - 1))) ∧ (∀ (e : ℕ) (g : Polynomial R), (g ^ (p ^ e)).natDegree = p ^ e * g.natDegree ∧ (1 ≤ e → Polynomial.derivative (g ^ (p ^ e)) = 0)) ∧ (∀ (e : ℕ) (g h : Polynomial R), g = h ^ (p ^ e) → p ^ e ∣ g.natDegree ∧ (1 ≤ e → Polynomial.derivative g = 0)) := by sorry

end OMA.S_mo_335877
