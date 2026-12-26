import Mathlib

/-!
# The Height-`h` Lubin–Tate `p`-Series in Characteristic `p`

Source: https://mathoverflow.net/questions/499494 (question body on the
universal deformation formal group law of height `h` on Lubin–Tate space
`LT_h`, whose `p`-series is `f(x) = p x + u₁ x^p + ⋯ + u_{h-1} x^{p^{h-1}} + x^{p^h}`).

For any prime `p : ℕ` (`[Fact p.Prime]`), height `h : ℕ` (`1 ≤ h`),
commutative ring `R`, and coordinates `u : Fin h → R`, define the polynomial
`f := Polynomial.C (p : R) * Polynomial.X + (∑ i : Fin h, if i.val = 0 then 0 else Polynomial.C (u i) * Polynomial.X ^ (p ^ i.val)) + Polynomial.X ^ (p ^ h)`.
This statement formalizes:
1. **Additivity modulo `p`:** whenever `CharP R p`, the evaluation map
   `x ↦ f.eval x` is strictly additive (`f.eval (x + y) = f.eval x + f.eval y`)
   and vanishes at `0` (`f.eval 0 = 0`).
2. **Vanishing derivative modulo `p`:** whenever `CharP R p`,
   `Polynomial.derivative f = 0` identically (so `f` is purely inseparable!).
3. **Monic of exact degree `p ^ h`:** over any nontrivial commutative ring
   `R` (`[Nontrivial R]`), `f.natDegree = p ^ h` and `f.Monic` (so `f` defines
   a finite flat `p`-torsion group scheme of rank `p ^ h`!).

What is not formalized: Dieudonné crystals `𝔻(G_x ⊗ 𝒪_K / p)` or the
rigid-analytic open unit ball `LT_{h, η}`.

Credit: @yhay81
-/

namespace OMA.S_mo_499494

theorem main : ∀ (p h : ℕ) [Fact (Nat.Prime p)] (R : Type) [CommRing R] (u : Fin h → R), 1 ≤ h → let f : Polynomial R := Polynomial.C (p : R) * Polynomial.X + (∑ i : Fin h, if i.val = 0 then 0 else Polynomial.C (u i) * Polynomial.X ^ (p ^ i.val)) + Polynomial.X ^ (p ^ h); (CharP R p → (∀ x y : R, f.eval (x + y) = f.eval x + f.eval y) ∧ f.eval 0 = 0 ∧ Polynomial.derivative f = 0) ∧ (Nontrivial R → f.natDegree = p ^ h ∧ f.Monic) := by sorry

end OMA.S_mo_499494
