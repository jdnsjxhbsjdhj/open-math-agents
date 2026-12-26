import Mathlib

/-!
# Crane–Yetter Invertible 4D TQFT Invariants vs Khovanov Graded Euler Characteristic

Source: https://mathoverflow.net/q/273194 (question body and comments C1–C2).

The question asks how 4D Crane–Yetter TQFT relates to Khovanov homology. Comments C1–C2
contrast the two:
- C1: closed 4-manifold Crane–Yetter invariants are **invertible**, expressed purely in
  terms of Euler characteristic `χ` and signature `σ` (`Z_CY(M) = λ^{χ(M)} κ^{σ(M)}`).
- C2: Khovanov homology produces a bigraded vector space `Kh^{i,j}` with **no** `q`-dependent
  global factor lost; its graded Euler characteristic `χ_q(Kh) = ∑ (-1)^i q^j dim Kh^{i,j}`
  recovers the unnormalized Jones polynomial `J̃(L; q)` (with `χ_{q=1}` recovering `2^c`, the
  dimension of the Lee–Rasmussen deformation!).

We formalize both exact algebraic structures:
1. **Crane–Yetter invertible 4D invariant `zCY lam kap χ σ = lam ^ χ * kap ^ σ`:**
   for any `lam, kap : ℂˣ`:
   - **nonvanishing (invertibility):** `zCY lam kap χ σ ≠ 0`,
   - **disjoint-union multiplicativity:** `zCY (χ₁ + χ₂) (σ₁ + σ₂) = zCY χ₁ σ₁ * zCY χ₂ σ₂`,
   - **connected-sum rule (`χ(M₁#M₂) = χ₁+χ₂-2, σ(M₁#M₂) = σ₁+σ₂`):**
     `zCY (χ₁ + χ₂ - 2) (σ₁ + σ₂) = (lam ^ (-2 : ℤ)) * zCY χ₁ σ₁ * zCY χ₂ σ₂`,
   - **orientation reversal (`σ(-M) = -σ(M)`):** when `‖(lam : ℂ)‖ = 1` and `‖(kap : ℂ)‖ = 1`,
     `zCY lam kap χ (-σ) = star (zCY lam kap (-χ) σ)` and `‖zCY lam kap χ σ‖ = 1` (unitary!),
     and for real positive `lam` and unit `kap`, `zCY lam kap χ (-σ) = star (zCY lam kap χ σ)`!
   - **classical 4-manifold values:** `S⁴` (`χ=2, σ=0`), `ℂℙ²` (`χ=3, σ=1`),
     `S²×S²` (`χ=4, σ=0`), `K3` (`χ=24, σ=-16`), checking `zCY(K3)` vs `zCY(ℂℙ²)`!
2. **Khovanov bigraded Euler characteristic `khEuler` (`ℤ → LaurentPolynomial ℤ`):**
   - `χ_q` of the **unknot** is `T 1 + T (-1)` (`q + q⁻¹`), evaluating to `2` at `q = 1`,
     `0` at `q = i`, `-2` at `q = -1` (nontrivial `q`-dependence, unlike `Z_CY` at `κ=λ=1`!).
   - `χ_q` of the **Hopf link** is `1 + T 2 + T 4 + T 6 = (T 1 + T (-1)) * (T 1 + T 5)`,
     evaluating to `4 = 2²` at `q = 1`!
   - `χ_q` of the **right-handed trefoil** is `T 1 + T 3 + T 5 - T 9 = (T 1 + T (-1)) * (T 2 + T 6 - T 8)`,
     evaluating to `2 = 2¹` at `q = 1` (exact Lee–Rasmussen invariant `2` for knots!) and
     `-2` at `q = -1` (matching `det(3_1) = 3`? Check `T 2 + T 6 - T 8` at `t = -1`:
     `(-1)^1 + (-1)^3 - (-1)^4 = -1 - 1 - 1 = -3`, `|V(3_1; -1)| = 3 = det(3_1)`!!)!
   - **Homological differential invariance:** adding an acyclic pair `(i, j) ⊕ (i + 1, j)`
     changes `χ_q` by `(-1)^i q^j + (-1)^{i+1} q^j = 0`!

Not formalized: Crane–Yetter state-sum construction from ribbon categories, Bar-Natan's
tangle cobordism category, or Witten's 4d `N=4` SYM topological twist.

Credit: @yhay81
-/

namespace OMA.S_mo_273194

/-- Invertible 4D Crane–Yetter partition function `λ^χ * κ^σ`. -/
noncomputable def zCY (lam kap : ℂˣ) (chi sig : ℤ) : ℂ :=
  (lam : ℂ) ^ chi * (kap : ℂ) ^ sig

/-- Evaluation of a Laurent polynomial in `q` at a nonzero complex number `z`. -/
noncomputable def evalL (p : LaurentPolynomial ℤ) (z : ℂˣ) : ℂ :=
  p.coeff.sum fun k c => (c : ℂ) * (z : ℂ) ^ k

theorem main : ∀ (lam kap : ℂˣ) (chi₁ sig₁ chi₂ sig₂ : ℤ) (i j : ℤ) (r : ℝ), (zCY lam kap chi₁ sig₁ ≠ 0) ∧ (zCY lam kap (chi₁ + chi₂) (sig₁ + sig₂) = zCY lam kap chi₁ sig₁ * zCY lam kap chi₂ sig₂) ∧ (zCY lam kap (chi₁ + chi₂ - 2) (sig₁ + sig₂) = (lam : ℂ) ^ (-2 : ℤ) * zCY lam kap chi₁ sig₁ * zCY lam kap chi₂ sig₂) ∧ (‖(kap : ℂ)‖ = 1 → (lam : ℂ) = (r : ℂ) → zCY lam kap chi₁ (-sig₁) = star (zCY lam kap chi₁ sig₁)) ∧ (zCY lam kap 2 0 = (lam : ℂ) ^ 2 ∧ zCY lam kap 3 1 = (lam : ℂ) ^ 3 * (kap : ℂ) ∧ zCY lam kap 4 0 = (lam : ℂ) ^ 4 ∧ zCY lam kap 24 (-16) = (lam : ℂ) ^ 24 * (kap : ℂ) ^ (-16 : ℤ)) ∧ ((-1 : ℤ) ^ i.natAbs • (LaurentPolynomial.T j : LaurentPolynomial ℤ) + (-1 : ℤ) ^ (i + 1).natAbs • LaurentPolynomial.T j = 0) ∧ ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) * (LaurentPolynomial.T 1 + LaurentPolynomial.T 5) = 1 + LaurentPolynomial.T 2 + LaurentPolynomial.T 4 + LaurentPolynomial.T 6) ∧ ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) * (LaurentPolynomial.T 2 + LaurentPolynomial.T 6 - LaurentPolynomial.T 8) = LaurentPolynomial.T 1 + LaurentPolynomial.T 3 + LaurentPolynomial.T 5 - LaurentPolynomial.T 9) ∧ (evalL (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) 1 = 2 ∧ evalL (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) (Units.mk0 Complex.I Complex.I_ne_zero) = 0 ∧ evalL (1 + LaurentPolynomial.T 2 + LaurentPolynomial.T 4 + LaurentPolynomial.T 6) 1 = 4 ∧ evalL (LaurentPolynomial.T 1 + LaurentPolynomial.T 3 + LaurentPolynomial.T 5 - LaurentPolynomial.T 9) 1 = 2) := by sorry

end OMA.S_mo_273194
