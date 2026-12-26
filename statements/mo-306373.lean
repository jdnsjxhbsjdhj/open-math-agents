import Mathlib

/-!
# Obstruction Bundle Chern Class and Constant-Map Invariant on `M̄_{1,n}(ℙ², d)`

Source: https://mathoverflow.net/questions/306373 (question body on the virtual
fundamental class and obstruction bundle `R¹π_* f^* T_{ℙ²}` on `M̄_{1,n}(ℙ², d)`,
in particular `n = 1, d = 0`).

1. Expected (virtual) dimension of `M̄_{g,n}(ℙ^r, d)`:
   `vdim(r, g, d, n) = (r - 3)(1 - g) + (r + 1) d + n`. For `ℙ²` (`r = 2`) and
   `g = 1`, `vdim = 3d + n`. For `d = 0, n ≥ 1`, the actual dimension of
   `M̄_{1,n} × ℙ²` is `n + 2`, so the obstruction bundle has rank `e = 2`.
2. Splitting principle identity in any commutative ring `R`: for a rank-`2`
   bundle `E` with Chern roots `r₁, r₂` (`c₁ = r₁ + r₂`, `c₂ = r₁ r₂`) twisted
   by a line bundle `L` with `c₁(L) = -λ`,
   `c₂(L ⊗ E) = (r₁ - λ)(r₂ - λ) = c₂ - λ c₁ + λ²`.
   For `L = ℍ^*` (`c₁(ℍ) = λ₁`) and `E = ev^* T_{ℙ²}` (`c₁ = 3H, c₂ = 3H²`),
   this gives `c₂(R¹π_* f^* T_{ℙ²}) = 3H² - 3λ₁ H + λ₁²`.
3. Constant-map genus-`1` Gromov–Witten invariant on `M̄_{1,1} × ℙ²`: modeling
   `H^*(M̄_{1,1} × ℙ²; ℚ) = ℚ[H, λ₁] / (H³, λ₁²)` with integral
   `∫(a₂₁ H² λ₁) = a₂₁ / 24` (from `∫_{M̄_{1,1}} λ₁ = 1/24`), integrating
   `c₂(ℍ^* ⊗ ev^* T_{ℙ²}) = 3H² - 3λ₁ H + λ₁²` yields `⟨H⟩_{1,0} = -1/8`,
   `⟨1⟩_{1,0} = 0`, and `⟨H²⟩_{1,0} = 0`.

What is not formalized: constructing the moduli stack `M̄_{1,n}(ℙ², d)` or
proving Behrend–Fantechi's virtual fundamental class theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_306373

theorem main : ∀ (d n : ℕ), let vdim : ℕ → ℤ → ℕ → ℕ → ℤ := fun r g d n ↦ ((r : ℤ) - 3) * (1 - g) + ((r : ℤ) + 1) * (d : ℤ) + (n : ℤ); vdim 2 1 d n = 3 * (d : ℤ) + (n : ℤ) ∧ (1 ≤ n → ((3 * (1 : ℤ) - 3 + n) + 2) - vdim 2 1 0 n = 2) ∧ (∀ (R : Type) [CommRing R] (r₁ r₂ lam : R), (r₁ - lam) * (r₂ - lam) = r₁ * r₂ - lam * (r₁ + r₂) + lam ^ 2) ∧ (let int : (Fin 3 → Fin 2 → ℚ) → ℚ := fun c ↦ c 2 1 / 24; let mul : (Fin 3 → Fin 2 → ℚ) → (Fin 3 → Fin 2 → ℚ) → (Fin 3 → Fin 2 → ℚ) := fun a b i j ↦ ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, if i₁.val + i₂.val = i.val ∧ j₁.val + j₂.val = j.val then a i₁ j₁ * b i₂ j₂ else 0; let obs : Fin 3 → Fin 2 → ℚ := fun i j ↦ if i.val = 2 ∧ j.val = 0 then 3 else if i.val = 1 ∧ j.val = 1 then -3 else 0; let one : Fin 3 → Fin 2 → ℚ := fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0; let H : Fin 3 → Fin 2 → ℚ := fun i j ↦ if i.val = 1 ∧ j.val = 0 then 1 else 0; let H2 : Fin 3 → Fin 2 → ℚ := fun i j ↦ if i.val = 2 ∧ j.val = 0 then 1 else 0; int (mul obs one) = 0 ∧ int (mul obs H) = -1 / 8 ∧ int (mul obs H2) = 0) := by sorry

end OMA.S_mo_306373
