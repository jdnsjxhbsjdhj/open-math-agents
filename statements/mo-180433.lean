import Mathlib

/-!
# Intersection Pairing on Heegaard Surfaces and Triply Periodic Domains

Source: https://mathoverflow.net/q/180433 (question body).

The question asks for an explicit combinatorial description of the dual spider
number in Heegaard Floer homology (Ozsvath-Szabo, holomorphic triangles), which
combines intersection numbers of arcs connecting `g` basepoints to triangle
corners with translates of the attaching curves `α, β, γ` and a triply periodic
domain on a genus-`g` surface.

We formalize the exact algebraic intersection pairing on `H_1(Σ_g; ℤ) ≅ ℤ^{2g}`
that governs algebraic intersection numbers of arcs and periodic domain
boundaries:
1. The standard symplectic intersection form
   `intForm u v = ∑ i : Fin g, (u (inl i) * v (inr i) - u (inr i) * v (inl i))`
   on `Fin g ⊕ Fin g → ℤ` is alternating, skew-symmetric, bilinear, and
   nondegenerate (unimodular: `∀ u, (∀ v, intForm u v = 0) → u = 0`).
2. Additivity over triply periodic boundaries: if `α + β + γ = 0` in `ℤ^{2g}`
   (the homology class of the boundary of a triply periodic domain), then
   `intForm α β = intForm β γ`, `intForm β γ = intForm γ α`, and
   `intForm (α + β + γ) x = 0` for every 1-chain class `x`.
3. Homology invariance of intersection counts: shifting a dual arc class `x`
   by any class `b` orthogonal to `α, β, γ` leaves all three intersection
   numbers unchanged.
4. Explicit genus-`1` torus triple `(α, β, γ) = ((1, 0), (0, 1), (-1, -1))`:
   `α + β + γ = 0` and all three cyclic intersection numbers equal `1`.

Not stated: holomorphic triangle moduli spaces, `Sym^g(Σ_g)`, Maslov indices,
and the full geometric dual spider number formula of Ozsvath-Szabo.

Credit: @yhay81
-/

namespace OMA.S_mo_180433

/-- Standard symplectic intersection pairing on `H₁(Σ_g; ℤ) ≅ (Fin g ⊕ Fin g → ℤ)`. -/
def intForm {g : ℕ} (u v : Fin g ⊕ Fin g → ℤ) : ℤ :=
  ∑ i : Fin g, (u (Sum.inl i) * v (Sum.inr i) - u (Sum.inr i) * v (Sum.inl i))

theorem main : (∀ (g : ℕ) (u v : Fin g ⊕ Fin g → ℤ), intForm u u = 0 ∧ intForm v u = -intForm u v ∧ ((∀ w : Fin g ⊕ Fin g → ℤ, intForm u w = 0) → u = 0)) ∧ (∀ (g : ℕ) (u v w : Fin g ⊕ Fin g → ℤ), intForm (u + v) w = intForm u w + intForm v w ∧ intForm u (v + w) = intForm u v + intForm u w) ∧ (∀ (g : ℕ) (α β γ x : Fin g ⊕ Fin g → ℤ), α + β + γ = 0 → intForm α β = intForm β γ ∧ intForm β γ = intForm γ α ∧ intForm (α + β + γ) x = 0) ∧ (∀ (g : ℕ) (α β γ x b : Fin g ⊕ Fin g → ℤ), intForm α b = 0 → intForm β b = 0 → intForm γ b = 0 → intForm α (x + b) = intForm α x ∧ intForm β (x + b) = intForm β x ∧ intForm γ (x + b) = intForm γ x) ∧ (let α : Fin 1 ⊕ Fin 1 → ℤ := Sum.elim (fun _ => 1) (fun _ => 0); let β : Fin 1 ⊕ Fin 1 → ℤ := Sum.elim (fun _ => 0) (fun _ => 1); let γ : Fin 1 ⊕ Fin 1 → ℤ := Sum.elim (fun _ => -1) (fun _ => -1); α + β + γ = 0 ∧ intForm α β = 1 ∧ intForm β γ = 1 ∧ intForm γ α = 1) := by sorry

end OMA.S_mo_180433
