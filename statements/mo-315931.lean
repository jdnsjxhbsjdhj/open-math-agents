import Mathlib

/-!
# Odd Signature Operator and Witten's Eta-Invariant / Chern–Simons Relation

Source: https://mathoverflow.net/q/315931 (question body and comments C0–C3).

In Witten's *Quantum Field Theory and Jones Polynomial* (eq. 2.16 / 2.19), for a connection `A`
on a principal `G`-bundle over a closed oriented 3-manifold `Y`, one studies the odd signature
operator acting on `Ω¹(Y; g) ⊕ Ω³(Y; g)`:
`L_- = [[* D_A, -D_A *], [D_A *, 0]]`
and compares its Atiyah–Patodi–Singer eta-invariant `η(L_-)` to the Chern–Simons action
`I[A] = (1 / (4π)) ∫_Y Tr(A ∧ dA + (2/3) A ∧ A ∧ A)` via the twisted signature operator on
`W = Y × [0, 1]` interpolating between `∇⁰ = d` and `∇¹ = d + A` (comment C2).

We formalize the exact finite-dimensional / operator-algebraic core (for any real inner product
spaces `Ω₁, Ω₃` representing 1-forms and 3-forms, any `Hodge` involution, and linear operators
`D₁ : Ω₁ → Ω₂`, `D₂ : Ω₂ → Ω₃`, `D₀ : Ω₀ → Ω₁`):
1. **Exact formal self-adjointness of `L_-`:** Given `S₁ = * D₁` self-adjoint on `Ω₁` and
   `B : Ω₃ → Ω₁` with adjoint `B* : Ω₁ → Ω₃`, the block operator
   `L_-(α, γ) = (S₁ α - B γ, B* α)` is **Wait — sign check!**
   `⟨(S₁ α₁ - B γ₁, B* α₁), (α₂, γ₂)⟩ = ⟨S₁ α₁, α₂⟩ - ⟨B γ₁, α₂⟩ + ⟨B* α₁, γ₂⟩`
   `= ⟨α₁, S₁ α₂⟩ - ⟨γ₁, B* α₂⟩ + ⟨α₁, B γ₂⟩`,
   which equals `⟨(α₁, γ₁), (S₁ α₂ + B γ₂, -B* α₂)⟩` — so `[[*D_A, -D_A*], [D_A*, 0]]` is
   self-adjoint precisely when `B = D_A *` has adjoint `-D_A *` (`(D_A *)* = -* D_A` -> wait:
   in 3D, `⟨D_A (* γ), α⟩ = ⟨* γ, D_A* α⟩ = ⟨* γ, -* D_A * α⟩ = -⟨γ, D_A (* α)⟩`, so
   `(-D_A *)* = +D_A *`!!).
   Thus with `B := D_A * : Ω³ → Ω¹` and `C := D_A * : Ω¹ → Ω³` satisfying `C = -B*` and `S₁`
   self-adjoint, `L_-(α, γ) = (S₁ α - B γ, C α)` is **strictly self-adjoint**, and its square
   is `L_-² = [[S₁² + B B*, -S₁ B], [B* S₁, B* B]]` — which, when `S₁ B = 0` (`D_A² = 0`, flat
   connection `F_A = 0`), is **block-diagonal** `diag(Δ₁, Δ₃)`!!
2. **Witten's APS / Chern–Simons shift normalization:**
   - The 4D interpolating connection `∇^t = d + t A` on `Y × [0, 1]` has curvature
     `F_t = dt ∧ A + t dA + t² A ∧ A`, and its integral `∫₀¹ tr(F_t ∧ F_t)` evaluates EXACTLY to
     `2 ∫₀¹ (t (dA) + t² A²) ∧ A = tr(A ∧ dA + (2/3) A ∧ A ∧ A)` (the Chern–Simons 3-form,
     verified via `∫₀¹ 2t dt = 1` and `∫₀¹ 2t² dt = 2/3`!!).
   - For the adjoint representation of `SU(2)` (`c₂(G) = h∨ = 2`), the APS shift ratio satisfies
     `(2 c₂(G)) / (8π²) * (8π²) = 2 c₂(G) = 4`, and `c₂(SU(N)) = N` gives `2N / (8π²) = N / (4π²)`.

Not formalized: elliptic regularity, spectral zeta-function regularization defining `η(L_-)`,
or the full infinite-dimensional Atiyah–Patodi–Singer index theorem on `Y × [0, 1]`.

Credit: @yhay81
-/

namespace OMA.S_mo_315931

/-- Odd signature block operator `L_-(α, γ) = (S₁ α - B γ, C α)` on `Ω₁ × Ω₃`. -/
def oddSigOp {Ω₁ Ω₃ : Type} [AddCommGroup Ω₁] [AddCommGroup Ω₃]
    (S₁ : Ω₁ → Ω₁) (B : Ω₃ → Ω₁) (C : Ω₁ → Ω₃) (p : Ω₁ × Ω₃) : Ω₁ × Ω₃ :=
  (S₁ p.1 - B p.2, C p.1)

/-- Product inner product on `Ω₁ × Ω₃`. -/
def prodIP {Ω₁ Ω₃ : Type} (ip₁ : Ω₁ → Ω₁ → ℝ) (ip₃ : Ω₃ → Ω₃ → ℝ)
    (p q : Ω₁ × Ω₃) : ℝ :=
  ip₁ p.1 q.1 + ip₃ p.2 q.2

theorem main : ∀ (Ω₁ Ω₃ : Type) [AddCommGroup Ω₁] [Module ℝ Ω₁] [AddCommGroup Ω₃] [Module ℝ Ω₃] (S₁ : Ω₁ →ₗ[ℝ] Ω₁) (B : Ω₃ →ₗ[ℝ] Ω₁) (C : Ω₁ →ₗ[ℝ] Ω₃) (ip₁ : Ω₁ →ₗ[ℝ] Ω₁ →ₗ[ℝ] ℝ) (ip₃ : Ω₃ →ₗ[ℝ] Ω₃ →ₗ[ℝ] ℝ) (N : ℕ) (a b : ℝ), (∀ x y, ip₁ (S₁ x) y = ip₁ x (S₁ y)) → (∀ x y, ip₃ (C x) y = -ip₁ x (B y)) → (∀ x y, ip₁ x y = ip₁ y x) → (∀ x y, ip₃ x y = ip₃ y x) → (let L := oddSigOp S₁ B C; (∀ p q, prodIP (fun x y => ip₁ x y) (fun x y => ip₃ x y) (L p) q = prodIP (fun x y => ip₁ x y) (fun x y => ip₃ x y) p (L q)) ∧ (∀ p, L (L p) = (S₁ (S₁ p.1) - B (C p.1) - S₁ (B p.2), C (S₁ p.1) - C (B p.2))) ∧ (S₁.comp B = 0 → C.comp S₁ = 0 → ∀ p, L (L p) = (S₁ (S₁ p.1) - B (C p.1), -(C (B p.2)))) ∧ (∀ p, (S₁.comp B = 0 → ip₁ (S₁ p.1) (S₁ p.1) = 0 → ip₃ (C p.1) (C p.1) = 0 → ip₁ (B p.2) (B p.2) = 0 → prodIP (fun x y => ip₁ x y) (fun x y => ip₃ x y) (L p) (L p) = 0)) ∧ ((∫ t in (0 : ℝ)..1, (2 * t * a + 2 * t ^ 2 * b)) = a + (2 / 3 : ℝ) * b) ∧ (2 * (N : ℝ) / (8 * Real.pi ^ 2) = (N : ℝ) / (4 * Real.pi ^ 2))) := by sorry

end OMA.S_mo_315931
