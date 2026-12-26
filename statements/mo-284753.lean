import Mathlib

/-!
# Weakly holomorphic modular forms as equivariant homogeneous functions on H x C*

Source: https://mathoverflow.net/questions/284753
Credit: @Kay0k1

Let Gamma be a subgroup of SL(2, Z) (not assumed torsion-free). The group SL(2, Z) acts on the
left on H x C* by gamma . (tau, t) = (gamma . tau, j(gamma, tau) * t), where j(gamma, tau) =
c * tau + d is the automorphy factor. We prove that:
1. This formula defines a genuine left group action of SL(2, Z) on H x C*.
2. For any subgroup Gamma <= SL(2, Z) and any integer weight k, the map sending f : H -> C to
   F(tau, t) = t^(-k) * f(tau) is a bijection between functions satisfying the modular
   transformation law f(gamma . tau) = j(gamma, tau)^k * f(tau) and Gamma-invariant functions
   F : H x C* -> C that are homogeneous of weight -k in t (i.e. F(tau, lambda * t) =
   lambda^(-k) * F(tau, t)).
3. At any elliptic (torsion-stabilized) point tau with gamma . tau = tau and gamma in Gamma,
   if j(gamma, tau)^k != 1 then both f(tau) = 0 and F(tau, t) = 0 for all t in C*.

Scope: exact group action, algebraic/equivariant bijection, and elliptic-point vanishing without
assuming Gamma is torsion-free. Holomorphicity, cusp meromorphicity, and the algebraic comparison
with Katz's functorial definition over arbitrary rings are not formalized here.
-/

namespace OMA.S_mo_284753

theorem main :
    ∀ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (k : ℤ),
      let j : Matrix.SpecialLinearGroup (Fin 2) ℤ → UpperHalfPlane → ℂˣ :=
        fun γ τ => Units.mk0 (UpperHalfPlane.denom γ τ) (UpperHalfPlane.denom_ne_zero γ τ)
      let act : Matrix.SpecialLinearGroup (Fin 2) ℤ → UpperHalfPlane × ℂˣ → UpperHalfPlane × ℂˣ :=
        fun γ p => (γ • p.1, j γ p.1 * p.2)
      -- (1) Genuine left group action of SL(2, Z) on H x C*
      (∀ p : UpperHalfPlane × ℂˣ, act 1 p = p) ∧
      (∀ (γ₁ γ₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p : UpperHalfPlane × ℂˣ),
        act (γ₁ * γ₂) p = act γ₁ (act γ₂ p)) ∧
      -- (2) Bijection between weight-k Gamma-modular functions and weight-(-k) homogeneous Gamma-invariant functions
      (let ModF := { f : UpperHalfPlane → ℂ //
          ∀ γ ∈ Γ, ∀ τ : UpperHalfPlane, f (γ • τ) = (j γ τ : ℂ) ^ k * f τ }
       let KatzF := { F : UpperHalfPlane × ℂˣ → ℂ //
          (∀ γ ∈ Γ, ∀ p : UpperHalfPlane × ℂˣ, F (act γ p) = F p) ∧
          (∀ (τ : UpperHalfPlane) (t lam : ℂˣ), F (τ, lam * t) = (lam : ℂ) ^ (-k) * F (τ, t)) }
       ∃ (Φ : ModF ≃ KatzF),
         (∀ f τ t, (Φ f).1 (τ, t) = (t : ℂ) ^ (-k) * f.1 τ) ∧
         (∀ F τ, (Φ.symm F).1 τ = F.1 (τ, 1))) ∧
      -- (3) Elliptic-point vanishing even when Gamma has torsion
      (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ), γ ∈ Γ →
        ∀ (τ : UpperHalfPlane), γ • τ = τ → (j γ τ : ℂ) ^ k ≠ 1 →
          ∀ (F : UpperHalfPlane × ℂˣ → ℂ),
            (∀ δ ∈ Γ, ∀ p : UpperHalfPlane × ℂˣ, F (act δ p) = F p) →
            (∀ (τ' : UpperHalfPlane) (t lam : ℂˣ), F (τ', lam * t) = (lam : ℂ) ^ (-k) * F (τ', t)) →
            ∀ (t : ℂˣ), F (τ, t) = 0) := by
  sorry

end OMA.S_mo_284753
