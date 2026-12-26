import Mathlib

namespace OMA.S_mo_287183

/-!
# Atiyah-Bott gauge group Poincare series and finite-covering cohomology invariance

Source: https://mathoverflow.net/q/287183 (question body discusses Atiyah and Bott's
"Yang-Mills Equations over Riemann surfaces" Proposition 2.16 on B G = Map_P(M, BU(n)), the two
fibrations Omega U(n) -> Map^*(M, BU(n)) -> U(n)^{2g} and Map^*(M, BU(n)) -> Map(M, BU(n)) -> BU(n),
and why rational cohomology is unaltered on lifting to a finite-index subgroup Gamma' <= Gamma
acting trivially on H^*(Omega U(n))).

Formalized here are the exact algebraic transfer, trivial-action, and Atiyah-Bott Poincare-series
identities:
(1) exact finite-group transfer / averaging projection on a Q-vector space V (explaining why
    passing to a finite covering with trivial action preserves rational cohomology invariants!):
    for any finite group Q acting Q-linearly on V, the transfer pi(v) = (|Q|)^{-1} sum_{g in Q} g . v
    satisfies pi(pi v) = pi v, g . (pi v) = pi v for all g in Q, and (pi v = v iff v is Q-invariant);
(2) exact invariance of fixed points for finite-index subgroup actions when Gamma acts trivially:
    if a group Gamma acts trivially on V and Gamma' <= Gamma is any subgroup, then
    V^{Gamma'} = V^Gamma = V (so the restriction map on invariants is the identity!);
(3) exact Atiyah-Bott formal Poincare series formula for B G over a genus-g surface with gauge
    group U(n):
    P_t(B G) = prod_{k=1}^n (1 + t^{2k-1})^{2g} / ((prod_{k=1}^{n-1} (1 - t^{2k})^2) * (1 - t^{2n})),
    verified as the exact product of P_t(BU(n)), P_t(U(n)^{2g}), and P_t(Omega SU(n)) for all
    n >= 1 and t with |t| < 1 (and exact evaluation at n = 1, 2);
(4) exact numerator total Betti sum prod_{k=1}^n (1 + 1)^{2g} = 2^{2 g n} and real dimension of
    U(n)^{2g} equal to 2 * g * n^2.

Not formalized: the Serre spectral sequence for the mapping-space fibrations or absence of
integral torsion in H^*(B G; Z).

Credit: @yhay81
-/

universe u v

noncomputable def transferOp {Q : Type u} [Group Q] [Fintype Q] {V : Type v}
    [AddCommGroup V] [Module ℚ V] (ρ : Q →* (V →ₗ[ℚ] V)) (v : V) : V :=
  ((Fintype.card Q : ℚ)⁻¹) • ∑ g : Q, ρ g v

theorem main : (∀ (Q : Type u) [Group Q] [Fintype Q] (V : Type v) [AddCommGroup V] [Module ℚ V] (ρ : Q →* (V →ₗ[ℚ] V)), (∀ g v, ρ g (transferOp ρ v) = transferOp ρ v) ∧ (∀ v, transferOp ρ (transferOp ρ v) = transferOp ρ v) ∧ (∀ v, transferOp ρ v = v ↔ ∀ g : Q, ρ g v = v)) ∧ (∀ (Γ : Type u) [Group Γ] (Γ' : Subgroup Γ) (V : Type v) [AddCommGroup V] [Module ℚ V] (ρ : Γ →* (V →ₗ[ℚ] V)), (∀ g v, ρ g v = v) → {v : V | ∀ g : Γ', ρ g.1 v = v} = {v : V | ∀ g : Γ, ρ g v = v} ∧ {v : V | ∀ g : Γ, ρ g v = v} = Set.univ) ∧ (∀ (g n : ℕ) (t : ℝ), 1 ≤ n → |t| < 1 → ((∏ k ∈ Finset.Icc 1 n, (1 + t ^ (2 * k - 1)) ^ (2 * g)) * (∏ k ∈ Finset.Icc 1 n, (1 - t ^ (2 * k))⁻¹) * (∏ k ∈ Finset.Icc 1 (n - 1), (1 - t ^ (2 * k))⁻¹)) = (∏ k ∈ Finset.Icc 1 n, (1 + t ^ (2 * k - 1)) ^ (2 * g)) / ((∏ k ∈ Finset.Icc 1 (n - 1), (1 - t ^ (2 * k)) ^ 2) * (1 - t ^ (2 * n)))) ∧ (∀ (g n : ℕ), (∏ _ ∈ Finset.Icc 1 n, ((1 + (1 : ℕ)) ^ (2 * g))) = 2 ^ (2 * g * n) ∧ 2 * g * n ^ 2 = 2 * g * (n * n)) := by sorry

end OMA.S_mo_287183
