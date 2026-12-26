import Mathlib

namespace OMA.S_mo_372201

/-!
# Flat principal G-bundles on marked bordered surfaces: conjugation action and holonomy relations

Source: https://mathoverflow.net/q/372201 (question body recalls that isomorphism classes of
principal G-bundles with prescribed boundary conjugacy classes over a surface M_{g, h, r} correspond
to Hom(pi_1(M_{g, h, r}), G) / G, and asks about the marked-boundary case s > 0, mentioning a
disk with 2 marked points on its boundary).

Formalized here are the exact group-theoretic and representation-variety foundations:
(1) exact conjugation action of G on Hom(Gamma, G) (via g . rho(gamma) = g * rho(gamma) * g^{-1}):
    forms a genuine MulAction, preserves the conjugacy class of every boundary generator rho(c),
    and leaves matrix trace characters tr(rho(gamma)) strictly invariant;
(2) exact annulus / single-loop classification (g = 0, h = 2, pi_1 = Multiplicative Z):
    Hom(Multiplicative Z, G) is in bijection with G via evaluation at 1, equivariantly with
    respect to conjugation (so Hom(Z, G) / G matches conjugacy classes of G);
(3) exact marked-boundary holonomy polygon relation for a disk with s >= 1 boundary segments:
    flatness a_1 * a_2 * ... * a_s = 1 uniquely determines the last arc holonomy from the first
    s - 1 arcs, and is invariant under cyclic permutation of segments (L1 * L2 = 1 iff L2 * L1 = 1);
    in particular, for the 2-marked-point disk (s = 2), a_1 * a_2 = 1 iff a_2 = a_1^{-1}.

Not formalized: framed / parabolic principal G-bundle moduli stacks over marked bordered
Riemann surfaces M_{g, h, r, s}.

Credit: @yhay81
-/

def conjHom {Γ G : Type} [Group Γ] [Group G] (g : G) (ρ : Γ →* G) : Γ →* G :=
  (MulAut.conj g).toMonoidHom.comp ρ

theorem main : (∀ (Γ G : Type) [Group Γ] [Group G] (g1 g2 : G) (ρ : Γ →* G) (γ : Γ), conjHom 1 ρ = ρ ∧ conjHom (g1 * g2) ρ = conjHom g1 (conjHom g2 ρ) ∧ IsConj (ρ γ) (conjHom g1 ρ γ)) ∧ (∀ (Γ : Type) [Group Γ] (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (ρ : Γ →* Matrix.GeneralLinearGroup (Fin n) ℂ) (γ : Γ), ((conjHom g ρ γ : Matrix (Fin n) (Fin n) ℂ)).trace = ((ρ γ : Matrix (Fin n) (Fin n) ℂ)).trace) ∧ (∀ (G : Type) [Group G], ∃ e : (Multiplicative ℤ →* G) ≃ G, (∀ ρ : Multiplicative ℤ →* G, e ρ = ρ (Multiplicative.ofAdd 1)) ∧ (∀ (g : G) (ρ : Multiplicative ℤ →* G), e (conjHom g ρ) = g * e ρ * g⁻¹)) ∧ (∀ (G : Type) [Group G] (a b : G) (L1 L2 : List G), (a * b = 1 ↔ b = a⁻¹) ∧ (L1.prod * L2.prod = 1 ↔ L2.prod * L1.prod = 1)) := by sorry

end OMA.S_mo_372201
