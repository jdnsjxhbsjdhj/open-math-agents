import Mathlib

namespace OMA.S_mo_288764

/-!
# Weyl group shifted dot action, A_1 and A_2 explicit orbits, and shifted Casimir invariance

Source: https://mathoverflow.net/q/288764 (question body recalls the Weyl group dot action
x . lam = x(lam + rho) - rho, where rho is the half-sum of positive roots, in the definition of
Joseph's completion functor C_x(M) on the trivial block O_0 of category O using Verma modules
Delta(x^{-1} . 0)).

Formalized here are the exact algebraic and Coxeter-group identities of the dot action:
(1) exact group-action axioms for dotAct rho w lam = w . (lam + rho) - rho: identity,
    multiplicativity, inverse cancellation dotAct rho w (dotAct rho w^{-1} 0) = 0, and shifted
    stabilizer equivalence dotAct rho w lam = lam <-> w . (lam + rho) = lam + rho;
(2) exact shifted invariance of any W-invariant function Q (Q (w . v) = Q v):
    Q (dotAct rho w lam + rho) = Q (lam + rho), placing every w . 0 on the same Casimir level
    as 0 (the trivial block O_0);
(3) exact A_1 (sl_2) dot action s . lam = -lam - 2: involution s . (s . lam) = lam,
    s . 0 = -2, and fixed point lam = -1 = -rho;
(4) exact A_2 (sl_3) fundamental-weight reflections s_1(a, b) = (-a, a + b) and
    s_2(a, b) = (a + b, -b): Coxeter relations s_1^2 = s_2^2 = id and (s_1 s_2)^3 = id,
    explicit trivial-block orbit of 0 at rho = (1, 1) (giving (-2, 1), (1, -2), (-3, 0),
    (0, -3), and w_0 . 0 = (-2, -2) = -2*rho), and exact invariance of the A_2 quadratic
    Casimir form Q(a, b) = a^2 + a*b + b^2 along the dot orbit of 0.

Not formalized: Joseph's completion functor, Harish-Chandra bimodules L(N, M), or the isomorphism
with Dixmier's coinduced principal series representations.

Credit: @yhay81
-/

universe u v w

def dotAct {W : Type u} {V : Type v} [Group W] [AddCommGroup V] [DistribMulAction W V]
    (ρ : V) (x : W) (lam : V) : V :=
  x • (lam + ρ) - ρ

def s1A2 (v : ℤ × ℤ) : ℤ × ℤ := (-v.1, v.1 + v.2)
def s2A2 (v : ℤ × ℤ) : ℤ × ℤ := (v.1 + v.2, -v.2)
def casA2 (v : ℤ × ℤ) : ℤ := v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2

theorem main : (∀ (W : Type u) (V : Type v) [Group W] [AddCommGroup V] [DistribMulAction W V] (ρ lam : V) (x y : W), dotAct ρ (1 : W) lam = lam ∧ dotAct ρ (x * y) lam = dotAct ρ x (dotAct ρ y lam) ∧ dotAct ρ x (dotAct ρ x⁻¹ (0 : V)) = 0 ∧ (dotAct ρ x lam = lam ↔ x • (lam + ρ) = lam + ρ)) ∧ (∀ (W : Type u) (V : Type v) (R : Type w) [Group W] [AddCommGroup V] [DistribMulAction W V] (Q : V → R), (∀ (x : W) (v : V), Q (x • v) = Q v) → ∀ (ρ lam : V) (x : W), Q (dotAct ρ x lam + ρ) = Q (lam + ρ)) ∧ (∀ lam : ℤ, let s := fun t : ℤ => -t - 2; s (s lam) = lam ∧ s 0 = -2 ∧ (s lam = lam ↔ lam = -1)) ∧ (∀ v : ℤ × ℤ, s1A2 (s1A2 v) = v ∧ s2A2 (s2A2 v) = v ∧ (s1A2 ∘ s2A2)^[3] v = v ∧ casA2 (s1A2 v) = casA2 v ∧ casA2 (s2A2 v) = casA2 v) ∧ (let ρ : ℤ × ℤ := (1, 1); let dot1 := fun v : ℤ × ℤ => s1A2 (v + ρ) - ρ; let dot2 := fun v : ℤ × ℤ => s2A2 (v + ρ) - ρ; dot1 (0, 0) = (-2, 1) ∧ dot2 (0, 0) = (1, -2) ∧ dot1 (dot2 (0, 0)) = (-3, 0) ∧ dot2 (dot1 (0, 0)) = (0, -3) ∧ dot1 (dot2 (dot1 (0, 0))) = (-2, -2) ∧ casA2 (dot1 (dot2 (dot1 (0, 0))) + ρ) = casA2 ρ) := by sorry

end OMA.S_mo_288764
