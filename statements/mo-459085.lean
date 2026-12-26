import Mathlib

namespace OMA.S_mo_459085

/-!
# Hirzebruch signature divisibility, connected-sum additivity, and 4-manifold invariants

Source: https://mathoverflow.net/q/459085 (question body asks whether a closed 4-manifold can
have first Pontryagin class p_1 = 1 and signature sigma = 1/3 under Hirzebruch's formula
sigma = p_1 / 3; comment [C0] observes that sigma is always an integer so p_1 must be divisible
by 3 for every closed oriented 4-manifold).

Formalized here are the exact arithmetic and lattice-signature consequences of Hirzebruch's
formula 3 sigma = p_1:
(1) exact obstruction to p_1 = 1 (confirming comment [C0]): whenever sigma, p_1 in Z satisfy
    3 sigma = p_1, we have 3 | p_1, hence p_1 != 1 (and in fact |p_1| >= 3 whenever p_1 != 0),
    with minimal positive value p_1 = 3 uniquely forcing sigma = 1 (realized by CP^2);
(2) exact connected-sum and orientation-reversal preservation: if 3 s1 = p1 and 3 s2 = p2,
    then 3 (s1 + s2) = p1 + p2 and 3 (-s1) = -p1;
(3) exact parity congruence between b_2 = b_2^+ + b_2^-, signature sigma = b_2^+ - b_2^-, and
    p_1 = 3 sigma: all three share the same parity mod 2 (so p_1 is even iff b_2 is even);
(4) exact CP^2, S^2 x S^2, CP^2 # CP^2-bar, and K3-lattice signature and Pontryagin values
    (plus Rokhlin's mod-16 divisibility: 16 | sigma implies 48 | p_1).

Not formalized: differential-topological proof of Hirzebruch's signature theorem or relative
Pontryagin classes for framed 3-manifold boundaries.

Credit: @yhay81
-/

theorem main : (∀ (σ p1 : ℤ), 3 * σ = p1 → (3 : ℤ) ∣ p1 ∧ p1 ≠ 1 ∧ p1 ≠ -1 ∧ (p1 ≠ 0 → 3 ≤ |p1|) ∧ (p1 = 3 → σ = 1)) ∧ (∀ (s1 p1 s2 p2 : ℤ), 3 * s1 = p1 → 3 * s2 = p2 → 3 * (s1 + s2) = p1 + p2 ∧ 3 * (-s1) = -p1) ∧ (∀ (bp bm p1 : ℤ), 3 * (bp - bm) = p1 → (Even (bp + bm) ↔ Even p1)) ∧ (∀ (σ p1 : ℤ), 3 * σ = p1 → ((16 : ℤ) ∣ σ → (48 : ℤ) ∣ p1)) ∧ (let σCP2 : ℤ := (1 : ℤ) - 0; let σS2xS2 : ℤ := (1 : ℤ) - 1; let σK3 : ℤ := (3 : ℤ) - 19; 3 * σCP2 = 3 ∧ 3 * σS2xS2 = 0 ∧ 3 * σK3 = -48 ∧ (16 : ℤ) ∣ σK3 ∧ (48 : ℤ) ∣ (3 * σK3)) := by sorry

end OMA.S_mo_459085
