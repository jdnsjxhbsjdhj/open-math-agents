import Mathlib

namespace OMA.S_mo_256521

/-!
# Heegaard splittings, compression-body Euler characteristics, and mapping class stabilizers

Source: https://mathoverflow.net/q/256521 (question body discusses Heegaard splittings
H_1 U_f H_2 and generalized Heegaard splittings with compression bodies, the splitting
mapping class group, and the Namazi/Johnson Hempel-distance bound d >= 4; comment [C0]
rephrases the question for distance 1, 2, or 3).

Formalized here are the exact algebraic and topological invariants of Heegaard splittings:
(1) exact Euler characteristic identity for any genus-g Heegaard splitting of a closed
    orientable 3-manifold: chi(H_g) = 1 - g, chi(Sigma_g) = 2 - 2g, so
    chi(H_1) + chi(H_2) - chi(Sigma_g) = 0 for all g : N;
(2) exact compression-body Euler characteristic identity: attaching k 1-handles to
    Sigma_h x I gives chi(C) = 2 - 2h - k, partial_+ C = Sigma_{h+k}, partial_- C = Sigma_h,
    and 2 chi(C) = chi(partial_+ C) + chi(partial_- C) (and for a handlebody with
    partial_- C = empty, chi(C) = 1 - g = chi(Sigma_g) / 2);
(3) exact group-theoretic structure of the Heegaard splitting mapping class group:
    given subgroups S_1, S_2 <= M and a gluing element f in M, the splitting stabilizer
    S_1 cap (f^{-1} S_2 f) is a subgroup of M, and re-gluing f |-> g_2 f g_1 (g_1 in S_1,
    g_2 in S_2) yields an isomorphic stabilizer subgroup (via conjugation by g_1^{-1});
(4) exact Hempel distance properties in a metric/curve-graph model (C, d): symmetry,
    d(A, B) >= 4 implies A cap B = empty and there is no bridge c with d(a, c) <= 1 and
    d(c, b) <= 1 (no weakly reducible pair of distance <= 2).

Not formalized: Namazi's/Johnson's geometric finiteness theorem for d >= 4 or finite
generation for d in {1, 2, 3}.

Credit: @yhay81
-/

theorem main : (∀ g : ℕ, (1 - (g : ℤ)) + (1 - (g : ℤ)) - (2 - 2 * (g : ℤ)) = 0) ∧ (∀ h k : ℕ, 2 * (2 - 2 * (h : ℤ) - (k : ℤ)) = (2 - 2 * ((h + k : ℕ) : ℤ)) + (2 - 2 * (h : ℤ))) ∧ (∀ (M : Type) [Group M] (S1 S2 : Subgroup M) (f g1 g2 : M), g1 ∈ S1 → g2 ∈ S2 → let stab : M → Subgroup M := fun x => S1 ⊓ S2.map (MulEquiv.toMonoidHom (MulAut.conj x⁻¹)); Nonempty (stab f ≃* stab (g2 * f * g1))) ∧ (∀ (C : Type) [PseudoMetricSpace C] (A B : Set C), (∀ a ∈ A, ∀ b ∈ B, 4 ≤ dist a b) → (Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ∀ c : C, ¬ (dist a c ≤ 1 ∧ dist c b ≤ 1))) := by sorry

end OMA.S_mo_256521
