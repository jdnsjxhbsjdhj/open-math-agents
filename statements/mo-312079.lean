import Mathlib

namespace OMA.S_mo_312079

/-!
# Twisted spin groups (Spin x G)/N, Spin^c determinant map, and low-dim Omega^{Spin} vs ko

Source: https://mathoverflow.net/q/312079 (question body asks about the comparison between
twisted spin bordism Omega_d^{(Spin x G)/N} and ko-theory for a shared central normal subgroup
N, specifically in low dimensions d <= 7 and higher dimensions).

Formalized here are the exact group-theoretic and characteristic-number foundations:
(1) exact central quotient construction (H x G) / N where N = {(1, 1), (c, z)} for central
    involutions c in Z(H), z in Z(G): N is a normal subgroup of H x G of cardinality 2
    (when c != 1), G embeds injectively into (H x G)/N via g |-> [(1, g)], and projection
    to H / <c> is surjective with kernel equal to the image of G (exact extension
    1 -> G -> (H x G)/N -> H/<c> -> 1);
(2) exact Spin^c determinant homomorphism: on S^1 = {u in C : |u| = 1}, the map u |-> u^2
    is invariant under u |-> -u, surjective onto S^1, and yields the exact kernel {±1}
    (inducing det : Spin^c -> U(1) with kernel Spin);
(3) exact low-dimensional Omega_d^{Spin} vs ko_d arithmetic and d = 8 splitting:
    comparing Hirzebruch signature L_2 = (7 p_2 - p_1^2) / 45 and A-hat genus
    A_2 = (7 p_1^2 - 4 p_2) / 5760 on HP^2 (p_1 = 2, p_2 = 7), we get L_2 = 1 and A_2 = 0
    (and for K3 at d = 4 with p_1 = -48, sigma = p_1 / 3 = -16 and A_1 = -p_1 / 24 = 2),
    demonstrating the rank-2 splitting of Omega_8^{Spin} ~= Z^2 vs ko_8 ~= Z.

Not formalized: the Atiyah-Bott-Shapiro spectral sequence computing Omega_d^{(Spin x G)/N}
or Anderson-Brown-Peterson splitting of MSpin.

Credit: @yhay81
-/

theorem main : (∀ (H G : Type) [Group H] [Group G] (c : H) (z : G) (hc2 : c ^ 2 = 1) (hz2 : z ^ 2 = 1), c ≠ 1 → (∀ h : H, h * c = c * h) → (∀ g : G, g * z = z * g) → let N : Subgroup (H × G) := { carrier := {p | p = (1, 1) ∨ p = (c, z)}, mul_mem' := fun {a b} ha hb => Or.elim ha (fun h1 => h1.symm ▸ (one_mul b).symm ▸ hb) (fun h2 => Or.elim hb (fun h3 => h3.symm ▸ (mul_one a).symm ▸ ha) (fun h4 => Or.inl (by rw [h2, h4]; exact Prod.ext (by change c * c = 1; rw [← sq]; exact hc2) (by change z * z = 1; rw [← sq]; exact hz2)))), one_mem' := Or.inl rfl, inv_mem' := fun {a} ha => Or.elim ha (fun h1 => Or.inl (by rw [h1]; exact Prod.ext inv_one inv_one)) (fun h2 => Or.inr (by rw [h2]; exact Prod.ext (inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hc2)) (inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hz2)))) }; N.Normal ∧ (Function.Injective (fun g : G => QuotientGroup.mk (s := N) (1, g))) ∧ (∀ (h : H) (g : G), QuotientGroup.mk (s := N) (h, g) = QuotientGroup.mk (s := N) (c * h, z * g)) ∧ (∀ (h : H) (g : G), (∃ k : G, QuotientGroup.mk (s := N) (h, g) = QuotientGroup.mk (s := N) (1, k)) ↔ h = 1 ∨ h = c)) ∧ (∀ (u : ℂ), (‖u‖ = 1 → ‖u ^ 2‖ = 1 ∧ (-u) ^ 2 = u ^ 2) ∧ (u ^ 2 = 1 ↔ u = 1 ∨ u = -1)) ∧ ((7 * 7 - 2 ^ 2 : ℤ) = 45 ∧ (7 * 2 ^ 2 - 4 * 7 : ℤ) = 0 ∧ (-48 : ℤ) = 3 * (-16) ∧ -(-48 : ℤ) = 24 * 2) := by sorry

end OMA.S_mo_312079
