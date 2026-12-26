import Mathlib

/- Frobenius (Cartier) descent on the affine line in characteristic p, the mechanism behind the equivalence of D-modules of consecutive levels (mo-107504). A module with connection over k[x] is given by operators X (multiplication by x) and D (the derivation d/dx) with D X - X D = 1; here the case of vanishing p-curvature D^p = 0 is treated. Part 1: the module is the Frobenius pullback of its horizontal part ker D, namely every element is uniquely a sum of X^i g_i with i < p and D g_i = 0. Part 2: every k[y]-module G (operator Y) has a Frobenius pullback F^*G carrying such a connection, with X^p acting by y. The passage from level m to m+1 for m >= 0 with the higher divided power operators is not formalized. -/
namespace OMA.S_mo_107504

theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
        (M : Type) [AddCommGroup M] [Module k M] (X D : Module.End k M),
        D * X - X * D = 1 → D ^ p = 0 →
        ∀ v : M, ∃! g : Fin p → M, (∀ i, D (g i) = 0) ∧ v = ∑ i : Fin p, (X ^ (i : ℕ)) (g i)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
        (G : Type) [AddCommGroup G] [Module k G] (Y : Module.End k G),
        ∃ X D : Module.End k (Fin p → G),
          D * X - X * D = 1 ∧ D ^ p = 0 ∧
          (∀ v i, (X ^ p) v i = Y (v i)) ∧
          (∀ v, D v = 0 ↔ ∀ i : Fin p, (i : ℕ) ≠ 0 → v i = 0)) := by
  sorry

end OMA.S_mo_107504
