/-
Dimension of the orbit of a curve in Mbar_{0,2}(G/P, d) under parabolic P

Source: https://mathoverflow.net/questions/256231
For a homogeneous space X = G/P and a stable map (P^1, p_1, p_2, f) in
Mbar(1) = ev_1^{-1}(1.P) subset Mbar_{0,2}(X, d), the question studies the
dimension of the P-orbit Pf in Mbar(1) and its relation to the tangent space
g/p of X at ev_2(f) = f(p_2).

We formalize the exact orbit-stabilizer / linear-action dimension laws and
homogeneous-space Lie-algebra dimension formulas for SL_n / P:
1. Finite-group orbit-stabilizer theorem for P acting on Mbar(1):
   For any finite group P acting on a type M and any f : M,
     Nat.card (orbit P f) * Nat.card (stabilizer P f) = Fintype.card P,
   and for any P-equivariant evaluation map ev2 : M -> X (ev2 (p • f) = p • ev2 f),
   stabilizer P f <= stabilizer P (ev2 f), so
     Nat.card (orbit P (ev2 f)) ∣ Nat.card (orbit P f)
   and Nat.card (orbit P (ev2 f)) <= Nat.card (orbit P f)!
2. Infinitesimal orbit dimension bound (linearized P-action act : LieP ->ₗ[K] T):
   - finrank_K (range act) + finrank_K (ker act) = finrank_K LieP;
   - finrank_K (range act) <= min (finrank_K LieP) (finrank_K T);
   - Under an equivariant differential dev : T ->ₗ[K] TX,
       finrank_K (range (dev o act)) <= finrank_K (range act)
     with equality iff ker act = ker (dev o act) (equivalently range act ∩ ker dev = ⊥)!
3. Exact homogeneous-space dimension formulas for SL_n:
   - Grassmannian Gr(k, n) = SL_n / P_{k, n-k} (0 <= k <= n):
       (n^2 - 1) - (k^2 + (n - k)^2 + k * (n - k) - 1) = k * (n - k);
   - Complete flag manifold SL_n / B (1 <= n):
       (n^2 - 1) - (n * (n + 1) / 2 - 1) = n * (n - 1) / 2.

Not formalized: Schubert-calculus criterion for positivity of dim(ev_{1,2}^{-1})
on Mbar_{0,2}(G/P, d) for arbitrary simple algebraic groups G.

Conventions: groups, fields, and vector spaces live in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_256231

theorem main : (∀ (P M X : Type) [Group P] [Fintype P] [MulAction P M] [MulAction P X] (ev2 : M → X) (f : M), (∀ (g : P) (m : M), ev2 (g • m) = g • ev2 m) → MulAction.stabilizer P f ≤ MulAction.stabilizer P (ev2 f) ∧ Nat.card (MulAction.orbit P (ev2 f)) ∣ Nat.card (MulAction.orbit P f) ∧ Nat.card (MulAction.orbit P (ev2 f)) ≤ Nat.card (MulAction.orbit P f)) ∧ (∀ (K LP T TX : Type) [Field K] [AddCommGroup LP] [Module K LP] [AddCommGroup T] [Module K T] [AddCommGroup TX] [Module K TX] [FiniteDimensional K LP] [FiniteDimensional K T] [FiniteDimensional K TX] (act : LP →ₗ[K] T) (dev : T →ₗ[K] TX), Module.finrank K (LinearMap.range act) + Module.finrank K (LinearMap.ker act) = Module.finrank K LP ∧ Module.finrank K (LinearMap.range act) ≤ min (Module.finrank K LP) (Module.finrank K T) ∧ Module.finrank K (LinearMap.range (dev.comp act)) ≤ Module.finrank K (LinearMap.range act) ∧ (Module.finrank K (LinearMap.range (dev.comp act)) = Module.finrank K (LinearMap.range act) ↔ LinearMap.range act ⊓ LinearMap.ker dev = ⊥)) ∧ (∀ (n k : ℕ), 1 ≤ n → k ≤ n → (n ^ 2 - 1) - (k ^ 2 + (n - k) ^ 2 + k * (n - k) - 1) = k * (n - k) ∧ (n ^ 2 - 1) - (n * (n + 1) / 2 - 1) = n * (n - 1) / 2) := by sorry

end OMA.S_mo_256231
