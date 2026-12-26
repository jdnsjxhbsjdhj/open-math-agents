import Mathlib

/-!
MathOverflow 215677: can the exponentiated Chern-Simons integral of a connection detect the
isomorphism class of a bundle classified by a finite cyclic group, and is it independent of the
connection?

Circle bundles over 3-manifolds are treated.

Proved:
1. On the trivial circle bundle over the 3-torus take A = a(z) dx + b(z) dy with a, b of period 1;
   A wedge dA has integral cs a b = integral over [0,1] of b a' - a b'. For A changed to
   A + (alpha dx + beta dy) the integral changes by 2 * integral (beta a' - alpha b') + cs alpha beta,
   the curvature term plus a quadratic term.
2. Every real number is cs a b for smooth periodic a, b. So on one bundle the exponentiated
   integral takes every value in U(1): it does depend on the connection.
3. The same on the 3-sphere and on its quotients by finite subgroups (lens spaces L(p,1), whose
   circle bundles are classified by Z/p): for a left invariant 1-form l on SU(2), given by a vector
   with brackets [e_i, e_j] = 2 e_k, the coefficient of l wedge dl is -2 |l|^2, so it is not constant.
4. For flat connections one is left with a quadratic invariant k ↦ b(k,k) of a biadditive pairing
   (the linking form) on the finite classifying group. It never separates k from -k, so it is not
   injective once some 2k is nonzero. For b(k,l) = kl/p with p prime it determines k exactly up to
   sign, and for Z/8 not even that.
5. The holonomy data l ↦ b(k,l) of flat connections does separate the classes for a nondegenerate
   pairing, in particular for kl/N on Z/N.
Not proved: the identification of the invariants in 4 and 5 with integrals and holonomies on lens
spaces, higher dimensions, and nonabelian structure groups.
-/

namespace OMA.S_mo_215677

open scoped Matrix

/-- Integral of A wedge dA over the 3-torus for A = a(z) dx + b(z) dy. -/
noncomputable def cs (a b : ℝ → ℝ) : ℝ := ∫ z in (0 : ℝ)..1, (b z * deriv a z - a z * deriv b z)

/-- Exterior derivative of the left invariant 1-form with vector l on SU(2), evaluated on left
invariant fields, for the Lie bracket twice the cross product. -/
def dInv (l u v : Fin 3 → ℝ) : ℝ := - (l ⬝ᵥ ((2 : ℝ) • (u ⨯₃ v)))

/-- Value of l wedge dl on the frame e_0, e_1, e_2. -/
def csInv (l : Fin 3 → ℝ) : ℝ :=
  l 0 * dInv l (Pi.single 1 1) (Pi.single 2 1) + l 1 * dInv l (Pi.single 2 1) (Pi.single 0 1) +
    l 2 * dInv l (Pi.single 0 1) (Pi.single 1 1)

/-- The pairing kl/N on Z/N with values in R/Z. -/
noncomputable def lens (N : ℕ) [NeZero N] (k l : ZMod N) : UnitAddCircle := ZMod.toAddCircle (k * l)

theorem main :
    (∀ a b α β : ℝ → ℝ, ContDiff ℝ 1 a → ContDiff ℝ 1 b → ContDiff ℝ 1 α → ContDiff ℝ 1 β →
      Function.Periodic a 1 → Function.Periodic b 1 → Function.Periodic α 1 →
      Function.Periodic β 1 →
      cs (a + α) (b + β) =
        cs a b + 2 * (∫ z in (0 : ℝ)..1, (β z * deriv a z - α z * deriv b z)) + cs α β) ∧
    (∀ c : ℝ, ∃ a b : ℝ → ℝ, (∀ m : ℕ, ContDiff ℝ m a ∧ ContDiff ℝ m b) ∧
      Function.Periodic a 1 ∧ Function.Periodic b 1 ∧ cs a b = c) ∧
    (∀ l : Fin 3 → ℝ, csInv l = -2 * (l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2)) ∧
    (∀ (H : Type) [AddCommGroup H] (b : H →+ H →+ UnitAddCircle),
      (∀ k, b (-k) (-k) = b k k) ∧
      ((∃ k : H, k + k ≠ 0) → ¬ Function.Injective fun k => b k k) ∧
      ((∀ k, (∀ l, b k l = 0) → k = 0) → Function.Injective fun k => (b k : H → UnitAddCircle))) ∧
    (∀ (p : ℕ) [Fact p.Prime] (k l : ZMod p), lens p k k = lens p l l ↔ k = l ∨ k = -l) ∧
    (lens 8 1 1 = lens 8 3 3 ∧ (1 : ZMod 8) ≠ 3 ∧ (1 : ZMod 8) ≠ -3) ∧
    (∀ (N : ℕ) [NeZero N], Function.Injective fun k : ZMod N => lens N k) := by
  sorry

end OMA.S_mo_215677
