import Mathlib

/-!
# Spin structures versus holonomy in the Polishchuk-Zaslow triangle counts

Source: https://mathoverflow.net/questions/348868
Credit: @Kay0k1

For three Lagrangian lines on the torus in the Polishchuk-Zaslow configuration, the holomorphic
triangles with fixed corners form a family indexed by n in Z: the side on L_0 has length n + a
(a records the relative position of the corners), the triangle has symplectic area proportional
to (n + a)^2, and a flat U(1) connection on L_0 with holonomy parameter b contributes
exp(2 pi i (n + a) b). With the complexified Kahler parameter tau (Im tau > 0) the contribution of
the n-th triangle is tri tau a b n = exp(pi i tau (n + a)^2 + 2 pi i (n + a) b), and
Polishchuk-Zaslow count every triangle with sign +1.

Changing the spin structure on L_0 by the nontrivial class of H^1(L_0; Z/2) changes the sign of a
polygon by the parity of the number of times its boundary on L_0 crosses a fixed point of L_0,
which for the n-th triangle is (-1)^n up to an overall constant (standard sign rule, quoted).

Theorem main, for Im tau > 0:
1. every triangle series converges absolutely;
2. holonomy shift: the count with the other spin structure on L_0, i.e. with signs (-1)^n, equals
   exp(-pi i a) times the Polishchuk-Zaslow count (all signs +1) for the same Lagrangians with
   holonomy b + 1/2. So a change of spin structure is the same as tensoring the object with the
   flat Z/2 local system, up to rescaling the generator; since Polishchuk-Zaslow treat all
   holonomies, their computation covers both spin structures after relabeling objects;
3. pair cancellation: for a = 1/2 the involution n -> -1 - n matches triangles of equal area,
   and with signs (-1)^n paired triangles have opposite signs, so the signed count vanishes
   (vanishing of the odd theta constant), which is the cancellation used in the Seidel exact
   sequence;
4. with all signs +1 (Polishchuk-Zaslow) the same triangles do not cancel: for tau = t i with
   t > 0 the count is a positive real number.
-/

namespace OMA.S_mo_348868

open Complex

/-- Weight of the n-th holomorphic triangle: area term and holonomy term. -/
noncomputable def tri (τ a b : ℂ) (n : ℤ) : ℂ :=
  cexp (Real.pi * I * τ * ((n : ℂ) + a) ^ 2 + 2 * Real.pi * I * ((n : ℂ) + a) * b)

theorem main :
    (∀ τ : ℂ, 0 < τ.im → ∀ a b : ℂ,
      Summable (tri τ a b) ∧ Summable (fun n : ℤ => (-1 : ℂ) ^ n * tri τ a b n)) ∧
    (∀ τ : ℂ, 0 < τ.im → ∀ a b : ℂ,
      ∑' n : ℤ, (-1 : ℂ) ^ n * tri τ a b n = cexp (-(Real.pi * I * a)) * ∑' n : ℤ, tri τ a (b + 1 / 2) n) ∧
    (∀ τ : ℂ, ∀ n : ℤ,
      tri τ (1 / 2) 0 (-1 - n) = tri τ (1 / 2) 0 n ∧ (-1 : ℂ) ^ (-1 - n) = -((-1 : ℂ) ^ n)) ∧
    (∀ τ : ℂ, 0 < τ.im → ∑' n : ℤ, (-1 : ℂ) ^ n * tri τ (1 / 2) 0 n = 0) ∧
    (∀ t : ℝ, 0 < t →
      0 < (∑' n : ℤ, tri ((t : ℂ) * I) (1 / 2) 0 n).re ∧
      (∑' n : ℤ, tri ((t : ℂ) * I) (1 / 2) 0 n).im = 0) := by
  sorry

end OMA.S_mo_348868
