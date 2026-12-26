import Mathlib

/-!
# The Steinberg representation of GL_2(Q_p) is generic, the trivial constituent is not

Source: https://mathoverflow.net/questions/448687

The post asks why the Steinberg representation is generic although it is not a full induced
representation but only the irreducible quotient of a reducible principal series. For GL_2(Q_p):
the unnormalised induced representation Ind_B^G(1) (normalised: Ind(|.|^(-1/2), |.|^(1/2)) up to
the convention for B) is the space of smooth, that is locally constant, complex functions on
P^1(Q_p) = Q_p together with a point at infinity, with G acting by translation of the argument. It
has length two: the constants (the trivial representation) form the subrepresentation and the
Steinberg representation St is the quotient by the constants.

We model P^1(Q_p) as Option Q_p, with none the point at infinity. A function f is smooth when
x maps to f (some x) locally constantly on Q_p and f (some x) = f none for all large |x| (local
constancy at infinity). The unipotent element n_b = [[1, b], [0, 1]] acts on P^1 by x maps to x + b,
fixing infinity, so on functions by shiftU b. A (U, psi)-Whittaker functional is a linear functional
l with l (shiftU b f) = psi b * l f.

main proves, for every prime p and every nontrivial continuous additive character psi of Q_p:
1. there is a nonzero (U, psi)-Whittaker functional on smooth functions on P^1(Q_p) that vanishes
   on the constants, hence a nonzero Whittaker functional on St = Ind / constants (St is generic);
2. every (U, psi)-Whittaker functional on Ind kills the constants, so factors through St;
3. the trivial representation has no nonzero (U, psi)-Whittaker functional (it is not generic).
So of the two constituents of the reducible principal series exactly the Steinberg quotient is
generic, as Zelevinsky's classification predicts.
-/

namespace OMA.S_mo_448687

/-- The Borel sigma algebra on Q_p, used for its Haar measure. -/
noncomputable instance instMeasQp (p : ℕ) [Fact p.Prime] : MeasurableSpace ℚ_[p] := borel ℚ_[p]

instance instBorelQp (p : ℕ) [Fact p.Prime] : BorelSpace ℚ_[p] := ⟨rfl⟩

/-- Smooth (locally constant) functions on P^1(Q_p) = Option Q_p, none being infinity. -/
def IsSmooth (p : ℕ) [Fact p.Prime] (f : Option ℚ_[p] → ℂ) : Prop :=
  IsLocallyConstant (fun x : ℚ_[p] => f (some x)) ∧
    ∃ R : ℝ, ∀ x : ℚ_[p], R < ‖x‖ → f (some x) = f none

/-- Action of the unipotent element [[1, b], [0, 1]]: x maps to x + b, infinity is fixed. -/
noncomputable def shiftU (p : ℕ) [Fact p.Prime] (b : ℚ_[p]) (f : Option ℚ_[p] → ℂ) : Option ℚ_[p] → ℂ
  | none => f none
  | some x => f (some (x + b))

theorem main : ∀ (p : ℕ) [Fact p.Prime] (ψ : AddChar ℚ_[p] ℂ), Continuous ψ → ψ ≠ 1 →
    (∃ l : (Option ℚ_[p] → ℂ) → ℂ,
      (∀ f g, IsSmooth p f → IsSmooth p g → l (f + g) = l f + l g) ∧
      (∀ (c : ℂ) f, IsSmooth p f → l (c • f) = c * l f) ∧
      (∀ c : ℂ, l (fun _ => c) = 0) ∧
      (∀ b f, IsSmooth p f → l (shiftU p b f) = ψ b * l f) ∧
      (∃ f, IsSmooth p f ∧ l f ≠ 0)) ∧
    (∀ l : (Option ℚ_[p] → ℂ) → ℂ, (∀ b f, IsSmooth p f → l (shiftU p b f) = ψ b * l f) →
      ∀ c : ℂ, l (fun _ => c) = 0) ∧
    (∀ l : ℂ →ₗ[ℂ] ℂ, (∀ (b : ℚ_[p]) (z : ℂ), l z = ψ b * l z) → l = 0) := by
  sorry

end OMA.S_mo_448687
