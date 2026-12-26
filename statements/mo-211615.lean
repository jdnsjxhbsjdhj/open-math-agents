import Mathlib

/-!
# Deuring's supersingularity criterion for the CM curve y^2 = x^3 - x

Source: https://mathoverflow.net/questions/211615

The post asks why Deuring's criterion holds and for a quick proof: a CM elliptic curve has
supersingular reduction at p exactly when p does not split in the CM field. This file states the
criterion for the curve E : y^2 = x^3 - x, which has CM by the Gaussian integers, at every odd
prime p (p = 2 is the only prime of bad reduction). Over the prime field, E is supersingular at p
when the trace of Frobenius a_p = p + 1 - #E(F_p) is divisible by p, that is, when #E(F_p) is
congruent to 1 modulo p. The theorem says this happens exactly when p % 4 = 3, which is exactly
when p stays prime (is inert) in the Gaussian integers.
-/

namespace OMA.S_mo_211615

/-- Number of points of y^2 = x^3 - x over ZMod p, including the point at infinity. -/
def pointCount (p : ℕ) [NeZero p] : ℕ :=
  (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card + 1

/-- Supersingular reduction at p: the trace of Frobenius p + 1 - #E(F_p) is divisible by p,
i.e. #E(F_p) is congruent to 1 modulo p. -/
def Supersingular (p : ℕ) [NeZero p] : Prop :=
  ((pointCount p : ℕ) : ZMod p) = 1

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p], p ≠ 2 →
      (Supersingular p ↔ p % 4 = 3) ∧ (Supersingular p ↔ Prime (p : GaussianInt)) := by
  sorry

end OMA.S_mo_211615
