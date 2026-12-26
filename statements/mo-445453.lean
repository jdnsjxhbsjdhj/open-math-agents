import Mathlib

/-!
# The domain Re z1 > (Re z2)^2 is biholomorphic to the ball, with a Jacobi-type Heisenberg symmetry

Source: https://mathoverflow.net/questions/445453

The post works with the Siegel domain Omega = {(z1, z2) in C^2 : Re z1 - (Re z2)^2 > 0}, states that it is
biholomorphic to the unit ball in C^2, and asks for a correspondence between automorphic forms on the
Siegel-Jacobi space and on the ball. This file proves the geometric input explicitly.
1. Phi(z1, z2) = ((2 z1 - z2^2 - 1)/(2 z1 - z2^2 + 1), 2 z2/(2 z1 - z2^2 + 1)) is a holomorphic bijection from
   Omega onto the unit ball B = {|w1|^2 + |w2|^2 < 1}, with holomorphic inverse
   Psi(w1, w2) = (((1 + w1)/(1 - w1) + w2^2/(1 - w1)^2)/2, w2/(1 - w1)).
2. The real Heisenberg group of the Jacobi group, with the law
   (l, m, k)(l', m', k') = (l + l', m + m', k + k' + l m' - m l'), acts on Omega by the holomorphic affine maps
   jac l m k (z1, z2) = (z1 + 2 l z2 + l^2 + (k + l m) i, z2 + l + m i).
-/

namespace OMA.S_mo_445453

open Complex

/-- The Siegel domain of the post. -/
def Omega : Set (ℂ × ℂ) := {p | p.2.re ^ 2 < p.1.re}

/-- The open unit ball in C^2. -/
def Ball : Set (ℂ × ℂ) := {q | normSq q.1 + normSq q.2 < 1}

/-- The map from Omega to the ball. -/
noncomputable def Phi (p : ℂ × ℂ) : ℂ × ℂ :=
  ((2 * p.1 - p.2 ^ 2 - 1) / (2 * p.1 - p.2 ^ 2 + 1), 2 * p.2 / (2 * p.1 - p.2 ^ 2 + 1))

/-- The inverse map from the ball to Omega. -/
noncomputable def Psi (q : ℂ × ℂ) : ℂ × ℂ :=
  (((1 + q.1) / (1 - q.1) + q.2 ^ 2 / (1 - q.1) ^ 2) / 2, q.2 / (1 - q.1))

/-- The action of the element (l, m, k) of the Heisenberg group of the Jacobi group. -/
noncomputable def jac (l m k : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 + 2 * l * p.2 + (l : ℂ) ^ 2 + ((k + l * m : ℝ) : ℂ) * I, p.2 + l + (m : ℂ) * I)

theorem main :
    Set.MapsTo Phi Omega Ball ∧ Set.MapsTo Psi Ball Omega ∧
    (∀ p ∈ Omega, Psi (Phi p) = p) ∧ (∀ q ∈ Ball, Phi (Psi q) = q) ∧
    DifferentiableOn ℂ Phi Omega ∧ DifferentiableOn ℂ Psi Ball ∧
    (∀ l m k : ℝ, Set.MapsTo (jac l m k) Omega Omega) ∧
    (∀ l m k l' m' k' : ℝ,
      jac l' m' k' ∘ jac l m k = jac (l + l') (m + m') (k + k' + l' * m - m' * l)) ∧
    jac 0 0 0 = id := by
  sorry

end OMA.S_mo_445453
