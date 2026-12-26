/-
Hard Lefschetz isomorphism, primitive decomposition, and sl_2-invariant cycle subspaces

Source: https://mathoverflow.net/questions/295254
The question recalls Deligne's Hard Lefschetz theorem
L^k : H^{2n-2k}(X_{kbar}, Q_l) -> H^{2n+2k}(X_{kbar}, Q_l(k)) and asks about
Grothendieck's Standard Conjecture A(X)(b): whether L^k restricts to an
isomorphism C^{n-k}(X) -> C^{n+k}(X) on the image C^m(X) of algebraic cycles
under the cycle class map.

We formalize the complete finite-dimensional sl_2 representation-theoretic
theorem underlying Hard Lefschetz and its exact consequence for Conjecture A(b):
Given a finite-dimensional Q-vector space H with an sl_2-triple (e, f, h)
satisfying [h, e] = 2e, [h, f] = -2f, [e, f] = h, and an integer weight
decomposition (eigenspaces H_m = ker(h - m id)):
1. Weight shifts: e maps H_m into H_{m+2} and f maps H_m into H_{m-2}.
2. Hard Lefschetz isomorphism: for every k : Nat, e^k maps H_{-k} into H_k
   and restricts to a bijective Q-linear map H_{-k} -> H_k (matching
   L^k : H^{n-k} ≃ H^{n+k} after centering weight m = j - n).
3. Primitive decomposition: defining P_{-k} = H_{-k} ∩ ker(e^{k+1}), for every
   k : Nat we have P_{-k} = H_{-k} ∩ ker(f), and H_{-k} = P_{-k} ⊕ e(H_{-k-2})
   (every v ∈ H_{-k} decomposes as p + e u with p ∈ P_{-k}, u ∈ H_{-k-2}, and
   P_{-k} ∩ e(H_{-k-2}) = 0).
4. Consequence for algebraic-cycle subspaces (Standard Conjecture A(b)):
   for ANY subspace C ≤ H stable under e and f (hence automatically stable
   under h = [e, f] and weight-graded by Vandermonde interpolation!), e^k
   restricts to a bijective Q-linear map C ∩ H_{-k} -> C ∩ H_k for every k : Nat.

Not formalized: proving the Lambda-adjoint of L is algebraic (Standard
Conjecture B(X)), which would imply stability of C under f.

Conventions: Explicit universe u; Q-linear endomorphisms via Module.End Q H;
commutator [A, B] = A * B - B * A.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_295254

universe u

/-- Weight subspace H_m = ker(h - m • id) for a semisimple grading operator h. -/
def weightSpace (H : Type u) [AddCommGroup H] [Module ℚ H] (h : Module.End ℚ H) (m : ℤ) :
    Submodule ℚ H :=
  LinearMap.ker (h - (m : ℚ) • LinearMap.id)

/-- Primitive subspace P_{-k} = H_{-k} ∩ ker(e^(k+1)). -/
def primSpace (H : Type u) [AddCommGroup H] [Module ℚ H] (e h : Module.End ℚ H) (k : ℕ) :
    Submodule ℚ H :=
  weightSpace H h (-(k : ℤ)) ⊓ LinearMap.ker (e ^ (k + 1))

theorem main : ∀ (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H] (e f h : Module.End ℚ H), h * e - e * h = (2 : ℚ) • e → h * f - f * h = (-2 : ℚ) • f → e * f - f * e = h → (∀ v : H, ∃ (s : Finset ℤ) (w : ℤ → H), (∀ m ∈ s, w m ∈ weightSpace H h m) ∧ v = ∑ m ∈ s, w m) → (∀ (m : ℤ) (v : H), v ∈ weightSpace H h m → e v ∈ weightSpace H h (m + 2) ∧ f v ∈ weightSpace H h (m - 2)) ∧ (∀ (k : ℕ), (∀ v ∈ weightSpace H h (-(k : ℤ)), (e ^ k) v ∈ weightSpace H h (k : ℤ)) ∧ (∀ v ∈ weightSpace H h (-(k : ℤ)), (e ^ k) v = 0 → v = 0) ∧ (∀ y ∈ weightSpace H h (k : ℤ), ∃ v ∈ weightSpace H h (-(k : ℤ)), (e ^ k) v = y)) ∧ (∀ (k : ℕ), (∀ v ∈ weightSpace H h (-(k : ℤ)), v ∈ LinearMap.ker (e ^ (k + 1)) ↔ v ∈ LinearMap.ker f) ∧ (∀ v ∈ weightSpace H h (-(k : ℤ)), ∃ p ∈ primSpace H e h k, ∃ u ∈ weightSpace H h (-(k : ℤ) - 2), v = p + e u) ∧ primSpace H e h k ⊓ (weightSpace H h (-(k : ℤ) - 2)).map e = ⊥) ∧ (∀ (C : Submodule ℚ H), (∀ v ∈ C, e v ∈ C) → (∀ v ∈ C, f v ∈ C) → ∀ (k : ℕ), (∀ x ∈ C ⊓ weightSpace H h (-(k : ℤ)), (e ^ k) x ∈ C ⊓ weightSpace H h (k : ℤ)) ∧ (∀ x ∈ C ⊓ weightSpace H h (-(k : ℤ)), (e ^ k) x = 0 → x = 0) ∧ (∀ y ∈ C ⊓ weightSpace H h (k : ℤ), ∃ x ∈ C ⊓ weightSpace H h (-(k : ℤ)), (e ^ k) x = y)) := by sorry

end OMA.S_mo_295254
