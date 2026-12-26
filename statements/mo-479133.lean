/-
Stack of finite maps between curves: Riemann-Hurwitz and finiteness of Aut(f)

Source: https://mathoverflow.net/questions/479133
The question considers the moduli functor F parametrizing pairs of nodal
pointed curves (C, D) with a finite surjective map f : C -> D whose automorphism
group Aut(f) = {(phi, psi) in Aut(C) x Aut(D) | f o phi = psi o f} is finite.

We formalize the exact Riemann-Hurwitz genus inequalities and the
automorphism-group finiteness theorem:
1. Automorphism finiteness (why Aut(D) can even be infinite, e.g. D = P^1!):
   For ANY types C, D and ANY surjective map f : C -> D, define
     AutMap f = {(φ, ψ) : Equiv.Perm C × Equiv.Perm D | ∀ x : C, f (φ x) = ψ (f x)}.
   Prove that the first projection (φ, ψ) |-> φ from AutMap f to Equiv.Perm C
   is INJECTIVE (since f surjective uniquely determines ψ from φ!).
   Hence for ANY subgroup H <= Equiv.Perm C (e.g. Aut(C) of a stable curve!)
   that is finite, {(φ, ψ) in AutMap f | φ in H} is finite with cardinality
   at most |H| (even when Equiv.Perm D is infinite!).
2. Riemann-Hurwitz genus bounds (2g - 2 = d * (2h - 2) + R, d >= 1, R >= 0):
   - If h >= 1, then g >= h (cover cannot lower positive genus);
   - If h >= 2, then g >= 2 (source C is automatically stable even with n = 0!);
   - Unramified covers (R = 0):
     (a) No unramified cover of P^1 of degree d >= 2 exists (h = 0, d >= 2, R = 0
         implies 2g - 2 = -2d <= -4, impossible for g : N!);
     (b) Every unramified cover of a genus-1 curve has genus 1 (h = 1, R = 0 -> g = 1);
     (c) For h >= 2, R = 0 -> g = d * (h - 1) + 1 >= 2.

Not formalized: proper Deligne-Mumford stack representability of the moduli
problem (twisted/admissible covers, arXiv:0809.5224 Propositions 2.3 and 2.6).

Conventions: sets and types live in Type; genera and degrees live in N.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_479133

/-- Pairs of bijections (φ, ψ) intertwining a map f : C -> D. -/
def AutMap {C D : Type} (f : C → D) : Type :=
  {p : Equiv.Perm C × Equiv.Perm D // ∀ x : C, f (p.1 x) = p.2 (f x)}

theorem main : (∀ (C D : Type) (f : C → D), Function.Surjective f → Function.Injective (fun p : AutMap f => p.1.1)) ∧ (∀ (C D : Type) (f : C → D) (H : Set (Equiv.Perm C)), Function.Surjective f → H.Finite → {p : AutMap f | p.1.1 ∈ H}.Finite) ∧ (∀ (g h d R : ℕ), 1 ≤ d → 2 * (g : ℤ) - 2 = (d : ℤ) * (2 * (h : ℤ) - 2) + (R : ℤ) → (1 ≤ h → h ≤ g) ∧ (2 ≤ h → 2 ≤ g) ∧ (R = 0 → (h = 0 → d = 1 ∧ g = 0) ∧ (h = 1 → g = 1) ∧ (2 ≤ h → g = d * (h - 1) + 1))) := by sorry

end OMA.S_mo_479133
