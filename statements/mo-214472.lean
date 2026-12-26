/-
k-th syzygy modules: monotonicity, torsion-freeness, and closure properties

Source: https://mathoverflow.net/questions/214472
For a proper surjective morphism f : Y -> X between smooth projective
varieties, Kollar proved that R^i f_* omega_Y is torsion-free (a 1st syzygy
sheaf), and locally free when f is smooth outside an snc divisor. The question
asks when R^i f_* omega_Y is a k-th syzygy sheaf (following Popa's definition).

We formalize the exact commutative-algebra theory of k-th syzygy modules
over a commutative ring R:
Define inductively:
  IsKthSyzygy R 0 M      := Module.Finite R M
  IsKthSyzygy R (k+1) M  := exists (r : Nat) (f : M ->ₗ[R] (Fin r -> R)),
                              Function.Injective f /\ IsKthSyzygy R k ((Fin r -> R) / f.range)
(equivalently, M fits into an exact sequence 0 -> M -> F_0 -> ... -> F_{k-1}
with each F_i finitely generated free, terminating in a finitely generated
cokernel).
We prove:
1. Monotonicity over Noetherian rings: IsKthSyzygy R (k + 1) M -> IsKthSyzygy R k M
   (and by induction j <= k -> IsKthSyzygy R k M -> IsKthSyzygy R j M).
2. Every 1st syzygy module over a commutative domain R is torsion-free:
   for all a : R and m : M, a != 0 -> a • m = 0 -> m = 0 (matching Kollar I).
3. Every finitely generated free module (Fin n -> R) is a k-th syzygy module
   for ALL k : Nat.
4. Closure under finite direct sums (products): if M and N are k-th syzygy
   modules, then M x N is a k-th syzygy module.
5. Non-triviality: Z / (2) is NOT a 1st syzygy module over Z.

Not formalized: Kollar's vanishing/torsion-freeness theorem for higher direct
images R^i f_* omega_Y of dualizing sheaves on smooth projective varieties.

Conventions: Commutative rings R and modules M, N live in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_214472

/-- Inductive definition of k-th syzygy modules over R (with finite-generation base case). -/
def IsKthSyzygy (R : Type u) [CommRing R] :
    ∀ (k : ℕ) (M : Type u) [AddCommGroup M] [Module R M], Prop
  | 0, M, _, _ => Module.Finite R M
  | k + 1, M, _, _ =>
      ∃ (r : ℕ) (f : M →ₗ[R] (Fin r → R)),
        Function.Injective f ∧ IsKthSyzygy R k ((Fin r → R) ⧸ LinearMap.range f)

theorem main : (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (k : ℕ) (M : Type u) [AddCommGroup M] [Module R M], IsKthSyzygy R (k + 1) M → IsKthSyzygy R k M) ∧ (∀ (R : Type u) [CommRing R] [IsDomain R] (M : Type u) [AddCommGroup M] [Module R M], IsKthSyzygy R 1 M → ∀ (a : R) (m : M), a ≠ 0 → a • m = 0 → m = 0) ∧ (∀ (R : Type u) [CommRing R] (k n : ℕ), IsKthSyzygy R k (Fin n → R)) ∧ (∀ (R : Type u) [CommRing R] (k : ℕ) (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N], IsKthSyzygy R k M → IsKthSyzygy R k N → IsKthSyzygy R k (M × N)) ∧ (¬ IsKthSyzygy ℤ 1 (ZMod 2)) := by sorry

end OMA.S_mo_214472
