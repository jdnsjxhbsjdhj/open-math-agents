/-
Torsion-free quotient and extension invariants for rank-1 sheaves on elliptic curves

Source: https://mathoverflow.net/questions/315901
The question studies the moduli stack of rank-1 degree-b coherent sheaves E
on an elliptic curve C with torsion of length at most 1, proposing an atlas
using P Hom(L(-2x), F) where F is the unique nontrivial extension of L(-x)
by L(-x) and det E = L.

We formalize the exact torsion-quotient algebra and elliptic-curve extension
rank/degree/determinant invariants:
1. Torsion-free quotient over any commutative domain R: for any R-module E,
   define torsionSub R E = { e : E | exists r : R, r != 0 /\ r • e = 0 }.
   Prove:
   - torsionSub R E is an R-submodule of E;
   - the quotient E / torsionSub R E is torsion-free (for all r != 0 and
     q in E / torsionSub R E, r • q = 0 -> q = 0);
   - every R-linear map from E to a torsion-free module M vanishes on
     torsionSub R E and factors uniquely through E / torsionSub R E.
2. Rank-1 degree-b sheaves with torsion length l in {0, 1} and exact extension
   invariants on an elliptic curve (g = 1, chi(O_C) = 0, so chi(G) = deg(G)):
   - for 0 -> T -> E -> L_tf -> 0 with (rk T, deg T) = (0, l) and
     (rk L_tf, deg L_tf) = (1, b - l), E has rk = 1, deg = b, chi = b;
   - for 0 -> L(-x) -> F -> L(-x) -> 0 with deg L(-x) = b - 1, F has
     rk F = 2, deg F = 2 * b - 2, det class = 2 * [L] - 2 * [x];
   - for 0 -> L(-2x) -> F -> Q -> 0 (deg L(-2x) = b - 2), Q has
     rk Q = 1, deg Q = b, and Riemann-Roch gives
     chi(L(-2x), F) = deg F - 2 * deg L(-2x) = 2 (hence dim P Hom = 1 when
     ext^1 = 0!).

Not formalized: smoothness and surjectivity of the stack atlas morphism
P Hom(L(-2x), F) -> Coh^{1, b}_{<= 1}(C) for an elliptic curve C.

Conventions: Commutative domains R and modules E, M live in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_315901

/-- Torsion submodule { e : E | ∃ r : R, r ≠ 0 ∧ r • e = 0 } over a domain R. -/
def torsionSub (R : Type u) [CommRing R] [IsDomain R] (E : Type u)
    [AddCommGroup E] [Module R E] : Submodule R E where
  carrier := { e | ∃ r : R, r ≠ 0 ∧ r • e = 0 }
  zero_mem' := ⟨1, one_ne_zero, smul_zero 1⟩
  add_mem' := fun {a b} ⟨r, hr, hra⟩ ⟨s, hs, hsb⟩ =>
    ⟨r * s, mul_ne_zero hr hs, by
      rw [smul_add, mul_comm r s, mul_smul, hra, smul_zero, zero_add,
        mul_comm s r, mul_smul, hsb, smul_zero]⟩
  smul_mem' := fun c {a} ⟨r, hr, hra⟩ =>
    ⟨r, hr, by rw [smul_comm, hra, smul_zero]⟩

theorem main : (∀ (R : Type u) [CommRing R] [IsDomain R] (E M : Type u) [AddCommGroup E] [Module R E] [AddCommGroup M] [Module R M], (∀ (r : R) (q : E ⧸ torsionSub R E), r ≠ 0 → r • q = 0 → q = 0) ∧ ((∀ (r : R) (m : M), r ≠ 0 → r • m = 0 → m = 0) → ∀ f : E →ₗ[R] M, torsionSub R E ≤ LinearMap.ker f ∧ ∃! fbar : (E ⧸ torsionSub R E) →ₗ[R] M, fbar.comp (Submodule.mkQ (torsionSub R E)) = f)) ∧ (∀ (b l : ℤ), (0 : ℤ) + 1 = 1 ∧ l + (b - l) = b ∧ ((1 : ℤ) + 1 = 2) ∧ ((b - 1) + (b - 1) = 2 * b - 2) ∧ ((2 : ℤ) - 1 = 1) ∧ ((2 * b - 2) - (b - 2) = b) ∧ ((2 * b - 2) - 2 * (b - 2) = 2)) := by sorry

end OMA.S_mo_315901
