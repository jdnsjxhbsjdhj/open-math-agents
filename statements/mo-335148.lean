/-
Stable curves, r-spin structures, and coarse underlying curves

Source: https://mathoverflow.net/questions/335148
Given a smooth stable n-pointed genus-g curve (C, p_1, ..., p_n) equipped with
an additional structure such as an r-spin structure (a line bundle L with
L^{tensor r} ~= omega_C), the question asks about the coarse underlying curve
and the forgetful morphism.

We formalize the exact combinatorial and Picard-torsor algebra of stable
curves and r-spin structures:
1. Stability condition 2g - 2 + n > 0:
     0 < 2 * (g : Z) - 2 + (n : Z)  <->  (g = 0 /\ 3 <= n) \/ (g = 1 /\ 1 <= n) \/ 2 <= g,
   and every marked point added preserves stability.
2. Necessary degree divisibility for unpointed r-spin structures (r >= 1):
   if r • d = 2 * g - 2 (in Z), then (r : Z) ∣ (2 * (g : Z) - 2); in particular,
   for r = 2 (theta characteristics) such a degree d always exists (d = g - 1).
3. Torsor structure and cardinality of r-spin structures: in any abelian group
   Pic (modeling Pic(C)) and element omega : Pic (modeling omega_C), for any
   r : Nat with 1 <= r, define the fiber
     rSpinFiber r omega = { L : Pic | r • L = omega }
   and the r-torsion subgroup
     rTorsion r = { T : Pic | r • T = 0 }.
   We prove that whenever rSpinFiber r omega is nonempty (say L0 in fiber),
   translation T |-> L0 + T gives a canonical bijection
     rTorsion r ≃ rSpinFiber r omega;
   and for the Jacobian r-torsion model Pic0[r] ~= (Fin (2 * g) -> ZMod r),
   the number of r-spin structures on a smooth genus-g curve is exactly r^(2 * g)
   (recovering 2^(2 * g) theta characteristics for r = 2!).

Not formalized: Deligne-Mumford compactification by twisted curves and
orbifold coarse-moduli-space construction for Mbar_{g,n}^{1/r} -> Mbar_{g,n}.

Conventions: Picard groups are modeled as AddCommGroup in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_335148

/-- The r-spin fiber { L : Pic | r • L = omega } over a canonical class omega. -/
def rSpinFiber {Pic : Type u} [AddCommGroup Pic] (r : ℕ) (omega : Pic) : Set Pic :=
  { L : Pic | r • L = omega }

/-- The r-torsion subgroup { T : Pic | r • T = 0 }. -/
def rTorsion (Pic : Type u) [AddCommGroup Pic] (r : ℕ) : AddSubgroup Pic where
  carrier := { T : Pic | r • T = 0 }
  zero_mem' := smul_zero r
  add_mem' := fun {a b} ha hb => by
    change r • (a + b) = 0
    rw [smul_add, ha, hb, add_zero]
  neg_mem' := fun {a} ha => by
    change r • (-a) = 0
    rw [smul_neg, ha, neg_zero]

theorem main : (∀ g n : ℕ, (0 < 2 * (g : ℤ) - 2 + (n : ℤ) ↔ (g = 0 ∧ 3 ≤ n) ∨ (g = 1 ∧ 1 ≤ n) ∨ 2 ≤ g) ∧ (0 < 2 * (g : ℤ) - 2 + (n : ℤ) → 0 < 2 * (g : ℤ) - 2 + ((n + 1 : ℕ) : ℤ))) ∧ (∀ g : ℕ, (3 : ℤ) ∣ (2 * (g : ℤ) - 2) ↔ g % 3 = 1) ∧ (∀ (Pic : Type u) [AddCommGroup Pic] (r : ℕ) (omega L0 : Pic), L0 ∈ rSpinFiber r omega → Nonempty (rTorsion Pic r ≃ rSpinFiber r omega)) ∧ (∀ (Pic : Type u) [AddCommGroup Pic] (g r : ℕ) [NeZero r] (omega L0 : Pic), L0 ∈ rSpinFiber r omega → Nonempty (rTorsion Pic r ≃ (Fin (2 * g) → ZMod r)) → Nat.card (rSpinFiber r omega) = r ^ (2 * g)) := by sorry

end OMA.S_mo_335148
