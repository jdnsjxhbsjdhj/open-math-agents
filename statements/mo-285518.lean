/-
Weak factorization invariants, parity, and smooth-surface blow-up/blow-down

Source: https://mathoverflow.net/questions/285518
Wlodarczyk's weak factorization theorem decomposes a birational map between
proper smooth varieties into a finite sequence X_0, X_1, ..., X_N of blow-ups
and blow-downs at smooth centers. The question asks for a local analogue over
Spec Z_p (for regular varieties with proper fibers that are isomorphic on the
generic fiber).

We formalize the exact combinatorial and birational-invariant theory of finite
blow-up / blow-down zigzags:
1. Weak factorization closure Relation.EqvGen B:
   - Any invariant I : V -> alpha preserved by every blow-up (B X Y -> I X = I Y)
     is invariant along every weakly factored birational map
     (Relation.EqvGen B X Y -> I X = I Y).
   - For any additive rank rho : V -> Z increasing by 1 under every blow-up
     (B X Y -> rho Y = rho X + 1), any explicit step sequence of length N
     (modeled by steps : List Bool with true = blow-up and false = blow-down)
     satisfies |rho_end - rho_start| <= N and
     (rho_end - rho_start) % 2 = (N : Z) % 2
     (in particular, returning to the initial rank requires an even number of
     steps).
2. Smooth projective surface blow-up invariants (K^2, e, rho, chi):
   blowing up a smooth point acts by blPt s = (s.K2 - 1, s.e + 1, s.rho + 1, s.chi)
   and blowing down acts by its inverse bdPt s = (s.K2 + 1, s.e - 1, s.rho - 1, s.chi).
   We prove:
   - blPt and bdPt are mutual two-sided inverses (hence a bijection), and
     blPt has no fixed point (so no smooth surface equals its own blow-up);
   - along ANY finite zigzag of blow-ups and blow-downs (steps : List Bool),
     Noether's sum K^2 + e, the holomorphic Euler characteristic chi, and
     K^2 + rho are strictly invariant, while Noether's formula 12 * chi = K^2 + e
     is preserved;
   - the net change in rho equals (count true) - (count false), and its parity
     equals steps.length mod 2.

Not formalized: existence of weak factorization over characteristic 0 or over
Spec Z_p (Wlodarczyk / Abramovich-Karu-Matsuki-Wlodarczyk).

Conventions: Surface invariants (K^2, e, rho, chi) are modeled as integers.
Credit: @yhay81
-/
import Mathlib

universe u v

namespace OMA.S_mo_285518

/-- Discrete numerical invariants (K^2, e, rho, chi) of a smooth projective surface. -/
structure SurfInv where
  K2 : ℤ
  e : ℤ
  rho : ℤ
  chi : ℤ

/-- Action of blowing up a smooth point on surface invariants. -/
def blPt (s : SurfInv) : SurfInv :=
  ⟨s.K2 - 1, s.e + 1, s.rho + 1, s.chi⟩

/-- Action of blowing down a (-1)-curve on surface invariants. -/
def bdPt (s : SurfInv) : SurfInv :=
  ⟨s.K2 + 1, s.e - 1, s.rho - 1, s.chi⟩

/-- Apply a finite zigzag of blow-ups (true) and blow-downs (false). -/
def applySteps : List Bool → SurfInv → SurfInv
  | [], s => s
  | true :: rest, s => applySteps rest (blPt s)
  | false :: rest, s => applySteps rest (bdPt s)

/-- Valid zigzag relation on an abstract variety type V with blow-up relation B. -/
inductive Zigzag {V : Type u} (B : V → V → Prop) : ℕ → V → V → Prop
  | refl (x : V) : Zigzag B 0 x x
  | up {n : ℕ} {x y z : V} : B x y → Zigzag B n y z → Zigzag B (n + 1) x z
  | down {n : ℕ} {x y z : V} : B y x → Zigzag B n y z → Zigzag B (n + 1) x z

theorem main : (∀ (V : Type u) (α : Type v) (B : V → V → Prop) (I : V → α), (∀ x y : V, B x y → I x = I y) → ∀ x y : V, Relation.EqvGen B x y → I x = I y) ∧ (∀ (V : Type u) (B : V → V → Prop) (rho : V → ℤ), (∀ x y : V, B x y → rho y = rho x + 1) → ∀ (n : ℕ) (x y : V), Zigzag B n x y → |rho y - rho x| ≤ (n : ℤ) ∧ (rho y - rho x) % 2 = (n : ℤ) % 2) ∧ (∀ s : SurfInv, bdPt (blPt s) = s ∧ blPt (bdPt s) = s ∧ blPt s ≠ s) ∧ (∀ (steps : List Bool) (s : SurfInv), let t := applySteps steps s; t.K2 + t.e = s.K2 + s.e ∧ t.chi = s.chi ∧ t.K2 + t.rho = s.K2 + s.rho ∧ (12 * s.chi = s.K2 + s.e → 12 * t.chi = t.K2 + t.e) ∧ t.rho - s.rho = ((steps.count true : ℕ) : ℤ) - ((steps.count false : ℕ) : ℤ) ∧ (t.rho - s.rho) % 2 = (steps.length : ℤ) % 2) := by sorry

end OMA.S_mo_285518
