import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A repetitive aperiodic inflation taking every vertex to a square center

Source: https://mathoverflow.net/questions/499190
Credit: Andrew Bayly (question), @siddsg7 (construction and proof).

No vertex condition is necessary for quasiperiodicity. Use overlapping
inflation, identifying duplicate output tiles along the seams. This is
a local rule on whole marked squares. In contrast, a subdivision into
tiles confined to their individual inflated parent cannot place the
interior of a child over a parent corner.

Use squares of side eight centered at (8i,8j). The four types are pairs
of bits, read separately in the two coordinates. The false/false square
is blank. The other three types can be marked with a point at three
different offsets (±1,±1) from the center. One can also draw the four
segments from this point to the corners to encode the mark geometrically.

Expand about the origin by eight. In each coordinate a parent at i
outputs indices 8i+d for -4 ≤ d ≤ 4. Copy its bit at d=0, set a true
bit at d=3, and use false elsewhere. The outer rows and columns are
shared. The child equations give the same global value for every
parent that emits a given square. All four types occur even inside
each parent.

The proof checks real-line coverage and disjointness of interiors
coordinatewise, exhaustion by the local patches, the fixed point rule,
and its effect on vertices. The coordinates of old corners and optional
interior marks are themselves the indices of the new centers after
dilation. Even the set of blank squares has no nonzero period. Any
translation preserving that set has components divisible by eight,
since the origin is a blank center. Every centered finite window
recurs on a translated full-rank lattice, which covers all finite
patches by restriction. This answers the general question independently
of the particular illustrated proposal.
-/

namespace OMA.S_mo_499190

abbrev Label := Bool × Bool

def child (b : Bool) (d : ℤ) : Bool :=
  if d = 0 then b else decide (d = 3)

def mark (t : ℤ → Bool) (i j : ℤ) : Label := (t i, t j)
def blank : Label := (false, false)

def Claim : Prop :=
  (∀ x : ℝ, ∃ i : ℤ, 8 * (i : ℝ) - 4 ≤ x ∧ x ≤ 8 * (i : ℝ) + 4) ∧
  (∀ x : ℝ, ∀ i j : ℤ, 8 * (i : ℝ) - 4 < x → x < 8 * (i : ℝ) + 4 →
      8 * (j : ℝ) - 4 < x → x < 8 * (j : ℝ) + 4 → i = j) ∧
  (∀ n : ℤ, ∃ i d : ℤ, -4 ≤ d ∧ d ≤ 4 ∧ n = 8*i + d) ∧
  ∃ t : ℤ → Bool, mark t 0 0 = blank ∧
    (∀ i j d e : ℤ, -4 ≤ d → d ≤ 4 → -4 ≤ e → e ≤ 4 →
      mark t (8*i+d) (8*j+e) = (child (t i) d, child (t j) e)) ∧
    (∀ i j : ℤ, ∀ b : Label, ∃ d e : ℤ, -4 < d ∧ d < 4 ∧ -4 < e ∧ e < 4 ∧
      mark t (8*i+d) (8*j+e) = b) ∧
    (∀ i j d e : ℤ, (d = -4 ∨ d = 4 ∨ d = -1 ∨ d = 1) →
      (e = -4 ∨ e = 4 ∨ e = -1 ∨ e = 1) → mark t (8*i+d) (8*j+e) = blank) ∧
    (∀ r s : ℤ, (∀ i j : ℤ, mark t (i+r) (j+s) = blank ↔ mark t i j = blank) →
      r = 0 ∧ s = 0) ∧
    (∀ R : ℕ, ∃ L : ℤ, 0 < L ∧ ∀ m n i j : ℤ, -(R:ℤ) ≤ i → i ≤ R →
      -(R:ℤ) ≤ j → j ≤ R →
      mark t (i + (8*m+1)*L) (j + (8*n+1)*L) = mark t i j)

theorem main : Claim := by
  sorry
end OMA.S_mo_499190
