import Mathlib

/-!
# The comparison map from the periodic resolution into an acyclic equivariant complex

Source: https://mathoverflow.net/questions/313053

The question asks how the little n-disks structure maps of an n-fold loop space produce the
equivariant map theta on the m-skeleton of the standard periodic resolution W of a cyclic
group of order p, as required by the general algebraic approach to Steenrod operations. The
bridge is a comparison map: W has one free generator e_i in each degree, with boundary T - 1
from odd to even degrees and the norm N = 1 + T + ... + T^(p-1) from even to odd degrees, and
the chains Y of the configuration space of p points in R^n are a free equivariant complex
which is acyclic below degree n - 1. main proves the algebraic step: for any complex Y with an
action of T of order p commuting with the boundary, an invariant augmentation onto A, and
exactness in degrees 0 to m - 1, there are elements e i of Y i with e 0 lifting a given value
of the augmentation and with d e (i+1) = (T - 1) e i for even i and d e (i+1) = N e i for
odd i, for all i + 1 at most m. These elements are exactly an equivariant chain map from the
m-skeleton of W to Y; composing it with the structure map gives theta.
-/

namespace OMA.S_mo_313053

theorem main : ∀ (p m : ℕ) (Y : ℕ → Type) [∀ i, AddCommGroup (Y i)] (A : Type) [AddCommGroup A]
    (T : ∀ i, Y i →+ Y i) (d : ∀ i, Y (i + 1) →+ Y i) (ε : Y 0 →+ A) (a : A),
    (∀ i y, d i (T (i + 1) y) = T i (d i y)) →
    (∀ y, ε (T 0 y) = ε y) →
    (∀ i y, (T i)^[p] y = y) →
    (∃ y, ε y = a) →
    (∀ y, ε y = 0 → ∃ z, d 0 z = y) →
    (∀ i, i + 1 < m → ∀ y : Y (i + 1), d i y = 0 → ∃ z, d (i + 1) z = y) →
    ∃ e : ∀ i, Y i, ε (e 0) = a ∧ ∀ i, i + 1 ≤ m →
      d i (e (i + 1)) =
        if Even i then T i (e i) - e i else ∑ k ∈ Finset.range p, (T i)^[k] (e i) := by
  sorry

end OMA.S_mo_313053
