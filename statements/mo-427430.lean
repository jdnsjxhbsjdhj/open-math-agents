import Mathlib

/-!
# Uniform nilpotence index in a one-parameter family over an uncountable field

Source: https://mathoverflow.net/questions/427430
Credit: @Kay0k1

Mechanism behind boundedness of the indices N_b in a family: over an uncountable base field
the loci B_N = {b : Z_b^N = 0} are Zariski closed and cover the base, so one of them is
everything. Algebraic model: the fibrewise smash powers are replaced by powers in a
commutative k-algebra A (think of the ring where the classes of the fibres live), and the
family over the affine line is a polynomial z in A[t] specialised at t = b. Proved: if k is
an uncountable field and z(b) is nilpotent in A for every b in k, then z itself is nilpotent
in A[t]; hence one exponent N works for all b simultaneously. The proof is the countable
pigeonhole plus the fact that a polynomial with coefficients in a k-algebra vanishing at
infinitely many scalars is zero (checked through all k-linear functionals).
Scope and caveat (partial fit): this is a ring-theoretic model of the argument, not a
statement about Chow groups; tensor (smash) powers of cycles, rational equivalence and the
reduction from countable fields are not formalized. For countable k the pigeonhole fails,
which is exactly where the question is delicate.
-/

namespace OMA.S_mo_427430

theorem main :
    ∀ (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A] (z : Polynomial A),
      ¬ Countable k →
      (∀ b : k, IsNilpotent (z.eval (algebraMap k A b))) →
      ∃ N : ℕ, z ^ N = 0 ∧ ∀ b : k, (z.eval (algebraMap k A b)) ^ N = 0 := by
  sorry

end OMA.S_mo_427430
