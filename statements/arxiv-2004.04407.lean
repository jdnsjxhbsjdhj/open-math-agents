import Mathlib

/-!
# The parity property of dual unit balls of Thurston norms is mod 2 linearity of the norm

Source: https://arxiv.org/abs/2004.04407
Credit: @Kay0k1

The dual unit ball of a Thurston norm is a polytope with integer vertices, and all its vertices are congruent mod 2 (the parity
property).  The article recalls that it is not known if this parity property is sufficient for a symmetric integer polytope of
dimension at least 3 to be the dual unit ball of a Thurston norm.

main describes the parity property in terms of the norm alone.  V is a finite nonempty set of integer vectors (for example the set
of vertices of the polytope, or any finite set of integer points with the same convex hull) and N(a) = max over v in V of <v, a> is
the norm with dual unit ball conv(V), restricted to the lattice.  A vertex is a point of V which is the only maximum on V of some
real linear form (an exposed point of conv(V)).
1. All vertices are congruent mod 2 if and only if N(a + b) = N(a) + N(b) mod 2 for all integer vectors a, b.
2. In this case N(a) = <v, a> mod 2 for every vertex v and every integer vector a.
3. For every integer vector a the value N(a) is attained at a vertex.
-/

namespace OMA.S_arxiv_2004_04407

/-- The pairing of two integer vectors. -/
def pair {n : ℕ} (v a : Fin n → ℤ) : ℤ := ∑ i, v i * a i

/-- The pairing of an integer vector with a real vector. -/
def pairR {n : ℕ} (v : Fin n → ℤ) (x : Fin n → ℝ) : ℝ := ∑ i, (v i : ℝ) * x i

/-- The norm with dual unit ball conv(V), on integer vectors: the largest pairing with a point of V. -/
def dualNorm {n : ℕ} (V : Finset (Fin n → ℤ)) (hV : V.Nonempty) (a : Fin n → ℤ) : ℤ := V.sup' hV (fun v => pair v a)

/-- v is a vertex of conv(V): some real linear form has its only maximum on V at v. -/
def IsVertex {n : ℕ} (V : Finset (Fin n → ℤ)) (v : Fin n → ℤ) : Prop :=
  v ∈ V ∧ ∃ x : Fin n → ℝ, ∀ u ∈ V, u ≠ v → pairR u x < pairR v x

theorem main :
    ∀ (n : ℕ) (V : Finset (Fin n → ℤ)) (hV : V.Nonempty),
      ((∀ v w, IsVertex V v → IsVertex V w → ∀ i, v i ≡ w i [ZMOD 2]) ↔
        (∀ a b, dualNorm V hV (a + b) ≡ dualNorm V hV a + dualNorm V hV b [ZMOD 2])) ∧
      ((∀ v w, IsVertex V v → IsVertex V w → ∀ i, v i ≡ w i [ZMOD 2]) →
        ∀ v, IsVertex V v → ∀ a, dualNorm V hV a ≡ pair v a [ZMOD 2]) ∧
      (∀ a, ∃ v, IsVertex V v ∧ dualNorm V hV a = pair v a) := by
  sorry

end OMA.S_arxiv_2004_04407
