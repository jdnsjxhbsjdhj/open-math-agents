import Mathlib

/-!
# Kazhdan--Lusztig map: conjugacy classes attached to pro-unipotent radicals of parahorics in type A

Source: https://mathoverflow.net/questions/247824

By Kazhdan--Lusztig an irreducible constructible subset Y of a maximal parahoric subalgebra determines a conjugacy class
c(Y) in the Weyl group: the type of the Cartan subalgebra centralizing a generic element of Y. The question applies this
to the pro-unipotent radical of a parahoric P.

Here the Lie algebra is gl_n (sl_n differs by scalars), F = C((t)), A = C[[t]]. A regular semisimple matrix over F has type
the partition mu of n (a conjugacy class of S_n) when its characteristic polynomial is a product of distinct
irreducible factors over F of degrees mu: these degrees are the cycle lengths of a topological generator of the Galois group
acting on the eigenvalues.

* Iwahori subalgebra: the pro-unipotent radical consists of the matrices over A which are strictly upper triangular modulo
  t. If the n affine simple root coordinates of M (the entries (i, i+1) modulo t, and the entry (n, 1) modulo t^2) are all
  nonzero, then the type of M is the class of the n-cycle. So the class of the radical is the Coxeter class.
* Hyperspecial parahoric gl_n(A): the radical is t gl_n(A). If the leading coefficient matrix of M has separable
  characteristic polynomial, then the type of M is the class of the identity.

Both genericity conditions are nonvanishing of a polynomial in finitely many coefficients, and are satisfied by some element
of the radical, so they define nonempty open subsets. Intermediate parahorics and other types are not treated.
-/

open PowerSeries Polynomial

namespace OMA.S_mo_247824

/-- Matrices over C[[t]], as the Lie algebra gl_n(A). -/
abbrev Mat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ⟦X⟧

/-- The matrix over C((t)) defined by M is regular semisimple of the type given by the multiset mu of cycle lengths:
its characteristic polynomial is squarefree and is a product of monic irreducible factors of degrees mu. -/
def HasType {n : ℕ} (M : Mat n) (mu : Multiset ℕ) : Prop :=
  Squarefree (M.map (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ))).charpoly ∧
    ∃ s : Multiset (Polynomial (LaurentSeries ℂ)), (∀ p ∈ s, p.Monic ∧ Irreducible p) ∧
      s.prod = (M.map (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ))).charpoly ∧ s.map natDegree = mu

/-- The pro-unipotent radical of the standard Iwahori subalgebra. -/
def iwahoriRadical (n : ℕ) : Set (Mat n) := {M | ∀ i j, j ≤ i → constantCoeff (M i j) = 0}

/-- All affine simple root coordinates of M are nonzero. -/
def AffineGeneric {m : ℕ} (M : Mat (m + 1)) : Prop :=
  (∀ i : Fin m, constantCoeff (M i.castSucc i.succ) ≠ 0) ∧ PowerSeries.coeff 1 (M (Fin.last m) 0) ≠ 0

/-- The pro-unipotent radical of the hyperspecial parahoric gl_n(A). -/
def hyperspecialRadical (n : ℕ) : Set (Mat n) := {M | ∀ i j, constantCoeff (M i j) = 0}

/-- The leading coefficient matrix of an element of the hyperspecial radical has distinct eigenvalues. -/
def LeadingGeneric {n : ℕ} (M : Mat n) : Prop := (M.map (PowerSeries.coeff 1)).charpoly.Separable

theorem main :
    (∀ (m : ℕ), (∃ M ∈ iwahoriRadical (m + 1), AffineGeneric M) ∧
      ∀ M ∈ iwahoriRadical (m + 1), AffineGeneric M → HasType M {m + 1}) ∧
    (∀ (n : ℕ), (∃ M ∈ hyperspecialRadical n, LeadingGeneric M) ∧
      ∀ M ∈ hyperspecialRadical n, LeadingGeneric M → HasType M (Multiset.replicate n 1)) := by
  sorry

end OMA.S_mo_247824
