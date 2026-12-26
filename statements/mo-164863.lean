import Mathlib

/-!
# Refined wall-crossing factors from quiver representations over finite fields

Source: https://mathoverflow.net/questions/164863
Credit: @Kay0k1

The post asks about methods for BPS and Donaldson-Thomas invariants of toric Calabi-Yau threefolds described by quivers: which
invariants are only numerical and which can be refined, and how the methods are related to wall-crossing formulas.
main proves the two basic wall-crossing formulas in refined form, as identities between numbers of representations of quivers
over a finite field F with q elements.  A groupoid of representations is counted with weight 1 / (order of the
automorphism group), so the representations of dimension n of a quiver with one vertex and no arrows contribute 1 / |GL_n(F)|.

* Framed wall-crossing.  A framed representation of dimension k with m framing arrows is a family of m vectors in F^k, and it
  is stable when they span F^k.  framed F m counts the stable ones and unframed F the representations without framing.
* Primitive wall-crossing.  For the quiver with two vertices and one arrow, on one side of the wall only the simple
  representations S1 and S2 are stable, and on the other side also their extension S12 of dimension (1, 1).  The product tw
  records the numbers of extensions.
-/

namespace OMA.S_mo_164863

open Matrix

section

variable (F : Type) [Field F] [Fintype F]

/-- The order of GL_n(F). -/
noncomputable def gl (n : ℕ) : ℚ := Nat.card (GL (Fin n) F)

/-- The number of elements of F. -/
noncomputable def q : ℚ := Fintype.card F

/-- The number of stable framed representations of dimension k with m framing arrows, up to isomorphism. -/
noncomputable def stable (m k : ℕ) : ℚ :=
  Nat.card {v : Fin m → (Fin k → F) // Submodule.span F (Set.range v) = ⊤} / gl F k

/-- The refined generating function of the stable framed representations. -/
noncomputable def framed (m : ℕ) : PowerSeries ℚ := PowerSeries.mk fun k => q F ^ (k.choose 2) * stable F m k

/-- The refined generating function of the representations without framing. -/
noncomputable def unframed : PowerSeries ℚ := PowerSeries.mk fun n => q F ^ (n.choose 2) / gl F n

/-- The Euler form of the quiver with two vertices and one arrow from the first to the second. -/
def euler (d e : ℕ × ℕ) : ℤ := d.1 * e.1 + d.2 * e.2 - d.1 * e.2

/-- The twisted product.  It weighs the pairs of a subrepresentation of class e and a quotient of class h by the power of q that
counts the extensions. -/
noncomputable def tw (f g : ℕ × ℕ → ℚ) (d : ℕ × ℕ) : ℚ :=
  ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d.1, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal d.2,
    q F ^ (-euler (x.2, y.2) (x.1, y.1)) * f (x.1, y.1) * g (x.2, y.2)

/-- The count of the sums of copies of the simple representation at the first vertex. -/
noncomputable def S1 (d : ℕ × ℕ) : ℚ := if d.2 = 0 then 1 / gl F d.1 else 0

/-- The count of the sums of copies of the simple representation at the second vertex. -/
noncomputable def S2 (d : ℕ × ℕ) : ℚ := if d.1 = 0 then 1 / gl F d.2 else 0

/-- The count of the sums of copies of the indecomposable representation of dimension (1, 1): the arrow is invertible. -/
noncomputable def S12 (d : ℕ × ℕ) : ℚ := if d.1 = d.2 then 1 / gl F d.1 else 0

/-- The count of all representations of dimension d. -/
noncomputable def all (d : ℕ × ℕ) : ℚ := Nat.card (Matrix (Fin d.2) (Fin d.1) F) / (gl F d.1 * gl F d.2)

end

theorem main :
    (∀ (F : Type) [Field F] [Fintype F],
      -- the framed generating function is a finite product
      (∀ m : ℕ, framed F m = ∏ j ∈ Finset.range m, (1 + PowerSeries.C (q F ^ j) * PowerSeries.X)) ∧
      -- framed wall-crossing: rescaling the unframed series by q ^ m multiplies it by the framed one
      (∀ m : ℕ, PowerSeries.rescale (q F ^ m) (unframed F) = framed F m * unframed F) ∧
      -- primitive wall-crossing: the products over the stable objects on the two sides of the wall agree, and both count all
      -- representations
      (tw F (S2 F) (S1 F) = all F ∧ tw F (tw F (S1 F) (S12 F)) (S2 F) = all F)) ∧
    -- the framed counts are polynomials in q, and their values at q = 1 give the numerical wall-crossing factor (1 + x) ^ m
    (∀ m : ℕ, ∃ P : ℕ → Polynomial ℤ,
      (∀ (F : Type) [Field F] [Fintype F] (k : ℕ), stable F m k = ((P k).eval (Fintype.card F : ℤ) : ℤ)) ∧
      ∀ k, (P k).eval 1 = m.choose k) := by
  sorry

end OMA.S_mo_164863
