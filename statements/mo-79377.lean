import Mathlib

/-!
# Explicit Serre duality on projective space over an arbitrary field

Source: https://mathoverflow.net/questions/79377

The question asks for an explicit form of Serre duality over an arbitrary field, without differential forms and
integration.

Projective n-space, n at least 1, with the standard cover U_0, ..., U_n. Sections of O(m) over intersections of the U_i are Laurent
polynomials of degree m whose exponents are nonnegative at the variables that are not inverted. So H^0(O(m)) is the space of
Laurent polynomials that are sections on every U_i, and H^n(O(m)) is the space of all Laurent polynomials of
degree m modulo the sum of the sections over the intersections of all but one of the U_i (Cech cohomology). The canonical sheaf is O(-n-1).

The theorem: the pairing which sends (f, g) to the coefficient of 1/(x_0 ... x_n) in f g is well defined between H^0(O(m)) and
H^n(O(-n-1-m)), and it is perfect for every integer m and every field. H^0(O(m)) consists of ordinary polynomials.
Exercise III.7.4 itself and varieties other than projective space are not treated.
-/

namespace OMA.S_mo_79377

variable (k : Type) [Field k] (n : ℕ)

/-- Laurent polynomials in x_0, ..., x_n, as the group algebra of the group of exponents. -/
abbrev Laurent : Type := AddMonoidAlgebra k (Fin (n + 1) → ℤ)

/-- Sections of O(m) on the intersection of the U_i with i in S. -/
noncomputable def sections (m : ℤ) (S : Set (Fin (n + 1))) : Submodule k (Laurent k n) :=
  AddMonoidAlgebra.supported k k {e : Fin (n + 1) → ℤ | ∑ i, e i = m ∧ ∀ i, i ∉ S → 0 ≤ e i}

/-- H^0(O(m)): sections over all the U_i which agree on overlaps. -/
noncomputable def H0 (m : ℤ) : Submodule k (Laurent k n) := ⨅ i, sections k n m {i}

/-- Coboundaries in top degree, inside the sections of O(m) over the intersection of all U_i. -/
noncomputable def coboundaries (m : ℤ) : Submodule k (sections k n m Set.univ) :=
  (⨆ i, sections k n m {i}ᶜ).comap (sections k n m Set.univ).subtype

/-- H^n(O(m)) as Cech cohomology. -/
abbrev Hn (m : ℤ) : Type := sections k n m Set.univ ⧸ coboundaries k n m

/-- The residue: the coefficient of 1/(x_0 ... x_n). -/
noncomputable def residue (f : Laurent k n) : k := f.coeff (fun _ => -1)

theorem main : ∀ (k : Type) [Field k] (n : ℕ), 1 ≤ n →
    (∀ (m : ℤ) (f : Laurent k n), f ∈ H0 k n m ↔ f ∈ sections k n m ∅) ∧
    (∀ m : ℤ, ∃ B : H0 k n m →ₗ[k] Hn k n (-(n + 1) - m) →ₗ[k] k,
      (∀ (f : H0 k n m) (g : sections k n (-(n + 1) - m) Set.univ),
        B f (Submodule.Quotient.mk g) = residue k n (f.1 * g.1)) ∧
      FiniteDimensional k (H0 k n m) ∧ FiniteDimensional k (Hn k n (-(n + 1) - m)) ∧
      Function.Bijective B ∧ Function.Bijective B.flip) := by
  sorry

end OMA.S_mo_79377
