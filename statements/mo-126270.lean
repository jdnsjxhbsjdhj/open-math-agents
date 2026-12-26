import Mathlib

/-!
# Every skein polynomial has a categorification with exact skein triangles

Source: https://mathoverflow.net/questions/126270

The question asks whether all knot polynomials derived from skein relations can be categorified.
In the weak sense (graded Euler characteristic, long exact sequences lifting the skein relation)
the answer is yes, for a formal reason, and `main` proves it.

`K` is the set of links (or diagrams), `Γ` is the group of exponents: `ℤ` for the Jones and the
Alexander-Conway polynomial, `ℤ × ℤ` for HOMFLY-PT and Kauffman. A Laurent polynomial is a finitely
supported function `Γ → ℤ`. A skein relation is a list of terms `± t^g * P(L)` with total sum zero;
a coefficient such as `t - t⁻¹` contributes one term for each monomial.

A bigraded vector space is given by its finite dimensions `d g i`, with `g : Γ` the quantum degree
and `i : ZMod 2` the homological parity. An exact hexagon is a long exact sequence of period two.
-/

namespace OMA.S_mo_126270

/-- Dimensions of a finite-dimensional vector space graded by `Γ` and by parity. -/
abbrev Dims (Γ : Type) := Γ → ZMod 2 → ℕ

/-- The graded Euler characteristic of `d` is the Laurent polynomial `p`. -/
def HasEuler {Γ : Type} (d : Dims Γ) (p : Γ →₀ ℤ) : Prop :=
  ∀ g, (d g 0 : ℤ) - d g 1 = p g

/-- The total dimension is finite. -/
def FiniteTotal {Γ : Type} (d : Dims Γ) : Prop := {x : Γ × ZMod 2 | d x.1 x.2 ≠ 0}.Finite

/-- One term `± t^g * P(L)` of a skein relation; `odd = 1` encodes the sign minus. -/
structure Term (K Γ : Type) where
  odd : ZMod 2
  deg : Γ
  link : K

/-- The Laurent polynomial of a term: `(-1)^odd * t^deg * P(link)`. -/
noncomputable def Term.value {K Γ : Type} [AddCommGroup Γ] (P : K → Γ →₀ ℤ) (t : Term K Γ) :
    Γ →₀ ℤ :=
  (if t.odd = 0 then (1 : ℤ) else -1) • (P t.link).mapDomain (fun g => g + t.deg)

/-- The bigraded vector space of a term: the one of the link, with both gradings shifted. -/
def Term.dims {K Γ : Type} [AddCommGroup Γ] (H : K → Dims Γ) (t : Term K Γ) : Dims Γ :=
  fun g i => H t.link (g - t.deg) (i + t.odd)

/-- In every quantum degree there is an exact hexagon
`... → A i → B i → C i → A (i + 1) → ...` over the field `k`. -/
def ExactTriangle (k : Type) [Field k] {Γ : Type} (A B C : Dims Γ) : Prop :=
  ∀ g, ∃ (a : ∀ i, (Fin (A g i) → k) →ₗ[k] (Fin (B g i) → k))
    (b : ∀ i, (Fin (B g i) → k) →ₗ[k] (Fin (C g i) → k))
    (c : ∀ i, (Fin (C g i) → k) →ₗ[k] (Fin (A g (i + 1)) → k)),
    ∀ i, Function.Exact (a i) (b i) ∧ Function.Exact (b i) (c i) ∧
      Function.Exact (c i) (a (i + 1))

theorem main :
    ∀ (k : Type) [Field k] (K Γ : Type) [AddCommGroup Γ] (P : K → Γ →₀ ℤ),
      ∃ H : K → Dims Γ,
        -- finite-dimensional spaces with graded Euler characteristic P
        (∀ L, FiniteTotal (H L) ∧ HasEuler (H L) (P L)) ∧
        -- they depend on the polynomial only, hence are invariant and carry no more information
        (∀ L L', H L = H L' ↔ P L = P L') ∧
        -- a relation with three terms, all coefficients being signed monomials, lifts to an exact
        -- triangle
        (∀ r s t : Term K Γ, r.value P + t.value P = s.value P →
          ExactTriangle k (r.dims H) (s.dims H) (t.dims H)) ∧
        -- a relation with any number of terms lifts to a tower of exact triangles which begins
        -- and ends with zero and whose layers are the shifted spaces of the links involved
        (∀ (n : ℕ) (t : Fin n → Term K Γ), ∑ j, (t j).value P = 0 →
          ∃ X : ℕ → Dims Γ, X 0 = 0 ∧ X n = 0 ∧ (∀ j, FiniteTotal (X j)) ∧
            ∀ j : Fin n, ExactTriangle k (X j) (X (j + 1)) ((t j).dims H)) := by
  sorry

end OMA.S_mo_126270
