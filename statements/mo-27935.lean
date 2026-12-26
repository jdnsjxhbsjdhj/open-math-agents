import Mathlib

/-!
# Blowing up downstairs and blowing up upstairs

Source: https://mathoverflow.net/questions/27935

For a map X to Y of relative curves and a centre at a node x y = t^n of Y, for instance (x, t) or (x, t^2),
the question asks how blowing up the preimage of the centre in X compares with blowing up
centres of the same kind on X, and with normalizing.

A blow-up is described by its charts: for an ideal J of a domain B with fraction field K and a in J,
the chart where a generates J is the subring B[J / a] of K, and the chart of the normalized blow-up is its
integral closure in K. The theorem says:
1. the blow-up of X at the pulled back ideal I B is obtained from the blow-up of Y at I by adjoining B (this is the
strict transform of the fibre product);
2. two centres one of which is a reduction of the other have the same normalized blow-up, and powers of a centre
have the same blow-up;
3. so if x = u ^ e upstairs, the centre (x, t ^ (e j)) downstairs and the centre (u, t ^ j) upstairs have the same
normalized blow-up;
4. on a node u v = t ^ m upstairs with m, e at least 2, the pull back (u ^ e, t) of (x, t) does not have the same normalized
blow-up as (u, t): the ideal (u, t) does not even become locally principal there.
-/

namespace OMA.S_mo_27935

/-- The chart B[J / a] of the blow-up of J, as a subalgebra of the fraction field. -/
def chart {B : Type} [CommRing B] (K : Type) [Field K] [Algebra B K] (J : Ideal B) (a : B) :
    Subalgebra B K :=
  Algebra.adjoin B {z | ∃ j ∈ J, z = algebraMap B K j / algebraMap B K a}

/-- The chart of the normalized blow-up: the integral closure of the chart in the fraction field. -/
def nchart {B : Type} [CommRing B] (K : Type) [Field K] [Algebra B K] (J : Ideal B) (a : B) :
    Set K :=
  {z | IsIntegral (chart K J a) z}

/-- The coordinate ring k[u, v, t] / (u v - t ^ m) of a node. -/
abbrev Node (k : Type) [Field k] (m : ℕ) : Type :=
  MvPolynomial (Fin 3) k ⧸ Ideal.span
    {(MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ m : MvPolynomial (Fin 3) k)}

/-- The function u on the node. -/
noncomputable def u (k : Type) [Field k] (m : ℕ) : Node k m := Ideal.Quotient.mk _ (MvPolynomial.X 0)
/-- The function t on the node, the uniformizer of the base. -/
noncomputable def t (k : Type) [Field k] (m : ℕ) : Node k m := Ideal.Quotient.mk _ (MvPolynomial.X 2)

theorem main :
    -- 1. charts of the blow-up of the pulled back centre
    (∀ (A B K : Type) [CommRing A] [CommRing B] [Field K] [Algebra B K] (φ : A →+* B)
      (I : Ideal A) (a : A),
      chart K (I.map φ) (φ a) =
        Algebra.adjoin B {z | ∃ i ∈ I, z = algebraMap B K (φ i) / algebraMap B K (φ a)}) ∧
    -- 2. a reduction has the same normalized blow-up, and its elements give enough charts
    (∀ (B K : Type) [CommRing B] [Field K] [Algebra B K] (J J' : Ideal B) (n : ℕ),
      J'.FG → J ≤ J' → J * J' ^ n = J' ^ (n + 1) →
      (∀ a ∈ J, algebraMap B K a ≠ 0 → nchart K J a = nchart K J' a) ∧
      (∀ a ∈ J', algebraMap B K a ≠ 0 →
        (1 : K) ∈ Submodule.span (chart K J' a) {z | ∃ j ∈ J, z = algebraMap B K j / algebraMap B K a})) ∧
    (∀ (B K : Type) [CommRing B] [Field K] [Algebra B K] (J : Ideal B) (e : ℕ), 1 ≤ e →
      ∀ a ∈ J, algebraMap B K a ≠ 0 → chart K (J ^ e) (a ^ e) = chart K J a) ∧
    -- 3. the centre (x, t ^ (e j)) downstairs, x = u ^ e, and the centre (u, t ^ j) upstairs
    (∀ (A B K : Type) [CommRing A] [CommRing B] [Field K] [Algebra B K] (φ : A →+* B)
      (x s : A) (u : B) (e j : ℕ), 1 ≤ e → φ x = u ^ e →
      algebraMap B K u ≠ 0 → algebraMap B K (φ s) ≠ 0 →
      nchart K ((Ideal.span {x, s ^ (e * j)}).map φ) (φ x) = nchart K (Ideal.span {u, φ s ^ j}) u ∧
      nchart K ((Ideal.span {x, s ^ (e * j)}).map φ) (φ (s ^ (e * j))) =
        nchart K (Ideal.span {u, φ s ^ j}) (φ s ^ j)) ∧
    -- 4. on a node, on the normalized blow-up of (u ^ e, t) the ideal (u, t) is not locally principal
    (∀ (k : Type) [Field k] (m e : ℕ), 2 ≤ m → 2 ≤ e → IsDomain (Node k m) ∧
      ∀ (K : Type) [Field K] [Algebra (Node k m) K] [IsFractionRing (Node k m) K],
        let r : K := algebraMap (Node k m) K (u k m) / algebraMap (Node k m) K (t k m)
        ¬ ∃ s1 ∈ nchart K (Ideal.span {u k m ^ e, t k m}) (t k m),
          ∃ s2 ∈ nchart K (Ideal.span {u k m ^ e, t k m}) (t k m), s1 + s2 = 1 ∧
            s1 * r ∈ nchart K (Ideal.span {u k m ^ e, t k m}) (t k m) ∧
            s2 * r⁻¹ ∈ nchart K (Ideal.span {u k m ^ e, t k m}) (t k m)) := by
  sorry

end OMA.S_mo_27935
