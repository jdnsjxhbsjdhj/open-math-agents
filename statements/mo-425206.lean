import Mathlib

/-!
# Higher dimensional formal group laws: one-dimensional summands and idempotents

Source: https://mathoverflow.net/questions/425206

The post asks whether formal group laws of dimension n are of use in chromatic homotopy, where the Landweber exact functor theorem and the Morava
E-theories only accept one-dimensional ones. The way they are used (topological automorphic forms) is to start with the n-dimensional formal
group of an abelian variety and to cut out a one-dimensional summand by an idempotent. The theorem is the algebra of this step.
1. Let F be a commutative formal group law of dimension n over any commutative ring R, and e an idempotent endomorphism of F whose matrix of linear
   coefficients is b_i c_j with sum c_i b_i = 1. Then e splits: there is a commutative one-dimensional formal group law G that is a direct summand of F with
   projector e. So G can be fed into the one-dimensional theory.
2. Every one-dimensional summand arises in this way.
3. The idempotent is a real restriction: over a domain of characteristic 2 the two-dimensional formal group law (x0 + y0, x1 + y1 + x0 y0) of Witt vectors of
   length two has no one-dimensional summand at all, so it is not a product of one-dimensional formal group laws either.
-/

namespace OMA.S_mo_425206

open MvPowerSeries in
/-- The sum of two points a and b with respect to an n-tuple of power series F in 2n variables: the tuple F(a, b). -/
noncomputable def sumOf {R : Type} [CommRing R] {n : ℕ} (F : Fin n → MvPowerSeries (Fin n ⊕ Fin n) R) {T : Type}
    (a b : Fin n → MvPowerSeries T R) : Fin n → MvPowerSeries T R :=
  fun i => subst (Sum.elim a b) (F i)

open MvPowerSeries in
/-- An n-dimensional commutative formal group law over R. -/
structure FGL (n : ℕ) (R : Type) [CommRing R] where
  F : Fin n → MvPowerSeries (Fin n ⊕ Fin n) R
  const : ∀ i, constantCoeff (F i) = 0
  add_zero : sumOf F (fun j => (X j : MvPowerSeries (Fin n) R)) (fun _ => 0) = fun j => X j
  zero_add : sumOf F (fun _ => 0) (fun j => (X j : MvPowerSeries (Fin n) R)) = fun j => X j
  comm : sumOf F (fun j => (X (Sum.inr j) : MvPowerSeries (Fin n ⊕ Fin n) R)) (fun j => X (Sum.inl j)) = F
  assoc : sumOf F (sumOf F (fun j => (X (Sum.inl j) : MvPowerSeries (Fin n ⊕ Fin n ⊕ Fin n) R)) (fun j => X (Sum.inr (Sum.inl j))))
      (fun j => X (Sum.inr (Sum.inr j))) =
    sumOf F (fun j => X (Sum.inl j)) (sumOf F (fun j => X (Sum.inr (Sum.inl j))) (fun j => X (Sum.inr (Sum.inr j))))

open MvPowerSeries in
/-- The endomorphisms of F: tuples of n power series without constant term with e(F(x, y)) = F(e(x), e(y)). -/
def FGL.IsEndo {n : ℕ} {R : Type} [CommRing R] (F : FGL n R) (e : Fin n → MvPowerSeries (Fin n) R) : Prop :=
  (∀ i, constantCoeff (e i) = 0) ∧
  ∀ i, subst F.F (e i) = sumOf F.F (fun j => subst (fun k => (X (Sum.inl k) : MvPowerSeries (Fin n ⊕ Fin n) R)) (e j))
    (fun j => subst (fun k => X (Sum.inr k)) (e j)) i

/-- The matrix of linear coefficients of a tuple of power series. -/
noncomputable def lin {n : ℕ} {R : Type} [CommRing R] (e : Fin n → MvPowerSeries (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  fun i j => MvPowerSeries.coeff (Finsupp.single j 1) (e i)

open MvPowerSeries in
/-- The one-dimensional formal group law G is a direct summand of F, via homomorphisms i : G ⟶ F and p : F ⟶ G with p(i(t)) = t. -/
def IsSummand {n : ℕ} {R : Type} [CommRing R] (F : FGL n R) (G : FormalGroup R) (i : Fin n → PowerSeries R) (p : MvPowerSeries (Fin n) R) : Prop :=
  (∀ j, PowerSeries.constantCoeff (i j) = 0) ∧ constantCoeff p = 0 ∧
  (∀ j, (i j).subst G.toPowerSeries =
    sumOf F.F (fun k => (i k).subst (X 0 : MvPowerSeries (Fin 2) R)) (fun k => (i k).subst (X 1 : MvPowerSeries (Fin 2) R)) j) ∧
  subst F.F p = subst ![subst (fun k => (X (Sum.inl k) : MvPowerSeries (Fin n ⊕ Fin n) R)) p, subst (fun k => X (Sum.inr k)) p] G.toPowerSeries ∧
  subst i p = (PowerSeries.X : PowerSeries R)

open MvPowerSeries in
theorem main :
    (∀ (R : Type) [CommRing R] (n : ℕ) (F : FGL n R) (e : Fin n → MvPowerSeries (Fin n) R) (b c : Fin n → R),
      F.IsEndo e → (∀ j, subst e (e j) = e j) → (∀ j k, lin e j k = b j * c k) → ∑ j, c j * b j = 1 →
      ∃ (G : FormalGroup R) (i : Fin n → PowerSeries R) (p : MvPowerSeries (Fin n) R),
        G.IsComm ∧ IsSummand F G i p ∧ ∀ j, (i j).subst p = e j) ∧
    (∀ (R : Type) [CommRing R] (n : ℕ) (F : FGL n R) (G : FormalGroup R) (i : Fin n → PowerSeries R) (p : MvPowerSeries (Fin n) R),
      IsSummand F G i p → ∃ (e : Fin n → MvPowerSeries (Fin n) R) (b c : Fin n → R), (∀ j, (i j).subst p = e j) ∧
        F.IsEndo e ∧ (∀ j, subst e (e j) = e j) ∧ (∀ j k, lin e j k = b j * c k) ∧ ∑ j, c j * b j = 1) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [CharP R 2], ∃ W : FGL 2 R,
      W.F = ![X (Sum.inl 0) + X (Sum.inr 0), X (Sum.inl 1) + X (Sum.inr 1) + X (Sum.inl 0) * X (Sum.inr 0)] ∧
      ∀ (G : FormalGroup R) (i : Fin 2 → PowerSeries R) (p : MvPowerSeries (Fin 2) R), ¬ IsSummand W G i p) := by
  sorry

end OMA.S_mo_425206
