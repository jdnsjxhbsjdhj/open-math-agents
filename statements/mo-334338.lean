import Mathlib

/-!
# Families over the line and their generic fibre: the theorem of Tsen

Source: https://mathoverflow.net/questions/334338
Credit: @Kay0k1

The post asks for cases in which facts about a family X → S over an algebraically closed field k follow from classical algebraic
geometry of the generic fibre, which lives over the larger field K = k(S).  main proves a basic example completely: S is the affine line
with coordinate t, and X is a family of hypersurfaces of degree d in projective space of dimension n - 1, with 0 < d < n.  Conic
bundles are the case d = 2, n = 3.

1. The generic fibre: a form of degree d in n > d variables over K = k(t) has a nontrivial zero in K.  This is the theorem of Tsen.
2. The family: if F is a form of degree d in n > d variables with coefficients in k[t], then the family has a section over the whole
   line.  The section is given by polynomials s_1(t), ..., s_n(t) which satisfy F = 0 and which have no common zero, so for each point
   t of the line the values s_i(t) are a point of the fibre over t.
3. The condition d < n is needed, and fibres over closed points do not see the obstruction.  For x^2 - t y^2, with d = n = 2, each
   fibre over a point of the line has a point, but the generic fibre has no point over K.
   It has a point over each field extension of K which contains a square root of t, for example over the algebraic closure of K.
-/

namespace OMA.S_mo_334338

/-- The form x^2 - t y^2 with coefficients in k[t]. -/
noncomputable def twist (k : Type) [Field k] : MvPolynomial (Fin 2) (Polynomial k) :=
  MvPolynomial.X 0 ^ 2 - MvPolynomial.C Polynomial.X * MvPolynomial.X 1 ^ 2

theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k],
      (∀ (n d : ℕ) (F : MvPolynomial (Fin n) (RatFunc k)), F.IsHomogeneous d → 0 < d → d < n →
        ∃ x : Fin n → RatFunc k, x ≠ 0 ∧ MvPolynomial.eval x F = 0) ∧
      (∀ (n d : ℕ) (F : MvPolynomial (Fin n) (Polynomial k)), F.IsHomogeneous d → 0 < d → d < n →
        ∃ s : Fin n → Polynomial k, MvPolynomial.eval s F = 0 ∧
          ∀ t : k, (fun i => (s i).eval t) ≠ 0 ∧
            MvPolynomial.eval (fun i => (s i).eval t) (MvPolynomial.map (Polynomial.evalRingHom t) F) = 0) ∧
      ((twist k).IsHomogeneous 2 ∧
        (∀ t : k, ∃ x : Fin 2 → k, x ≠ 0 ∧
          MvPolynomial.eval x (MvPolynomial.map (Polynomial.evalRingHom t) (twist k)) = 0) ∧
        (∀ x : Fin 2 → RatFunc k,
          MvPolynomial.eval x (MvPolynomial.map (algebraMap (Polynomial k) (RatFunc k)) (twist k)) = 0 → x = 0) ∧
        (∃ x : Fin 2 → AlgebraicClosure (RatFunc k), x ≠ 0 ∧
          MvPolynomial.eval x (MvPolynomial.map ((algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k))).comp
            (algebraMap (Polynomial k) (RatFunc k))) (twist k)) = 0)) := by
  sorry

end OMA.S_mo_334338
