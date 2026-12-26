import Mathlib

/-!
# Formal good reduction of elliptic curves is algebraic over every complete non-archimedean field

Source: https://mathoverflow.net/questions/394362
Credit: @Kay0k1

The post asks whether a formal abelian model of an abelian variety A over a complete non-archimedean field k is the completion of an
abelian scheme over the ring of integers O, when k is not assumed to be discretely valued.  main proves this in dimension 1, in the
language of Weierstrass equations.  The value group of k is arbitrary.

Conventions.  O is the ring of integers of k and π is an element of k with 0 < |π| < 1.  An elliptic curve over a local ring R is given
by a Weierstrass equation with invertible discriminant, and two equations give isomorphic curves if and only if they differ by an
admissible change of variables.  A formal elliptic curve over Spf O is a sequence of elliptic curves E_n over O/π^(n+1) with
isomorphisms between the reduction of E_(n+1) and E_n.
1. Each formal elliptic curve is the completion of an elliptic curve over O.
2. This elliptic curve is unique up to a unique isomorphism compatible with the formal curve.
3. Each isomorphism over k between the generic fibres of two elliptic curves over O comes from a unique isomorphism over O.  So an
   elliptic curve over k has at most one good model over O.
-/

namespace OMA.S_mo_394362

open WeierstrassCurve

/-- The ring of integers of a non-archimedean field. -/
noncomputable abbrev Int (k : Type) [NontriviallyNormedField k] [IsUltrametricDist k] : ValuationSubring k :=
  (NormedField.valuation (K := k)).valuationSubring

variable {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k]

/-- The ring O/π^(n+1). -/
noncomputable abbrev Level (π : Int k) (n : ℕ) : Type := Int k ⧸ Ideal.span {π ^ (n + 1)}

/-- The reduction map from O to O/π^(n+1). -/
noncomputable abbrev red (π : Int k) (n : ℕ) : Int k →+* Level π n := Ideal.Quotient.mk _

/-- The transition map from O/π^(n+2) to O/π^(n+1). -/
noncomputable abbrev trans (π : Int k) (n : ℕ) : Level π (n + 1) →+* Level π n :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow π (Nat.le_succ (n + 1))))

/-- A formal elliptic curve over Spf O: elliptic curves over all O/π^(n+1) with isomorphisms between consecutive reductions. -/
structure FormalEllipticCurve (π : Int k) where
  curve : ∀ n, WeierstrassCurve (Level π n)
  elliptic : ∀ n, (curve n).IsElliptic
  iso : ∀ n, VariableChange (Level π n)
  iso_smul : ∀ n, iso n • (curve (n + 1)).map (trans π n) = curve n

/-- An isomorphism between the completion of a curve E over O and a formal elliptic curve F. -/
structure CompletionIso {π : Int k} (E : WeierstrassCurve (Int k)) (F : FormalEllipticCurve π) where
  iso : ∀ n, VariableChange (Level π n)
  iso_smul : ∀ n, iso n • E.map (red π n) = F.curve n
  compatible : ∀ n, F.iso n * (iso (n + 1)).map (trans π n) = iso n

theorem main :
    ∀ (k : Type) [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k] (π : Int k),
      0 < ‖(π : k)‖ → ‖(π : k)‖ < 1 →
      (∀ F : FormalEllipticCurve π, ∃ E : WeierstrassCurve (Int k), E.IsElliptic ∧ Nonempty (CompletionIso E F)) ∧
      (∀ (F : FormalEllipticCurve π) (E E' : WeierstrassCurve (Int k)) (c : CompletionIso E F) (c' : CompletionIso E' F),
        ∃! C : VariableChange (Int k), C • E = E' ∧ ∀ n, c'.iso n * C.map (red π n) = c.iso n) ∧
      (∀ E E' : WeierstrassCurve (Int k), E.IsElliptic → E'.IsElliptic →
        ∀ C : VariableChange k, C • E.map (algebraMap (Int k) k) = E'.map (algebraMap (Int k) k) →
          ∃! D : VariableChange (Int k), D.map (algebraMap (Int k) k) = C ∧ D • E = E') := by
  sorry

end OMA.S_mo_394362
