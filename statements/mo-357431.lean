import Mathlib

/-!
# Cohomology of a sheaf on a space with two strata from the cohomology of the strata

Source: https://mathoverflow.net/questions/357431

The post asks whether the cohomology groups of a constructible sheaf F of vector spaces on a stratified space X can be recovered from
the cohomology groups with coefficients in the corresponding local systems on the strata together with the induced linear maps
between them. We prove that the answer is yes for stratifications with two strata, a closed stratum Z and its open
complement U.

Data. N is an open neighbourhood of Z. For a constructible sheaf and a conical (tubular) neighbourhood N, the group H^n(N, F) is the
cohomology of Z with coefficients in the local system F|Z, and H^n(N minus Z, F) is the cohomology of the link part, with
coefficients in the restriction of the local system F|U; the two restriction maps to H^n(N minus Z, F) are the maps by which the exit
paths glue the two local systems. This identification is standard and is only used to interpret the statement: the theorem holds for
every open neighbourhood N of Z and every sheaf F.

The theorem. Let F on X and F' on X' be sheaves with an action of a field k (sheaves of k-vector spaces) on two spaces with two strata.
Suppose given k-linear isomorphisms between the cohomology groups on U, on N and on N minus Z, compatible with the restriction maps.
Then for all n there is a k-linear isomorphism from H^n(X, F) to H^n(X', F') compatible with the restrictions to U and N.
In other words the groups H^n(X, F) with their restriction maps are determined up to isomorphism by the strata data.

Here H^n(V, F) is the sheaf cohomology of Mathlib, an Ext group in the category of abelian sheaves on X.
-/

open CategoryTheory Opposite TopologicalSpace

namespace OMA.S_mo_357431

/-- Abelian sheaves on X. -/
abbrev Sh (X : TopCat.{0}) := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}

noncomputable instance (X : TopCat.{0}) : HasExt.{0} (Sh X) := hasExt_of_enoughInjectives _

/-- The cohomology group H^n(V, F) of an open subset V. -/
noncomputable abbrev H {X : TopCat.{0}} (F : Sh X) (n : ℕ) (V : Opens X) : AddCommGrpCat.{0} := F.H' n V

/-- The restriction map in cohomology. -/
noncomputable def res {X : TopCat.{0}} (F : Sh X) (n : ℕ) {V W : Opens X} (h : V ≤ W) : H F n W ⟶ H F n V :=
  (F.cohomologyPresheaf n).map (homOfLE h).op

/-- Multiplication by a scalar in cohomology, for a sheaf F with an action of k. -/
noncomputable def scal {k : Type} [Field k] {X : TopCat.{0}} {F : Sh X} (r : k →+* End F) (n : ℕ) (V : Opens X) (c : k) :
    H F n V ⟶ H F n V :=
  ((Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) n).map (r c)).app (op V)

/-- A stratification with two strata: a closed subset Z and its complement, with an open neighbourhood N of Z. -/
structure TwoStrata (X : TopCat.{0}) where
  /-- the closed stratum -/
  Z : Set X
  isClosed : IsClosed Z
  /-- the neighbourhood -/
  N : Opens X
  subset : Z ⊆ N

/-- The open stratum. -/
def TwoStrata.U {X : TopCat.{0}} (S : TwoStrata X) : Opens X := ⟨S.Zᶜ, S.isClosed.isOpen_compl⟩

/-- An isomorphism between the strata data of two sheaves of k-vector spaces. -/
structure StrataIso {k : Type} [Field k] {X X' : TopCat.{0}} (S : TwoStrata X) (S' : TwoStrata X') {F : Sh X} {F' : Sh X'}
    (r : k →+* End F) (r' : k →+* End F') where
  /-- on the open stratum -/
  a : ∀ n, H F n S.U ≃+ H F' n S'.U
  /-- on the neighbourhood of the closed stratum -/
  b : ∀ n, H F n S.N ≃+ H F' n S'.N
  /-- on the punctured neighbourhood -/
  l : ∀ n, H F n (S.U ⊓ S.N) ≃+ H F' n (S'.U ⊓ S'.N)
  a_scal : ∀ n c x, a n (scal r n S.U c x) = scal r' n S'.U c (a n x)
  b_scal : ∀ n c x, b n (scal r n S.N c x) = scal r' n S'.N c (b n x)
  l_scal : ∀ n c x, l n (scal r n (S.U ⊓ S.N) c x) = scal r' n (S'.U ⊓ S'.N) c (l n x)
  a_res : ∀ n x, l n (res F n inf_le_left x) = res F' n inf_le_left (a n x)
  b_res : ∀ n x, l n (res F n inf_le_right x) = res F' n inf_le_right (b n x)

theorem main :
    ∀ (k : Type) [Field k] (X X' : TopCat.{0}) (S : TwoStrata X) (S' : TwoStrata X') (F : Sh X) (F' : Sh X')
      (r : k →+* End F) (r' : k →+* End F') (D : StrataIso S S' r r') (n : ℕ),
      ∃ e : H F n ⊤ ≃+ H F' n ⊤,
        (∀ c x, e (scal r n ⊤ c x) = scal r' n ⊤ c (e x)) ∧
        (∀ x, D.a n (res F n le_top x) = res F' n le_top (e x)) ∧
        (∀ x, D.b n (res F n le_top x) = res F' n le_top (e x)) := by
  sorry

end OMA.S_mo_357431
