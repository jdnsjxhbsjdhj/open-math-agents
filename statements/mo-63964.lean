import Mathlib

noncomputable section
namespace OMA.S_mo_63964
namespace BranchCycle

open HahnSeries
open scoped WithZero

/-- A coordinate vanishing simply at a point of the projective line.
The missing affine coordinate denotes infinity. -/
def parameter {k : Type} [Field k] : Option k → RatFunc k
  | none => RatFunc.X⁻¹
  | some a => RatFunc.X - RatFunc.C a

variable {k L : Type} [Field k] [Field L] [Algebra (RatFunc k) L]

/-- A choice of local geometric base point at the finite level of the
cover. The parameter is u^n in the tame Laurent field k((u)).
No minimality of n or ramification index is stipulated. -/
structure Chart (k L : Type) [Field k] [Field L] [Algebra (RatFunc k) L]
    (a : Option k) (n : ℕ) where
  emb : L →+* LaurentSeries k
  constants : ∀ c : k, emb (algebraMap (RatFunc k) L (RatFunc.C c)) = single 0 c
  localParam : emb (algebraMap (RatFunc k) L (parameter a)) = single (n : ℤ) 1

variable {a : Option k} {n : ℕ}

/-- The point on the normal curve represented by the pulled back valuation ring. -/
def Chart.point (C : Chart k L a n) : ValuationSubring L :=
  ((Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).comap C.emb).valuationSubring

/-- Finite-level comparison data for a lifted pointed cover at one puncture.
PiG is the special fundamental group, Γ the generic one and Δ the generic
punctured-disc group. Label the global fibres by deck transformations
using the pointing. The specialization identification is used for all
global loops. The path goes from local sheets to the generic global fibre.

A is an integral affine model, B its special coordinate domain with
fraction field L. The Kummer pullback splits into sections. Each section
is a map of generic local fibres from the root torsor to the cover.
The expansion of a function on a section is evaluated at w*u by weighting
its j-th coefficient by w^j. The vertical ideal is detected by coefficientwise
reduction on the pointed sheet. Deck maps lift on the integral model. No distinguished loop or branch cycle occurs here. -/
structure Comparison (k L PiG : Type) [Field k] [Field L] [Algebra (RatFunc k) L]
    [Group PiG] (μ : PiG →* (L ≃ₐ[RatFunc k] L)) (a : Option k) (n : ℕ) where
  Γ : Type
  [genericGroup : Group Γ]
  Δ : Type
  [localGroup : Group Δ]
  sp : Γ →* PiG
  incl : Δ →* Γ
  generic : Γ →* (L ≃ₐ[RatFunc k] L)
  specialize : ∀ b, μ (sp b) = generic b
  S : Type
  act : Δ →* Equiv.Perm S
  path : S ≃ (L ≃ₐ[RatFunc k] L)
  transport : ∀ d s, path (act d s) = generic (incl d) * path s
  R : Type
  [coeffRing : CommRing R]
  [domainR : IsDomain R]
  [genericChar : CharZero R]
  red : R →+* k
  χ : Δ →* rootsOfUnity n R
  A : Type
  [modelRing : CommRing A]
  B : Type
  [specialRing : CommRing B]
  [domainB : IsDomain B]
  [coord : Algebra B L]
  [fractions : IsFractionRing B L]
  reduce : A →+* B
  onto : Function.Surjective reduce
  branch : S → rootsOfUnity n R → S
  initial : ∀ s, branch s 1 = s
  natural : ∀ d s w, act d (branch s w) = branch s (χ d * w)
  expand : S → A →+* LaurentSeries R
  substitute : ∀ s w f (j : ℤ), (expand (branch s w) f).coeff j =
    (↑((w : Rˣ) ^ j) : R) * (expand s f).coeff j
  deck : (L ≃ₐ[RatFunc k] L) →* (A ≃+* A)
  deck_reduce : ∀ g f, algebraMap B L (reduce (deck g f)) = g (algebraMap B L (reduce f))
  deck_expand : ∀ s f, expand s f = expand (path.symm 1) (deck (path s) f)
  vertical : ∀ f, reduce f = 0 ↔ ∀ j, red ((expand (path.symm 1) f).coeff j) = 0
  constant : ∀ c : k, ∃ (r : R) (f : A), red r = c ∧
    algebraMap B L (reduce f) = algebraMap (RatFunc k) L (RatFunc.C c) ∧
    expand (path.symm 1) f = single 0 r
  uniformizer : ∃ f : A, algebraMap B L (reduce f) =
    algebraMap (RatFunc k) L (parameter a) ∧ expand (path.symm 1) f = single (n : ℤ) 1

section
variable {PiG : Type} [Group PiG] {μ : PiG →* (L ≃ₐ[RatFunc k] L)}
    (D : Comparison k L PiG μ a n)

instance inst_genericGroup : Group D.Γ := D.genericGroup
instance inst_localGroup : Group D.Δ := D.localGroup
instance inst_coeffRing : CommRing D.R := D.coeffRing
instance inst_domainR : IsDomain D.R := D.domainR
instance inst_genericChar : CharZero D.R := D.genericChar
instance inst_modelRing : CommRing D.A := D.modelRing
instance inst_specialRing : CommRing D.B := D.specialRing
instance inst_domainB : IsDomain D.B := D.domainB
instance inst_coord : Algebra D.B L := D.coord
instance inst_fractions : IsFractionRing D.B L := D.fractions
end

/-- A positive peripheral loop is specified before specialization, up to
change of path. Only its winding on the generic Kummer root is prescribed. -/
def Peripheral {PiG : Type} [Group PiG] {μ : PiG →* (L ≃ₐ[RatFunc k] L)}
    (D : Comparison k L PiG μ a n) (α : PiG) : Prop :=
  ∃ (b : D.Γ) (d : D.Δ), IsPrimitiveRoot (D.χ d : D.Rˣ) n ∧
    α = D.sp (b * D.incl d * b⁻¹)

end BranchCycle

open BranchCycle

/-- Pointwise for each Grothendieck peripheral generator, with arbitrary
choice of path and a fixed pointed monodromy quotient. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [IsAlgClosed k] (L : Type) [Field L] [Algebra (RatFunc k) L]
    [FiniteDimensional (RatFunc k) L] [IsGalois (RatFunc k) L],
    Nat.Coprime (Module.finrank (RatFunc k) L) p →
    ∀ (PiG : Type) [Group PiG] (μ : PiG →* (L ≃ₐ[RatFunc k] L)), Function.Surjective μ →
    ∀ (a : Option k) (n : ℕ), 0 < n → Nat.Coprime n p →
    ∀ (D : Comparison k L PiG μ a n) (α : PiG), Peripheral D α →
    ∃ (C : Chart k L a n) (ζ : kˣ), IsPrimitiveRoot ζ n ∧
      (∀ x j, (C.emb (μ α x)).coeff j = (↑(ζ ^ j) : k) * (C.emb x).coeff j) ∧
      C.point.decompositionSubgroup (RatFunc k) = Subgroup.zpowers (μ α) ∧
      C.point.inertiaSubgroup (RatFunc k) = ⊤ := by sorry

end OMA.S_mo_63964
