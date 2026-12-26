import Mathlib

/-!
# A fibre product of affinoid adic spaces that is not affinoid

Source: https://mathoverflow.net/questions/402931

The question asks which limits and colimits exist for adic spaces, which finiteness adjectives
help, and mentions that finite fibre products of affinoids exist inside the category. Morphisms
from Spa (B, B+) to Spa (A, A+), with (A, A+) complete, are the continuous ring homomorphisms from
A to B sending A+ into B+. So a fibre product of affinoids that is again affinoid is a pushout of
Huber pairs.

The statement says that the pushout of (Q_p, Z_p) and (Z_p[[T]], Z_p[[T]]) over (Z_p, Z_p) does not
exist, where Z_p[[T]] carries its usual (p, T)-adic topology. The three pairs are complete Huber
pairs, and no Huber pair, complete or not, with compatible maps from the two factors has even the
existence part of the universal property against complete Huber pairs. Geometrically the fibre
product is the open unit disc over Q_p, which is not quasi-compact. Hence affinoid adic spaces are
not closed under fibre products without a finiteness condition on the morphisms.
-/

namespace OMA.S_mo_402931

open scoped PowerSeries.WithPiTopology

/-- A subset S of a topological ring is bounded if every neighbourhood U of 0 contains V * S for
some neighbourhood V of 0. -/
def IsBoundedSet {A : Type} [CommRing A] [TopologicalSpace A] (S : Set A) : Prop :=
  ∀ U ∈ nhds (0 : A), ∃ V ∈ nhds (0 : A), ∀ v ∈ V, ∀ s ∈ S, v * s ∈ U

/-- A Huber ring: a topological ring with an open subring whose topology is the I-adic one for a
finitely generated ideal I of this subring. -/
def IsHuberRing (A : Type) [CommRing A] [TopologicalSpace A] : Prop :=
  IsTopologicalRing A ∧ ∃ A₀ : Subring A, IsOpen (A₀ : Set A) ∧
    ∃ I : Ideal A₀, I.FG ∧ IsAdic I

/-- A Huber pair (A, A+): A is a Huber ring and A+ is an open and integrally closed subring that
consists of power-bounded elements. -/
def IsHuberPair (A : Type) [CommRing A] [TopologicalSpace A] (Aplus : Subring A) : Prop :=
  IsHuberRing A ∧ IsOpen (Aplus : Set A) ∧ (∀ a : A, IsIntegral Aplus a → a ∈ Aplus) ∧
    ∀ a ∈ Aplus, IsBoundedSet (Set.range fun n : ℕ => a ^ n)

/-- The topological ring A is complete and Hausdorff for its additive uniform structure. -/
def IsCompleteRing (A : Type) [CommRing A] [TopologicalSpace A] : Prop :=
  T2Space A ∧ ∃ h : IsTopologicalAddGroup A,
    @CompleteSpace A (@IsTopologicalAddGroup.rightUniformSpace A _ _ h)

/-- A morphism of pairs from (A, A+) to (B, B+). -/
def IsPairHom {A B : Type} [CommRing A] [TopologicalSpace A] [CommRing B] [TopologicalSpace B]
    (Aplus : Subring A) (Bplus : Subring B) (f : A →+* B) : Prop :=
  Continuous f ∧ ∀ a ∈ Aplus, f a ∈ Bplus

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      (IsHuberPair ℤ_[p] ⊤ ∧ IsCompleteRing ℤ_[p]) ∧
      (IsHuberPair ℚ_[p] (PadicInt.subring p) ∧ IsCompleteRing ℚ_[p]) ∧
      (IsHuberPair (PowerSeries ℤ_[p]) ⊤ ∧ IsCompleteRing (PowerSeries ℤ_[p])) ∧
      IsPairHom ⊤ (PadicInt.subring p) (algebraMap ℤ_[p] ℚ_[p]) ∧
      IsPairHom ⊤ ⊤ (PowerSeries.C (R := ℤ_[p])) ∧
      ¬ ∃ (P : Type) (_ : CommRing P) (_ : TopologicalSpace P) (Pplus : Subring P)
          (i : ℚ_[p] →+* P) (j : PowerSeries ℤ_[p] →+* P),
          IsHuberPair P Pplus ∧ IsPairHom (PadicInt.subring p) Pplus i ∧ IsPairHom ⊤ Pplus j ∧
          i.comp (algebraMap ℤ_[p] ℚ_[p]) = j.comp PowerSeries.C ∧
          ∀ (B : Type) (_ : CommRing B) (_ : TopologicalSpace B) (Bplus : Subring B)
            (f : ℚ_[p] →+* B) (g : PowerSeries ℤ_[p] →+* B),
            IsHuberPair B Bplus → IsCompleteRing B →
            IsPairHom (PadicInt.subring p) Bplus f → IsPairHom ⊤ Bplus g →
            f.comp (algebraMap ℤ_[p] ℚ_[p]) = g.comp PowerSeries.C →
            ∃ h : P →+* B, IsPairHom Pplus Bplus h ∧ h.comp i = f ∧ h.comp j = g := by
  sorry

end OMA.S_mo_402931
