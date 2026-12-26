import Mathlib

/-!
Source: https://mathoverflow.net/questions/355424
Credit: @Kay0k1

Obstruction for strong chains in the functions from omega_1 to omega_1 ordered modulo finite:
restrictions to any infinite set stay pairwise distinct, so the length is at most the continuum.
A chain of length omega_3 therefore needs continuum at least aleph_3. Consistency is not decided.
-/

namespace OMA.S_mo_355424

open Cardinal Ordinal

abbrev W := (aleph 1 : Cardinal.{0}).ord.ToType

def StrongChain {ι : Type} [LinearOrder ι] (f : ι → W → W) : Prop :=
  ∀ i j, i < j → {x | ¬ f i x < f j x}.Finite

theorem main :
    (∀ (ι : Type) [LinearOrder ι] (f : ι → W → W), StrongChain f →
      (∀ A : Set W, A.Infinite → Function.Injective (fun (i : ι) (a : A) => f i a)) ∧
      Cardinal.mk ι ≤ continuum) ∧
    (∀ f : (aleph 3 : Cardinal.{0}).ord.ToType → W → W, StrongChain f →
      (aleph 3 : Cardinal.{0}) ≤ continuum) ∧
    (∃ f : W → W → W, StrongChain f) := by
  sorry

end OMA.S_mo_355424
