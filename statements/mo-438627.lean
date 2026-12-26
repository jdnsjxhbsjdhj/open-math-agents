import Mathlib

/-!
# Rank-`2` Local Systems: Determinant Kernel and `SL₂` Reduction on a Finite Cover

Source: https://mathoverflow.net/questions/438627 (question body and Edit on
rank-`2` motivic local systems with finite-monodromy determinant becoming
`SL₂`-local systems over a finite cover).

For any group `G`, commutative ring `R`, and rank-`2` representation
`ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R`, let
`δ := Matrix.GeneralLinearGroup.det.comp ρ : G →* Rˣ` be the determinant
character and `N := δ.ker`:
1. `N` is a normal subgroup of `G`.
2. On `N`, the representation lands in `SL₂(R)`: `∀ g ∈ N, (ρ g).val.det = 1`.
3. If the determinant image `δ.range` is finite (finite-monodromy determinant),
   then `N` has finite index in `G` (`N.FiniteIndex`, modeling a finite cover!).

What is not formalized: determining whether every rank-`2` motivic local system
with infinite monodromy on a complex curve arises in `H¹` of a family of
abelian varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_438627

theorem main : ∀ (G R : Type) [Group G] [CommRing R] (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R), let δ : G →* Rˣ := Matrix.GeneralLinearGroup.det.comp ρ; δ.ker.Normal ∧ (∀ g ∈ δ.ker, (ρ g).val.det = 1) ∧ (Finite δ.range → δ.ker.FiniteIndex) := by sorry

end OMA.S_mo_438627
