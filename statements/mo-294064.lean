import Mathlib

/-!
# Deligne vs Charles Absolute Hodge Cycles over `ℚ`

Source: https://mathoverflow.net/questions/294064 (question body and comments
explaining that over `ℚ`, every Hodge cycle is absolute Hodge in the sense of
Charles, whereas Deligne's definition additionally demands that each étale
component lie in the Betti image under Artin's comparison map and be
Galois-invariant, so `AH_Deligne ⊆ AH_Charles` can be strict).

For a `ℚ`-vector space `H_dR` with Hodge subspace `Hdg ≤ H_dR`, an `A`-action
modeling `Aut(ℂ)`, an étale space `H_et` with comparison map `c : H_dR →ₗ[ℚ] H_et`,
Betti image `imB ≤ H_et`, and a `G`-action modeling `Gal(ℚ̄/ℚ)`:
1. Both `AH_Charles := {x ∈ Hdg | ∀ a : A, a • x ∈ Hdg}` and
   `AH_Deligne := {x ∈ AH_Charles | c x ∈ imB ∧ ∀ g : G, g • c x = c x}` are
   `ℚ`-subspaces satisfying `AH_Deligne ≤ AH_Charles ≤ Hdg`.
2. If `A` preserves `Hdg`, then `AH_Charles = Hdg`.
3. There exists an explicit instance (with `H_dR = H_et = ℚ`, `Hdg = ⊤`,
   `imB = ⊤`, `c = id`, `A` trivial, `G = Multiplicative (ZMod 2)` acting by `-1`)
   where `A` preserves `Hdg` (so `AH_Charles = Hdg = ⊤`) yet `AH_Deligne = ⊥ < ⊤`.

What is not formalized: algebraic de Rham / étale cohomology of varieties over
`ℚ`, Artin comparison, or whether Deligne's and Charles's definitions coincide
for actual geometric varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_294064

theorem main : (∀ (H_dR H_et A G : Type) [AddCommGroup H_dR] [Module ℚ H_dR] [AddCommGroup H_et] [Module ℚ H_et] [Group A] [Group G] (ρA : A →* Module.End ℚ H_dR) (ρG : G →* Module.End ℚ H_et) (Hdg : Submodule ℚ H_dR) (imB : Submodule ℚ H_et) (c : H_dR →ₗ[ℚ] H_et), ∃ (AHC AHD : Submodule ℚ H_dR), (∀ x, x ∈ AHC ↔ x ∈ Hdg ∧ ∀ a : A, ρA a x ∈ Hdg) ∧ (∀ x, x ∈ AHD ↔ x ∈ AHC ∧ c x ∈ imB ∧ ∀ g : G, ρG g (c x) = c x) ∧ AHD ≤ AHC ∧ AHC ≤ Hdg ∧ ((∀ a x, x ∈ Hdg → ρA a x ∈ Hdg) → AHC = Hdg)) ∧ (∃ (ρG : Multiplicative (ZMod 2) →* Module.End ℚ ℚ), (∀ g : Multiplicative (ZMod 2), g ≠ 1 → ρG g 1 = -1) ∧ ∀ x : ℚ, (∀ g : Multiplicative (ZMod 2), ρG g x = x) → x = 0) := by sorry

end OMA.S_mo_294064
