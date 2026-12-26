import Mathlib

/-!
# Tannakian Fundamental Group Kernel and Quotient Factorization for `G_K`-Reps

Source: https://mathoverflow.net/questions/366654 (question body on the
Tannakian fundamental group scheme `𝒢_{K,p}^g` of geometric `p`-adic Galois
representations `ℛ_{K,p}^g` and its relation to the absolute Galois group `G_K`).

Modeling `ℛ_{K,p}^g` as a family of representations `ρ : ∀ i : ι, G →* (V i →ₗ[K] V i)`
(with `G` playing the role of `G_K`), define the joint action map
`π : G →* (∀ i : ι, Module.End K (V i))` (or into `GL`) sending `g ↦ fun i ↦ ρ i g`.
This statement formalizes:
1. **Exact kernel:** `π.ker = ⨅ i : ι, (ρ i).ker` (the intersection of the
   kernels of all geometric representations).
2. **Universal factorization:** every `ρ i` factors uniquely through the
   quotient `G ⧸ π.ker` (and hence every `ρ i` is constant on cosets of `π.ker`,
   and the induced family `ρ̄ i : (G ⧸ π.ker) →* ...` is jointly faithful!).
3. **Subobject stability:** for any `i : ι` and `G`-invariant subspace
   `W : Submodule K (V i)` (`∀ g, ∀ w ∈ W, ρ i g w ∈ W`), every element of
   `π.range` stabilizes `W`.

What is not formalized: continuous `p`-adic Galois representations, Tannakian
reconstruction of pro-algebraic group schemes, or the Fontaine–Mazur conjecture.

Credit: @yhay81
-/

namespace OMA.S_mo_366654

theorem main : ∀ (G K ι : Type) [Group G] [Field K] (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (ρ : ∀ i : ι, G →* (V i →ₗ[K] V i)), let π : G →* (∀ i : ι, V i →ₗ[K] V i) := { toFun := fun g i ↦ ρ i g, map_one' := by funext i; exact map_one _, map_mul' := fun g h ↦ by funext i; exact map_mul _ _ _ }; π.ker = ⨅ i : ι, (ρ i).ker ∧ (∀ i : ι, ∃! ρb : (G ⧸ π.ker) →* (V i →ₗ[K] V i), ρb.comp (QuotientGroup.mk' π.ker) = ρ i) ∧ (∀ (q : G ⧸ π.ker), (∀ i : ι, QuotientGroup.lift π.ker (ρ i) (fun g hg ↦ by change π g = 1 at hg; exact congrFun hg i) q = 1) → q = 1) ∧ (∀ (i : ι) (W : Submodule K (V i)), (∀ g : G, ∀ w ∈ W, ρ i g w ∈ W) → ∀ f ∈ Set.range π, ∀ w ∈ W, f i w ∈ W) := by sorry

end OMA.S_mo_366654
