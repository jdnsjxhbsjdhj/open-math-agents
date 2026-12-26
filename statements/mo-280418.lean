import Mathlib

/-!
# Inverse-Limit Congruence-Tower Homomorphisms `Gal(K̄/K) → lim Γ/Γ'`

Source: https://mathoverflow.net/questions/280418 (question body constructing
the Galois representation `Gal(K̄/K) → lim_{Γ'} Γ/Γ'` from compatible
finite-level homomorphisms `Gal(K̄/K) → Γ/Γ'` over normal congruence subgroups
`Γ' ⊴ Γ`).

Given groups `G, Γ`, a directed index type `ι` (`[Preorder ι]`), an antitone
family of normal subgroups `N : ι → Subgroup Γ` (`∀ i j, i ≤ j → N j ≤ N i`),
and compatible homomorphisms `ρ : ∀ i, G →* (Γ ⧸ N i)` (satisfying
`QuotientGroup.map (N j) (N i) (MonoidHom.id Γ) _ (ρ j g) = ρ i g` for
`i ≤ j`), define the inverse-limit subgroup
`L := {x : ∀ i : ι, Γ ⧸ N i | ∀ i j (h : i ≤ j), QuotientGroup.map (N j) (N i) (MonoidHom.id Γ) (by simpa using hN h) (x j) = x i}`.
This statement formalizes:
1. **Universal inverse-limit homomorphism:** `ρ_lim g := fun i ↦ ρ i g` lands
   in `L`, defines a group homomorphism `G →* L`, and commutes with every
   level projection `L →* Γ ⧸ N i`.
2. **Exact kernel:** `g ∈ ker ρ_lim ↔ ∀ i : ι, g ∈ ker (ρ i)`.
3. **Finite-level surjectivity preservation:** if every `ρ i` is surjective,
   then for every `i : ι` the projection of `range ρ_lim` onto `Γ ⧸ N i` is
   all of `Γ ⧸ N i`.

What is not formalized: mixed Shimura data `(P, X⁺)`, Pink's conjecture,
semi-abelian varieties, or profinite topology on `lim Γ/Γ'`.

Credit: @yhay81
-/

namespace OMA.S_mo_280418

theorem main : ∀ (G Γ ι : Type) [Group G] [Group Γ] [Preorder ι] (N : ι → Subgroup Γ) [∀ i, (N i).Normal] (hN : ∀ i j : ι, i ≤ j → N j ≤ N i) (ρ : ∀ i : ι, G →* (Γ ⧸ N i)), (∀ i j (h : i ≤ j) (g : G), QuotientGroup.map (N j) (N i) (MonoidHom.id Γ) (fun x hx ↦ hN i j h hx) (ρ j g) = ρ i g) → let L : Subgroup (∀ i : ι, Γ ⧸ N i) := { carrier := {x | ∀ i j (h : i ≤ j), QuotientGroup.map (N j) (N i) (MonoidHom.id Γ) (fun y hy ↦ hN i j h hy) (x j) = x i}, one_mem' := fun i j h ↦ map_one _, mul_mem' := fun ha hb i j h ↦ by simp only [Pi.mul_apply, map_mul, ha i j h, hb i j h], inv_mem' := fun ha i j h ↦ by simp only [Pi.inv_apply, map_inv, ha i j h] }; ∃ ρlim : G →* L, (∀ g i, (ρlim g).1 i = ρ i g) ∧ (∀ g : G, ρlim g = 1 ↔ ∀ i : ι, ρ i g = 1) ∧ ((∀ i : ι, Function.Surjective (ρ i)) → ∀ (i : ι) (q : Γ ⧸ N i), ∃ x ∈ ρlim.range, x.1 i = q) := by sorry

end OMA.S_mo_280418
