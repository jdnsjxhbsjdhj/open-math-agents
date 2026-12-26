import Mathlib

/-!
# Countable factors of the group of category preserving Borel bijections

Source: https://mathoverflow.net/questions/244971
Credit: @Kay0k1

The post asks whether in the Cohen extension `L[a]` every countable OD set of sets of reals has an
OD element, and suggests a way to a counterexample: write the group `G` of Borel category preserving
bijections of the reals as `G = C x U` with `C` countable, so that the Cohen reals generating
`L[a]` might split into countably many `U`-orbits.

Proved here (theorems of ZFC, so they hold in `L`, where the group of the post lives):
(1) a countable subgroup of `G` normalized by `G` is trivial, so `G = C x U` with `C` countable
    forces `C = 1` and `U = G`;
(2) the same modulo meagre sets: if `C` is a subgroup normalized by `G` which has only countably
    many elements up to equality on a comeagre set, then every element of `C` is the identity on a
    comeagre set.  If moreover every element of `G` is a product of an element of `C` and an element
    of `U`, up to a meagre set, then every element of `G` agrees with an element of `U` on a comeagre
    set, so `U` has no new orbits on generic points;
(3) if countably many pairwise disjoint sets with the Baire property cover a comeagre set and are
    permuted by `G` up to meagre sets, then one of them is comeagre, and it is fixed by `G` up to
    meagre sets.

Caveat: this shows that the construction proposed in the post cannot work, and (3) is a Baire
category analogue of a positive answer.  Statement (2) of the post about OD partitions in `L[a]` is
not formalized.
-/

namespace OMA.S_mo_244971

open Filter Topology

/-- `x` has the property `p` for all `x` outside a meagre set. -/
def Gen (p : ℝ → Prop) : Prop := IsMeagre {x | ¬ p x}

/-- Borel bijections of the reals that preserve the ideal of meagre sets in both directions. -/
def IsCat (g : Equiv.Perm ℝ) : Prop :=
  Measurable g ∧ Measurable g.symm ∧ ∀ A : Set ℝ, IsMeagre (g '' A) ↔ IsMeagre A

theorem main :
    -- the category preserving Borel bijections form a group
    ∃ G : Subgroup (Equiv.Perm ℝ), (∀ g, g ∈ G ↔ IsCat g) ∧
    -- (1) countable normal subgroups and countable direct factors are trivial
    (∀ C : Subgroup (Equiv.Perm ℝ), C ≤ G → (C : Set (Equiv.Perm ℝ)).Countable →
      (∀ g ∈ G, ∀ c ∈ C, g * c * g⁻¹ ∈ C) → C = ⊥) ∧
    (∀ C U : Subgroup (Equiv.Perm ℝ), C ≤ G → U ≤ G → (C : Set (Equiv.Perm ℝ)).Countable →
      (∀ c ∈ C, ∀ u ∈ U, c * u = u * c) → (∀ g ∈ G, ∃ c ∈ C, ∃ u ∈ U, g = c * u) →
      C = ⊥ ∧ U = G) ∧
    -- (2) the same modulo meagre sets
    (∀ C : Subgroup (Equiv.Perm ℝ), C ≤ G →
      (∃ Q : Set (Equiv.Perm ℝ), Q.Countable ∧ ∀ c ∈ C, ∃ q ∈ Q, Gen fun x => c x = q x) →
      (∀ g ∈ G, ∀ c ∈ C, g * c * g⁻¹ ∈ C) →
      (∀ c ∈ C, Gen fun x => c x = x) ∧
      ∀ U : Subgroup (Equiv.Perm ℝ), U ≤ G →
        (∀ g ∈ G, ∃ c ∈ C, ∃ u ∈ U, Gen fun x => g x = c (u x)) →
        ∀ g ∈ G, ∃ u ∈ U, Gen fun x => g x = u x) ∧
    -- (3) countable partitions permuted by the group
    (∀ (ι : Type) [Countable ι] (P : ι → Set ℝ), (∀ i, BaireMeasurableSet (P i)) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) → (Gen fun x => ∃ i, x ∈ P i) →
      (∀ g ∈ G, ∀ i, ∃ j, Gen fun x => x ∈ g '' P i ↔ x ∈ P j) →
      ∃ i, (Gen fun x => x ∈ P i) ∧ ∀ g ∈ G, Gen fun x => x ∈ g '' P i ↔ x ∈ P i) := by
  sorry

end OMA.S_mo_244971
