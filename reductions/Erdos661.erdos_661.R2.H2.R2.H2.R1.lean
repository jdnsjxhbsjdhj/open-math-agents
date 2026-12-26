import OMAReductions.R_Erdos661_erdos_661_R2_H2_R2

/-!
# Separating components of the exceptional distance graph

Seek one uncoloured cloud of at least 3n points. After deleting all edges
whose lengths belong to a short list, require each remaining component
to have at most n vertices. Distances inside a component are unrestricted.
A maximal union of components of size at most 2n then supplies one colour
and its complement supplies the other.
-/

namespace OMA.R_Erdos661_erdos_661_R2_H2_R2_H2_R1

open Filter EuclideanGeometry
open scoped Classical

/-- Finite separation lemma for exceptional edges. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℝ²) (D : Finset ℝ), 3*n ≤ S.card →
    (∀ x ∈ S, (S.filter fun y => Relation.ReflTransGen
        (fun a b => a ∈ S ∧ b ∈ S ∧ dist a b ∉ D) x y).card ≤ n) →
    ∃ A B : Finset ℝ², A.card = n ∧ B.card = n ∧ Disjoint A B ∧
      Erdos661.crossDistanceSet A B ⊆ D

/-- Fragment the distance graph by removing a small number of length classes. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ (S : Finset ℝ²) (D : Finset ℝ), 3*2^k ≤ S.card ∧
      (D.card : ℝ) ≤ ε * ((2 ^ k : ℝ) / Real.sqrt (k : ℝ)) ∧
      ∀ x ∈ S, (S.filter fun y => Relation.ReflTransGen
        (fun a b => a ∈ S ∧ b ∈ S ∧ dist a b ∉ D) x y).card ≤ 2^k

theorem separate : H1 := by
  intro n S D hS hsmall
  let closed (T : Finset ℝ²) := ∀ a ∈ T, ∀ b ∈ S, dist a b ∉ D → b ∈ T
  let F := S.powerset.filter fun T => T.card ≤ 2*n ∧ closed T
  have hF : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    simp [closed]
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image F Finset.card hF
  obtain ⟨hts,ht,hcl⟩ := Finset.mem_filter.mp hT
  have hsub := Finset.mem_powerset.mp hts
  have hrest : n ≤ (S \ T).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  have hlarge : n ≤ T.card := by
    by_contra! hlt
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (S \ T).card by omega)
    obtain ⟨hxs,hxt⟩ := Finset.mem_sdiff.mp hx
    let C := (S.filter fun y => Relation.ReflTransGen
        (fun a b => a ∈ S ∧ b ∈ S ∧ dist a b ∉ D) x y)
    have hxc : x ∈ C := Finset.mem_filter.mpr ⟨hxs, Relation.ReflTransGen.refl⟩
    have hc : C ⊆ S := Finset.filter_subset _ _
    have hu : T ∪ C ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hsub hc), ?_, ?_⟩
      · exact (Finset.card_union_le T C).trans (by
          have : C.card ≤ n := hsmall x hxs
          omega)
      · intro a ha b hb he
        rcases Finset.mem_union.mp ha with ha | ha
        · exact Finset.mem_union_left _ (hcl a ha b hb he)
        · obtain ⟨has,hr⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hb, hr.tail ⟨has,hb,he⟩⟩)
    have strict : T ⊂ T ∪ C :=
      ⟨Finset.subset_union_left, fun h => hxt (h (Finset.mem_union_right _ hxc))⟩
    exact (Nat.not_le_of_lt (Finset.card_lt_card strict)) (hmax _ hu)
  obtain ⟨A,hA,ha⟩ := Finset.exists_subset_card_eq hlarge
  obtain ⟨B,hB,hb⟩ := Finset.exists_subset_card_eq hrest
  refine ⟨A,B,ha,hb,Finset.disjoint_left.mpr ?_,?_⟩
  · intro x hx hy
    exact (Finset.mem_sdiff.mp (hB hy)).2 (hA hx)
  · intro d hd
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨haa,hbb⟩ := Finset.mem_product.mp hab
    obtain ⟨hsb,hbt⟩ := Finset.mem_sdiff.mp (hB hbb)
    by_contra he
    exact hbt (hcl a (hA haa) b hsb he)

theorem main : H1 → H2 → OMA.R_Erdos661_erdos_661_R2_H2_R2.H2 := by
  intro split frag
  apply OMA.R_Erdos661_erdos_661_R2_H2_R2.exact_iff_graphs.mp
  intro ε hε
  filter_upwards [frag ε hε] with k hk
  obtain ⟨S,D,hS,hD,hc⟩ := hk
  obtain ⟨A,B,ha,hb,hab,hd⟩ := split _ S D hS hc
  refine ⟨A,B,ha,hb,hab,le_trans ?_ hD⟩
  exact_mod_cast Finset.card_le_card hd

end OMA.R_Erdos661_erdos_661_R2_H2_R2_H2_R1
