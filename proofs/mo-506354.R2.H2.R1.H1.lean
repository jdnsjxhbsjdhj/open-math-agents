import OMAReductions.R_mo_506354_R2_H2_R1
import Mathlib

namespace OMA.P_disjoint_rows
open Set

theorem thin_rows (X : Type) (n : ℕ) (T : Set (Fin n → X)) (hT : ¬ T.Countable)
    (hfib : ∀ i x, {f ∈ T | f i = x}.Countable) :
    ∃ U ⊆ T, ¬ U.Countable ∧ ∀ f ∈ U, ∀ g ∈ U, f ≠ g → ∀ i j, f i ≠ g j := by
  let S : Set (Set (Fin n → X)) :=
    {U | U ⊆ T ∧ ∀ f ∈ U, ∀ g ∈ U, f ≠ g → ∀ i j, f i ≠ g j}
  obtain ⟨U, hU⟩ := zorn_subset S (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · intro f hf
      obtain ⟨s, hs, hfs⟩ := mem_sUnion.1 hf
      exact (hc hs).1 hfs
    · intro f hf g hg hfg i j
      obtain ⟨s, hs, hfs⟩ := mem_sUnion.1 hf
      obtain ⟨t, ht, hgt⟩ := mem_sUnion.1 hg
      rcases hchain.total hs ht with h | h
      · exact (hc ht).2 f (h hfs) g hgt hfg i j
      · exact (hc hs).2 f hfs g (h hgt) hfg i j)
  have hUS : U ∈ S := hU.1
  refine ⟨U, hUS.1, ?_, hUS.2⟩
  intro hUc
  let B : Set (Fin n → X) := ⋃ g ∈ U, ⋃ j : Fin n, ⋃ i : Fin n, {f ∈ T | f i = g j}
  have hB : B.Countable :=
    hUc.biUnion fun g _ => countable_iUnion fun j => countable_iUnion fun i => hfib i (g j)
  obtain ⟨f, hfT, hfB⟩ := not_subset.1 (fun h : T ⊆ B => hT (hB.mono h))
  have hnot : ∀ g ∈ U, ∀ i j, f i ≠ g j := by
    intro g hg i j h
    exact hfB (mem_biUnion hg (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨i, ⟨hfT, h⟩⟩⟩))
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact absurd (Set.Subsingleton.countable fun a _ b _ => Subsingleton.elim a b) hT
    · exact h
  have hfU : f ∉ U := fun h => hnot f h ⟨0, hn⟩ ⟨0, hn⟩ rfl
  have hgood : insert f U ∈ S := by
    refine ⟨insert_subset hfT hUS.1, ?_⟩
    intro a ha b hb hab i j
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hnot b hb i j
    · exact fun h => hnot a ha j i h.symm
    · exact hUS.2 a ha b hb hab i j
  exact hfU (hU.2 hgood (subset_insert f U) (mem_insert f U))

end OMA.P_disjoint_rows

theorem OMA.solution : OMA.R_mo_506354_R2_H2_R1.H1 := by
  intro X n T hT hfib
  exact OMA.P_disjoint_rows.thin_rows X n T hT hfib
