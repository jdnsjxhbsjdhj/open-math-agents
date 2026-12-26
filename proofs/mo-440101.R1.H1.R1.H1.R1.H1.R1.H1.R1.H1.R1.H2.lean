import OMAReductions.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

private theorem finite_support {G : Type} [Group G] {S : Set G} {x : G}
    (hx : x ∈ Subgroup.closure S) :
    ∃ T : Finset G, (↑T : Set G) ⊆ S ∧ x ∈ Subgroup.closure (↑T : Set G) := by
  classical
  let I := {T : Finset G // (↑T : Set G) ⊆ S}
  let K (i : I) := Subgroup.closure (↑i.val : Set G)
  let : Nonempty I := ⟨⟨∅, by simp⟩⟩
  have hd : Directed (· ≤ ·) K := by
    intro i j
    let t : I := ⟨i.val ∪ j.val, by
      rw [Finset.coe_union]
      exact Set.union_subset i.property j.property⟩
    exact ⟨t, Subgroup.closure_mono (by simp [t]), Subgroup.closure_mono (by simp [t])⟩
  have hle : Subgroup.closure S ≤ ⨆ i, K i := by
    rw [Subgroup.closure_le]
    intro a ha
    let i : I := ⟨{a}, by simpa using ha⟩
    exact Subgroup.mem_iSup_of_mem i (Subgroup.subset_closure (by simp [i]))
  obtain ⟨i, hi⟩ := (Subgroup.mem_iSup_of_directed hd).mp (hle hx)
  exact ⟨i.val, i.property, hi⟩

theorem OMA.solution : OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro G _ S hS k hk
  obtain ⟨x, hx⟩ := Monoid.exponent_eq_zero_iff_forall.mp hS k hk
  obtain ⟨T, hTS, hxT⟩ := finite_support x.property
  exact ⟨T, hTS, ⟨x.val, hxT⟩, fun h => hx (Subtype.ext (congrArg (fun y : Subgroup.closure (↑T : Set G) => y.val) h))⟩
