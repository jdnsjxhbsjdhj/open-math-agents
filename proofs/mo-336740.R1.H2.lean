import OMAReductions.R_mo_336740_R1
import Mathlib

-- Credit: @GusEllerm

open Set

theorem OMA.solution : OMA.R_mo_336740_R1.H2 := by
  intro X family hX hF _hUnc hCov hno
  let I : Set (Set X) := {Y : Set X | Y.Countable}
  let fiber : X → Set (Set X) := fun x => {B ∈ family | x ∈ B}
  let SmallX : Set X := {x : X | Cardinal.mk ↥(fiber x) ≤ Cardinal.aleph 1}
  let Bad : Set (Set X) := ⋃ x : SmallX, fiber x.1
  let F2 : Set (Set X) := family \ Bad
  have hBad_le : Cardinal.mk ↥Bad ≤ Cardinal.aleph 1 := by
    calc
      Cardinal.mk ↥Bad ≤ Cardinal.sum (fun x : SmallX => Cardinal.mk ↥(fiber x.1)) :=
        Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : SmallX => Cardinal.aleph 1) :=
        Cardinal.sum_le_sum _ _ (fun x => x.2)
      _ = Cardinal.mk ↥SmallX * Cardinal.aleph 1 := Cardinal.sum_const' _ _
      _ ≤ Cardinal.mk X * Cardinal.aleph 1 :=
        mul_le_mul_of_nonneg_right (Cardinal.mk_subtype_le SmallX) zero_le
      _ = Cardinal.aleph 1 * Cardinal.aleph 1 := by rw [hX]
      _ = Cardinal.aleph 1 := Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1)
  have hBad_lt3 : Cardinal.mk ↥Bad < Cardinal.aleph 3 :=
    lt_of_le_of_lt hBad_le (Cardinal.aleph_lt_aleph.mpr (by norm_num))
  have hF2_card : Cardinal.mk ↥F2 = Cardinal.aleph 3 := by
    apply le_antisymm
    · calc
        Cardinal.mk ↥F2 ≤ Cardinal.mk ↥family := Cardinal.mk_le_mk_of_subset Set.sdiff_subset
        _ = Cardinal.aleph 3 := hF
    · have hsub : family ⊆ F2 ∪ Bad := by
        intro A hA
        by_cases hB : A ∈ Bad
        · exact Or.inr hB
        · exact Or.inl ⟨hA, hB⟩
      have h3_le : Cardinal.aleph 3 ≤ Cardinal.mk ↥F2 + Cardinal.mk ↥Bad := by
        calc
          Cardinal.aleph 3 = Cardinal.mk ↥family := hF.symm
          _ ≤ Cardinal.mk ↥(F2 ∪ Bad) := Cardinal.mk_le_mk_of_subset hsub
          _ ≤ Cardinal.mk ↥F2 + Cardinal.mk ↥Bad := Cardinal.mk_union_le F2 Bad
      by_contra hlt
      push Not at hlt
      have hsum_lt : Cardinal.mk ↥F2 + Cardinal.mk ↥Bad < Cardinal.aleph 3 :=
        Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 3) hlt hBad_lt3
      exact not_lt_of_ge h3_le hsum_lt
  refine ⟨I, F2, ?_, ?_, ?_, ?_, Set.sdiff_subset, hF2_card, ?_⟩
  · intro Y hY
    exact hY
  · intro Y Z hYZ hZ
    exact hZ.mono hYZ
  · intro S hS hY
    exact hS.sUnion hY
  · exact hno
  · intro A hA cover hcover_sub hcover_ctbl hD
    have hex : ∀ x : ↥(A \ ⋃₀ cover), ∃ B ∈ F2 \ {A}, x.1 ∈ B := by
      intro x
      have hx_not_small : x.1 ∉ SmallX := by
        intro hxS
        apply hA.2
        exact Set.mem_iUnion.mpr ⟨⟨x.1, hxS⟩, ⟨hA.1, x.2.1⟩⟩
      have hgt : Cardinal.aleph 1 < Cardinal.mk ↥(fiber x.1) := by
        simpa [SmallX] using hx_not_small
      by_contra hnone
      push Not at hnone
      have hfib_sub : fiber x.1 ⊆ Bad ∪ {A} := by
        intro B hB
        by_cases hBad : B ∈ Bad
        · exact Or.inl hBad
        · by_cases hBA : B = A
          · exact Or.inr hBA
          · exact False.elim (hnone B ⟨⟨hB.1, hBad⟩, hBA⟩ hB.2)
      have hfib_le : Cardinal.mk ↥(fiber x.1) ≤ Cardinal.aleph 1 := by
        calc
          Cardinal.mk ↥(fiber x.1) ≤ Cardinal.mk ↥(Bad ∪ {A}) :=
            Cardinal.mk_le_mk_of_subset hfib_sub
          _ ≤ Cardinal.mk ↥Bad + Cardinal.mk ↥({A} : Set (Set X)) :=
            Cardinal.mk_union_le Bad {A}
          _ = Cardinal.mk ↥Bad + 1 := by rw [Cardinal.mk_singleton]
          _ ≤ Cardinal.aleph 1 + 1 := add_le_add_left hBad_le 1
          _ = Cardinal.aleph 1 := Cardinal.add_one_eq (Cardinal.aleph0_le_aleph 1)
      exact not_lt_of_ge hfib_le hgt
    let pick : ↥(A \ ⋃₀ cover) → Set X := fun x => Classical.choose (hex x)
    let cover' : Set (Set X) := cover ∪ Set.range pick
    have hcover'_sub : cover' ⊆ family \ {A} := by
      intro B hB
      rcases hB with hB | ⟨x, rfl⟩
      · exact ⟨(hcover_sub hB).1.1, (hcover_sub hB).2⟩
      · have hp := (Classical.choose_spec (hex x)).1
        exact ⟨hp.1.1, hp.2⟩
    have _ : Countable ↥(A \ ⋃₀ cover) := hD.to_subtype
    have hcover'_ctbl : cover'.Countable := hcover_ctbl.union (Set.countable_range pick)
    have hA_sub : A ⊆ ⋃₀ cover' := by
      intro x hxA
      by_cases hxc : x ∈ ⋃₀ cover
      · exact Set.sUnion_mono Set.subset_union_left hxc
      · let x' : ↥(A \ ⋃₀ cover) := ⟨x, hxA, hxc⟩
        exact ⟨pick x', Or.inr ⟨x', rfl⟩, (Classical.choose_spec (hex x')).2⟩
    exact hCov A hA.1 cover' hcover'_sub hcover'_ctbl hA_sub
