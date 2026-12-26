import OMAReductions.R_Erdos949_erdos_949_R4

-- Step Erdos949.erdos_949.R4.H1
-- Credit: @qwe75983

/-!
Discard the countably many coordinates appearing in elements of S.
A remaining basis vector and any sum of two such vectors have a positive
coordinate outside those supports. No sum-free hypothesis is needed here.
-/

open Cardinal
open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos949_erdos_949_R4.H1 := by
  classical
  intro S hS _
  let ι := Module.Free.ChooseBasisIndex ℚ ℝ
  let b : Module.Basis ι ℚ ℝ := Module.Free.chooseBasis ℚ ℝ
  let T : Set ι := ⋃ x ∈ S, (↑(b.repr x).support : Set ι)
  have hT : T.Countable := hS.biUnion fun x _ => (b.repr x).support.finite_toSet.countable
  have hcard : #ι = 𝔠 := b.mk_eq_rank''.trans Real.rank_rat_real
  have hlt : ℵ₀ < #ι := aleph0_lt_continuum.trans_eq hcard.symm
  let : Infinite ι := aleph0_le_mk_iff.mp hlt.le
  have hz {i : ι} (hi : i ∈ Tᶜ) {x : ℝ} (hx : x ∈ S) : b.repr x i = 0 := by
    by_contra hn
    exact hi (Set.mem_biUnion hx (Finsupp.mem_support_iff.mpr hn))
  refine ⟨b '' Tᶜ, ?_, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ hx
    have h := hz hi hx
    simp at h
  · rw [mk_image_eq b.injective,
        mk_compl_of_infinite T ((le_aleph0_iff_set_countable.mpr hT).trans_lt hlt), hcard]
  · rw [Set.add_subset_iff]
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, _, rfl⟩ hx
    have h := hz hi hx
    rw [map_add, Finsupp.add_apply, b.repr_self_apply, if_pos rfl, b.repr_self_apply] at h
    split_ifs at h <;> norm_num at h
