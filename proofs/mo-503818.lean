import OMAStatements.S_mo_503818
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_503818.main := by
  intro n
  refine ⟨?_, ?_⟩
  · rintro Q ⟨c, hc, h⟩ N
    refine (Set.finite_Icc (fun _ : Fin n => -⌈N / c⌉) (fun _ => ⌈N / c⌉)).subset ?_
    intro l hl
    have hl' : Q l ≤ N := hl
    have key : ∀ i, l i ^ 2 ≤ ⌈N / c⌉ := by
      intro i
      have h1 : ((l i : ℚ)) ^ 2 ≤ ∑ j, ((l j : ℚ)) ^ 2 :=
        Finset.single_le_sum (f := fun j => ((l j : ℚ)) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have h2 : ((l i : ℚ)) ^ 2 ≤ N / c := by
        rw [le_div_iff₀ hc]
        nlinarith [h l]
      have h3 := h2.trans (Int.le_ceil (N / c))
      exact_mod_cast h3
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h1 := key i
      have h2 := Int.le_self_sq (-(l i))
      rw [neg_sq] at h2
      show -⌈N / c⌉ ≤ l i
      linarith
    · exact (Int.le_self_sq (l i)).trans (key i)
  · intro d hd
    rcases isEmpty_or_nonempty (Fin n) with he | hne
    · exact ⟨1, one_pos, fun l => by simp⟩
    · obtain ⟨i₀, hi⟩ := Finite.exists_min d
      refine ⟨d i₀, hd i₀, fun l => ?_⟩
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi i) (sq_nonneg _)
