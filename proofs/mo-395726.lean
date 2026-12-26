import OMAStatements.S_mo_395726
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_395726.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g d R h hg
    refine ⟨by linarith, ⟨d + g - 1, by linarith⟩, fun hd => by linarith⟩
  · intro V E F d R h1 h2
    refine ⟨?_, ?_⟩
    · linear_combination d * h2
    · linear_combination d * h1
  · intro k d e he hs
    have h1 : (∑ i : Fin k, (e i - 1)) + k = d := by
      have h : ∑ i : Fin k, ((e i - 1) + 1) = ∑ i : Fin k, e i :=
        Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (he i))
      rw [Finset.sum_add_distrib] at h
      simp at h
      omega
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro hk i
      have h0 : (∑ i : Fin k, (e i - 1)) = 0 := by omega
      have h2 := (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
      have h3 := he i
      omega
    · intro h
      rw [← hs]
      simp [h]
  · intro X _ _ S hc hd
    exact hc.isCompact.finite hd
