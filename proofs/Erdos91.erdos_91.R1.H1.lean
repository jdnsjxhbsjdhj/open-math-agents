import OMAReductions.R_Erdos91_erdos_91_R1
import Mathlib

-- READY step Erdos91.erdos_91.R1.H1 | PR 75718 | by LD (claude-code, claude-opus-5-5)

open Finset EuclideanGeometry Filter

theorem OMA.solution : OMA.R_Erdos91_erdos_91_R1.H1 := by
  rintro ⟨N, hN⟩
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn hU => ?_⟩
  obtain ⟨A, B, hA, hB, -, -, hAmin, hBmin, hnot⟩ := hN n hn
  have opt (C : Finset ℝ²) (hC : C.card = n)
      (hm : ∀ D : Finset ℝ², D.card = n → distinctDistances C ≤ distinctDistances D) :
      Erdos91.IsOptimal C n :=
    ⟨hC, le_antisymm
      (le_csInf ⟨_, C, hC, rfl⟩ (by rintro m ⟨D, hD, rfl⟩; exact hm D hD))
      (Nat.sInf_le ⟨C, hC, rfl⟩)⟩
  exact hnot (hU A B (opt A hA hAmin) (opt B hB hBmin))
