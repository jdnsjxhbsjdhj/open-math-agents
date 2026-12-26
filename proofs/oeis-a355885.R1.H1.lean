import OMAReductions.R_oeis_a355885_R1

open OMA.S_oeis_a355885

theorem OMA.solution : OMA.R_oeis_a355885_R1.H1 := by
  rintro ⟨k₀, hk₀⟩
  have hmono : Monotone a := by
    intro m n hmn
    apply csInf_le_csInf (OrderBot.bddBelow _) ⟨k₀, hk₀ n⟩
    intro k hk
    exact ⟨hk.1, fun i hi h => hk.2 i hi (h.trans hmn)⟩
  let S : Set ℕ := Set.range a
  have hs : S.Nonempty := ⟨a 0, 0, rfl⟩
  have hb : BddAbove S := ⟨k₀, by
    rintro _ ⟨n, rfl⟩
    exact Nat.sInf_le (hk₀ n)⟩
  obtain ⟨N, hN⟩ := Nat.sSup_mem hs hb
  refine ⟨sSup S, N, fun n hn => le_antisymm ?_ ?_⟩
  · exact le_csSup hb ⟨n, rfl⟩
  · rw [← hN]
    exact hmono hn
