import OMAReductions.R_oeis_a327975_R1_H2_R1

-- Credit: @wholien for the original chain and proof of this step.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/361137 (via LTS Wiki)
-- Antti Karttunen, https://oeis.org/A327975. Statement by @OriRune.
-- @ddanila proved the sieve in #276965. @walterreade split the finite step in receipt 133235.
-- The chain 2209 → 94 → 49 → 14 → 9 → 6 → 5 crosses every cutoff here.
-- Select the last term above B by its remaining distance to 5.
open OMA.S_oeis_a327975

theorem OMA.solution : OMA.R_oeis_a327975_R1_H2_R1.H1 := by
  have cert : ∀ b : Fin 301, ∃ k : Fin 7,
      let B := 5 + b.val
      let m := arithDeriv^[6-k.val] 2209
      m ≤ B^2 / 4 ∧ B < m ∧ arithDeriv^[k.val] m = 5 ∧
        ∀ i : Fin k.val, arithDeriv^[i.val+1] m ≤ B := by decide +kernel
  intro B lo hi
  obtain ⟨k,h⟩ := cert ⟨B-5,by omega⟩
  dsimp only at h
  rw [show 5+(B-5)=B by omega] at h
  obtain ⟨s,t,e,r⟩ := h
  exact ⟨_,s,t,fun p _ => OMA.R_oeis_a327975_R1.sieve e p,k.val,by omega,e,fun i hi => r ⟨i,hi⟩⟩
