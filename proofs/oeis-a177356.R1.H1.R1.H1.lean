import OMAReductions.R_oeis_a177356_R1_H1_R1

-- Credit: @bear20252026 (statement), @bobcy2015 (finite-range reduction).
-- Shortening by Tarek Ziad Mohamed Tawfiq Elkhouly (@tarek-zy) with OpenAI Codex.
-- Restart every earlier trajectory at offset 53. At offset 54 only starts
-- 13 and 27 need the longer certificate of 761 blocks of 16 steps.

open OMA.S_oeis_a177356

private theorem shift (n z i j : ℕ) :
    rumorSeq 2 n z (i+j) = rumorSeq 2 (i+n) (rumorSeq 2 n z i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, rumorSeq, rumorSeq, ih, show i+j+1+n = j+1+(i+n) by omega]

private def jump (n z : ℕ) : ℕ → ℕ
  | 0 => z
  | k+1 => jump (16+n) (rumorSeq 2 n z 16) k

private theorem jumps (k n z : ℕ) : rumorSeq 2 n z (16*k) = jump n z k := by
  induction k generalizing n z with
  | zero => rfl
  | succ k ih => rw [show 16*(k+1) = 16+16*k by omega, shift, ih, jump]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a177356_R1_H1_R1.H1 := by
  intro n z _ hn _ hz
  rcases hn.eq_or_lt with rfl | h
  · have t : ∀ x : Fin 55, rumorSeq 2 54 x.val 338 = 0 ∨ jump 54 x.val 761 = 0 := by decide +kernel
    rcases t ⟨z, by omega⟩ with a | a
    · exact ⟨338, by decide, a⟩
    · exact ⟨12176, le_rfl, (jumps 761 54 z).trans a⟩
  · let i := 53-n
    have e : i+n = 53 := by dsimp [i]; omega
    have u : rumorSeq 2 n z i ≤ 53 := by
      cases hi : i with
      | zero => exact hz.trans (by omega)
      | succ k => rw [rumorSeq, show k+1+n = 53 by omega]; exact (Nat.mod_lt _ (by decide)).le
    have t : ∀ x : Fin 54, rumorSeq 2 53 x.val 339 = 0 := by decide +kernel
    refine ⟨i+339, by omega, ?_⟩
    rw [shift, e]
    exact t ⟨_, Nat.lt_succ_of_le u⟩
