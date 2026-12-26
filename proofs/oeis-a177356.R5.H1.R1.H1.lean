import OMAReductions.R_oeis_a177356_R5_H1_R1

-- Step oeis-a177356.R5.H1.R1.H1: finite odd offsets in the base-two rumor recurrence.
-- Credit: @konradsiebor

namespace OMA.RumorFiniteOdd

open OMA.S_oeis_a177356 (rumorSeq)

def advance (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, z => z
  | fuel + 1, k, z => advance n fuel (k + 1) ((2 * z) % (k + 1 + n))

lemma advance_eq (n fuel k : ℕ) :
    advance n fuel k (rumorSeq 2 n 1 k) = rumorSeq 2 n 1 (k + fuel) := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    rw [advance]
    change advance n fuel (k + 1) (rumorSeq 2 n 1 (k + 1)) = _
    rw [ih]
    congr 1
    omega

-- Check for zero between blocks to keep kernel reduction depth bounded.
def reachesZero (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, z => z == 0
  | blocks + 1, k, z =>
    if z = 0 then true
    else reachesZero n blocks (k + 512) (advance n 512 k z)

lemma reachesZero_sound (n blocks k : ℕ)
    (h : reachesZero n blocks k (rumorSeq 2 n 1 k) = true) :
    ∃ m, rumorSeq 2 n 1 m = 0 := by
  induction blocks generalizing k with
  | zero =>
    exact ⟨k, by simpa [reachesZero] using h⟩
  | succ blocks ih =>
    by_cases hz : rumorSeq 2 n 1 k = 0
    · exact ⟨k, hz⟩
    · rw [reachesZero, if_neg hz, advance_eq] at h
      exact ih (k + 512) h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma checked : ∀ i : Fin 151, reachesZero (2 * i.val + 3) 24 0 1 = true := by
  decide +kernel

end OMA.RumorFiniteOdd

theorem OMA.solution : OMA.R_oeis_a177356_R5_H1_R1.H1 := by
  intro n hlo hhi hodd
  let i : Fin 151 := ⟨(n - 3) / 2, by omega⟩
  have hn : 2 * i.val + 3 = n := by
    change 2 * ((n - 3) / 2) + 3 = n
    omega
  have h := OMA.RumorFiniteOdd.checked i
  rw [hn] at h
  exact OMA.RumorFiniteOdd.reachesZero_sound n 24 0 h
