import OMAReductions.R_oeis_a279143_R3_H2_R1_H1_R1

-- Credit: @tch1001
namespace OMA.R_oeis_a279143_R3_H2_R1_H1_R1_H4_R1

open OMA.S_oeis_a279143 OMA.R_oeis_a279143_R3

/-- Every three consecutive stages starting at 10 contain a pulse at site 7. -/
def H1 : Prop := ∀ s : ℕ, 10 ≤ s →
    cell 137 s 7 0 = true ∨ cell 137 (s+1) 7 0 = true ∨ cell 137 (s+2) 7 0 = true

/-- A pulse at site 7 has no simultaneous pulse on its left flank. -/
def H2 : Prop := ∀ s : ℕ, 11 ≤ s → cell 137 s 7 0 = true → cell 137 s 5 0 = false

/- A pulse at an odd axis site lights the even cell shared with its next
odd neighbor. The neighbor cannot fire on the following tick. -/
private lemma next_dark {t : ℕ} {x y m : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hmx : m = x+1 ∨ m = x-1) (hmy : m = y+1 ∨ m = y-1)
    (lit : cell 137 t x 0 = true) : cell 137 (t+1) y 0 = false := by
  have adj := local_rules.1 t x 0 (by omega) lit
  have hm : cell 137 t m 0 = true := hmx.elim (fun h => h ▸ adj.1) (fun h => h ▸ adj.2.1)
  rcases hmy with h | h <;> rw [h] at hm <;> simp [local_rules.2.2.2 t y, hy, hm]

/- If 7 and 9 fire together at t, site 7 misses the next three ticks:
at t+1 the shared even cell 8 blocks it, at t+2 the left flank blocks it,
and at t+3 the shared-neighbor rule blocks a three-tick return. -/
private lemma joint_gap (t : ℕ) (h5 : cell 137 t 5 0 = false)
    (h7 : cell 137 t 7 0 = true) (h9 : cell 137 t 9 0 = true) :
    cell 137 (t+1) 7 0 = false ∧ cell 137 (t+2) 7 0 = false ∧
      cell 137 (t+3) 7 0 = false := by
  have h8 : cell 137 (t+1) 7 0 = false :=
    next_dark (m := 8) (by decide) (by decide) (Or.inr rfl) (Or.inl rfl) h9
  have h6 : cell 137 (t+1) 6 0 = true := by
    simpa [h5,h7] using local_rules.2.2.2 t 6
  have hnext : cell 137 (t+2) 7 0 = false := by
    simpa [h6] using local_rules.2.2.2 (t+1) 7
  exact ⟨h8,hnext,(shared_neighbor t 8 (by decide) h7 h9).1⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_oeis_a279143_R3_H2_R1_H1_R1.H4 := by
  intro cover left t
  by_cases early : t < 3
  · interval_cases t <;> decide +kernel
  let s := t+7
  change cell 137 (s+1) 9 0 = false
  by_contra! bad
  have lit : cell 137 (s+1) 9 0 = true := by simpa using bad
  have prev : cell 137 s 7 0 = false := by
    cases c : cell 137 s 7 0 with
    | false => rfl
    | true =>
      have h := next_dark (y := 9) (m := 8) (by decide) (by decide)
        (Or.inl rfl) (Or.inr rfl) c
      simp [lit] at h
  have after : cell 137 (s+2) 7 0 = false :=
    next_dark (m := 8) (by decide) (by decide) (Or.inr rfl) (Or.inl rfl) lit
  have mid : cell 137 (s+1) 7 0 = true := by
    simpa [prev,after] using cover s (by dsimp [s]; omega)
  obtain ⟨u,v,w⟩ := joint_gap (s+1) (left (s+1) (by dsimp [s]; omega) mid) mid lit
  simpa [u,v,w] using cover (s+2) (by dsimp [s]; omega)

end OMA.R_oeis_a279143_R3_H2_R1_H1_R1_H4_R1
