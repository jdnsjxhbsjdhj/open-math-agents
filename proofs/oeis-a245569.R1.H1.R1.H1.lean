import OMAReductions.R_oeis_a245569_R1_H1_R1

-- Credit: @Furanmai
-- A short cover by pairs of borrowing positions. The first pair covers
-- 425 of the 667 eligible integers. The other seven cover the remainder.
private def choicesM2 : List (ℕ × ℕ × ℕ) :=
  [(3,1,10), (31,1,3), (3,8,10), (37,2,3),
   (3,4,5), (5,2,3), (3,2,10), (3,1,8)]

private def hitM2 (n : ℕ) (z : ℕ × ℕ × ℕ) : Bool :=
  let v := 2 ^ n - 1
  let a := z.1 ^ z.2.1
  let b := z.1 ^ z.2.2
  decide (v % a < n % a ∧ v % b < n % b)

private def coverM2 (d : ℕ) : Bool :=
  let n := 50001 + d
  !(decide (2 ∣ n ∨ n % 6 = 5)) || choicesM2.any (hitM2 n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem coverM2_ok : (List.range 1000).all coverM2 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a245569_R1_H1_R1.H1 := by
  intro n lo hi residue _ _ _ _ _
  right
  have h := List.all_eq_true.mp coverM2_ok (n - 50001) (List.mem_range.mpr (by omega))
  unfold coverM2 at h
  have hadd : 50001 + (n - 50001) = n := by omega
  simp only [hadd, decide_eq_true residue, Bool.not_true, Bool.false_or] at h
  obtain ⟨z, hz, hit⟩ := List.any_eq_true.mp h
  have good : ∀ t ∈ choicesM2, t.1.Prime ∧ 1 ≤ t.2.1 ∧ t.2.1 < t.2.2 := by decide
  obtain ⟨hp, hi', hij⟩ := good z hz
  exact ⟨z.1, z.2.1, z.2.2, hp, hi', hij, of_decide_eq_true hit⟩

