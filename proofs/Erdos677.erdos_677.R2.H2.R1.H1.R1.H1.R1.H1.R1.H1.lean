import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos677.erdos_677.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @sturdy4days
-- Credit: @meat-daemon-404

/-!
The finite split at m = 300 comes from
https://github.com/lefttosolve2/open-math-agents/blob/c076728f85313cd3e6ae124000263ff313ecce48/reductions/Erdos677.erdos_677.R2.H2.R1.H1.R1.H1.R1.H1.R1.lean
The seven-ratio split is by @T-Julsgaard. The bounds for ratios 2
and 3 were reduced separately by @Ethan-prog-netizen. See https://github.com/Ethan-prog-netizen/erdos-677-k5-v162 and
@Valentinhse's numerical evidence in desk note 434309 on R2.H2.R1.H1.

Here we classify both equations for n ≤ 1024 and any natural m, including
overlapping blocks, without residue restrictions. Centering a block at n+3
suggests scaling by a fifth root. The fractions 54/47 and 76/61 just predict
an integer candidate. Exact integer comparisons with both neighbors certify
the prediction. Monotonicity then excludes every other m at once.
-/

namespace FiveTermRatio

def product (n : ℕ) : ℕ :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)

private lemma increasing : Monotone product := by
  intro x y h
  unfold product
  gcongr

-- Check both ratios in the same bounded proposition, retaining the
-- full classification of @sturdy4days even for overlapping windows.
private def guess (n r : ℕ) : ℕ :=
  (if r = 2 then 54 * (n + 3) / 47 else 76 * (n + 3) / 61) - 3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma bounds : ∀ n ∈ List.range 1025, ∀ r ∈ [2, 3],
    product (guess n r - 1) < r * product n ∧
    r * product n < product (guess n r + 1) ∧
    (product (guess n r) = r * product n → r = 2 ∧ n = 4 ∧ guess n r = 5) := by
  decide +kernel

theorem classify (n m r : ℕ) (hn : n ≤ 1024) (hr : r = 2 ∨ r = 3) :
    product m = r * product n ↔ r = 2 ∧ n = 4 ∧ m = 5 := by
  constructor
  · intro e
    obtain ⟨l, u, hit⟩ := bounds n (List.mem_range.mpr (by omega)) r (by simpa using hr)
    rw [← e] at l u
    have lo : ¬ m ≤ guess n r - 1 := fun h => l.not_ge (increasing h)
    have hi : ¬ guess n r + 1 ≤ m := fun h => u.not_ge (increasing h)
    obtain rfl : m = guess n r := by omega
    exact hit e
  · rintro ⟨rfl, rfl, rfl⟩
    decide

end FiveTermRatio

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro m n hm _ hgap heq
  obtain ⟨_, hn, h⟩ := (FiveTermRatio.classify n m 2 (by omega) (Or.inl rfl)).mp heq
  omega
