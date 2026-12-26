import OMAReductions.R_Brocard_brocard_conjecture_R1_H1_R2_H1_R1

-- Step Brocard.brocard_conjecture.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Brocard.brocard_conjecture.R1.H1.R2.H1.R1
-- Credit: @chrisneeley

private def noOddDiv : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, y, d, x =>
    if d ≥ x then true
    else if y % d == 0 then false
    else noOddDiv fuel y (d + 2) x

private lemma noOddDiv_sound (fuel y d x : ℕ) (hodd : d % 2 = 1)
    (h : noOddDiv fuel y d x = true) :
    ∀ q : ℕ, d ≤ q → q < x → q % 2 = 1 → ¬ q ∣ y := by
  induction fuel generalizing d with
  | zero => simp [noOddDiv] at h
  | succ fuel ih =>
    simp only [noOddDiv] at h
    split_ifs at h with h1 h2
    · intro q hq1 hq2 _
      omega
    · intro q hq1 hq2 hqodd
      rcases eq_or_lt_of_le hq1 with rfl | hlt
      · intro hdvd
        have hmod : y % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [hmod] at h2
      · exact ih (d + 2) (by omega) h q (by omega) hq2 hqodd

private def checkWitness (x y : ℕ) : Bool :=
  decide (x ^ 2 < y ∧ y < x * (x + 1) ∧ (y % 6 = 1 ∨ y % 6 = 5)) &&
  noOddDiv 200 y 5 x

private lemma checkWitness_sound (x y : ℕ) (h : checkWitness x y = true) :
    ∃ y' : ℕ, x ^ 2 < y' ∧ y' < x * (x + 1) ∧
      (y' % 6 = 1 ∨ y' % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q < x → ¬ q ∣ y' := by
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hlo, hhi, hmod6⟩, hnodiv⟩
  refine ⟨y, hlo, hhi, hmod6, fun q hqp hq5 hqx => ?_⟩
  have hqodd : q % 2 = 1 := by
    have hne2 : q ≠ 2 := by omega
    have := hqp.eq_two_or_odd
    omega
  exact noOddDiv_sound 200 y 5 x (by omega) hnodiv q hq5 hqx hqodd

private def witnesses : Array ℕ := #[
  1163, 1297, 1447, 1601, 1777, 1949, 2129, 2309, 2503, 2707, 2917, 3137, 3371, 3607, 3847, 4099, 4357, 4637, 4903, 5189, 5477, 5779, 6089, 6421, 6733, 7057, 7411, 7753, 8101, 8467, 8837, 9221, 9613, 10007, 10427, 10831, 11239, 11677, 12101, 12547, 13001, 13457, 13931, 14401, 14887, 15377, 15877, 16411, 16901, 17431, 17957, 18503, 19051, 19603, 20173, 20743, 21317, 21911, 22501, 23117, 23719, 24337, 24967, 25601, 26249, 26903, 27581, 28229, 28901, 29587, 30293, 30977, 31687, 32401, 33149, 33857, 34603, 35353, 36107, 36871, 37643, 38431, 39209, 40009, 40813, 41617, 42437, 43271, 44101, 44953, 45817, 46663, 47527, 48407, 49297, 50177, 51109, 51991, 52901, 53831, 54767, 55697, 56659, 57601, 58567, 59539, 60521, 61507, 62501, 63521, 64553, 65537, 66569, 67601, 68659, 69697, 70769, 71837, 72901, 73999, 75079, 76207, 77291, 78401, 79531, 80657, 81799, 82963, 84121, 85297, 86441, 87623, 88807, 90001, 91229, 92419, 93637, 94873, 96137, 97367, 98597, 99859, 101141, 102407, 103687, 104987, 106277, 107599, 108907, 110233, 111577
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma all_ok :
    (List.range 151).all (fun i => checkWitness (34 + 2 * i) (witnesses.getD i 0)) = true := by
  decide

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R1_H1_R2_H1_R1.H1 := by
  intro x hlo hhi heven
  have h := List.all_eq_true.mp all_ok ((x - 34) / 2) (List.mem_range.mpr (by omega))
  rw [show 34 + 2 * ((x - 34) / 2) = x by omega] at h
  exact checkWitness_sound x _ h
