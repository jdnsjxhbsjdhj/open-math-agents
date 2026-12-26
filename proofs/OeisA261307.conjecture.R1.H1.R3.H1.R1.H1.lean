import OMAReductions.R_OeisA261307_conjecture_R1_H1_R3_H1_R1

-- Step OeisA261307.conjecture.R1.H1.R3.H1.R1.H1: hypothesis H1 of reduction OeisA261307.conjecture.R1.H1.R3.H1.R1
-- Credit: @huurou

open OeisA261307

-- 現在値 x を持って数列をたどり、各着地の条件と最後の値が0であることを確認する。
private def orbitCheck : ℕ → ℕ → ℕ → Bool
  | 0, _, x => decide (x = 0)
  | fuel + 1, i, x =>
    let g := Nat.gcd x (7 * i + 6)
    let y := Int.natAbs ((x : ℤ) - (g : ℤ))
    let potential := 7 * (i + 1) + 6 + 7 * y
    decide (x = 0 ∨ g ≤ 1 ∨ potential = 797 ∨ potential = 6299) &&
      orbitCheck fuel (i + 1) y

private theorem orbitCheck_spec (fuel i : ℕ) (hi : 0 < i)
    (h : orbitCheck fuel i (a i) = true) :
    a (i + fuel) = 0 ∧
      ∀ n, i ≤ n → n < i + fuel →
        a n ≠ 0 → 1 < Nat.gcd (a n) (7 * n + 6) →
          Nat.Prime (7 * (n + 1) + 6 + 7 * a (n + 1)) := by
  induction fuel generalizing i with
  | zero =>
    constructor
    · simpa [orbitCheck] using h
    · intro n hlow hhigh
      omega
  | succ fuel ih =>
    simp only [orbitCheck, ← OMA.R_OeisA261307_conjecture_R1_H1_R3.step_natAbs i hi,
      Bool.and_eq_true_iff, decide_eq_true_eq] at h
    have htail := ih (i + 1) (by omega) h.2
    constructor
    · have hend : i + (fuel + 1) = (i + 1) + fuel := by omega
      rw [hend]
      exact htail.1
    · intro n hlow hhigh hn hg
      by_cases heq : n = i
      · subst n
        rcases h.1 with hz | hg' | hp | hp
        · exact (hn hz).elim
        · omega
        · rw [hp]
          norm_num
        · rw [hp]
          norm_num
      · exact htail.2 n (by omega) (by omega) hn hg

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem orbitCheck_899 : orbitCheck 898 1 1 = true := by
  decide

theorem OMA.solution : OMA.R_OeisA261307_conjecture_R1_H1_R3_H1_R1.H1 := by
  intro m0 m hm0 hstart _ hm hnonzero hprev hg hfac
  have hscan := orbitCheck_spec 898 1 (by decide) (by simpa only [a_1] using orbitCheck_899)
  have hzero : a 899 = 0 := hscan.1
  have hbound : m ≤ 899 := by
    by_contra! h
    exact hnonzero 899 (by omega) h hzero
  have hindex : m - 1 + 1 = m := by omega
  have hp := hscan.2 (m - 1) (by omega) (by omega) hprev hg
  rw [hindex] at hp
  rw [hp.minFac_eq] at hfac
  omega
