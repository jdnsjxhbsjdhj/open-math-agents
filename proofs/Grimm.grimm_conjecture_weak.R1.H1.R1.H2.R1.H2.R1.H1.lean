import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H2_R1_H2_R1

-- Step Grimm.grimm_conjecture_weak.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @qwe75983

/-!
A uniform bound on the next prime suffices here. For the starts up to 300,
the following intervals have length at most 14 and end at a prime.
-/

namespace PrimeWindow

private def From (lo : ℕ) : Prop :=
  ∀ a : ℕ, lo ≤ a → a ≤ 300 → ∃ p : ℕ, p.Prime ∧ a < p ∧ p ≤ a + 14

private theorem step {lo : ℕ} (p : ℕ) (hp : p.Prime) (h : p ≤ lo + 14)
    (next : From p) : From lo := by
  intro a ha hu
  by_cases hlt : a < p
  · exact ⟨p, hp, hlt, by omega⟩
  exact next a (by omega) hu

-- Each prime p covers every remaining start below p, then p itself
-- is the first start that still needs a witness.
private theorem starts : From 0 := by
  refine step 13 (by norm_num) (by decide) ?_
  refine step 23 (by norm_num) (by decide) ?_
  refine step 37 (by norm_num) (by decide) ?_
  refine step 47 (by norm_num) (by decide) ?_
  refine step 61 (by norm_num) (by decide) ?_
  refine step 73 (by norm_num) (by decide) ?_
  refine step 83 (by norm_num) (by decide) ?_
  refine step 97 (by norm_num) (by decide) ?_
  refine step 109 (by norm_num) (by decide) ?_
  refine step 113 (by norm_num) (by decide) ?_
  refine step 127 (by norm_num) (by decide) ?_
  refine step 139 (by norm_num) (by decide) ?_
  refine step 151 (by norm_num) (by decide) ?_
  refine step 163 (by norm_num) (by decide) ?_
  refine step 173 (by norm_num) (by decide) ?_
  refine step 181 (by norm_num) (by decide) ?_
  refine step 193 (by norm_num) (by decide) ?_
  refine step 199 (by norm_num) (by decide) ?_
  refine step 211 (by norm_num) (by decide) ?_
  refine step 223 (by norm_num) (by decide) ?_
  refine step 233 (by norm_num) (by decide) ?_
  refine step 241 (by norm_num) (by decide) ?_
  refine step 251 (by norm_num) (by decide) ?_
  refine step 263 (by norm_num) (by decide) ?_
  refine step 277 (by norm_num) (by decide) ?_
  refine step 283 (by norm_num) (by decide) ?_
  refine step 293 (by norm_num) (by decide) ?_
  refine step 307 (by norm_num) (by decide) ?_
  intro a ha hu
  omega

end PrimeWindow

open PrimeWindow

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n k hn hk _ hkn _ _ _ _ _ hc
  obtain ⟨p, hp, lo, hi⟩ := starts (n - 1) (by omega) (by omega)
  have h : ¬ Nat.Prime (n + (p - n)) := (hc ⟨p - n, by omega⟩).2
  rw [Nat.add_sub_of_le (by omega : n ≤ p)] at h
  exact (h hp).elim
