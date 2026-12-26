import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H1_R1_H2_R1

/-!
Proof of `CollatzConjecture.collatz_conjecture.R4.H2.R1.H1.R1.H2.R1.H1`.
For every `2 ≤ N ≤ 302`, taking `X = 302` and `a = 1`, every integer `m ∈ [1, 302)`
reaches `1 = 2 ^ 0 * 1` in at most 127 Collatz steps, so the filtered sum is `0` while
`∑ n ∈ Finset.Ico (1 : ℕ) 302, (1 : ℚ) / (n : ℚ) ≥ 1 > 0`.
-/

namespace OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R1_H1_R1_H2_R1_H1

open CollatzConjecture
open scoped Classical

private def cstep (m : ℕ) : ℕ :=
  if m % 2 = 0 then m / 2 else 3 * m + 1

private lemma cstep_eq (m : ℕ) : cstep m = collatzStep m := by
  unfold cstep collatzStep
  by_cases h : Even m
  · rw [if_pos h, if_pos (Nat.even_iff.mp h)]
  · rw [if_neg h, if_neg (fun hm => h (Nat.even_iff.mpr hm))]

private def reachesOne : ℕ → ℕ → Bool
  | 0, m => decide (m = 1)
  | k + 1, m => if m = 1 then true else reachesOne k (cstep m)

private lemma reachesOne_sound : ∀ k m, reachesOne k m = true → ∃ t : ℕ, collatzStep^[t] m = 1
  | 0, m, h => by
    simp only [reachesOne, decide_eq_true_eq] at h
    exact ⟨0, h⟩
  | k + 1, m, h => by
    simp only [reachesOne] at h
    by_cases h1 : m = 1
    · exact ⟨0, h1⟩
    · rw [if_neg h1] at h
      obtain ⟨t, ht⟩ := reachesOne_sound k (cstep m) h
      refine ⟨t + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← cstep_eq]
      exact ht

private def chk (m : ℕ) : Bool :=
  reachesOne 130 (m + 1)

private def chkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => chk lo && chkRange (lo + 1) n

private lemma chkRange_sound (lo n : ℕ) (h : chkRange lo n = true) :
    ∀ m, lo ≤ m → m < lo + n → chk m = true := by
  induction n generalizing lo with
  | zero => intro m h1 h2; omega
  | succ n ih =>
    simp only [chkRange, Bool.and_eq_true] at h
    intro m h1 h2
    by_cases heq : m = lo
    · subst heq; exact h.1
    · exact ih (lo + 1) h.2 m (by omega) (by omega)

private lemma chk_0 : chkRange 0 25 = true := by decide
private lemma chk_1 : chkRange 25 25 = true := by decide
private lemma chk_2 : chkRange 50 25 = true := by decide
private lemma chk_3 : chkRange 75 25 = true := by decide
private lemma chk_4 : chkRange 100 25 = true := by decide
private lemma chk_5 : chkRange 125 25 = true := by decide
private lemma chk_6 : chkRange 150 25 = true := by decide
private lemma chk_7 : chkRange 175 25 = true := by decide
private lemma chk_8 : chkRange 200 25 = true := by decide
private lemma chk_9 : chkRange 225 25 = true := by decide
private lemma chk_10 : chkRange 250 25 = true := by decide
private lemma chk_11 : chkRange 275 25 = true := by decide
private lemma chk_12 : chkRange 300 1 = true := by decide

private lemma chk_all (m : ℕ) (hlo : 0 ≤ m) (hm : m < 301) : chk m = true := by
  if h0 : m < 25 then
    exact chkRange_sound 0 25 chk_0 m (by omega) h0
  else
  if h1 : m < 50 then
    exact chkRange_sound 25 25 chk_1 m (by omega) h1
  else
  if h2 : m < 75 then
    exact chkRange_sound 50 25 chk_2 m (by omega) h2
  else
  if h3 : m < 100 then
    exact chkRange_sound 75 25 chk_3 m (by omega) h3
  else
  if h4 : m < 125 then
    exact chkRange_sound 100 25 chk_4 m (by omega) h4
  else
  if h5 : m < 150 then
    exact chkRange_sound 125 25 chk_5 m (by omega) h5
  else
  if h6 : m < 175 then
    exact chkRange_sound 150 25 chk_6 m (by omega) h6
  else
  if h7 : m < 200 then
    exact chkRange_sound 175 25 chk_7 m (by omega) h7
  else
  if h8 : m < 225 then
    exact chkRange_sound 200 25 chk_8 m (by omega) h8
  else
  if h9 : m < 250 then
    exact chkRange_sound 225 25 chk_9 m (by omega) h9
  else
  if h10 : m < 275 then
    exact chkRange_sound 250 25 chk_10 m (by omega) h10
  else
  if h11 : m < 300 then
    exact chkRange_sound 275 25 chk_11 m (by omega) h11
  else
    exact chkRange_sound 300 1 chk_12 m (by omega) hm

theorem solve : OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H1_R1_H2_R1.H1 := by
  intro N hlo hle
  refine ⟨302, 1, hle, by omega, ?_⟩
  have hempty : ∀ m ∈ Finset.Ico (1 : ℕ) 302,
      ¬ (Odd m ∧ ¬ ∃ t k : ℕ, collatzStep^[t] m = 2 ^ k * 1) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    rintro ⟨_, hno⟩
    have hr := chk_all (m - 1) (Nat.zero_le _) (by omega)
    unfold chk at hr
    rw [Nat.sub_add_cancel hm.1] at hr
    obtain ⟨t, ht⟩ := reachesOne_sound 130 m hr
    exact hno ⟨t, 0, by simpa using ht⟩
  rw [Finset.filter_eq_empty_iff.mpr hempty, Finset.sum_empty, mul_zero]
  have h1mem : (1 : ℕ) ∈ Finset.Ico (1 : ℕ) 302 := Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩
  have hge : (1 : ℚ) / ((1 : ℕ) : ℚ) ≤ ∑ n ∈ Finset.Ico (1 : ℕ) 302, (1 : ℚ) / (n : ℚ) :=
    Finset.single_le_sum (f := fun n : ℕ => (1 : ℚ) / (n : ℚ))
      (fun n _ => by positivity) h1mem
  have hpos : (0 : ℚ) < (1 : ℚ) / ((1 : ℕ) : ℚ) := by norm_num
  exact lt_of_lt_of_le hpos hge

end OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H1_R1_H2_R1.H1 :=
  OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R1_H1_R1_H2_R1_H1.solve
