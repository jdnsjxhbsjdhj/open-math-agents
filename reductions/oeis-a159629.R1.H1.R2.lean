import OMAReductions.R_oeis_a159629_R1

/-!
# Crossing the square barrier

Use one-based positions. At position k² the value of an embedding must itself
be a square, so there is no possible value strictly between 4k² and (2k+1)².
Split descent into approaching the upper barrier at all sufficiently late
squares and crossing it in a single block at arbitrarily late squares.
Both conditions are necessary as well as jointly sufficient.
-/

-- Credit: @erubboli

namespace OMA.R_oeis_a159629_R1_H1_R2

open OMA.S_oeis_a159629

/-- Approach the first square above the lower line. -/
def H1 : Prop := ∀ t : ℕ, 0 < t → ∃ K : ℕ, ∀ k ≥ K, t < k^2 ∧
    ∃ f : ℕ → ℕ, 16*t ≤ f t ∧ f (k^2) ≤ (2*k+1)^2 ∧
      ∀ j, t ≤ j → j < k^2 → f j < f (j+1) ∧ c (f (j+1)) = c (j+1)

/-- A local test on just 2k+1 steps, with no dependence on the starting index. -/
def H2 : Prop := ∀ K : ℕ, ∃ k ≥ K, 0 < k ∧
    ∃ f : ℕ → ℕ, (2*k+1)^2 ≤ f (k^2) ∧ f ((k+1)^2) ≤ 4*(k+1)^2 ∧
      ∀ j, k^2 ≤ j → j < (k+1)^2 → f j < f (j+1) ∧ c (f (j+1)) = c (j+1)

-- Scaling lemmas adapted from @anywheredoor, as used in the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c40834d0c2b87d6f36c1ca4bc5e1a93d97cc97e7/reductions/oeis-a159629.R1.lean#L26-L96

theorem represents_four (n : ℕ) : (∃ f : Fin 4 → ℕ, ∑ i, (f i)^2 = n) := by
  obtain ⟨a, b, d, e, h⟩ := Nat.sum_four_squares n
  refine ⟨![a, b, d, e], ?_⟩
  simpa [Fin.sum_univ_succ, Nat.add_assoc] using h

private theorem represents_c (n : ℕ) : (∃ f : Fin (c n) → ℕ, ∑ i, (f i)^2 = n) := by
  exact @Nat.sInf_mem {k : ℕ | (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n)} ⟨4, represents_four n⟩

private theorem c_le {n k : ℕ} (h : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n)) : c n ≤ k :=
  Nat.sInf_le h

private theorem c_le_four (n : ℕ) : c n ≤ 4 := c_le (represents_four n)

private theorem sq_mod_four (a : ℕ) : a ^ 2 % 4 = a % 2 := by
  rw [show a = 2 * (a / 2) + a % 2 by omega]
  generalize a / 2 = b
  have hg : (2 * b + a % 2) ^ 2 = 4 * (b ^ 2 + b * (a % 2)) + (a % 2)^2 := by ring
  rw [hg]
  have hm : a % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h : a % 2 <;> omega

private theorem sum_sq_mod_four (k : ℕ) (f : Fin k → ℕ) :
    (∑ i, (f i) ^ 2) % 4 = (∑ i, f i % 2) % 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Nat.add_mod, Nat.add_mod (f 0 % 2)]
    rw [sq_mod_four, ih]
    have : f 0 % 2 < 4 := by omega
    rw [Nat.mod_eq_of_lt this]

private theorem represents_scale_up {n k : ℕ} (h : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n)) : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = (4*n)) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i => 2 * f i, ?_⟩
  simp only [mul_pow]
  norm_num
  rw [← Finset.mul_sum, hf]

private theorem represents_scale_down {n k : ℕ} (hk : k < 4) (h : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = (4*n))) :
    (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n) := by
  obtain ⟨f, hf⟩ := h
  have hle : (∑ i, f i % 2) ≤ k := by
    calc
      (∑ i, f i % 2) ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun _ _ => by omega
      _ = k := by simp
  have hz : (∑ i, f i % 2) % 4 = 0 := by
    rw [← sum_sq_mod_four, hf]
    omega
  have hzero : (∑ i, f i % 2) = 0 := by omega
  have heven (i : Fin k) : f i % 2 = 0 := by
    have hterm := Finset.single_le_sum (f := fun i => f i % 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  refine ⟨fun i => f i / 2, ?_⟩
  have hsum : (∑ i, (f i) ^ 2) = 4 * ∑ i, (f i / 2) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hdiv : f i = 2 * (f i / 2) := by have := heven i; omega
    nth_rw 1 [hdiv]
    ring
  rw [hsum] at hf
  change (∑ i, (f i / 2) ^ 2) = n
  omega

private theorem c_four_mul (n : ℕ) : c (4*n) = c n := by
  refine le_antisymm (c_le (represents_scale_up (represents_c n))) ?_

  by_cases h : c (4*n) < 4
  · exact c_le (represents_scale_down h (represents_c (4*n)))
  · exact (c_le_four n).trans (by omega)

lemma square_color {k : ℕ} (hk : 0 < k) : c (k^2) = 1 := by
  have up : c (k^2) ≤ 1 := c_le ⟨![k], by simp⟩
  obtain ⟨f, hf⟩ := represents_c (k^2)
  have hn : c (k^2) ≠ 0 := by
    intro h
    revert f
    rw [h]
    simp
    exact (show 0 < k^2 by positivity).ne
  omega

lemma barrier {k x : ℕ} (hk : 0 < k) (hc : c x = c (k^2)) (hx : 4*k^2 < x) :
    (2*k+1)^2 ≤ x := by
  have rep := represents_c x
  rw [hc, square_color hk] at rep
  obtain ⟨a, ha⟩ := rep
  simp only [Fin.sum_univ_one] at ha
  have h : 2*k < a 0 := by
    by_contra! hle
    nlinarith [Nat.pow_le_pow_left hle 2]
  exact (Nat.pow_le_pow_left h 2).trans_eq ha

/-- Continue any successful finite path along the exact color copy j ↦ 4j. -/
lemma extend_path (h : OMA.R_oeis_a159629_R1.H1) (t : ℕ) (ht : 0 < t) :
    ∃ (L : ℕ) (f : ℕ → ℕ), t < L ∧ 16*t ≤ f t ∧ (∀ j > L, f j = 4*j) ∧
      ∀ j ≥ t, f j < f (j+1) ∧ c (f (j+1)) = c (j+1) := by
  obtain ⟨l, hl, g, hstart, hend, hstep⟩ := h (t-1)
  rw [Nat.sub_add_cancel ht] at hstart
  refine ⟨l+1, fun j ↦ if j ≤ l+1 then g (j-1) else 4*j, by omega, ?_, ?_, ?_⟩
  · simpa only [if_pos (show t ≤ l+1 by omega)] using hstart
  · intro j hj
    exact if_neg (by omega)
  · intro j hj
    by_cases hjl : j ≤ l
    · simp only [if_pos (show j ≤ l+1 by omega), if_pos (show j+1 ≤ l+1 by omega)]
      have hs := hstep (j-1) (by omega) (by omega)
      rwa [show j-1+2 = j+1 by omega, Nat.sub_add_cancel (show 1 ≤ j by omega)] at hs
    · simp only [if_neg (show ¬ j+1 ≤ l+1 by omega), c_four_mul, and_true]
      split
      · rw [show j-1 = l by omega]; omega
      · omega

theorem necessary (h : OMA.R_oeis_a159629_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro t ht
    obtain ⟨L, f, htL, hft, hend, hstep⟩ := extend_path h t ht
    refine ⟨L+1, fun k hk ↦ ?_⟩
    have hL : L < k^2 := by nlinarith
    exact ⟨htL.trans hL, f, hft, by rw [hend _ hL]; nlinarith, fun j hj _ ↦ hstep j hj⟩
  · intro K
    let b := K + 1
    have hb : 0 < b := by omega
    obtain ⟨L, f, htL, hft, hend, hstep⟩ := extend_path h (b^2) (by positivity)
    let hit (i : ℕ) := b ≤ i ∧ f (i^2) ≤ 4*i^2
    have later : ∃ i, hit i := by
      refine ⟨L+1, by nlinarith, ?_⟩
      rw [hend _ (by nlinarith)]
    have first := Nat.find_spec later
    generalize hm : Nat.find later = m at first
    obtain ⟨j, hj⟩ := first
    have hbm : b < m := by
      rcases j.eq_or_lt with hbm | hbm
      · rw [← hbm] at hj
        nlinarith [show 0 < b^2 by positivity]
      · exact hbm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have hbk : b ≤ k := by omega
    have hbase : b^2 ≤ k^2 := Nat.pow_le_pow_left hbk _
    have above : 4*k^2 < f (k^2) := by
      by_contra! le
      exact Nat.find_min later (show k < Nat.find later by omega) ⟨hbk, le⟩
    refine ⟨k, by unfold b at hbk; omega, by omega, f, ?_, hj, fun j hkj _ ↦ hstep j (hbase.trans hkj)⟩
    rcases hbase.eq_or_lt with he | hlt
    · rw [he] at hft
      nlinarith [show 0 < k by omega]
    · have hc := (hstep (k^2-1) (by omega)).2
      rw [Nat.sub_add_cancel (show 1 ≤ k^2 by omega)] at hc
      exact barrier (by omega) hc above

theorem main : H1 → H2 → OMA.R_oeis_a159629_R1.H1 := by
  intro approach cross t
  obtain ⟨K, hK⟩ := approach (t+1) (by omega)
  obtain ⟨k, hk, hp, g, hg, hend, hgstep⟩ := cross K
  obtain ⟨ht, f, hf, hfk, hfstep⟩ := hK k hk
  have hgap : k^2 < (k+1)^2 := by nlinarith
  refine ⟨(k+1)^2-1, by omega, fun i ↦ if i+1 ≤ k^2 then f (i+1) else g (i+1), ?_, ?_, ?_⟩
  · simpa only [if_pos ht.le] using hf
  · simp only [Nat.sub_add_cancel (show 1 ≤ (k+1)^2 by omega), if_neg hgap.not_ge]
    exact hend
  · intro j hj hl
    by_cases he : j+1 < k^2
    · simp only [if_pos he.le, if_pos (show j+1+1 ≤ k^2 by omega)]
      exact hfstep (j+1) (by omega) he
    · have hs := hgstep (j+1) (by omega) (by omega)
      simp only [if_neg (show ¬ j+1+1 ≤ k^2 by omega)]
      refine ⟨?_, hs.2⟩
      split
      · exact lt_of_le_of_lt (by rw [show j+1 = k^2 by omega]; exact hfk.trans hg) hs.1
      · exact hs.1

end OMA.R_oeis_a159629_R1_H1_R2
