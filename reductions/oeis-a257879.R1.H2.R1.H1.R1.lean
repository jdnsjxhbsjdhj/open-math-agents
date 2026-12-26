import OMAReductions.R_oeis_a257879_R1_H2_R1

-- Reduction oeis-a257879.R1.H2.R1.H1.R1 of step oeis-a257879.R1.H2.R1.H1
-- Credit: @drdedge

namespace OMA.R_oeis_a257879_R1_H2_R1_H1_R1

open OMA.S_oeis_a257879 OMA.R_oeis_a257879_R1 OMA.R_oeis_a257879_R1_H2_R1

/-!
Splits the quantitative negative-coverage bound `OMA.R_oeis_a257879_R1_H2_R1.H1`
(`j ≤ (b+1)^3 * 5^b * (a+1) + 1`) into three independent pieces:
* `H1`: the base case `b = 1` (`j ≤ 40 * (a + 1) + 1`).
* `H2`: a global linear upper bound on visited positions (`v ≤ a + 2 * t + 2`).
* `H3`: the inductive step for `b ≥ 2` avoiding `b`-multiplication: once
  `-1, …, -(b-1)` all appear in `(state a d L).2` and all visited values at step `L`
  are at most `a + 2 * L + 2`, the label `-b` appears by step
  `j ≤ 4 * L + 2 * a + 10 * (b + 1)^2 + 1`.
-/

private lemma d_mem_mono (a : ℕ) (d z : ℤ) (k K : ℕ) (hk : k ≤ K)
    (hz : z ∈ (state a d k).2) : z ∈ (state a d K).2 := by
  induction K with
  | zero =>
    have : k = 0 := by omega
    subst this
    exact hz
  | succ K ih =>
    rcases Nat.lt_or_ge K k with hlt | hle
    · have : k = K + 1 := by omega
      subst this
      exact hz
    · obtain ⟨v, e, hs, -⟩ := step_spec (state a d K).1 (state a d K).2
      have hst : state a d (K + 1) = (v :: (state a d K).1, e :: (state a d K).2) := hs
      rw [hst]
      exact List.mem_cons.mpr (.inr (ih hle))

private lemma dSeq_mem_pred (a : ℕ) (d : ℤ) (j : ℕ) (hj : 1 ≤ j) :
    dSeq a d j ∈ (state a d (j - 1)).2 := by
  have heq : dSeq a d j = (state a d (j - 1)).2.reverse.getD (j - 1) 0 := by
    unfold dSeq
    exact snd_getD_le a d (j - 1) j (j - 1) (by omega) (by omega)
  rw [heq, List.getD_eq_getElem _ _
    (by rw [List.length_reverse, (inv a d (j - 1)).2.2.2.1]; omega)]
  exact List.mem_reverse.mp (List.getElem_mem _)

private lemma step_bound (n a : ℕ) (hn : 1 ≤ n) :
    4 * (5 ^ n * (n + 1) ^ 3 * (a + 1)) + 2 * a + 10 * (n + 2) ^ 2 ≤
      5 ^ (n + 1) * (n + 2) ^ 3 * (a + 1) := by
  have h1 : (n + 1) ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 4 * (5 ^ n * (n + 1) ^ 3 * (a + 1)) ≤ 4 * (5 ^ n * (n + 2) ^ 3 * (a + 1)) := by
    gcongr
  have h3 : 2 + 10 * (n + 2) ^ 2 ≤ 5 ^ n * (n + 2) ^ 3 := by
    have hpow : 5 ≤ 5 ^ n := by
      calc 5 = 5 ^ 1 := by norm_num
        _ ≤ 5 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    by_cases hn1 : n = 1
    · subst hn1; norm_num
    · have hpow2 : 25 ≤ 5 ^ n := by
        calc 25 = 5 ^ 2 := by norm_num
          _ ≤ 5 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 2 + 10 * (n + 2) ^ 2 ≤ 25 * (n + 2) ^ 3 := by nlinarith
        _ ≤ 5 ^ n * (n + 2) ^ 3 := Nat.mul_le_mul_right _ hpow2
  have h4 : 2 * a + 10 * (n + 2) ^ 2 ≤ (2 + 10 * (n + 2) ^ 2) * (a + 1) := by
    nlinarith
  have h5 : (2 + 10 * (n + 2) ^ 2) * (a + 1) ≤ 5 ^ n * (n + 2) ^ 3 * (a + 1) := by
    exact Nat.mul_le_mul_right (a + 1) h3
  have h6 : 5 ^ (n + 1) * (n + 2) ^ 3 * (a + 1) =
      4 * (5 ^ n * (n + 2) ^ 3 * (a + 1)) + 5 ^ n * (n + 2) ^ 3 * (a + 1) := by
    ring
  omega

/-- Base case `b = 1`: `-1` appears within `40 * (a + 1) + 1` steps. -/
def H1 : Prop :=
  ∀ (a : ℕ) (d : ℤ), 0 ≤ d →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 40 * (a + 1) + 1 ∧ dSeq a d j = -1

/-- Global linear upper bound on visited positions of Rule 1. -/
def H2 : Prop :=
  ∀ (a : ℕ) (d : ℤ) (t : ℕ), 0 ≤ d →
    ∀ v ∈ (state a d t).1, v ≤ a + 2 * t + 2

/-- Inductive step (`b ≥ 2`) avoiding `b`-multiplication on the hitting time. -/
def H3 : Prop :=
  ∀ (a : ℕ) (d : ℤ) (b L : ℕ), 0 ≤ d → 2 ≤ b →
    (∀ v ∈ (state a d L).1, v ≤ a + 2 * L + 2) →
    (∀ i : ℕ, 1 ≤ i → i < b → -(i : ℤ) ∈ (state a d L).2) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 4 * L + 2 * a + 10 * (b + 1) ^ 2 + 1 ∧ dSeq a d j = -(b : ℤ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a257879_R1_H2_R1.H1 := by
  intro h1 h2 h3 a d b hd hb
  have hind : ∀ n : ℕ, 1 ≤ n →
      ∃ L : ℕ, L ≤ 5 ^ n * (n + 1) ^ 3 * (a + 1) ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ n → -(i : ℤ) ∈ (state a d L).2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      obtain ⟨j, hj1, hjle, hdj⟩ := h1 a d hd
      refine ⟨j - 1, ?_, ?_⟩
      · have : 5 ^ 1 * (1 + 1) ^ 3 * (a + 1) = 40 * (a + 1) := by ring
        omega
      · intro i hi1 hi2
        have : i = 1 := by omega
        subst this
        have hm := dSeq_mem_pred a d j hj1
        rw [hdj] at hm
        exact hm
    | succ n hn ih =>
      obtain ⟨L, hLle, hmem⟩ := ih
      obtain ⟨j, hj1, hjle, hdj⟩ :=
        h3 a d (n + 1) L hd (by omega) (h2 a d L hd) (fun i hi hlt => hmem i hi (by omega))
      refine ⟨max L (j - 1), ?_, ?_⟩
      · apply max_le
        · calc L ≤ 5 ^ n * (n + 1) ^ 3 * (a + 1) := hLle
            _ ≤ 5 ^ (n + 1) * (n + 2) ^ 3 * (a + 1) := by
              apply Nat.mul_le_mul_right
              exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
                (Nat.pow_le_pow_left (by omega) 3)
        · have hbound : 4 * L + 2 * a + 10 * (n + 2) ^ 2 ≤
              4 * (5 ^ n * (n + 1) ^ 3 * (a + 1)) + 2 * a + 10 * (n + 2) ^ 2 := by
            omega
          have hstep := step_bound n a hn
          have hj' : j - 1 ≤ 4 * L + 2 * a + 10 * (n + 2) ^ 2 := by
            have : n + 1 + 1 = n + 2 := by omega
            rw [this] at hjle
            omega
          rw [show n + 1 + 1 = n + 2 by omega]
          omega
      · intro i hi1 hi2
        by_cases hle : i ≤ n
        · exact d_mem_mono a d (-(i : ℤ)) L (max L (j - 1)) (le_max_left _ _) (hmem i hi1 hle)
        · have : i = n + 1 := by omega
          subst this
          have hm := dSeq_mem_pred a d j hj1
          rw [hdj] at hm
          exact d_mem_mono a d (-((n + 1 : ℕ) : ℤ)) (j - 1) (max L (j - 1)) (le_max_right _ _) hm
  obtain ⟨L, hLle, hmem⟩ := hind b hb
  obtain ⟨j, hj1, hjle, hdj⟩ := pointIndex a d (-(b : ℤ)) L (hmem b hb le_rfl)
  refine ⟨j, hj1, ?_, hdj⟩
  have hcomm : (b + 1) ^ 3 * 5 ^ b * (a + 1) = 5 ^ b * (b + 1) ^ 3 * (a + 1) := by ring
  omega

end OMA.R_oeis_a257879_R1_H2_R1_H1_R1
