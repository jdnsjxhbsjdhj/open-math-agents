import OMAReductions.R_mo_395188_R1_H1_R1

-- Step mo-395188.R1.H1.R1.H3: hypothesis H3 of reduction mo-395188.R1.H1.R1
-- Credit: @chrisneeley

namespace OMA.P_mo_395188_R1_H1_R1_H3

private lemma iterate_antitone (T : Set ℚ → Set ℚ) (hT : Monotone T) :
    ∀ {a b : ℕ}, a ≤ b → T^[b] Set.univ ⊆ T^[a] Set.univ := by
  intro a b hab
  induction hab with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    have hstep : ∀ k : ℕ, T^[k + 1] Set.univ ⊆ T^[k] Set.univ := by
      intro k
      induction k with
      | zero => exact Set.subset_univ _
      | succ k ihk =>
        simpa only [Function.iterate_succ_apply'] using hT ihk
    exact Set.Subset.trans (hstep _) ih

theorem main : OMA.R_mo_395188_R1_H1_R1.H3 := by
  intro T hT s hs hstr d
  by_cases hd : d = 0
  · subst hd
    obtain ⟨N1, hN1⟩ := hstr 1
    refine ⟨max 1 (s * N1), fun n hn x hx hnonint => ?_⟩
    have hle : s * N1 + 1 ≤ n + 1 := by omega
    have hx' : x ∈ T^[s * N1 + 1] Set.univ := iterate_antitone T hT hle hx
    have hbound := hN1 N1 le_rfl x hx' hnonint
    have hn0 : n ≠ 0 := by omega
    have hpow : (2 ^ (0 ^ n) : ℕ) ≤ 2 ^ (1 ^ N1) := by
      rw [zero_pow hn0, one_pow]
      norm_num
    exact le_trans (by exact_mod_cast hpow) hbound
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
    obtain ⟨N0, hN0⟩ := hstr (d ^ (2 * s))
    refine ⟨s * max N0 1, fun n hn x hx hnonint => ?_⟩
    set m' := n / s
    have hm'N0 : N0 ≤ m' := by
      have : s * N0 ≤ n := le_trans (Nat.mul_le_mul_left s (le_max_left _ _)) hn
      exact (Nat.le_div_iff_mul_le hs).mpr (by rw [mul_comm]; exact this)
    have hm'1 : 1 ≤ m' := by
      have : s * 1 ≤ n := le_trans (Nat.mul_le_mul_left s (le_max_right _ _)) hn
      exact (Nat.le_div_iff_mul_le hs).mpr (by rw [mul_comm]; exact this)
    have hsm'le : s * m' ≤ n := Nat.mul_div_le n s
    have hx' : x ∈ T^[s * m' + 1] Set.univ :=
      iterate_antitone T hT (Nat.add_le_add_right hsm'le 1) hx
    have hbound := hN0 m' hm'N0 x hx' hnonint
    have hnlt : n < s * (m' + 1) := by
      have := Nat.lt_mul_div_succ n hs
      simpa [m', mul_comm] using this
    have hnle : n ≤ 2 * s * m' := by
      have h1 : s * (m' + 1) = s * m' + s := by ring
      have h2 : s ≤ s * m' := Nat.le_mul_of_pos_right s hm'1
      have h3 : 2 * s * m' = s * m' + s * m' := by ring
      omega
    have hexp : d ^ n ≤ (d ^ (2 * s)) ^ m' := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hd1 hnle
    have hpow : (2 ^ (d ^ n) : ℕ) ≤ 2 ^ ((d ^ (2 * s)) ^ m') :=
      Nat.pow_le_pow_right (by norm_num) hexp
    exact le_trans (by exact_mod_cast hpow) hbound

end OMA.P_mo_395188_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_395188_R1_H1_R1.H3 :=
  OMA.P_mo_395188_R1_H1_R1_H3.main
