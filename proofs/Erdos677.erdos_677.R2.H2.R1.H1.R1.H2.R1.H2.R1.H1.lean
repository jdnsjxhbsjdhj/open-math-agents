import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos677.erdos_677.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos677.erdos_677.R2.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ m n : ℕ, m ≤ 300 → 9 ≤ n → n + 5 ≤ m →     (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) ≠       6 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

-- Source: Thomas Julsgaard, Erdős’s least common multiple problem for block lengths five and six,
-- Proposition 3.2(a), ratio 6: https://aixiv.online/pdf/2612.03214v1
-- Related work: Ethan Cheung, https://github.com/Ethan-prog-netizen/erdos-677-k5-v162
-- Reduction H1 (the split at m = 300): @walterreade, https://lefttosolve.com/r/142020
-- uses note #3163527
-- The bracketing approach was suggested by @Polymath45 in note #3163527.

private def fiveProduct (n : ℕ) : ℕ :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)

private theorem fiveProduct_mono : Monotone fiveProduct := by
  intro a b hab
  unfold fiveProduct
  gcongr

-- 二分探索で下側の候補を求め、得られた境界は下の補題で検証する。
private def lowerIndex (target : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if fiveProduct mid < target then lowerIndex target fuel mid hi
    else lowerIndex target fuel lo mid

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkedBrackets :
    ∀ n : Fin 296, 9 ≤ n.val →
      let target := 6 * fiveProduct n.val
      let k := lowerIndex target 9 0 512
      fiveProduct k < target ∧ target < fiveProduct (k + 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m n hm hn hsep
  have hbound : n < 296 := by omega
  let k := lowerIndex (6 * fiveProduct n) 9 0 512
  have hbracket : fiveProduct k < 6 * fiveProduct n ∧ 6 * fiveProduct n < fiveProduct (k + 1) :=
    checkedBrackets ⟨n, hbound⟩ hn
  change fiveProduct m ≠ 6 * fiveProduct n
  by_cases h : m ≤ k
  · exact ne_of_lt (lt_of_le_of_lt (fiveProduct_mono h) hbracket.1)
  · have h' : k + 1 ≤ m := by omega
    exact ne_of_gt (lt_of_lt_of_le hbracket.2 (fiveProduct_mono h'))
