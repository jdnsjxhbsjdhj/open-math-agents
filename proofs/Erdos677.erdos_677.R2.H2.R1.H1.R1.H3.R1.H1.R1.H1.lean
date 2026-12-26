import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H3_R1_H1_R1

-- Step Erdos677.erdos_677.R2.H2.R1.H1.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction Erdos677.erdos_677.R2.H2.R1.H1.R1.H3.R1.H1.R1
-- Credit: @huurou
-- H1 := ∀ m n : ℕ, m ≤ 300 → 18 ≤ n → n + 5 ≤ m → (n + 3) % 3 = 0 → (m + 3) % 3 ≠ 0 →     (n + 3) % 2 = 1 → (m + 3) % 2 = 1 →     (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) ≠       3 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

-- Source: Thomas Julsgaard, https://aixiv.online/pdf/2612.03214v1, Proposition 6.2.
-- uses note #3163668
-- uses note #3163705
-- 挟み撃ちの方針は @Polymath45 のノートによる。
-- 二分探索は比6の補題 Erdos677.erdos_677.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1 の証明案を応用。

private def fiveProduct (n : ℕ) : ℕ :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)

private theorem fiveProduct_mono : Monotone fiveProduct := by
  intro a b hab
  unfold fiveProduct
  gcongr

-- 二分探索で下側の添字を選ぶ。各添字の不等式は次の補題で検証する。
private def lowerIndex (target : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if fiveProduct mid < target then lowerIndex target fuel mid hi
    else lowerIndex target fuel lo mid

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkedBrackets :
    ∀ n : Fin 296, 18 ≤ n.val →
      let target := 3 * fiveProduct n.val
      let k := lowerIndex target 9 0 512
      fiveProduct k < target ∧ target < fiveProduct (k + 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro m n hm hn hsep _ _ _ _
  have hbound : n < 296 := by omega
  let k := lowerIndex (3 * fiveProduct n) 9 0 512
  have hbracket : fiveProduct k < 3 * fiveProduct n ∧ 3 * fiveProduct n < fiveProduct (k + 1) :=
    checkedBrackets ⟨n, hbound⟩ hn
  change fiveProduct m ≠ 3 * fiveProduct n
  by_cases h : m ≤ k
  · exact ne_of_lt (lt_of_le_of_lt (fiveProduct_mono h) hbracket.1)
  · have h' : k + 1 ≤ m := by omega
    exact ne_of_gt (lt_of_lt_of_le hbracket.2 (fiveProduct_mono h'))
