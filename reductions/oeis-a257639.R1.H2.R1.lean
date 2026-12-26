import OMAReductions.R_oeis_a257639_R1

/-!
# Reduction oeis-a257639.R1.H2.R1: log-concavity and no-adjacent-ties reduction on the peak window

In `OMA.R_oeis_a257639_R1.H2`, uniqueness of the maximum of `k ↦ Q n k` is restricted to the
window `W(n) = { k | n ≤ 2 * k * (k + 1) ∧ 8 * (k - 1) ^ 2 < 9 * n }` for `n ≥ 22`.

We prove unconditionally:
1. For every `n ≥ 22`, `Nat.sqrt n ∈ W(n)`, so `W(n)` is a nonempty finite contiguous interval.
2. For every `n ≥ 22` and `k ∈ W(n)`, `1 ≤ k` and `k * (k + 1) ≤ 2 * n`, whence `0 < Q n k`
   by constructing the explicit distinct-parts partition `{1, ..., k - 1} ∪ {n - k * (k - 1) / 2}`.
3. Therefore, weak log-concavity on the interior of `W(n)` (`H1`) together with absence of
   adjacent ties in `W(n)` (`H2`) forces strict unimodality on `W(n)` and hence a unique
   maximum in `W(n)`, yielding `OMA.R_oeis_a257639_R1.H2`.
-/

namespace OMA.R_oeis_a257639_R1_H2_R1

open Finset
open OMA.S_oeis_a257639

private lemma two_mul_sum_Icc (m : ℕ) :
    2 * ∑ i ∈ Icc 1 m, i = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : m + 1 ∉ Icc 1 m := by simp
    rw [hIcc, sum_insert hnot, mul_add, ih]
    ring

private lemma Q_pos_of_tri {n k : ℕ} (hk : 1 ≤ k) (htri : k * (k + 1) ≤ 2 * n) :
    0 < Q n k := by
  set t := ∑ i ∈ Icc 1 (k - 1), i
  have h2t : 2 * t = (k - 1) * k := by
    have h := two_mul_sum_Icc (k - 1)
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
    rw [hk1] at h
    exact h
  have hsum_le : t + k ≤ n := by
    have : (k - 1) * k + 2 * k = k * (k + 1) := by
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      nlinarith
    omega
  set top := n - t
  have htop_ge : k ≤ top := by omega
  have htop_le : top ≤ n := Nat.sub_le n t
  set s : Finset ℕ := insert top (Icc 1 (k - 1))
  have hnot : top ∉ Icc 1 (k - 1) := by
    simp only [mem_Icc, not_and, not_le]
    intro _
    omega
  unfold Q
  apply card_pos.mpr
  refine ⟨s, mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_, ?_⟩⟩
  · intro x hx
    simp only [s, mem_insert, mem_Icc] at hx ⊢
    rcases hx with rfl | ⟨h1, h2⟩
    · exact ⟨by omega, htop_le⟩
    · exact ⟨h1, by omega⟩
  · rw [card_insert_of_notMem hnot, Nat.card_Icc]
    omega
  · rw [sum_insert hnot]
    change top + t = n
    omega

private lemma tri_of_win {n k : ℕ} (hn : 22 ≤ n)
    (hlo : n ≤ 2 * k * (k + 1)) (hhi : 8 * (k - 1) ^ 2 < 9 * n) :
    1 ≤ k ∧ k * (k + 1) ≤ 2 * n := by
  have hk1 : 1 ≤ k := by
    by_contra hc
    have hk0 : k = 0 := by omega
    subst hk0
    omega
  refine ⟨hk1, ?_⟩
  by_cases h5 : k ≤ 5
  · nlinarith
  · have hkm : k - 1 + 1 = k := by omega
    nlinarith [sq (k - 1)]

private lemma le_n_of_win {n k : ℕ} (hn : 22 ≤ n)
    (hlo : n ≤ 2 * k * (k + 1)) (hhi : 8 * (k - 1) ^ 2 < 9 * n) :
    k ≤ n := by
  obtain ⟨hk1, htri⟩ := tri_of_win hn hlo hhi
  nlinarith

private lemma sqrt_in_win {n : ℕ} (hn : 22 ≤ n) :
    n ≤ 2 * Nat.sqrt n * (Nat.sqrt n + 1) ∧ 8 * (Nat.sqrt n - 1) ^ 2 < 9 * n := by
  set s := Nat.sqrt n
  have h1 : s * s ≤ n := Nat.sqrt_le n
  have h2 : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have hs1 : 1 ≤ s := by
    by_contra hc
    have : s = 0 := by omega
    rw [this] at h2
    omega
  have hsm : s - 1 + 1 = s := by omega
  constructor
  · nlinarith
  · nlinarith [sq (s - 1)]

private lemma inWin_between {n a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (ha : n ≤ 2 * a * (a + 1)) (hc : 8 * (c - 1) ^ 2 < 9 * n) :
    n ≤ 2 * b * (b + 1) ∧ 8 * (b - 1) ^ 2 < 9 * n := by
  constructor
  · exact le_trans ha (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hab) (Nat.add_le_add_right hab 1))
  · have hsub : b - 1 ≤ c - 1 := Nat.sub_le_sub_right hbc 1
    have hsq : (b - 1) ^ 2 ≤ (c - 1) ^ 2 := Nat.pow_le_pow_left hsub 2
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 8 hsq) hc

/-- Weak log-concavity of `Q n` on triples `(k - 1, k, k + 1)` inside the window `W(n)`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 22 ≤ n →
    n ≤ 2 * (k - 1) * k → 8 * k ^ 2 < 9 * n → 1 ≤ k →
    Q n (k - 1) * Q n (k + 1) ≤ Q n k ^ 2

/-- Absence of adjacent ties in `Q n` on adjacent pairs `(k, k + 1)` inside the window `W(n)`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 22 ≤ n →
    n ≤ 2 * k * (k + 1) → 8 * k ^ 2 < 9 * n →
    Q n k ≠ Q n (k + 1)

theorem main : H1 → H2 → OMA.R_oeis_a257639_R1.H2 := by
  intro h1 h2 n hn
  set W : Finset ℕ :=
    (range (n + 1)).filter fun j => n ≤ 2 * j * (j + 1) ∧ 8 * (j - 1) ^ 2 < 9 * n
  have mem_W : ∀ j : ℕ, j ∈ W ↔ n ≤ 2 * j * (j + 1) ∧ 8 * (j - 1) ^ 2 < 9 * n := by
    intro j
    simp only [W, mem_filter, mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      have hle := le_n_of_win hn h.1 h.2
      exact ⟨by omega, h⟩
  have hW_ne : W.Nonempty := ⟨Nat.sqrt n, (mem_W (Nat.sqrt n)).mpr (sqrt_in_win hn)⟩
  obtain ⟨m, hmW, hmax⟩ := exists_max_image W (Q n) hW_ne
  obtain ⟨hm_lo, hm_hi⟩ := (mem_W m).mp hmW
  have hW_btw : ∀ a b c : ℕ, a ≤ b → b ≤ c → a ∈ W → c ∈ W → b ∈ W := by
    intro a b c hab hbc ha hc
    exact (mem_W b).mpr (inWin_between hab hbc ((mem_W a).mp ha).1 ((mem_W c).mp hc).2)
  have hpos_W : ∀ j : ℕ, j ∈ W → 0 < Q n j := by
    intro j hj
    obtain ⟨hj_lo, hj_hi⟩ := (mem_W j).mp hj
    obtain ⟨hj1, htri⟩ := tri_of_win hn hj_lo hj_hi
    exact Q_pos_of_tri hj1 htri
  have hright : ∀ d : ℕ, m + d + 1 ∈ W → Q n (m + d + 1) < Q n (m + d) := by
    intro d
    induction d with
    | zero =>
      intro hW1
      simp only [Nat.add_zero] at hW1 ⊢
      have hle : Q n (m + 1) ≤ Q n m := hmax (m + 1) hW1
      have h1_hi : 8 * m ^ 2 < 9 * n := by simpa using ((mem_W (m + 1)).mp hW1).2
      have hne : Q n m ≠ Q n (m + 1) := h2 n m hn hm_lo h1_hi
      omega
    | succ d ih =>
      intro hW2
      have hW1 : m + d + 1 ∈ W := hW_btw m (m + d + 1) (m + (d + 1) + 1) (by omega) (by omega) hmW hW2
      have hW0 : m + d ∈ W := hW_btw m (m + d) (m + (d + 1) + 1) (by omega) (by omega) hmW hW2
      have hlt_prev : Q n (m + d + 1) < Q n (m + d) := ih hW1
      have hpos1 : 0 < Q n (m + d + 1) := hpos_W (m + d + 1) hW1
      have hlo0 : n ≤ 2 * (m + d) * (m + d + 1) := ((mem_W (m + d)).mp hW0).1
      have hhi2 : 8 * (m + d + 1) ^ 2 < 9 * n := by
        simpa [Nat.add_assoc] using ((mem_W (m + (d + 1) + 1)).mp hW2).2
      have hlc : Q n (m + d) * Q n (m + d + 2) ≤ Q n (m + d + 1) ^ 2 := by
        have hlc0 := h1 n (m + d + 1) hn (by simpa [Nat.add_sub_cancel] using hlo0) hhi2 (by omega)
        simpa [Nat.add_sub_cancel, Nat.add_assoc] using hlc0
      have hmul : Q n (m + d) * Q n (m + d + 2) < Q n (m + d) * Q n (m + d + 1) := by
        calc
          Q n (m + d) * Q n (m + d + 2) ≤ Q n (m + d + 1) ^ 2 := hlc
          _ = Q n (m + d + 1) * Q n (m + d + 1) := sq _
          _ < Q n (m + d) * Q n (m + d + 1) := Nat.mul_lt_mul_of_pos_right hlt_prev hpos1
      have hres : Q n (m + d + 2) < Q n (m + d + 1) := Nat.lt_of_mul_lt_mul_left hmul
      simpa [Nat.add_assoc] using hres
  have hright_all : ∀ d : ℕ, m + d + 1 ∈ W → Q n (m + d + 1) < Q n m := by
    intro d
    induction d with
    | zero => exact hright 0
    | succ d ih =>
      intro hW2
      have hW1 : m + d + 1 ∈ W := hW_btw m (m + d + 1) (m + (d + 1) + 1) (by omega) (by omega) hmW hW2
      exact lt_trans (hright (d + 1) hW2) (ih hW1)
  have hleft : ∀ d : ℕ, d < m → m - d - 1 ∈ W → Q n (m - d - 1) < Q n (m - d) := by
    intro d
    induction d with
    | zero =>
      intro hdm hW1
      simp only [Nat.sub_zero] at hW1 ⊢
      have hle : Q n (m - 1) ≤ Q n m := hmax (m - 1) hW1
      have h1_lo : n ≤ 2 * (m - 1) * (m - 1 + 1) := ((mem_W (m - 1)).mp hW1).1
      have hne : Q n (m - 1) ≠ Q n m := by
        have hne0 := h2 n (m - 1) hn h1_lo hm_hi
        simpa [Nat.sub_add_cancel hdm] using hne0
      omega
    | succ d ih =>
      intro hdm hW2
      have hW1 : m - d - 1 ∈ W := hW_btw (m - (d + 1) - 1) (m - d - 1) m (by omega) (by omega) hW2 hmW
      have hW0 : m - d ∈ W := hW_btw (m - (d + 1) - 1) (m - d) m (by omega) (by omega) hW2 hmW
      have hlt_prev : Q n (m - d - 1) < Q n (m - d) := ih (by omega) hW1
      have hpos1 : 0 < Q n (m - d - 1) := hpos_W (m - d - 1) hW1
      have hk_ge1 : 1 ≤ m - d - 1 := (tri_of_win hn ((mem_W _).mp hW1).1 ((mem_W _).mp hW1).2).1
      have hsub1 : m - d - 1 - 1 = m - (d + 1) - 1 := by omega
      have hadd1 : m - d - 1 + 1 = m - d := by omega
      have hlo2 : n ≤ 2 * (m - d - 1 - 1) * (m - d - 1) := by
        have h := ((mem_W (m - (d + 1) - 1)).mp hW2).1
        have heq1 : m - (d + 1) - 1 = m - d - 1 - 1 := by omega
        have heq2 : m - d - 1 - 1 + 1 = m - d - 1 := by omega
        rwa [heq1, heq2] at h
      have hhi0 : 8 * (m - d - 1) ^ 2 < 9 * n := ((mem_W (m - d)).mp hW0).2
      have hlc : Q n (m - (d + 1) - 1) * Q n (m - d) ≤ Q n (m - d - 1) ^ 2 := by
        have hlc0 := h1 n (m - d - 1) hn hlo2 hhi0 hk_ge1
        rwa [hsub1, hadd1] at hlc0
      have hmul : Q n (m - (d + 1) - 1) * Q n (m - d) < Q n (m - d - 1) * Q n (m - d) := by
        calc
          Q n (m - (d + 1) - 1) * Q n (m - d) ≤ Q n (m - d - 1) ^ 2 := hlc
          _ = Q n (m - d - 1) * Q n (m - d - 1) := sq _
          _ < Q n (m - d - 1) * Q n (m - d) := Nat.mul_lt_mul_of_pos_left hlt_prev hpos1
      have hres : Q n (m - (d + 1) - 1) < Q n (m - d - 1) := Nat.lt_of_mul_lt_mul_right hmul
      have heq : m - (d + 1) = m - d - 1 := by omega
      rwa [← heq] at hres
  have hleft_all : ∀ d : ℕ, d < m → m - d - 1 ∈ W → Q n (m - d - 1) < Q n m := by
    intro d
    induction d with
    | zero => exact hleft 0
    | succ d ih =>
      intro hdm hW2
      have hW1 : m - d - 1 ∈ W := hW_btw (m - (d + 1) - 1) (m - d - 1) m (by omega) (by omega) hW2 hmW
      have hstep := hleft (d + 1) hdm hW2
      have heq : m - (d + 1) = m - d - 1 := by omega
      rw [heq] at hstep
      exact lt_trans hstep (ih (by omega) hW1)
  refine ⟨m, hm_lo, hm_hi, fun j hj_lo hj_hi hne => ?_⟩
  have hjW : j ∈ W := (mem_W j).mpr ⟨hj_lo, hj_hi⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hd : m - (m - j - 1) - 1 = j := by omega
    have hltm : m - j - 1 < m := by omega
    rw [← hd] at hjW ⊢
    exact hleft_all (m - j - 1) hltm hjW
  · have hd : m + (j - m - 1) + 1 = j := by omega
    rw [← hd] at hjW ⊢
    exact hright_all (j - m - 1) hjW

end OMA.R_oeis_a257639_R1_H2_R1
