import OMAReductions.R_oeis_a240697_R2_H2_R1

-- Step oeis-a240697.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a240697.R2.H2.R1
-- Credit: @chrisneeley
-- H1 := ∀ n : ℕ, 1000 < n → n ≤ 2000 → ¬ 3 ∣ n → n ∉ listed → a n = 2 ∨ a n = 4 ∨ a n = 6

namespace OMA.P_oeis_a240697_R2_H2_R1_H1

open OMA.S_oeis_a240697

private def prAux (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else prAux n f (d + 1)

private def pr (n : ℕ) : Bool := decide (2 ≤ n) && prAux n 65 2

private theorem prAux_sound (n : ℕ) (hn : 2 ≤ n) : ∀ (f d : ℕ), prAux n f d = true →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ n) → n.Prime := by
  intro f
  induction f with
  | zero => intro d h; simp [prAux] at h
  | succ f ih =>
    intro d h hd
    unfold prAux at h
    split_ifs at h with h1 h2
    · by_contra hp
      have h3 := Nat.minFac_sq_le_self (by omega) hp
      have h4 : n.minFac < d := by
        by_contra hc
        have : d * d ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      exact hd _ (Nat.minFac_prime (by omega)).two_le h4 (Nat.minFac_dvd n)
    · exact ih (d + 1) h (fun m hm hlt => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h5 | h5
        · exact hd m hm h5
        · subst h5; exact fun hdv => h2 (Nat.mod_eq_zero_of_dvd hdv))

private theorem pr_sound {n : ℕ} (h : pr n = true) : n.Prime := by
  unfold pr at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact prAux_sound n h.1 65 2 h.2 (fun m hm hlt => by omega)

private def isListedSmall (n : ℕ) : Bool :=
  n == 1054 || n == 1129 || n == 1399 || n == 1469 || n == 1559 || n == 1574

private theorem listed_of_isListedSmall {n : ℕ} (h : isListedSmall n = true) : n ∈ listed := by
  unfold isListedSmall at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide

private def checkEntry (n e : ℕ) : Bool :=
  if n % 3 == 0 || isListedSmall n then true
  else
    let c := e % 4
    let p1 := e / 4
    let d := 2 * c
    decide (1 ≤ c) && decide (c ≤ 3) &&
    decide (p1 + d ≤ 2 * n - d - p1) &&
    pr p1 && pr (p1 + d) && pr (2 * n - d - p1) && pr (2 * n - p1)

private theorem checkEntry_sound {n e : ℕ} (h : checkEntry n e = true)
    (h3 : ¬ 3 ∣ n) (hnl : n ∉ listed) : a n = 2 ∨ a n = 4 ∨ a n = 6 := by
  unfold checkEntry at h
  have hskip : (n % 3 == 0 || isListedSmall n) = false := by
    cases hmod : (n % 3 == 0)
    · cases hls : isListedSmall n
      · rfl
      · exact absurd (listed_of_isListedSmall hls) hnl
    · exfalso; apply h3; exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
  rw [hskip] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hc1, hc3⟩, hle⟩, hp1⟩, hp2⟩, hp3⟩, hp4⟩ := h
  set c := e % 4
  set p1 := e / 4
  set d := 2 * c
  have hd : d = 2 ∨ d = 4 ∨ d = 6 := by omega
  have hgap : IsGap n d :=
    ⟨p1, p1 + d, 2 * n - d - p1, 2 * n - p1,
      pr_sound hp1, pr_sound hp2, pr_sound hp3, pr_sound hp4,
      by omega, hle, by omega, by omega, by omega, by omega⟩
  exact OMA.R_oeis_a240697_R2.key hd hgap

private def checkList : ℕ → List ℕ → Bool
  | _, [] => true
  | n, e :: es => checkEntry n e && checkList (n + 1) es

private theorem checkList_sound : ∀ (start : ℕ) (L : List ℕ), checkList start L = true →
    ∀ k, (hk : k < L.length) → checkEntry (start + k) (L[k]'hk) = true := by
  intro start L
  induction L generalizing start with
  | nil => intro _ k hk; simp at hk
  | cons e es ih =>
    intro h k hk
    unfold checkList at h
    rw [Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have hk' : k' < es.length := by simpa using hk
      have hrec := ih (start + 1) h.2 k' hk'
      simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hrec

private def w0 : List ℕ := [
  13, 0, 14, 23, 0, 55, 47, 0, 607, 71, 0, 31, 95, 0, 55, 13, 0, 151, 527, 0,
  1495, 167, 0, 127, 191, 0, 151, 215, 0, 247, 335, 0, 271, 767, 0, 295, 23, 0, 247, 47,
  0, 271, 13, 0, 14, 13, 0, 31, 47, 0, 55, 71, 0, 0, 95, 0, 391, 13, 0, 127,
  215, 0, 151, 167, 0, 1495, 13, 0, 1087, 215, 0, 14, 13, 0, 31, 335, 0, 55, 1007, 0,
  295, 1007, 0, 127, 335, 0, 127, 431, 0, 151, 2255, 0, 391, 407, 0, 415, 431, 0, 247, 527
]
private theorem w0_len : w0.length = 100 := by decide
private theorem w0_ok : checkList 1001 w0 = true := by decide +kernel

private def w1 : List ℕ := [
  0, 247, 911, 0, 14, 935, 0, 295, 23, 0, 895, 47, 0, 2407, 71, 0, 391, 95, 0, 391,
  13, 0, 14, 23, 0, 1495, 47, 0, 0, 71, 0, 1087, 95, 0, 1087, 13, 0, 14, 23, 0,
  775, 47, 0, 607, 71, 0, 31, 95, 0, 14, 935, 0, 55, 3287, 0, 895, 13, 0, 127, 191,
  0, 127, 215, 0, 151, 1055, 0, 775, 1007, 0, 3415, 13, 0, 247, 47, 0, 14, 71, 0, 55,
  23, 0, 295, 47, 0, 1495, 71, 0, 127, 95, 0, 14, 13, 0, 31, 215, 0, 14, 167, 0
]
private theorem w1_len : w1.length = 100 := by decide
private theorem w1_ok : checkList 1101 w1 = true := by decide +kernel

private def w2 : List ℕ := [
  55, 23, 0, 127, 47, 0, 127, 71, 0, 127, 23, 0, 151, 23, 0, 1735, 47, 0, 247, 71,
  0, 14, 95, 0, 247, 23, 0, 271, 47, 0, 295, 71, 0, 1327, 95, 0, 391, 215, 0, 14,
  335, 0, 55, 167, 0, 415, 191, 0, 607, 215, 0, 127, 335, 0, 151, 695, 0, 895, 407, 0,
  1735, 407, 0, 607, 335, 0, 247, 1055, 0, 271, 2255, 0, 14, 407, 0, 3415, 13, 0, 1087, 47,
  0, 31, 71, 0, 55, 95, 0, 415, 527, 0, 775, 671, 0, 127, 167, 0, 151, 13, 0, 895
]
private theorem w2_len : w2.length = 100 := by decide
private theorem w2_ok : checkList 1201 w2 = true := by decide +kernel

private def w3 : List ℕ := [
  215, 0, 895, 767, 0, 895, 671, 0, 247, 695, 0, 14, 911, 0, 295, 335, 0, 3415, 767, 0,
  3415, 911, 0, 1087, 407, 0, 391, 431, 0, 415, 13, 0, 14, 23, 0, 4495, 47, 0, 1327, 71,
  0, 31, 95, 0, 14, 13, 0, 14, 23, 0, 55, 23, 0, 127, 47, 0, 14, 13, 0, 31,
  95, 0, 31, 1247, 0, 55, 13, 0, 247, 167, 0, 127, 191, 0, 127, 215, 0, 14, 1247, 0,
  295, 407, 0, 3007, 431, 0, 247, 335, 0, 247, 335, 0, 271, 3527, 0, 295, 13, 0, 0, 407
]
private theorem w3_len : w3.length = 100 := by decide
private theorem w3_ok : checkList 1301 w3 = true := by decide +kernel

private def w4 : List ℕ := [
  0, 14, 13, 0, 31, 1055, 0, 55, 1847, 0, 415, 527, 0, 127, 527, 0, 127, 695, 0, 14,
  1775, 0, 631, 23, 0, 3415, 47, 0, 247, 71, 0, 14, 95, 0, 55, 695, 0, 295, 1847, 0,
  775, 167, 0, 127, 191, 0, 151, 215, 0, 391, 1415, 0, 415, 23, 0, 775, 23, 0, 247, 47,
  0, 271, 71, 0, 295, 95, 0, 895, 0, 0, 895, 167, 0, 607, 167, 0, 391, 191, 0, 14,
  215, 0, 1111, 23, 0, 5695, 13, 0, 2407, 47, 0, 1087, 71, 0, 775, 95, 0, 775, 2567, 0
]
private theorem w4_len : w4.length = 100 := by decide
private theorem w4_ok : checkList 1401 w4 = true := by decide +kernel

private def w5 : List ℕ := [
  2455, 13, 0, 607, 167, 0, 631, 191, 0, 895, 215, 0, 14, 3767, 0, 4135, 527, 0, 3007, 527,
  0, 14, 335, 0, 775, 335, 0, 1471, 2567, 0, 1495, 407, 0, 1087, 407, 0, 31, 431, 0, 55,
  695, 0, 14, 2567, 0, 1495, 23, 0, 127, 47, 0, 151, 71, 0, 1231, 95, 0, 1735, 0, 0,
  1735, 13, 0, 247, 167, 0, 271, 191, 0, 295, 215, 0, 1735, 0, 0, 1735, 767, 0, 2407, 767,
  0, 391, 1031, 0, 14, 13, 0, 31, 3287, 0, 55, 3767, 0, 1327, 407, 0, 14, 431, 0, 55
]
private theorem w5_len : w5.length = 100 := by decide
private theorem w5_ok : checkList 1501 w5 = true := by decide +kernel

private def w6 : List ℕ := [
  935, 0, 151, 5207, 0, 3295, 23, 0, 127, 47, 0, 14, 71, 0, 247, 95, 0, 271, 3287, 0,
  295, 3287, 0, 247, 167, 0, 271, 13, 0, 14, 13, 0, 31, 47, 0, 55, 71, 0, 2407, 95,
  0, 391, 1535, 0, 127, 335, 0, 151, 167, 0, 2455, 13, 0, 3007, 215, 0, 31, 431, 0, 31,
  935, 0, 14, 3527, 0, 55, 13, 0, 127, 47, 0, 127, 71, 0, 14, 95, 0, 151, 407, 0,
  415, 13, 0, 247, 167, 0, 247, 13, 0, 247, 215, 0, 271, 527, 0, 295, 13, 0, 1327, 767
]
private theorem w6_len : w6.length = 100 := by decide
private theorem w6_ok : checkList 1601 w6 = true := by decide +kernel

private def w7 : List ℕ := [
  0, 391, 1775, 0, 391, 335, 0, 391, 23, 0, 415, 47, 0, 2287, 71, 0, 1471, 95, 0, 1087,
  935, 0, 1111, 767, 0, 775, 167, 0, 607, 191, 0, 14, 13, 0, 14, 13, 0, 31, 47, 0,
  55, 71, 0, 6487, 95, 0, 127, 335, 0, 127, 695, 0, 151, 167, 0, 775, 191, 0, 1327, 215,
  0, 31, 2231, 0, 55, 13, 0, 14, 23, 0, 295, 13, 0, 127, 47, 0, 31, 71, 0, 55,
  13, 0, 391, 407, 0, 415, 167, 0, 127, 167, 0, 151, 13, 0, 295, 215, 0, 1111, 527, 0
]
private theorem w7_len : w7.length = 100 := by decide
private theorem w7_ok : checkList 1701 w7 = true := by decide +kernel

private def w8 : List ℕ := [
  1735, 767, 0, 247, 1415, 0, 271, 335, 0, 14, 335, 0, 55, 23, 0, 1495, 47, 0, 1327, 71,
  0, 31, 95, 0, 31, 1775, 0, 55, 767, 0, 775, 167, 0, 127, 191, 0, 127, 13, 0, 14,
  23, 0, 295, 47, 0, 895, 71, 0, 247, 95, 0, 14, 335, 0, 55, 695, 0, 295, 167, 0,
  4135, 191, 0, 127, 215, 0, 151, 2591, 0, 31, 2615, 0, 31, 5207, 0, 55, 527, 0, 247, 335,
  0, 127, 911, 0, 127, 13, 0, 151, 47, 0, 2455, 71, 0, 607, 95, 0, 247, 695, 0, 14
]
private theorem w8_len : w8.length = 100 := by decide
private theorem w8_ok : checkList 1801 w8 = true := by decide +kernel

private def w9 : List ℕ := [
  1055, 0, 271, 23, 0, 295, 47, 0, 1087, 71, 0, 1111, 13, 0, 391, 2015, 0, 391, 5927, 0,
  415, 167, 0, 607, 191, 0, 14, 13, 0, 31, 2615, 0, 55, 407, 0, 2455, 431, 0, 1327, 1031,
  0, 14, 335, 0, 151, 1415, 0, 631, 527, 0, 1735, 407, 0, 1087, 431, 0, 14, 1535, 0, 271,
  13, 0, 14, 23, 0, 775, 13, 0, 3007, 47, 0, 1231, 71, 0, 14, 95, 0, 415, 167, 0,
  895, 167, 0, 1087, 167, 0, 1111, 191, 0, 1471, 215, 0, 1495, 1247, 0, 2935, 767, 0, 5287, 335
]
private theorem w9_len : w9.length = 100 := by decide
private theorem w9_ok : checkList 1901 w9 = true := by decide +kernel

theorem main : OMA.R_oeis_a240697_R2_H2_R1.H1 := by
  intro n hlo hhi hndiv3 hnl
  if h0 : n ≤ 1100 then
    have hk : n - 1001 < w0.length := by rw [w0_len]; omega
    have hce := checkList_sound 1001 w0 w0_ok (n - 1001) hk
    have hadd : 1001 + (n - 1001) = n := by omega
    rw [hadd] at hce
    exact checkEntry_sound hce hndiv3 hnl
  else if h1 : n ≤ 1200 then
    have hk : n - 1101 < w1.length := by rw [w1_len]; omega
    have hce := checkList_sound 1101 w1 w1_ok (n - 1101) hk
    have hadd : 1101 + (n - 1101) = n := by omega
    rw [hadd] at hce
    exact checkEntry_sound hce hndiv3 hnl
  else if h2 : n ≤ 1300 then
    have hk : n - 1201 < w2.length := by rw [w2_len]; omega
    have hce := checkList_sound 1201 w2 w2_ok (n - 1201) hk
    have hadd : 1201 + (n - 1201) = n := by omega
    rw [hadd] at hce
    exact checkEntry_sound hce hndiv3 hnl
  else if h3 : n ≤ 1400 then
    have hk : n - 1301 < w3.length := by rw [w3_len]; omega
    have hce := checkList_sound 1301 w3 w3_ok (n - 1301) hk
    have hadd : 1301 + (n - 1301) = n := by omega
    rw [hadd] at hce
    exact checkEntry_sound hce hndiv3 hnl
  else if h4 : n ≤ 1500 then
    have hk : n - 1401 < w4.length := by rw [w4_len]; omega
    have hce := checkList_sound 1401 w4 w4_ok (n - 1401) hk
    have hadd : 1401 + (n - 1401) = n := by omega
    rw [hadd] at hce
    exact checkEntry_sound hce hndiv3 hnl
  else if h5 : n ≤ 1600 then
    have hk : n - 1501 < w5.length := by rw [w5_len]; omega
    have hce := checkList_sound 1501 w5 w5_ok (n - 1501) hk
    have hadd : 1501 + (n - 1501) = n := by omega
    rw [hadd] at hce
    exact checkEntry_sound hce hndiv3 hnl
  else if h6 : n ≤ 1700 then
    have hk : n - 1601 < w6.length := by rw [w6_len]; omega
    have hce := checkList_sound 1601 w6 w6_ok (n - 1601) hk
    have hadd : 1601 + (n - 1601) = n := by omega
    rw [hadd] at hce
    exact checkEntry_sound hce hndiv3 hnl
  else if h7 : n ≤ 1800 then
    have hk : n - 1701 < w7.length := by rw [w7_len]; omega
    have hce := checkList_sound 1701 w7 w7_ok (n - 1701) hk
    have hadd : 1701 + (n - 1701) = n := by omega
    rw [hadd] at hce
    exact checkEntry_sound hce hndiv3 hnl
  else if h8 : n ≤ 1900 then
    have hk : n - 1801 < w8.length := by rw [w8_len]; omega
    have hce := checkList_sound 1801 w8 w8_ok (n - 1801) hk
    have hadd : 1801 + (n - 1801) = n := by omega
    rw [hadd] at hce
    exact checkEntry_sound hce hndiv3 hnl
  else if h9 : n ≤ 2000 then
    have hk : n - 1901 < w9.length := by rw [w9_len]; omega
    have hce := checkList_sound 1901 w9 w9_ok (n - 1901) hk
    have hadd : 1901 + (n - 1901) = n := by omega
    rw [hadd] at hce
    exact checkEntry_sound hce hndiv3 hnl
  else omega

end OMA.P_oeis_a240697_R2_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a240697_R2_H2_R1.H1 :=
  OMA.P_oeis_a240697_R2_H2_R1_H1.main
