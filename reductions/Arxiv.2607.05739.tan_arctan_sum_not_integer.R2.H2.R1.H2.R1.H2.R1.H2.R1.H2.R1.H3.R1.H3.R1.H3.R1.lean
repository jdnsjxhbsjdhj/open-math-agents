import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Range split of the tail R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3 at the 2432-bit and
2560-bit boundaries.

Shifting the half-period index by 57 (resp. 113) multiplies exp(k * pi / 2 - c) by
exp(57 * pi / 2) >= 2^128 (resp. exp(113 * pi / 2) >= 2^256), so the 2^2304 floor bound at
k >= 1017 lifts to 2^2432 at k >= 1074 and to 2^2560 at k >= 1130. The undecic phase window
implies the nonic window because the extra term is below 1 / (2 * n^9).

- H1: finite exclusion of half-periods 1017 <= k <= 1073 (covering 2^2304 <= n < 2^2432).
- H2: finite exclusion of half-periods 1074 <= k <= 1129 (covering 2^2432 <= n < 2^2560).
- H3: the same tail with all carried invariants, above 2^2560 (k >= 1130).
-/

namespace ArctanR2H2Tail2560

open Arxiv.«2607.05739» Finset Filter

theorem floor_shift (c : ℝ) (j k s b e : ℕ)
    (h0 : 2 ^ b ≤ ⌊Real.exp ((j : ℝ) * (Real.pi / 2) - c)⌋₊) (hjk : j + s = k)
    (hs : (2 : ℝ) ^ e ≤ Real.exp ((s : ℝ) * (Real.pi / 2))) :
    2 ^ (b + e) ≤ ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - c)⌋₊ := by
  have hE : (0 : ℝ) ≤ Real.exp ((j : ℝ) * (Real.pi / 2) - c) := (Real.exp_pos _).le
  have hfl := Nat.floor_le hE
  have h0' : (2 : ℝ) ^ b ≤ (⌊Real.exp ((j : ℝ) * (Real.pi / 2) - c)⌋₊ : ℝ) := by
    exact_mod_cast h0
  have h1 : (2 : ℝ) ^ b ≤ Real.exp ((j : ℝ) * (Real.pi / 2) - c) := le_trans h0' hfl
  have hk : Real.exp ((k : ℝ) * (Real.pi / 2) - c) =
      Real.exp ((j : ℝ) * (Real.pi / 2) - c) * Real.exp ((s : ℝ) * (Real.pi / 2)) := by
    rw [← Real.exp_add]
    congr 1
    rw [← hjk]
    push_cast
    ring
  apply Nat.le_floor
  rw [hk]
  push_cast
  rw [pow_add]
  exact mul_le_mul h1 hs (by positivity) hE

theorem exp_57 : (2 : ℝ) ^ 128 ≤ Real.exp (((57 : ℕ) : ℝ) * (Real.pi / 2)) := by
  have h2 : (2 : ℝ) ^ 128 = Real.exp (128 * Real.log 2) := by
    rw [← Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ 128 by positivity), Real.log_pow]
    norm_num
  rw [h2]
  apply Real.exp_le_exp.mpr
  have hpi := Real.pi_gt_d6
  have hl := Real.log_two_lt_d9
  push_cast
  linarith

theorem exp_113 : (2 : ℝ) ^ 256 ≤ Real.exp (((113 : ℕ) : ℝ) * (Real.pi / 2)) := by
  have h2 : (2 : ℝ) ^ 256 = Real.exp (256 * Real.log 2) := by
    rw [← Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ 256 by positivity), Real.log_pow]
    norm_num
  rw [h2]
  apply Real.exp_le_exp.mpr
  have hpi := Real.pi_gt_d6
  have hl := Real.log_two_lt_d9
  push_cast
  linarith

/-- Beyond k = 1074, the floor of exp(k * pi / 2 - c) exceeds 2^2432. -/
theorem n_ge_two_pow_2432 {k : ℕ} (hk : 1074 ≤ k) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    2 ^ 2432 ≤ ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - c)⌋₊ := by
  intro d c
  have h0 : 2 ^ 2304 ≤ ⌊Real.exp (((k - 57 : ℕ) : ℝ) * (Real.pi / 2) - c)⌋₊ :=
    ArctanR2H2Tail2304.n_ge_two_pow_2304 (k := k - 57) (by omega)
  exact floor_shift c (k - 57) k 57 2304 128 h0 (by omega) exp_57

/-- Beyond k = 1130, the floor of exp(k * pi / 2 - c) exceeds 2^2560. -/
theorem n_ge_two_pow_2560 {k : ℕ} (hk : 1130 ≤ k) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    2 ^ 2560 ≤ ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - c)⌋₊ := by
  intro d c
  have h0 : 2 ^ 2304 ≤ ⌊Real.exp (((k - 113 : ℕ) : ℝ) * (Real.pi / 2) - c)⌋₊ :=
    ArctanR2H2Tail2304.n_ge_two_pow_2304 (k := k - 113) (by omega)
  exact floor_shift c (k - 113) k 113 2304 256 h0 (by omega) exp_113

/-- The undecic phase window implies the nonic phase window. -/
theorem nonic_of_undecic {n : ℕ} (hn : 2 ≤ n) (t P : ℝ)
    (h : |t - (P + 3785689925 / (14714929152 * ((n : ℝ) + 1 / 2) ^ 9))| < 1 / (n : ℝ) ^ 11) :
    |t - P| < 1 / (n : ℝ) ^ 9 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn9 : (0 : ℝ) < (n : ℝ) ^ 9 := pow_pos hn0 9
  set y := 3785689925 / (14714929152 * ((n : ℝ) + 1 / 2) ^ 9) with hy
  have hy0 : 0 ≤ y := by positivity
  have hpow : (n : ℝ) ^ 9 ≤ ((n : ℝ) + 1 / 2) ^ 9 := by
    apply pow_le_pow_left₀ hn0.le
    linarith
  have hy1 : y ≤ (1 / 2) / (n : ℝ) ^ 9 := by
    rw [hy, div_le_div_iff₀ (by positivity) hn9]
    linarith
  have h11 : 1 / (n : ℝ) ^ 11 ≤ (1 / 4) / (n : ℝ) ^ 9 := by
    rw [div_le_div_iff₀ (by positivity) hn9]
    have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have he : (n : ℝ) ^ 11 = (n : ℝ) ^ 9 * (n : ℝ) ^ 2 := by ring
    rw [he]
    nlinarith
  have habs : |t - P| ≤ |t - (P + y)| + |y| := by
    calc |t - P| = |(t - (P + y)) + y| := by congr 1; ring
      _ ≤ |t - (P + y)| + |y| := abs_add_le _ _
  rw [abs_of_nonneg hy0] at habs
  have hsum : (1 / 2) / (n : ℝ) ^ 9 + (1 / 4) / (n : ℝ) ^ 9 < 1 / (n : ℝ) ^ 9 := by
    rw [← add_div, div_lt_div_iff_of_pos_right hn9]
    norm_num
  linarith

end ArctanR2H2Tail2560

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

open Arxiv.«2607.05739» Finset Filter

/-- Finite exclusion of all half-periods 1017 <= k <= 1073 (covering 2^2304 <= n < 2^2432). -/
def H1 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 1017 ≤ k → k ≤ 1073 →
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    let u : ℝ := (n : ℝ) + 1 / 2
    2 ^ 2304 ≤ n →
    Odd ((n : ℤ) - (k : ℤ)) →
    |t - (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5) -
      6427097 / (55738368 * u ^ 7))| < 1 / (n : ℝ) ^ 9 →
    False

/-- Finite exclusion of all half-periods 1074 <= k <= 1129 (covering 2^2432 <= n < 2^2560). -/
def H2 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 1074 ≤ k → k ≤ 1129 →
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    let u : ℝ := (n : ℝ) + 1 / 2
    2 ^ 2432 ≤ n →
    Odd ((n : ℤ) - (k : ℤ)) →
    |t - (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5) -
      6427097 / (55738368 * u ^ 7))| < 1 / (n : ℝ) ^ 9 →
    False

/-- The tail above 2^2560 (k >= 1130), carrying undecic phase pinning and all prior invariants. -/
def H3 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 1130 ≤ k →
  let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
  let n := ⌊t⌋₊
  let u : ℝ := (n : ℝ) + 1 / 2
  2 ^ 2560 ≤ n → Odd ((n : ℤ) - (k : ℤ)) →
  |t - (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5) -
    6427097 / (55738368 * u ^ 7) + 3785689925 / (14714929152 * u ^ 9))| < 1 / (n : ℝ) ^ 11 →
  (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ A (n % p)) →
  (A n).natAbs.factorization 2 = (n + 1) / 4 →
  (∀ p : ℕ, p.Prime → p % 4 = 1 → n.factorial.factorization p ≤ (A n).natAbs.factorization p) →
  n ^ (9 * n / 20) ≤ (A n).natAbs ∧ (A n).natAbs ≤ n ^ (3 * n / 5) →
  ∀ m : ℤ, n ^ (9 * n / 20) ≤ m.natAbs ∧ m.natAbs ≤ n ^ (3 * n / 5) →
  let M := 1 + m.natAbs ^ 2
  let K := (kernel n).primeFactors.filter (n < ·)
  let S := ∏ p ∈ M.primeFactors.filter (· ≤ n), p ^ (M.factorization p)
  let Q := ∏ p ∈ K, p
  M.primeFactors.filter (n < ·) = K → Nat.Coprime (A n).natAbs Q →
  (∀ p : ℕ, p.Prime → n < p → (A n).natAbs.factorization p ≤ 1 ∧
    (p ∣ (A n).natAbs ↔ ((Icc 1 n).filter (fun j => p ∣ j ^ 2 + 1)).card = 2) ∧
    (p ∣ M ↔ ((Icc 1 n).filter (fun j => p ∣ j ^ 2 + 1)).card = 1)) →
  (∀ p ∈ K, p ≤ n ^ 2 + 1) → 2 * n / 5 ≤ K.card ∧ K.card ≤ n →
  M = S * Q → S ≤ 2 ^ (49 * n / 4) → n ^ (17 * n / 20) ≤ Q ∧ n ^ (n / 5) * m.natAbs < Q →
  (∀ m' : ℤ, 2 * m'.natAbs < Q →
    (∀ p ∈ K, ∀ j ∈ Icc 1 n, p ∣ j ^ 2 + 1 → (p : ℤ) ∣ m' - (j : ℤ)) → m' = m) →
  |(angleSum n - (k : ℝ) * (Real.pi / 2)) - 1 / (m : ℝ)| ≤ 1 / (3 * (n : ℝ) ^ (4 * n / 3)) →
  (0 < m ↔ (k : ℝ) * (Real.pi / 2) < angleSum n) →
  angleSum n - (k : ℝ) * (Real.pi / 2) = Real.arctan (1 / (m : ℝ)) →
  (∀ j ∈ Icc 1 n, ∀ p : ℕ, p.Prime → n + j < p → p ∣ j ^ 2 + 1 → (p : ℤ) ∣ m - (j : ℤ)) →
  B n ≠ A n * m

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 k hk
  dsimp only
  intro hn hodd hund
  have hn2 := le_trans (Nat.le_self_pow (by norm_num : (2304 : ℕ) ≠ 0) 2) hn
  have hnonic := ArctanR2H2Tail2560.nonic_of_undecic hn2 _ _ hund
  by_cases hle1 : k ≤ 1073
  · exact (h1 k hk hle1 hn hodd hnonic).elim
  · by_cases hle2 : k ≤ 1129
    · have hk1074 : 1074 ≤ k := by omega
      have hn2432 := ArctanR2H2Tail2560.n_ge_two_pow_2432 hk1074
      exact (h2 k hk1074 hle2 hn2432 hodd hnonic).elim
    · have hk1130 : 1130 ≤ k := by omega
      have hn2560 := ArctanR2H2Tail2560.n_ge_two_pow_2560 hk1130
      exact h3 k hk1130 hn2560 hodd hund

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
