import OMAReductions.R_arxiv_2603_17434_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
A collision determines the larger base from its index and the floor root
of the common value. Evaluation at two and negative two gives congruences
on the indices. A bound on the gap to the next perfect power gives a
further condition on candidates of degree at least three. When one index
is a multiple of the other, a recurrence along that stride bounds the
smaller index.
-/

open Polynomial Polynomial.Chebyshev

namespace OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R2

private noncomputable def value (a : ℤ) (n : ℕ) : ℤ :=
  (S ℤ (n : ℤ)).eval a

private theorem value_zero (a : ℤ) : value a 0 = 1 := by
  simp [value]

private theorem value_one (a : ℤ) : value a 1 = a := by
  simp [value]

private theorem value_step (a : ℤ) (n : ℕ) :
    value a (n + 2) = a * value a (n + 1) - value a n := by
  simp [value, Nat.cast_add, S_add_two]

private theorem positive_and_increasing {a : ℤ} (ha : 3 ≤ a) (n : ℕ) :
    0 < value a n ∧ value a n < value a (n + 1) := by
  induction n with
  | zero => simp [value_zero, value_one]; omega
  | succ n ih =>
    change 0 < value a (n + 1) ∧ value a (n + 1) < value a (n + 2)
    rw [value_step]
    have hpos := ih.1.trans ih.2
    have hprod := mul_nonneg (show 0 ≤ a - 2 by omega) hpos.le
    exact ⟨hpos, by nlinarith only [ih.2, hprod]⟩

private theorem next_power_bounds {a : ℤ} (ha : 3 ≤ a) (n : ℕ) :
    (a - 1) * value a n < value a (n + 1) ∧
      value a (n + 1) ≤ a * value a n := by
  cases n with
  | zero => simp [value_zero, value_one]
  | succ n =>
    change (a - 1) * value a (n + 1) < value a (n + 2) ∧
      value a (n + 2) ≤ a * value a (n + 1)
    rw [value_step]
    obtain ⟨hp, hlt⟩ := positive_and_increasing ha n
    constructor <;> linarith

private theorem weak_power_bounds {a : ℤ} (ha : 3 ≤ a) (n : ℕ) :
    (a - 1) ^ n ≤ value a n ∧ value a n ≤ a ^ n := by
  induction n with
  | zero => simp [value_zero]
  | succ n ih =>
    obtain ⟨hl, hu⟩ := next_power_bounds ha n
    rw [pow_succ, pow_succ, mul_comm (_ ^ n), mul_comm (a ^ n)]
    exact ⟨(mul_le_mul_of_nonneg_left ih.1 (by omega)).trans hl.le,
      hu.trans (mul_le_mul_of_nonneg_left ih.2 (by omega))⟩

private theorem strict_power_bounds {a : ℤ} (ha : 3 ≤ a) {n : ℕ} (hn : 2 ≤ n) :
    (a - 1) ^ n < value a n ∧ value a n < a ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h := weak_power_bounds ha (m + 1)
  have hl := (next_power_bounds ha (m + 1)).1
  constructor
  · rw [show m + 2 = (m + 1) + 1 by omega, pow_succ, mul_comm]
    exact (mul_le_mul_of_nonneg_left h.1 (show 0 ≤ a - 1 by omega)).trans_lt hl
  · rw [value_step, show m + 2 = (m + 1) + 1 by omega, pow_succ, mul_comm (a ^ (m + 1)) a]
    exact (sub_lt_self _ (positive_and_increasing ha m).1).trans_le
      (mul_le_mul_of_nonneg_left h.2 (show 0 ≤ a by omega))

private theorem increase_with_base {a b : ℤ} (ha : 3 ≤ a) (hab : a < b) (n : ℕ) :
    0 ≤ value b n - value a n ∧
      value b n - value a n < value b (n + 1) - value a (n + 1) := by
  induction n with
  | zero => simp [value_zero, value_one, hab]
  | succ n ih =>
    change 0 ≤ value b (n + 1) - value a (n + 1) ∧
      value b (n + 1) - value a (n + 1) < value b (n + 2) - value a (n + 2)
    rw [value_step, value_step]
    have hdelta := ih.1.trans ih.2.le
    have hp := mul_nonneg (show 0 ≤ b - 2 by omega) hdelta
    have hq := mul_pos (sub_pos.mpr hab) (positive_and_increasing ha (n + 1)).1
    exact ⟨hdelta, by nlinarith only [ih.2, hp, hq]⟩

private theorem index_order {a b : ℤ} {i j : ℕ} (ha : 3 ≤ a) (hab : a < b)
    (hj : 2 ≤ j) (h : value a i = value b j) : j < i := by
  by_contra! hij
  have hmono : Monotone (value a) :=
    (strictMono_nat_of_lt_succ fun n => (positive_and_increasing ha n).2).monotone
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hd := increase_with_base ha hab m
  have hm := hmono hij
  change value a i ≤ value a (m + 1) at hm
  change value a i = value b (m + 1) at h
  omega

private def recurrence (a : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => a
  | n + 2 => a * recurrence a (n + 1) - recurrence a n

private theorem recurrence_eq (a : ℤ) (n : ℕ) : recurrence a n = value a n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [recurrence, value_zero]
  | one => simp [recurrence, value_one]
  | more n hn hn1 => rw [recurrence, value_step, hn, hn1]

private def candidate (a i j : ℕ) : ℕ :=
  Nat.nthRoot j (recurrence a i).toNat + 1

private def shared (a b : ℤ) : Prop :=
  ∃ d : ℤ, 0 ≤ d ∧ d ^ 2 = (a ^ 2 - 4) * (b ^ 2 - 4)

private theorem candidate_eq {a b i j : ℕ} (hb : 3 ≤ b) (hj : 2 ≤ j)
    (he : value a i = value b j) : candidate a i j = b := by
  have hb' : (3 : ℤ) ≤ b := by exact_mod_cast hb
  have hn := (positive_and_increasing hb' j).1.le
  obtain ⟨hl, hu⟩ := strict_power_bounds hb' hj
  have hcast := Int.toNat_of_nonneg hn
  have hsub : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by
    exact Int.ofNat_sub (by omega)
  have hl' : (b - 1) ^ j ≤ (value b j).toNat := by exact_mod_cast (by
    rw [hsub, hcast]
    exact hl.le : (((b - 1 : ℕ) : ℤ) ^ j ≤ ((value b j).toNat : ℤ)))
  have hu' : (value b j).toNat < b ^ j := by
    exact_mod_cast (by rw [hcast]; exact hu : ((value b j).toNat : ℤ) < (b : ℤ) ^ j)
  have hb0 : b - 1 ≤ Nat.nthRoot j (value b j).toNat :=
    (Nat.le_nthRoot_iff (by omega)).2 hl'
  have hb1 : Nat.nthRoot j (value b j).toNat < b :=
    (Nat.nthRoot_lt_iff (by omega)).2 hu'
  unfold candidate
  rw [recurrence_eq, he]
  omega

private theorem value_mod {a b m : ℤ} (h : a ≡ b [ZMOD m]) (n : ℕ) :
    value a n ≡ value b n [ZMOD m] := by
  induction n using Nat.twoStepInduction with
  | zero => simp [value_zero]
  | one => simpa [value_one] using h
  | more n hn hn1 =>
    rw [value_step, value_step]
    exact (h.mul hn1).sub hn

private def compatible (a b : ℤ) (i j : ℕ) : Prop :=
  (∀ m : ℤ, m ∣ a - 2 → m ∣ b - 2 → m ∣ (i : ℤ) - j) ∧
  (∀ m : ℤ, m ∣ a + 2 → m ∣ b + 2 →
    m ∣ (-1 : ℤ) ^ i * (i + 1 : ℤ) - (-1 : ℤ) ^ j * (j + 1 : ℤ))

private theorem compatible_of_eq {a b : ℤ} {i j : ℕ} (h : value a i = value b j) :
    compatible a b i j := by
  constructor
  · intro m ha hb
    have u := value_mod (Int.modEq_iff_dvd.mpr ha : (2 : ℤ) ≡ a [ZMOD m]) i
    have v := value_mod (Int.modEq_iff_dvd.mpr hb : (2 : ℤ) ≡ b [ZMOD m]) j
    rw [h] at u
    have w := Int.modEq_iff_dvd.mp (v.trans u.symm)
    simpa [value] using w
  · intro m ha hb
    have ea : (-2 : ℤ) ≡ a [ZMOD m] := Int.modEq_iff_dvd.mpr (by simpa using ha)
    have eb : (-2 : ℤ) ≡ b [ZMOD m] := Int.modEq_iff_dvd.mpr (by simpa using hb)
    have u := value_mod ea i
    have v := value_mod eb j
    rw [h] at u
    simpa [value] using Int.modEq_iff_dvd.mp (v.trans u.symm)

private theorem defect_bounds {b : ℤ} (hb : 3 ≤ b) (m : ℕ) :
    (m + 1 : ℤ) * (b - 1) ^ m ≤ b ^ (m + 2) - value b (m + 2) ∧
      b ^ (m + 2) - value b (m + 2) ≤ (m + 1 : ℤ) * b ^ m := by
  induction m with
  | zero => norm_num [value, S_two]
  | succ m ih =>
    have hlo := (weak_power_bounds hb (m + 1)).1
    have hhi := (weak_power_bounds hb (m + 1)).2
    have hid : b ^ (m + 3) - value b (m + 3) =
        b * (b ^ (m + 2) - value b (m + 2)) + value b (m + 1) := by
      rw [show m + 3 = (m + 1) + 2 by omega, value_step]
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]
      ring
    rw [show m + 1 + 2 = m + 3 by omega, hid]
    constructor
    · calc
        _ ≤ b * ((m + 1 : ℤ) * (b - 1) ^ m) + (b - 1) ^ (m + 1) := by
          have hp := mul_nonneg (show 0 ≤ (m + 1 : ℤ) from by positivity)
            (pow_nonneg (show 0 ≤ b - 1 by omega) m)
          push_cast
          rw [pow_succ]
          nlinarith only [hp]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ih.1 (by omega)) hlo
    · calc
        _ ≤ b * ((m + 1 : ℤ) * b ^ m) + b ^ (m + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left ih.2 (by omega)) hhi
        _ = _ := by push_cast; rw [pow_succ]; ring

private def defectCompatible (b n : ℤ) (j : ℕ) : Prop :=
  ((j : ℤ) - 1) * (b - 1) ^ (j - 2) ≤ b ^ j - n ∧
    b ^ j - n ≤ ((j : ℤ) - 1) * b ^ (j - 2)

private theorem defectCompatible_of_eq {a b : ℤ} {i j : ℕ} (hb : 3 ≤ b)
    (hj : 2 ≤ j) (h : value a i = value b j) : defectCompatible b (value a i) j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  rw [h]
  simpa [defectCompatible, Nat.cast_add, show (2 : ℤ) - 1 = 1 by decide, add_sub_assoc]
    using defect_bounds hb m

private theorem cheb_stride (n : ℤ) (k : ℕ) :
    C ℤ (k : ℤ) * S ℤ n = S ℤ (n + k) + S ℤ (n - k) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [two_mul]
  | one =>
    simp only [Nat.cast_one, C_one]
    linear_combination -(S_add_one ℤ n)
  | more k hk hk1 =>
    push_cast at hk1 ⊢
    rw [show n + ((k : ℤ) + 2) = n + k + 2 by ring,
      show n - ((k : ℤ) + 2) = n - k - 2 by ring]
    have hplus := S_add_two ℤ (n + k)
    have hminus := S_sub_two ℤ (n - k)
    rw [show n + (k : ℤ) + 1 = n + ((k : ℤ) + 1) by ring] at hplus
    rw [show n - (k : ℤ) - 1 = n - ((k : ℤ) + 1) by ring] at hminus
    linear_combination S ℤ n * C_add_two ℤ k + X * hk1 - hk - hplus - hminus

private noncomputable def strideTrace (a : ℤ) (k : ℕ) : ℤ :=
  (C ℤ (k : ℤ)).eval a

private theorem strideTrace_eq {a : ℤ} {k : ℕ} (hk : 2 ≤ k) :
    strideTrace a k = value a k - value a (k - 2) := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  have h := congrArg (fun p : ℤ[X] => p.eval a) (C_eq_S_sub_X_mul_S ℤ ((l : ℤ) + 2))
  simp only [eval_sub, eval_mul, eval_X] at h
  rw [show (l : ℤ) + 2 - 1 = (l : ℤ) + 1 by ring] at h
  have h' : strideTrace a (l + 2) = 2 * value a (l + 2) - a * value a (l + 1) := by
    simpa [strideTrace, value, Nat.cast_add] using h
  rw [h', Nat.add_sub_cancel]
  linarith only [value_step a l]

private theorem stride_step (a : ℤ) (k m : ℕ) :
    value a (k * (m + 2)) = strideTrace a k * value a (k * (m + 1)) -
      value a (k * m) := by
  have h := congrArg (fun p : ℤ[X] => p.eval a)
    (cheb_stride ((k : ℤ) * ((m : ℤ) + 1)) k)
  simp only [eval_mul] at h
  rw [show (k : ℤ) * ((m : ℤ) + 1) + k = (k : ℤ) * ((m : ℤ) + 2) by ring,
    show (k : ℤ) * ((m : ℤ) + 1) - k = (k : ℤ) * m by ring] at h
  have h' : strideTrace a k * value a (k * (m + 1)) =
      value a (k * (m + 2)) + value a (k * m) := by
    simpa [strideTrace, value, Nat.cast_add, Nat.cast_mul] using h
  linarith only [h']

private theorem strideTrace_large {a : ℤ} {k : ℕ} (ha : 3 ≤ a) (hk : 2 ≤ k) :
    a ≤ strideTrace a k := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  rw [strideTrace_eq (by omega), Nat.add_sub_cancel]
  have hmono : Monotone (value a) :=
    (strictMono_nat_of_lt_succ fun n => (positive_and_increasing ha n).2).monotone
  have h1 : a ≤ value a (l + 1) := by
    simpa [value_one] using hmono (show 1 ≤ l + 1 by omega)
  have h2 := (next_power_bounds ha (l + 1)).1
  have hp := mul_nonneg (show 0 ≤ a - 3 by omega)
    (positive_and_increasing ha (l + 1)).1.le
  nlinarith only [h1, h2, hp, (positive_and_increasing ha l).2]

private theorem stride_above_trace {a : ℤ} {k : ℕ} (ha : 3 ≤ a) (hk : 2 ≤ k) (m : ℕ) :
    value (strideTrace a k) (m + 1) < value a (k * (m + 1)) := by
  let c := strideTrace a k
  have hc : 3 ≤ c := ha.trans (strideTrace_large ha hk)
  change value c (m + 1) < value a (k * (m + 1))
  have go (n : ℕ) :
      0 ≤ value a (k * n) - value c n ∧
      value a (k * n) - value c n < value a (k * (n + 1)) - value c (n + 1) := by
    induction n with
    | zero =>
      have h := strideTrace_eq (a := a) hk
      have hp := (positive_and_increasing ha (k - 2)).1
      norm_num [value_zero, value_one]
      change strideTrace a k < value a k
      omega
    | succ n ih =>
      change 0 ≤ value a (k * (n + 1)) - value c (n + 1) ∧
        value a (k * (n + 1)) - value c (n + 1) <
          value a (k * (n + 2)) - value c (n + 2)
      rw [stride_step, value_step]
      change _ ∧ _ < c * value a (k * (n + 1)) - value a (k * n) -
        (c * value c (n + 1) - value c n)
      have hn := ih.1.trans ih.2.le
      have hp := mul_nonneg (show 0 ≤ c - 2 by omega) hn
      exact ⟨hn, by nlinarith only [ih.2, hp]⟩
  obtain ⟨hl, hlt⟩ := go m
  omega

private theorem stride_upper {a : ℤ} {k : ℕ} (ha : 3 ≤ a) (hk : 2 ≤ k) (m : ℕ) :
    value a (k * (m + 1)) ≤ value a k * strideTrace a k ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    change value a (k * (m + 2)) ≤ value a k * strideTrace a k ^ (m + 1)
    rw [stride_step, pow_succ, ← mul_assoc, mul_comm (value a k * _)]
    have hp := (positive_and_increasing ha (k * m)).1
    exact (sub_le_self _ hp.le).trans
      (mul_le_mul_of_nonneg_left ih (by linarith [strideTrace_large ha hk]))

private theorem above_neighbor {c : ℤ} (hc : 3 ≤ c) (m : ℕ) :
    (2 * c + (m + 1 : ℤ)) * c ^ m < 2 * value (c + 1) (m + 1) := by
  have hc' : 3 ≤ c + 1 := by omega
  induction m with
  | zero => simp [value_one]; omega
  | succ m ih =>
    change (2 * c + (m + 1 + 1 : ℤ)) * c ^ (m + 1) < 2 * value (c + 1) (m + 2)
    have hweak := (weak_power_bounds hc' (m + 1)).1
    rw [show c + 1 - 1 = c by ring] at hweak
    have hgrow := (next_power_bounds hc' m).1
    rw [show c + 1 - 1 = c by ring] at hgrow
    have hp := (positive_and_increasing hc' m).1
    have hp' := mul_nonneg (show 0 ≤ c - 2 by omega) hp.le
    have hstep : 2 * c * value (c + 1) (m + 1) + value (c + 1) (m + 1) ≤
        2 * value (c + 1) (m + 2) := by
      rw [value_step]
      nlinarith only [hgrow, hp']
    calc
      _ = c * ((2 * c + (m + 1 : ℤ)) * c ^ m) + c ^ (m + 1) := by
        rw [pow_succ]; ring
      _ < c * (2 * value (c + 1) (m + 1)) + value (c + 1) (m + 1) :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ih (by omega)) hweak
      _ ≤ _ := by linarith only [hstep]

private theorem value_monotone_base {a b : ℤ} (ha : 3 ≤ a) (hab : a ≤ b) (n : ℕ) :
    value a n ≤ value b n := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  · exact sub_nonneg.mp (increase_with_base ha hab n).1

private theorem bound_multiple {a b : ℤ} {j k : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hk : 2 ≤ k) (hj : 2 ≤ j)
    (he : value a (k * j) = value b j) : (j : ℤ) < 2 * value a (k - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp only [Nat.succ_eq_add_one] at *
  let c := strideTrace a k
  have hc : 3 ≤ c := ha.trans (strideTrace_large ha hk)
  have hlo := stride_above_trace ha hk m
  change value c (m + 1) < value a (k * (m + 1)) at hlo
  have hbc : c + 1 ≤ b := by
    by_contra! h
    have hm := value_monotone_base hb (show b ≤ c by omega) (m + 1)
    linarith only [hlo, he, hm]
  by_contra! too_large
  have htrace := strideTrace_eq (a := a) hk
  change c = value a k - value a (k - 2) at htrace
  have hcast : 2 * value a k ≤ 2 * c + (m + 1 : ℤ) := by
    push_cast at too_large
    linarith only [htrace, too_large]
  have hbound := mul_le_mul_of_nonneg_right hcast (pow_nonneg (show 0 ≤ c by omega) m)
  have hupper := stride_upper ha hk m
  change value a (k * (m + 1)) ≤ value a k * c ^ m at hupper
  have hneighbor := above_neighbor hc m
  have hmono := value_monotone_base (show 3 ≤ c + 1 by omega) hbc (m + 1)
  nlinarith only [hbound, hupper, hneighbor, hmono, he]

private theorem fine_defect_bounds {b : ℤ} (hb : 3 ≤ b) (m : ℕ) :
    let remainder := (m + 3 : ℤ) * b ^ (m + 2) - (b ^ (m + 4) - value b (m + 4))
    0 ≤ remainder ∧ 2 * remainder ≤ (m + 2 : ℤ) * (m + 1 : ℤ) * b ^ m := by
  induction m with
  | zero =>
    have h2 : value b 2 = b ^ 2 - 1 := by simp [value, S_two]
    have h3 : value b 3 = b * (b ^ 2 - 1) - b := by
      simpa only [Nat.reduceAdd, value_one, h2] using value_step b 1
    have h4 : value b 4 = b * (b * (b ^ 2 - 1) - b) - (b ^ 2 - 1) := by
      simpa only [Nat.reduceAdd, h2, h3] using value_step b 2
    dsimp
    norm_num [h4] <;> ring_nf <;> norm_num
  | succ m ih =>
    dsimp at ih ⊢
    push_cast
    have hb0 : 0 ≤ b := by omega
    have hbound := (defect_bounds hb (m + 1)).2
    have hnonnegative := (weak_power_bounds hb (m + 3)).2
    have hid : b ^ (m + 1 + 4) - value b (m + 1 + 4) =
        b * (b ^ (m + 4) - value b (m + 4)) + value b (m + 3) := by
      rw [show m + 1 + 4 = (m + 3) + 2 by omega, value_step,
        show m + 3 + 2 = (m + 4) + 1 by omega, pow_succ,
        show m + 3 + 1 = m + 4 by omega]
      ring
    have hr : ((m : ℤ) + 1 + 3) * b ^ (m + 1 + 2) -
        (b ^ (m + 1 + 4) - value b (m + 1 + 4)) =
        b * ((m + 3 : ℤ) * b ^ (m + 2) - (b ^ (m + 4) - value b (m + 4))) +
          (b ^ (m + 3) - value b (m + 3)) := by
      rw [hid, show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]
      ring
    rw [hr]
    have hbound' : b ^ (m + 3) - value b (m + 3) ≤
        (m + 2 : ℤ) * b ^ (m + 1) := by convert hbound using 1 <;> push_cast <;> ring
    constructor
    · exact add_nonneg (mul_nonneg hb0 ih.1) (sub_nonneg.mpr hnonnegative)
    · have hmain := mul_le_mul_of_nonneg_left ih.2 hb0
      rw [pow_succ b m] at hbound' ⊢
      norm_num only [Nat.cast_add, Nat.cast_one] at hmain
      nlinarith only [hbound', hmain]

private theorem fineDefect_of_eq {a b : ℤ} {i j : ℕ} (hb : 3 ≤ b)
    (hj : 4 ≤ j) (h : value a i = value b j) :
    2 * (((j : ℤ) - 1) * b ^ (j - 2) - (b ^ j - value a i)) ≤
      ((j : ℤ) - 2) * ((j : ℤ) - 3) * b ^ (j - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 4 := ⟨j - 4, by omega⟩
  rw [h]
  have hh := (fine_defect_bounds hb m).2
  push_cast
  convert hh using 1 <;> ring

private def ratioCompatible (a : ℤ) (i j : ℕ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → i = k * j → (j : ℤ) < 2 * value a (k - 2)

private def fineCompatible (b n : ℤ) (j : ℕ) : Prop :=
  4 ≤ j → 2 * (((j : ℤ) - 1) * b ^ (j - 2) - (b ^ j - n)) ≤
    ((j : ℤ) - 2) * ((j : ℤ) - 3) * b ^ (j - 4)

def H1 : Prop := ∀ a b i j : ℕ, 3 ≤ a → a < b → 2 ≤ i → 2 ≤ j →
  shared a b → value a i ≠ value b j

def H2 : Prop := ∀ a i : ℕ, 3 ≤ a → 2 < i →
  let b := candidate a i 2
  a < b → ¬ shared a b → compatible a b i 2 → value a i ≠ (b : ℤ) ^ 2 - 1

def H3 : Prop := ∀ a i j : ℕ, 3 ≤ a → 3 ≤ j → j < i →
  let b := candidate a i j
  a < b → ¬ shared a b → compatible a b i j → defectCompatible b (value a i) j →
    fineCompatible b (value a i) j → ratioCompatible a i j → value a i ≠ value b j

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2603_17434_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ a b i j ha hab hi hj eq
  exfalso
  change value (a : ℤ) i = value (b : ℤ) j at eq
  by_cases hs : shared a b
  · exact h₁ a b i j ha hab hi hj hs eq
  have ord := index_order (by exact_mod_cast ha) (by exact_mod_cast hab) hj eq
  have hc := candidate_eq (by omega) hj eq
  have hm := compatible_of_eq eq
  by_cases j₂ : j = 2
  · subst j
    have hf := h₂ a i ha ord
    dsimp at hf
    rw [hc] at hf
    exact hf hab hs hm (by simpa [value, S_two] using eq)
  · have hf := h₃ a i j ha (by omega) ord
    dsimp at hf
    rw [hc] at hf
    have hb : (3 : ℤ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
    have hratio : ratioCompatible a i j := by
      intro k hk hkj
      apply bound_multiple (by exact_mod_cast ha) hb hk hj
      simpa [← hkj] using eq
    exact hf hab hs hm (defectCompatible_of_eq hb hj eq)
      (fun hj₄ => fineDefect_of_eq hb hj₄ eq) hratio eq


end OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R2
