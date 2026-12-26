import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1_H4

open Finset Classical

/-! ### Part 1: Elementary log-polynomial bound -/

private lemma pow_succ_le_two_mul_pow {a : ℕ} (ha : 720 ≤ a) :
    (a + 1) ^ 360 ≤ 2 * a ^ 360 := by
  have h1 : (0 : ℚ) < (a : ℚ) + 1 := by positivity
  have h2 : (-2 : ℚ) ≤ -(1 / ((a : ℚ) + 1)) := by
    have : (1 : ℚ) / ((a : ℚ) + 1) ≤ 1 := by
      rw [div_le_one h1]
      exact_mod_cast Nat.le_add_left 1 a
    linarith
  have hbern := one_add_mul_le_pow h2 360
  have hbase : (1 : ℚ) + -(1 / ((a : ℚ) + 1)) = (a : ℚ) / ((a : ℚ) + 1) := by
    field_simp
    ring
  rw [hbase] at hbern
  have hhalf : (1 : ℚ) / 2 ≤ 1 + (360 : ℕ) * -(1 / ((a : ℚ) + 1)) := by
    have ha' : (720 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    have hdiv : (360 : ℚ) / ((a : ℚ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h1 (by norm_num : (0 : ℚ) < 2)]
      linarith
    have : (360 : ℕ) * -(1 / ((a : ℚ) + 1)) = -((360 : ℚ) / ((a : ℚ) + 1)) := by
      push_cast
      ring
    linarith
  have hq : (1 : ℚ) / 2 ≤ ((a : ℚ) / ((a : ℚ) + 1)) ^ 360 := hhalf.trans hbern
  rw [div_pow] at hq
  have hp : (0 : ℚ) < ((a : ℚ) + 1) ^ 360 := pow_pos h1 360
  have hq' : ((a : ℚ) + 1) ^ 360 ≤ 2 * (a : ℚ) ^ 360 := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hp] at hq
    linarith
  exact_mod_cast hq'

private lemma poly_log_lt_pow2 : ∀ n : ℕ, 32768 ≤ n → 2 ^ 10200 * (n + 1) ^ 360 < 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : (32768 + 1 : ℕ) < 2 ^ 16 := by norm_num
    have h2 : (32768 + 1 : ℕ) ^ 360 < (2 ^ 16) ^ 360 := Nat.pow_lt_pow_left h1 (by decide)
    have h3 : 2 ^ 10200 * (32768 + 1 : ℕ) ^ 360 < 2 ^ 10200 * (2 ^ 16) ^ 360 :=
      Nat.mul_lt_mul_of_pos_left h2 (Nat.pow_pos (by decide))
    have h4 : 2 ^ 10200 * (2 ^ 16 : ℕ) ^ 360 < 2 ^ 32768 := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by norm_num)
    exact lt_trans h3 h4
  | succ k hk ih =>
    have ha : 720 ≤ k + 1 := by omega
    have hstep : (k + 1 + 1) ^ 360 ≤ 2 * (k + 1) ^ 360 := pow_succ_le_two_mul_pow ha
    calc
      2 ^ 10200 * (k + 1 + 1) ^ 360
          ≤ 2 ^ 10200 * (2 * (k + 1) ^ 360) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (2 ^ 10200 * (k + 1) ^ 360) := by ring
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma poly_log_lt_self {v : ℕ} (hv : 2 ^ 32768 ≤ v) :
    2 ^ 10200 * (Nat.log 2 v + 1) ^ 360 < v := by
  have hvpos : 0 < v := lt_of_lt_of_le (Nat.pow_pos (by decide)) hv
  have hlog : 32768 ≤ Nat.log 2 v := Nat.le_log_of_pow_le (by decide) hv
  have hpow : 2 ^ Nat.log 2 v ≤ v := Nat.pow_log_le_self 2 hvpos.ne'
  exact lt_of_lt_of_le (poly_log_lt_pow2 (Nat.log 2 v) hlog) hpow

/-! ### Part 2: Exact rational identities for divided differences and Pade K -/

private def dd2 (f : ℚ → ℚ) (a b : ℚ) : ℚ := (f b - f a) / (b - a)
private def dd3 (f : ℚ → ℚ) (a b c : ℚ) : ℚ := (dd2 f b c - dd2 f a b) / (c - a)
private def dd4 (f : ℚ → ℚ) (a b c d : ℚ) : ℚ := (dd3 f b c d - dd3 f a b c) / (d - a)
private def dd5 (f : ℚ → ℚ) (a b c d e : ℚ) : ℚ := (dd4 f b c d e - dd4 f a b c d) / (e - a)

private lemma dd2_eq (f : ℚ → ℚ) {a b : ℚ} (hab : a - b ≠ 0) :
    dd2 f a b = f a / (a - b) + f b / (b - a) := by
  have hba : b - a ≠ 0 := fun h => hab (by linarith)
  dsimp [dd2]
  field_simp
  ring

private lemma dd3_eq (f : ℚ → ℚ) {a b c : ℚ}
    (hab : a - b ≠ 0) (hac : a - c ≠ 0) (hbc : b - c ≠ 0) :
    dd3 f a b c =
      f a / ((a - b) * (a - c)) +
      f b / ((b - a) * (b - c)) +
      f c / ((c - a) * (c - b)) := by
  have hba : b - a ≠ 0 := fun h => hab (by linarith)
  have hca : c - a ≠ 0 := fun h => hac (by linarith)
  have hcb : c - b ≠ 0 := fun h => hbc (by linarith)
  dsimp [dd3]
  rw [dd2_eq f hbc, dd2_eq f hab]
  have hb : (f b / (b - c) - f b / (b - a)) / (c - a) = f b / ((b - a) * (b - c)) := by
    field_simp; ring
  have ha : -(f a / (a - b)) / (c - a) = f a / ((a - b) * (a - c)) := by
    field_simp; ring
  have hc : (f c / (c - b)) / (c - a) = f c / ((c - a) * (c - b)) := by
    field_simp
  linear_combination hb + ha + hc

private lemma dd4_eq (f : ℚ → ℚ) {a b c d : ℚ}
    (hab : a - b ≠ 0) (hac : a - c ≠ 0) (had : a - d ≠ 0)
    (hbc : b - c ≠ 0) (hbd : b - d ≠ 0) (hcd : c - d ≠ 0) :
    dd4 f a b c d =
      f a / ((a - b) * (a - c) * (a - d)) +
      f b / ((b - a) * (b - c) * (b - d)) +
      f c / ((c - a) * (c - b) * (c - d)) +
      f d / ((d - a) * (d - b) * (d - c)) := by
  have hba : b - a ≠ 0 := fun h => hab (by linarith)
  have hca : c - a ≠ 0 := fun h => hac (by linarith)
  have hda : d - a ≠ 0 := fun h => had (by linarith)
  have hcb : c - b ≠ 0 := fun h => hbc (by linarith)
  have hdb : d - b ≠ 0 := fun h => hbd (by linarith)
  have hdc : d - c ≠ 0 := fun h => hcd (by linarith)
  dsimp [dd4]
  rw [dd3_eq f hbc hbd hcd, dd3_eq f hab hac hbc]
  have ha : -(f a / ((a - b) * (a - c))) / (d - a) = f a / ((a - b) * (a - c) * (a - d)) := by
    field_simp; ring
  have hb : (f b / ((b - c) * (b - d)) - f b / ((b - a) * (b - c))) / (d - a) =
      f b / ((b - a) * (b - c) * (b - d)) := by
    field_simp; ring
  have hc : (f c / ((c - b) * (c - d)) - f c / ((c - a) * (c - b))) / (d - a) =
      f c / ((c - a) * (c - b) * (c - d)) := by
    field_simp; ring
  have hd : (f d / ((d - b) * (d - c))) / (d - a) = f d / ((d - a) * (d - b) * (d - c)) := by
    field_simp
  linear_combination ha + hb + hc + hd

private lemma dd5_eq (f : ℚ → ℚ) {a b c d e : ℚ}
    (hab : a - b ≠ 0) (hac : a - c ≠ 0) (had : a - d ≠ 0) (hae : a - e ≠ 0)
    (hbc : b - c ≠ 0) (hbd : b - d ≠ 0) (hbe : b - e ≠ 0)
    (hcd : c - d ≠ 0) (hce : c - e ≠ 0) (hde : d - e ≠ 0) :
    dd5 f a b c d e =
      f a / ((a - b) * (a - c) * (a - d) * (a - e)) +
      f b / ((b - a) * (b - c) * (b - d) * (b - e)) +
      f c / ((c - a) * (c - b) * (c - d) * (c - e)) +
      f d / ((d - a) * (d - b) * (d - c) * (d - e)) +
      f e / ((e - a) * (e - b) * (e - c) * (e - d)) := by
  have hba : b - a ≠ 0 := fun h => hab (by linarith)
  have hca : c - a ≠ 0 := fun h => hac (by linarith)
  have hda : d - a ≠ 0 := fun h => had (by linarith)
  have hea : e - a ≠ 0 := fun h => hae (by linarith)
  have hcb : c - b ≠ 0 := fun h => hbc (by linarith)
  have hdb : d - b ≠ 0 := fun h => hbd (by linarith)
  have heb : e - b ≠ 0 := fun h => hbe (by linarith)
  have hdc : d - c ≠ 0 := fun h => hcd (by linarith)
  have hec : e - c ≠ 0 := fun h => hce (by linarith)
  have hed : e - d ≠ 0 := fun h => hde (by linarith)
  dsimp [dd5]
  rw [dd4_eq f hbc hbd hbe hcd hce hde, dd4_eq f hab hac had hbc hbd hcd]
  have ha : -(f a / ((a - b) * (a - c) * (a - d))) / (e - a) =
      f a / ((a - b) * (a - c) * (a - d) * (a - e)) := by field_simp; ring
  have hb : (f b / ((b - c) * (b - d) * (b - e)) - f b / ((b - a) * (b - c) * (b - d))) / (e - a) =
      f b / ((b - a) * (b - c) * (b - d) * (b - e)) := by field_simp; ring
  have hc : (f c / ((c - b) * (c - d) * (c - e)) - f c / ((c - a) * (c - b) * (c - d))) / (e - a) =
      f c / ((c - a) * (c - b) * (c - d) * (c - e)) := by field_simp; ring
  have hd : (f d / ((d - b) * (d - c) * (d - e)) - f d / ((d - a) * (d - b) * (d - c))) / (e - a) =
      f d / ((d - a) * (d - b) * (d - c) * (d - e)) := by field_simp; ring
  have he : (f e / ((e - b) * (e - c) * (e - d))) / (e - a) =
      f e / ((e - a) * (e - b) * (e - c) * (e - d)) := by field_simp
  linear_combination ha + hb + hc + hd + he

private lemma dd2_inv_sq {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : b - a ≠ 0) :
    dd2 (fun t => 1 / t ^ 2) a b = -((1 / a + 1 / b) / (a * b)) := by
  dsimp [dd2]; field_simp; ring

private lemma dd3_inv_sq {a b c : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : b - a ≠ 0) (hbc : c - b ≠ 0) (hac : c - a ≠ 0) :
    dd3 (fun t => 1 / t ^ 2) a b c = (1 / a + 1 / b + 1 / c) / (a * b * c) := by
  dsimp [dd3]
  rw [dd2_inv_sq hb hc hbc, dd2_inv_sq ha hb hab]
  field_simp; ring

private lemma dd4_inv_sq {a b c d : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : b - a ≠ 0) (hbc : c - b ≠ 0) (hcd : d - c ≠ 0)
    (hac : c - a ≠ 0) (hbd : d - b ≠ 0) (had : d - a ≠ 0) :
    dd4 (fun t => 1 / t ^ 2) a b c d = -((1 / a + 1 / b + 1 / c + 1 / d) / (a * b * c * d)) := by
  dsimp [dd4]
  rw [dd3_inv_sq hb hc hd hbc hcd hbd, dd3_inv_sq ha hb hc hab hbc hac]
  field_simp; ring

private lemma dd5_inv_sq {a b c d e : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hab : b - a ≠ 0) (hbc : c - b ≠ 0) (hcd : d - c ≠ 0) (hde : e - d ≠ 0)
    (hac : c - a ≠ 0) (hbd : d - b ≠ 0) (hce : e - c ≠ 0)
    (had : d - a ≠ 0) (hbe : e - b ≠ 0) (hae : e - a ≠ 0) :
    dd5 (fun t => 1 / t ^ 2) a b c d e =
      (1 / a + 1 / b + 1 / c + 1 / d + 1 / e) / (a * b * c * d * e) := by
  dsimp [dd5]
  rw [dd4_inv_sq hb hc hd he hbc hcd hde hbd hce hbe,
      dd4_inv_sq ha hb hc hd hab hbc hcd hac hbd had]
  field_simp; ring

private lemma divdiff4_inv_sq {m1 m2 m3 m4 m5 : ℚ}
    (hm1 : m1 ≠ 0) (hm2 : m2 ≠ 0) (hm3 : m3 ≠ 0) (hm4 : m4 ≠ 0) (hm5 : m5 ≠ 0)
    (h12 : m1 - m2 ≠ 0) (h13 : m1 - m3 ≠ 0) (h14 : m1 - m4 ≠ 0) (h15 : m1 - m5 ≠ 0)
    (h23 : m2 - m3 ≠ 0) (h24 : m2 - m4 ≠ 0) (h25 : m2 - m5 ≠ 0)
    (h34 : m3 - m4 ≠ 0) (h35 : m3 - m5 ≠ 0) (h45 : m4 - m5 ≠ 0) :
    1 / (m1 ^ 2 * (m1 - m2) * (m1 - m3) * (m1 - m4) * (m1 - m5)) +
    1 / (m2 ^ 2 * (m2 - m1) * (m2 - m3) * (m2 - m4) * (m2 - m5)) +
    1 / (m3 ^ 2 * (m3 - m1) * (m3 - m2) * (m3 - m4) * (m3 - m5)) +
    1 / (m4 ^ 2 * (m4 - m1) * (m4 - m2) * (m4 - m3) * (m4 - m5)) +
    1 / (m5 ^ 2 * (m5 - m1) * (m5 - m2) * (m5 - m3) * (m5 - m4)) =
    (1 / m1 + 1 / m2 + 1 / m3 + 1 / m4 + 1 / m5) / (m1 * m2 * m3 * m4 * m5) := by
  have h1 := dd5_eq (fun t => 1 / t ^ 2) h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  have h2 := dd5_inv_sq hm1 hm2 hm3 hm4 hm5
    (fun h => h12 (by linarith)) (fun h => h23 (by linarith)) (fun h => h34 (by linarith))
    (fun h => h45 (by linarith)) (fun h => h13 (by linarith)) (fun h => h24 (by linarith))
    (fun h => h35 (by linarith)) (fun h => h14 (by linarith)) (fun h => h25 (by linarith))
    (fun h => h15 (by linarith))
  have h3 := h1.symm.trans h2
  simp only [div_div, mul_assoc] at h3 ⊢
  exact h3

private lemma divdiff2_inv_sq {u1 u2 u3 : ℚ}
    (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) (hu3 : u3 ≠ 0) :
    (u3 - u2) / u1 ^ 2 - (u3 - u1) / u2 ^ 2 + (u2 - u1) / u3 ^ 2 =
    (u2 - u1) * (u3 - u2) * (u3 - u1) * (1 / u1 + 1 / u2 + 1 / u3) / (u1 * u2 * u3) := by
  field_simp
  ring

private lemma padeK_inv_sq {x d : ℚ} (hx : x ≠ 0) (hxd : x + d ≠ 0) :
    (2 * x + 3 * d) / (x + d) ^ 2 - (2 * x - d) / x ^ 2 =
    d ^ 3 / (x ^ 2 * (x + d) ^ 2) := by
  field_simp
  ring

/-! ### Part 3: Witness helper and Regime 1 (4th divided difference) -/

private def HasMult (v H m : ℕ) : Prop :=
  ∃ q : ℕ, v < m ^ 2 * q ∧ m ^ 2 * q ≤ v + H

private lemma hasMult_of_witness {v H p : ℕ}
    (h : ∃ u ∈ Ioc v (v + H), p ^ 2 ∣ u) : HasMult v H p := by
  obtain ⟨u, hu, q, hq⟩ := h
  rw [mem_Ioc] at hu
  exact ⟨q, by rw [← hq]; exact hu.1, by rw [← hq]; exact hu.2⟩

private lemma rem_bounds {v H m q : ℕ} (hl : v < m ^ 2 * q) (hu : m ^ 2 * q ≤ v + H) :
    0 < (m : ℚ) ^ 2 * (q : ℚ) - (v : ℚ) ∧ (m : ℚ) ^ 2 * (q : ℚ) - (v : ℚ) ≤ (H : ℚ) := by
  have hl' : (v : ℚ) < (m : ℚ) ^ 2 * (q : ℚ) := by exact_mod_cast hl
  have hu' : (m : ℚ) ^ 2 * (q : ℚ) ≤ (v : ℚ) + (H : ℚ) := by exact_mod_cast hu
  constructor <;> linarith

private lemma no_five_D4_split {m1 m2 m3 m4 m5 L q1 q2 q3 q4 q5 : ℕ}
    (hm12 : m1 < m2) (hm23 : m2 < m3) (hm34 : m3 < m4) (hm45 : m4 < m5)
    (hspan : m5 - m1 ≤ L) :
    let x1 : ℚ := (m1 : ℚ)
    let x2 : ℚ := (m2 : ℚ)
    let x3 : ℚ := (m3 : ℚ)
    let x4 : ℚ := (m4 : ℚ)
    let x5 : ℚ := (m5 : ℚ)
    let c1 : ℤ := ((m3 - m2) * (m4 - m2) * (m5 - m2) * (m4 - m3) * (m5 - m3) * (m5 - m4) : ℕ)
    let c2 : ℤ := ((m3 - m1) * (m4 - m1) * (m5 - m1) * (m4 - m3) * (m5 - m3) * (m5 - m4) : ℕ)
    let c3 : ℤ := ((m2 - m1) * (m4 - m1) * (m5 - m1) * (m4 - m2) * (m5 - m2) * (m5 - m4) : ℕ)
    let c4 : ℤ := ((m2 - m1) * (m3 - m1) * (m5 - m1) * (m3 - m2) * (m5 - m2) * (m5 - m3) : ℕ)
    let c5 : ℤ := ((m2 - m1) * (m3 - m1) * (m4 - m1) * (m3 - m2) * (m4 - m2) * (m4 - m3) : ℕ)
    let D4 : ℤ := q1 * c1 - q2 * c2 + q3 * c3 - q4 * c4 + q5 * c5
    let V : ℚ := (x2 - x1) * (x3 - x1) * (x4 - x1) * (x5 - x1) *
                 (x3 - x2) * (x4 - x2) * (x5 - x2) *
                 (x4 - x3) * (x5 - x3) * (x5 - x4)
    0 < V ∧ V ≤ (L : ℚ) ^ 10 ∧
    (D4 : ℚ) / V =
      (q1 : ℚ) / ((x1 - x2) * (x1 - x3) * (x1 - x4) * (x1 - x5)) +
      (q2 : ℚ) / ((x2 - x1) * (x2 - x3) * (x2 - x4) * (x2 - x5)) +
      (q3 : ℚ) / ((x3 - x1) * (x3 - x2) * (x3 - x4) * (x3 - x5)) +
      (q4 : ℚ) / ((x4 - x1) * (x4 - x2) * (x4 - x3) * (x4 - x5)) +
      (q5 : ℚ) / ((x5 - x1) * (x5 - x2) * (x5 - x3) * (x5 - x4)) := by
  intro x1 x2 x3 x4 x5 c1 c2 c3 c4 c5 D4 V
  have hx12 : x1 < x2 := by dsimp [x1, x2]; exact_mod_cast hm12
  have hx23 : x2 < x3 := by dsimp [x2, x3]; exact_mod_cast hm23
  have hx34 : x3 < x4 := by dsimp [x3, x4]; exact_mod_cast hm34
  have hx45 : x4 < x5 := by dsimp [x4, x5]; exact_mod_cast hm45
  have p1 : 0 < x2 - x1 := sub_pos.mpr hx12
  have p2 : 0 < x3 - x1 := sub_pos.mpr (hx12.trans hx23)
  have p3 : 0 < x4 - x1 := sub_pos.mpr ((hx12.trans hx23).trans hx34)
  have p4 : 0 < x5 - x1 := sub_pos.mpr (((hx12.trans hx23).trans hx34).trans hx45)
  have p5 : 0 < x3 - x2 := sub_pos.mpr hx23
  have p6 : 0 < x4 - x2 := sub_pos.mpr (hx23.trans hx34)
  have p7 : 0 < x5 - x2 := sub_pos.mpr ((hx23.trans hx34).trans hx45)
  have p8 : 0 < x4 - x3 := sub_pos.mpr hx34
  have p9 : 0 < x5 - x3 := sub_pos.mpr (hx34.trans hx45)
  have p10 : 0 < x5 - x4 := sub_pos.mpr hx45
  have hp2 : 0 < (x2 - x1) * (x3 - x1) := mul_pos p1 p2
  have hp3 : 0 < (x2 - x1) * (x3 - x1) * (x4 - x1) := mul_pos hp2 p3
  have hp4 : 0 < (x2 - x1) * (x3 - x1) * (x4 - x1) * (x5 - x1) := mul_pos hp3 p4
  have hp5 : 0 < (x2 - x1) * (x3 - x1) * (x4 - x1) * (x5 - x1) * (x3 - x2) := mul_pos hp4 p5
  have hp6 : 0 < (x2 - x1) * (x3 - x1) * (x4 - x1) * (x5 - x1) * (x3 - x2) * (x4 - x2) := mul_pos hp5 p6
  have hp7 : 0 < (x2 - x1) * (x3 - x1) * (x4 - x1) * (x5 - x1) * (x3 - x2) * (x4 - x2) * (x5 - x2) := mul_pos hp6 p7
  have hp8 : 0 < (x2 - x1) * (x3 - x1) * (x4 - x1) * (x5 - x1) * (x3 - x2) * (x4 - x2) * (x5 - x2) * (x4 - x3) := mul_pos hp7 p8
  have hp9 : 0 < (x2 - x1) * (x3 - x1) * (x4 - x1) * (x5 - x1) * (x3 - x2) * (x4 - x2) * (x5 - x2) * (x4 - x3) * (x5 - x3) := mul_pos hp8 p9
  have hVpos : 0 < V := mul_pos hp9 p10
  have hVle : V ≤ (L : ℚ) ^ 10 := by
    have hs : x5 - x1 ≤ (L : ℚ) := by
      have : m5 ≤ m1 + L := by omega
      have hq : (m5 : ℚ) ≤ (m1 : ℚ) + (L : ℚ) := by exact_mod_cast this
      dsimp [x1, x5]; linarith only [hq]
    have d1 : x2 - x1 ≤ L := by linarith only [hs, p7]
    have d2 : x3 - x1 ≤ L := by linarith only [hs, p9]
    have d3 : x4 - x1 ≤ L := by linarith only [hs, p10]
    have d4 : x5 - x1 ≤ L := hs
    have d5 : x3 - x2 ≤ L := by linarith only [hs, p1, p9]
    have d6 : x4 - x2 ≤ L := by linarith only [hs, p1, p10]
    have d7 : x5 - x2 ≤ L := by linarith only [hs, p1]
    have d8 : x4 - x3 ≤ L := by linarith only [hs, p2, p10]
    have d9 : x5 - x3 ≤ L := by linarith only [hs, p2]
    have d10 : x5 - x4 ≤ L := by linarith only [hs, p3]
    have hmul : ∀ {a b c d : ℚ}, 0 ≤ a → a ≤ b → 0 ≤ c → c ≤ d → a * c ≤ b * d :=
      fun ha hab hc hcd => mul_le_mul hab hcd hc (ha.trans hab)
    have hL2 := hmul p1.le d1 p2.le d2
    have hL3 := hmul hp2.le hL2 p3.le d3
    have hL4 := hmul hp3.le hL3 p4.le d4
    have hL5 := hmul hp4.le hL4 p5.le d5
    have hL6 := hmul hp5.le hL5 p6.le d6
    have hL7 := hmul hp6.le hL6 p7.le d7
    have hL8 := hmul hp7.le hL7 p8.le d8
    have hL9 := hmul hp8.le hL8 p9.le d9
    have hL10 : V ≤ (L : ℚ) * L * L * L * L * L * L * L * L * L := hmul hp9.le hL9 p10.le d10
    have hpow : (L : ℚ) ^ 10 = L * L * L * L * L * L * L * L * L * L := by ring
    linarith only [hL10, hpow]
  refine ⟨hVpos, hVle, ?_⟩
  have hc1 : (c1 : ℚ) = (x3 - x2) * (x4 - x2) * (x5 - x2) * (x4 - x3) * (x5 - x3) * (x5 - x4) := by
    dsimp [c1, x1, x2, x3, x4, x5]; push_cast
    rw [Nat.cast_sub hm23.le, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub hm34.le, Nat.cast_sub (by omega), Nat.cast_sub hm45.le]
  have hc2 : (c2 : ℚ) = (x3 - x1) * (x4 - x1) * (x5 - x1) * (x4 - x3) * (x5 - x3) * (x5 - x4) := by
    dsimp [c2, x1, x2, x3, x4, x5]; push_cast
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub hm34.le, Nat.cast_sub (by omega), Nat.cast_sub hm45.le]
  have hc3 : (c3 : ℚ) = (x2 - x1) * (x4 - x1) * (x5 - x1) * (x4 - x2) * (x5 - x2) * (x5 - x4) := by
    dsimp [c3, x1, x2, x3, x4, x5]; push_cast
    rw [Nat.cast_sub hm12.le, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hm45.le]
  have hc4 : (c4 : ℚ) = (x2 - x1) * (x3 - x1) * (x5 - x1) * (x3 - x2) * (x5 - x2) * (x5 - x3) := by
    dsimp [c4, x1, x2, x3, x4, x5]; push_cast
    rw [Nat.cast_sub hm12.le, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub hm23.le, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hc5 : (c5 : ℚ) = (x2 - x1) * (x3 - x1) * (x4 - x1) * (x3 - x2) * (x4 - x2) * (x4 - x3) := by
    dsimp [c5, x1, x2, x3, x4, x5]; push_cast
    rw [Nat.cast_sub hm12.le, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub hm23.le, Nat.cast_sub (by omega), Nat.cast_sub hm34.le]
  have hD4q : (D4 : ℚ) = (q1 : ℚ) * c1 - (q2 : ℚ) * c2 + (q3 : ℚ) * c3 - (q4 : ℚ) * c4 + (q5 : ℚ) * c5 := by
    dsimp [D4]; push_cast; ring
  have n12 : x1 - x2 ≠ 0 := by linarith only [p1]
  have n13 : x1 - x3 ≠ 0 := by linarith only [p2]
  have n14 : x1 - x4 ≠ 0 := by linarith only [p3]
  have n15 : x1 - x5 ≠ 0 := by linarith only [p4]
  have n21 : x2 - x1 ≠ 0 := p1.ne'
  have n23 : x2 - x3 ≠ 0 := by linarith only [p5]
  have n24 : x2 - x4 ≠ 0 := by linarith only [p6]
  have n25 : x2 - x5 ≠ 0 := by linarith only [p7]
  have n31 : x3 - x1 ≠ 0 := p2.ne'
  have n32 : x3 - x2 ≠ 0 := p5.ne'
  have n34 : x3 - x4 ≠ 0 := by linarith only [p8]
  have n35 : x3 - x5 ≠ 0 := by linarith only [p9]
  have n41 : x4 - x1 ≠ 0 := p3.ne'
  have n42 : x4 - x2 ≠ 0 := p6.ne'
  have n43 : x4 - x3 ≠ 0 := p8.ne'
  have n45 : x4 - x5 ≠ 0 := by linarith only [p10]
  have n51 : x5 - x1 ≠ 0 := p4.ne'
  have n52 : x5 - x2 ≠ 0 := p7.ne'
  have n53 : x5 - x3 ≠ 0 := p9.ne'
  have n54 : x5 - x4 ≠ 0 := p10.ne'
  have t1 : (q1 : ℚ) * (c1 : ℚ) / V = (q1 : ℚ) / ((x1 - x2) * (x1 - x3) * (x1 - x4) * (x1 - x5)) := by
    rw [hc1]; dsimp [V]; field_simp; ring
  have t2 : -((q2 : ℚ) * (c2 : ℚ)) / V = (q2 : ℚ) / ((x2 - x1) * (x2 - x3) * (x2 - x4) * (x2 - x5)) := by
    rw [hc2]; dsimp [V]; field_simp; ring
  have t3 : (q3 : ℚ) * (c3 : ℚ) / V = (q3 : ℚ) / ((x3 - x1) * (x3 - x2) * (x3 - x4) * (x3 - x5)) := by
    rw [hc3]; dsimp [V]; field_simp; ring
  have t4 : -((q4 : ℚ) * (c4 : ℚ)) / V = (q4 : ℚ) / ((x4 - x1) * (x4 - x2) * (x4 - x3) * (x4 - x5)) := by
    rw [hc4]; dsimp [V]; field_simp; ring
  have t5 : (q5 : ℚ) * (c5 : ℚ) / V = (q5 : ℚ) / ((x5 - x1) * (x5 - x2) * (x5 - x3) * (x5 - x4)) := by
    rw [hc5]; dsimp [V]; field_simp
  rw [hD4q]
  linear_combination t1 + t2 + t3 + t4 + t5

private lemma no_five_term_bound {P Δ₀ H : ℚ} (r x a b c d : ℚ)
    (hPq : 0 < P) (hΔp : 0 < Δ₀) (hr0 : 0 ≤ r) (hrH : r ≤ H) (hx : P ≤ x)
    (ha : Δ₀ ≤ |a|) (hb : Δ₀ ≤ |b|) (hc : Δ₀ ≤ |c|) (hd : Δ₀ ≤ |d|) :
    |r / (x ^ 2 * a * b * c * d)| ≤ H / (P ^ 2 * Δ₀ ^ 4) := by
  have hx0 : 0 ≤ x := hPq.le.trans hx
  rw [abs_div, abs_of_nonneg hr0, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hx0]
  have hsq : P ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hPq.le hx 2
  have h1 : P ^ 2 * Δ₀ ≤ x ^ 2 * |a| := mul_le_mul hsq ha hΔp.le (sq_nonneg x)
  have h2 : P ^ 2 * Δ₀ * Δ₀ ≤ x ^ 2 * |a| * |b| :=
    mul_le_mul h1 hb hΔp.le (mul_nonneg (sq_nonneg x) (abs_nonneg a))
  have h3 : P ^ 2 * Δ₀ * Δ₀ * Δ₀ ≤ x ^ 2 * |a| * |b| * |c| :=
    mul_le_mul h2 hc hΔp.le (mul_nonneg (mul_nonneg (sq_nonneg x) (abs_nonneg a)) (abs_nonneg b))
  have h4 : P ^ 2 * Δ₀ * Δ₀ * Δ₀ * Δ₀ ≤ x ^ 2 * |a| * |b| * |c| * |d| :=
    mul_le_mul h3 hd hΔp.le (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg x) (abs_nonneg a)) (abs_nonneg b)) (abs_nonneg c))
  have hden : P ^ 2 * Δ₀ ^ 4 ≤ x ^ 2 * |a| * |b| * |c| * |d| := by
    have heq : P ^ 2 * Δ₀ ^ 4 = P ^ 2 * Δ₀ * Δ₀ * Δ₀ * Δ₀ := by ring
    linarith only [h4, heq]
  have hden_pos : 0 < P ^ 2 * Δ₀ ^ 4 := mul_pos (pow_pos hPq 2) (pow_pos hΔp 4)
  have hden2_pos : 0 ≤ x ^ 2 * |a| * |b| * |c| * |d| := hden_pos.le.trans hden
  calc
    r / (x ^ 2 * |a| * |b| * |c| * |d|)
        ≤ H / (x ^ 2 * |a| * |b| * |c| * |d|) := div_le_div_of_nonneg_right hrH hden2_pos
    _ ≤ H / (P ^ 2 * Δ₀ ^ 4) := div_le_div_of_nonneg_left (hr0.trans hrH) hden_pos hden

private lemma no_five_M0_bounds {P v x1 x2 x3 x4 x5 : ℚ}
    (hPq : 0 < P) (hvpos : 0 < v)
    (hx1p : P ≤ x1) (hx12 : x1 < x2) (hx23 : x2 < x3) (hx34 : x3 < x4) (hx45 : x4 < x5)
    (hx5u : x5 < 2 * P) :
    5 * v / (64 * P ^ 6) < v * ((1 / x1 + 1 / x2 + 1 / x3 + 1 / x4 + 1 / x5) / (x1 * x2 * x3 * x4 * x5)) ∧
    v * ((1 / x1 + 1 / x2 + 1 / x3 + 1 / x4 + 1 / x5) / (x1 * x2 * x3 * x4 * x5)) ≤ 5 * v / P ^ 6 := by
  have hx1p' : 0 < x1 := lt_of_lt_of_le hPq hx1p
  have hx2p' : 0 < x2 := hx1p'.trans hx12
  have hx3p' : 0 < x3 := hx2p'.trans hx23
  have hx4p' : 0 < x4 := hx3p'.trans hx34
  have hx5p' : 0 < x5 := hx4p'.trans hx45
  have l2 : P ≤ x2 := hx1p.trans hx12.le
  have l3 : P ≤ x3 := l2.trans hx23.le
  have l4 : P ≤ x4 := l3.trans hx34.le
  have l5 : P ≤ x5 := l4.trans hx45.le
  have u4 : x4 < 2 * P := hx45.trans hx5u
  have u3 : x3 < 2 * P := hx34.trans u4
  have u2 : x2 < 2 * P := hx23.trans u3
  have u1 : x1 < 2 * P := hx12.trans u2
  constructor
  · have hsum : 5 / (2 * P) < 1 / x1 + 1 / x2 + 1 / x3 + 1 / x4 + 1 / x5 := by
      have a1 : 1 / (2 * P) < 1 / x1 := one_div_lt_one_div_of_lt hx1p' u1
      have a2 : 1 / (2 * P) < 1 / x2 := one_div_lt_one_div_of_lt hx2p' u2
      have a3 : 1 / (2 * P) < 1 / x3 := one_div_lt_one_div_of_lt hx3p' u3
      have a4 : 1 / (2 * P) < 1 / x4 := one_div_lt_one_div_of_lt hx4p' u4
      have a5 : 1 / (2 * P) < 1 / x5 := one_div_lt_one_div_of_lt hx5p' hx5u
      have h5 : 5 / (2 * P) = 1 / (2 * P) + 1 / (2 * P) + 1 / (2 * P) + 1 / (2 * P) + 1 / (2 * P) := by ring
      linarith only [a1, a2, a3, a4, a5, h5]
    have hprod : x1 * x2 * x3 * x4 * x5 < (2 * P) ^ 5 := by
      have p2 : x1 * x2 < (2 * P) * (2 * P) := mul_lt_mul'' u1 u2 hx1p'.le hx2p'.le
      have p3 : x1 * x2 * x3 < (2 * P) * (2 * P) * (2 * P) :=
        mul_lt_mul'' p2 u3 (mul_nonneg hx1p'.le hx2p'.le) hx3p'.le
      have p4 : x1 * x2 * x3 * x4 < (2 * P) * (2 * P) * (2 * P) * (2 * P) :=
        mul_lt_mul'' p3 u4 (mul_nonneg (mul_nonneg hx1p'.le hx2p'.le) hx3p'.le) hx4p'.le
      have p5 : x1 * x2 * x3 * x4 * x5 < (2 * P) * (2 * P) * (2 * P) * (2 * P) * (2 * P) :=
        mul_lt_mul'' p4 hx5u (mul_nonneg (mul_nonneg (mul_nonneg hx1p'.le hx2p'.le) hx3p'.le) hx4p'.le) hx5p'.le
      have hpow : (2 * P) ^ 5 = (2 * P) * (2 * P) * (2 * P) * (2 * P) * (2 * P) := by ring
      linarith only [p5, hpow]
    have hprod_pos : 0 < x1 * x2 * x3 * x4 * x5 :=
      mul_pos (mul_pos (mul_pos (mul_pos hx1p' hx2p') hx3p') hx4p') hx5p'
    have h2P5 : 0 < (2 * P) ^ 5 := pow_pos (by linarith only [hPq]) 5
    have hsum_pos : 0 < 1 / x1 + 1 / x2 + 1 / x3 + 1 / x4 + 1 / x5 :=
      lt_trans (div_pos (by norm_num) (by linarith only [hPq])) hsum
    have hdiv : 5 / (2 * P) / (2 * P) ^ 5 <
        (1 / x1 + 1 / x2 + 1 / x3 + 1 / x4 + 1 / x5) / (x1 * x2 * x3 * x4 * x5) :=
      lt_trans (div_lt_div_of_pos_right hsum h2P5) (div_lt_div_of_pos_left hsum_pos hprod_pos hprod)
    have hrew : v * (5 / (2 * P) / (2 * P) ^ 5) = 5 * v / (64 * P ^ 6) := by field_simp; ring
    rw [← hrew]
    exact mul_lt_mul_of_pos_left hdiv hvpos
  · have hsum : 1 / x1 + 1 / x2 + 1 / x3 + 1 / x4 + 1 / x5 ≤ 5 / P := by
      have a1 : 1 / x1 ≤ 1 / P := one_div_le_one_div_of_le hPq hx1p
      have a2 : 1 / x2 ≤ 1 / P := one_div_le_one_div_of_le hPq l2
      have a3 : 1 / x3 ≤ 1 / P := one_div_le_one_div_of_le hPq l3
      have a4 : 1 / x4 ≤ 1 / P := one_div_le_one_div_of_le hPq l4
      have a5 : 1 / x5 ≤ 1 / P := one_div_le_one_div_of_le hPq l5
      have h5 : 5 / P = 1 / P + 1 / P + 1 / P + 1 / P + 1 / P := by ring
      linarith only [a1, a2, a3, a4, a5, h5]
    have hprod : P ^ 5 ≤ x1 * x2 * x3 * x4 * x5 := by
      have q2 : P * P ≤ x1 * x2 := mul_le_mul hx1p l2 hPq.le hx1p'.le
      have q3 : P * P * P ≤ x1 * x2 * x3 := mul_le_mul q2 l3 hPq.le (mul_nonneg hx1p'.le hx2p'.le)
      have q4 : P * P * P * P ≤ x1 * x2 * x3 * x4 :=
        mul_le_mul q3 l4 hPq.le (mul_nonneg (mul_nonneg hx1p'.le hx2p'.le) hx3p'.le)
      have q5 : P * P * P * P * P ≤ x1 * x2 * x3 * x4 * x5 :=
        mul_le_mul q4 l5 hPq.le (mul_nonneg (mul_nonneg (mul_nonneg hx1p'.le hx2p'.le) hx3p'.le) hx4p'.le)
      have hpow : P ^ 5 = P * P * P * P * P := by ring
      linarith only [q5, hpow]
    have hP5 : 0 < P ^ 5 := pow_pos hPq 5
    have hsum_nn : 0 ≤ 1 / x1 + 1 / x2 + 1 / x3 + 1 / x4 + 1 / x5 := by positivity
    have hdiv : (1 / x1 + 1 / x2 + 1 / x3 + 1 / x4 + 1 / x5) / (x1 * x2 * x3 * x4 * x5) ≤
        5 / P / P ^ 5 :=
      le_trans (div_le_div_of_nonneg_left hsum_nn hP5 hprod) (div_le_div_of_nonneg_right hsum hP5.le)
    have hrew : v * (5 / P / P ^ 5) = 5 * v / P ^ 6 := by field_simp
    rw [← hrew]
    exact mul_le_mul_of_nonneg_left hdiv hvpos.le

private lemma no_five_well_spaced {v H P L Δ₀ : ℕ}
    (hP : 0 < P) (hΔ : 1 ≤ Δ₀)
    (hErr : 128 * H * P ^ 4 < v * Δ₀ ^ 4)
    (hLen : 15 * v * L ^ 10 ≤ 2 * P ^ 6)
    {m1 m2 m3 m4 m5 : ℕ}
    (hlo : P ≤ m1) (hhi : m5 < 2 * P)
    (hg1 : Δ₀ ≤ m2 - m1) (hg2 : Δ₀ ≤ m3 - m2) (hg3 : Δ₀ ≤ m4 - m3) (hg4 : Δ₀ ≤ m5 - m4)
    (hspan : m5 - m1 ≤ L)
    (hw1 : HasMult v H m1) (hw2 : HasMult v H m2) (hw3 : HasMult v H m3)
    (hw4 : HasMult v H m4) (hw5 : HasMult v H m5) : False := by
  have hm12 : m1 < m2 := by omega
  have hm23 : m2 < m3 := by omega
  have hm34 : m3 < m4 := by omega
  have hm45 : m4 < m5 := by omega
  obtain ⟨q1, hq1l, hq1u⟩ := hw1
  obtain ⟨q2, hq2l, hq2u⟩ := hw2
  obtain ⟨q3, hq3l, hq3u⟩ := hw3
  obtain ⟨q4, hq4l, hq4u⟩ := hw4
  obtain ⟨q5, hq5l, hq5u⟩ := hw5
  set x1 : ℚ := (m1 : ℚ)
  set x2 : ℚ := (m2 : ℚ)
  set x3 : ℚ := (m3 : ℚ)
  set x4 : ℚ := (m4 : ℚ)
  set x5 : ℚ := (m5 : ℚ)
  set r1 : ℚ := x1 ^ 2 * (q1 : ℚ) - (v : ℚ)
  set r2 : ℚ := x2 ^ 2 * (q2 : ℚ) - (v : ℚ)
  set r3 : ℚ := x3 ^ 2 * (q3 : ℚ) - (v : ℚ)
  set r4 : ℚ := x4 ^ 2 * (q4 : ℚ) - (v : ℚ)
  set r5 : ℚ := x5 ^ 2 * (q5 : ℚ) - (v : ℚ)
  obtain ⟨hr1l, hr1u⟩ := rem_bounds hq1l hq1u
  obtain ⟨hr2l, hr2u⟩ := rem_bounds hq2l hq2u
  obtain ⟨hr3l, hr3u⟩ := rem_bounds hq3l hq3u
  obtain ⟨hr4l, hr4u⟩ := rem_bounds hq4l hq4u
  obtain ⟨hr5l, hr5u⟩ := rem_bounds hq5l hq5u
  have hPq : (0 : ℚ) < P := by exact_mod_cast hP
  have hx1p : (P : ℚ) ≤ x1 := by dsimp [x1]; exact_mod_cast hlo
  have hx12 : x1 < x2 := by dsimp [x1, x2]; exact_mod_cast hm12
  have hx23 : x2 < x3 := by dsimp [x2, x3]; exact_mod_cast hm23
  have hx34 : x3 < x4 := by dsimp [x3, x4]; exact_mod_cast hm34
  have hx45 : x4 < x5 := by dsimp [x4, x5]; exact_mod_cast hm45
  have hx5u : x5 < 2 * (P : ℚ) := by dsimp [x5]; exact_mod_cast hhi
  have hx1ne : x1 ≠ 0 := by linarith only [hPq, hx1p]
  have hx2ne : x2 ≠ 0 := by linarith only [hPq, hx1p, hx12]
  have hx3ne : x3 ≠ 0 := by linarith only [hPq, hx1p, hx12, hx23]
  have hx4ne : x4 ≠ 0 := by linarith only [hPq, hx1p, hx12, hx23, hx34]
  have hx5ne : x5 ≠ 0 := by linarith only [hPq, hx1p, hx12, hx23, hx34, hx45]
  let c1 : ℤ := ((m3 - m2) * (m4 - m2) * (m5 - m2) * (m4 - m3) * (m5 - m3) * (m5 - m4) : ℕ)
  let c2 : ℤ := ((m3 - m1) * (m4 - m1) * (m5 - m1) * (m4 - m3) * (m5 - m3) * (m5 - m4) : ℕ)
  let c3 : ℤ := ((m2 - m1) * (m4 - m1) * (m5 - m1) * (m4 - m2) * (m5 - m2) * (m5 - m4) : ℕ)
  let c4 : ℤ := ((m2 - m1) * (m3 - m1) * (m5 - m1) * (m3 - m2) * (m5 - m2) * (m5 - m3) : ℕ)
  let c5 : ℤ := ((m2 - m1) * (m3 - m1) * (m4 - m1) * (m3 - m2) * (m4 - m2) * (m4 - m3) : ℕ)
  let D4 : ℤ := q1 * c1 - q2 * c2 + q3 * c3 - q4 * c4 + q5 * c5
  let V : ℚ := (x2 - x1) * (x3 - x1) * (x4 - x1) * (x5 - x1) *
               (x3 - x2) * (x4 - x2) * (x5 - x2) *
               (x4 - x3) * (x5 - x3) * (x5 - x4)
  obtain ⟨hVpos, hVle, hD4_eq⟩ :=
    no_five_D4_split (q1 := q1) (q2 := q2) (q3 := q3) (q4 := q4) (q5 := q5)
      hm12 hm23 hm34 hm45 hspan
  have hq1e : (q1 : ℚ) = ((v : ℚ) + r1) / x1 ^ 2 := by dsimp [r1]; field_simp; ring
  have hq2e : (q2 : ℚ) = ((v : ℚ) + r2) / x2 ^ 2 := by dsimp [r2]; field_simp; ring
  have hq3e : (q3 : ℚ) = ((v : ℚ) + r3) / x3 ^ 2 := by dsimp [r3]; field_simp; ring
  have hq4e : (q4 : ℚ) = ((v : ℚ) + r4) / x4 ^ 2 := by dsimp [r4]; field_simp; ring
  have hq5e : (q5 : ℚ) = ((v : ℚ) + r5) / x5 ^ 2 := by dsimp [r5]; field_simp; ring
  set M0 : ℚ := (v : ℚ) * ((1 / x1 + 1 / x2 + 1 / x3 + 1 / x4 + 1 / x5) / (x1 * x2 * x3 * x4 * x5))
  set E0 : ℚ :=
    r1 / (x1 ^ 2 * (x1 - x2) * (x1 - x3) * (x1 - x4) * (x1 - x5)) +
    r2 / (x2 ^ 2 * (x2 - x1) * (x2 - x3) * (x2 - x4) * (x2 - x5)) +
    r3 / (x3 ^ 2 * (x3 - x1) * (x3 - x2) * (x3 - x4) * (x3 - x5)) +
    r4 / (x4 ^ 2 * (x4 - x1) * (x4 - x2) * (x4 - x3) * (x4 - x5)) +
    r5 / (x5 ^ 2 * (x5 - x1) * (x5 - x2) * (x5 - x3) * (x5 - x4))
  have hsplit : (D4 : ℚ) / V = M0 + E0 := by
    rw [hD4_eq, hq1e, hq2e, hq3e, hq4e, hq5e]
    have hsp : ∀ (a b c d1 d2 d3 d4 : ℚ),
        ((a + b) / c) / (d1 * d2 * d3 * d4) =
          a * (1 / (c * d1 * d2 * d3 * d4)) + b / (c * d1 * d2 * d3 * d4) := by
      intro a b c d1 d2 d3 d4
      rw [add_div, add_div, div_div, div_div, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      ring
    rw [hsp, hsp, hsp, hsp, hsp]
    have hid := divdiff4_inv_sq hx1ne hx2ne hx3ne hx4ne hx5ne
      (by linarith only [hx12]) (by linarith only [hx12, hx23])
      (by linarith only [hx12, hx23, hx34]) (by linarith only [hx12, hx23, hx34, hx45])
      (by linarith only [hx23]) (by linarith only [hx23, hx34]) (by linarith only [hx23, hx34, hx45])
      (by linarith only [hx34]) (by linarith only [hx34, hx45]) (by linarith only [hx45])
    dsimp [M0, E0]
    rw [← hid]
    ring
  have hvpos : (0 : ℚ) < v := by
    have : 0 < v * Δ₀ ^ 4 := lt_of_le_of_lt (Nat.zero_le _) hErr
    exact_mod_cast Nat.pos_of_mul_pos_right this
  obtain ⟨hM0_lo, hM0_hi⟩ := no_five_M0_bounds hPq hvpos hx1p hx12 hx23 hx34 hx45 hx5u
  change 5 * (v : ℚ) / (64 * (P : ℚ) ^ 6) < M0 at hM0_lo
  change M0 ≤ 5 * (v : ℚ) / (P : ℚ) ^ 6 at hM0_hi
  have hΔp : (0 : ℚ) < Δ₀ := by exact_mod_cast (show 0 < Δ₀ by omega)
  have hg1q : (Δ₀ : ℚ) ≤ x2 - x1 := by
    have : m1 + Δ₀ ≤ m2 := by omega
    have hq : (m1 : ℚ) + (Δ₀ : ℚ) ≤ (m2 : ℚ) := by exact_mod_cast this
    dsimp [x1, x2]; linarith only [hq]
  have hg2q : (Δ₀ : ℚ) ≤ x3 - x2 := by
    have : m2 + Δ₀ ≤ m3 := by omega
    have hq : (m2 : ℚ) + (Δ₀ : ℚ) ≤ (m3 : ℚ) := by exact_mod_cast this
    dsimp [x2, x3]; linarith only [hq]
  have hg3q : (Δ₀ : ℚ) ≤ x4 - x3 := by
    have : m3 + Δ₀ ≤ m4 := by omega
    have hq : (m3 : ℚ) + (Δ₀ : ℚ) ≤ (m4 : ℚ) := by exact_mod_cast this
    dsimp [x3, x4]; linarith only [hq]
  have hg4q : (Δ₀ : ℚ) ≤ x5 - x4 := by
    have : m4 + Δ₀ ≤ m5 := by omega
    have hq : (m4 : ℚ) + (Δ₀ : ℚ) ≤ (m5 : ℚ) := by exact_mod_cast this
    dsimp [x4, x5]; linarith only [hq]
  have hE0 : |E0| ≤ 5 * (H : ℚ) / ((P : ℚ) ^ 2 * (Δ₀ : ℚ) ^ 4) := by
    have hx13 : x1 < x3 := hx12.trans hx23
    have hx14 : x1 < x4 := hx13.trans hx34
    have hx15 : x1 < x5 := hx14.trans hx45
    have hx24 : x2 < x4 := hx23.trans hx34
    have hx25 : x2 < x5 := hx24.trans hx45
    have hx35 : x3 < x5 := hx34.trans hx45
    have t1 := no_five_term_bound (H := (H : ℚ)) r1 x1 (x1 - x2) (x1 - x3) (x1 - x4) (x1 - x5)
      hPq hΔp hr1l.le hr1u hx1p
      (by rw [abs_of_neg (sub_neg.mpr hx12)]; linarith only [hg1q])
      (by rw [abs_of_neg (sub_neg.mpr hx13)]; linarith only [hg1q, hg2q, hΔp])
      (by rw [abs_of_neg (sub_neg.mpr hx14)]; linarith only [hg1q, hg2q, hg3q, hΔp])
      (by rw [abs_of_neg (sub_neg.mpr hx15)]; linarith only [hg1q, hg2q, hg3q, hg4q, hΔp])
    have t2 := no_five_term_bound (H := (H : ℚ)) r2 x2 (x2 - x1) (x2 - x3) (x2 - x4) (x2 - x5)
      hPq hΔp hr2l.le hr2u (hx1p.trans hx12.le)
      (by rw [abs_of_pos (sub_pos.mpr hx12)]; linarith only [hg1q])
      (by rw [abs_of_neg (sub_neg.mpr hx23)]; linarith only [hg2q])
      (by rw [abs_of_neg (sub_neg.mpr hx24)]; linarith only [hg2q, hg3q, hΔp])
      (by rw [abs_of_neg (sub_neg.mpr hx25)]; linarith only [hg2q, hg3q, hg4q, hΔp])
    have t3 := no_five_term_bound (H := (H : ℚ)) r3 x3 (x3 - x1) (x3 - x2) (x3 - x4) (x3 - x5)
      hPq hΔp hr3l.le hr3u ((hx1p.trans hx12.le).trans hx23.le)
      (by rw [abs_of_pos (sub_pos.mpr hx13)]; linarith only [hg1q, hg2q, hΔp])
      (by rw [abs_of_pos (sub_pos.mpr hx23)]; linarith only [hg2q])
      (by rw [abs_of_neg (sub_neg.mpr hx34)]; linarith only [hg3q])
      (by rw [abs_of_neg (sub_neg.mpr hx35)]; linarith only [hg3q, hg4q, hΔp])
    have t4 := no_five_term_bound (H := (H : ℚ)) r4 x4 (x4 - x1) (x4 - x2) (x4 - x3) (x4 - x5)
      hPq hΔp hr4l.le hr4u (((hx1p.trans hx12.le).trans hx23.le).trans hx34.le)
      (by rw [abs_of_pos (sub_pos.mpr hx14)]; linarith only [hg1q, hg2q, hg3q, hΔp])
      (by rw [abs_of_pos (sub_pos.mpr hx24)]; linarith only [hg2q, hg3q, hΔp])
      (by rw [abs_of_pos (sub_pos.mpr hx34)]; linarith only [hg3q])
      (by rw [abs_of_neg (sub_neg.mpr hx45)]; linarith only [hg4q])
    have t5 := no_five_term_bound (H := (H : ℚ)) r5 x5 (x5 - x1) (x5 - x2) (x5 - x3) (x5 - x4)
      hPq hΔp hr5l.le hr5u ((((hx1p.trans hx12.le).trans hx23.le).trans hx34.le).trans hx45.le)
      (by rw [abs_of_pos (sub_pos.mpr hx15)]; linarith only [hg1q, hg2q, hg3q, hg4q, hΔp])
      (by rw [abs_of_pos (sub_pos.mpr hx25)]; linarith only [hg2q, hg3q, hg4q, hΔp])
      (by rw [abs_of_pos (sub_pos.mpr hx35)]; linarith only [hg3q, hg4q, hΔp])
      (by rw [abs_of_pos (sub_pos.mpr hx45)]; linarith only [hg4q])
    dsimp [E0]
    have htri := abs_add_le
      (r1 / (x1 ^ 2 * (x1 - x2) * (x1 - x3) * (x1 - x4) * (x1 - x5)) +
       r2 / (x2 ^ 2 * (x2 - x1) * (x2 - x3) * (x2 - x4) * (x2 - x5)) +
       r3 / (x3 ^ 2 * (x3 - x1) * (x3 - x2) * (x3 - x4) * (x3 - x5)) +
       r4 / (x4 ^ 2 * (x4 - x1) * (x4 - x2) * (x4 - x3) * (x4 - x5)))
      (r5 / (x5 ^ 2 * (x5 - x1) * (x5 - x2) * (x5 - x3) * (x5 - x4)))
    have htri2 := abs_add_le
      (r1 / (x1 ^ 2 * (x1 - x2) * (x1 - x3) * (x1 - x4) * (x1 - x5)) +
       r2 / (x2 ^ 2 * (x2 - x1) * (x2 - x3) * (x2 - x4) * (x2 - x5)) +
       r3 / (x3 ^ 2 * (x3 - x1) * (x3 - x2) * (x3 - x4) * (x3 - x5)))
      (r4 / (x4 ^ 2 * (x4 - x1) * (x4 - x2) * (x4 - x3) * (x4 - x5)))
    have htri3 := abs_add_le
      (r1 / (x1 ^ 2 * (x1 - x2) * (x1 - x3) * (x1 - x4) * (x1 - x5)) +
       r2 / (x2 ^ 2 * (x2 - x1) * (x2 - x3) * (x2 - x4) * (x2 - x5)))
      (r3 / (x3 ^ 2 * (x3 - x1) * (x3 - x2) * (x3 - x4) * (x3 - x5)))
    have htri4 := abs_add_le
      (r1 / (x1 ^ 2 * (x1 - x2) * (x1 - x3) * (x1 - x4) * (x1 - x5)))
      (r2 / (x2 ^ 2 * (x2 - x1) * (x2 - x3) * (x2 - x4) * (x2 - x5)))
    have h5 : 5 * (H : ℚ) / ((P : ℚ) ^ 2 * (Δ₀ : ℚ) ^ 4) =
        (H : ℚ) / ((P : ℚ) ^ 2 * (Δ₀ : ℚ) ^ 4) + (H : ℚ) / ((P : ℚ) ^ 2 * (Δ₀ : ℚ) ^ 4) +
        (H : ℚ) / ((P : ℚ) ^ 2 * (Δ₀ : ℚ) ^ 4) + (H : ℚ) / ((P : ℚ) ^ 2 * (Δ₀ : ℚ) ^ 4) +
        (H : ℚ) / ((P : ℚ) ^ 2 * (Δ₀ : ℚ) ^ 4) := by ring
    linarith only [htri, htri2, htri3, htri4, t1, t2, t3, t4, t5, h5]
  have hErr_lt : 5 * (H : ℚ) / ((P : ℚ) ^ 2 * (Δ₀ : ℚ) ^ 4) < 5 * (v : ℚ) / (128 * (P : ℚ) ^ 6) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hErrQ : 128 * (H : ℚ) * (P : ℚ) ^ 4 < (v : ℚ) * (Δ₀ : ℚ) ^ 4 := by exact_mod_cast hErr
    have hl : 5 * (H : ℚ) * (128 * (P : ℚ) ^ 6) = 5 * (P : ℚ) ^ 2 * (128 * (H : ℚ) * (P : ℚ) ^ 4) := by ring
    have hr : 5 * (v : ℚ) * ((P : ℚ) ^ 2 * (Δ₀ : ℚ) ^ 4) = 5 * (P : ℚ) ^ 2 * ((v : ℚ) * (Δ₀ : ℚ) ^ 4) := by ring
    rw [hl, hr]
    exact mul_lt_mul_of_pos_left hErrQ (by positivity)
  have hE0_lt_half : |E0| < M0 / 2 := by
    have hhalf : 5 * (v : ℚ) / (128 * (P : ℚ) ^ 6) = (5 * (v : ℚ) / (64 * (P : ℚ) ^ 6)) / 2 := by ring
    linarith only [hE0, hErr_lt, hM0_lo, hhalf]
  have hM0_pos : 0 < M0 :=
    lt_trans (div_pos (mul_pos (by norm_num) hvpos) (mul_pos (by norm_num) (pow_pos hPq 6))) hM0_lo
  have hD4_pos : 0 < (D4 : ℚ) / V := by
    rw [hsplit]
    have hneg := neg_abs_le E0
    linarith only [hE0_lt_half, hneg, hM0_pos]
  have hD4_lt : (D4 : ℚ) / V < 3 * M0 / 2 := by
    rw [hsplit]
    have hpos := le_abs_self E0
    linarith only [hE0_lt_half, hpos]
  have hD4_gt0 : (0 : ℚ) < (D4 : ℚ) := by
    have := mul_pos hD4_pos hVpos
    rwa [div_mul_cancel₀ _ hVpos.ne'] at this
  have hD4_lt1 : (D4 : ℚ) < 1 := by
    have h1 : (D4 : ℚ) < (3 * M0 / 2) * V := by
      have := mul_lt_mul_of_pos_right hD4_lt hVpos
      rwa [div_mul_cancel₀ _ hVpos.ne'] at this
    have h2 : (3 * M0 / 2) * V ≤ (15 * (v : ℚ) / (2 * (P : ℚ) ^ 6)) * (L : ℚ) ^ 10 := by
      have h15 : 15 * (v : ℚ) / (2 * (P : ℚ) ^ 6) = 3 * (5 * (v : ℚ) / (P : ℚ) ^ 6) / 2 := by ring
      have h3M : 3 * M0 / 2 ≤ 15 * (v : ℚ) / (2 * (P : ℚ) ^ 6) := by linarith only [hM0_hi, h15]
      exact mul_le_mul h3M hVle hVpos.le (by positivity)
    have h3 : (15 * (v : ℚ) / (2 * (P : ℚ) ^ 6)) * (L : ℚ) ^ 10 ≤ 1 := by
      have hLenQ : 15 * (v : ℚ) * (L : ℚ) ^ 10 ≤ 2 * (P : ℚ) ^ 6 := by exact_mod_cast hLen
      have : (15 * (v : ℚ) / (2 * (P : ℚ) ^ 6)) * (L : ℚ) ^ 10 =
          (15 * (v : ℚ) * (L : ℚ) ^ 10) / (2 * (P : ℚ) ^ 6) := by ring
      rw [this, div_le_one (by positivity)]
      exact hLenQ
    linarith only [h1, h2, h3]
  have hD4_zpos : (0 : ℤ) < D4 := by exact_mod_cast hD4_gt0
  have hD4_zlt : D4 < 1 := by exact_mod_cast hD4_lt1
  omega

private lemma orderEmb_add_le {T : Finset ℕ} {i j : Fin T.card} (h : i.1 ≤ j.1) :
    T.orderEmbOfFin rfl i + (j.1 - i.1) ≤ T.orderEmbOfFin rfl j := by
  induction d : j.1 - i.1 generalizing j with
  | zero =>
    have hij : i = j := Fin.ext (by omega)
    rw [hij]
    simp
  | succ k ih =>
    have hj1 : j.1 - 1 < T.card := by omega
    let j' : Fin T.card := ⟨j.1 - 1, hj1⟩
    have hj'le : i.1 ≤ j'.1 := by dsimp [j']; omega
    have hdiff : j'.1 - i.1 = k := by dsimp [j']; omega
    have hrec := ih hj'le hdiff
    have hlt : T.orderEmbOfFin rfl j' < T.orderEmbOfFin rfl j :=
      (T.orderEmbOfFin rfl).strictMono (by show j'.1 < j.1; dsimp [j']; omega)
    omega

private lemma card_interval_le_four_mul {v H P L Δ₀ a : ℕ}
    (hP : 0 < P) (hΔ : 1 ≤ Δ₀)
    (hErr : 128 * H * P ^ 4 < v * Δ₀ ^ 4)
    (hLen : 15 * v * L ^ 10 ≤ 2 * P ^ 6)
    {T : Finset ℕ}
    (hT : ∀ m ∈ T, P ≤ m ∧ m < 2 * P ∧ a ≤ m ∧ m ≤ a + L ∧ HasMult v H m) :
    T.card ≤ 4 * Δ₀ := by
  by_contra hgt
  have hgt' : 4 * Δ₀ < T.card := Nat.lt_of_not_le hgt
  let i0 : Fin T.card := ⟨0, by omega⟩
  let i1 : Fin T.card := ⟨Δ₀, by omega⟩
  let i2 : Fin T.card := ⟨2 * Δ₀, by omega⟩
  let i3 : Fin T.card := ⟨3 * Δ₀, by omega⟩
  let i4 : Fin T.card := ⟨4 * Δ₀, by omega⟩
  have hm0 := hT (T.orderEmbOfFin rfl i0) (Finset.orderEmbOfFin_mem T rfl i0)
  have hm1 := hT (T.orderEmbOfFin rfl i1) (Finset.orderEmbOfFin_mem T rfl i1)
  have hm2 := hT (T.orderEmbOfFin rfl i2) (Finset.orderEmbOfFin_mem T rfl i2)
  have hm3 := hT (T.orderEmbOfFin rfl i3) (Finset.orderEmbOfFin_mem T rfl i3)
  have hm4 := hT (T.orderEmbOfFin rfl i4) (Finset.orderEmbOfFin_mem T rfl i4)
  have hg1 : Δ₀ ≤ T.orderEmbOfFin rfl i1 - T.orderEmbOfFin rfl i0 := by
    have h1 := orderEmb_add_le (T := T) (i := i0) (j := i1) (by dsimp [i0, i1]; omega)
    have h2 : i1.1 - i0.1 = Δ₀ := Nat.sub_zero Δ₀
    rw [h2] at h1
    omega
  have hg2 : Δ₀ ≤ T.orderEmbOfFin rfl i2 - T.orderEmbOfFin rfl i1 := by
    have h1 := orderEmb_add_le (T := T) (i := i1) (j := i2) (by dsimp [i1, i2]; omega)
    have h2 : i2.1 - i1.1 = Δ₀ := by dsimp [i1, i2]; omega
    rw [h2] at h1
    omega
  have hg3 : Δ₀ ≤ T.orderEmbOfFin rfl i3 - T.orderEmbOfFin rfl i2 := by
    have h1 := orderEmb_add_le (T := T) (i := i2) (j := i3) (by dsimp [i2, i3]; omega)
    have h2 : i3.1 - i2.1 = Δ₀ := by dsimp [i2, i3]; omega
    rw [h2] at h1
    omega
  have hg4 : Δ₀ ≤ T.orderEmbOfFin rfl i4 - T.orderEmbOfFin rfl i3 := by
    have h1 := orderEmb_add_le (T := T) (i := i3) (j := i4) (by dsimp [i3, i4]; omega)
    have h2 : i4.1 - i3.1 = Δ₀ := by dsimp [i3, i4]; omega
    rw [h2] at h1
    omega
  have hspan : T.orderEmbOfFin rfl i4 - T.orderEmbOfFin rfl i0 ≤ L := by omega
  exact no_five_well_spaced hP hΔ hErr hLen hm0.1 hm4.2.1 hg1 hg2 hg3 hg4 hspan
    hm0.2.2.2.2 hm1.2.2.2.2 hm2.2.2.2.2 hm3.2.2.2.2 hm4.2.2.2.2

private lemma R5_and_ge25 {v H R : ℕ}
    (hvpos : 0 < v)
    (hHlo : 500 ^ 5 * v * (Nat.log 2 v + 1) ^ 5 ≤ H ^ 5)
    (hR : H ≤ 20 * (Nat.log 2 v + 1) * R) :
    25 ^ 5 * v ≤ R ^ 5 ∧ v ≤ R ^ 5 ∧ 25 ≤ R := by
  set ell : ℕ := Nat.log 2 v + 1
  have hell_pos : 0 < ell := Nat.succ_pos _
  have hR5 : 25 ^ 5 * v ≤ R ^ 5 := by
    have h1 : (20 * ell) ^ 5 * (25 ^ 5 * v) = 500 ^ 5 * v * ell ^ 5 := by ring
    have h2 : 500 ^ 5 * v * ell ^ 5 ≤ (20 * ell * R) ^ 5 :=
      hHlo.trans (Nat.pow_le_pow_left hR 5)
    have h3 : (20 * ell * R) ^ 5 = (20 * ell) ^ 5 * R ^ 5 := by ring
    have h4 : (20 * ell) ^ 5 * (25 ^ 5 * v) ≤ (20 * ell) ^ 5 * R ^ 5 := by
      rw [h1, ← h3]; exact h2
    exact Nat.le_of_mul_le_mul_left h4 (by positivity)
  have hR5_v : v ≤ R ^ 5 := by
    have h1 : v ≤ 25 ^ 5 * v := Nat.le_mul_of_pos_left v (by decide)
    exact le_trans h1 hR5
  have hR_ge25 : 25 ≤ R := by
    by_contra hlt
    have hlt' : R < 25 := Nat.lt_of_not_le hlt
    have h1 : R ^ 5 < 25 ^ 5 := Nat.pow_lt_pow_left hlt' (by decide)
    have h2 : 25 ^ 5 ≤ 25 ^ 5 * v := Nat.le_mul_of_pos_right _ hvpos
    exact absurd (lt_of_lt_of_le h1 (le_trans h2 hR5)) (lt_irrefl _)
  exact ⟨hR5, hR5_v, hR_ge25⟩

private lemma regime1_contradiction {v H P : ℕ}
    (hv : 2 ^ 32768 ≤ v)
    (hHlo : 500 ^ 5 * v * (Nat.log 2 v + 1) ^ 5 ≤ H ^ 5)
    (hHhi : H ^ 5 ≤ 32 * 500 ^ 5 * v * (Nat.log 2 v + 1) ^ 5)
    (hPlo : 2 ^ 9 * H ≤ P)
    (hP24 : P ^ 24 ≤ v ^ 5)
    {S : Finset ℕ}
    (hS : ∀ m ∈ S, P ≤ m ∧ m < 2 * P ∧ HasMult v H m)
    (hR : H ≤ 20 * (Nat.log 2 v + 1) * S.card) : False := by
  set ell : ℕ := Nat.log 2 v + 1
  set R : ℕ := S.card
  have hell_pos : 0 < ell := Nat.succ_pos _
  have hvpos : 0 < v := lt_of_lt_of_le (Nat.pow_pos (by decide)) hv
  have hpoly : 2 ^ 10200 * ell ^ 360 < v := poly_log_lt_self hv
  have hv204 : 2 ^ 204 < v := by
    have h1 : 2 ^ 204 < 2 ^ 32768 := Nat.pow_lt_pow_right (by decide) (by norm_num)
    exact lt_of_lt_of_le h1 hv
  clear hv
  have hHpos : 0 < H := by
    by_contra h0
    have hH0 : H = 0 := Nat.eq_zero_of_not_pos h0
    rw [hH0] at hHlo
    have hpos : 0 < 500 ^ 5 * v * ell ^ 5 := by positivity
    exact absurd (lt_of_lt_of_le hpos hHlo) (by decide)
  have hPpos : 0 < P := lt_of_lt_of_le (by positivity) hPlo
  obtain ⟨_, hR5_v, hR_ge25⟩ := R5_and_ge25 hvpos hHlo hR
  have hexΔ : ∃ d : ℕ, 1 ≤ d ∧ 128 * H * P ^ 4 < v * d ^ 4 := by
    refine ⟨128 * H * P ^ 4 + 1, by omega, ?_⟩
    have h1 : 128 * H * P ^ 4 < 128 * H * P ^ 4 + 1 := by omega
    have h2 : 128 * H * P ^ 4 + 1 ≤ (128 * H * P ^ 4 + 1) ^ 4 := by
      calc
        128 * H * P ^ 4 + 1 = (128 * H * P ^ 4 + 1) ^ 1 := (pow_one _).symm
        _ ≤ (128 * H * P ^ 4 + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have h3 : (128 * H * P ^ 4 + 1) ^ 4 ≤ v * (128 * H * P ^ 4 + 1) ^ 4 :=
      Nat.le_mul_of_pos_left _ hvpos
    exact lt_of_lt_of_le h1 (le_trans h2 h3)
  let Δ₀ : ℕ := Nat.find hexΔ
  have hΔ_spec : 1 ≤ Δ₀ ∧ 128 * H * P ^ 4 < v * Δ₀ ^ 4 := Nat.find_spec hexΔ
  have hΔ_ge1 : 1 ≤ Δ₀ := hΔ_spec.1
  have hΔ_err : 128 * H * P ^ 4 < v * Δ₀ ^ 4 := hΔ_spec.2
  have hΔ_ub : Δ₀ = 1 ∨ v * Δ₀ ^ 4 ≤ 2048 * H * P ^ 4 := by
    by_cases h1 : Δ₀ = 1
    · exact Or.inl h1
    · right
      have hge2 : 2 ≤ Δ₀ := by omega
      have hmin := Nat.find_min hexΔ (show Δ₀ - 1 < Δ₀ by omega)
      have hle : v * (Δ₀ - 1) ^ 4 ≤ 128 * H * P ^ 4 := by
        by_contra hgt
        exact hmin ⟨by omega, Nat.lt_of_not_le hgt⟩
      have h2 : Δ₀ ≤ 2 * (Δ₀ - 1) := by omega
      have hpow : Δ₀ ^ 4 ≤ 16 * (Δ₀ - 1) ^ 4 := by
        calc
          Δ₀ ^ 4 ≤ (2 * (Δ₀ - 1)) ^ 4 := Nat.pow_le_pow_left h2 4
          _ = 16 * (Δ₀ - 1) ^ 4 := by ring
      calc
        v * Δ₀ ^ 4 ≤ v * (16 * (Δ₀ - 1) ^ 4) := Nat.mul_le_mul_left v hpow
        _ = 16 * (v * (Δ₀ - 1) ^ 4) := by ring
        _ ≤ 16 * (128 * H * P ^ 4) := Nat.mul_le_mul_left 16 hle
        _ = 2048 * H * P ^ 4 := by ring
  have hexL : ∃ k : ℕ, 2 * P ^ 6 < 15 * v * k ^ 10 := by
    refine ⟨2 * P ^ 6 + 1, ?_⟩
    have h1 : 2 * P ^ 6 + 1 ≤ (2 * P ^ 6 + 1) ^ 10 := by
      calc
        2 * P ^ 6 + 1 = (2 * P ^ 6 + 1) ^ 1 := (pow_one _).symm
        _ ≤ (2 * P ^ 6 + 1) ^ 10 := Nat.pow_le_pow_right (by omega) (by decide)
    have h2 : (2 * P ^ 6 + 1) ^ 10 ≤ 15 * v * (2 * P ^ 6 + 1) ^ 10 :=
      Nat.le_mul_of_pos_left _ (by positivity)
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans h1 h2)
  let M : ℕ := Nat.find hexL
  have hM_gt : 2 * P ^ 6 < 15 * v * M ^ 10 := Nat.find_spec hexL
  have hM_pos : 1 ≤ M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0] at hM_gt
    simp at hM_gt
  let L : ℕ := M - 1
  have hL_succ : L + 1 = M := by omega
  have hL_le : 15 * v * L ^ 10 ≤ 2 * P ^ 6 := by
    have hmin := Nat.find_min hexL (show L < M by omega)
    exact Nat.le_of_not_lt hmin
  let q : ℕ := (P + L) / M
  have hS_sub : S ⊆ (range q).biUnion (fun j => S.filter (fun m => P + j * M ≤ m ∧ m ≤ P + j * M + L)) := by
    intro m hm
    have hm' := hS m hm
    let j : ℕ := (m - P) / M
    have hj_lt : j < q := by
      dsimp only [j, q]
      apply Nat.div_lt_of_lt_mul
      have hqmul : P ≤ ((P + L) / M) * M := by
        have hdm : M * ((P + L) / M) + (P + L) % M = P + L := Nat.div_add_mod (P + L) M
        have hmod : (P + L) % M < M := Nat.mod_lt (P + L) (by omega)
        have hcomm : M * ((P + L) / M) = ((P + L) / M) * M := mul_comm _ _
        omega
      have hcomm : M * ((P + L) / M) = ((P + L) / M) * M := mul_comm _ _
      omega
    have hlo_j : P + j * M ≤ m := by
      dsimp only [j]
      have h1 : (m - P) / M * M ≤ m - P := Nat.div_mul_le_self (m - P) M
      omega
    have hhi_j : m ≤ P + j * M + L := by
      dsimp only [j]
      have hdm : M * ((m - P) / M) + (m - P) % M = m - P := Nat.div_add_mod (m - P) M
      have hmod : (m - P) % M < M := Nat.mod_lt (m - P) (by omega)
      have hcomm : M * ((m - P) / M) = ((m - P) / M) * M := mul_comm _ _
      omega
    exact mem_biUnion.mpr ⟨j, mem_range.mpr hj_lt, mem_filter.mpr ⟨hm, hlo_j, hhi_j⟩⟩
  have hR_le_q : R ≤ q * (4 * Δ₀) := by
    calc
      R = S.card := rfl
      _ ≤ ((range q).biUnion (fun j => S.filter (fun m => P + j * M ≤ m ∧ m ≤ P + j * M + L))).card :=
            card_le_card hS_sub
      _ ≤ ∑ j ∈ range q, (S.filter (fun m => P + j * M ≤ m ∧ m ≤ P + j * M + L)).card :=
            card_biUnion_le
      _ ≤ ∑ _j ∈ range q, (4 * Δ₀) := by
            apply sum_le_sum
            intro j _
            apply card_interval_le_four_mul hPpos hΔ_ge1 hΔ_err hL_le
            intro m hm
            obtain ⟨hmS, hlo_j, hhi_j⟩ := mem_filter.mp hm
            obtain ⟨hp1, hp2, hmw⟩ := hS m hmS
            exact ⟨hp1, hp2, hlo_j, hhi_j, hmw⟩
      _ = q * (4 * Δ₀) := by rw [sum_const, card_range, smul_eq_mul]
  by_cases hPM : P ≤ M
  · have hq_le1 : q ≤ 1 := by
      dsimp only [q]
      have hlt : P + L < M * 2 := by omega
      have hdiv := Nat.div_lt_of_lt_mul hlt
      omega
    have hR4 : R ≤ 4 * Δ₀ := by
      have := Nat.mul_le_mul_right (4 * Δ₀) hq_le1
      omega
    rcases hΔ_ub with hΔ1 | hΔv
    · omega
    · have h1 : v * R ^ 4 ≤ 256 * (v * Δ₀ ^ 4) := by
        have hpow : R ^ 4 ≤ (4 * Δ₀) ^ 4 := Nat.pow_le_pow_left hR4 4
        have hrew : v * (4 * Δ₀) ^ 4 = 256 * (v * Δ₀ ^ 4) := by ring
        rw [← hrew]
        exact Nat.mul_le_mul_left v hpow
      have h2 : v * R ^ 4 ≤ 524288 * H * P ^ 4 := by
        have hrew : 256 * (2048 * H * P ^ 4) = 524288 * H * P ^ 4 := by ring
        rw [← hrew]
        exact le_trans h1 (Nat.mul_le_mul_left 256 hΔv)
      have h3 : (v * R ^ 4) ^ 5 ≤ (524288 * H * P ^ 4) ^ 5 :=
        Nat.pow_le_pow_left h2 5
      have hlhs : v ^ 9 ≤ (v * R ^ 4) ^ 5 := by
        have hrew : (v * R ^ 4) ^ 5 = v ^ 5 * (R ^ 5) ^ 4 := by ring
        rw [hrew]
        have : v ^ 4 ≤ (R ^ 5) ^ 4 := Nat.pow_le_pow_left hR5_v 4
        calc
          v ^ 9 = v ^ 5 * v ^ 4 := by ring
          _ ≤ v ^ 5 * (R ^ 5) ^ 4 := Nat.mul_le_mul_left _ this
      have h4 : v ^ 9 ≤ 524288 ^ 5 * H ^ 5 * P ^ 20 := by
        have hrew : (524288 * H * P ^ 4) ^ 5 = 524288 ^ 5 * H ^ 5 * P ^ 20 := by ring
        rw [← hrew]
        exact le_trans hlhs h3
      have hP20 : P ^ 20 ≤ v ^ 5 :=
        le_trans (Nat.pow_le_pow_right hPpos (by decide)) hP24
      have h5 : v ^ 9 ≤ 524288 ^ 5 * (32 * 500 ^ 5 * v * ell ^ 5) * v ^ 5 := by
        calc
          v ^ 9 ≤ 524288 ^ 5 * H ^ 5 * P ^ 20 := h4
          _ ≤ 524288 ^ 5 * (32 * 500 ^ 5 * v * ell ^ 5) * v ^ 5 := by gcongr
      have h6 : v ^ 3 * v ^ 6 ≤ (524288 ^ 5 * 32 * 500 ^ 5 * ell ^ 5) * v ^ 6 := by
        have hl : v ^ 9 = v ^ 3 * v ^ 6 := by ring
        have hr : 524288 ^ 5 * (32 * 500 ^ 5 * v * ell ^ 5) * v ^ 5 =
            (524288 ^ 5 * 32 * 500 ^ 5 * ell ^ 5) * v ^ 6 := by ring
        rw [← hl, ← hr]
        exact h5
      have h7 : v ^ 3 ≤ 524288 ^ 5 * 32 * 500 ^ 5 * ell ^ 5 :=
        Nat.le_of_mul_le_mul_right h6 (by positivity)
      have hv_le_v3 : v ≤ v ^ 3 := by
        calc v = v ^ 1 := (pow_one v).symm
        _ ≤ v ^ 3 := Nat.pow_le_pow_right hvpos (by decide)
      have hconst : 524288 ^ 5 * 32 * 500 ^ 5 < 2 ^ 10200 := by
        have a1 : (524288 : ℕ) = 2 ^ 19 := by norm_num
        have a2 : (32 : ℕ) = 2 ^ 5 := by norm_num
        have a3 : (500 : ℕ) < 2 ^ 9 := by norm_num
        have hsmall : 524288 ^ 5 * 32 * 500 ^ 5 < 2 ^ 145 := by
          rw [a1, a2]
          have h500 : 500 ^ 5 < (2 ^ 9) ^ 5 := Nat.pow_lt_pow_left a3 (by decide)
          have h145 : (2 ^ 19 : ℕ) ^ 5 * 2 ^ 5 * (2 ^ 9) ^ 5 = 2 ^ 145 := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          rw [← h145]
          exact Nat.mul_lt_mul_of_pos_left h500 (by positivity)
        exact lt_trans hsmall (Nat.pow_lt_pow_right (by decide) (by norm_num))
      have hell : ell ^ 5 ≤ ell ^ 360 := Nat.pow_le_pow_right hell_pos (by decide)
      have h8 : v < 2 ^ 10200 * ell ^ 360 := by
        calc
          v ≤ 524288 ^ 5 * 32 * 500 ^ 5 * ell ^ 5 := le_trans hv_le_v3 h7
          _ ≤ 524288 ^ 5 * 32 * 500 ^ 5 * ell ^ 360 := Nat.mul_le_mul_left _ hell
          _ < 2 ^ 10200 * ell ^ 360 := Nat.mul_lt_mul_of_pos_right hconst (pow_pos hell_pos 360)
      exact absurd (lt_trans h8 hpoly) (lt_irrefl _)
  · have hMP : M < P := Nat.lt_of_not_le hPM
    have hqM : q * M ≤ 2 * P := by
      have : q * M ≤ P + L := Nat.div_mul_le_self (P + L) M
      omega
    have hRM : R * M ≤ 8 * Δ₀ * P := by
      calc
        R * M ≤ (q * (4 * Δ₀)) * M := Nat.mul_le_mul_right M hR_le_q
        _ = (q * M) * (4 * Δ₀) := by ring
        _ ≤ (2 * P) * (4 * Δ₀) := Nat.mul_le_mul_right _ hqM
        _ = 8 * Δ₀ * P := by ring
    have h1 : 2 * P ^ 6 * R ^ 10 < 15 * v * (8 * Δ₀ * P) ^ 10 := by
      calc
        2 * P ^ 6 * R ^ 10 < (15 * v * M ^ 10) * R ^ 10 :=
          Nat.mul_lt_mul_of_pos_right hM_gt (by positivity)
        _ = 15 * v * (R * M) ^ 10 := by ring
        _ ≤ 15 * v * (8 * Δ₀ * P) ^ 10 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hRM 10)
    have h2 : (2 * R ^ 10) * P ^ 6 < (15 * 8 ^ 10 * v * Δ₀ ^ 10 * P ^ 4) * P ^ 6 := by
      have hl : (2 * R ^ 10) * P ^ 6 = 2 * P ^ 6 * R ^ 10 := by ring
      have hr : (15 * 8 ^ 10 * v * Δ₀ ^ 10 * P ^ 4) * P ^ 6 = 15 * v * (8 * Δ₀ * P) ^ 10 := by ring
      rw [hl, hr]
      exact h1
    have h3 : 2 * R ^ 10 < 15 * 8 ^ 10 * v * Δ₀ ^ 10 * P ^ 4 :=
      Nat.lt_of_mul_lt_mul_right h2
    rcases hΔ_ub with hΔ1 | hΔv
    · rw [hΔ1, one_pow, mul_one] at h3
      have h4 : (2 * R ^ 10) ^ 6 < (15 * 8 ^ 10 * v * P ^ 4) ^ 6 :=
        Nat.pow_lt_pow_left h3 (by decide)
      have hlhs : 64 * v ^ 12 ≤ (2 * R ^ 10) ^ 6 := by
        have hrew : (2 * R ^ 10) ^ 6 = 64 * (R ^ 5) ^ 12 := by ring
        rw [hrew]
        exact Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hR5_v 12)
      have hrhs : (15 * 8 ^ 10 * v * P ^ 4) ^ 6 ≤ (15 * 8 ^ 10) ^ 6 * v ^ 11 := by
        have hrew : (15 * 8 ^ 10 * v * P ^ 4) ^ 6 = (15 * 8 ^ 10) ^ 6 * v ^ 6 * P ^ 24 := by ring
        rw [hrew]
        calc
          (15 * 8 ^ 10) ^ 6 * v ^ 6 * P ^ 24
              ≤ (15 * 8 ^ 10) ^ 6 * v ^ 6 * v ^ 5 := Nat.mul_le_mul_left _ hP24
          _ = (15 * 8 ^ 10) ^ 6 * v ^ 11 := by ring
      have h5 : v * v ^ 11 < (15 * 8 ^ 10) ^ 6 * v ^ 11 := by
        have hv12 : v * v ^ 11 ≤ 64 * v ^ 12 := by
          have : v * v ^ 11 = v ^ 12 := by ring
          rw [this]
          exact Nat.le_mul_of_pos_left _ (by decide)
        exact lt_of_le_of_lt (le_trans hv12 hlhs) (lt_of_lt_of_le h4 hrhs)
      have h6 : v < (15 * 8 ^ 10) ^ 6 := Nat.lt_of_mul_lt_mul_right h5
      have h7 : (15 * 8 ^ 10 : ℕ) ^ 6 < 2 ^ 204 := by
        calc
          (15 * 8 ^ 10 : ℕ) ^ 6 < (2 ^ 34 : ℕ) ^ 6 := Nat.pow_lt_pow_left (by norm_num) (by decide)
          _ = 2 ^ 204 := by rw [← pow_mul]
      exact absurd (lt_trans hv204 (lt_trans h6 h7)) (lt_irrefl _)
    · have h4 : (2 * R ^ 10) ^ 2 < (15 * 8 ^ 10 * v * Δ₀ ^ 10 * P ^ 4) ^ 2 :=
        Nat.pow_lt_pow_left h3 (by decide)
      have h5 : 4 * v ^ 3 * R ^ 20 < (15 * 8 ^ 10) ^ 2 * (v * Δ₀ ^ 4) ^ 5 * P ^ 8 := by
        have hl : v ^ 3 * (2 * R ^ 10) ^ 2 = 4 * v ^ 3 * R ^ 20 := by ring
        have hr : v ^ 3 * (15 * 8 ^ 10 * v * Δ₀ ^ 10 * P ^ 4) ^ 2 =
            (15 * 8 ^ 10) ^ 2 * (v * Δ₀ ^ 4) ^ 5 * P ^ 8 := by ring
        rw [← hl, ← hr]
        exact Nat.mul_lt_mul_of_pos_left h4 (by positivity)
      have h6 : 4 * v ^ 7 < (15 * 8 ^ 10) ^ 2 * 2048 ^ 5 * (32 * 500 ^ 5 * v * ell ^ 5) * P ^ 28 := by
        have hl : 4 * v ^ 7 ≤ 4 * v ^ 3 * R ^ 20 := by
          have : v ^ 4 ≤ (R ^ 5) ^ 4 := Nat.pow_le_pow_left hR5_v 4
          have hrew : R ^ 20 = (R ^ 5) ^ 4 := by ring
          have hrew2 : 4 * v ^ 7 = 4 * v ^ 3 * v ^ 4 := by ring
          rw [hrew, hrew2]
          exact Nat.mul_le_mul_left _ this
        have hr1 : (v * Δ₀ ^ 4) ^ 5 ≤ (2048 * H * P ^ 4) ^ 5 := Nat.pow_le_pow_left hΔv 5
        have hr2 : (15 * 8 ^ 10) ^ 2 * (v * Δ₀ ^ 4) ^ 5 * P ^ 8 ≤
            (15 * 8 ^ 10) ^ 2 * 2048 ^ 5 * H ^ 5 * P ^ 28 := by
          have : (15 * 8 ^ 10) ^ 2 * (2048 * H * P ^ 4) ^ 5 * P ^ 8 =
              (15 * 8 ^ 10) ^ 2 * 2048 ^ 5 * H ^ 5 * P ^ 28 := by ring
          rw [← this]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr1)
        have hr3 : (15 * 8 ^ 10) ^ 2 * 2048 ^ 5 * H ^ 5 * P ^ 28 ≤
            (15 * 8 ^ 10) ^ 2 * 2048 ^ 5 * (32 * 500 ^ 5 * v * ell ^ 5) * P ^ 28 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hHhi)
        exact lt_of_le_of_lt hl (lt_of_lt_of_le h5 (le_trans hr2 hr3))
      set C2 : ℕ := (15 * 8 ^ 10) ^ 2 * 2048 ^ 5 * 32 * 500 ^ 5
      have h7 : (4 * v ^ 6) * v < (C2 * ell ^ 5 * P ^ 28) * v := by
        have hl : (4 * v ^ 6) * v = 4 * v ^ 7 := by ring
        have hr : (C2 * ell ^ 5 * P ^ 28) * v =
            (15 * 8 ^ 10) ^ 2 * 2048 ^ 5 * (32 * 500 ^ 5 * v * ell ^ 5) * P ^ 28 := by
          dsimp [C2]; ring
        rw [hl, hr]
        exact h6
      have h8 : 4 * v ^ 6 < C2 * ell ^ 5 * P ^ 28 := Nat.lt_of_mul_lt_mul_right h7
      have h9 : (4 * v ^ 6) ^ 6 < (C2 * ell ^ 5 * P ^ 28) ^ 6 := Nat.pow_lt_pow_left h8 (by decide)
      have hP28 : (P ^ 28) ^ 6 ≤ v ^ 35 := by
        have h1 : (P ^ 28) ^ 6 = (P ^ 24) ^ 7 := by ring
        rw [h1]
        calc
          (P ^ 24) ^ 7 ≤ (v ^ 5) ^ 7 := Nat.pow_le_pow_left hP24 7
          _ = v ^ 35 := by ring
      have h10 : v * v ^ 35 < (C2 ^ 6 * ell ^ 30) * v ^ 35 := by
        have hl : v * v ^ 35 ≤ (4 * v ^ 6) ^ 6 := by
          have : (4 * v ^ 6) ^ 6 = 4 ^ 6 * (v * v ^ 35) := by ring
          rw [this]
          exact Nat.le_mul_of_pos_left _ (by positivity)
        have hr : (C2 * ell ^ 5 * P ^ 28) ^ 6 ≤ (C2 ^ 6 * ell ^ 30) * v ^ 35 := by
          have : (C2 * ell ^ 5 * P ^ 28) ^ 6 = (C2 ^ 6 * ell ^ 30) * (P ^ 28) ^ 6 := by ring
          rw [this]
          exact Nat.mul_le_mul_left _ hP28
        exact lt_of_le_of_lt hl (lt_of_lt_of_le h9 hr)
      have h11 : v < C2 ^ 6 * ell ^ 30 := Nat.lt_of_mul_lt_mul_right h10
      have hC2_lt : C2 < 2 ^ 180 := by
        dsimp [C2]
        have a1 : (15 * 8 ^ 10 : ℕ) ^ 2 < 2 ^ 68 := by norm_num
        have a2 : (2048 : ℕ) ^ 5 = 2 ^ 55 := by norm_num
        have a3 : (32 * 500 ^ 5 : ℕ) < 2 ^ 50 := by norm_num
        calc
          (15 * 8 ^ 10) ^ 2 * 2048 ^ 5 * 32 * 500 ^ 5
              = (15 * 8 ^ 10) ^ 2 * 2048 ^ 5 * (32 * 500 ^ 5) := by ring
          _ < 2 ^ 68 * 2 ^ 55 * 2 ^ 50 := by
                rw [a2]
                gcongr
          _ = 2 ^ 173 := by rw [← pow_add, ← pow_add]
          _ < 2 ^ 180 := Nat.pow_lt_pow_right (by decide) (by norm_num)
      have hC2_6 : C2 ^ 6 < 2 ^ 10200 := by
        calc
          C2 ^ 6 < (2 ^ 180) ^ 6 := Nat.pow_lt_pow_left hC2_lt (by decide)
          _ = 2 ^ 1080 := by rw [← pow_mul]
          _ < 2 ^ 10200 := Nat.pow_lt_pow_right (by decide) (by norm_num)
      have hell30 : ell ^ 30 ≤ ell ^ 360 := Nat.pow_le_pow_right hell_pos (by decide)
      have h12 : v < 2 ^ 10200 * ell ^ 360 := by
        calc
          v < C2 ^ 6 * ell ^ 30 := h11
          _ ≤ C2 ^ 6 * ell ^ 360 := Nat.mul_le_mul_left _ hell30
          _ < 2 ^ 10200 * ell ^ 360 := Nat.mul_lt_mul_of_pos_right hC2_6 (pow_pos hell_pos 360)
      exact absurd (lt_trans h12 hpoly) (lt_irrefl _)

/-! ### Part 4: Regime 2 (`I2`, Pade `K`, and `I2d`) -/

private lemma I2_gap_lower {v H P u1 u2 u3 : ℕ}
    (hP : 0 < P) (hHP2 : 16 * H * P ^ 2 < 3 * v)
    (hlo : P ≤ u1) (h12 : u1 < u2) (h23 : u2 < u3) (hhi : u3 < 2 * P)
    (hw1 : HasMult v H u1) (hw2 : HasMult v H u2) (hw3 : HasMult v H u3) :
    P ^ 4 < v * (u3 - u1) ^ 3 := by
  obtain ⟨q1, hq1l, hq1u⟩ := hw1
  obtain ⟨q2, hq2l, hq2u⟩ := hw2
  obtain ⟨q3, hq3l, hq3u⟩ := hw3
  set x1 : ℚ := (u1 : ℚ)
  set x2 : ℚ := (u2 : ℚ)
  set x3 : ℚ := (u3 : ℚ)
  set d1 : ℚ := x2 - x1
  set d2 : ℚ := x3 - x2
  set r1 : ℚ := x1 ^ 2 * (q1 : ℚ) - (v : ℚ)
  set r2 : ℚ := x2 ^ 2 * (q2 : ℚ) - (v : ℚ)
  set r3 : ℚ := x3 ^ 2 * (q3 : ℚ) - (v : ℚ)
  have hPq : (0 : ℚ) < P := by exact_mod_cast hP
  have hd1p : 1 ≤ d1 := by
    have h : u1 + 1 ≤ u2 := by omega
    have hq : (u1 : ℚ) + 1 ≤ (u2 : ℚ) := by exact_mod_cast h
    dsimp [d1, x1, x2]; linarith
  have hd2p : 1 ≤ d2 := by
    have h : u2 + 1 ≤ u3 := by omega
    have hq : (u2 : ℚ) + 1 ≤ (u3 : ℚ) := by exact_mod_cast h
    dsimp [d2, x2, x3]; linarith
  obtain ⟨hr1l, hr1u⟩ := rem_bounds hq1l hq1u
  obtain ⟨hr2l, hr2u⟩ := rem_bounds hq2l hq2u
  obtain ⟨hr3l, hr3u⟩ := rem_bounds hq3l hq3u
  have hx1p : (P : ℚ) ≤ x1 := by dsimp [x1]; exact_mod_cast hlo
  have hx3u : x3 < 2 * (P : ℚ) := by dsimp [x3]; exact_mod_cast hhi
  have hx1ne : x1 ≠ 0 := by linarith
  have hx2ne : x2 ≠ 0 := by linarith
  have hx3ne : x3 ≠ 0 := by linarith
  let I2 : ℤ := ((u3 - u2 : ℕ) : ℤ) * q1 - ((u3 - u1 : ℕ) : ℤ) * q2 + ((u2 - u1 : ℕ) : ℤ) * q3
  have hI2q : (I2 : ℚ) = d2 * q1 - (d1 + d2) * q2 + d1 * q3 := by
    dsimp [I2, d1, d2, x1, x2, x3]
    push_cast
    rw [Nat.cast_sub h23.le, Nat.cast_sub (by omega), Nat.cast_sub h12.le]
    ring
  have hq1e : (q1 : ℚ) = ((v : ℚ) + r1) / x1 ^ 2 := by dsimp [r1]; field_simp; ring
  have hq2e : (q2 : ℚ) = ((v : ℚ) + r2) / x2 ^ 2 := by dsimp [r2]; field_simp; ring
  have hq3e : (q3 : ℚ) = ((v : ℚ) + r3) / x3 ^ 2 := by dsimp [r3]; field_simp; ring
  set M0 : ℚ := (v : ℚ) * (d1 * d2 * (d1 + d2) * (1 / x1 + 1 / x2 + 1 / x3) / (x1 * x2 * x3))
  have hsplit : (I2 : ℚ) = M0 + d2 * r1 / x1 ^ 2 - (d1 + d2) * r2 / x2 ^ 2 + d1 * r3 / x3 ^ 2 := by
    rw [hI2q, hq1e, hq2e, hq3e]
    have hid := divdiff2_inv_sq hx1ne hx2ne hx3ne
    have : d2 * (((v : ℚ) + r1) / x1 ^ 2) - (d1 + d2) * (((v : ℚ) + r2) / x2 ^ 2) +
        d1 * (((v : ℚ) + r3) / x3 ^ 2) =
        (v : ℚ) * ((x3 - x2) / x1 ^ 2 - (x3 - x1) / x2 ^ 2 + (x2 - x1) / x3 ^ 2) +
        d2 * r1 / x1 ^ 2 - (d1 + d2) * r2 / x2 ^ 2 + d1 * r3 / x3 ^ 2 := by
      dsimp [d1, d2]; ring
    rw [this, hid]
    dsimp [M0, d1, d2]; ring
  have hvpos : (0 : ℚ) < v := by
    have : 0 < 3 * v := lt_of_le_of_lt (Nat.zero_le _) hHP2
    exact_mod_cast (show 0 < v by omega)
  have hM0_lo : 3 * (v : ℚ) * d1 * d2 * (d1 + d2) / (16 * (P : ℚ) ^ 4) < M0 := by
    have hsum : 3 / (2 * (P : ℚ)) < 1 / x1 + 1 / x2 + 1 / x3 := by
      have a1 : 1 / (2 * (P : ℚ)) < 1 / x1 := one_div_lt_one_div_of_lt (by linarith) (by linarith)
      have a2 : 1 / (2 * (P : ℚ)) < 1 / x2 := one_div_lt_one_div_of_lt (by linarith) (by linarith)
      have a3 : 1 / (2 * (P : ℚ)) < 1 / x3 := one_div_lt_one_div_of_lt (by linarith) (by linarith)
      have h3 : 3 / (2 * (P : ℚ)) = 1 / (2 * P) + 1 / (2 * P) + 1 / (2 * P) := by ring
      linarith only [a1, a2, a3, h3]
    have hprod : x1 * x2 * x3 < (2 * (P : ℚ)) ^ 3 := by
      have : (2 * (P : ℚ)) ^ 3 = (2 * P) * (2 * P) * (2 * P) := by ring
      rw [this]; gcongr <;> linarith
    have hdiv : 3 / (2 * (P : ℚ)) / (2 * (P : ℚ)) ^ 3 < (1 / x1 + 1 / x2 + 1 / x3) / (x1 * x2 * x3) := by
      calc
        3 / (2 * (P : ℚ)) / (2 * (P : ℚ)) ^ 3
            < (1 / x1 + 1 / x2 + 1 / x3) / (2 * (P : ℚ)) ^ 3 :=
              div_lt_div_of_pos_right hsum (by positivity)
        _ < (1 / x1 + 1 / x2 + 1 / x3) / (x1 * x2 * x3) :=
              div_lt_div_of_pos_left (by linarith [show (0 : ℚ) < 3 / (2 * P) by positivity])
                (by positivity) hprod
    have hrew : (v : ℚ) * (d1 * d2 * (d1 + d2)) * (3 / (2 * (P : ℚ)) / (2 * (P : ℚ)) ^ 3) =
        3 * (v : ℚ) * d1 * d2 * (d1 + d2) / (16 * (P : ℚ) ^ 4) := by field_simp; ring
    have hrew2 : M0 = (v : ℚ) * (d1 * d2 * (d1 + d2)) * ((1 / x1 + 1 / x2 + 1 / x3) / (x1 * x2 * x3)) := by
      dsimp [M0]; ring
    rw [← hrew, hrew2]
    exact mul_lt_mul_of_pos_left hdiv (by positivity)
  have hM0_hi : M0 ≤ 3 * (v : ℚ) * d1 * d2 * (d1 + d2) / (P : ℚ) ^ 4 := by
    have hsum : 1 / x1 + 1 / x2 + 1 / x3 ≤ 3 / (P : ℚ) := by
      have a1 : 1 / x1 ≤ 1 / (P : ℚ) := one_div_le_one_div_of_le hPq (by linarith)
      have a2 : 1 / x2 ≤ 1 / (P : ℚ) := one_div_le_one_div_of_le hPq (by linarith)
      have a3 : 1 / x3 ≤ 1 / (P : ℚ) := one_div_le_one_div_of_le hPq (by linarith)
      have h3 : 3 / (P : ℚ) = 1 / P + 1 / P + 1 / P := by ring
      linarith only [a1, a2, a3, h3]
    have hprod : (P : ℚ) ^ 3 ≤ x1 * x2 * x3 := by
      have : (P : ℚ) ^ 3 = P * P * P := by ring
      rw [this]; gcongr <;> linarith
    have hdiv : (1 / x1 + 1 / x2 + 1 / x3) / (x1 * x2 * x3) ≤ 3 / (P : ℚ) / (P : ℚ) ^ 3 := by
      calc
        (1 / x1 + 1 / x2 + 1 / x3) / (x1 * x2 * x3)
            ≤ (1 / x1 + 1 / x2 + 1 / x3) / (P : ℚ) ^ 3 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
        _ ≤ 3 / (P : ℚ) / (P : ℚ) ^ 3 := div_le_div_of_nonneg_right hsum (by positivity)
    have hrew : (v : ℚ) * (d1 * d2 * (d1 + d2)) * (3 / (P : ℚ) / (P : ℚ) ^ 3) =
        3 * (v : ℚ) * d1 * d2 * (d1 + d2) / (P : ℚ) ^ 4 := by field_simp
    have hrew2 : M0 = (v : ℚ) * (d1 * d2 * (d1 + d2)) * ((1 / x1 + 1 / x2 + 1 / x3) / (x1 * x2 * x3)) := by
      dsimp [M0]; ring
    rw [← hrew, hrew2]
    exact mul_le_mul_of_nonneg_left hdiv (by positivity)
  have hHP2q : 16 * (H : ℚ) * (P : ℚ) ^ 2 < 3 * (v : ℚ) := by exact_mod_cast hHP2
  have herr_neg : (d1 + d2) * r2 / x2 ^ 2 ≤ (d1 + d2) * (H : ℚ) / (P : ℚ) ^ 2 := by
    have hsq : (P : ℚ) ^ 2 ≤ x2 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc
      (d1 + d2) * r2 / x2 ^ 2 ≤ (d1 + d2) * (H : ℚ) / x2 ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr2u (by linarith)) (by positivity)
      _ ≤ (d1 + d2) * (H : ℚ) / (P : ℚ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
  have herr_lt_lo : (d1 + d2) * (H : ℚ) / (P : ℚ) ^ 2 < 3 * (v : ℚ) * d1 * d2 * (d1 + d2) / (16 * (P : ℚ) ^ 4) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hd12 : 1 ≤ d1 * d2 := by nlinarith
    have h1 : 16 * (H : ℚ) * (P : ℚ) ^ 2 < 3 * (v : ℚ) * (d1 * d2) := by
      have : 3 * (v : ℚ) ≤ 3 * (v : ℚ) * (d1 * d2) := le_mul_of_one_le_right (by positivity) hd12
      linarith
    have hl : (d1 + d2) * (H : ℚ) * (16 * (P : ℚ) ^ 4) =
        ((d1 + d2) * (P : ℚ) ^ 2) * (16 * (H : ℚ) * (P : ℚ) ^ 2) := by ring
    have hr : 3 * (v : ℚ) * d1 * d2 * (d1 + d2) * (P : ℚ) ^ 2 =
        ((d1 + d2) * (P : ℚ) ^ 2) * (3 * (v : ℚ) * (d1 * d2)) := by ring
    rw [hl, hr]
    exact mul_lt_mul_of_pos_left h1 (by positivity)
  have hI2_pos : (0 : ℚ) < (I2 : ℚ) := by
    have hd1pos : 0 < d1 := by linarith only [hd1p]
    have hd2pos : 0 < d2 := by linarith only [hd2p]
    have hx1pos : 0 < x1 := lt_of_lt_of_le hPq hx1p
    have hx3pos : 0 < x3 := by linarith only [hx1pos, hd1pos, hd2pos]
    have hp1 : 0 < d2 * r1 / x1 ^ 2 := div_pos (mul_pos hd2pos hr1l) (pow_pos hx1pos 2)
    have hp3 : 0 < d1 * r3 / x3 ^ 2 := div_pos (mul_pos hd1pos hr3l) (pow_pos hx3pos 2)
    linarith only [hsplit, hM0_lo, herr_neg, herr_lt_lo, hp1, hp3]
  have hI2_ge1 : (1 : ℚ) ≤ (I2 : ℚ) := by
    have : (0 : ℤ) < I2 := by exact_mod_cast hI2_pos
    have : (1 : ℤ) ≤ I2 := by omega
    exact_mod_cast this
  have herr_pos : d2 * r1 / x1 ^ 2 + d1 * r3 / x3 ^ 2 ≤ (d1 + d2) * (H : ℚ) / (P : ℚ) ^ 2 := by
    have hd1pos : 0 < d1 := by linarith only [hd1p]
    have hd2pos : 0 < d2 := by linarith only [hd2p]
    have hsq1 : (P : ℚ) ^ 2 ≤ x1 ^ 2 := pow_le_pow_left₀ hPq.le hx1p 2
    have hsq3 : (P : ℚ) ^ 2 ≤ x3 ^ 2 := pow_le_pow_left₀ hPq.le (by linarith only [hx1p, hd1pos, hd2pos]) 2
    have b1 : d2 * r1 / x1 ^ 2 ≤ d2 * (H : ℚ) / (P : ℚ) ^ 2 := by
      calc d2 * r1 / x1 ^ 2 ≤ d2 * (H : ℚ) / x1 ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr1u hd2pos.le) (sq_nonneg x1)
        _ ≤ d2 * (H : ℚ) / (P : ℚ) ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg hd2pos.le (Nat.cast_nonneg H)) (pow_pos hPq 2) hsq1
    have b3 : d1 * r3 / x3 ^ 2 ≤ d1 * (H : ℚ) / (P : ℚ) ^ 2 := by
      calc d1 * r3 / x3 ^ 2 ≤ d1 * (H : ℚ) / x3 ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr3u hd1pos.le) (sq_nonneg x3)
        _ ≤ d1 * (H : ℚ) / (P : ℚ) ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg hd1pos.le (Nat.cast_nonneg H)) (pow_pos hPq 2) hsq3
    have hadd : (d1 + d2) * (H : ℚ) / (P : ℚ) ^ 2 =
        d2 * (H : ℚ) / (P : ℚ) ^ 2 + d1 * (H : ℚ) / (P : ℚ) ^ 2 := by ring
    linarith only [b1, b3, hadd]
  have herr_lt_M : (d1 + d2) * (H : ℚ) / (P : ℚ) ^ 2 < (v : ℚ) * d1 * d2 * (d1 + d2) / (P : ℚ) ^ 4 := by
    have hd1pos : 0 < d1 := by linarith only [hd1p]
    have hd2pos : 0 < d2 := by linarith only [hd2p]
    have hpos : 0 < (v : ℚ) * d1 * d2 * (d1 + d2) / (P : ℚ) ^ 4 :=
      div_pos (mul_pos (mul_pos (mul_pos hvpos hd1pos) hd2pos) (add_pos hd1pos hd2pos)) (pow_pos hPq 4)
    have hrew : 3 * (v : ℚ) * d1 * d2 * (d1 + d2) / (16 * (P : ℚ) ^ 4) =
        (3 / 16 : ℚ) * ((v : ℚ) * d1 * d2 * (d1 + d2) / (P : ℚ) ^ 4) := by ring
    have hlt : 3 * (v : ℚ) * d1 * d2 * (d1 + d2) / (16 * (P : ℚ) ^ 4) <
        (v : ℚ) * d1 * d2 * (d1 + d2) / (P : ℚ) ^ 4 := by linarith only [hpos, hrew]
    exact lt_trans herr_lt_lo hlt
  have hI2_lt : (I2 : ℚ) < 4 * (v : ℚ) * d1 * d2 * (d1 + d2) / (P : ℚ) ^ 4 := by
    have hd1pos : 0 < d1 := by linarith only [hd1p]
    have hd2pos : 0 < d2 := by linarith only [hd2p]
    have hx2pos : 0 < x2 := by linarith only [hPq, hx1p, hd1pos]
    have hn2 : 0 < (d1 + d2) * r2 / x2 ^ 2 := div_pos (mul_pos (add_pos hd1pos hd2pos) hr2l) (pow_pos hx2pos 2)
    have h4 : 4 * (v : ℚ) * d1 * d2 * (d1 + d2) / (P : ℚ) ^ 4 =
        3 * (v : ℚ) * d1 * d2 * (d1 + d2) / (P : ℚ) ^ 4 + (v : ℚ) * d1 * d2 * (d1 + d2) / (P : ℚ) ^ 4 := by ring
    linarith only [hsplit, hM0_hi, herr_pos, herr_lt_M, hn2, h4]
  have hamgm : 4 * d1 * d2 ≤ (d1 + d2) ^ 2 := by nlinarith only [sq_nonneg (d1 - d2)]
  have h1lt : (1 : ℚ) < (v : ℚ) * (d1 + d2) ^ 3 / (P : ℚ) ^ 4 := by
    have hd1pos : 0 < d1 := by linarith only [hd1p]
    have hd2pos : 0 < d2 := by linarith only [hd2p]
    have h4le : 4 * (v : ℚ) * d1 * d2 * (d1 + d2) ≤ (v : ℚ) * (d1 + d2) ^ 3 := by
      have hl : 4 * (v : ℚ) * d1 * d2 * (d1 + d2) = (v : ℚ) * (d1 + d2) * (4 * d1 * d2) := by ring
      have hr : (v : ℚ) * (d1 + d2) ^ 3 = (v : ℚ) * (d1 + d2) * (d1 + d2) ^ 2 := by ring
      rw [hl, hr]
      exact mul_le_mul_of_nonneg_left hamgm (mul_nonneg hvpos.le (add_pos hd1pos hd2pos).le)
    have hle : 4 * (v : ℚ) * d1 * d2 * (d1 + d2) / (P : ℚ) ^ 4 ≤ (v : ℚ) * (d1 + d2) ^ 3 / (P : ℚ) ^ 4 :=
      div_le_div_of_nonneg_right h4le (pow_pos hPq 4).le
    linarith only [hI2_ge1, hI2_lt, hle]
  rw [one_lt_div (by positivity)] at h1lt
  have hsub : d1 + d2 = ((u3 - u1 : ℕ) : ℚ) := by
    dsimp [d1, d2, x1, x2, x3]
    rw [Nat.cast_sub (by omega)]
    ring
  rw [hsub] at h1lt
  exact_mod_cast h1lt

private noncomputable def multQ (v H m : ℕ) : ℕ :=
  if h : HasMult v H m then Classical.choose h else 0

private lemma multQ_spec {v H m : ℕ} (h : HasMult v H m) :
    v < m ^ 2 * multQ v H m ∧ m ^ 2 * multQ v H m ≤ v + H := by
  dsimp [multQ]
  rw [dif_pos h]
  exact Classical.choose_spec h

private noncomputable def padeK (v H d x : ℕ) : ℤ :=
  ((2 * x + 3 * d : ℕ) : ℤ) * (multQ v H (x + d) : ℤ) -
  ((2 * x - d : ℕ) : ℤ) * (multQ v H x : ℤ)

private lemma padeK_approx {v H P d x : ℕ}
    (hP : 0 < P) (hlo : P ≤ x) (hhi : x + d < 2 * P)
    (hw1 : HasMult v H x) (hw2 : HasMult v H (x + d)) :
    -(4 * (H : ℚ) / (P : ℚ)) < (padeK v H d x : ℚ) -
      (v : ℚ) * (d : ℚ) ^ 3 / ((x : ℚ) ^ 2 * ((x : ℚ) + (d : ℚ)) ^ 2) ∧
    (padeK v H d x : ℚ) -
      (v : ℚ) * (d : ℚ) ^ 3 / ((x : ℚ) ^ 2 * ((x : ℚ) + (d : ℚ)) ^ 2) <
      5 * (H : ℚ) / (P : ℚ) := by
  have h1 := multQ_spec hw1
  have h2 := multQ_spec hw2
  set q1 : ℕ := multQ v H x
  set q2 : ℕ := multQ v H (x + d)
  set xq : ℚ := (x : ℚ)
  set dq : ℚ := (d : ℚ)
  set r1 : ℚ := xq ^ 2 * (q1 : ℚ) - (v : ℚ)
  set r2 : ℚ := (xq + dq) ^ 2 * (q2 : ℚ) - (v : ℚ)
  have hPq : (0 : ℚ) < P := by exact_mod_cast hP
  have hxp : (P : ℚ) ≤ xq := by dsimp [xq]; exact_mod_cast hlo
  have hxd_lt : xq + dq < 2 * (P : ℚ) := by
    dsimp [xq, dq]
    have hq : ((x + d : ℕ) : ℚ) < ((2 * P : ℕ) : ℚ) := by exact_mod_cast hhi
    push_cast at hq
    exact hq
  have hd_nn : (0 : ℚ) ≤ dq := by positivity
  have hxne : xq ≠ 0 := by linarith
  have hxdne : xq + dq ≠ 0 := by linarith
  obtain ⟨hr1l, hr1u⟩ := rem_bounds h1.1 h1.2
  have h2r := rem_bounds h2.1 h2.2
  have hr2l : 0 < r2 := by dsimp [r2, xq, dq]; push_cast at h2r; exact h2r.1
  have hr2u : r2 ≤ H := by dsimp [r2, xq, dq]; push_cast at h2r; exact h2r.2
  have hq1e : (q1 : ℚ) = ((v : ℚ) + r1) / xq ^ 2 := by dsimp [r1]; field_simp; ring
  have hq2e : (q2 : ℚ) = ((v : ℚ) + r2) / (xq + dq) ^ 2 := by dsimp [r2]; field_simp; ring
  have hdle2x : d ≤ 2 * x := by omega
  have hKq : (padeK v H d x : ℚ) = (2 * xq + 3 * dq) * q2 - (2 * xq - dq) * q1 := by
    dsimp [padeK, q1, q2, xq, dq]
    push_cast
    rw [Nat.cast_sub hdle2x]
    push_cast
    ring
  have hdiff : (padeK v H d x : ℚ) - (v : ℚ) * dq ^ 3 / (xq ^ 2 * (xq + dq) ^ 2) =
      (2 * xq + 3 * dq) * r2 / (xq + dq) ^ 2 - (2 * xq - dq) * r1 / xq ^ 2 := by
    rw [hKq, hq1e, hq2e]
    have hid := padeK_inv_sq hxne hxdne
    have h1' : (2 * xq + 3 * dq) * (((v : ℚ) + r2) / (xq + dq) ^ 2) -
        (2 * xq - dq) * (((v : ℚ) + r1) / xq ^ 2) =
        (v : ℚ) * ((2 * xq + 3 * dq) / (xq + dq) ^ 2 - (2 * xq - dq) / xq ^ 2) +
        (2 * xq + 3 * dq) * r2 / (xq + dq) ^ 2 - (2 * xq - dq) * r1 / xq ^ 2 := by ring
    rw [h1', hid]
    ring
  rw [hdiff]
  have ht2_pos : 0 < (2 * xq + 3 * dq) * r2 / (xq + dq) ^ 2 := by positivity
  have h2xd_pos : 0 < 2 * xq - dq := by linarith
  have ht1_pos : 0 < (2 * xq - dq) * r1 / xq ^ 2 := by positivity
  have ht2_ub : (2 * xq + 3 * dq) * r2 / (xq + dq) ^ 2 < 5 * (H : ℚ) / (P : ℚ) := by
    have hnum : (2 * xq + 3 * dq) * r2 < 5 * (P : ℚ) * (H : ℚ) := by
      have ha : 2 * xq + 3 * dq < 5 * (P : ℚ) := by linarith
      have hHpos : (0 : ℚ) < H := by linarith
      calc
        (2 * xq + 3 * dq) * r2 ≤ (2 * xq + 3 * dq) * (H : ℚ) :=
          mul_le_mul_of_nonneg_left hr2u (by positivity)
        _ < (5 * (P : ℚ)) * (H : ℚ) := mul_lt_mul_of_pos_right ha hHpos
    have hden : (P : ℚ) ^ 2 ≤ (xq + dq) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc
      (2 * xq + 3 * dq) * r2 / (xq + dq) ^ 2
          ≤ (2 * xq + 3 * dq) * r2 / (P : ℚ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ < 5 * (P : ℚ) * (H : ℚ) / (P : ℚ) ^ 2 := div_lt_div_of_pos_right hnum (by positivity)
      _ = 5 * (H : ℚ) / (P : ℚ) := by field_simp
  have ht1_ub : (2 * xq - dq) * r1 / xq ^ 2 < 4 * (H : ℚ) / (P : ℚ) := by
    have hnum : (2 * xq - dq) * r1 < 4 * (P : ℚ) * (H : ℚ) := by
      have ha : 2 * xq - dq < 4 * (P : ℚ) := by linarith
      have hHpos : (0 : ℚ) < H := by linarith
      calc
        (2 * xq - dq) * r1 ≤ (2 * xq - dq) * (H : ℚ) :=
          mul_le_mul_of_nonneg_left hr1u h2xd_pos.le
        _ < (4 * (P : ℚ)) * (H : ℚ) := mul_lt_mul_of_pos_right ha hHpos
    have hden : (P : ℚ) ^ 2 ≤ xq ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hnum_nn : 0 ≤ (2 * xq - dq) * r1 := mul_nonneg h2xd_pos.le hr1l.le
    calc
      (2 * xq - dq) * r1 / xq ^ 2
          ≤ (2 * xq - dq) * r1 / (P : ℚ) ^ 2 :=
            div_le_div_of_nonneg_left hnum_nn (by positivity) hden
      _ < 4 * (P : ℚ) * (H : ℚ) / (P : ℚ) ^ 2 := div_lt_div_of_pos_right hnum (by positivity)
      _ = 4 * (H : ℚ) / (P : ℚ) := by field_simp
  constructor <;> linarith

private lemma padeK_range {v H P d x : ℕ}
    (hPlo : 2 ^ 9 * H ≤ P) (hP : 0 < P) (hlo : P ≤ x) (hhi : x + d < 2 * P)
    (hw1 : HasMult v H x) (hw2 : HasMult v H (x + d)) :
    0 ≤ padeK v H d x ∧ (padeK v H d x).toNat < (v * d ^ 3) / P ^ 4 + 2 := by
  obtain ⟨hap1, hap2⟩ := padeK_approx hP hlo hhi hw1 hw2
  have hPq : (0 : ℚ) < P := by exact_mod_cast hP
  have hHP : (H : ℚ) / (P : ℚ) ≤ 1 / 512 := by
    rw [div_le_div_iff₀ hPq (by norm_num : (0 : ℚ) < 512)]
    have : 512 * (H : ℚ) ≤ (P : ℚ) := by exact_mod_cast hPlo
    linarith
  have h4HP : 4 * (H : ℚ) / (P : ℚ) ≤ 4 / 512 := by
    have : 4 * (H : ℚ) / (P : ℚ) = 4 * ((H : ℚ) / (P : ℚ)) := by ring
    linarith
  have h5HP : 5 * (H : ℚ) / (P : ℚ) ≤ 5 / 512 := by
    have : 5 * (H : ℚ) / (P : ℚ) = 5 * ((H : ℚ) / (P : ℚ)) := by ring
    linarith
  have hmain_nn : 0 ≤ (v : ℚ) * (d : ℚ) ^ 3 / ((x : ℚ) ^ 2 * ((x : ℚ) + (d : ℚ)) ^ 2) := by positivity
  have hgt_m1 : (-1 : ℚ) < (padeK v H d x : ℚ) := by linarith
  have hge0 : (0 : ℤ) ≤ padeK v H d x := by
    have : (-1 : ℤ) < padeK v H d x := by exact_mod_cast hgt_m1
    omega
  refine ⟨hge0, ?_⟩
  have hmain_le : (v : ℚ) * (d : ℚ) ^ 3 / ((x : ℚ) ^ 2 * ((x : ℚ) + (d : ℚ)) ^ 2) ≤
      (v : ℚ) * (d : ℚ) ^ 3 / (P : ℚ) ^ 4 := by
    have hden : (P : ℚ) ^ 4 ≤ (x : ℚ) ^ 2 * ((x : ℚ) + (d : ℚ)) ^ 2 := by
      have hxp : (P : ℚ) ≤ (x : ℚ) := by exact_mod_cast hlo
      have hd0 : (0 : ℚ) ≤ (d : ℚ) := by positivity
      have a1 : (P : ℚ) ^ 2 ≤ (x : ℚ) ^ 2 := pow_le_pow_left₀ (by positivity) hxp 2
      have a2 : (P : ℚ) ^ 2 ≤ ((x : ℚ) + (d : ℚ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have : (P : ℚ) ^ 4 = (P : ℚ) ^ 2 * (P : ℚ) ^ 2 := by ring
      rw [this]
      exact mul_le_mul a1 a2 (by positivity) (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hdiv_lt : (v : ℚ) * (d : ℚ) ^ 3 / (P : ℚ) ^ 4 < ((v * d ^ 3) / P ^ 4 : ℕ) + 1 := by
    rw [div_lt_iff₀ (by positivity)]
    have hnat : v * d ^ 3 < ((v * d ^ 3) / P ^ 4 + 1) * P ^ 4 := by
      have := Nat.lt_div_mul_add (a := v * d ^ 3) (b := P ^ 4) (by positivity)
      linarith
    have hq : ((v * d ^ 3 : ℕ) : ℚ) < (((v * d ^ 3) / P ^ 4 + 1 : ℕ) : ℚ) * (P : ℚ) ^ 4 := by
      exact_mod_cast hnat
    push_cast at hq ⊢
    exact hq
  have hKlt : (padeK v H d x : ℚ) < (((v * d ^ 3) / P ^ 4 : ℕ) : ℚ) + 2 := by
    linarith only [hap2, h5HP, hmain_le, hdiv_lt]
  have hKltZ : padeK v H d x < (((v * d ^ 3) / P ^ 4 + 2 : ℕ) : ℤ) := by
    have hcast : ((((v * d ^ 3) / P ^ 4 + 2 : ℕ) : ℤ) : ℚ) = (((v * d ^ 3) / P ^ 4 : ℕ) : ℚ) + 2 := by
      rw [Int.cast_natCast, Nat.cast_add, Nat.cast_ofNat]
    have hKlt' : (padeK v H d x : ℚ) < ((((v * d ^ 3) / P ^ 4 + 2 : ℕ) : ℤ) : ℚ) := by
      linarith only [hKlt, hcast]
    exact Int.cast_lt.mp hKlt'
  omega

private lemma padeK_same_span {v H P d x1 x2 : ℕ}
    (hP : 0 < P) (hlo : P ≤ x1) (h12 : x1 < x2) (hhi : x2 + d < 2 * P)
    (hw1 : HasMult v H x1) (hw1d : HasMult v H (x1 + d))
    (hw2 : HasMult v H x2) (hw2d : HasMult v H (x2 + d))
    (hsame : padeK v H d x1 = padeK v H d x2) :
    v * d ^ 3 * (x2 - x1) < 576 * H * P ^ 4 := by
  obtain ⟨ha1l, ha1u⟩ := padeK_approx hP hlo (by omega) hw1 hw1d
  obtain ⟨ha2l, ha2u⟩ := padeK_approx hP (by omega) hhi hw2 hw2d
  rw [hsame] at ha1l ha1u
  have hdiff_lt :
      (v : ℚ) * (d : ℚ) ^ 3 / ((x1 : ℚ) ^ 2 * ((x1 : ℚ) + (d : ℚ)) ^ 2) -
      (v : ℚ) * (d : ℚ) ^ 3 / ((x2 : ℚ) ^ 2 * ((x2 : ℚ) + (d : ℚ)) ^ 2) <
      9 * (H : ℚ) / (P : ℚ) := by
    have h9 : 4 * (H : ℚ) / (P : ℚ) + 5 * (H : ℚ) / (P : ℚ) = 9 * (H : ℚ) / (P : ℚ) := by ring
    linarith
  set a : ℚ := (x1 : ℚ) * ((x1 : ℚ) + (d : ℚ))
  set b : ℚ := (x2 : ℚ) * ((x2 : ℚ) + (d : ℚ))
  have hPq : (0 : ℚ) < P := by exact_mod_cast hP
  have hx1q : (P : ℚ) ≤ (x1 : ℚ) := by exact_mod_cast hlo
  have hx12q : (x1 : ℚ) < (x2 : ℚ) := by exact_mod_cast h12
  have hx2dq : (x2 : ℚ) + (d : ℚ) < 2 * (P : ℚ) := by
    have hq : ((x2 + d : ℕ) : ℚ) < ((2 * P : ℕ) : ℚ) := by exact_mod_cast hhi
    push_cast at hq
    exact hq
  have hd0 : (0 : ℚ) ≤ (d : ℚ) := by positivity
  have hap : (P : ℚ) ^ 2 ≤ a := by dsimp [a]; nlinarith
  have hbp : (P : ℚ) ^ 2 ≤ b := by dsimp [b]; nlinarith
  have hapos : 0 < a := lt_of_lt_of_le (by positivity) hap
  have hbpos : 0 < b := lt_of_lt_of_le (by positivity) hbp
  have ha_lt : a < 4 * (P : ℚ) ^ 2 := by dsimp [a]; nlinarith
  have hb_lt : b < 4 * (P : ℚ) ^ 2 := by dsimp [b]; nlinarith
  have hba : 2 * (P : ℚ) * ((x2 : ℚ) - (x1 : ℚ)) ≤ b - a := by
    have : b - a = ((x2 : ℚ) - (x1 : ℚ)) * ((x1 : ℚ) + (x2 : ℚ) + (d : ℚ)) := by dsimp [a, b]; ring
    rw [this]
    nlinarith
  have hx21_pos : 0 < (x2 : ℚ) - (x1 : ℚ) := sub_pos.mpr hx12q
  have hb2a2 : 4 * (P : ℚ) ^ 3 * ((x2 : ℚ) - (x1 : ℚ)) ≤ b ^ 2 - a ^ 2 := by
    have hfac : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
    rw [hfac]
    have hsum : 2 * (P : ℚ) ^ 2 ≤ b + a := by linarith
    have hba0 : 0 ≤ b - a := le_trans (by positivity) hba
    calc
      4 * (P : ℚ) ^ 3 * ((x2 : ℚ) - (x1 : ℚ))
          = (2 * (P : ℚ) * ((x2 : ℚ) - (x1 : ℚ))) * (2 * (P : ℚ) ^ 2) := by ring
      _ ≤ (b - a) * (b + a) := mul_le_mul hba hsum (by positivity) hba0
  have ha2b2 : a ^ 2 * b ^ 2 < 256 * (P : ℚ) ^ 8 := by
    have h1 : a ^ 2 < 16 * (P : ℚ) ^ 4 := by nlinarith
    have h2 : b ^ 2 < 16 * (P : ℚ) ^ 4 := by nlinarith
    nlinarith
  have hlb : (v : ℚ) * (d : ℚ) ^ 3 * ((x2 : ℚ) - (x1 : ℚ)) / (64 * (P : ℚ) ^ 5) ≤
      (v : ℚ) * (d : ℚ) ^ 3 / a ^ 2 - (v : ℚ) * (d : ℚ) ^ 3 / b ^ 2 := by
    have hrew : (v : ℚ) * (d : ℚ) ^ 3 / a ^ 2 - (v : ℚ) * (d : ℚ) ^ 3 / b ^ 2 =
        (v : ℚ) * (d : ℚ) ^ 3 * (b ^ 2 - a ^ 2) / (a ^ 2 * b ^ 2) := by
      have ha0 : a ≠ 0 := hapos.ne'
      have hb0 : b ≠ 0 := hbpos.ne'
      field_simp
    rw [hrew]
    have h4p3 : 0 ≤ 4 * (P : ℚ) ^ 3 * ((x2 : ℚ) - (x1 : ℚ)) := by positivity
    have hb2a2_nn : 0 ≤ b ^ 2 - a ^ 2 := le_trans h4p3 hb2a2
    calc
      (v : ℚ) * (d : ℚ) ^ 3 * ((x2 : ℚ) - (x1 : ℚ)) / (64 * (P : ℚ) ^ 5)
          = (v : ℚ) * (d : ℚ) ^ 3 * (4 * (P : ℚ) ^ 3 * ((x2 : ℚ) - (x1 : ℚ))) / (256 * (P : ℚ) ^ 8) := by
            field_simp; ring
      _ ≤ (v : ℚ) * (d : ℚ) ^ 3 * (b ^ 2 - a ^ 2) / (256 * (P : ℚ) ^ 8) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb2a2 (by positivity)) (by positivity)
      _ ≤ (v : ℚ) * (d : ℚ) ^ 3 * (b ^ 2 - a ^ 2) / (a ^ 2 * b ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) ha2b2.le
  have hrew_ab : (x1 : ℚ) ^ 2 * ((x1 : ℚ) + (d : ℚ)) ^ 2 = a ^ 2 ∧
      (x2 : ℚ) ^ 2 * ((x2 : ℚ) + (d : ℚ)) ^ 2 = b ^ 2 := by
    constructor <;> (dsimp [a, b]; ring)
  rw [hrew_ab.1, hrew_ab.2] at hdiff_lt
  have hcomb : (v : ℚ) * (d : ℚ) ^ 3 * ((x2 : ℚ) - (x1 : ℚ)) / (64 * (P : ℚ) ^ 5) <
      9 * (H : ℚ) / (P : ℚ) := lt_of_le_of_lt hlb hdiff_lt
  rw [div_lt_div_iff₀ (by positivity) hPq] at hcomb
  have hcomb2 : (v : ℚ) * (d : ℚ) ^ 3 * ((x2 : ℚ) - (x1 : ℚ)) * (P : ℚ) <
      (576 * (H : ℚ) * (P : ℚ) ^ 4) * (P : ℚ) := by linarith
  have hcomb3 : (v : ℚ) * (d : ℚ) ^ 3 * ((x2 : ℚ) - (x1 : ℚ)) < 576 * (H : ℚ) * (P : ℚ) ^ 4 :=
    lt_of_mul_lt_mul_right hcomb2 hPq.le
  have hsub : (x2 : ℚ) - (x1 : ℚ) = ((x2 - x1 : ℕ) : ℚ) := (Nat.cast_sub h12.le).symm
  rw [hsub] at hcomb3
  exact_mod_cast hcomb3

private lemma inv_quad_diff_bounds {P a b c d : ℚ}
    (hP : 0 < P) (hd : 0 < d)
    (ha : P ≤ a) (hb : P ≤ b) (hc : P ≤ c)
    (had : a + d < 2 * P) (hbd : b + d < 2 * P) (hcd : c + d < 2 * P) :
    d / (8 * P ^ 5) < 1 / (a ^ 2 * b * c) - 1 / ((a + d) ^ 2 * (b + d) * (c + d)) ∧
    1 / (a ^ 2 * b * c) - 1 / ((a + d) ^ 2 * (b + d) * (c + d)) ≤ 32 * d / P ^ 5 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have had0 : 0 < a + d := by linarith
  have hbd0 : 0 < b + d := by linarith
  have hcd0 : 0 < c + d := by linarith
  have hrew : 1 / (a ^ 2 * b * c) - 1 / ((a + d) ^ 2 * (b + d) * (c + d)) =
      ((a + d) ^ 2 * (b + d) * (c + d) - a ^ 2 * b * c) /
      (a ^ 2 * b * c * ((a + d) ^ 2 * (b + d) * (c + d))) := by
    field_simp
  rw [hrew]
  constructor
  · have hnum : d * (a ^ 2 * b + a ^ 2 * c + 2 * a * b * c) <
        (a + d) ^ 2 * (b + d) * (c + d) - a ^ 2 * b * c := by
      have hexp : (a + d) ^ 2 * (b + d) * (c + d) - a ^ 2 * b * c -
          d * (a ^ 2 * b + a ^ 2 * c + 2 * a * b * c) =
          d ^ 2 * (a ^ 2 + 2 * a * b + 2 * a * c + b * c) +
          d ^ 3 * (2 * a + b + c) + d ^ 4 := by ring
      have hpos : 0 < d ^ 2 * (a ^ 2 + 2 * a * b + 2 * a * c + b * c) +
          d ^ 3 * (2 * a + b + c) + d ^ 4 := by positivity
      linarith
    have hdiv1 : d * (1 / c + 1 / b + 2 / a) / ((a + d) ^ 2 * (b + d) * (c + d)) <
        ((a + d) ^ 2 * (b + d) * (c + d) - a ^ 2 * b * c) /
        (a ^ 2 * b * c * ((a + d) ^ 2 * (b + d) * (c + d))) := by
      have heq : d * (1 / c + 1 / b + 2 / a) / ((a + d) ^ 2 * (b + d) * (c + d)) =
          d * (a ^ 2 * b + a ^ 2 * c + 2 * a * b * c) /
          (a ^ 2 * b * c * ((a + d) ^ 2 * (b + d) * (c + d))) := by
        field_simp
      rw [heq]
      exact div_lt_div_of_pos_right hnum (by positivity)
    have hsum : 2 / P < 1 / c + 1 / b + 2 / a := by
      have s1 : 1 / (2 * P) < 1 / c := one_div_lt_one_div_of_lt hc0 (by linarith)
      have s2 : 1 / (2 * P) < 1 / b := one_div_lt_one_div_of_lt hb0 (by linarith)
      have s3 : 1 / (2 * P) < 1 / a := one_div_lt_one_div_of_lt ha0 (by linarith)
      have h2a : 2 / a = 2 * (1 / a) := by ring
      have h2p : 2 / P = 4 * (1 / (2 * P)) := by ring
      linarith
    have hden : (a + d) ^ 2 * (b + d) * (c + d) < 16 * P ^ 4 := by
      have : 16 * P ^ 4 = (2 * P) ^ 2 * (2 * P) * (2 * P) := by ring
      rw [this]
      have hsq : (a + d) ^ 2 < (2 * P) ^ 2 := by nlinarith
      gcongr
    have hdiv2 : d / (8 * P ^ 5) < d * (1 / c + 1 / b + 2 / a) / ((a + d) ^ 2 * (b + d) * (c + d)) := by
      calc
        d / (8 * P ^ 5) = d * (2 / P) / (16 * P ^ 4) := by field_simp; ring
        _ < d * (1 / c + 1 / b + 2 / a) / (16 * P ^ 4) :=
              div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsum hd) (by positivity)
        _ < d * (1 / c + 1 / b + 2 / a) / ((a + d) ^ 2 * (b + d) * (c + d)) :=
              div_lt_div_of_pos_left (by positivity) (by positivity) hden
    exact lt_trans hdiv2 hdiv1
  · have hnum : (a + d) ^ 2 * (b + d) * (c + d) - a ^ 2 * b * c ≤ 32 * P ^ 3 * d := by
      have htel : (a + d) ^ 2 * (b + d) * (c + d) - a ^ 2 * b * c =
          d * ((2 * a + d) * (b + d) * (c + d) + a ^ 2 * (c + d) + a ^ 2 * b) := by ring
      rw [htel]
      have p1 : (2 * a + d) * (b + d) * (c + d) ≤ 16 * P ^ 3 := by
        have h1 : 2 * a + d ≤ 4 * P := by linarith
        have h2 : (2 * a + d) * (b + d) ≤ (4 * P) * (2 * P) :=
          mul_le_mul h1 hbd.le (by linarith) (by positivity)
        have h3 : (2 * a + d) * (b + d) * (c + d) ≤ (4 * P) * (2 * P) * (2 * P) :=
          mul_le_mul h2 hcd.le (by linarith) (by positivity)
        linarith only [h3, show (4 * P) * (2 * P) * (2 * P) = 16 * P ^ 3 by ring]
      have p2 : a ^ 2 * (c + d) ≤ 8 * P ^ 3 := by
        have : a ^ 2 ≤ 4 * P ^ 2 := by nlinarith
        nlinarith
      have p3 : a ^ 2 * b ≤ 8 * P ^ 3 := by
        have : a ^ 2 ≤ 4 * P ^ 2 := by nlinarith
        nlinarith
      nlinarith
    have hden : P ^ 8 ≤ a ^ 2 * b * c * ((a + d) ^ 2 * (b + d) * (c + d)) := by
      have h1 : P ^ 4 ≤ a ^ 2 * b * c := by
        have : P ^ 4 = P ^ 2 * P * P := by ring
        rw [this]
        have : P ^ 2 ≤ a ^ 2 := by nlinarith
        gcongr
      have h2 : P ^ 4 ≤ (a + d) ^ 2 * (b + d) * (c + d) := by
        have : P ^ 4 = P ^ 2 * P * P := by ring
        rw [this]
        have : P ^ 2 ≤ (a + d) ^ 2 := by nlinarith
        gcongr <;> linarith
      have : P ^ 8 = P ^ 4 * P ^ 4 := by ring
      rw [this]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    calc
      ((a + d) ^ 2 * (b + d) * (c + d) - a ^ 2 * b * c) /
          (a ^ 2 * b * c * ((a + d) ^ 2 * (b + d) * (c + d)))
          ≤ (32 * P ^ 3 * d) / (a ^ 2 * b * c * ((a + d) ^ 2 * (b + d) * (c + d))) :=
            div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (32 * P ^ 3 * d) / P ^ 8 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 32 * d / P ^ 5 := by field_simp

private def phi3 (u w z : ℚ) : ℚ :=
  1 / (u ^ 2 * w * z) + 1 / (u * w ^ 2 * z) + 1 / (u * w * z ^ 2)

private lemma phi3_diff_bounds {P d a1 a2 a3 : ℚ}
    (hP : 0 < P) (hd : 0 < d)
    (ha1 : P ≤ a1) (ha2 : P ≤ a2) (ha3 : P ≤ a3)
    (ha1d : a1 + d < 2 * P) (ha2d : a2 + d < 2 * P) (ha3d : a3 + d < 2 * P) :
    3 * d / (8 * P ^ 5) < phi3 a1 a2 a3 - phi3 (a1 + d) (a2 + d) (a3 + d) ∧
    phi3 a1 a2 a3 - phi3 (a1 + d) (a2 + d) (a3 + d) ≤ 96 * d / P ^ 5 := by
  have hb1 := inv_quad_diff_bounds hP hd ha1 ha2 ha3 ha1d ha2d ha3d
  have hb2 := inv_quad_diff_bounds hP hd ha2 ha1 ha3 ha2d ha1d ha3d
  have hb3 := inv_quad_diff_bounds hP hd ha3 ha1 ha2 ha3d ha1d ha2d
  have hre : phi3 a1 a2 a3 - phi3 (a1 + d) (a2 + d) (a3 + d) =
      (1 / (a1 ^ 2 * a2 * a3) - 1 / ((a1 + d) ^ 2 * (a2 + d) * (a3 + d))) +
      (1 / (a2 ^ 2 * a1 * a3) - 1 / ((a2 + d) ^ 2 * (a1 + d) * (a3 + d))) +
      (1 / (a3 ^ 2 * a1 * a2) - 1 / ((a3 + d) ^ 2 * (a1 + d) * (a2 + d))) := by
    dsimp [phi3]; ring
  rw [hre]
  constructor
  · have h3 : 3 * d / (8 * P ^ 5) = d / (8 * P ^ 5) + d / (8 * P ^ 5) + d / (8 * P ^ 5) := by ring
    linarith only [hb1.1, hb2.1, hb3.1, h3]
  · have h96 : 96 * d / P ^ 5 = 32 * d / P ^ 5 + 32 * d / P ^ 5 + 32 * d / P ^ 5 := by ring
    linarith only [hb1.2, hb2.2, hb3.2, h96]

private lemma I2d_split_eq {v a1 a2 a3 d q1 q1d q2 q2d q3 q3d : ℚ}
    (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0)
    (ha1d : a1 + d ≠ 0) (ha2d : a2 + d ≠ 0) (ha3d : a3 + d ≠ 0) :
    ((a3 - a2) * q1 - (a3 - a1) * q2 + (a2 - a1) * q3) -
    ((a3 - a2) * q1d - (a3 - a1) * q2d + (a2 - a1) * q3d) =
    v * (a2 - a1) * (a3 - a2) * (a3 - a1) * (phi3 a1 a2 a3 - phi3 (a1 + d) (a2 + d) (a3 + d)) +
    ((a3 - a2) * ((a1 ^ 2 * q1 - v) / a1 ^ 2 - ((a1 + d) ^ 2 * q1d - v) / (a1 + d) ^ 2) -
     (a3 - a1) * ((a2 ^ 2 * q2 - v) / a2 ^ 2 - ((a2 + d) ^ 2 * q2d - v) / (a2 + d) ^ 2) +
     (a2 - a1) * ((a3 ^ 2 * q3 - v) / a3 ^ 2 - ((a3 + d) ^ 2 * q3d - v) / (a3 + d) ^ 2)) := by
  have hq1e : q1 = v / a1 ^ 2 + (a1 ^ 2 * q1 - v) / a1 ^ 2 := by field_simp; ring
  have hq2e : q2 = v / a2 ^ 2 + (a2 ^ 2 * q2 - v) / a2 ^ 2 := by field_simp; ring
  have hq3e : q3 = v / a3 ^ 2 + (a3 ^ 2 * q3 - v) / a3 ^ 2 := by field_simp; ring
  have hq1de : q1d = v / (a1 + d) ^ 2 + ((a1 + d) ^ 2 * q1d - v) / (a1 + d) ^ 2 := by field_simp; ring
  have hq2de : q2d = v / (a2 + d) ^ 2 + ((a2 + d) ^ 2 * q2d - v) / (a2 + d) ^ 2 := by field_simp; ring
  have hq3de : q3d = v / (a3 + d) ^ 2 + ((a3 + d) ^ 2 * q3d - v) / (a3 + d) ^ 2 := by field_simp; ring
  have id1 := divdiff2_inv_sq ha1 ha2 ha3
  have id2 := divdiff2_inv_sq ha1d ha2d ha3d
  have hphi1 : (1 / a1 + 1 / a2 + 1 / a3) / (a1 * a2 * a3) = phi3 a1 a2 a3 := by
    dsimp [phi3]; field_simp
  have hphi2 : (1 / (a1 + d) + 1 / (a2 + d) + 1 / (a3 + d)) /
      ((a1 + d) * (a2 + d) * (a3 + d)) = phi3 (a1 + d) (a2 + d) (a3 + d) := by
    dsimp [phi3]; field_simp
  conv_lhs => rw [hq1e, hq2e, hq3e, hq1de, hq2de, hq3de]
  have hre1 :
      ((a3 - a2) * (v / a1 ^ 2 + (a1 ^ 2 * q1 - v) / a1 ^ 2) -
       (a3 - a1) * (v / a2 ^ 2 + (a2 ^ 2 * q2 - v) / a2 ^ 2) +
       (a2 - a1) * (v / a3 ^ 2 + (a3 ^ 2 * q3 - v) / a3 ^ 2)) -
      ((a3 - a2) * (v / (a1 + d) ^ 2 + ((a1 + d) ^ 2 * q1d - v) / (a1 + d) ^ 2) -
       (a3 - a1) * (v / (a2 + d) ^ 2 + ((a2 + d) ^ 2 * q2d - v) / (a2 + d) ^ 2) +
       (a2 - a1) * (v / (a3 + d) ^ 2 + ((a3 + d) ^ 2 * q3d - v) / (a3 + d) ^ 2)) =
      v * ((a3 - a2) / a1 ^ 2 - (a3 - a1) / a2 ^ 2 + (a2 - a1) / a3 ^ 2) -
      v * (((a3 + d) - (a2 + d)) / (a1 + d) ^ 2 -
        ((a3 + d) - (a1 + d)) / (a2 + d) ^ 2 +
        ((a2 + d) - (a1 + d)) / (a3 + d) ^ 2) +
      ((a3 - a2) * ((a1 ^ 2 * q1 - v) / a1 ^ 2 - ((a1 + d) ^ 2 * q1d - v) / (a1 + d) ^ 2) -
       (a3 - a1) * ((a2 ^ 2 * q2 - v) / a2 ^ 2 - ((a2 + d) ^ 2 * q2d - v) / (a2 + d) ^ 2) +
       (a2 - a1) * ((a3 ^ 2 * q3 - v) / a3 ^ 2 - ((a3 + d) ^ 2 * q3d - v) / (a3 + d) ^ 2)) := by
    ring
  rw [hre1, id1, id2]
  have hm1 : (a2 - a1) * (a3 - a2) * (a3 - a1) * (1 / a1 + 1 / a2 + 1 / a3) / (a1 * a2 * a3) =
      (a2 - a1) * (a3 - a2) * (a3 - a1) * phi3 a1 a2 a3 := by
    rw [← hphi1]; ring
  have hm2 : ((a2 + d) - (a1 + d)) * ((a3 + d) - (a2 + d)) * ((a3 + d) - (a1 + d)) *
      (1 / (a1 + d) + 1 / (a2 + d) + 1 / (a3 + d)) /
      ((a1 + d) * (a2 + d) * (a3 + d)) =
      (a2 - a1) * (a3 - a2) * (a3 - a1) * phi3 (a1 + d) (a2 + d) (a3 + d) := by
    rw [← hphi2]; ring
  rw [hm1, hm2]; ring

private lemma I2d_gap_lower {v H P d x1 x2 x3 : ℕ}
    (hP : 0 < P) (hd : 1 ≤ d) (hPlo : 2 ^ 9 * H ≤ P) (hvd : P ^ 4 < 8 * v * d ^ 3)
    (hlo : P ≤ x1) (hg1 : d ≤ x2 - x1) (hg2 : d ≤ x3 - x2) (hhi : x3 + d < 2 * P)
    (hw1 : HasMult v H x1) (hw1d : HasMult v H (x1 + d))
    (hw2 : HasMult v H x2) (hw2d : HasMult v H (x2 + d))
    (hw3 : HasMult v H x3) (hw3d : HasMult v H (x3 + d)) :
    P ^ 5 ≤ 48 * v * d * (x3 - x1) ^ 3 := by
  have hx12 : x1 < x2 := by omega
  have hx23 : x2 < x3 := by omega
  set q1 : ℕ := multQ v H x1
  set q1d : ℕ := multQ v H (x1 + d)
  set q2 : ℕ := multQ v H x2
  set q2d : ℕ := multQ v H (x2 + d)
  set q3 : ℕ := multQ v H x3
  set q3d : ℕ := multQ v H (x3 + d)
  have h1 := multQ_spec hw1
  have h1d := multQ_spec hw1d
  have h2 := multQ_spec hw2
  have h2d := multQ_spec hw2d
  have h3 := multQ_spec hw3
  have h3d := multQ_spec hw3d
  set a1 : ℚ := (x1 : ℚ)
  set a2 : ℚ := (x2 : ℚ)
  set a3 : ℚ := (x3 : ℚ)
  set dq : ℚ := (d : ℚ)
  set h1q : ℚ := a2 - a1
  set h2q : ℚ := a3 - a2
  have hPq : (0 : ℚ) < P := by exact_mod_cast hP
  have hdq : (0 : ℚ) < dq := by dsimp [dq]; exact_mod_cast (show 0 < d by omega)
  have hh1d : dq ≤ h1q := by
    have h : x1 + d ≤ x2 := by omega
    have hq : (x1 : ℚ) + (d : ℚ) ≤ (x2 : ℚ) := by exact_mod_cast h
    dsimp [dq, h1q, a1, a2]; linarith only [hq]
  have hh2d : dq ≤ h2q := by
    have h : x2 + d ≤ x3 := by omega
    have hq : (x2 : ℚ) + (d : ℚ) ≤ (x3 : ℚ) := by exact_mod_cast h
    dsimp [dq, h2q, a2, a3]; linarith only [hq]
  have hvpos : (0 : ℚ) < v := by
    have hvnat : 0 < v := by
      by_contra h0
      have hv0 : v = 0 := by omega
      rw [hv0] at hvd
      simp at hvd
    exact_mod_cast hvnat
  let y1 : ℤ := (q1 : ℤ) - (q1d : ℤ)
  let y2 : ℤ := (q2 : ℤ) - (q2d : ℤ)
  let y3 : ℤ := (q3 : ℤ) - (q3d : ℤ)
  let I2d : ℤ := ((x3 - x2 : ℕ) : ℤ) * y1 - ((x3 - x1 : ℕ) : ℤ) * y2 + ((x2 - x1 : ℕ) : ℤ) * y3
  have hI2dq : (I2d : ℚ) =
      ((a3 - a2) * q1 - (a3 - a1) * q2 + (a2 - a1) * q3) -
      ((a3 - a2) * q1d - (a3 - a1) * q2d + (a2 - a1) * q3d) := by
    dsimp [I2d, y1, y2, y3, a1, a2, a3]
    push_cast
    rw [Nat.cast_sub hx23.le, Nat.cast_sub (by omega), Nat.cast_sub hx12.le]
    ring
  have h_eta : ∀ (u q : ℕ), P ≤ u → v < u ^ 2 * q → u ^ 2 * q ≤ v + H →
      0 < ((u : ℚ) ^ 2 * (q : ℚ) - (v : ℚ)) / (u : ℚ) ^ 2 ∧
      ((u : ℚ) ^ 2 * (q : ℚ) - (v : ℚ)) / (u : ℚ) ^ 2 ≤ (H : ℚ) / (P : ℚ) ^ 2 := by
    intro u q hu hql hqu
    have huq : (P : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
    have hupos : (0 : ℚ) < (u : ℚ) := lt_of_lt_of_le hPq huq
    obtain ⟨hrp, hru⟩ := rem_bounds hql hqu
    refine ⟨div_pos hrp (pow_pos hupos 2), ?_⟩
    have hsq : (P : ℚ) ^ 2 ≤ (u : ℚ) ^ 2 := pow_le_pow_left₀ hPq.le huq 2
    calc
      ((u : ℚ) ^ 2 * (q : ℚ) - (v : ℚ)) / (u : ℚ) ^ 2 ≤ (H : ℚ) / (u : ℚ) ^ 2 :=
        div_le_div_of_nonneg_right hru (sq_nonneg _)
      _ ≤ (H : ℚ) / (P : ℚ) ^ 2 := div_le_div_of_nonneg_left (Nat.cast_nonneg H) (pow_pos hPq 2) hsq
  have he1 := h_eta x1 q1 hlo h1.1 h1.2
  have he1d := h_eta (x1 + d) q1d (by omega) h1d.1 h1d.2
  have he2 := h_eta x2 q2 (by omega) h2.1 h2.2
  have he2d := h_eta (x2 + d) q2d (by omega) h2d.1 h2d.2
  have he3 := h_eta x3 q3 (by omega) h3.1 h3.2
  have he3d := h_eta (x3 + d) q3d (by omega) h3d.1 h3d.2
  set e1 : ℚ := (a1 ^ 2 * (q1 : ℚ) - (v : ℚ)) / a1 ^ 2 - ((a1 + dq) ^ 2 * (q1d : ℚ) - (v : ℚ)) / (a1 + dq) ^ 2
  set e2 : ℚ := (a2 ^ 2 * (q2 : ℚ) - (v : ℚ)) / a2 ^ 2 - ((a2 + dq) ^ 2 * (q2d : ℚ) - (v : ℚ)) / (a2 + dq) ^ 2
  set e3 : ℚ := (a3 ^ 2 * (q3 : ℚ) - (v : ℚ)) / a3 ^ 2 - ((a3 + dq) ^ 2 * (q3d : ℚ) - (v : ℚ)) / (a3 + dq) ^ 2
  have hae1 : |e1| ≤ (H : ℚ) / (P : ℚ) ^ 2 := by
    rw [abs_le]; dsimp [e1, a1, dq]; push_cast at he1d
    constructor <;> linarith only [he1.1, he1.2, he1d.1, he1d.2]
  have hae2 : |e2| ≤ (H : ℚ) / (P : ℚ) ^ 2 := by
    rw [abs_le]; dsimp [e2, a2, dq]; push_cast at he2d
    constructor <;> linarith only [he2.1, he2.2, he2d.1, he2d.2]
  have hae3 : |e3| ≤ (H : ℚ) / (P : ℚ) ^ 2 := by
    rw [abs_le]; dsimp [e3, a3, dq]; push_cast at he3d
    constructor <;> linarith only [he3.1, he3.2, he3d.1, he3d.2]
  have ha1p : (P : ℚ) ≤ a1 := by dsimp [a1]; exact_mod_cast hlo
  have hh1pos : 0 < h1q := lt_of_lt_of_le hdq hh1d
  have hh2pos : 0 < h2q := lt_of_lt_of_le hdq hh2d
  have hh12pos : 0 < h1q + h2q := add_pos hh1pos hh2pos
  have ha2p : (P : ℚ) ≤ a2 := by dsimp [h1q] at hh1pos; linarith only [ha1p, hh1pos]
  have ha3p : (P : ℚ) ≤ a3 := by dsimp [h2q] at hh2pos; linarith only [ha2p, hh2pos]
  have ha3du : a3 + dq < 2 * (P : ℚ) := by
    dsimp [a3, dq]
    have hq : ((x3 + d : ℕ) : ℚ) < ((2 * P : ℕ) : ℚ) := by exact_mod_cast hhi
    push_cast at hq
    exact hq
  have ha1du : a1 + dq < 2 * (P : ℚ) := by dsimp [h1q, h2q] at hh1pos hh2pos; linarith only [ha3du, hh1pos, hh2pos]
  have ha2du : a2 + dq < 2 * (P : ℚ) := by dsimp [h2q] at hh2pos; linarith only [ha3du, hh2pos]
  set Dphi : ℚ := phi3 a1 a2 a3 - phi3 (a1 + dq) (a2 + dq) (a3 + dq)
  have hsplit : (I2d : ℚ) = (v : ℚ) * h1q * h2q * (h1q + h2q) * Dphi +
      (h2q * e1 - (h1q + h2q) * e2 + h1q * e3) := by
    have ha1ne : a1 ≠ 0 := (lt_of_lt_of_le hPq ha1p).ne'
    have ha2ne : a2 ≠ 0 := (lt_of_lt_of_le hPq ha2p).ne'
    have ha3ne : a3 ≠ 0 := (lt_of_lt_of_le hPq ha3p).ne'
    have ha1dne : a1 + dq ≠ 0 := (add_pos (lt_of_lt_of_le hPq ha1p) hdq).ne'
    have ha2dne : a2 + dq ≠ 0 := (add_pos (lt_of_lt_of_le hPq ha2p) hdq).ne'
    have ha3dne : a3 + dq ≠ 0 := (add_pos (lt_of_lt_of_le hPq ha3p) hdq).ne'
    have hsp := I2d_split_eq (v := (v : ℚ)) (q1 := q1) (q1d := q1d) (q2 := q2) (q2d := q2d)
      (q3 := q3) (q3d := q3d) ha1ne ha2ne ha3ne ha1dne ha2dne ha3dne
    rw [hI2dq, hsp]
    have ha31 : a3 - a1 = h1q + h2q := by dsimp [h1q, h2q]; ring
    rw [ha31]
  obtain ⟨hDphi_lo, hDphi_hi⟩ := phi3_diff_bounds hPq hdq ha1p ha2p ha3p ha1du ha2du ha3du
  have herr_abs : |h2q * e1 - (h1q + h2q) * e2 + h1q * e3| ≤ 2 * (h1q + h2q) * ((H : ℚ) / (P : ℚ) ^ 2) := by
    have h1' : |h2q * e1| ≤ h2q * ((H : ℚ) / (P : ℚ) ^ 2) := by
      rw [abs_mul, abs_of_pos hh2pos]
      exact mul_le_mul_of_nonneg_left hae1 hh2pos.le
    have h2' : |(h1q + h2q) * e2| ≤ (h1q + h2q) * ((H : ℚ) / (P : ℚ) ^ 2) := by
      rw [abs_mul, abs_of_pos hh12pos]
      exact mul_le_mul_of_nonneg_left hae2 hh12pos.le
    have h3' : |h1q * e3| ≤ h1q * ((H : ℚ) / (P : ℚ) ^ 2) := by
      rw [abs_mul, abs_of_pos hh1pos]
      exact mul_le_mul_of_nonneg_left hae3 hh1pos.le
    have t1 := abs_add_le (h2q * e1 - (h1q + h2q) * e2) (h1q * e3)
    have t2 := abs_sub (h2q * e1) ((h1q + h2q) * e2)
    have hsum : 2 * (h1q + h2q) * ((H : ℚ) / (P : ℚ) ^ 2) =
        h2q * ((H : ℚ) / (P : ℚ) ^ 2) + (h1q + h2q) * ((H : ℚ) / (P : ℚ) ^ 2) +
        h1q * ((H : ℚ) / (P : ℚ) ^ 2) := by ring
    linarith only [t1, t2, h1', h2', h3', hsum]
  have hmain_lo : 3 * (h1q + h2q) / (64 * (P : ℚ)) < (v : ℚ) * h1q * h2q * (h1q + h2q) * Dphi := by
    have hvdq : (P : ℚ) ^ 4 < 8 * (v : ℚ) * dq ^ 3 := by dsimp [dq]; exact_mod_cast hvd
    have hd2 : dq ^ 2 ≤ h1q * h2q := by
      have : dq ^ 2 = dq * dq := by ring
      rw [this]
      exact mul_le_mul hh1d hh2d hdq.le (by linarith)
    have h1 : 3 * (v : ℚ) * dq ^ 3 * (h1q + h2q) / (8 * (P : ℚ) ^ 5) <
        (v : ℚ) * h1q * h2q * (h1q + h2q) * Dphi := by
      have hmul : (v : ℚ) * dq ^ 2 * (h1q + h2q) ≤ (v : ℚ) * h1q * h2q * (h1q + h2q) := by
        have hl : (v : ℚ) * dq ^ 2 * (h1q + h2q) = ((v : ℚ) * (h1q + h2q)) * dq ^ 2 := by ring
        have hr : (v : ℚ) * h1q * h2q * (h1q + h2q) = ((v : ℚ) * (h1q + h2q)) * (h1q * h2q) := by ring
        rw [hl, hr]
        exact mul_le_mul_of_nonneg_left hd2 (by positivity)
      calc
        3 * (v : ℚ) * dq ^ 3 * (h1q + h2q) / (8 * (P : ℚ) ^ 5)
            = ((v : ℚ) * dq ^ 2 * (h1q + h2q)) * (3 * dq / (8 * (P : ℚ) ^ 5)) := by ring
        _ ≤ ((v : ℚ) * h1q * h2q * (h1q + h2q)) * (3 * dq / (8 * (P : ℚ) ^ 5)) :=
              mul_le_mul_of_nonneg_right hmul (by positivity)
        _ < ((v : ℚ) * h1q * h2q * (h1q + h2q)) * Dphi :=
              mul_lt_mul_of_pos_left hDphi_lo (by positivity)
    have h2 : 3 * (h1q + h2q) / (64 * (P : ℚ)) <
        3 * (v : ℚ) * dq ^ 3 * (h1q + h2q) / (8 * (P : ℚ) ^ 5) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hl : 3 * (h1q + h2q) * (8 * (P : ℚ) ^ 5) = (24 * (h1q + h2q) * (P : ℚ)) * (P : ℚ) ^ 4 := by ring
      have hr : 3 * (v : ℚ) * dq ^ 3 * (h1q + h2q) * (64 * (P : ℚ)) =
          (24 * (h1q + h2q) * (P : ℚ)) * (8 * (v : ℚ) * dq ^ 3) := by ring
      rw [hl, hr]
      exact mul_lt_mul_of_pos_left hvdq (by positivity)
    exact lt_trans h2 h1
  have herr_small : 2 * (h1q + h2q) * ((H : ℚ) / (P : ℚ) ^ 2) ≤ (h1q + h2q) / (256 * (P : ℚ)) := by
    have hPloq : 512 * (H : ℚ) ≤ (P : ℚ) := by exact_mod_cast hPlo
    have h1 : 2 * ((H : ℚ) / (P : ℚ) ^ 2) ≤ 1 / (256 * (P : ℚ)) := by
      have : 2 * ((H : ℚ) / (P : ℚ) ^ 2) = 2 * (H : ℚ) / (P : ℚ) ^ 2 := by ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      have hl : 2 * (H : ℚ) * (256 * (P : ℚ)) = (512 * (H : ℚ)) * (P : ℚ) := by ring
      have hr : 1 * (P : ℚ) ^ 2 = (P : ℚ) * (P : ℚ) := by ring
      rw [hl, hr]
      exact mul_le_mul_of_nonneg_right hPloq hPq.le
    have hl : 2 * (h1q + h2q) * ((H : ℚ) / (P : ℚ) ^ 2) = (h1q + h2q) * (2 * ((H : ℚ) / (P : ℚ) ^ 2)) := by ring
    have hr : (h1q + h2q) / (256 * (P : ℚ)) = (h1q + h2q) * (1 / (256 * (P : ℚ))) := by ring
    rw [hl, hr]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hI2d_pos : (0 : ℚ) < (I2d : ℚ) := by
    rw [hsplit]
    have hneg := neg_abs_le (h2q * e1 - (h1q + h2q) * e2 + h1q * e3)
    have hpos : (h1q + h2q) / (256 * (P : ℚ)) < 3 * (h1q + h2q) / (64 * (P : ℚ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hp : 0 < (h1q + h2q) * (P : ℚ) := mul_pos hh12pos hPq
      have hl : (h1q + h2q) * (64 * (P : ℚ)) = 64 * ((h1q + h2q) * (P : ℚ)) := by ring
      have hr : 3 * (h1q + h2q) * (256 * (P : ℚ)) = 768 * ((h1q + h2q) * (P : ℚ)) := by ring
      linarith only [hp, hl, hr]
    linarith only [hneg, herr_abs, herr_small, hpos, hmain_lo]
  have hI2d_ge1 : (1 : ℚ) ≤ (I2d : ℚ) := by
    have : (0 : ℤ) < I2d := by exact_mod_cast hI2d_pos
    have : (1 : ℤ) ≤ I2d := by omega
    exact_mod_cast this
  have hI2d_ub : (I2d : ℚ) ≤ 2 * ((v : ℚ) * h1q * h2q * (h1q + h2q) * Dphi) := by
    rw [hsplit]
    have hle := le_abs_self (h2q * e1 - (h1q + h2q) * e2 + h1q * e3)
    have hpos : (h1q + h2q) / (256 * (P : ℚ)) < 3 * (h1q + h2q) / (64 * (P : ℚ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hp : 0 < (h1q + h2q) * (P : ℚ) := mul_pos hh12pos hPq
      have hl : (h1q + h2q) * (64 * (P : ℚ)) = 64 * ((h1q + h2q) * (P : ℚ)) := by ring
      have hr : 3 * (h1q + h2q) * (256 * (P : ℚ)) = 768 * ((h1q + h2q) * (P : ℚ)) := by ring
      linarith only [hp, hl, hr]
    linarith only [hle, herr_abs, herr_small, hpos, hmain_lo]
  have hmain_ub : 2 * ((v : ℚ) * h1q * h2q * (h1q + h2q) * Dphi) ≤
      48 * (v : ℚ) * dq * (h1q + h2q) ^ 3 / (P : ℚ) ^ 5 := by
    have hamgm : 4 * h1q * h2q ≤ (h1q + h2q) ^ 2 := by nlinarith only [sq_nonneg (h1q - h2q)]
    calc
      2 * ((v : ℚ) * h1q * h2q * (h1q + h2q) * Dphi)
          ≤ 2 * ((v : ℚ) * h1q * h2q * (h1q + h2q) * (96 * dq / (P : ℚ) ^ 5)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hDphi_hi (mul_nonneg (mul_nonneg (mul_nonneg hvpos.le hh1pos.le) hh2pos.le) hh12pos.le)) (by norm_num)
      _ = 48 * (v : ℚ) * dq * (h1q + h2q) * (4 * h1q * h2q) / (P : ℚ) ^ 5 := by ring
      _ ≤ 48 * (v : ℚ) * dq * (h1q + h2q) * (h1q + h2q) ^ 2 / (P : ℚ) ^ 5 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hamgm (by positivity)) (pow_pos hPq 5).le
      _ = 48 * (v : ℚ) * dq * (h1q + h2q) ^ 3 / (P : ℚ) ^ 5 := by ring
  have h1le : (1 : ℚ) ≤ 48 * (v : ℚ) * dq * (h1q + h2q) ^ 3 / (P : ℚ) ^ 5 :=
    le_trans hI2d_ge1 (le_trans hI2d_ub hmain_ub)
  rw [one_le_div (by positivity)] at h1le
  have hsub : h1q + h2q = ((x3 - x1 : ℕ) : ℚ) := by
    dsimp [h1q, h2q, a1, a2, a3]
    rw [Nat.cast_sub (by omega)]
    ring
  rw [hsub] at h1le
  dsimp [dq] at h1le
  exact_mod_cast h1le

private lemma telescope_even_sum {m : ℕ} (f : Fin m ↪o ℕ) :
    ∀ t : ℕ, (ht : 2 * t < m) →
      ∑ j ∈ range t, (if hj : 2 * j + 2 < m then f ⟨2 * j + 2, hj⟩ - f ⟨2 * j, by omega⟩ else 0) =
        f ⟨2 * t, ht⟩ - f ⟨0, by omega⟩ := by
  intro t
  induction t with
  | zero =>
    intro ht
    simp
  | succ k ih =>
    intro ht
    rw [sum_range_succ, ih (by omega), dif_pos (by omega)]
    have h1 : f ⟨0, by omega⟩ ≤ f ⟨2 * k, by omega⟩ :=
      f.monotone (by show 0 ≤ 2 * k; omega)
    have h2 : f ⟨2 * k, by omega⟩ ≤ f ⟨2 * k + 2, by omega⟩ :=
      f.monotone (by show 2 * k ≤ 2 * k + 2; omega)
    have heq : (⟨2 * (k + 1), ht⟩ : Fin m) = ⟨2 * k + 2, by omega⟩ := by ext; simp; ring
    rw [heq]
    omega

private lemma telescope_step_sum {m : ℕ} (u : Fin m ↪o ℕ) :
    ∀ k : ℕ, (hk : k < m) →
      ∑ i ∈ range k, (if hi : i + 1 < m then u ⟨i + 1, hi⟩ - u ⟨i, by omega⟩ else 0) =
        u ⟨k, hk⟩ - u ⟨0, by omega⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp
  | succ j ih =>
    intro hk
    rw [sum_range_succ, ih (by omega), dif_pos hk]
    have h1 : u ⟨0, by omega⟩ ≤ u ⟨j, by omega⟩ := u.monotone (by show 0 ≤ j; omega)
    have h2 : u ⟨j, by omega⟩ ≤ u ⟨j + 1, hk⟩ := u.monotone (by show j ≤ j + 1; omega)
    omega

private lemma fiber_t_bound {v H P d : ℕ}
    (hP : 0 < P) (hd : 1 ≤ d) (hPlo : 2 ^ 9 * H ≤ P) (hvd : P ^ 4 < 8 * v * d ^ 3)
    {F : Finset ℕ}
    (hF_mem : ∀ x ∈ F, P ≤ x ∧ x + d < 2 * P ∧ HasMult v H x ∧ HasMult v H (x + d))
    (hF_sep : ∀ x ∈ F, ∀ y ∈ F, x < y → d ≤ y - x)
    (hF_same : ∀ x ∈ F, ∀ y ∈ F, padeK v H d x = padeK v H d y) :
    ((F.card - 1) / 2) ^ 3 * v ^ 2 * d ^ 8 ≤ 48 * 576 ^ 3 * H ^ 3 * P ^ 7 := by
  set t : ℕ := (F.card - 1) / 2
  by_cases ht0 : t = 0
  · rw [ht0]; simp
  have htpos : 0 < t := by omega
  have h2t : 2 * t < F.card := by omega
  let f : Fin F.card ↪o ℕ := F.orderEmbOfFin rfl
  let Δ : ℕ → ℕ := fun j =>
    if hj : 2 * j + 2 < F.card then f ⟨2 * j + 2, hj⟩ - f ⟨2 * j, by omega⟩ else 0
  have hne : (range t).Nonempty := nonempty_range_iff.mpr ht0
  obtain ⟨j0, hj0_mem, hj0_min⟩ := exists_min_image (range t) Δ hne
  have hj0_lt : j0 < t := mem_range.mp hj0_mem
  have hj0_2 : 2 * j0 + 2 < F.card := by omega
  have hΔ_ge : P ^ 5 ≤ 48 * v * d * (Δ j0) ^ 3 := by
    have hΔeq : Δ j0 = f ⟨2 * j0 + 2, hj0_2⟩ - f ⟨2 * j0, by omega⟩ := dif_pos hj0_2
    rw [hΔeq]
    have hm0 := hF_mem _ (orderEmbOfFin_mem F rfl ⟨2 * j0, by omega⟩)
    have hm1 := hF_mem _ (orderEmbOfFin_mem F rfl ⟨2 * j0 + 1, by omega⟩)
    have hm2 := hF_mem _ (orderEmbOfFin_mem F rfl ⟨2 * j0 + 2, hj0_2⟩)
    have hg1 : d ≤ f ⟨2 * j0 + 1, by omega⟩ - f ⟨2 * j0, by omega⟩ :=
      hF_sep _ (orderEmbOfFin_mem F rfl ⟨2 * j0, by omega⟩)
        _ (orderEmbOfFin_mem F rfl ⟨2 * j0 + 1, by omega⟩)
        (f.strictMono (by show 2 * j0 < 2 * j0 + 1; omega))
    have hg2 : d ≤ f ⟨2 * j0 + 2, hj0_2⟩ - f ⟨2 * j0 + 1, by omega⟩ :=
      hF_sep _ (orderEmbOfFin_mem F rfl ⟨2 * j0 + 1, by omega⟩)
        _ (orderEmbOfFin_mem F rfl ⟨2 * j0 + 2, hj0_2⟩)
        (f.strictMono (by show 2 * j0 + 1 < 2 * j0 + 2; omega))
    exact I2d_gap_lower hP hd hPlo hvd hm0.1 hg1 hg2 hm2.2.1
      hm0.2.2.1 hm0.2.2.2 hm1.2.2.1 hm1.2.2.2 hm2.2.2.1 hm2.2.2.2
  have hsum : t * Δ j0 ≤ f ⟨2 * t, h2t⟩ - f ⟨0, by omega⟩ := by
    calc
      t * Δ j0 = ∑ _j ∈ range t, Δ j0 := by rw [sum_const, card_range, smul_eq_mul]
      _ ≤ ∑ j ∈ range t, Δ j := sum_le_sum (fun j hj => hj0_min j hj)
      _ = f ⟨2 * t, h2t⟩ - f ⟨0, by omega⟩ := telescope_even_sum f t h2t
  have hspan : v * d ^ 3 * (f ⟨2 * t, h2t⟩ - f ⟨0, by omega⟩) < 576 * H * P ^ 4 := by
    have hm0 := hF_mem _ (orderEmbOfFin_mem F rfl ⟨0, by omega⟩)
    have hmT := hF_mem _ (orderEmbOfFin_mem F rfl ⟨2 * t, h2t⟩)
    have hlt : f ⟨0, by omega⟩ < f ⟨2 * t, h2t⟩ := f.strictMono (by show 0 < 2 * t; omega)
    have hsame := hF_same _ (orderEmbOfFin_mem F rfl ⟨0, by omega⟩)
      _ (orderEmbOfFin_mem F rfl ⟨2 * t, h2t⟩)
    exact padeK_same_span hP hm0.1 hlt hmT.2.1 hm0.2.2.1 hm0.2.2.2 hmT.2.2.1 hmT.2.2.2 hsame
  have htd : v * d ^ 3 * (t * Δ j0) ≤ 576 * H * P ^ 4 :=
    le_trans (Nat.mul_le_mul_left _ hsum) hspan.le
  have hcube : (v * d ^ 3 * (t * Δ j0)) ^ 3 ≤ (576 * H * P ^ 4) ^ 3 :=
    Nat.pow_le_pow_left htd 3
  have hstep : P ^ 5 * (t ^ 3 * v ^ 2 * d ^ 8) ≤ (48 * 576 ^ 3 * H ^ 3 * P ^ 7) * P ^ 5 := by
    calc
      P ^ 5 * (t ^ 3 * v ^ 2 * d ^ 8)
          ≤ (48 * v * d * (Δ j0) ^ 3) * (t ^ 3 * v ^ 2 * d ^ 8) := Nat.mul_le_mul_right _ hΔ_ge
      _ = 48 * (v * d ^ 3 * (t * Δ j0)) ^ 3 := by ring
      _ ≤ 48 * (576 * H * P ^ 4) ^ 3 := Nat.mul_le_mul_left 48 hcube
      _ = (48 * 576 ^ 3 * H ^ 3 * P ^ 7) * P ^ 5 := by ring
  have hstep' : (t ^ 3 * v ^ 2 * d ^ 8) * P ^ 5 ≤ (48 * 576 ^ 3 * H ^ 3 * P ^ 7) * P ^ 5 := by
    rw [mul_comm]
    exact hstep
  exact Nat.le_of_mul_le_mul_right hstep' (by positivity)

private lemma card_Sd_bound {v H P d : ℕ}
    (hP : 0 < P) (hd : 1 ≤ d) (hPlo : 2 ^ 9 * H ≤ P) (hvd : P ^ 4 < 8 * v * d ^ 3)
    {Sd : Finset ℕ}
    (hSd_mem : ∀ x ∈ Sd, P ≤ x ∧ x + d < 2 * P ∧ HasMult v H x ∧ HasMult v H (x + d))
    (hSd_sep : ∀ x ∈ Sd, ∀ y ∈ Sd, x < y → d ≤ y - x) :
    ∃ T : ℕ, T ^ 3 * v ^ 2 * d ^ 8 ≤ 48 * 576 ^ 3 * H ^ 3 * P ^ 7 ∧
      Sd.card * P ^ 4 ≤ 34 * v * d ^ 3 + 34 * v * d ^ 3 * T := by
  let Kmax : ℕ := (v * d ^ 3) / P ^ 4 + 2
  have hKmax_pos : 0 < Kmax := Nat.succ_pos _
  let fib : ℕ → Finset ℕ := fun k => Sd.filter (fun x => (padeK v H d x).toNat = k)
  let tf : ℕ → ℕ := fun k => ((fib k).card - 1) / 2
  have hne : (range Kmax).Nonempty := nonempty_range_iff.mpr hKmax_pos.ne'
  obtain ⟨k0, hk0_mem, hk0_max⟩ := exists_max_image (range Kmax) tf hne
  refine ⟨tf k0, ?_, ?_⟩
  · apply fiber_t_bound hP hd hPlo hvd
    · intro x hx; exact hSd_mem x (mem_filter.mp hx).1
    · intro x hx y hy; exact hSd_sep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    · intro x hx y hy
      have hx' := mem_filter.mp hx
      have hy' := mem_filter.mp hy
      have hmx := hSd_mem x hx'.1
      have hmy := hSd_mem y hy'.1
      have hrx := (padeK_range hPlo hP hmx.1 hmx.2.1 hmx.2.2.1 hmx.2.2.2).1
      have hry := (padeK_range hPlo hP hmy.1 hmy.2.1 hmy.2.2.1 hmy.2.2.2).1
      have heq : (padeK v H d x).toNat = (padeK v H d y).toNat := hx'.2.trans hy'.2.symm
      have h1 : (((padeK v H d x).toNat : ℕ) : ℤ) = padeK v H d x := Int.toNat_of_nonneg hrx
      have h2 : (((padeK v H d y).toNat : ℕ) : ℤ) = padeK v H d y := Int.toNat_of_nonneg hry
      rw [← h1, ← h2, heq]
  · have hpart : Sd.card = ∑ k ∈ range Kmax, (fib k).card := by
      have hmaps : ∀ x ∈ Sd, (padeK v H d x).toNat ∈ range Kmax := by
        intro x hx
        have hmx := hSd_mem x hx
        exact mem_range.mpr (padeK_range hPlo hP hmx.1 hmx.2.1 hmx.2.2.1 hmx.2.2.2).2
      exact Finset.card_eq_sum_card_fiberwise hmaps
    have hcard_le : Sd.card ≤ Kmax * (2 + 2 * tf k0) := by
      rw [hpart]
      calc
        ∑ k ∈ range Kmax, (fib k).card
            ≤ ∑ k ∈ range Kmax, (2 + 2 * tf k0) := by
              apply sum_le_sum
              intro k hk
              have hle : tf k ≤ tf k0 := hk0_max k hk
              dsimp [tf] at hle ⊢
              omega
        _ = Kmax * (2 + 2 * tf k0) := by rw [sum_const, card_range, smul_eq_mul]
    have hKmaxP4 : Kmax * P ^ 4 ≤ 17 * v * d ^ 3 := by
      have hdiv : ((v * d ^ 3) / P ^ 4) * P ^ 4 ≤ v * d ^ 3 := Nat.div_mul_le_self _ _
      dsimp [Kmax]
      linarith
    calc
      Sd.card * P ^ 4 ≤ (Kmax * (2 + 2 * tf k0)) * P ^ 4 := Nat.mul_le_mul_right _ hcard_le
      _ = (Kmax * P ^ 4) * (2 + 2 * tf k0) := by ring
      _ ≤ (17 * v * d ^ 3) * (2 + 2 * tf k0) := Nat.mul_le_mul_right _ hKmaxP4
      _ = 34 * v * d ^ 3 + 34 * v * d ^ 3 * tf k0 := by ring

private lemma regime2_contradiction {v H P : ℕ}
    (hv : 2 ^ 32768 ≤ v)
    (hHlo : 500 ^ 5 * v * (Nat.log 2 v + 1) ^ 5 ≤ H ^ 5)
    (hPlo : 2 ^ 9 * H ≤ P)
    (hPhi : P * H ^ 3 < 2 ^ 40 * v)
    (hP24 : v ^ 5 < P ^ 24)
    {S : Finset ℕ}
    (hS : ∀ m ∈ S, P ≤ m ∧ m < 2 * P ∧ HasMult v H m)
    (hR : H ≤ 20 * (Nat.log 2 v + 1) * S.card) : False := by
  set ell : ℕ := Nat.log 2 v + 1
  set R : ℕ := S.card
  have hell_pos : 0 < ell := Nat.succ_pos _
  have hvpos : 0 < v := lt_of_lt_of_le (Nat.pow_pos (by decide)) hv
  have hpoly : 2 ^ 10200 * ell ^ 360 < v := poly_log_lt_self hv
  have hell_ge : 32768 ≤ ell := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hv
    dsimp [ell]; omega
  clear hv
  have hHpos : 0 < H := by
    by_contra h0
    have hH0 : H = 0 := Nat.eq_zero_of_not_pos h0
    rw [hH0] at hHlo
    have hpos : 0 < 500 ^ 5 * v * ell ^ 5 := by positivity
    exact absurd (lt_of_lt_of_le hpos hHlo) (by decide)
  have hPpos : 0 < P := lt_of_lt_of_le (by positivity) hPlo
  obtain ⟨hR5, hR5_v, hR_ge25⟩ := R5_and_ge25 hvpos hHlo hR
  have hHP2 : 16 * H * P ^ 2 < 3 * v := by
    have hsq : (P * H ^ 3) ^ 2 < (2 ^ 40 * v) ^ 2 := Nat.pow_lt_pow_left hPhi (by decide)
    have h1 : (16 * H * P ^ 2) * H ^ 5 < 2 ^ 84 * v ^ 2 := by
      have hl : (16 * H * P ^ 2) * H ^ 5 = 16 * (P * H ^ 3) ^ 2 := by ring
      have hr : 2 ^ 84 * v ^ 2 = 16 * (2 ^ 40 * v) ^ 2 := by ring
      rw [hl, hr]
      exact Nat.mul_lt_mul_of_pos_left hsq (by decide)
    have hconst : 2 ^ 84 ≤ 3 * 500 ^ 5 * ell ^ 5 := by
      have h1' : 2 ^ 84 ≤ 3 * 500 ^ 5 * 32768 ^ 5 := by norm_num
      have h2' : 32768 ^ 5 ≤ ell ^ 5 := Nat.pow_le_pow_left hell_ge 5
      exact le_trans h1' (Nat.mul_le_mul_left _ h2')
    have h2 : 2 ^ 84 * v ^ 2 ≤ (3 * v) * H ^ 5 := by
      calc
        2 ^ 84 * v ^ 2 ≤ (3 * 500 ^ 5 * ell ^ 5) * v ^ 2 := Nat.mul_le_mul_right _ hconst
        _ = (3 * v) * (500 ^ 5 * v * ell ^ 5) := by ring
        _ ≤ (3 * v) * H ^ 5 := Nat.mul_le_mul_left _ hHlo
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
  let u : Fin R ↪o ℕ := S.orderEmbOfFin rfl
  let gap : ℕ → ℕ := fun i =>
    if hi : i + 1 < R then u ⟨i + 1, hi⟩ - u ⟨i, by omega⟩ else 0
  have hgap_pos : ∀ i ∈ range (R - 1), 1 ≤ gap i := by
    intro i hi
    have hil : i + 1 < R := by rw [mem_range] at hi; omega
    have hdef : gap i = u ⟨i + 1, hil⟩ - u ⟨i, by omega⟩ := dif_pos hil
    rw [hdef]
    have hlt : u ⟨i, by omega⟩ < u ⟨i + 1, hil⟩ := u.strictMono (by show i < i + 1; omega)
    omega
  have hgap_sum : ∑ i ∈ range (R - 1), gap i < P := by
    have htel := telescope_step_sum u (R - 1) (by omega)
    change ∑ i ∈ range (R - 1),
      (if hi : i + 1 < R then u ⟨i + 1, hi⟩ - u ⟨i, by omega⟩ else 0) < P
    rw [htel]
    have h0 := hS _ (orderEmbOfFin_mem S rfl ⟨0, by omega⟩)
    have hlast := hS _ (orderEmbOfFin_mem S rfl ⟨R - 1, by omega⟩)
    dsimp only [u]
    omega
  let Ibig : Finset ℕ := (range (R - 1)).filter (fun i => P ^ 4 < 8 * v * (gap i) ^ 3)
  have hIbig_card : (R - 1) / 2 ≤ Ibig.card := by
    let p : ℕ := (R - 1) / 2
    have hpair : ∀ j ∈ range p, ∃ i ∈ Ibig, 2 * j ≤ i ∧ i ≤ 2 * j + 1 := by
      intro j hj
      rw [mem_range] at hj
      have hj2 : 2 * j + 2 < R := by omega
      have h0 := hS _ (orderEmbOfFin_mem S rfl ⟨2 * j, by omega⟩)
      have h1 := hS _ (orderEmbOfFin_mem S rfl ⟨2 * j + 1, by omega⟩)
      have h2 := hS _ (orderEmbOfFin_mem S rfl ⟨2 * j + 2, hj2⟩)
      have hlt01 : u ⟨2 * j, by omega⟩ < u ⟨2 * j + 1, by omega⟩ :=
        u.strictMono (by show 2 * j < 2 * j + 1; omega)
      have hlt12 : u ⟨2 * j + 1, by omega⟩ < u ⟨2 * j + 2, hj2⟩ :=
        u.strictMono (by show 2 * j + 1 < 2 * j + 2; omega)
      have hI2 := I2_gap_lower hPpos hHP2 h0.1 hlt01 hlt12 h2.2.1 h0.2.2 h1.2.2 h2.2.2
      have hg0 : gap (2 * j) = u ⟨2 * j + 1, by omega⟩ - u ⟨2 * j, by omega⟩ := dif_pos (by omega)
      have hg1 : gap (2 * j + 1) = u ⟨2 * j + 2, hj2⟩ - u ⟨2 * j + 1, by omega⟩ := dif_pos hj2
      have hsum2 : u ⟨2 * j + 2, hj2⟩ - u ⟨2 * j, by omega⟩ = gap (2 * j) + gap (2 * j + 1) := by omega
      rw [hsum2] at hI2
      by_cases hcmp : gap (2 * j) ≤ gap (2 * j + 1)
      · refine ⟨2 * j + 1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega, by omega⟩
        have hle : gap (2 * j) + gap (2 * j + 1) ≤ 2 * gap (2 * j + 1) := by omega
        have hpow : (gap (2 * j) + gap (2 * j + 1)) ^ 3 ≤ 8 * (gap (2 * j + 1)) ^ 3 := by
          calc (gap (2 * j) + gap (2 * j + 1)) ^ 3 ≤ (2 * gap (2 * j + 1)) ^ 3 := Nat.pow_le_pow_left hle 3
          _ = 8 * (gap (2 * j + 1)) ^ 3 := by ring
        have hmul := Nat.mul_le_mul_left v hpow
        have hrew : v * (8 * (gap (2 * j + 1)) ^ 3) = 8 * v * (gap (2 * j + 1)) ^ 3 := by ring
        rw [hrew] at hmul
        exact lt_of_lt_of_le hI2 hmul
      · refine ⟨2 * j, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega, by omega⟩
        have hle : gap (2 * j) + gap (2 * j + 1) ≤ 2 * gap (2 * j) := by omega
        have hpow : (gap (2 * j) + gap (2 * j + 1)) ^ 3 ≤ 8 * (gap (2 * j)) ^ 3 := by
          calc (gap (2 * j) + gap (2 * j + 1)) ^ 3 ≤ (2 * gap (2 * j)) ^ 3 := Nat.pow_le_pow_left hle 3
          _ = 8 * (gap (2 * j)) ^ 3 := by ring
        have hmul := Nat.mul_le_mul_left v hpow
        have hrew : v * (8 * (gap (2 * j)) ^ 3) = 8 * v * (gap (2 * j)) ^ 3 := by ring
        rw [hrew] at hmul
        exact lt_of_lt_of_le hI2 hmul
    choose f hf using hpair
    have hsub : (range p).image (fun j => if hj : j ∈ range p then f j hj else 0) ⊆ Ibig := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      rw [dif_pos hj]
      exact (hf j hj).1
    have hinj : Set.InjOn (fun j => if hj : j ∈ range p then f j hj else 0) (range p : Set ℕ) := by
      intro j1 hj1 j2 hj2 heq
      have hj1' : j1 ∈ range p := hj1
      have hj2' : j2 ∈ range p := hj2
      dsimp only at heq
      rw [dif_pos hj1', dif_pos hj2'] at heq
      have b1 := (hf j1 hj1').2
      have b2 := (hf j2 hj2').2
      omega
    calc
      p = (range p).card := (card_range p).symm
      _ = ((range p).image (fun j => if hj : j ∈ range p then f j hj else 0)).card :=
            (card_image_of_injOn hinj).symm
      _ ≤ Ibig.card := card_le_card hsub
  let A : ℕ := 8 * P / R
  let Ilarge : Finset ℕ := (range (R - 1)).filter (fun i => A < gap i)
  have hIlarge : 8 * Ilarge.card < R := by
    have h1 : Ilarge.card * (A + 1) ≤ ∑ i ∈ Ilarge, gap i := by
      calc
        Ilarge.card * (A + 1) = ∑ _i ∈ Ilarge, (A + 1) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ Ilarge, gap i := sum_le_sum (fun i hi => by have := (mem_filter.mp hi).2; omega)
    have h2 : ∑ i ∈ Ilarge, gap i ≤ ∑ i ∈ range (R - 1), gap i :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 : Ilarge.card * (A + 1) < P := lt_of_le_of_lt (le_trans h1 h2) hgap_sum
    have h4 : 8 * P < R * (A + 1) := by
      have := Nat.lt_div_mul_add (a := 8 * P) (b := R) (by omega)
      dsimp [A]
      linarith
    have h5 : (8 * Ilarge.card) * (A + 1) < R * (A + 1) := by
      have : (8 * Ilarge.card) * (A + 1) = 8 * (Ilarge.card * (A + 1)) := by ring
      rw [this]
      exact lt_trans (Nat.mul_lt_mul_of_pos_left h3 (by decide)) h4
    exact Nat.lt_of_mul_lt_mul_right h5
  let Igood : Finset ℕ := Ibig.filter (fun i => gap i ≤ A)
  have hIgood_card : R ≤ 4 * Igood.card := by
    have hsub : Ibig ⊆ Igood ∪ Ilarge := by
      intro i hi
      by_cases hle : gap i ≤ A
      · exact mem_union_left _ (mem_filter.mpr ⟨hi, hle⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hi).1, by omega⟩)
    have hle := (card_le_card hsub).trans (card_union_le Igood Ilarge)
    omega
  let Dgood : Finset ℕ := (Icc 1 A).filter (fun d => P ^ 4 < 8 * v * d ^ 3)
  have hIgood_eq : Igood.card = ∑ d ∈ Dgood, (Igood.filter (fun i => gap i = d)).card := by
    have hmaps : ∀ i ∈ Igood, gap i ∈ Dgood := by
      intro i hi
      obtain ⟨hiB, hleA⟩ := mem_filter.mp hi
      obtain ⟨hiR, hvd⟩ := mem_filter.mp hiB
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hgap_pos i hiR, hleA⟩, hvd⟩
    exact Finset.card_eq_sum_card_fiberwise hmaps
  have hper_d : ∀ d ∈ Dgood, ∃ T : ℕ, T ^ 3 * v ^ 2 * d ^ 8 ≤ 48 * 576 ^ 3 * H ^ 3 * P ^ 7 ∧
      (Igood.filter (fun i => gap i = d)).card * P ^ 4 ≤ 34 * v * d ^ 3 + 34 * v * d ^ 3 * T := by
    intro d hd_mem
    obtain ⟨hd_Icc, hvd⟩ := mem_filter.mp hd_mem
    have hd1 : 1 ≤ d := (mem_Icc.mp hd_Icc).1
    let Id : Finset ℕ := Igood.filter (fun i => gap i = d)
    let fSd : ℕ → ℕ := fun i => if hi : i < R then u ⟨i, hi⟩ else 0
    let Sd : Finset ℕ := Id.image fSd
    have hcard_eq : Id.card = Sd.card := by
      symm
      apply card_image_of_injOn
      intro i1 hi1 i2 hi2 heq
      have h1lt : i1 < R := by
        have := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi1).1).1).1
        rw [mem_range] at this; omega
      have h2lt : i2 < R := by
        have := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi2).1).1).1
        rw [mem_range] at this; omega
      dsimp [fSd] at heq
      rw [dif_pos h1lt, dif_pos h2lt] at heq
      have := u.injective heq
      exact Fin.mk.inj this
    rw [hcard_eq]
    apply card_Sd_bound hPpos hd1 hPlo hvd
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hiR : i ∈ range (R - 1) := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
      have hil : i + 1 < R := by rw [mem_range] at hiR; omega
      have hgi : gap i = d := (mem_filter.mp hi).2
      have hdef : gap i = u ⟨i + 1, hil⟩ - u ⟨i, by omega⟩ := dif_pos hil
      have hlt : u ⟨i, by omega⟩ < u ⟨i + 1, hil⟩ := u.strictMono (by show i < i + 1; omega)
      have hx_eq : fSd i = u ⟨i, by omega⟩ := dif_pos (by omega)
      have hxd_eq : fSd i + d = u ⟨i + 1, hil⟩ := by omega
      have hm1 := hS _ (orderEmbOfFin_mem S rfl ⟨i, by omega⟩)
      have hm2 := hS _ (orderEmbOfFin_mem S rfl ⟨i + 1, hil⟩)
      rw [hx_eq]
      refine ⟨hm1.1, ?_, hm1.2.2, ?_⟩
      · rw [← hx_eq, hxd_eq]; exact hm2.2.1
      · rw [← hx_eq, hxd_eq]; exact hm2.2.2
    · intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      have hiR : i ∈ range (R - 1) := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
      have hjR : j ∈ range (R - 1) := (mem_filter.mp (mem_filter.mp (mem_filter.mp hj).1).1).1
      have hil : i + 1 < R := by rw [mem_range] at hiR; omega
      have hjl : j + 1 < R := by rw [mem_range] at hjR; omega
      have hx_eq : fSd i = u ⟨i, by omega⟩ := dif_pos (by omega)
      have hy_eq : fSd j = u ⟨j, by omega⟩ := dif_pos (by omega)
      rw [hx_eq, hy_eq] at hxy ⊢
      have hij : i < j := by
        by_contra hge
        have hji : j ≤ i := by omega
        have := u.monotone (show (⟨j, by omega⟩ : Fin R) ≤ ⟨i, by omega⟩ from hji)
        omega
      have hi1_le_j : u ⟨i + 1, hil⟩ ≤ u ⟨j, by omega⟩ :=
        u.monotone (show (⟨i + 1, hil⟩ : Fin R) ≤ ⟨j, by omega⟩ by change i + 1 ≤ j; omega)
      have hgi : gap i = d := (mem_filter.mp hi).2
      have hdef : gap i = u ⟨i + 1, hil⟩ - u ⟨i, by omega⟩ := dif_pos hil
      omega
  choose Tf hTf using hper_d
  have hDne : Dgood.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, sum_empty] at hIgood_eq
    omega
  let Mf : ℕ → ℕ := fun d => if hd : d ∈ Dgood then 34 * v * d ^ 3 * Tf d hd else 0
  obtain ⟨d0, hd0_mem, hd0_max⟩ := exists_max_image Dgood Mf hDne
  have hDcard : Dgood.card ≤ A := by
    calc Dgood.card ≤ (Icc 1 A).card := card_le_card (filter_subset _ _)
    _ = A := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hsum_bound : R * P ^ 4 ≤ 136 * v * A ^ 4 + 4 * A * Mf d0 := by
    have h1 : Igood.card * P ^ 4 ≤ ∑ d ∈ Dgood, (34 * v * d ^ 3 + Mf d) := by
      rw [hIgood_eq, sum_mul]
      apply sum_le_sum
      intro d hd
      have hspec := (hTf d hd).2
      dsimp [Mf]
      rw [dif_pos hd]
      exact hspec
    have h2 : ∑ d ∈ Dgood, 34 * v * d ^ 3 ≤ 34 * v * A ^ 4 := by
      calc
        ∑ d ∈ Dgood, 34 * v * d ^ 3
            ≤ ∑ _d ∈ Dgood, 34 * v * A ^ 3 := by
              apply sum_le_sum
              intro d hd
              have hdA : d ≤ A := (mem_Icc.mp (mem_filter.mp hd).1).2
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdA 3)
        _ = Dgood.card * (34 * v * A ^ 3) := by rw [sum_const, smul_eq_mul]
        _ ≤ A * (34 * v * A ^ 3) := Nat.mul_le_mul_right _ hDcard
        _ = 34 * v * A ^ 4 := by ring
    have h3 : ∑ d ∈ Dgood, Mf d ≤ A * Mf d0 := by
      calc
        ∑ d ∈ Dgood, Mf d ≤ ∑ _d ∈ Dgood, Mf d0 := sum_le_sum (fun d hd => hd0_max d hd)
        _ = Dgood.card * Mf d0 := by rw [sum_const, smul_eq_mul]
        _ ≤ A * Mf d0 := Nat.mul_le_mul_right _ hDcard
    rw [sum_add_distrib] at h1
    have h4 : R * P ^ 4 ≤ 4 * (Igood.card * P ^ 4) := by
      have := Nat.mul_le_mul_right (P ^ 4) hIgood_card
      linarith
    linarith
  have hAR : A * R ≤ 8 * P := Nat.div_mul_le_self (8 * P) R
  by_cases hcase : 4 * A * Mf d0 ≤ 136 * v * A ^ 4
  · have hA1 : R * P ^ 4 ≤ 272 * v * A ^ 4 := by linarith
    have hA2 : R ^ 5 * P ^ 4 ≤ 272 * 8 ^ 4 * v * P ^ 4 := by
      calc
        R ^ 5 * P ^ 4 = R ^ 4 * (R * P ^ 4) := by ring
        _ ≤ R ^ 4 * (272 * v * A ^ 4) := Nat.mul_le_mul_left _ hA1
        _ = 272 * v * (A * R) ^ 4 := by ring
        _ ≤ 272 * v * (8 * P) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hAR 4)
        _ = 272 * 8 ^ 4 * v * P ^ 4 := by ring
    have hA3 : R ^ 5 ≤ 272 * 8 ^ 4 * v := Nat.le_of_mul_le_mul_right hA2 (by positivity)
    have hA4 : 272 * 8 ^ 4 < 25 ^ 5 := by norm_num
    have hA5 : 272 * 8 ^ 4 * v < 25 ^ 5 * v := Nat.mul_lt_mul_of_pos_right hA4 hvpos
    exact absurd (lt_of_le_of_lt (le_trans hR5 hA3) hA5) (lt_irrefl _)
  · have hB1 : R * P ^ 4 ≤ 8 * A * Mf d0 := by linarith
    have hd0_A : d0 ≤ A := (mem_Icc.mp (mem_filter.mp hd0_mem).1).2
    have hT0 := (hTf d0 hd0_mem).1
    have hM0_eq : Mf d0 = 34 * v * d0 ^ 3 * Tf d0 hd0_mem := dif_pos hd0_mem
    have hM0_cube : (8 * A * Mf d0) ^ 3 ≤
        512 * 34 ^ 3 * 48 * 576 ^ 3 * A ^ 4 * H ^ 3 * v * P ^ 7 := by
      rw [hM0_eq]
      calc
        (8 * A * (34 * v * d0 ^ 3 * Tf d0 hd0_mem)) ^ 3
            = 512 * 34 ^ 3 * A ^ 3 * v * d0 * ((Tf d0 hd0_mem) ^ 3 * v ^ 2 * d0 ^ 8) := by ring
        _ ≤ 512 * 34 ^ 3 * A ^ 3 * v * A * (48 * 576 ^ 3 * H ^ 3 * P ^ 7) := by
              gcongr
        _ = 512 * 34 ^ 3 * 48 * 576 ^ 3 * A ^ 4 * H ^ 3 * v * P ^ 7 := by ring
    have hB2 : R ^ 3 * P ^ 12 ≤ 512 * 34 ^ 3 * 48 * 576 ^ 3 * A ^ 4 * H ^ 3 * v * P ^ 7 := by
      calc
        R ^ 3 * P ^ 12 = (R * P ^ 4) ^ 3 := by ring
        _ ≤ (8 * A * Mf d0) ^ 3 := Nat.pow_le_pow_left hB1 3
        _ ≤ 512 * 34 ^ 3 * 48 * 576 ^ 3 * A ^ 4 * H ^ 3 * v * P ^ 7 := hM0_cube
    have hB3 : R ^ 7 * P * P ^ 11 ≤
        (512 * 34 ^ 3 * 48 * 576 ^ 3 * 8 ^ 4 * H ^ 3 * v) * P ^ 11 := by
      calc
        R ^ 7 * P * P ^ 11 = R ^ 4 * (R ^ 3 * P ^ 12) := by ring
        _ ≤ R ^ 4 * (512 * 34 ^ 3 * 48 * 576 ^ 3 * A ^ 4 * H ^ 3 * v * P ^ 7) :=
              Nat.mul_le_mul_left _ hB2
        _ = 512 * 34 ^ 3 * 48 * 576 ^ 3 * (A * R) ^ 4 * H ^ 3 * v * P ^ 7 := by ring
        _ ≤ 512 * 34 ^ 3 * 48 * 576 ^ 3 * (8 * P) ^ 4 * H ^ 3 * v * P ^ 7 := by
              gcongr
        _ = (512 * 34 ^ 3 * 48 * 576 ^ 3 * 8 ^ 4 * H ^ 3 * v) * P ^ 11 := by ring
    have hB4 : R ^ 7 * P ≤ 512 * 34 ^ 3 * 48 * 576 ^ 3 * 8 ^ 4 * H ^ 3 * v :=
      Nat.le_of_mul_le_mul_right hB3 (by positivity)
    have hconst : 512 * 34 ^ 3 * 48 * 576 ^ 3 * 8 ^ 4 * 20 ^ 3 < 2 ^ 85 := by norm_num
    have hH3 : H ^ 3 ≤ 20 ^ 3 * ell ^ 3 * R ^ 3 := by
      calc H ^ 3 ≤ (20 * ell * R) ^ 3 := Nat.pow_le_pow_left hR 3
      _ = 20 ^ 3 * ell ^ 3 * R ^ 3 := by ring
    have hB5 : (R ^ 4 * P) * R ^ 3 < (2 ^ 85 * ell ^ 3 * v) * R ^ 3 := by
      calc
        (R ^ 4 * P) * R ^ 3 = R ^ 7 * P := by ring
        _ ≤ 512 * 34 ^ 3 * 48 * 576 ^ 3 * 8 ^ 4 * H ^ 3 * v := hB4
        _ ≤ 512 * 34 ^ 3 * 48 * 576 ^ 3 * 8 ^ 4 * (20 ^ 3 * ell ^ 3 * R ^ 3) * v := by
              gcongr
        _ = (512 * 34 ^ 3 * 48 * 576 ^ 3 * 8 ^ 4 * 20 ^ 3) * (ell ^ 3 * v * R ^ 3) := by ring
        _ < 2 ^ 85 * (ell ^ 3 * v * R ^ 3) := Nat.mul_lt_mul_of_pos_right hconst (by positivity)
        _ = (2 ^ 85 * ell ^ 3 * v) * R ^ 3 := by ring
    have hB6 : R ^ 4 * P < 2 ^ 85 * ell ^ 3 * v := Nat.lt_of_mul_lt_mul_right hB5
    have hB7 : v ^ 121 < (2 ^ 85 * ell ^ 3 * v) ^ 120 := by
      have ha : v ^ 96 ≤ (R ^ 5) ^ 96 := Nat.pow_le_pow_left hR5_v 96
      have hb : (v ^ 5) ^ 5 < (P ^ 24) ^ 5 := Nat.pow_lt_pow_left hP24 (by decide)
      calc
        v ^ 121 = v ^ 96 * (v ^ 5) ^ 5 := by ring
        _ ≤ (R ^ 5) ^ 96 * (v ^ 5) ^ 5 := Nat.mul_le_mul_right _ ha
        _ < (R ^ 5) ^ 96 * (P ^ 24) ^ 5 := Nat.mul_lt_mul_of_pos_left hb (by positivity)
        _ = (R ^ 4 * P) ^ 120 := by ring
        _ < (2 ^ 85 * ell ^ 3 * v) ^ 120 := Nat.pow_lt_pow_left hB6 (by decide)
    have hB8 : v * v ^ 120 < (2 ^ 10200 * ell ^ 360) * v ^ 120 := by
      have hl : v ^ 121 = v * v ^ 120 := by ring
      have hr : (2 ^ 85 * ell ^ 3 * v) ^ 120 = (2 ^ 10200 * ell ^ 360) * v ^ 120 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      rw [← hl, ← hr]
      exact hB7
    have hB9 : v < 2 ^ 10200 * ell ^ 360 := Nat.lt_of_mul_lt_mul_right hB8
    exact absurd (lt_trans hB9 hpoly) (lt_irrefl _)

end OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
  refine ⟨500, by decide, 2 ^ 32768, ?_⟩
  intro v H hv hHlo hHhi P hPlo hPhi
  dsimp only
  by_contra hnot
  have hnot' := Nat.le_of_not_lt hnot
  by_cases hP24 : P ^ 24 ≤ v ^ 5
  · refine OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1_H4.regime1_contradiction
      hv hHlo hHhi hPlo hP24 ?_ hnot'
    intro m hm
    obtain ⟨hmW, hlo, hhi⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, _, hex⟩ := Finset.mem_filter.mp hmW
    exact ⟨hlo, hhi, OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1_H4.hasMult_of_witness hex⟩
  · refine OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1_H4.regime2_contradiction
      hv hHlo hPlo hPhi (Nat.lt_of_not_le hP24) ?_ hnot'
    intro m hm
    obtain ⟨hmW, hlo, hhi⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, _, hex⟩ := Finset.mem_filter.mp hmW
    exact ⟨hlo, hhi, OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1_H4.hasMult_of_witness hex⟩
