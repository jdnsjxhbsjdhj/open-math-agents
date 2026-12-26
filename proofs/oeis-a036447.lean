import OMAStatements.S_oeis_a036447
import Mathlib.Tactic
/-!
The two flags tracking leading and trailing digits also determine the
offset between n and twice the decimal scale k. The offset is exactly
3 + h.toNat + l.toNat, so we can carry it through each individual step.

Based on the digit reversal argument in #223134 by @1-13rm0d.
-/

-- Credit: @1-13rm0d, @qwe75983
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/223134

open Filter OMA.S_oeis_a036447
section
open Nat
def R : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => x % 10 * 10^k + R k (x/10)
lemma rl (k x) : R k x < 10^k := by
  induction k generalizing x with
  | zero => simp [R]
  | succ k ih =>
    have := ih (x/10)
    have := mul_le_mul_right (10^k) (show x%10 ≤ 9 by omega)
    rw [R, pow_succ]
    omega
lemma rd (l : List ℕ) (h : ∀ d ∈ l, d < 10) : R l.length (ofDigits 10 l) = ofDigits 10 l.reverse := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp_all [R, ofDigits_cons, ofDigits_append, add_mul_div_left, mod_eq_of_lt, div_eq_of_lt]
    ring
lemma rs (k m x) : R (k+m) x = R k (x/10^m) + 10^k * R m x := by
  induction m generalizing x with
  | zero => simp [R]
  | succ m ih =>
    rw [← add_assoc]
    simp only [R, ih, Nat.div_div_eq_div_mul, _root_.pow_succ', pow_add]
    ring
lemma E (x k) (a : 10 ≤ x / 10^k) (b : x / 10^k < 100) :
    ofDigits 10 (digits 10 x).reverse / 10^k = R 2 x ∧ ofDigits 10 (digits 10 x).reverse % 100 = R 2 (x / 10^k) := by
  have s : 0 < 10^k := by positivity
  have := (le_div_iff_mul_le s).1 a
  have := (div_lt_iff_lt_mul s).1 b
  have : (digits 10 x).length = k+2 := by
    have := (lt_digits_length_iff (b := 10) (k := k+1) (by decide) x).2 (by rw [pow_succ]; omega)
    have := (digits_length_le_iff (b := 10) (k := k+2) (by decide) x).2 (by rw [pow_add]; omega)
    omega
  rw [← rd _ fun _ => digits_lt_base (by decide), ofDigits_digits, this]
  exact ⟨by rw [rs, add_mul_div_left _ _ s, div_eq_of_lt (rl _ _), zero_add],
    by rw [add_comm, rs]; exact (add_mul_mod_self_left _ 100 _).trans (mod_eq_of_lt (rl 2 _))⟩
lemma P (x s) (hs : 0 < s) : 2*(x/s) ≤ 2*x/s ∧ 2*x/s < 2*(x/s)+2 :=
  ⟨(le_div_iff_mul_le hs).2 (by linarith [div_mul_le_self x s]), (div_lt_iff_lt_mul hs).2 (by linarith [lt_mul_div_succ x hs])⟩
def S (x k : ℕ) (h l : Bool) : Prop :=
  (if h then 80 ≤ x/10^k ∧ x/10^k < 90 else 20 ≤ x/10^k ∧ x/10^k < 25) ∧
  (if l then x%10 = 4 else x%100 = 61 ∨ x%100 = 71)
lemma A (n k h l) (H : S (a n) k h l) : S (a (n+1)) (k + if h then 1 else 0) l (!h) := by
  obtain ⟨p, p'⟩ := P (a n) (10^k) (by positivity)
  have hE := E (2*a n) (k + if h then 1 else 0)
  rw [a]
  cases h <;> cases l <;> simp [S, R, pow_succ, ← Nat.div_div_eq_div_mul] at * <;>
  obtain ⟨⟨u, v⟩, w⟩ := H <;> obtain ⟨t, b⟩ := hE (by omega) (by omega) <;>
  generalize 2 * a n / 10 ^ k = q, a n / 10 ^ k = c at * <;>
  interval_cases c <;> interval_cases q <;> omega

lemma B (n) (hn : 6 ≤ n) : ∃ k, (10^(k+1) ≤ a n ∧ a n < 10^(k+2)) ∧ n ≤ 2*k+5 ∧ 2*k ≤ n := by
  have inv : ∃ k h l, S (a n) k h l ∧ n = 2*k + 3 + h.toNat + l.toNat := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨1, false, true, by unfold S; decide⟩
    | succ n _ ih =>
      obtain ⟨k,h,l,H,e⟩ := ih
      exact ⟨_,_,_, A _ _ _ _ H, by cases h <;> simp_all; omega⟩
  obtain ⟨k,h,l,⟨H,_⟩,e⟩ := inv
  refine ⟨k, ?_⟩
  have s : 0 < 10^k := by positivity
  rw [_root_.pow_succ', show 10^(k+2) = 100*10^k by ring, ← le_div_iff_mul_le s, ← div_lt_iff_lt_mul s]
  cases h <;> cases l <;> simp_all <;> omega
end
open Real in
theorem OMA.solution : type_of% @OMA.S_oeis_a036447.main := by
  let c := log 10 * (1/2)
  let e (n : ℕ) := 3 * log 10 / n
  have b : ∀ᶠ n : ℕ in atTop, 0 < (a n : ℝ) ∧ c - e n ≤ log (a n) * (1/n) ∧ log (a n) * (1/n) ≤ c + e n := by
    filter_upwards [eventually_ge_atTop 6] with n hn
    obtain ⟨k, ⟨h1, h2⟩, h3, h4⟩ := B n hn
    have p : (0:ℝ) < 10^(k+1) := by positivity
    have q : (10:ℝ)^(k+1) ≤ a n := by exact_mod_cast h1
    have r : (a n : ℝ) ≤ 10^(k+2) := by exact_mod_cast h2.le
    have := Nat.mono_cast (α := ℝ) h3
    have := Nat.mono_cast (α := ℝ) h4
    have : (0:ℝ) < n := by positivity
    have := log_le_log p q
    have := log_le_log (p.trans_le q) r
    have := log_pos (by norm_num : (1:ℝ) < 10)
    simp only [log_pow] at *
    refine ⟨p.trans_le q, ?_, ?_⟩ <;> dsimp [c, e] <;> field_simp <;> push_cast at * <;> nlinarith
  have t : Tendsto e atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have l := tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub t)
    (by simpa using tendsto_const_nhds.add t) (b.mono fun _ h => h.2.1) (b.mono fun _ h => h.2.2)
  rw [sqrt_eq_rpow, rpow_def_of_pos (by norm_num)]
  refine ((continuous_exp.tendsto c).comp l).congr' ?_
  filter_upwards [b] with n h
  simp [rpow_def_of_pos h.1]
