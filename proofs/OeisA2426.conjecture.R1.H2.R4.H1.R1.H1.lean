import OMAReductions.R_OeisA2426_conjecture_R1_H2_R4_H1_R1

/-!
Proof of `OeisA2426.conjecture.R1.H2.R4.H1.R1.H1`.
Among `3 < n ≤ 303`, only `n = 273` satisfies `3 ∣ n`, `2 ∉ Nat.digits 3 n`, and
`3 ∣ ((Nat.digits 3 n).zip (Nat.digits 3 n).tail).count (0, 1)`.
At `n = 273` and prime divisor `p = 7`, `Nat.digits 7 273 = [0, 4, 5]`, giving
`a 0 * a 4 * a 5 = 1 * 19 * 51 = 969 ≡ 3 [MOD 7] ≠ 1`, so the hypothesis is vacuous.
-/

namespace OMA.P_OeisA2426_conjecture_R1_H2_R4_H1_R1_H1

open OeisA2426

private def digits3 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else (n % 3) :: digits3 f (n / 3)

private lemma digits3_eq : ∀ f n, n < 3 ^ f → digits3 f n = Nat.digits 3 n
  | 0, n, hlt => by
    have : n = 0 := by simp at hlt; omega
    subst this; simp [digits3]
  | f + 1, n, hlt => by
    simp only [digits3]
    by_cases h0 : n = 0
    · subst h0; simp
    · rw [if_neg h0, Nat.digits_of_two_le_of_pos (by decide) (by omega)]
      congr 1
      apply digits3_eq f (n / 3)
      rw [pow_succ'] at hlt
      exact Nat.div_lt_of_lt_mul hlt

private def chk (n : ℕ) : Bool :=
  let ds := digits3 6 n
  decide (n = 273) || decide (n % 3 ≠ 0) || decide (2 ∈ ds) ||
    decide ((ds.zip ds.tail).count (0, 1) % 3 ≠ 0)

private def chkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => chk lo && chkRange (lo + 1) n

private lemma chkRange_sound (lo n : ℕ) (h : chkRange lo n = true) :
    ∀ m, lo ≤ m → m < lo + n → chk m = true := by
  induction n generalizing lo with
  | zero => intro m h1 h2; omega
  | succ n ih =>
    simp only [chkRange, Bool.and_eq_true] at h
    intro m h1 h2
    by_cases heq : m = lo
    · subst heq; exact h.1
    · exact ih (lo + 1) h.2 m (by omega) (by omega)

private lemma chk_0 : chkRange 4 20 = true := by decide
private lemma chk_1 : chkRange 24 20 = true := by decide
private lemma chk_2 : chkRange 44 20 = true := by decide
private lemma chk_3 : chkRange 64 20 = true := by decide
private lemma chk_4 : chkRange 84 20 = true := by decide
private lemma chk_5 : chkRange 104 20 = true := by decide
private lemma chk_6 : chkRange 124 20 = true := by decide
private lemma chk_7 : chkRange 144 20 = true := by decide
private lemma chk_8 : chkRange 164 20 = true := by decide
private lemma chk_9 : chkRange 184 20 = true := by decide
private lemma chk_10 : chkRange 204 20 = true := by decide
private lemma chk_11 : chkRange 224 20 = true := by decide
private lemma chk_12 : chkRange 244 20 = true := by decide
private lemma chk_13 : chkRange 264 20 = true := by decide
private lemma chk_14 : chkRange 284 20 = true := by decide

private lemma chk_all (m : ℕ) (hlo : 4 ≤ m) (hm : m < 304) : chk m = true := by
  if h0 : m < 24 then
    exact chkRange_sound 4 20 chk_0 m (by omega) h0
  else
  if h1 : m < 44 then
    exact chkRange_sound 24 20 chk_1 m (by omega) h1
  else
  if h2 : m < 64 then
    exact chkRange_sound 44 20 chk_2 m (by omega) h2
  else
  if h3 : m < 84 then
    exact chkRange_sound 64 20 chk_3 m (by omega) h3
  else
  if h4 : m < 104 then
    exact chkRange_sound 84 20 chk_4 m (by omega) h4
  else
  if h5 : m < 124 then
    exact chkRange_sound 104 20 chk_5 m (by omega) h5
  else
  if h6 : m < 144 then
    exact chkRange_sound 124 20 chk_6 m (by omega) h6
  else
  if h7 : m < 164 then
    exact chkRange_sound 144 20 chk_7 m (by omega) h7
  else
  if h8 : m < 184 then
    exact chkRange_sound 164 20 chk_8 m (by omega) h8
  else
  if h9 : m < 204 then
    exact chkRange_sound 184 20 chk_9 m (by omega) h9
  else
  if h10 : m < 224 then
    exact chkRange_sound 204 20 chk_10 m (by omega) h10
  else
  if h11 : m < 244 then
    exact chkRange_sound 224 20 chk_11 m (by omega) h11
  else
  if h12 : m < 264 then
    exact chkRange_sound 244 20 chk_12 m (by omega) h12
  else
  if h13 : m < 284 then
    exact chkRange_sound 264 20 chk_13 m (by omega) h13
  else
    exact chkRange_sound 284 20 chk_14 m (by omega) hm

private lemma digits7_273 : Nat.digits 7 273 = [0, 4, 5] := by
  rw [Nat.digits_of_two_le_of_pos (by decide) (by decide)]
  rw [show 273 % 7 = 0 by decide, show 273 / 7 = 39 by decide]
  rw [Nat.digits_of_two_le_of_pos (by decide) (by decide)]
  rw [show 39 % 7 = 4 by decide, show 39 / 7 = 5 by decide]
  rw [Nat.digits_of_two_le_of_pos (by decide) (by decide)]
  rw [show 5 % 7 = 5 by decide, show 5 / 7 = 0 by decide, Nat.digits_zero]

private lemma a_0_eq : a 0 = 1 := by decide
private lemma a_4_eq : a 4 = 19 := by decide
private lemma a_5_eq : a 5 = 51 := by decide

theorem solve : OMA.R_OeisA2426_conjecture_R1_H2_R4_H1_R1.H1 := by
  intro n hlo hle _ h3 hno2 hcnt hprod
  exfalso
  have hc := chk_all n (by omega) (by omega)
  unfold chk at hc
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  have hds : digits3 6 n = Nat.digits 3 n := digits3_eq 6 n (by omega)
  rw [hds] at hc
  rcases hc with ((rfl | hne3) | h2in) | hnecnt
  · have h7 := hprod 7 (by decide) (by decide)
    rw [digits7_273] at h7
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      a_0_eq, a_4_eq, a_5_eq] at h7
    revert h7; decide
  · exact hne3 (Nat.mod_eq_zero_of_dvd h3)
  · exact hno2 h2in
  · exact hnecnt (Nat.mod_eq_zero_of_dvd hcnt)

end OMA.P_OeisA2426_conjecture_R1_H2_R4_H1_R1_H1

theorem OMA.solution : OMA.R_OeisA2426_conjecture_R1_H2_R4_H1_R1.H1 :=
  OMA.P_OeisA2426_conjecture_R1_H2_R4_H1_R1_H1.solve
