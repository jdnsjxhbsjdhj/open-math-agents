import OMAReductions.R_OeisA249609_conjecture_R2_H2_R1_H1_R1

-- Step OeisA249609.conjecture.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA249609.conjecture.R2.H2.R1.H1.R1
-- Credit: @meat-daemon-404
-- H1 := ∀ e : ℕ, 5 ≤ e → e ≤ 305 → OeisA249609.isEvil ((2 ^ e).choose 2) = false →     (∀ k : ℕ, 3 ≤ k → k ≤ 8 → OeisA249609.isEvil ((2 ^ e).choose k) = false) →     ∃ k : ℕ, 9 ≤ k ∧ k ≤ 2 ^ (e - 1) ∧       OeisA249609.isEvil ((2 ^ e).choose k) = true

namespace A249609Small

-- Credit: @julianibarz
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/reductions/OeisA249609.conjecture.R2.lean#L16-L26 (via LTS Wiki)
private lemma count_ones_append (high k low : ℕ) (hlow : low < 2 ^ k) :
    (Nat.digits 2 (high * 2 ^ k + low)).count 1 =
      (Nat.digits 2 high).count 1 + (Nat.digits 2 low).count 1 := by
  by_cases hhigh : high = 0
  · simp [hhigh]
  have hlen := (Nat.digits_length_le_iff (by norm_num : 1 < (2 : ℕ)) low).mpr hlow
  have h := Nat.digits_append_zeroes_append_digits (b := 2) (m := high) (n := low)
    (k := k - (Nat.digits 2 low).length) (by norm_num) (Nat.pos_of_ne_zero hhigh)
  rw [Nat.add_sub_of_le hlen] at h
  rw [show high * 2 ^ k + low = low + 2 ^ k * high by ac_rfl, ← h]
  simp [List.count_replicate, Nat.add_comm]

-- The r-th octal digit is the number of ones in the six-bit block r.
def block (r : ℕ) : ℕ :=
  5266721624626081916652898579601397356032429460333936579656 / 8 ^ r % 8

lemma block_eq : ∀ r ∈ List.range 64, block r = (Nat.digits 2 r).count 1 := by
  decide +kernel

-- If the block budget runs out, use the original count on the remaining bits.
def weight : ℕ → ℕ → ℕ
  | 0, n => (Nat.digits 2 n).count 1
  | f + 1, n => if n = 0 then 0 else weight f (n / 64) + block (n % 64)

lemma weight_eq (f n : ℕ) : weight f n = (Nat.digits 2 n).count 1 := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    by_cases hn : n = 0
    · simp [weight, hn]
    · have hb := Nat.mod_lt n (by decide : 0 < 64)
      rw [weight, if_neg hn, ih, block_eq _ (List.mem_range.mpr hb)]
      have h := count_ones_append (n / 64) 6 (n % 64) hb
      rw [show n / 64 * 2 ^ 6 + n % 64 = n by norm_num; omega] at h
      exact h.symm

-- The residues give small columns, with five adjustments in the class 17 mod 24.
def col (e : ℕ) : ℕ :=
  if e % 2 = 0 then 2
  else if 5 ≤ e % 8 then 5
  else if e % 24 = 9 then 7
  else if e % 24 = 11 then 8
  else if e % 24 ≠ 17 then 6
  else if e = 89 ∨ e = 113 then 11
  else if e = 137 then 10
  else if e = 209 then 23
  else if e = 305 then 13
  else 9

-- Descending factorials only recurse on the small column number.
def test (e k : ℕ) : Bool :=
  weight 800 ((2 ^ e : ℕ).descFactorial k / k.factorial) % 2 == 0

lemma test_eq (e k : ℕ) : test e k = OeisA249609.isEvil ((2 ^ e).choose k) := by
  rw [test, weight_eq, ← Nat.choose_eq_descFactorial_div_factorial]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma rows : ∀ e ∈ List.range 306, 5 ≤ e →
    2 ≤ col e ∧ col e ≤ 2 ^ (e - 1) ∧ test e (col e) = true := by
  decide +kernel

end A249609Small

open A249609Small in
theorem OMA.solution : OMA.R_OeisA249609_conjecture_R2_H2_R1_H1_R1.H1 := by
  intro e hlo hhi htwo hrest
  obtain ⟨hk, hu, ht⟩ := rows e (List.mem_range.mpr (by omega)) hlo
  rw [test_eq] at ht
  refine ⟨col e, ?_, hu, ht⟩
  by_contra! h
  have hf : OeisA249609.isEvil ((2 ^ e).choose (col e)) = false := by
    by_cases he : col e = 2
    · rw [he]
      exact htwo
    · exact hrest (col e) (by omega) (by omega)
  rw [hf] at ht
  contradiction
