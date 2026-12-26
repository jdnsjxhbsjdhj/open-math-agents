import OMAReductions.R_oeis_a102483_R1_H2_R1_H1_R1

/- A word has low ternary digits 0 or 2, followed by a single leading 1.
   In particular a 1 with any higher nonzero digit rules it out. -/
private def possible : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, x => if x % 3 = 1 then x == 1 else possible k (x / 3)

private theorem word_possible (k : ℕ) (w : List ℕ) (hw : ∀ d ∈ w, d ≤ 1) :
    possible k ((3 ^ w.length + 2 * Nat.ofDigits 3 w) % 3 ^ k) = true := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    cases w with
    | nil =>
      have h : 1 < 3 ^ (k + 1) := one_lt_pow₀ (by decide) (by omega)
      simp [Nat.ofDigits, Nat.mod_eq_of_lt h, possible]
    | cons d w =>
      have hd := hw d (by simp)
      have ht := ih w (fun e he => hw e (List.mem_cons_of_mem _ he))
      let y := 3 ^ w.length + 2 * Nat.ofDigits 3 w
      have hy : 3 ^ (d :: w).length + 2 * Nat.ofDigits 3 (d :: w) = 2*d + 3*y := by
        simp only [Nat.ofDigits_cons, List.length_cons, pow_succ, y]
        ring
      rw [hy, pow_succ' 3 k, possible, Nat.mod_mod_of_dvd _ (dvd_mul_right 3 _),
          if_neg (by omega), Nat.mod_mul_right_div_self, show (2*d + 3*y)/3 = y by omega]
      exact ht

private def modulus : ℕ := 3 * 3 ^ 20

-- Compute the first residue by modular squaring.
private def residue : ℕ → ℕ → ℕ
  | 0, _ => 1
  | s + 1, a => (residue s (a / 2) ^ 2 * 4 ^ (a % 2)) % modulus

private theorem residue_eq (s a : ℕ) (ha : a < 2 ^ s) :
    4 ^ a % modulus = residue s a := by
  induction s generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    subst a
    rfl
  | succ s ih =>
    rw [pow_succ] at ha
    have hr : 4 ^ (a / 2) ≡ residue s (a / 2) [MOD modulus] := by
      change 4 ^ (a / 2) % modulus = residue s (a / 2) % modulus
      rw [← ih (a / 2) (by omega), Nat.mod_mod]
    have h : (4 : ℕ) ^ a = (4 ^ (a / 2)) ^ 2 * 4 ^ (a % 2) := by
      rw [← pow_mul, ← pow_add, show a/2 * 2 + a%2 = a by omega]
    rw [h, residue]
    exact (hr.pow 2).mul_right _

-- The next exponent only requires multiplication by four.
private def scan : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, x => (!possible 20 (x / 3)) && scan k (x * 4 % modulus)

private theorem covers (k a i : ℕ) (hi : i < k)
    (h : scan k (4 ^ a % modulus) = true) :
    possible 20 (4 ^ (a + i) % modulus / 3) = false := by
  induction k generalizing a i with
  | zero => omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true, Bool.not_eq_true'] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [show a + (i + 1) = a + 1 + i by omega]
      apply ih (a + 1) i (by omega)
      rw [pow_succ, Nat.mul_mod (4 ^ a) 4]
      exact h.2

private theorem exclude (a : ℕ) (h : possible 20 (4 ^ a % modulus / 3) = false)
    (w : List ℕ) (hw : ∀ d ∈ w, d ≤ 1) :
    (4 ^ a - 1) / 3 ≠ 3 ^ w.length + 2 * Nat.ofDigits 3 w := by
  intro he
  have hm : 4 ^ a % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have he' : 4 ^ a / 3 = 3 ^ w.length + 2 * Nat.ofDigits 3 w := by
    have hu := Nat.mod_add_div (4 ^ a) 3
    rw [hm, add_comm] at hu
    rw [← hu, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at he
    exact he
  rw [modulus, Nat.mod_mul_right_div_self, he', word_possible 20 w hw] at h
  contradiction

set_option maxRecDepth 8192 in
private theorem checked : scan 1001 (residue 29 500000001) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a102483_R1_H2_R1_H1_R1.H1 := by
  intro n hn hu w hw
  apply exclude _ _ w hw
  rw [show n + 1 = 500000001 + (n - 500000000) by omega]
  apply covers 1001 _ _ (by omega)
  rw [residue_eq 29 _ (by decide)]
  exact checked
