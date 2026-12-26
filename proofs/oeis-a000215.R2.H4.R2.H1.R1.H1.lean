import OMAReductions.R_oeis_a000215_R2_H4_R2_H1_R1

-- Step oeis-a000215.R2.H4.R2.H1.R1.H1: finite check. For every 33 <= s <= 300 and odd 3 <= p <= s the kernel computes
-- 2^(4sp) mod ((4sp)^4 - 1) by binary exponentiation (pm, proved equal to b^e % m) and finds it
-- different from 1, so (4sp)^4 - 1 does not divide 2^(4sp) - 1.

private def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then pm m fuel (b ^ 2 % m) (e / 2) * b % m
    else pm m fuel (b ^ 2 % m) (e / 2)

private theorem pm_eq (m : ℕ) : ∀ fuel b e, e < 2 ^ fuel → pm m fuel b e = b ^ e % m
  | 0, b, e, h => by
    have he : e = 0 := by simpa using h
    subst he
    simp [pm]
  | fuel + 1, b, e, h => by
    have h2 : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at h
      omega
    have ih := pm_eq m fuel (b ^ 2 % m) (e / 2) h2
    unfold pm
    split_ifs with h0 h1
    · subst h0
      simp
    · rw [ih, ← Nat.pow_mod, Nat.mod_mul_mod]
      have hb : b ^ e = (b ^ 2) ^ (e / 2) * b := by
        rw [← pow_mul, ← pow_succ]
        congr 1
        omega
      rw [hb]
    · rw [ih, ← Nat.pow_mod]
      have hb : b ^ e = (b ^ 2) ^ (e / 2) := by
        rw [← pow_mul]
        congr 1
        omega
      rw [hb]
private def chk : Bool :=
  (List.range 301).all fun s => decide (s < 33) || (List.range (s + 1)).all fun p =>
    p % 2 == 0 || decide (p < 3) || pm ((4 * s * p) ^ 4 - 1) 20 2 (4 * s * p) != 1

set_option maxHeartbeats 0 in
private theorem all_ok : chk = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R2_H1_R1.H1 := by
  intro s p hs h33 hp hp2 hps _ hdvd
  have h1 := List.all_eq_true.mp all_ok s (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with h1 | h1
  · omega
  have h2 := List.all_eq_true.mp h1 p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at h2
  have hp2' := hp.two_le
  rcases h2 with (h2 | h2) | h2
  · rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h2) with h | h <;> omega
  · omega
  have hle : 4 * s * p ≤ 4 * 300 * 300 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hs) (hps.trans hs)
  have hN : 4 * 33 * 3 ≤ 4 * s * p := Nat.mul_le_mul (Nat.mul_le_mul_left 4 h33) (by omega)
  rw [pm_eq _ 20 _ _ (lt_of_le_of_lt hle (by norm_num))] at h2
  have h16 : (4 * 33 * 3) ^ 4 ≤ (4 * s * p) ^ 4 := Nat.pow_le_pow_left hN 4
  have hM : 1 < (4 * s * p) ^ 4 - 1 := by
    have : 2 ≤ (4 * 33 * 3) ^ 4 := by norm_num
    omega
  have hE : 1 ≤ 2 ^ (4 * s * p) := Nat.one_le_two_pow
  obtain ⟨c, hc⟩ := hdvd
  have e : 2 ^ (4 * s * p) = ((4 * s * p) ^ 4 - 1) * c + 1 := Nat.eq_add_of_sub_eq hE hc
  rw [e, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hM] at h2
  exact h2 rfl
