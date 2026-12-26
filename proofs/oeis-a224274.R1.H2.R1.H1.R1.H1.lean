import OMAReductions.R_oeis_a224274_R1_H2_R1_H1_R1

-- Step oeis-a224274.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a224274.R1.H2.R1.H1.R1
-- Credit: @justinehler

open Finset Nat

private theorem a_eq_choose {n : ℕ} (hn : 0 < n) :
    OMA.S_oeis_a224274.a n = (4 * n - 1).choose (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have htop : 4 * (k + 1) - 1 = 4 * k + 3 := by omega
  have hsucc : 4 * k + 3 + 1 = 4 * (k + 1) := by omega
  have h := Nat.add_one_mul_choose_eq (4 * k + 3) k
  rw [hsucc] at h
  have hchoose : 4 * (4 * k + 3).choose k = (4 * (k + 1)).choose (k + 1) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  simp [OMA.S_oeis_a224274.a, htop, ← hchoose]

private theorem even_carry_filter {m : ℕ} (hm151 : m ≤ 151) (hodd : Odd m)
    (hc : ∀ j : ℕ, 0 < j → (m - 1) % 2 ^ j + (3 * m) % 2 ^ j < 2 ^ j) :
    m = 1 ∨ m = 3 ∨ m = 11 ∨ m = 43 := by
  obtain ⟨k, rfl⟩ := hodd
  have hmod_step : ∀ {P : ℕ}, 2 ∣ P → 0 < P →
      (2 * k) % P + (3 * (2 * k + 1)) % P < P →
      ((2 * k + 1) % P - 1) + (3 * ((2 * k + 1) % P)) % P < P := by
    intro P h2P hP h
    have hlt : (2 * k) % P + 1 < P := by
      have h1 : (2 * k) % P < P := Nat.mod_lt _ hP
      have h2 : (2 * k) % P % 2 = 0 := by rw [Nat.mod_mod_of_dvd _ h2P]; omega
      have h3 : P % 2 = 0 := Nat.mod_eq_zero_of_dvd h2P
      omega
    have hr : (2 * k + 1) % P = (2 * k) % P + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < P), Nat.mod_eq_of_lt hlt]
    have h3 : (3 * (2 * k + 1)) % P = (3 * ((2 * k + 1) % P)) % P := by
      rw [Nat.mul_mod, Nat.mul_mod (a := 3), Nat.mod_mod]
    rw [← h3, hr, Nat.add_sub_cancel]
    exact h
  have hstep : ∀ j : ℕ, 0 < j →
      ((2 * k + 1) % 2 ^ j - 1) + (3 * ((2 * k + 1) % 2 ^ j)) % 2 ^ j < 2 ^ j := by
    intro j hj
    exact hmod_step (dvd_pow_self 2 hj.ne') (by positivity) (by simpa using hc j hj)
  have hhalf : ∀ {P : ℕ}, 0 < P → (2 * k + 1) % (2 * P) = (2 * k + 1) % P ∨
      (2 * k + 1) % (2 * P) = (2 * k + 1) % P + P := by
    intro P hP
    have hdiv := Nat.mod_add_div ((2 * k + 1) % (2 * P)) P
    have hlt : (2 * k + 1) % (2 * P) < 2 * P := Nat.mod_lt _ (by omega)
    have hm : ((2 * k + 1) % (2 * P)) % P = (2 * k + 1) % P :=
      Nat.mod_mod_of_dvd _ ⟨2, by ring⟩
    have hqlt : ((2 * k + 1) % (2 * P)) / P < 2 :=
      Nat.div_lt_of_lt_mul (by linarith)
    rw [hm] at hdiv
    generalize ((2 * k + 1) % (2 * P)) / P = q at hqlt hdiv
    match q with
    | 0 => left; rw [mul_zero, add_zero] at hdiv; exact hdiv.symm
    | 1 => right; rw [mul_one] at hdiv; exact hdiv.symm
    | q + 2 => omega
  have h2 : (2 * k + 1) % 4 = 1 ∨ (2 * k + 1) % 4 = 3 := by
    have := hhalf (P := 2) (by decide)
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    omega
  have h3 : (2 * k + 1) % 8 = 1 ∨ (2 * k + 1) % 8 = 3 := by
    have hs := hstep 3 (by decide); norm_num at hs
    have hh := hhalf (P := 4) (by decide)
    rcases h2 with h | h <;> rw [h] at hh <;>
      rcases hh with h' | h' <;> rw [h'] at hs ⊢ <;> norm_num at hs <;> omega
  have h4 : (2 * k + 1) % 16 = 1 ∨ (2 * k + 1) % 16 = 3 ∨ (2 * k + 1) % 16 = 11 := by
    have hs := hstep 4 (by decide); norm_num at hs
    have hh := hhalf (P := 8) (by decide)
    rcases h3 with h | h <;> rw [h] at hh <;>
      rcases hh with h' | h' <;> rw [h'] at hs ⊢ <;> norm_num at hs <;> omega
  have h5 : (2 * k + 1) % 32 = 1 ∨ (2 * k + 1) % 32 = 3 ∨ (2 * k + 1) % 32 = 11 := by
    have hs := hstep 5 (by decide); norm_num at hs
    have hh := hhalf (P := 16) (by decide)
    rcases h4 with h | h | h <;> rw [h] at hh <;>
      rcases hh with h' | h' <;> rw [h'] at hs ⊢ <;> norm_num at hs <;> omega
  have h6 : (2 * k + 1) % 64 = 1 ∨ (2 * k + 1) % 64 = 3 ∨ (2 * k + 1) % 64 = 11 ∨
      (2 * k + 1) % 64 = 43 := by
    have hs := hstep 6 (by decide); norm_num at hs
    have hh := hhalf (P := 32) (by decide)
    rcases h5 with h | h | h <;> rw [h] at hh <;>
      rcases hh with h' | h' <;> rw [h'] at hs ⊢ <;> norm_num at hs <;> omega
  have h7 : (2 * k + 1) % 128 = 1 ∨ (2 * k + 1) % 128 = 3 ∨ (2 * k + 1) % 128 = 11 ∨
      (2 * k + 1) % 128 = 43 := by
    have hs := hstep 7 (by decide); norm_num at hs
    have hh := hhalf (P := 64) (by decide)
    rcases h6 with h | h | h | h <;> rw [h] at hh <;>
      rcases hh with h' | h' <;> rw [h'] at hs ⊢ <;> norm_num at hs <;> omega
  have h8 : (2 * k + 1) % 256 = 1 ∨ (2 * k + 1) % 256 = 3 ∨ (2 * k + 1) % 256 = 11 ∨
      (2 * k + 1) % 256 = 43 := by
    have hs := hstep 8 (by decide); norm_num at hs
    have hh := hhalf (P := 128) (by decide)
    rcases h7 with h | h | h | h <;> rw [h] at hh <;>
      rcases hh with h' | h' <;> rw [h'] at hs ⊢ <;> norm_num at hs <;> omega
  have hlt : 2 * k + 1 < 256 := by omega
  rw [Nat.mod_eq_of_lt hlt] at h8
  exact h8

private theorem prod_Ico_two_mul (f : ℕ → ℕ) :
    ∀ n : ℕ, 1 ≤ n →
      ∏ i ∈ Finset.Ico 1 (2 * n), f i =
        (∏ j ∈ Finset.range n, f (2 * j + 1)) * (∏ j ∈ Finset.Ico 1 n, f (2 * j))
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := prod_Ico_two_mul f (n + 1) (by omega)
    have h1 : 2 * (n + 2) = (2 * (n + 1) + 1) + 1 := by omega
    have h2 : 2 * (n + 1) + 1 = 2 * (n + 1) + 1 := rfl
    rw [h1, Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega), ih]
    conv_rhs => rw [Finset.prod_range_succ, Finset.prod_Ico_succ_top (by omega)]
    ring

private theorem descFactorial_eq_prod_Ico (m k : ℕ) :
    (m + k).descFactorial k = ∏ i ∈ Finset.Ico 1 (k + 1), (m + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Ico_succ_top (by omega)]
    have hstep : (m + (k + 1)).descFactorial (k + 1) =
        (m + (k + 1)) * (m + k).descFactorial k := by
      have hsucc := Nat.succ_descFactorial_succ (m + k) k
      simpa [Nat.add_assoc] using hsucc
    rw [hstep, ih]
    ring

private theorem choose_four_mul_two_mod_four {n : ℕ} (hn : 1 ≤ n) (heven : 2 ∣ n) :
    (4 * (2 * n) - 1).choose (2 * n - 1) ≡ (4 * n - 1).choose (n - 1) [MOD 4] := by
  have hL : (2 * n - 1)! * (4 * (2 * n) - 1).choose (2 * n - 1) =
      ∏ i ∈ Finset.Ico 1 (2 * n), (6 * n + i) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose (4 * (2 * n) - 1) (2 * n - 1)
    rw [← h1]
    have h2 := descFactorial_eq_prod_Ico (6 * n) (2 * n - 1)
    have ha : 6 * n + (2 * n - 1) = 4 * (2 * n) - 1 := by omega
    have hb : 2 * n - 1 + 1 = 2 * n := by omega
    simpa [ha, hb] using h2
  have hR : (n - 1)! * (4 * n - 1).choose (n - 1) =
      ∏ i ∈ Finset.Ico 1 n, (3 * n + i) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose (4 * n - 1) (n - 1)
    rw [← h1]
    have h2 := descFactorial_eq_prod_Ico (3 * n) (n - 1)
    have ha : 3 * n + (n - 1) = 4 * n - 1 := by omega
    have hb : n - 1 + 1 = n := by omega
    simpa [ha, hb] using h2
  have hfacL : (2 * n - 1)! = ∏ i ∈ Finset.Ico 1 (2 * n), i := by
    have h := descFactorial_eq_prod_Ico 0 (2 * n - 1)
    have hb : 2 * n - 1 + 1 = 2 * n := by omega
    simpa [hb, Nat.descFactorial_self] using h
  have hfacR : (n - 1)! = ∏ i ∈ Finset.Ico 1 n, i := by
    have h := descFactorial_eq_prod_Ico 0 (n - 1)
    have hb : n - 1 + 1 = n := by omega
    simpa [hb, Nat.descFactorial_self] using h
  have hsplitL := prod_Ico_two_mul (fun i => 6 * n + i) n hn
  have hsplitF := prod_Ico_two_mul (fun i => i) n hn
  have hevL : ∏ j ∈ Finset.Ico 1 n, (6 * n + 2 * j) =
      2 ^ (n - 1) * ∏ j ∈ Finset.Ico 1 n, (3 * n + j) := by
    calc ∏ j ∈ Finset.Ico 1 n, (6 * n + 2 * j)
        = ∏ j ∈ Finset.Ico 1 n, (2 * (3 * n + j)) := by
            refine Finset.prod_congr rfl fun j _ => by ring
      _ = (∏ _j ∈ Finset.Ico 1 n, 2) * ∏ j ∈ Finset.Ico 1 n, (3 * n + j) :=
            Finset.prod_mul_distrib
      _ = 2 ^ (n - 1) * ∏ j ∈ Finset.Ico 1 n, (3 * n + j) := by
            simp [Finset.prod_const, Nat.card_Ico]
  have hevF : ∏ j ∈ Finset.Ico 1 n, (2 * j) =
      2 ^ (n - 1) * ∏ j ∈ Finset.Ico 1 n, j := by
    calc ∏ j ∈ Finset.Ico 1 n, (2 * j)
        = (∏ _j ∈ Finset.Ico 1 n, 2) * ∏ j ∈ Finset.Ico 1 n, j :=
            Finset.prod_mul_distrib
      _ = 2 ^ (n - 1) * ∏ j ∈ Finset.Ico 1 n, j := by
            simp [Finset.prod_const, Nat.card_Ico]
  set P := ∏ j ∈ Finset.range n, (2 * j + 1)
  set Q := ∏ j ∈ Finset.range n, (6 * n + (2 * j + 1))
  have heq : (2 ^ (n - 1) * (n - 1)!) * ((4 * (2 * n) - 1).choose (2 * n - 1) * P) =
      (2 ^ (n - 1) * (n - 1)!) * ((4 * n - 1).choose (n - 1) * Q) := by
    have hL' : (2 * n - 1)! * (4 * (2 * n) - 1).choose (2 * n - 1) =
        Q * (2 ^ (n - 1) * ((n - 1)! * (4 * n - 1).choose (n - 1))) := by
      rw [hL, hsplitL, hevL, hR]
    have hF' : (2 * n - 1)! = P * (2 ^ (n - 1) * (n - 1)!) := by
      rw [hfacL, hsplitF, hevF, ← hfacR]
    rw [hF'] at hL'
    linarith
  have hcancel : (4 * (2 * n) - 1).choose (2 * n - 1) * P =
      (4 * n - 1).choose (n - 1) * Q :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity) (Nat.factorial_pos _)) heq
  have hQP : Q ≡ P [MOD 4] := by
    refine Nat.ModEq.prod fun j _ => ?_
    obtain ⟨t, ht⟩ := heven
    rw [Nat.ModEq]
    omega
  have hPcop : Nat.Coprime P 4 := by
    have hodd : Odd P := by
      refine Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun j _ => ?_
      exact ⟨j, by ring⟩
    have : Nat.Coprime P 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
      obtain ⟨k, hk⟩ := hodd; omega).symm
    exact this.pow_right 2
  have hmod : (4 * (2 * n) - 1).choose (2 * n - 1) * P ≡
      (4 * n - 1).choose (n - 1) * P [MOD 4] := by
    rw [hcancel]
    exact Nat.ModEq.mul_left _ hQP
  exact hmod.cancel_right_of_coprime hPcop.symm

private theorem choose_four_pow_two_mod_four :
    ∀ e : ℕ, 1 ≤ e → (4 * 2 ^ e - 1).choose (2 ^ e - 1) ≡ 3 [MOD 4]
  | 0, h => by omega
  | 1, _ => by
    change (7 : ℕ).choose 3 ≡ 3 [MOD 4]
    norm_num [Nat.ModEq, Nat.choose]
  | e + 2, _ => by
    have ih := choose_four_pow_two_mod_four (e + 1) (by omega)
    have hstep := choose_four_mul_two_mod_four (n := 2 ^ (e + 1)) Nat.one_le_two_pow
      ⟨2 ^ e, by ring⟩
    have hpow : 2 * 2 ^ (e + 1) = 2 ^ (e + 2) := by ring
    rw [hpow] at hstep
    exact hstep.trans ih

private theorem choose_mod_prime_step {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    (4 * (p * m) - 1).choose (p * m - 1) ≡ (4 * m - 1).choose (m - 1) [MOD p] := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have htop : 4 * (p * m) - 1 = (p - 1) + p * (4 * m - 1) := by
    have : 1 ≤ 4 * m := by omega
    zify [hp, this, show 1 ≤ 4 * (p * m) by nlinarith]
    ring
  have hbot : p * m - 1 = (p - 1) + p * (m - 1) := by
    zify [hp, hm, show 1 ≤ p * m by nlinarith]
    ring
  have hmod1 : (4 * (p * m) - 1) % p = p - 1 := by
    rw [htop, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv1 : (4 * (p * m) - 1) / p = 4 * m - 1 := by
    rw [htop, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
  have hmod2 : (p * m - 1) % p = p - 1 := by
    rw [hbot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv2 : (p * m - 1) / p = m - 1 := by
    rw [hbot, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := 4 * (p * m) - 1) (k := p * m - 1)
  simpa [hmod1, hdiv1, hmod2, hdiv2] using hluc

private theorem choose_15_3 : (15 : ℕ).choose 3 = 455 := by decide

private theorem choose_7_1 : (7 : ℕ).choose 1 = 7 := by decide

private theorem choose_23_5 : (23 : ℕ).choose 5 = 33649 := by decide

theorem OMA.solution : OMA.R_oeis_a224274_R1_H2_R1_H1_R1.H1 := by
  intro n h4 h304 heven hcarry hcong
  have hpos : 0 < n := by omega
  rw [a_eq_choose hpos] at hcong
  obtain ⟨e, m, hmodd, hn⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
  have hepos : 0 < e := by
    by_contra h
    have he0 : e = 0 := by omega
    rw [he0, pow_zero, one_mul] at hn
    subst hn
    obtain ⟨a, ha⟩ := heven
    obtain ⟨b, hb⟩ := hmodd
    omega
  have hm151 : m ≤ 151 := by
    have h2 : 2 ≤ 2 ^ e := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hepos
    have hmul : 2 * m ≤ 2 ^ e * m := Nat.mul_le_mul_right m h2
    have hle : 2 ^ e * m ≤ 304 := hn ▸ h304
    have : 2 * m ≤ 304 := le_trans hmul hle
    obtain ⟨b, hb⟩ := hmodd
    omega
  have hmcarry : ∀ j : ℕ, 0 < j → (m - 1) % 2 ^ j + (3 * m) % 2 ^ j < 2 ^ j :=
    fun j hj => hcarry 2 e m j Nat.prime_two hepos
      (fun h => by obtain ⟨b, hb⟩ := hmodd; omega) hn hj
  have hmcases := even_carry_filter hm151 hmodd hmcarry
  rcases hmcases with rfl | rfl | rfl | rfl
  · -- m = 1: n = 2^e, 2 ≤ e ≤ 8
    rw [mul_one] at hn
    have he2 : 2 ≤ e := by
      by_contra h
      have he1 : e = 1 := by omega
      rw [he1] at hn
      norm_num at hn
      omega
    subst hn
    have hmod4 := choose_four_pow_two_mod_four e (by omega)
    have h4dvd : 4 ∣ (2 ^ e) ^ 3 := by
      have : 4 ∣ 2 ^ e := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ∣ 2 ^ e := Nat.pow_dvd_pow 2 he2
      exact dvd_trans this (dvd_pow_self _ (by norm_num))
    have h1 : (4 * 2 ^ e - 1).choose (2 ^ e - 1) ≡ 1 [MOD 4] := hcong.of_dvd h4dvd
    have : 3 ≡ 1 [MOD 4] := hmod4.symm.trans h1
    norm_num [Nat.ModEq] at this
  · -- m = 3: n = 2^e * 3 ∈ {6, 12, 24, 48, 96, 192}
    have h2le : 2 ^ e ≤ 101 := by nlinarith
    have hecases : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 := by
      by_contra h
      have h7 : 7 ≤ e := by omega
      have : 128 ≤ 2 ^ e := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h7
      omega
    rcases hecases with rfl | rfl | rfl | rfl | rfl | rfl
    · -- n = 6, mod 9
      norm_num at hn; subst hn
      have h1 : (23 : ℕ).choose 5 ≡ 1 [MOD 9] := hcong.of_dvd (by decide)
      rw [choose_23_5] at h1
      norm_num [Nat.ModEq] at h1
    · -- n = 12, mod 3
      norm_num at hn; subst hn
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      have hluc := choose_mod_prime_step (p := 3) (m := 4) (by decide)
      have h1 : (47 : ℕ).choose 11 ≡ 1 [MOD 3] := hcong.of_dvd (by decide)
      have h2 : (15 : ℕ).choose 3 ≡ 1 [MOD 3] := hluc.symm.trans h1
      rw [choose_15_3] at h2
      norm_num [Nat.ModEq] at h2
    · -- n = 24, p = 3, j = 2
      have := hcarry 3 1 8 2 (by decide) (by decide) (by decide) (by omega) (by decide)
      norm_num at this
    · -- n = 48, p = 3, j = 2
      have := hcarry 3 1 16 2 (by decide) (by decide) (by decide) (by omega) (by decide)
      norm_num at this
    · -- n = 96, p = 3, j = 2
      have := hcarry 3 1 32 2 (by decide) (by decide) (by decide) (by omega) (by decide)
      norm_num at this
    · -- n = 192, p = 3, j = 4
      have := hcarry 3 1 64 4 (by decide) (by decide) (by decide) (by omega) (by decide)
      norm_num at this
  · -- m = 11: n = 2^e * 11 ∈ {22, 44, 88, 176}
    have h2le : 2 ^ e ≤ 27 := by nlinarith
    have hecases : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by
      by_contra h
      have h5 : 5 ≤ e := by omega
      have : 32 ≤ 2 ^ e := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h5
      omega
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    rcases hecases with rfl | rfl | rfl | rfl
    · -- n = 22, mod 11
      norm_num at hn; subst hn
      have hluc := choose_mod_prime_step (p := 11) (m := 2) (by decide)
      have h1 : (87 : ℕ).choose 21 ≡ 1 [MOD 11] := hcong.of_dvd (by decide)
      have h2 : (7 : ℕ).choose 1 ≡ 1 [MOD 11] := hluc.symm.trans h1
      rw [choose_7_1] at h2
      norm_num [Nat.ModEq] at h2
    · -- n = 44, mod 11
      norm_num at hn; subst hn
      have hluc := choose_mod_prime_step (p := 11) (m := 4) (by decide)
      have h1 : (175 : ℕ).choose 43 ≡ 1 [MOD 11] := hcong.of_dvd (by decide)
      have h2 : (15 : ℕ).choose 3 ≡ 1 [MOD 11] := hluc.symm.trans h1
      rw [choose_15_3] at h2
      norm_num [Nat.ModEq] at h2
    · -- n = 88, mod 11
      norm_num at hn; subst hn
      have hluc1 := choose_mod_prime_step (p := 11) (m := 8) (by decide)
      have hluc2 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 11) (n := 31) (k := 7)
      have h1 : (351 : ℕ).choose 87 ≡ 1 [MOD 11] := hcong.of_dvd (by decide)
      have h2 : (31 : ℕ).choose 7 ≡ 1 [MOD 11] := hluc1.symm.trans h1
      have h3 : (9 : ℕ).choose 7 * (2 : ℕ).choose 0 ≡ 1 [MOD 11] := by
        have := hluc2.symm.trans h2
        simpa using this
      have hc : (9 : ℕ).choose 7 = 36 := by decide
      rw [hc, Nat.choose_zero_right, mul_one] at h3
      norm_num [Nat.ModEq] at h3
    · -- n = 176, mod 11
      norm_num at hn; subst hn
      have hluc1 := choose_mod_prime_step (p := 11) (m := 16) (by decide)
      have hluc2 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 11) (n := 63) (k := 15)
      have h1 : (703 : ℕ).choose 175 ≡ 1 [MOD 11] := hcong.of_dvd (by decide)
      have h2 : (63 : ℕ).choose 15 ≡ 1 [MOD 11] := hluc1.symm.trans h1
      have h3 : (8 : ℕ).choose 4 * (5 : ℕ).choose 1 ≡ 1 [MOD 11] := by
        have := hluc2.symm.trans h2
        simpa using this
      have hc1 : (8 : ℕ).choose 4 = 70 := by decide
      have hc2 : (5 : ℕ).choose 1 = 5 := by decide
      rw [hc1, hc2] at h3
      norm_num [Nat.ModEq] at h3
  · -- m = 43: n = 2^e * 43 ∈ {86, 172}
    have h2le : 2 ^ e ≤ 7 := by nlinarith
    have hecases : e = 1 ∨ e = 2 := by
      by_contra h
      have h3 : 3 ≤ e := by omega
      have : 8 ≤ 2 ^ e := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h3
      omega
    have : Fact (Nat.Prime 43) := ⟨by decide⟩
    rcases hecases with rfl | rfl
    · -- n = 86, mod 43
      norm_num at hn; subst hn
      have hluc := choose_mod_prime_step (p := 43) (m := 2) (by decide)
      have h1 : (343 : ℕ).choose 85 ≡ 1 [MOD 43] := hcong.of_dvd (by decide)
      have h2 : (7 : ℕ).choose 1 ≡ 1 [MOD 43] := hluc.symm.trans h1
      rw [choose_7_1] at h2
      norm_num [Nat.ModEq] at h2
    · -- n = 172, mod 43
      norm_num at hn; subst hn
      have hluc := choose_mod_prime_step (p := 43) (m := 4) (by decide)
      have h1 : (687 : ℕ).choose 171 ≡ 1 [MOD 43] := hcong.of_dvd (by decide)
      have h2 : (15 : ℕ).choose 3 ≡ 1 [MOD 43] := hluc.symm.trans h1
      rw [choose_15_3] at h2
      norm_num [Nat.ModEq] at h2
