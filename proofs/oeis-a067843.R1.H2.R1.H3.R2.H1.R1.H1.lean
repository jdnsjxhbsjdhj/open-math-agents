import OMAReductions.R_oeis_a067843_R1_H2_R1_H3_R2_H1_R1

-- Step oeis-a067843.R1.H2.R1.H3.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a067843.R1.H2.R1.H3.R2.H1.R1
-- Source: https://oeis.org/A067843 (conjecture by Robert Israel, 2018)
-- Reduction by Walter Reade: https://lefttosolve.com/r/142742
-- Credit: @huurou
-- H1 := ∀ q b : ℕ, q ≤ 300 → q.Prime → q % 4 = 3 → q % 3 = 2 → 7 ≤ q → Even b → 2 ≤ b →     2 ^ 130 ∣ q ^ (b - 1) * ((q - 1) / 2) - 1 →     Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b)

theorem OMA.solution : OMA.R_oeis_a067843_R1_H2_R1_H3_R2_H1_R1.H1 := by
  intro q b hqMax _ hqMod _ hqMin hbEven hbMin hdiv
  exfalso
  let a := (q - 1) / 2
  have ha : 0 < a := by dsimp [a]; omega
  have hq : q + 1 = 2 * (a + 1) := by dsimp [a]; omega
  have hbOdd : Odd (b - 1) := by
    rcases hbEven with ⟨k, hk⟩
    rw [Nat.odd_iff]
    omega
  have hpow : q + 1 ∣ q ^ (b - 1) + 1 := by
    simpa using (Odd.nat_add_dvd_pow_add_pow (x := q) (y := 1) hbOdd)
  obtain ⟨u, hu⟩ := hpow
  have huPos : 0 < u := by
    by_contra! h
    have : u = 0 := by omega
    simp [this] at hu
  let f := 2 * (u * a) - 1
  have hua : 0 < u * a := Nat.mul_pos huPos ha
  have hf : f + 1 = 2 * (u * a) := by dsimp [f]; omega
  -- 2のべきが割る積を、a + 1と奇数の因子に分ける。
  have hprod : q ^ (b - 1) * a + a = (a + 1) * (f + 1) := calc
    _ = (q ^ (b - 1) + 1) * a := by ring
    _ = ((q + 1) * u) * a := by rw [hu]
    _ = _ := by rw [hq, hf]; ring
  have hfactor : q ^ (b - 1) * a - 1 = (a + 1) * f := by
    rw [Nat.mul_add, Nat.mul_one] at hprod
    omega
  have hfOdd : Odd f := by
    rw [Nat.odd_iff]
    omega
  have hcop : (2 ^ 9).Coprime f :=
    (Nat.coprime_pow_left_iff (by decide : 0 < (9 : ℕ)) 2 f).2 hfOdd.coprime_two_left
  have hsmallPow : 2 ^ 9 ∣ (a + 1) * f := by
    rw [← hfactor]
    exact (pow_dvd_pow 2 (by decide : 9 ≤ 130)).trans hdiv
  have haLarge := Nat.le_of_dvd (show 0 < a + 1 by omega)
    (hcop.dvd_of_dvd_mul_right hsmallPow)
  norm_num at haLarge
  omega
