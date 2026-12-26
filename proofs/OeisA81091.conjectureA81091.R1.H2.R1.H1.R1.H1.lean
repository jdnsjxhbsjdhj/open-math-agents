import OMAReductions.R_OeisA81091_conjectureA81091_R1_H2_R1_H1_R1

namespace OeisA81091H1Proof

private def modPow (a e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let h := modPow a (e / 2) m
    let sq := (h * h) % m
    if e % 2 = 0 then sq else (sq * (a % m)) % m

private lemma modPow_eq (a e m : ℕ) : modPow a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    unfold modPow
    by_cases he : e = 0
    · simp [he]
    · simp only [he, ↓reduceIte]
      have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by omega)
      rw [ih (e / 2) hlt]
      have hsq : (a ^ (e / 2) % m * (a ^ (e / 2) % m)) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      rw [hsq]
      by_cases hpar : e % 2 = 0
      · simp only [hpar, ↓reduceIte]
        have heq : 2 * (e / 2) = e := by omega
        rw [heq]
      · simp only [hpar, ↓reduceIte]
        rw [← Nat.mul_mod, ← pow_succ]
        have heq : 2 * (e / 2) + 1 = e := by omega
        rw [heq]

private lemma bits_two_mul_count (k m : ℕ) (hm : 0 < m) :
    (2 ^ k * m).bits.count true = m.bits.count true := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < 2 ^ k * m := Nat.mul_pos (Nat.pow_pos (by omega)) hm
    have hmul : 2 ^ (k + 1) * m = Nat.bit false (2 ^ k * m) := by
      rw [Nat.bit_false, pow_succ]
      ring
    rw [hmul, Nat.bits_append_bit (2 ^ k * m) false (fun h => by omega)]
    simpa [List.count_cons] using ih

private lemma bits_two_pow_mul_add_one_count (k m : ℕ) (hk : 1 ≤ k) (hm : 0 < m) :
    (2 ^ k * m + 1).bits.count true = m.bits.count true + 1 := by
  have hk1 : 2 ^ k * m + 1 = Nat.bit true (2 ^ (k - 1) * m) := by
    rw [Nat.bit_true]
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ j => rw [Nat.succ_sub_one, pow_succ']
    rw [hpow]
    ring
  rw [hk1, Nat.bits_append_bit (2 ^ (k - 1) * m) true (fun _ => by simp)]
  simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]
  rw [bits_two_mul_count (k - 1) m hm]

private lemma bits_count_three (a b : ℕ) (hb : 1 ≤ b) (hba : b < a) :
    (2 ^ a + 2 ^ b + 1).bits.count true = 3 := by
  have h1 : 2 ^ a + 2 ^ b + 1 = 2 ^ b * (2 ^ (a - b) + 1) + 1 := by
    have hpow : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hba)]
    rw [hpow]
    ring
  rw [h1, bits_two_pow_mul_add_one_count b (2 ^ (a - b) + 1) hb (by positivity)]
  have h2 : 2 ^ (a - b) + 1 = 2 ^ (a - b) * 1 + 1 := by ring
  rw [h2, bits_two_pow_mul_add_one_count (a - b) 1 (by omega) (by omega)]
  decide

private lemma proth_prime (a b w : ℕ) (hb : 1 ≤ b) (hba : b < a) (h2b : a < 2 * b)
    (hw : modPow w (2 ^ (a - 1) + 2 ^ (b - 1)) (2 ^ a + 2 ^ b + 1) = 2 ^ a + 2 ^ b) :
    (2 ^ a + 2 ^ b + 1).Prime := by
  set p := 2 ^ a + 2 ^ b + 1 with hp_def
  have hpow_a : 2 ^ a = 2 * 2 ^ (a - 1) := by
    cases a with
    | zero => omega
    | succ j => rw [Nat.succ_sub_one, pow_succ']
  have hpow_b : 2 ^ b = 2 * 2 ^ (b - 1) := by
    cases b with
    | zero => omega
    | succ j => rw [Nat.succ_sub_one, pow_succ']
  have hp_ge3 : 3 ≤ p := by
    have : 2 ≤ 2 ^ b := by
      have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) hb
      simpa using this
    omega
  have hp_odd : p % 2 = 1 := by omega
  have hhalf : (p - 1) / 2 = 2 ^ (a - 1) + 2 ^ (b - 1) := by omega
  have hmod : w ^ ((p - 1) / 2) % p = p - 1 := by
    rw [hhalf, ← modPow_eq, hw]
    omega
  by_contra hnp
  set q := p.minFac with hq_def
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqp : q ∣ p := Nat.minFac_dvd p
  have hqsq : q ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hq_ne2 : q ≠ 2 := by
    intro h2
    rw [h2] at hqp
    omega
  have : Fact q.Prime := ⟨hq⟩
  have hp_dvd : p ∣ w ^ ((p - 1) / 2) + 1 := by
    have hdm := Nat.div_add_mod (w ^ ((p - 1) / 2)) p
    rw [hmod] at hdm
    refine ⟨w ^ ((p - 1) / 2) / p + 1, ?_⟩
    rw [mul_add, mul_one]
    omega
  have hq_dvd : q ∣ w ^ ((p - 1) / 2) + 1 := dvd_trans hqp hp_dvd
  have hcast : ((w ^ ((p - 1) / 2) + 1 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd
  have hw_half : (w : ZMod q) ^ ((p - 1) / 2) = -1 := by
    push_cast at hcast
    exact eq_neg_of_add_eq_zero_left hcast
  have hneg1_ne1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2z : ((2 : ℕ) : ZMod q) = 0 := by
      have h11 : (1 : ZMod q) + 1 = 0 := by
        calc (1 : ZMod q) + 1 = (-1 : ZMod q) + 1 := by rw [h]
        _ = 0 := neg_add_cancel 1
      rw [Nat.cast_ofNat, ← one_add_one_eq_two]
      exact h11
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
    have hle : q ≤ 2 := Nat.le_of_dvd (by omega) hq2
    have hge := hq.two_le
    omega
  have hw_ne0 : (w : ZMod q) ≠ 0 := by
    intro hz
    have hpos : 0 < (p - 1) / 2 := by
      rw [hhalf]
      positivity
    rw [hz, zero_pow (by omega)] at hw_half
    have h10 : (1 : ZMod q) = 0 := by
      have := congrArg Neg.neg hw_half
      simpa using this.symm
    exact one_ne_zero h10
  have hw_full : (w : ZMod q) ^ (p - 1) = 1 := by
    have h2h : p - 1 = (p - 1) / 2 * 2 := by omega
    rw [h2h, pow_mul, hw_half]
    norm_num
  set d := orderOf (w : ZMod q) with hd_def
  have hd_dvd_full : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hw_full
  have hd_ndvd_half : ¬ (d ∣ (p - 1) / 2) := by
    intro hd
    have h1 := (orderOf_dvd_iff_pow_eq_one.mp hd)
    rw [hw_half] at h1
    exact hneg1_ne1 h1
  set k := 2 ^ (a - b) + 1 with hk_def
  have hpm1_fac : p - 1 = 2 ^ b * k := by
    have hpa : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hba)]
    calc p - 1 = 2 ^ b * 2 ^ (a - b) + 2 ^ b := by rw [hp_def, hpa]; omega
      _ = 2 ^ b * k := by rw [hk_def]; ring
  have hhalf_fac : (p - 1) / 2 = 2 ^ (b - 1) * k := by
    rw [hpm1_fac, hpow_b, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  have h2b_dvd_d : 2 ^ b ∣ d := by
    set g := Nat.gcd d (2 ^ b) with hg_def
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d (by positivity)
    have hg_dvd_2b : g ∣ 2 ^ b := Nat.gcd_dvd_right d (2 ^ b)
    obtain ⟨j, hjb, hgj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hg_dvd_2b
    by_cases hjeq : j = b
    · rw [hjeq] at hgj
      rw [← hgj]
      exact Nat.gcd_dvd_left d (2 ^ b)
    · exfalso
      have hj_le : j ≤ b - 1 := by omega
      have hg_dvd_prev : g ∣ 2 ^ (b - 1) := by
        rw [hgj]
        exact Nat.pow_dvd_pow 2 hj_le
      have hcop : Nat.Coprime (d / g) (2 ^ b / g) :=
        Nat.coprime_div_gcd_div_gcd hg_pos
      have hd_div_dvd : d / g ∣ (2 ^ b / g) * k := by
        have hmul_dvd : g * (d / g) ∣ g * ((2 ^ b / g) * k) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d (2 ^ b)),
              ← Nat.mul_assoc, Nat.mul_div_cancel' hg_dvd_2b, ← hpm1_fac]
          exact hd_dvd_full
        exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hmul_dvd
      have hdg_dvd_k : d / g ∣ k := hcop.dvd_of_dvd_mul_left hd_div_dvd
      have hd_dvd_half : d ∣ (p - 1) / 2 := by
        rw [hhalf_fac, ← Nat.mul_div_cancel' (Nat.gcd_dvd_left d (2 ^ b))]
        exact Nat.mul_dvd_mul hg_dvd_prev hdg_dvd_k
      exact hd_ndvd_half hd_dvd_half
  have hd_dvd_qm1 : d ∣ q - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hw_ne0)
  have h2b_dvd_qm1 : 2 ^ b ∣ q - 1 := dvd_trans h2b_dvd_d hd_dvd_qm1
  have hqm1_pos : 0 < q - 1 := by
    have := hq.two_le
    omega
  have h2b_lt_q : 2 ^ b < q := by
    have := Nat.le_of_dvd hqm1_pos h2b_dvd_qm1
    omega
  have h2b_sq_lt : 2 ^ (2 * b) < q ^ 2 := by
    have hsq_eq : 2 ^ (2 * b) = (2 ^ b) ^ 2 := by
      rw [mul_comm, pow_mul]
    rw [hsq_eq]
    exact Nat.pow_lt_pow_left h2b_lt_q (by omega)
  have hp_lt_2b_sq : p < 2 ^ (2 * b) := by
    have h1 : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by omega) hba
    have h2 : 2 ^ (a + 1) ≤ 2 ^ (2 * b) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [pow_succ]; ring
    omega
  omega

private def witnesses : List (ℕ × ℕ × ℕ) :=
  [ (300, 209, 7),
    (300, 261, 7),
    (301, 199, 3),
    (301, 268, 7),
    (303, 153, 3),
    (303, 163, 3),
    (303, 275, 3),
    (303, 287, 3),
    (303, 294, 5),
    (306, 221, 5),
    (306, 269, 5),
    (306, 285, 5),
    (306, 291, 5),
    (307, 181, 3),
    (307, 241, 3),
    (309, 210, 5),
    (310, 273, 5),
    (311, 207, 3) ]

private def checkOne (t : ℕ × ℕ × ℕ) : Bool :=
  let a := t.1
  let b := t.2.1
  let w := t.2.2
  decide (300 ≤ a ∧ a < 599 ∧ 1 ≤ b ∧ b < a ∧ a < 2 * b) &&
  (modPow w (2 ^ (a - 1) + 2 ^ (b - 1)) (2 ^ a + 2 ^ b + 1) == 2 ^ a + 2 ^ b)

private lemma witnesses_ok : witnesses.all checkOne = true := by
  decide +kernel

private def valOf (t : ℕ × ℕ × ℕ) : ℕ :=
  2 ^ t.1 + 2 ^ t.2.1 + 1

private def witnessVals : List ℕ :=
  witnesses.map valOf

private lemma witnessVals_nodup : witnessVals.Nodup := by
  have hlex : witnesses.Pairwise (fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.1 < y.2.1)) := by
    decide +kernel
  have hlt : ∀ x ∈ witnesses, ∀ y ∈ witnesses,
      (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.1 < y.2.1)) → valOf x < valOf y := by
    intro x hx y hy hxy
    have hcx := List.all_eq_true.mp witnesses_ok x hx
    simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at hcx
    rcases hxy with hlt1 | ⟨heq1, hlt2⟩
    · unfold valOf
      have hxb : 2 ^ x.2.1 < 2 ^ x.1 := Nat.pow_lt_pow_right (by omega) hcx.1.2.2.2.1
      have hxa : 2 ^ (x.1 + 1) ≤ 2 ^ y.1 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2x : 2 ^ (x.1 + 1) = 2 ^ x.1 + 2 ^ x.1 := by rw [pow_succ]; ring
      have hyb : 1 ≤ 2 ^ y.2.1 := Nat.one_le_pow _ _ (by omega)
      omega
    · unfold valOf
      rw [heq1]
      have hltb : 2 ^ x.2.1 < 2 ^ y.2.1 := Nat.pow_lt_pow_right (by omega) hlt2
      omega
  have hpw : witnessVals.Pairwise (· < ·) := by
    unfold witnessVals
    rw [List.pairwise_map]
    exact hlex.imp_of_mem fun {x y} hx hy h => hlt x hx y hy h
  exact hpw.imp (fun h => ne_of_lt h)

private lemma witness_good (t : ℕ × ℕ × ℕ) (ht : t ∈ witnesses) :
    2 ^ 300 ≤ valOf t ∧ valOf t < 2 ^ (2 * 300) ∧ (valOf t).bits.count true = 3 ∧
      ∀ q : ℕ, q.Prime → q ∣ valOf t → valOf t < 4 * q ^ 2 := by
  have hc := List.all_eq_true.mp witnesses_ok t ht
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨ha300, ha600, hb1, hba, h2b⟩, hpow⟩
  have hp : (valOf t).Prime := proth_prime t.1 t.2.1 t.2.2 hb1 hba h2b hpow
  refine ⟨?_, ?_, bits_count_three t.1 t.2.1 hb1 hba, ?_⟩
  · unfold valOf
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ha300)
      (Nat.le_trans (Nat.le_add_right (2 ^ t.1) (2 ^ t.2.1)) (Nat.le_add_right _ 1))
  · unfold valOf
    have h1 : 2 ^ t.2.1 + 1 ≤ 2 ^ t.1 := Nat.pow_lt_pow_right (by decide) hba
    have hsum : 2 ^ t.1 + 2 ^ t.2.1 + 1 ≤ 2 ^ (t.1 + 1) := by
      rw [pow_succ, mul_two, Nat.add_assoc]
      exact Nat.add_le_add_left h1 _
    exact lt_of_le_of_lt hsum (Nat.pow_lt_pow_right (by decide) (by omega : t.1 + 1 < 2 * 300))
  · intro q hq hqp
    have hqeq : q = valOf t := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    rw [hqeq]
    have hpos : 1 ≤ valOf t := hp.one_lt.le
    nlinarith

theorem main : OMA.R_OeisA81091_conjectureA81091_R1_H2_R1_H1_R1.H1 := by
  intro N hN
  refine ⟨300, hN, witnessVals.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup witnessVals_nodup]
    have hlen : witnessVals.length = 18 := by decide
    have hsq : Nat.sqrt 300 < 18 := Nat.sqrt_lt.mpr (by decide)
    omega
  · intro p hp
    rw [List.mem_toFinset] at hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    exact witness_good t ht

end OeisA81091H1Proof

theorem OMA.solution : OMA.R_OeisA81091_conjectureA81091_R1_H2_R1_H1_R1.H1 :=
  OeisA81091H1Proof.main
