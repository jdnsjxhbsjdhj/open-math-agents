import OMAReductions.R_oeis_a272615_R1_H2_R1_H2_R1

-- Credit: @ordinarybob

/-!
Proof of `OMA.R_oeis_a272615_R1_H2_R1_H2_R1.H1`.
For every `a ≤ 300`, `1 ≤ b ≤ a` with `241 ≤ 2 ^ a - 2 ^ b` and `Even a ∨ b = a - 1`,
the base-3 expansion of `n = 2 ^ a - 2 ^ b` already exhibits a digit inversion
`(n / 3 ^ (j + 1)) % 3 < (n / 3 ^ j) % 3` with `3 ^ (j + 1) ≤ n` within the lowest 17 base-3
digits (`mod 3 ^ 17 = 129140163`). Working modulo `3 ^ 17` avoids big-integer exponentiation
and certifies all `22633` pairs in a single fast `decide +kernel` check.
-/

open OMA.S_oeis_a272615

private abbrev M3 : ℕ := 129140163

private lemma M3_eq : M3 = 3 ^ 17 := by decide

private def subMod (pa pb : ℕ) : ℕ :=
  if pb ≤ pa then pa - pb else M3 + pa - pb

private def hasInv : ℕ → ℕ → Bool → Bool
  | 0, _, _ => false
  | fuel + 1, x, big =>
    let q := x / 3
    if (big || decide (0 < q)) && decide (q % 3 < x % 3) then true
    else hasInv fuel q big

private def checkBs (pa : ℕ) (big : Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | cnt + 1, pb =>
    hasInv 16 (subMod pa pb) big && checkBs pa big cnt ((2 * pb) % M3)

private def checkAs : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | cnt + 1, a, pa, pa_prev =>
    let big := decide (28 ≤ a)
    let ok :=
      if a % 2 == 0 then checkBs pa big (a - 1) 2
      else hasInv 16 (subMod pa pa_prev) big
    ok && checkAs cnt (a + 1) ((2 * pa) % M3) pa

private lemma checkAs_true : checkAs 292 9 512 256 = true := by decide +kernel

private lemma div_mod_three_of_mod_pow {n j : ℕ} (hj : j < 17) :
    ((n % M3) / 3 ^ j) % 3 = (n / 3 ^ j) % 3 := by
  rw [M3_eq]
  have h1 : 3 ^ 17 = 3 ^ j * (3 * 3 ^ (16 - j)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have hdiv : n = 3 ^ 17 * (n / 3 ^ 17) + n % 3 ^ 17 := (Nat.div_add_mod n (3 ^ 17)).symm
  have h2 : n / 3 ^ j = (3 * 3 ^ (16 - j)) * (n / 3 ^ 17) + (n % 3 ^ 17) / 3 ^ j := by
    calc n / 3 ^ j
        = (3 ^ 17 * (n / 3 ^ 17) + n % 3 ^ 17) / 3 ^ j := by rw [← hdiv]
      _ = (3 ^ j * ((3 * 3 ^ (16 - j)) * (n / 3 ^ 17)) + n % 3 ^ 17) / 3 ^ j := by
            rw [h1, mul_assoc]
      _ = (3 * 3 ^ (16 - j)) * (n / 3 ^ 17) + (n % 3 ^ 17) / 3 ^ j :=
            Nat.mul_add_div (by positivity) _ _
  rw [h2, mul_assoc, Nat.mul_add_mod]

private lemma hasInv_sound (fuel k n : ℕ) (big : Bool)
    (hbig : big = true → M3 ≤ n)
    (hmod : k + fuel ≤ 16)
    (h : hasInv fuel ((n % M3) / 3 ^ k) big = true) :
    ∃ j, 3 ^ (j + 1) ≤ n ∧ (n / 3 ^ (j + 1)) % 3 < (n / 3 ^ j) % 3 := by
  induction fuel generalizing k with
  | zero => simp [hasInv] at h
  | succ f ih =>
    have hq_eq : ((n % M3) / 3 ^ k) / 3 = (n % M3) / 3 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    simp only [hasInv, hq_eq] at h
    split_ifs at h with hcond
    · rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hcond
      obtain ⟨hpos, hlt⟩ := hcond
      refine ⟨k, ?_, ?_⟩
      · rcases hpos with rfl | hqpos
        · have hM := hbig rfl
          rw [M3_eq] at hM
          exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hM
        · exact (Nat.div_pos_iff.mp hqpos).2.trans (Nat.mod_le n M3)
      · rwa [div_mod_three_of_mod_pow (by omega), div_mod_three_of_mod_pow (by omega)] at hlt
    · exact ih (k + 1) (by omega) h

private lemma digits3_getElem (j : ℕ) :
    ∀ (n : ℕ) (hj : j < (Nat.digits 3 n).length), (Nat.digits 3 n)[j] = (n / 3 ^ j) % 3 := by
  induction j with
  | zero =>
    intro n hj
    have hn0 : n ≠ 0 := by rintro rfl; simp at hj
    have hdef : Nat.digits 3 n = n % 3 :: Nat.digits 3 (n / 3) :=
      Nat.digits_def' (by decide) (by omega)
    simp [hdef]
  | succ j ih =>
    intro n hj
    have hn0 : n ≠ 0 := by rintro rfl; simp at hj
    have hdef : Nat.digits 3 n = n % 3 :: Nat.digits 3 (n / 3) :=
      Nat.digits_def' (by decide) (by omega)
    have hj' : j < (Nat.digits 3 (n / 3)).length := by
      rw [hdef, List.length_cons] at hj
      omega
    have hget : (Nat.digits 3 n)[j + 1] = (Nat.digits 3 (n / 3))[j] := by
      simp [hdef]
    rw [hget, ih (n / 3) hj', Nat.div_div_eq_div_mul, pow_succ']

private lemma not_digitsDescending_of_inv {n j : ℕ}
    (hpow : 3 ^ (j + 1) ≤ n)
    (hlt : (n / 3 ^ (j + 1)) % 3 < (n / 3 ^ j) % 3) :
    ¬ DigitsDescending 3 n := by
  intro hdesc
  unfold DigitsDescending at hdesc
  rw [List.pairwise_reverse] at hdesc
  have hn0 : n ≠ 0 := by
    have : 0 < 3 ^ (j + 1) := by positivity
    omega
  have hlen : j + 1 < (Nat.digits 3 n).length := by
    rw [Nat.length_digits 3 n (by decide) hn0]
    have := Nat.le_log_of_pow_le (by decide : 1 < 3) hpow
    omega
  have hj_lt : j < (Nat.digits 3 n).length := by omega
  have hle : (Nat.digits 3 n)[j] ≤ (Nat.digits 3 n)[j + 1] :=
    List.pairwise_iff_getElem.mp hdesc j (j + 1) hj_lt hlen (by omega)
  rw [digits3_getElem j n hj_lt, digits3_getElem (j + 1) n hlen] at hle
  omega

private lemma subMod_eq {a b : ℕ} (hba : b ≤ a) :
    subMod (2 ^ a % M3) (2 ^ b % M3) = (2 ^ a - 2 ^ b) % M3 := by
  have hle : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hba
  have ha : 2 ^ a = M3 * (2 ^ a / M3) + 2 ^ a % M3 := (Nat.div_add_mod _ _).symm
  have hb : 2 ^ b = M3 * (2 ^ b / M3) + 2 ^ b % M3 := (Nat.div_add_mod _ _).symm
  have hma : 2 ^ a % M3 < M3 := Nat.mod_lt _ (by decide)
  have hmb : 2 ^ b % M3 < M3 := Nat.mod_lt _ (by decide)
  unfold subMod
  split_ifs with h
  · have hq : 2 ^ b / M3 ≤ 2 ^ a / M3 := Nat.div_le_div_right hle
    have hqm : M3 * (2 ^ b / M3) ≤ M3 * (2 ^ a / M3) := Nat.mul_le_mul_left M3 hq
    have heq : 2 ^ a - 2 ^ b = M3 * (2 ^ a / M3 - 2 ^ b / M3) + (2 ^ a % M3 - 2 ^ b % M3) := by
      rw [Nat.mul_sub]
      omega
    rw [heq, Nat.mul_add_mod]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · have hq : 2 ^ b / M3 + 1 ≤ 2 ^ a / M3 := by
      by_contra hlt
      push Not at hlt
      have h1 : 2 ^ a / M3 ≤ 2 ^ b / M3 := by omega
      have h2 : M3 * (2 ^ a / M3) ≤ M3 * (2 ^ b / M3) := Nat.mul_le_mul_left M3 h1
      omega
    have hqm : M3 * (2 ^ b / M3) + M3 ≤ M3 * (2 ^ a / M3) := by
      have := Nat.mul_le_mul_left M3 hq
      linarith
    have heq :
        2 ^ a - 2 ^ b =
          M3 * (2 ^ a / M3 - 2 ^ b / M3 - 1) + (M3 + 2 ^ a % M3 - 2 ^ b % M3) := by
      have h1 : M3 * (2 ^ a / M3 - 2 ^ b / M3 - 1) + M3 =
          M3 * (2 ^ a / M3) - M3 * (2 ^ b / M3) := by
        have hsub : (2 ^ a / M3 - 2 ^ b / M3 - 1) + 1 = 2 ^ a / M3 - 2 ^ b / M3 := by omega
        calc M3 * (2 ^ a / M3 - 2 ^ b / M3 - 1) + M3
            = M3 * ((2 ^ a / M3 - 2 ^ b / M3 - 1) + 1) := by ring
          _ = M3 * (2 ^ a / M3 - 2 ^ b / M3) := by rw [hsub]
          _ = M3 * (2 ^ a / M3) - M3 * (2 ^ b / M3) := Nat.mul_sub _ _ _
      omega
    rw [heq, Nat.mul_add_mod]
    exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma checkBs_get {pa : ℕ} {big : Bool} {cnt b0 j : ℕ}
    (h : checkBs pa big cnt (2 ^ b0 % M3) = true) (hj : j < cnt) :
    hasInv 16 (subMod pa (2 ^ (b0 + j) % M3)) big = true := by
  induction cnt generalizing b0 j with
  | zero => omega
  | succ m ih =>
    rw [checkBs, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j' =>
      have hstep : 2 * (2 ^ b0 % M3) % M3 = 2 ^ (b0 + 1) % M3 := by
        rw [pow_succ', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hstep] at h
      have := ih (b0 := b0 + 1) (j := j') h.2 (by omega)
      rwa [show b0 + 1 + j' = b0 + (j' + 1) by omega] at this

private lemma checkAs_get {cnt a0 k : ℕ}
    (ha0 : 1 ≤ a0)
    (h : checkAs cnt a0 (2 ^ a0 % M3) (2 ^ (a0 - 1) % M3) = true) (hk : k < cnt) :
    let a := a0 + k
    let big := decide (28 ≤ a)
    (if a % 2 == 0 then checkBs (2 ^ a % M3) big (a - 1) 2
     else hasInv 16 (subMod (2 ^ a % M3) (2 ^ (a - 1) % M3)) big) = true := by
  induction cnt generalizing a0 k with
  | zero => omega
  | succ m ih =>
    rw [checkAs, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have hstep : 2 * (2 ^ a0 % M3) % M3 = 2 ^ (a0 + 1) % M3 := by
        rw [pow_succ', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have h2 := h.2
      rw [hstep] at h2
      have hres := ih (a0 := a0 + 1) (k := k') (by omega) (by simpa [Nat.add_sub_cancel] using h2) (by omega)
      simpa [show a0 + 1 + k' = a0 + (k' + 1) by omega] using hres

theorem OMA.solution : OMA.R_oeis_a272615_R1_H2_R1_H2_R1.H1 := by
  intro a b ha_le hb1 hba h241 hcond
  have hlt : b < a := by
    by_contra hge
    have heq : b = a := by omega
    subst heq
    simp at h241
  have ha8 : 8 ≤ a := by
    by_contra hlt8
    have h1 : 2 ^ a ≤ 128 :=
      (Nat.pow_le_pow_right (by decide) (show a ≤ 7 by omega)).trans (by decide)
    have h2 : 2 ^ a - 2 ^ b ≤ 2 ^ a := Nat.sub_le _ _
    omega
  by_cases ha_eq8 : a = 8
  · subst ha_eq8
    have hb_le3 : b ≤ 3 := by
      by_contra hgt3
      have h1 : 16 ≤ 2 ^ b :=
        (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) (show 4 ≤ b by omega))
      omega
    interval_cases b
    · exact not_digitsDescending_of_inv (j := 0) (by decide) (by decide)
    · exact not_digitsDescending_of_inv (j := 2) (by decide) (by decide)
    · exact not_digitsDescending_of_inv (j := 0) (by decide) (by decide)
  · have ha9 : 9 ≤ a := by omega
    have hinit : checkAs 292 9 (2 ^ 9 % M3) (2 ^ (9 - 1) % M3) = true := checkAs_true
    have hrow := checkAs_get (by omega) hinit (show a - 9 < 292 by omega)
    simp only [show 9 + (a - 9) = a by omega] at hrow
    have hinv : hasInv 16 ((2 ^ a - 2 ^ b) % M3) (decide (28 ≤ a)) = true := by
      rw [← subMod_eq hba]
      by_cases hev : a % 2 = 0
      · simp only [hev, beq_self_eq_true, ↓reduceIte] at hrow
        have h2 : (2 : ℕ) = 2 ^ 1 % M3 := by decide
        rw [h2] at hrow
        have := checkBs_get hrow (show b - 1 < a - 1 by omega)
        rwa [show 1 + (b - 1) = b by omega] at this
      · have hbeq : (a % 2 == 0) = false := beq_false_of_ne hev
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hrow
        have hb_eq : b = a - 1 := by
          rcases hcond with ⟨k, hk⟩ | hbm
          · omega
          · exact hbm
        rwa [hb_eq]
    have hinv0 : hasInv 16 (((2 ^ a - 2 ^ b) % M3) / 3 ^ 0) (decide (28 ≤ a)) = true := by
      simpa using hinv
    have hbig : decide (28 ≤ a) = true → M3 ≤ 2 ^ a - 2 ^ b := by
      intro h28
      rw [decide_eq_true_eq] at h28
      have h1 : 2 ^ b ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ a = 2 * 2 ^ (a - 1) := by
        conv_lhs => rw [show a = a - 1 + 1 by omega, pow_succ']
      have h3 : 2 ^ 27 ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h4 : M3 ≤ 2 ^ 27 := by decide
      omega
    obtain ⟨j, hpow, hltj⟩ := hasInv_sound 16 0 (2 ^ a - 2 ^ b) (decide (28 ≤ a)) hbig (by omega) hinv0
    exact not_digitsDescending_of_inv hpow hltj
