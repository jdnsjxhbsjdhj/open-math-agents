import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1

-- Step Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.R1.H3.R1.H3.R1.H1
-- Credit: @Matrikzin

/-! Ternary tree verification for `Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.R1.H3.R1.H3.R1.H1`. -/

namespace CollatzLikeH1

private def M : ℕ := 717897987691852588770249

private lemma M_eq : M = 3 ^ 50 := by decide +kernel

private def stepRec : ℕ → ℕ
  | 0 => 4 % M
  | k + 1 => let s := stepRec k; (s * s % M) * s % M

private lemma stepRec_eq (k : ℕ) : stepRec k = 2 ^ (2 * 3 ^ k) % M := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hexp : 2 * 3 ^ (k + 1) = 2 * 3 ^ k + 2 * 3 ^ k + 2 * 3 ^ k := by ring
    rw [hexp, pow_add, pow_add]
    change ((stepRec k * stepRec k) % M) * stepRec k % M = _
    rw [ih]
    simp [Nat.mul_mod]

private def stepLit : ℕ → ℕ
  | 4 => 229137022032925920400711
  | 5 => 538057349190384192194284
  | 6 => 237284878907822188214818
  | 7 => 113348643138520410376207
  | 8 => 136649161384414879800034
  | 9 => 364049278985311659453439
  | 10 => 466891929199091304550702
  | 11 => 510361490616755575594285
  | 12 => 688966612264800197391133
  | 13 => 247057611948800953906339
  | 14 => 589283008453780304864581
  | 15 => 603703384677561816877321
  | 16 => 400585084283182192319548
  | _ => 0

private lemma stepLit_eq (k : ℕ) (h4 : 4 ≤ k) (h16 : k ≤ 16) : stepLit k = stepRec k := by
  interval_cases k <;> decide +kernel

private def pow3Lit : ℕ → ℕ
  | 4 => 81
  | 5 => 243
  | 6 => 729
  | 7 => 2187
  | 8 => 6561
  | 9 => 19683
  | 10 => 59049
  | 11 => 177147
  | 12 => 531441
  | 13 => 1594323
  | 14 => 4782969
  | 15 => 14348907
  | 16 => 43046721
  | _ => 1

private lemma pow3Lit_eq (k : ℕ) (h4 : 4 ≤ k) (h16 : k ≤ 16) : pow3Lit k = 3 ^ k := by
  interval_cases k <;> rfl

private lemma two_mem_digits_of_div_mod {m i : ℕ} (h : (m / 3 ^ i) % 3 = 2) :
    2 ∈ Nat.digits 3 m := by
  induction i generalizing m with
  | zero =>
    simp only [pow_zero, Nat.div_one] at h
    have hm : m ≠ 0 := by omega
    rw [Nat.digits_def' (by decide : 2 ≤ 3) (Nat.pos_of_ne_zero hm)]
    simp [h]
  | succ i ih =>
    have h' : ((m / 3) / 3 ^ i) % 3 = 2 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h
    have hm3 : m / 3 ≠ 0 := by
      intro h0
      rw [h0, Nat.zero_div] at h'
      omega
    have hm : m ≠ 0 := by omega
    rw [Nat.digits_def' (by decide : 2 ≤ 3) (Nat.pos_of_ne_zero hm)]
    exact List.mem_cons_of_mem _ (ih h')

private lemma div_mod_of_mod_pow {m i K : ℕ} (hi : i < K)
    (h : ((m % 3 ^ K) / 3 ^ i) % 3 = 2) : (m / 3 ^ i) % 3 = 2 := by
  have hsplit : 3 ^ K = 3 ^ i * (3 * 3 ^ (K - i - 1)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have hdm : m = m % 3 ^ K + 3 ^ i * (3 * (3 ^ (K - i - 1) * (m / 3 ^ K))) := by
    have h0 := (Nat.mod_add_div m (3 ^ K)).symm
    have h1 : 3 ^ K * (m / 3 ^ K) = 3 ^ i * (3 * (3 ^ (K - i - 1) * (m / 3 ^ K))) := by
      rw [hsplit]; ring
    omega
  have hdiv : m / 3 ^ i = (m % 3 ^ K) / 3 ^ i + 3 * (3 ^ (K - i - 1) * (m / 3 ^ K)) := by
    conv_lhs => rw [hdm]
    exact Nat.add_mul_div_left _ _ (by positivity)
  rw [hdiv, Nat.add_mul_mod_self_left]
  exact h

private lemma pow_two_mod_pow_three (k : ℕ) : 2 ^ (2 * 3 ^ k) % 3 ^ (k + 1) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    set a := 2 ^ (2 * 3 ^ k)
    set P := 3 ^ (k + 1)
    have ha : a = 1 + P * (a / P) := by
      have := (Nat.mod_add_div a P).symm
      rwa [ih] at this
    have hexp : 2 ^ (2 * 3 ^ (k + 1)) = a ^ 3 := by
      rw [show 2 * 3 ^ (k + 1) = (2 * 3 ^ k) * 3 by ring, pow_mul]
    rw [hexp, ha]
    set q := a / P
    have hcub : (1 + P * q) ^ 3 = 1 + 3 ^ (k + 2) * (q + P * q ^ 2 + 3 ^ (2 * k + 1) * q ^ 3) := by
      have hP3 : 3 ^ (k + 2) = 3 * P := by simp [P, pow_succ]; ring
      have hP2 : P ^ 2 = 3 * P * 3 ^ k := by simp [P, pow_succ]; ring
      have hP3' : P ^ 3 = 3 ^ (k + 2) * 3 ^ (2 * k + 1) := by
        simp only [P, ← pow_mul, ← pow_add]
        congr 1; omega
      calc (1 + P * q) ^ 3 = 1 + 3 * P * q + 3 * P ^ 2 * q ^ 2 + P ^ 3 * q ^ 3 := by ring
        _ = 1 + 3 ^ (k + 2) * q + 3 ^ (k + 2) * (P * q ^ 2) + 3 ^ (k + 2) * (3 ^ (2 * k + 1) * q ^ 3) := by
          rw [hP3', ← hP3]; ring
        _ = 1 + 3 ^ (k + 2) * (q + P * q ^ 2 + 3 ^ (2 * k + 1) * q ^ 3) := by ring
    rw [hcub, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by have : 3 ^ 2 ≤ 3 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega); omega)

private lemma pow_two_mod_eq_of_mod_period {n m k : ℕ} (hmod : n % (2 * 3 ^ k) = m) :
    2 ^ n % 3 ^ (k + 1) = 2 ^ m % 3 ^ (k + 1) := by
  have hn : n = m + (2 * 3 ^ k) * (n / (2 * 3 ^ k)) := by
    have := (Nat.mod_add_div n (2 * 3 ^ k)).symm
    rwa [hmod] at this
  have hpow : (2 ^ (2 * 3 ^ k)) ^ (n / (2 * 3 ^ k)) % 3 ^ (k + 1) = 1 % 3 ^ (k + 1) := by
    rw [Nat.pow_mod, pow_two_mod_pow_three k, one_pow]
  conv_lhs => rw [hn, pow_add, pow_mul, Nat.mul_mod, hpow, ← Nat.mul_mod, mul_one]

private def hasDigitTwo (x : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 => decide (x % 3 = 2) || hasDigitTwo (x / 3) fuel

private lemma hasDigitTwo_sound (x fuel : ℕ) (h : hasDigitTwo x fuel = true) :
    ∃ j < fuel, (x / 3 ^ j) % 3 = 2 := by
  induction fuel generalizing x with
  | zero => simp [hasDigitTwo] at h
  | succ fuel ih =>
    simp only [hasDigitTwo, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h2 | hrec
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using h2⟩
    · obtain ⟨j, hj, hdiv⟩ := ih (x / 3) hrec
      refine ⟨j + 1, by omega, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hdiv

private def checkTree : ℕ → ℕ → Bool → Bool
  | 0, v, isZero =>
    if (v / pow3Lit 16) % 3 == 2 then true
    else
      let s := stepLit 16
      let v1 := (v * s) % M
      let v2 := (v1 * s) % M
      if isZero then
        let v3 := (v2 * s) % M
        hasDigitTwo (v2 / pow3Lit 16) 34 && hasDigitTwo (v3 / pow3Lit 16) 34
      else
        hasDigitTwo (v1 / pow3Lit 16) 34 && hasDigitTwo (v2 / pow3Lit 16) 34
  | d + 1, v, isZero =>
    let k := 15 - d
    if (v / pow3Lit k) % 3 == 2 then true
    else
      let s := stepLit k
      let v1 := (v * s) % M
      let v2 := (v1 * s) % M
      checkTree d v isZero && checkTree d v1 false && checkTree d v2 false

private lemma digit_two_of_mod_M {n m k v : ℕ} (hk : k ≤ 16)
    (hmod : n % (2 * 3 ^ k) = m) (hv : v = 2 ^ m % M)
    (hdig : (v / 3 ^ k) % 3 = 2) : 2 ∈ Nat.digits 3 (2 ^ n) := by
  have h1 : (2 ^ m / 3 ^ k) % 3 = 2 := by
    apply div_mod_of_mod_pow (K := 50) (by omega)
    rwa [← M_eq, ← hv]
  have h2 : ((2 ^ m % 3 ^ (k + 1)) / 3 ^ k) % 3 = 2 := by
    have := div_mod_of_mod_pow (m := 2 ^ m) (i := k) (K := k + 1) (by omega)
    have hsplit : 2 ^ m = 2 ^ m % 3 ^ (k + 1) + 3 ^ k * (3 * (2 ^ m / 3 ^ (k + 1))) := by
      have h0 := (Nat.mod_add_div (2 ^ m) (3 ^ (k + 1))).symm
      have h1 : 3 ^ (k + 1) * (2 ^ m / 3 ^ (k + 1)) = 3 ^ k * (3 * (2 ^ m / 3 ^ (k + 1))) := by
        rw [pow_succ]; ring
      omega
    have hdiv : 2 ^ m / 3 ^ k = (2 ^ m % 3 ^ (k + 1)) / 3 ^ k + 3 * (2 ^ m / 3 ^ (k + 1)) := by
      conv_lhs => rw [hsplit]
      exact Nat.add_mul_div_left _ _ (by positivity)
    rw [hdiv, Nat.add_mul_mod_self_left] at h1
    exact h1
  rw [← pow_two_mod_eq_of_mod_period hmod] at h2
  exact two_mem_digits_of_div_mod (div_mod_of_mod_pow (by omega) h2)

private lemma leaf_sound {n v : ℕ} (hv : v = 2 ^ n % M)
    (h : hasDigitTwo (v / 3 ^ 16) 34 = true) : 2 ∈ Nat.digits 3 (2 ^ n) := by
  obtain ⟨j, hj, hdiv⟩ := hasDigitTwo_sound (v / 3 ^ 16) 34 h
  rw [Nat.div_div_eq_div_mul, ← pow_add] at hdiv
  apply two_mem_digits_of_div_mod (i := 16 + j)
  apply div_mod_of_mod_pow (K := 50) (by omega)
  rwa [← M_eq, ← hv]

private lemma mul_mod_pow {a b : ℕ} : ((2 ^ a % M) * (2 ^ b % M)) % M = 2 ^ (a + b) % M := by
  rw [pow_add, ← Nat.mul_mod]

private lemma checkTree_sound (d : ℕ) (hd : d ≤ 12) :
    ∀ (m n v : ℕ) (isZero : Bool),
      m < 2 * 3 ^ (16 - d) →
      n % (2 * 3 ^ (16 - d)) = m →
      86093442 < n → n ≤ 258280326 →
      v = 2 ^ m % M →
      isZero = decide (m = 0) →
      checkTree d v isZero = true →
      2 ∈ Nat.digits 3 (2 ^ n) := by
  induction d with
  | zero =>
    intro m n v isZero hm hmod hlo hhi hv hiz hchk
    simp only [Nat.sub_zero] at hm hmod
    unfold checkTree at hchk
    rw [pow3Lit_eq 16 (by omega) (by omega)] at hchk
    by_cases hdig : ((v / 3 ^ 16) % 3 == 2) = true
    · simp only [beq_iff_eq] at hdig
      exact digit_two_of_mod_M (by omega) hmod hv hdig
    · simp only [hdig, Bool.false_eq_true, ↓reduceIte] at hchk
      have hP : 2 * 3 ^ 16 = 86093442 := by decide
      have hs : stepLit 16 = 2 ^ (2 * 3 ^ 16) % M := by
        rw [stepLit_eq 16 (by omega) (by omega), stepRec_eq]
      have hv1 : (v * stepLit 16) % M = 2 ^ (m + 2 * 3 ^ 16) % M := by
        rw [hv, hs]; exact mul_mod_pow
      have hv2 : ((v * stepLit 16) % M * stepLit 16) % M = 2 ^ (m + 2 * (2 * 3 ^ 16)) % M := by
        rw [hv1, hs, show m + 2 * (2 * 3 ^ 16) = (m + 2 * 3 ^ 16) + 2 * 3 ^ 16 by ring]
        exact mul_mod_pow
      have hv3 : (((v * stepLit 16) % M * stepLit 16) % M * stepLit 16) % M = 2 ^ (m + 3 * (2 * 3 ^ 16)) % M := by
        rw [hv2, hs, show m + 3 * (2 * 3 ^ 16) = (m + 2 * (2 * 3 ^ 16)) + 2 * 3 ^ 16 by ring]
        exact mul_mod_pow
      have hn_eq : n = m + (n / (2 * 3 ^ 16)) * (2 * 3 ^ 16) := by
        have := (Nat.mod_add_div n (2 * 3 ^ 16)).symm
        rw [hmod, mul_comm] at this; exact this
      by_cases hizt : isZero = true
      · simp only [hizt, ↓reduceIte, Bool.and_eq_true] at hchk
        have hm0 : m = 0 := by rw [hizt] at hiz; exact of_decide_eq_true hiz.symm
        have hq : n / (2 * 3 ^ 16) = 2 ∨ n / (2 * 3 ^ 16) = 3 := by
          have hn' : n = (n / 86093442) * 86093442 := by rw [hP] at hn_eq; omega
          rw [hP]; omega
        rcases hq with hq2 | hq3
        · rw [hq2] at hn_eq
          exact leaf_sound (by rw [hn_eq]; exact hv2) hchk.1
        · rw [hq3] at hn_eq
          exact leaf_sound (by rw [hn_eq]; exact hv3) hchk.2
      · simp only [hizt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
        have hm0 : m ≠ 0 := by
          intro h0; subst h0; simp at hiz; exact hizt hiz
        have hq : n / (2 * 3 ^ 16) = 1 ∨ n / (2 * 3 ^ 16) = 2 := by
          have hn' : n = m + (n / 86093442) * 86093442 := by rw [hP] at hn_eq; exact hn_eq
          have hm' : m < 86093442 := by rw [← hP]; exact hm
          rw [hP]; omega
        rcases hq with hq1 | hq2
        · rw [hq1, one_mul] at hn_eq
          exact leaf_sound (by rw [hn_eq]; exact hv1) hchk.1
        · rw [hq2] at hn_eq
          exact leaf_sound (by rw [hn_eq]; exact hv2) hchk.2
  | succ d ih =>
    intro m n v isZero hm hmod hlo hhi hv hiz hchk
    have hk_eq : 16 - (d + 1) = 15 - d := by omega
    have hk1_eq : 16 - d = (15 - d) + 1 := by omega
    rw [hk_eq] at hm hmod
    set k := 15 - d
    have hk4 : 4 ≤ k := by omega
    have hk16 : k ≤ 16 := by omega
    unfold checkTree at hchk
    change (if (v / pow3Lit k) % 3 == 2 then true else _) = true at hchk
    rw [pow3Lit_eq k hk4 hk16] at hchk
    split_ifs at hchk with hdig
    · simp only [beq_iff_eq] at hdig
      exact digit_two_of_mod_M hk16 hmod hv hdig
    · simp only [Bool.and_eq_true] at hchk
      have hs : stepLit k = 2 ^ (2 * 3 ^ k) % M := by
        rw [stepLit_eq k hk4 hk16, stepRec_eq]
      have hP3 : 2 * 3 ^ (16 - d) = 3 * (2 * 3 ^ k) := by
        rw [hk1_eq, pow_succ]; ring
      set P := 2 * 3 ^ k
      have hPpos : 0 < P := by positivity
      set m' := n % (3 * P)
      have hm'_mod : m' % P = m := by
        rw [← hmod]; exact Nat.mod_mul_left_mod n 3 P
      have hm'_eq : m' = m + (m' / P) * P := by
        have := (Nat.mod_add_div m' P).symm
        rw [hm'_mod, mul_comm] at this; exact this
      have hm'_lt : m' < 3 * P := Nat.mod_lt n (by omega)
      have hq_lt : m' / P < 3 := (Nat.div_lt_iff_lt_mul hPpos).mpr (by linarith [hm'_lt])
      have hmod' : n % (2 * 3 ^ (16 - d)) = m' := by rw [hP3]
      have hm'_lt' : m' < 2 * 3 ^ (16 - d) := by rw [hP3]; exact hm'_lt
      interval_cases hq : m' / P
      · have hm'm : m' = m := by omega
        exact ih (by omega) m' n v isZero hm'_lt' hmod' hlo hhi (by rw [hm'm]; exact hv) (by rw [hm'm]; exact hiz) hchk.1.1
      · have hm'm : m' = m + P := by omega
        have hv1 : (v * stepLit k) % M = 2 ^ m' % M := by
          rw [hm'm, hv, hs, pow_add]; simp only [Nat.mul_mod, Nat.mod_mod]
        exact ih (by omega) m' n _ false hm'_lt' hmod' hlo hhi hv1 (by simp; omega) hchk.1.2
      · have hm'm : m' = m + 2 * P := by omega
        have hv2 : ((v * stepLit k) % M * stepLit k) % M = 2 ^ m' % M := by
          rw [hm'm, show m + 2 * P = (m + P) + P by ring, hv, hs, pow_add, pow_add]
          simp only [Nat.mul_mod, Nat.mod_mod]
        exact ih (by omega) m' n _ false hm'_lt' hmod' hlo hhi hv2 (by simp; omega) hchk.2

private theorem check_r0 : checkTree 12 1 true = true := by decide +kernel
private theorem val_r0 : (1 : ℕ) = 2 ^ 0 % M := by decide +kernel
private theorem check_r2 : checkTree 12 4 false = true := by decide +kernel
private theorem val_r2 : (4 : ℕ) = 2 ^ 2 % M := by decide +kernel
private theorem check_r8 : checkTree 12 256 false = true := by decide +kernel
private theorem val_r8 : (256 : ℕ) = 2 ^ 8 % M := by decide +kernel
private theorem check_r20 : checkTree 12 1048576 false = true := by decide +kernel
private theorem val_r20 : (1048576 : ℕ) = 2 ^ 20 % M := by decide +kernel
private theorem check_r24 : checkTree 12 16777216 false = true := by decide +kernel
private theorem val_r24 : (16777216 : ℕ) = 2 ^ 24 % M := by decide +kernel
private theorem check_r26 : checkTree 12 67108864 false = true := by decide +kernel
private theorem val_r26 : (67108864 : ℕ) = 2 ^ 26 % M := by decide +kernel
private theorem check_r54 : checkTree 12 18014398509481984 false = true := by decide +kernel
private theorem val_r54 : (18014398509481984 : ℕ) = 2 ^ 54 % M := by decide +kernel
private theorem check_r56 : checkTree 12 72057594037927936 false = true := by decide +kernel
private theorem val_r56 : (72057594037927936 : ℕ) = 2 ^ 56 % M := by decide +kernel
private theorem check_r62 : checkTree 12 4611686018427387904 false = true := by decide +kernel
private theorem val_r62 : (4611686018427387904 : ℕ) = 2 ^ 62 % M := by decide +kernel
private theorem check_r72 : checkTree 12 4722366482869645213696 false = true := by decide +kernel
private theorem val_r72 : (4722366482869645213696 : ℕ) = 2 ^ 72 % M := by decide +kernel
private theorem check_r74 : checkTree 12 18889465931478580854784 false = true := by decide +kernel
private theorem val_r74 : (18889465931478580854784 : ℕ) = 2 ^ 74 % M := by decide +kernel
private theorem check_r78 : checkTree 12 302231454903657293676544 false = true := by decide +kernel
private theorem val_r78 : (302231454903657293676544 : ℕ) = 2 ^ 78 % M := by decide +kernel
private theorem check_r80 : checkTree 12 491027831922776585935927 false = true := by decide +kernel
private theorem val_r80 : (491027831922776585935927 : ℕ) = 2 ^ 80 % M := by decide +kernel
private theorem check_r96 : checkTree 12 222694603794044270500447 false = true := by decide +kernel
private theorem val_r96 : (222694603794044270500447 : ℕ) = 2 ^ 96 % M := by decide +kernel
private theorem check_r126 : checkTree 12 265103834472837527025502 false = true := by decide +kernel
private theorem val_r126 : (265103834472837527025502 : ℕ) = 2 ^ 126 % M := by decide +kernel
private theorem check_r150 : checkTree 12 333941602435305690314386 false = true := by decide +kernel
private theorem val_r150 : (333941602435305690314386 : ℕ) = 2 ^ 150 % M := by decide +kernel

end CollatzLikeH1

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1.H1 := by
  intro n hlo hhi hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  have hP4 : 2 * 3 ^ (16 - 12) = 162 := by decide
  rcases hr with h0 | h2 | h8 | h20 | h24 | h26 | h54 | h56 | h62 | h72 | h74 | h78 | h80 | h96 | h126 | h150
  · exact CollatzLikeH1.checkTree_sound 12 (by omega) 0 n 1 true (by omega) (by rw [hP4]; exact h0) hlo hhi CollatzLikeH1.val_r0 (by decide) CollatzLikeH1.check_r0
  · exact CollatzLikeH1.checkTree_sound 12 (by omega) 2 n 4 false (by omega) (by rw [hP4]; exact h2) hlo hhi CollatzLikeH1.val_r2 (by decide) CollatzLikeH1.check_r2
  · exact CollatzLikeH1.checkTree_sound 12 (by omega) 8 n 256 false (by omega) (by rw [hP4]; exact h8) hlo hhi CollatzLikeH1.val_r8 (by decide) CollatzLikeH1.check_r8
  · exact CollatzLikeH1.checkTree_sound 12 (by omega) 20 n 1048576 false (by omega) (by rw [hP4]; exact h20) hlo hhi CollatzLikeH1.val_r20 (by decide) CollatzLikeH1.check_r20
  · exact CollatzLikeH1.checkTree_sound 12 (by omega) 24 n 16777216 false (by omega) (by rw [hP4]; exact h24) hlo hhi CollatzLikeH1.val_r24 (by decide) CollatzLikeH1.check_r24
  · exact CollatzLikeH1.checkTree_sound 12 (by omega) 26 n 67108864 false (by omega) (by rw [hP4]; exact h26) hlo hhi CollatzLikeH1.val_r26 (by decide) CollatzLikeH1.check_r26
  · exact CollatzLikeH1.checkTree_sound 12 (by omega) 54 n 18014398509481984 false (by omega) (by rw [hP4]; exact h54) hlo hhi CollatzLikeH1.val_r54 (by decide) CollatzLikeH1.check_r54
  · exact CollatzLikeH1.checkTree_sound 12 (by omega) 56 n 72057594037927936 false (by omega) (by rw [hP4]; exact h56) hlo hhi CollatzLikeH1.val_r56 (by decide) CollatzLikeH1.check_r56
  · exact CollatzLikeH1.checkTree_sound 12 (by omega) 62 n 4611686018427387904 false (by omega) (by rw [hP4]; exact h62) hlo hhi CollatzLikeH1.val_r62 (by decide) CollatzLikeH1.check_r62
  · exact CollatzLikeH1.checkTree_sound 12 (by omega) 72 n 4722366482869645213696 false (by omega) (by rw [hP4]; exact h72) hlo hhi CollatzLikeH1.val_r72 (by decide) CollatzLikeH1.check_r72
  · exact CollatzLikeH1.checkTree_sound 12 (by omega) 74 n 18889465931478580854784 false (by omega) (by rw [hP4]; exact h74) hlo hhi CollatzLikeH1.val_r74 (by decide) CollatzLikeH1.check_r74
  · exact CollatzLikeH1.checkTree_sound 12 (by omega) 78 n 302231454903657293676544 false (by omega) (by rw [hP4]; exact h78) hlo hhi CollatzLikeH1.val_r78 (by decide) CollatzLikeH1.check_r78
  · exact CollatzLikeH1.checkTree_sound 12 (by omega) 80 n 491027831922776585935927 false (by omega) (by rw [hP4]; exact h80) hlo hhi CollatzLikeH1.val_r80 (by decide) CollatzLikeH1.check_r80
  · exact CollatzLikeH1.checkTree_sound 12 (by omega) 96 n 222694603794044270500447 false (by omega) (by rw [hP4]; exact h96) hlo hhi CollatzLikeH1.val_r96 (by decide) CollatzLikeH1.check_r96
  · exact CollatzLikeH1.checkTree_sound 12 (by omega) 126 n 265103834472837527025502 false (by omega) (by rw [hP4]; exact h126) hlo hhi CollatzLikeH1.val_r126 (by decide) CollatzLikeH1.check_r126
  · exact CollatzLikeH1.checkTree_sound 12 (by omega) 150 n 333941602435305690314386 false (by omega) (by rw [hP4]; exact h150) hlo hhi CollatzLikeH1.val_r150 (by decide) CollatzLikeH1.check_r150
