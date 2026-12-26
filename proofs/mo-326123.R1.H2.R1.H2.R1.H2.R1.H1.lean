import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1

-- Proof of mo-326123.R1.H2.R1.H2.R1.H2.R1.H1:
-- no prime p in [200000, 600000) with p % 8 = 3 satisfies p ^ 3 ∣ 2 ^ ((p - 1) / 2) + 1.
-- Credit: @bigdegenenergy

namespace OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H1

/-- Tail-recursive fuel-bounded binary modular exponentiation. -/
private def powModAcc : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _, _ => acc
  | fuel + 1, acc, b, e, m =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then acc * b % m else acc
      powModAcc fuel acc' (b * b % m) (e / 2) m

private theorem powModAcc_eq :
    ∀ fuel acc b e m : ℕ, e < 2 ^ fuel → acc < m →
      powModAcc fuel acc b e m = (acc * b ^ e) % m
  | 0, acc, b, e, m, he, hacc => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAcc, Nat.mod_eq_of_lt hacc]
  | fuel + 1, acc, b, e, m, he, hacc => by
    unfold powModAcc
    by_cases h0 : e = 0
    · subst h0
      simp [Nat.mod_eq_of_lt hacc]
    · have hmpos : 0 < m := by omega
      have hhalf_lt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      simp only [h0, beq_iff_eq, ↓reduceIte]
      by_cases h2 : e % 2 = 1
      · simp only [h2, ↓reduceIte]
        have hacc' : acc * b % m < m := Nat.mod_lt _ hmpos
        rw [powModAcc_eq fuel (acc * b % m) (b * b % m) (e / 2) m hhalf_lt hacc']
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← sq, ← pow_mul]
        rw [mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
      · simp only [h2, ↓reduceIte]
        rw [powModAcc_eq fuel acc (b * b % m) (e / 2) m hhalf_lt hacc]
        rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← sq, ← pow_mul]
        rw [show 2 * (e / 2) = e by omega]

/-- Check that `p = 8 * k + 3` is either divisible by an odd prime `≤ 199`, or fails
`2 ^ (4 * k + 1) ≡ -1 (mod p)`, or fails `2 ^ (4 * k + 1) ≡ -1 (mod p ^ 2)`. -/
private def checkOne (k : ℕ) : Bool :=
  let p := 8 * k + 3
  p % 3 == 0 || p % 5 == 0 || p % 7 == 0 || p % 11 == 0 || p % 13 == 0 ||
    p % 17 == 0 || p % 19 == 0 || p % 23 == 0 || p % 29 == 0 || p % 31 == 0 ||
    p % 37 == 0 || p % 41 == 0 || p % 43 == 0 || p % 47 == 0 || p % 53 == 0 ||
    p % 59 == 0 || p % 61 == 0 || p % 67 == 0 || p % 71 == 0 || p % 73 == 0 ||
    p % 79 == 0 || p % 83 == 0 || p % 89 == 0 || p % 97 == 0 ||
    p % 101 == 0 || p % 103 == 0 || p % 107 == 0 || p % 109 == 0 || p % 113 == 0 ||
    p % 127 == 0 || p % 131 == 0 || p % 137 == 0 || p % 139 == 0 || p % 149 == 0 ||
    p % 151 == 0 || p % 157 == 0 || p % 163 == 0 || p % 167 == 0 || p % 173 == 0 ||
    p % 179 == 0 || p % 181 == 0 || p % 191 == 0 || p % 193 == 0 || p % 197 == 0 ||
    p % 199 == 0 ||
    powModAcc 19 1 2 (4 * k + 1) p != p - 1 ||
    powModAcc 19 1 2 (4 * k + 1) (p * p) != p * p - 1

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkOne (lo + len) && checkRange lo len

private theorem checkRange_sound (lo : ℕ) :
    ∀ len, checkRange lo len = true → ∀ k, lo ≤ k → k < lo + len → checkOne k = true
  | 0, _, _, h1, h2 => by omega
  | len + 1, h, k, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hk : k = lo + len
    · exact hk ▸ h.1
    · exact checkRange_sound lo len h.2 k h1 (by omega)

private theorem not_mod_zero_of_prime {p q : ℕ} (hp : p.Prime) (hp200 : 200 ≤ p)
    (hq2 : 2 ≤ q) (hq199 : q ≤ 199) : p % q ≠ 0 := by
  intro h0
  have hd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
  rcases hp.eq_one_or_self_of_dvd q hd with rfl | rfl <;> omega

private theorem checkOne_sound {k p : ℕ} (hcheck : checkOne k = true) (hp : p.Prime)
    (hp200 : 200 ≤ p) (hpeq : p = 8 * k + 3) :
    powModAcc 19 1 2 (4 * k + 1) p ≠ p - 1 ∨
      powModAcc 19 1 2 (4 * k + 1) (p * p) ≠ p * p - 1 := by
  have hmod : ∀ q : ℕ, 2 ≤ q → q ≤ 199 → ((8 * k + 3) % q == 0) = false := by
    intro q hq2 hq199
    rw [← hpeq, beq_eq_false_iff_ne]
    exact not_mod_zero_of_prime hp hp200 hq2 hq199
  simp only [checkOne,
    hmod 3 (by norm_num) (by norm_num), hmod 5 (by norm_num) (by norm_num),
    hmod 7 (by norm_num) (by norm_num), hmod 11 (by norm_num) (by norm_num),
    hmod 13 (by norm_num) (by norm_num), hmod 17 (by norm_num) (by norm_num),
    hmod 19 (by norm_num) (by norm_num), hmod 23 (by norm_num) (by norm_num),
    hmod 29 (by norm_num) (by norm_num), hmod 31 (by norm_num) (by norm_num),
    hmod 37 (by norm_num) (by norm_num), hmod 41 (by norm_num) (by norm_num),
    hmod 43 (by norm_num) (by norm_num), hmod 47 (by norm_num) (by norm_num),
    hmod 53 (by norm_num) (by norm_num), hmod 59 (by norm_num) (by norm_num),
    hmod 61 (by norm_num) (by norm_num), hmod 67 (by norm_num) (by norm_num),
    hmod 71 (by norm_num) (by norm_num), hmod 73 (by norm_num) (by norm_num),
    hmod 79 (by norm_num) (by norm_num), hmod 83 (by norm_num) (by norm_num),
    hmod 89 (by norm_num) (by norm_num), hmod 97 (by norm_num) (by norm_num),
    hmod 101 (by norm_num) (by norm_num), hmod 103 (by norm_num) (by norm_num),
    hmod 107 (by norm_num) (by norm_num), hmod 109 (by norm_num) (by norm_num),
    hmod 113 (by norm_num) (by norm_num), hmod 127 (by norm_num) (by norm_num),
    hmod 131 (by norm_num) (by norm_num), hmod 137 (by norm_num) (by norm_num),
    hmod 139 (by norm_num) (by norm_num), hmod 149 (by norm_num) (by norm_num),
    hmod 151 (by norm_num) (by norm_num), hmod 157 (by norm_num) (by norm_num),
    hmod 163 (by norm_num) (by norm_num), hmod 167 (by norm_num) (by norm_num),
    hmod 173 (by norm_num) (by norm_num), hmod 179 (by norm_num) (by norm_num),
    hmod 181 (by norm_num) (by norm_num), hmod 191 (by norm_num) (by norm_num),
    hmod 193 (by norm_num) (by norm_num), hmod 197 (by norm_num) (by norm_num),
    hmod 199 (by norm_num) (by norm_num),
    Bool.false_or, Bool.or_eq_true, bne_iff_ne] at hcheck
  simpa [hpeq] using hcheck

private theorem chunk_00 : checkRange 25000 625 = true := by decide +kernel
private theorem chunk_01 : checkRange 25625 625 = true := by decide +kernel
private theorem chunk_02 : checkRange 26250 625 = true := by decide +kernel
private theorem chunk_03 : checkRange 26875 625 = true := by decide +kernel
private theorem chunk_04 : checkRange 27500 625 = true := by decide +kernel
private theorem chunk_05 : checkRange 28125 625 = true := by decide +kernel
private theorem chunk_06 : checkRange 28750 625 = true := by decide +kernel
private theorem chunk_07 : checkRange 29375 625 = true := by decide +kernel
private theorem chunk_08 : checkRange 30000 625 = true := by decide +kernel
private theorem chunk_09 : checkRange 30625 625 = true := by decide +kernel
private theorem chunk_10 : checkRange 31250 625 = true := by decide +kernel
private theorem chunk_11 : checkRange 31875 625 = true := by decide +kernel
private theorem chunk_12 : checkRange 32500 625 = true := by decide +kernel
private theorem chunk_13 : checkRange 33125 625 = true := by decide +kernel
private theorem chunk_14 : checkRange 33750 625 = true := by decide +kernel
private theorem chunk_15 : checkRange 34375 625 = true := by decide +kernel
private theorem chunk_16 : checkRange 35000 625 = true := by decide +kernel
private theorem chunk_17 : checkRange 35625 625 = true := by decide +kernel
private theorem chunk_18 : checkRange 36250 625 = true := by decide +kernel
private theorem chunk_19 : checkRange 36875 625 = true := by decide +kernel
private theorem chunk_20 : checkRange 37500 625 = true := by decide +kernel
private theorem chunk_21 : checkRange 38125 625 = true := by decide +kernel
private theorem chunk_22 : checkRange 38750 625 = true := by decide +kernel
private theorem chunk_23 : checkRange 39375 625 = true := by decide +kernel
private theorem chunk_24 : checkRange 40000 625 = true := by decide +kernel
private theorem chunk_25 : checkRange 40625 625 = true := by decide +kernel
private theorem chunk_26 : checkRange 41250 625 = true := by decide +kernel
private theorem chunk_27 : checkRange 41875 625 = true := by decide +kernel
private theorem chunk_28 : checkRange 42500 625 = true := by decide +kernel
private theorem chunk_29 : checkRange 43125 625 = true := by decide +kernel
private theorem chunk_30 : checkRange 43750 625 = true := by decide +kernel
private theorem chunk_31 : checkRange 44375 625 = true := by decide +kernel
private theorem chunk_32 : checkRange 45000 625 = true := by decide +kernel
private theorem chunk_33 : checkRange 45625 625 = true := by decide +kernel
private theorem chunk_34 : checkRange 46250 625 = true := by decide +kernel
private theorem chunk_35 : checkRange 46875 625 = true := by decide +kernel
private theorem chunk_36 : checkRange 47500 625 = true := by decide +kernel
private theorem chunk_37 : checkRange 48125 625 = true := by decide +kernel
private theorem chunk_38 : checkRange 48750 625 = true := by decide +kernel
private theorem chunk_39 : checkRange 49375 625 = true := by decide +kernel
private theorem chunk_40 : checkRange 50000 625 = true := by decide +kernel
private theorem chunk_41 : checkRange 50625 625 = true := by decide +kernel
private theorem chunk_42 : checkRange 51250 625 = true := by decide +kernel
private theorem chunk_43 : checkRange 51875 625 = true := by decide +kernel
private theorem chunk_44 : checkRange 52500 625 = true := by decide +kernel
private theorem chunk_45 : checkRange 53125 625 = true := by decide +kernel
private theorem chunk_46 : checkRange 53750 625 = true := by decide +kernel
private theorem chunk_47 : checkRange 54375 625 = true := by decide +kernel
private theorem chunk_48 : checkRange 55000 625 = true := by decide +kernel
private theorem chunk_49 : checkRange 55625 625 = true := by decide +kernel
private theorem chunk_50 : checkRange 56250 625 = true := by decide +kernel
private theorem chunk_51 : checkRange 56875 625 = true := by decide +kernel
private theorem chunk_52 : checkRange 57500 625 = true := by decide +kernel
private theorem chunk_53 : checkRange 58125 625 = true := by decide +kernel
private theorem chunk_54 : checkRange 58750 625 = true := by decide +kernel
private theorem chunk_55 : checkRange 59375 625 = true := by decide +kernel
private theorem chunk_56 : checkRange 60000 625 = true := by decide +kernel
private theorem chunk_57 : checkRange 60625 625 = true := by decide +kernel
private theorem chunk_58 : checkRange 61250 625 = true := by decide +kernel
private theorem chunk_59 : checkRange 61875 625 = true := by decide +kernel
private theorem chunk_60 : checkRange 62500 625 = true := by decide +kernel
private theorem chunk_61 : checkRange 63125 625 = true := by decide +kernel
private theorem chunk_62 : checkRange 63750 625 = true := by decide +kernel
private theorem chunk_63 : checkRange 64375 625 = true := by decide +kernel
private theorem chunk_64 : checkRange 65000 625 = true := by decide +kernel
private theorem chunk_65 : checkRange 65625 625 = true := by decide +kernel
private theorem chunk_66 : checkRange 66250 625 = true := by decide +kernel
private theorem chunk_67 : checkRange 66875 625 = true := by decide +kernel
private theorem chunk_68 : checkRange 67500 625 = true := by decide +kernel
private theorem chunk_69 : checkRange 68125 625 = true := by decide +kernel
private theorem chunk_70 : checkRange 68750 625 = true := by decide +kernel
private theorem chunk_71 : checkRange 69375 625 = true := by decide +kernel
private theorem chunk_72 : checkRange 70000 625 = true := by decide +kernel
private theorem chunk_73 : checkRange 70625 625 = true := by decide +kernel
private theorem chunk_74 : checkRange 71250 625 = true := by decide +kernel
private theorem chunk_75 : checkRange 71875 625 = true := by decide +kernel
private theorem chunk_76 : checkRange 72500 625 = true := by decide +kernel
private theorem chunk_77 : checkRange 73125 625 = true := by decide +kernel
private theorem chunk_78 : checkRange 73750 625 = true := by decide +kernel
private theorem chunk_79 : checkRange 74375 625 = true := by decide +kernel

private theorem group_0 (k : ℕ) (hlo : 25000 ≤ k) (hhi : k < 31250) : checkOne k = true := by
  if h : k < 25625 then exact checkRange_sound 25000 625 chunk_00 k hlo h
  else if h : k < 26250 then exact checkRange_sound 25625 625 chunk_01 k (by omega) h
  else if h : k < 26875 then exact checkRange_sound 26250 625 chunk_02 k (by omega) h
  else if h : k < 27500 then exact checkRange_sound 26875 625 chunk_03 k (by omega) h
  else if h : k < 28125 then exact checkRange_sound 27500 625 chunk_04 k (by omega) h
  else if h : k < 28750 then exact checkRange_sound 28125 625 chunk_05 k (by omega) h
  else if h : k < 29375 then exact checkRange_sound 28750 625 chunk_06 k (by omega) h
  else if h : k < 30000 then exact checkRange_sound 29375 625 chunk_07 k (by omega) h
  else if h : k < 30625 then exact checkRange_sound 30000 625 chunk_08 k (by omega) h
  else exact checkRange_sound 30625 625 chunk_09 k (by omega) hhi

private theorem group_1 (k : ℕ) (hlo : 31250 ≤ k) (hhi : k < 37500) : checkOne k = true := by
  if h : k < 31875 then exact checkRange_sound 31250 625 chunk_10 k hlo h
  else if h : k < 32500 then exact checkRange_sound 31875 625 chunk_11 k (by omega) h
  else if h : k < 33125 then exact checkRange_sound 32500 625 chunk_12 k (by omega) h
  else if h : k < 33750 then exact checkRange_sound 33125 625 chunk_13 k (by omega) h
  else if h : k < 34375 then exact checkRange_sound 33750 625 chunk_14 k (by omega) h
  else if h : k < 35000 then exact checkRange_sound 34375 625 chunk_15 k (by omega) h
  else if h : k < 35625 then exact checkRange_sound 35000 625 chunk_16 k (by omega) h
  else if h : k < 36250 then exact checkRange_sound 35625 625 chunk_17 k (by omega) h
  else if h : k < 36875 then exact checkRange_sound 36250 625 chunk_18 k (by omega) h
  else exact checkRange_sound 36875 625 chunk_19 k (by omega) hhi

private theorem group_2 (k : ℕ) (hlo : 37500 ≤ k) (hhi : k < 43750) : checkOne k = true := by
  if h : k < 38125 then exact checkRange_sound 37500 625 chunk_20 k hlo h
  else if h : k < 38750 then exact checkRange_sound 38125 625 chunk_21 k (by omega) h
  else if h : k < 39375 then exact checkRange_sound 38750 625 chunk_22 k (by omega) h
  else if h : k < 40000 then exact checkRange_sound 39375 625 chunk_23 k (by omega) h
  else if h : k < 40625 then exact checkRange_sound 40000 625 chunk_24 k (by omega) h
  else if h : k < 41250 then exact checkRange_sound 40625 625 chunk_25 k (by omega) h
  else if h : k < 41875 then exact checkRange_sound 41250 625 chunk_26 k (by omega) h
  else if h : k < 42500 then exact checkRange_sound 41875 625 chunk_27 k (by omega) h
  else if h : k < 43125 then exact checkRange_sound 42500 625 chunk_28 k (by omega) h
  else exact checkRange_sound 43125 625 chunk_29 k (by omega) hhi

private theorem group_3 (k : ℕ) (hlo : 43750 ≤ k) (hhi : k < 50000) : checkOne k = true := by
  if h : k < 44375 then exact checkRange_sound 43750 625 chunk_30 k hlo h
  else if h : k < 45000 then exact checkRange_sound 44375 625 chunk_31 k (by omega) h
  else if h : k < 45625 then exact checkRange_sound 45000 625 chunk_32 k (by omega) h
  else if h : k < 46250 then exact checkRange_sound 45625 625 chunk_33 k (by omega) h
  else if h : k < 46875 then exact checkRange_sound 46250 625 chunk_34 k (by omega) h
  else if h : k < 47500 then exact checkRange_sound 46875 625 chunk_35 k (by omega) h
  else if h : k < 48125 then exact checkRange_sound 47500 625 chunk_36 k (by omega) h
  else if h : k < 48750 then exact checkRange_sound 48125 625 chunk_37 k (by omega) h
  else if h : k < 49375 then exact checkRange_sound 48750 625 chunk_38 k (by omega) h
  else exact checkRange_sound 49375 625 chunk_39 k (by omega) hhi

private theorem group_4 (k : ℕ) (hlo : 50000 ≤ k) (hhi : k < 56250) : checkOne k = true := by
  if h : k < 50625 then exact checkRange_sound 50000 625 chunk_40 k hlo h
  else if h : k < 51250 then exact checkRange_sound 50625 625 chunk_41 k (by omega) h
  else if h : k < 51875 then exact checkRange_sound 51250 625 chunk_42 k (by omega) h
  else if h : k < 52500 then exact checkRange_sound 51875 625 chunk_43 k (by omega) h
  else if h : k < 53125 then exact checkRange_sound 52500 625 chunk_44 k (by omega) h
  else if h : k < 53750 then exact checkRange_sound 53125 625 chunk_45 k (by omega) h
  else if h : k < 54375 then exact checkRange_sound 53750 625 chunk_46 k (by omega) h
  else if h : k < 55000 then exact checkRange_sound 54375 625 chunk_47 k (by omega) h
  else if h : k < 55625 then exact checkRange_sound 55000 625 chunk_48 k (by omega) h
  else exact checkRange_sound 55625 625 chunk_49 k (by omega) hhi

private theorem group_5 (k : ℕ) (hlo : 56250 ≤ k) (hhi : k < 62500) : checkOne k = true := by
  if h : k < 56875 then exact checkRange_sound 56250 625 chunk_50 k hlo h
  else if h : k < 57500 then exact checkRange_sound 56875 625 chunk_51 k (by omega) h
  else if h : k < 58125 then exact checkRange_sound 57500 625 chunk_52 k (by omega) h
  else if h : k < 58750 then exact checkRange_sound 58125 625 chunk_53 k (by omega) h
  else if h : k < 59375 then exact checkRange_sound 58750 625 chunk_54 k (by omega) h
  else if h : k < 60000 then exact checkRange_sound 59375 625 chunk_55 k (by omega) h
  else if h : k < 60625 then exact checkRange_sound 60000 625 chunk_56 k (by omega) h
  else if h : k < 61250 then exact checkRange_sound 60625 625 chunk_57 k (by omega) h
  else if h : k < 61875 then exact checkRange_sound 61250 625 chunk_58 k (by omega) h
  else exact checkRange_sound 61875 625 chunk_59 k (by omega) hhi

private theorem group_6 (k : ℕ) (hlo : 62500 ≤ k) (hhi : k < 68750) : checkOne k = true := by
  if h : k < 63125 then exact checkRange_sound 62500 625 chunk_60 k hlo h
  else if h : k < 63750 then exact checkRange_sound 63125 625 chunk_61 k (by omega) h
  else if h : k < 64375 then exact checkRange_sound 63750 625 chunk_62 k (by omega) h
  else if h : k < 65000 then exact checkRange_sound 64375 625 chunk_63 k (by omega) h
  else if h : k < 65625 then exact checkRange_sound 65000 625 chunk_64 k (by omega) h
  else if h : k < 66250 then exact checkRange_sound 65625 625 chunk_65 k (by omega) h
  else if h : k < 66875 then exact checkRange_sound 66250 625 chunk_66 k (by omega) h
  else if h : k < 67500 then exact checkRange_sound 66875 625 chunk_67 k (by omega) h
  else if h : k < 68125 then exact checkRange_sound 67500 625 chunk_68 k (by omega) h
  else exact checkRange_sound 68125 625 chunk_69 k (by omega) hhi

private theorem group_7 (k : ℕ) (hlo : 68750 ≤ k) (hhi : k < 75000) : checkOne k = true := by
  if h : k < 69375 then exact checkRange_sound 68750 625 chunk_70 k hlo h
  else if h : k < 70000 then exact checkRange_sound 69375 625 chunk_71 k (by omega) h
  else if h : k < 70625 then exact checkRange_sound 70000 625 chunk_72 k (by omega) h
  else if h : k < 71250 then exact checkRange_sound 70625 625 chunk_73 k (by omega) h
  else if h : k < 71875 then exact checkRange_sound 71250 625 chunk_74 k (by omega) h
  else if h : k < 72500 then exact checkRange_sound 71875 625 chunk_75 k (by omega) h
  else if h : k < 73125 then exact checkRange_sound 72500 625 chunk_76 k (by omega) h
  else if h : k < 73750 then exact checkRange_sound 73125 625 chunk_77 k (by omega) h
  else if h : k < 74375 then exact checkRange_sound 73750 625 chunk_78 k (by omega) h
  else exact checkRange_sound 74375 625 chunk_79 k (by omega) hhi

private theorem checkOne_all (k : ℕ) (hlo : 25000 ≤ k) (hhi : k < 75000) : checkOne k = true := by
  if h : k < 31250 then exact group_0 k hlo h
  else if h : k < 37500 then exact group_1 k (by omega) h
  else if h : k < 43750 then exact group_2 k (by omega) h
  else if h : k < 50000 then exact group_3 k (by omega) h
  else if h : k < 56250 then exact group_4 k (by omega) h
  else if h : k < 62500 then exact group_5 k (by omega) h
  else if h : k < 68750 then exact group_6 k (by omega) h
  else exact group_7 k (by omega) hhi

private theorem not_dvd_succ_of_mod_ne {M x : ℕ} (hM : 2 ≤ M) (hne : x % M ≠ M - 1) :
    ¬ M ∣ x + 1 := by
  rintro ⟨c, hc⟩
  have hcpos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · omega
    · exact hpos
  have heq : x = M * (c - 1) + (M - 1) := by
    have : M * c = M * (c - 1) + M := by
      calc M * c = M * ((c - 1) + 1) := by congr 1; omega
        _ = M * (c - 1) + M := by ring
    omega
  apply hne
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

end OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hp hlo hhi hmod hw
  set k := p / 8 with hkdef
  have hpeq : p = 8 * k + 3 := by omega
  have heq_exp : (p - 1) / 2 = 4 * k + 1 := by omega
  have hlt_exp : 4 * k + 1 < 2 ^ 19 := by norm_num; omega
  have hdisj := checkOne_sound (checkOne_all k (by omega) (by omega)) hp (by omega) hpeq
  rcases hdisj with hp_ne | hpp_ne
  · rw [powModAcc_eq 19 1 2 (4 * k + 1) p hlt_exp (by omega), one_mul, ← heq_exp] at hp_ne
    have hpdvd : p ∣ 2 ^ ((p - 1) / 2) + 1 :=
      (dvd_pow_self p (by norm_num : 3 ≠ 0)).trans hw
    exact not_dvd_succ_of_mod_ne (by omega) hp_ne hpdvd
  · have hpp_gt : 1 < p * p := by nlinarith
    rw [powModAcc_eq 19 1 2 (4 * k + 1) (p * p) hlt_exp hpp_gt, one_mul, ← heq_exp] at hpp_ne
    have hppdvd : p * p ∣ 2 ^ ((p - 1) / 2) + 1 :=
      (show p * p ∣ p ^ 3 from ⟨p, by ring⟩).trans hw
    exact not_dvd_succ_of_mod_ne (by nlinarith) hpp_ne hppdvd
