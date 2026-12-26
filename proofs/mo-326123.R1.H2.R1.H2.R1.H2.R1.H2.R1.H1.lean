import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Proof of mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1:
-- no prime p in [600000, 1000000) with p % 8 = 3 satisfies p ^ 4 ∣ 2 ^ ((p - 1) / 2) + 1.
-- Credit: @bigdegenenergy

namespace OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

/-- Fast base-2 modular exponentiation with base case `e < 60`. -/
private def pow2Mod : ℕ → ℕ → ℕ → ℕ
  | 0, e, m => (2 ^ e) % m
  | fuel + 1, e, m =>
    if e < 60 then (2 ^ e) % m
    else
      let h := pow2Mod fuel (e / 2) m
      let sq := h * h % m
      if e % 2 == 1 then
        let d := sq + sq
        if d < m then d else d - m
      else sq

private theorem pow2Mod_eq :
    ∀ fuel e m : ℕ, 1 < m → pow2Mod fuel e m = (2 ^ e) % m
  | 0, _, _, _ => rfl
  | fuel + 1, e, m, hm => by
    unfold pow2Mod
    by_cases hlt : e < 60
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]
      have ih := pow2Mod_eq fuel (e / 2) m hm
      have hsq : (pow2Mod fuel (e / 2) m * pow2Mod fuel (e / 2) m) % m = (2 ^ (2 * (e / 2))) % m := by
        rw [ih, ← Nat.mul_mod, ← sq, ← pow_mul, mul_comm (e / 2) 2]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_iff_eq, ↓reduceIte]
        set s := (pow2Mod fuel (e / 2) m * pow2Mod fuel (e / 2) m) % m
        have hs_lt : s < m := Nat.mod_lt _ (by omega)
        have he : 2 * (e / 2) + 1 = e := by omega
        have h2e : (2 ^ e) % m = (s + s) % m := by
          rw [← he, pow_succ, mul_two, Nat.add_mod, ← hsq]
        rw [h2e]
        by_cases hd : s + s < m
        · simp only [hd, ↓reduceIte, Nat.mod_eq_of_lt hd]
        · simp only [hd, ↓reduceIte]
          have h1 : s + s = m * 1 + (s + s - m) := by omega
          conv_rhs => rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · simp only [hodd, beq_iff_eq, ↓reduceIte]
        have he : 2 * (e / 2) = e := by omega
        rw [hsq, he]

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
    pow2Mod 14 (4 * k + 1) p != p - 1 ||
    pow2Mod 14 (4 * k + 1) (p * p) != p * p - 1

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
    pow2Mod 14 (4 * k + 1) p ≠ p - 1 ∨
      pow2Mod 14 (4 * k + 1) (p * p) ≠ p * p - 1 := by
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

private theorem chunk_00 : checkRange 75000 500 = true := by decide +kernel
private theorem chunk_01 : checkRange 75500 500 = true := by decide +kernel
private theorem chunk_02 : checkRange 76000 500 = true := by decide +kernel
private theorem chunk_03 : checkRange 76500 500 = true := by decide +kernel
private theorem chunk_04 : checkRange 77000 500 = true := by decide +kernel
private theorem chunk_05 : checkRange 77500 500 = true := by decide +kernel
private theorem chunk_06 : checkRange 78000 500 = true := by decide +kernel
private theorem chunk_07 : checkRange 78500 500 = true := by decide +kernel
private theorem chunk_08 : checkRange 79000 500 = true := by decide +kernel
private theorem chunk_09 : checkRange 79500 500 = true := by decide +kernel
private theorem chunk_10 : checkRange 80000 500 = true := by decide +kernel
private theorem chunk_11 : checkRange 80500 500 = true := by decide +kernel
private theorem chunk_12 : checkRange 81000 500 = true := by decide +kernel
private theorem chunk_13 : checkRange 81500 500 = true := by decide +kernel
private theorem chunk_14 : checkRange 82000 500 = true := by decide +kernel
private theorem chunk_15 : checkRange 82500 500 = true := by decide +kernel
private theorem chunk_16 : checkRange 83000 500 = true := by decide +kernel
private theorem chunk_17 : checkRange 83500 500 = true := by decide +kernel
private theorem chunk_18 : checkRange 84000 500 = true := by decide +kernel
private theorem chunk_19 : checkRange 84500 500 = true := by decide +kernel
private theorem chunk_20 : checkRange 85000 500 = true := by decide +kernel
private theorem chunk_21 : checkRange 85500 500 = true := by decide +kernel
private theorem chunk_22 : checkRange 86000 500 = true := by decide +kernel
private theorem chunk_23 : checkRange 86500 500 = true := by decide +kernel
private theorem chunk_24 : checkRange 87000 500 = true := by decide +kernel
private theorem chunk_25 : checkRange 87500 500 = true := by decide +kernel
private theorem chunk_26 : checkRange 88000 500 = true := by decide +kernel
private theorem chunk_27 : checkRange 88500 500 = true := by decide +kernel
private theorem chunk_28 : checkRange 89000 500 = true := by decide +kernel
private theorem chunk_29 : checkRange 89500 500 = true := by decide +kernel
private theorem chunk_30 : checkRange 90000 500 = true := by decide +kernel
private theorem chunk_31 : checkRange 90500 500 = true := by decide +kernel
private theorem chunk_32 : checkRange 91000 500 = true := by decide +kernel
private theorem chunk_33 : checkRange 91500 500 = true := by decide +kernel
private theorem chunk_34 : checkRange 92000 500 = true := by decide +kernel
private theorem chunk_35 : checkRange 92500 500 = true := by decide +kernel
private theorem chunk_36 : checkRange 93000 500 = true := by decide +kernel
private theorem chunk_37 : checkRange 93500 500 = true := by decide +kernel
private theorem chunk_38 : checkRange 94000 500 = true := by decide +kernel
private theorem chunk_39 : checkRange 94500 500 = true := by decide +kernel
private theorem chunk_40 : checkRange 95000 500 = true := by decide +kernel
private theorem chunk_41 : checkRange 95500 500 = true := by decide +kernel
private theorem chunk_42 : checkRange 96000 500 = true := by decide +kernel
private theorem chunk_43 : checkRange 96500 500 = true := by decide +kernel
private theorem chunk_44 : checkRange 97000 500 = true := by decide +kernel
private theorem chunk_45 : checkRange 97500 500 = true := by decide +kernel
private theorem chunk_46 : checkRange 98000 500 = true := by decide +kernel
private theorem chunk_47 : checkRange 98500 500 = true := by decide +kernel
private theorem chunk_48 : checkRange 99000 500 = true := by decide +kernel
private theorem chunk_49 : checkRange 99500 500 = true := by decide +kernel
private theorem chunk_50 : checkRange 100000 500 = true := by decide +kernel
private theorem chunk_51 : checkRange 100500 500 = true := by decide +kernel
private theorem chunk_52 : checkRange 101000 500 = true := by decide +kernel
private theorem chunk_53 : checkRange 101500 500 = true := by decide +kernel
private theorem chunk_54 : checkRange 102000 500 = true := by decide +kernel
private theorem chunk_55 : checkRange 102500 500 = true := by decide +kernel
private theorem chunk_56 : checkRange 103000 500 = true := by decide +kernel
private theorem chunk_57 : checkRange 103500 500 = true := by decide +kernel
private theorem chunk_58 : checkRange 104000 500 = true := by decide +kernel
private theorem chunk_59 : checkRange 104500 500 = true := by decide +kernel
private theorem chunk_60 : checkRange 105000 500 = true := by decide +kernel
private theorem chunk_61 : checkRange 105500 500 = true := by decide +kernel
private theorem chunk_62 : checkRange 106000 500 = true := by decide +kernel
private theorem chunk_63 : checkRange 106500 500 = true := by decide +kernel
private theorem chunk_64 : checkRange 107000 500 = true := by decide +kernel
private theorem chunk_65 : checkRange 107500 500 = true := by decide +kernel
private theorem chunk_66 : checkRange 108000 500 = true := by decide +kernel
private theorem chunk_67 : checkRange 108500 500 = true := by decide +kernel
private theorem chunk_68 : checkRange 109000 500 = true := by decide +kernel
private theorem chunk_69 : checkRange 109500 500 = true := by decide +kernel
private theorem chunk_70 : checkRange 110000 500 = true := by decide +kernel
private theorem chunk_71 : checkRange 110500 500 = true := by decide +kernel
private theorem chunk_72 : checkRange 111000 500 = true := by decide +kernel
private theorem chunk_73 : checkRange 111500 500 = true := by decide +kernel
private theorem chunk_74 : checkRange 112000 500 = true := by decide +kernel
private theorem chunk_75 : checkRange 112500 500 = true := by decide +kernel
private theorem chunk_76 : checkRange 113000 500 = true := by decide +kernel
private theorem chunk_77 : checkRange 113500 500 = true := by decide +kernel
private theorem chunk_78 : checkRange 114000 500 = true := by decide +kernel
private theorem chunk_79 : checkRange 114500 500 = true := by decide +kernel
private theorem chunk_80 : checkRange 115000 500 = true := by decide +kernel
private theorem chunk_81 : checkRange 115500 500 = true := by decide +kernel
private theorem chunk_82 : checkRange 116000 500 = true := by decide +kernel
private theorem chunk_83 : checkRange 116500 500 = true := by decide +kernel
private theorem chunk_84 : checkRange 117000 500 = true := by decide +kernel
private theorem chunk_85 : checkRange 117500 500 = true := by decide +kernel
private theorem chunk_86 : checkRange 118000 500 = true := by decide +kernel
private theorem chunk_87 : checkRange 118500 500 = true := by decide +kernel
private theorem chunk_88 : checkRange 119000 500 = true := by decide +kernel
private theorem chunk_89 : checkRange 119500 500 = true := by decide +kernel
private theorem chunk_90 : checkRange 120000 500 = true := by decide +kernel
private theorem chunk_91 : checkRange 120500 500 = true := by decide +kernel
private theorem chunk_92 : checkRange 121000 500 = true := by decide +kernel
private theorem chunk_93 : checkRange 121500 500 = true := by decide +kernel
private theorem chunk_94 : checkRange 122000 500 = true := by decide +kernel
private theorem chunk_95 : checkRange 122500 500 = true := by decide +kernel
private theorem chunk_96 : checkRange 123000 500 = true := by decide +kernel
private theorem chunk_97 : checkRange 123500 500 = true := by decide +kernel
private theorem chunk_98 : checkRange 124000 500 = true := by decide +kernel
private theorem chunk_99 : checkRange 124500 500 = true := by decide +kernel

private theorem group_0 (k : ℕ) (hlo : 75000 ≤ k) (hhi : k < 80000) : checkOne k = true := by
  if h : k < 75500 then exact checkRange_sound 75000 500 chunk_00 k hlo h
  else if h : k < 76000 then exact checkRange_sound 75500 500 chunk_01 k (by omega) h
  else if h : k < 76500 then exact checkRange_sound 76000 500 chunk_02 k (by omega) h
  else if h : k < 77000 then exact checkRange_sound 76500 500 chunk_03 k (by omega) h
  else if h : k < 77500 then exact checkRange_sound 77000 500 chunk_04 k (by omega) h
  else if h : k < 78000 then exact checkRange_sound 77500 500 chunk_05 k (by omega) h
  else if h : k < 78500 then exact checkRange_sound 78000 500 chunk_06 k (by omega) h
  else if h : k < 79000 then exact checkRange_sound 78500 500 chunk_07 k (by omega) h
  else if h : k < 79500 then exact checkRange_sound 79000 500 chunk_08 k (by omega) h
  else exact checkRange_sound 79500 500 chunk_09 k (by omega) hhi

private theorem group_1 (k : ℕ) (hlo : 80000 ≤ k) (hhi : k < 85000) : checkOne k = true := by
  if h : k < 80500 then exact checkRange_sound 80000 500 chunk_10 k hlo h
  else if h : k < 81000 then exact checkRange_sound 80500 500 chunk_11 k (by omega) h
  else if h : k < 81500 then exact checkRange_sound 81000 500 chunk_12 k (by omega) h
  else if h : k < 82000 then exact checkRange_sound 81500 500 chunk_13 k (by omega) h
  else if h : k < 82500 then exact checkRange_sound 82000 500 chunk_14 k (by omega) h
  else if h : k < 83000 then exact checkRange_sound 82500 500 chunk_15 k (by omega) h
  else if h : k < 83500 then exact checkRange_sound 83000 500 chunk_16 k (by omega) h
  else if h : k < 84000 then exact checkRange_sound 83500 500 chunk_17 k (by omega) h
  else if h : k < 84500 then exact checkRange_sound 84000 500 chunk_18 k (by omega) h
  else exact checkRange_sound 84500 500 chunk_19 k (by omega) hhi

private theorem group_2 (k : ℕ) (hlo : 85000 ≤ k) (hhi : k < 90000) : checkOne k = true := by
  if h : k < 85500 then exact checkRange_sound 85000 500 chunk_20 k hlo h
  else if h : k < 86000 then exact checkRange_sound 85500 500 chunk_21 k (by omega) h
  else if h : k < 86500 then exact checkRange_sound 86000 500 chunk_22 k (by omega) h
  else if h : k < 87000 then exact checkRange_sound 86500 500 chunk_23 k (by omega) h
  else if h : k < 87500 then exact checkRange_sound 87000 500 chunk_24 k (by omega) h
  else if h : k < 88000 then exact checkRange_sound 87500 500 chunk_25 k (by omega) h
  else if h : k < 88500 then exact checkRange_sound 88000 500 chunk_26 k (by omega) h
  else if h : k < 89000 then exact checkRange_sound 88500 500 chunk_27 k (by omega) h
  else if h : k < 89500 then exact checkRange_sound 89000 500 chunk_28 k (by omega) h
  else exact checkRange_sound 89500 500 chunk_29 k (by omega) hhi

private theorem group_3 (k : ℕ) (hlo : 90000 ≤ k) (hhi : k < 95000) : checkOne k = true := by
  if h : k < 90500 then exact checkRange_sound 90000 500 chunk_30 k hlo h
  else if h : k < 91000 then exact checkRange_sound 90500 500 chunk_31 k (by omega) h
  else if h : k < 91500 then exact checkRange_sound 91000 500 chunk_32 k (by omega) h
  else if h : k < 92000 then exact checkRange_sound 91500 500 chunk_33 k (by omega) h
  else if h : k < 92500 then exact checkRange_sound 92000 500 chunk_34 k (by omega) h
  else if h : k < 93000 then exact checkRange_sound 92500 500 chunk_35 k (by omega) h
  else if h : k < 93500 then exact checkRange_sound 93000 500 chunk_36 k (by omega) h
  else if h : k < 94000 then exact checkRange_sound 93500 500 chunk_37 k (by omega) h
  else if h : k < 94500 then exact checkRange_sound 94000 500 chunk_38 k (by omega) h
  else exact checkRange_sound 94500 500 chunk_39 k (by omega) hhi

private theorem group_4 (k : ℕ) (hlo : 95000 ≤ k) (hhi : k < 100000) : checkOne k = true := by
  if h : k < 95500 then exact checkRange_sound 95000 500 chunk_40 k hlo h
  else if h : k < 96000 then exact checkRange_sound 95500 500 chunk_41 k (by omega) h
  else if h : k < 96500 then exact checkRange_sound 96000 500 chunk_42 k (by omega) h
  else if h : k < 97000 then exact checkRange_sound 96500 500 chunk_43 k (by omega) h
  else if h : k < 97500 then exact checkRange_sound 97000 500 chunk_44 k (by omega) h
  else if h : k < 98000 then exact checkRange_sound 97500 500 chunk_45 k (by omega) h
  else if h : k < 98500 then exact checkRange_sound 98000 500 chunk_46 k (by omega) h
  else if h : k < 99000 then exact checkRange_sound 98500 500 chunk_47 k (by omega) h
  else if h : k < 99500 then exact checkRange_sound 99000 500 chunk_48 k (by omega) h
  else exact checkRange_sound 99500 500 chunk_49 k (by omega) hhi

private theorem group_5 (k : ℕ) (hlo : 100000 ≤ k) (hhi : k < 105000) : checkOne k = true := by
  if h : k < 100500 then exact checkRange_sound 100000 500 chunk_50 k hlo h
  else if h : k < 101000 then exact checkRange_sound 100500 500 chunk_51 k (by omega) h
  else if h : k < 101500 then exact checkRange_sound 101000 500 chunk_52 k (by omega) h
  else if h : k < 102000 then exact checkRange_sound 101500 500 chunk_53 k (by omega) h
  else if h : k < 102500 then exact checkRange_sound 102000 500 chunk_54 k (by omega) h
  else if h : k < 103000 then exact checkRange_sound 102500 500 chunk_55 k (by omega) h
  else if h : k < 103500 then exact checkRange_sound 103000 500 chunk_56 k (by omega) h
  else if h : k < 104000 then exact checkRange_sound 103500 500 chunk_57 k (by omega) h
  else if h : k < 104500 then exact checkRange_sound 104000 500 chunk_58 k (by omega) h
  else exact checkRange_sound 104500 500 chunk_59 k (by omega) hhi

private theorem group_6 (k : ℕ) (hlo : 105000 ≤ k) (hhi : k < 110000) : checkOne k = true := by
  if h : k < 105500 then exact checkRange_sound 105000 500 chunk_60 k hlo h
  else if h : k < 106000 then exact checkRange_sound 105500 500 chunk_61 k (by omega) h
  else if h : k < 106500 then exact checkRange_sound 106000 500 chunk_62 k (by omega) h
  else if h : k < 107000 then exact checkRange_sound 106500 500 chunk_63 k (by omega) h
  else if h : k < 107500 then exact checkRange_sound 107000 500 chunk_64 k (by omega) h
  else if h : k < 108000 then exact checkRange_sound 107500 500 chunk_65 k (by omega) h
  else if h : k < 108500 then exact checkRange_sound 108000 500 chunk_66 k (by omega) h
  else if h : k < 109000 then exact checkRange_sound 108500 500 chunk_67 k (by omega) h
  else if h : k < 109500 then exact checkRange_sound 109000 500 chunk_68 k (by omega) h
  else exact checkRange_sound 109500 500 chunk_69 k (by omega) hhi

private theorem group_7 (k : ℕ) (hlo : 110000 ≤ k) (hhi : k < 115000) : checkOne k = true := by
  if h : k < 110500 then exact checkRange_sound 110000 500 chunk_70 k hlo h
  else if h : k < 111000 then exact checkRange_sound 110500 500 chunk_71 k (by omega) h
  else if h : k < 111500 then exact checkRange_sound 111000 500 chunk_72 k (by omega) h
  else if h : k < 112000 then exact checkRange_sound 111500 500 chunk_73 k (by omega) h
  else if h : k < 112500 then exact checkRange_sound 112000 500 chunk_74 k (by omega) h
  else if h : k < 113000 then exact checkRange_sound 112500 500 chunk_75 k (by omega) h
  else if h : k < 113500 then exact checkRange_sound 113000 500 chunk_76 k (by omega) h
  else if h : k < 114000 then exact checkRange_sound 113500 500 chunk_77 k (by omega) h
  else if h : k < 114500 then exact checkRange_sound 114000 500 chunk_78 k (by omega) h
  else exact checkRange_sound 114500 500 chunk_79 k (by omega) hhi

private theorem group_8 (k : ℕ) (hlo : 115000 ≤ k) (hhi : k < 120000) : checkOne k = true := by
  if h : k < 115500 then exact checkRange_sound 115000 500 chunk_80 k hlo h
  else if h : k < 116000 then exact checkRange_sound 115500 500 chunk_81 k (by omega) h
  else if h : k < 116500 then exact checkRange_sound 116000 500 chunk_82 k (by omega) h
  else if h : k < 117000 then exact checkRange_sound 116500 500 chunk_83 k (by omega) h
  else if h : k < 117500 then exact checkRange_sound 117000 500 chunk_84 k (by omega) h
  else if h : k < 118000 then exact checkRange_sound 117500 500 chunk_85 k (by omega) h
  else if h : k < 118500 then exact checkRange_sound 118000 500 chunk_86 k (by omega) h
  else if h : k < 119000 then exact checkRange_sound 118500 500 chunk_87 k (by omega) h
  else if h : k < 119500 then exact checkRange_sound 119000 500 chunk_88 k (by omega) h
  else exact checkRange_sound 119500 500 chunk_89 k (by omega) hhi

private theorem group_9 (k : ℕ) (hlo : 120000 ≤ k) (hhi : k < 125000) : checkOne k = true := by
  if h : k < 120500 then exact checkRange_sound 120000 500 chunk_90 k hlo h
  else if h : k < 121000 then exact checkRange_sound 120500 500 chunk_91 k (by omega) h
  else if h : k < 121500 then exact checkRange_sound 121000 500 chunk_92 k (by omega) h
  else if h : k < 122000 then exact checkRange_sound 121500 500 chunk_93 k (by omega) h
  else if h : k < 122500 then exact checkRange_sound 122000 500 chunk_94 k (by omega) h
  else if h : k < 123000 then exact checkRange_sound 122500 500 chunk_95 k (by omega) h
  else if h : k < 123500 then exact checkRange_sound 123000 500 chunk_96 k (by omega) h
  else if h : k < 124000 then exact checkRange_sound 123500 500 chunk_97 k (by omega) h
  else if h : k < 124500 then exact checkRange_sound 124000 500 chunk_98 k (by omega) h
  else exact checkRange_sound 124500 500 chunk_99 k (by omega) hhi

private theorem checkOne_all (k : ℕ) (hlo : 75000 ≤ k) (hhi : k < 125000) : checkOne k = true := by
  if h : k < 80000 then exact group_0 k hlo h
  else if h : k < 85000 then exact group_1 k (by omega) h
  else if h : k < 90000 then exact group_2 k (by omega) h
  else if h : k < 95000 then exact group_3 k (by omega) h
  else if h : k < 100000 then exact group_4 k (by omega) h
  else if h : k < 105000 then exact group_5 k (by omega) h
  else if h : k < 110000 then exact group_6 k (by omega) h
  else if h : k < 115000 then exact group_7 k (by omega) h
  else if h : k < 120000 then exact group_8 k (by omega) h
  else exact group_9 k (by omega) hhi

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

end OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hp hlo hhi hmod hw
  set k := p / 8 with hkdef
  have hpeq : p = 8 * k + 3 := by omega
  have heq_exp : (p - 1) / 2 = 4 * k + 1 := by omega
  have hdisj := checkOne_sound (checkOne_all k (by omega) (by omega)) hp (by omega) hpeq
  rcases hdisj with hp_ne | hpp_ne
  · rw [pow2Mod_eq 14 (4 * k + 1) p (by omega), ← heq_exp] at hp_ne
    have hpdvd : p ∣ 2 ^ ((p - 1) / 2) + 1 :=
      (dvd_pow_self p (by norm_num : 4 ≠ 0)).trans hw
    exact not_dvd_succ_of_mod_ne (by omega) hp_ne hpdvd
  · have hpp_gt : 1 < p * p := by nlinarith
    rw [pow2Mod_eq 14 (4 * k + 1) (p * p) hpp_gt, ← heq_exp] at hpp_ne
    have hppdvd : p * p ∣ 2 ^ ((p - 1) / 2) + 1 :=
      (show p * p ∣ p ^ 4 from ⟨p ^ 2, by ring⟩).trans hw
    exact not_dvd_succ_of_mod_ne (by nlinarith) hpp_ne hppdvd
