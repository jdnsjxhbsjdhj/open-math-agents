import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Proof of mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1:
-- no prime p in [1000000, 1600000) with p % 8 = 3 satisfies p ^ 5 ∣ 2 ^ ((p - 1) / 2) + 1.
-- Credit: @bigdegenenergy

namespace OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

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

private theorem chunk_000 : checkRange 125000 500 = true := by decide +kernel
private theorem chunk_001 : checkRange 125500 500 = true := by decide +kernel
private theorem chunk_002 : checkRange 126000 500 = true := by decide +kernel
private theorem chunk_003 : checkRange 126500 500 = true := by decide +kernel
private theorem chunk_004 : checkRange 127000 500 = true := by decide +kernel
private theorem chunk_005 : checkRange 127500 500 = true := by decide +kernel
private theorem chunk_006 : checkRange 128000 500 = true := by decide +kernel
private theorem chunk_007 : checkRange 128500 500 = true := by decide +kernel
private theorem chunk_008 : checkRange 129000 500 = true := by decide +kernel
private theorem chunk_009 : checkRange 129500 500 = true := by decide +kernel
private theorem chunk_010 : checkRange 130000 500 = true := by decide +kernel
private theorem chunk_011 : checkRange 130500 500 = true := by decide +kernel
private theorem chunk_012 : checkRange 131000 500 = true := by decide +kernel
private theorem chunk_013 : checkRange 131500 500 = true := by decide +kernel
private theorem chunk_014 : checkRange 132000 500 = true := by decide +kernel
private theorem chunk_015 : checkRange 132500 500 = true := by decide +kernel
private theorem chunk_016 : checkRange 133000 500 = true := by decide +kernel
private theorem chunk_017 : checkRange 133500 500 = true := by decide +kernel
private theorem chunk_018 : checkRange 134000 500 = true := by decide +kernel
private theorem chunk_019 : checkRange 134500 500 = true := by decide +kernel
private theorem chunk_020 : checkRange 135000 500 = true := by decide +kernel
private theorem chunk_021 : checkRange 135500 500 = true := by decide +kernel
private theorem chunk_022 : checkRange 136000 500 = true := by decide +kernel
private theorem chunk_023 : checkRange 136500 500 = true := by decide +kernel
private theorem chunk_024 : checkRange 137000 500 = true := by decide +kernel
private theorem chunk_025 : checkRange 137500 500 = true := by decide +kernel
private theorem chunk_026 : checkRange 138000 500 = true := by decide +kernel
private theorem chunk_027 : checkRange 138500 500 = true := by decide +kernel
private theorem chunk_028 : checkRange 139000 500 = true := by decide +kernel
private theorem chunk_029 : checkRange 139500 500 = true := by decide +kernel
private theorem chunk_030 : checkRange 140000 500 = true := by decide +kernel
private theorem chunk_031 : checkRange 140500 500 = true := by decide +kernel
private theorem chunk_032 : checkRange 141000 500 = true := by decide +kernel
private theorem chunk_033 : checkRange 141500 500 = true := by decide +kernel
private theorem chunk_034 : checkRange 142000 500 = true := by decide +kernel
private theorem chunk_035 : checkRange 142500 500 = true := by decide +kernel
private theorem chunk_036 : checkRange 143000 500 = true := by decide +kernel
private theorem chunk_037 : checkRange 143500 500 = true := by decide +kernel
private theorem chunk_038 : checkRange 144000 500 = true := by decide +kernel
private theorem chunk_039 : checkRange 144500 500 = true := by decide +kernel
private theorem chunk_040 : checkRange 145000 500 = true := by decide +kernel
private theorem chunk_041 : checkRange 145500 500 = true := by decide +kernel
private theorem chunk_042 : checkRange 146000 500 = true := by decide +kernel
private theorem chunk_043 : checkRange 146500 500 = true := by decide +kernel
private theorem chunk_044 : checkRange 147000 500 = true := by decide +kernel
private theorem chunk_045 : checkRange 147500 500 = true := by decide +kernel
private theorem chunk_046 : checkRange 148000 500 = true := by decide +kernel
private theorem chunk_047 : checkRange 148500 500 = true := by decide +kernel
private theorem chunk_048 : checkRange 149000 500 = true := by decide +kernel
private theorem chunk_049 : checkRange 149500 500 = true := by decide +kernel
private theorem chunk_050 : checkRange 150000 500 = true := by decide +kernel
private theorem chunk_051 : checkRange 150500 500 = true := by decide +kernel
private theorem chunk_052 : checkRange 151000 500 = true := by decide +kernel
private theorem chunk_053 : checkRange 151500 500 = true := by decide +kernel
private theorem chunk_054 : checkRange 152000 500 = true := by decide +kernel
private theorem chunk_055 : checkRange 152500 500 = true := by decide +kernel
private theorem chunk_056 : checkRange 153000 500 = true := by decide +kernel
private theorem chunk_057 : checkRange 153500 500 = true := by decide +kernel
private theorem chunk_058 : checkRange 154000 500 = true := by decide +kernel
private theorem chunk_059 : checkRange 154500 500 = true := by decide +kernel
private theorem chunk_060 : checkRange 155000 500 = true := by decide +kernel
private theorem chunk_061 : checkRange 155500 500 = true := by decide +kernel
private theorem chunk_062 : checkRange 156000 500 = true := by decide +kernel
private theorem chunk_063 : checkRange 156500 500 = true := by decide +kernel
private theorem chunk_064 : checkRange 157000 500 = true := by decide +kernel
private theorem chunk_065 : checkRange 157500 500 = true := by decide +kernel
private theorem chunk_066 : checkRange 158000 500 = true := by decide +kernel
private theorem chunk_067 : checkRange 158500 500 = true := by decide +kernel
private theorem chunk_068 : checkRange 159000 500 = true := by decide +kernel
private theorem chunk_069 : checkRange 159500 500 = true := by decide +kernel
private theorem chunk_070 : checkRange 160000 500 = true := by decide +kernel
private theorem chunk_071 : checkRange 160500 500 = true := by decide +kernel
private theorem chunk_072 : checkRange 161000 500 = true := by decide +kernel
private theorem chunk_073 : checkRange 161500 500 = true := by decide +kernel
private theorem chunk_074 : checkRange 162000 500 = true := by decide +kernel
private theorem chunk_075 : checkRange 162500 500 = true := by decide +kernel
private theorem chunk_076 : checkRange 163000 500 = true := by decide +kernel
private theorem chunk_077 : checkRange 163500 500 = true := by decide +kernel
private theorem chunk_078 : checkRange 164000 500 = true := by decide +kernel
private theorem chunk_079 : checkRange 164500 500 = true := by decide +kernel
private theorem chunk_080 : checkRange 165000 500 = true := by decide +kernel
private theorem chunk_081 : checkRange 165500 500 = true := by decide +kernel
private theorem chunk_082 : checkRange 166000 500 = true := by decide +kernel
private theorem chunk_083 : checkRange 166500 500 = true := by decide +kernel
private theorem chunk_084 : checkRange 167000 500 = true := by decide +kernel
private theorem chunk_085 : checkRange 167500 500 = true := by decide +kernel
private theorem chunk_086 : checkRange 168000 500 = true := by decide +kernel
private theorem chunk_087 : checkRange 168500 500 = true := by decide +kernel
private theorem chunk_088 : checkRange 169000 500 = true := by decide +kernel
private theorem chunk_089 : checkRange 169500 500 = true := by decide +kernel
private theorem chunk_090 : checkRange 170000 500 = true := by decide +kernel
private theorem chunk_091 : checkRange 170500 500 = true := by decide +kernel
private theorem chunk_092 : checkRange 171000 500 = true := by decide +kernel
private theorem chunk_093 : checkRange 171500 500 = true := by decide +kernel
private theorem chunk_094 : checkRange 172000 500 = true := by decide +kernel
private theorem chunk_095 : checkRange 172500 500 = true := by decide +kernel
private theorem chunk_096 : checkRange 173000 500 = true := by decide +kernel
private theorem chunk_097 : checkRange 173500 500 = true := by decide +kernel
private theorem chunk_098 : checkRange 174000 500 = true := by decide +kernel
private theorem chunk_099 : checkRange 174500 500 = true := by decide +kernel
private theorem chunk_100 : checkRange 175000 500 = true := by decide +kernel
private theorem chunk_101 : checkRange 175500 500 = true := by decide +kernel
private theorem chunk_102 : checkRange 176000 500 = true := by decide +kernel
private theorem chunk_103 : checkRange 176500 500 = true := by decide +kernel
private theorem chunk_104 : checkRange 177000 500 = true := by decide +kernel
private theorem chunk_105 : checkRange 177500 500 = true := by decide +kernel
private theorem chunk_106 : checkRange 178000 500 = true := by decide +kernel
private theorem chunk_107 : checkRange 178500 500 = true := by decide +kernel
private theorem chunk_108 : checkRange 179000 500 = true := by decide +kernel
private theorem chunk_109 : checkRange 179500 500 = true := by decide +kernel
private theorem chunk_110 : checkRange 180000 500 = true := by decide +kernel
private theorem chunk_111 : checkRange 180500 500 = true := by decide +kernel
private theorem chunk_112 : checkRange 181000 500 = true := by decide +kernel
private theorem chunk_113 : checkRange 181500 500 = true := by decide +kernel
private theorem chunk_114 : checkRange 182000 500 = true := by decide +kernel
private theorem chunk_115 : checkRange 182500 500 = true := by decide +kernel
private theorem chunk_116 : checkRange 183000 500 = true := by decide +kernel
private theorem chunk_117 : checkRange 183500 500 = true := by decide +kernel
private theorem chunk_118 : checkRange 184000 500 = true := by decide +kernel
private theorem chunk_119 : checkRange 184500 500 = true := by decide +kernel
private theorem chunk_120 : checkRange 185000 500 = true := by decide +kernel
private theorem chunk_121 : checkRange 185500 500 = true := by decide +kernel
private theorem chunk_122 : checkRange 186000 500 = true := by decide +kernel
private theorem chunk_123 : checkRange 186500 500 = true := by decide +kernel
private theorem chunk_124 : checkRange 187000 500 = true := by decide +kernel
private theorem chunk_125 : checkRange 187500 500 = true := by decide +kernel
private theorem chunk_126 : checkRange 188000 500 = true := by decide +kernel
private theorem chunk_127 : checkRange 188500 500 = true := by decide +kernel
private theorem chunk_128 : checkRange 189000 500 = true := by decide +kernel
private theorem chunk_129 : checkRange 189500 500 = true := by decide +kernel
private theorem chunk_130 : checkRange 190000 500 = true := by decide +kernel
private theorem chunk_131 : checkRange 190500 500 = true := by decide +kernel
private theorem chunk_132 : checkRange 191000 500 = true := by decide +kernel
private theorem chunk_133 : checkRange 191500 500 = true := by decide +kernel
private theorem chunk_134 : checkRange 192000 500 = true := by decide +kernel
private theorem chunk_135 : checkRange 192500 500 = true := by decide +kernel
private theorem chunk_136 : checkRange 193000 500 = true := by decide +kernel
private theorem chunk_137 : checkRange 193500 500 = true := by decide +kernel
private theorem chunk_138 : checkRange 194000 500 = true := by decide +kernel
private theorem chunk_139 : checkRange 194500 500 = true := by decide +kernel
private theorem chunk_140 : checkRange 195000 500 = true := by decide +kernel
private theorem chunk_141 : checkRange 195500 500 = true := by decide +kernel
private theorem chunk_142 : checkRange 196000 500 = true := by decide +kernel
private theorem chunk_143 : checkRange 196500 500 = true := by decide +kernel
private theorem chunk_144 : checkRange 197000 500 = true := by decide +kernel
private theorem chunk_145 : checkRange 197500 500 = true := by decide +kernel
private theorem chunk_146 : checkRange 198000 500 = true := by decide +kernel
private theorem chunk_147 : checkRange 198500 500 = true := by decide +kernel
private theorem chunk_148 : checkRange 199000 500 = true := by decide +kernel
private theorem chunk_149 : checkRange 199500 500 = true := by decide +kernel

private theorem group_00 (k : ℕ) (hlo : 125000 ≤ k) (hhi : k < 130000) : checkOne k = true := by
  if h : k < 125500 then exact checkRange_sound 125000 500 chunk_000 k hlo h
  else if h : k < 126000 then exact checkRange_sound 125500 500 chunk_001 k (by omega) h
  else if h : k < 126500 then exact checkRange_sound 126000 500 chunk_002 k (by omega) h
  else if h : k < 127000 then exact checkRange_sound 126500 500 chunk_003 k (by omega) h
  else if h : k < 127500 then exact checkRange_sound 127000 500 chunk_004 k (by omega) h
  else if h : k < 128000 then exact checkRange_sound 127500 500 chunk_005 k (by omega) h
  else if h : k < 128500 then exact checkRange_sound 128000 500 chunk_006 k (by omega) h
  else if h : k < 129000 then exact checkRange_sound 128500 500 chunk_007 k (by omega) h
  else if h : k < 129500 then exact checkRange_sound 129000 500 chunk_008 k (by omega) h
  else exact checkRange_sound 129500 500 chunk_009 k (by omega) hhi

private theorem group_01 (k : ℕ) (hlo : 130000 ≤ k) (hhi : k < 135000) : checkOne k = true := by
  if h : k < 130500 then exact checkRange_sound 130000 500 chunk_010 k hlo h
  else if h : k < 131000 then exact checkRange_sound 130500 500 chunk_011 k (by omega) h
  else if h : k < 131500 then exact checkRange_sound 131000 500 chunk_012 k (by omega) h
  else if h : k < 132000 then exact checkRange_sound 131500 500 chunk_013 k (by omega) h
  else if h : k < 132500 then exact checkRange_sound 132000 500 chunk_014 k (by omega) h
  else if h : k < 133000 then exact checkRange_sound 132500 500 chunk_015 k (by omega) h
  else if h : k < 133500 then exact checkRange_sound 133000 500 chunk_016 k (by omega) h
  else if h : k < 134000 then exact checkRange_sound 133500 500 chunk_017 k (by omega) h
  else if h : k < 134500 then exact checkRange_sound 134000 500 chunk_018 k (by omega) h
  else exact checkRange_sound 134500 500 chunk_019 k (by omega) hhi

private theorem group_02 (k : ℕ) (hlo : 135000 ≤ k) (hhi : k < 140000) : checkOne k = true := by
  if h : k < 135500 then exact checkRange_sound 135000 500 chunk_020 k hlo h
  else if h : k < 136000 then exact checkRange_sound 135500 500 chunk_021 k (by omega) h
  else if h : k < 136500 then exact checkRange_sound 136000 500 chunk_022 k (by omega) h
  else if h : k < 137000 then exact checkRange_sound 136500 500 chunk_023 k (by omega) h
  else if h : k < 137500 then exact checkRange_sound 137000 500 chunk_024 k (by omega) h
  else if h : k < 138000 then exact checkRange_sound 137500 500 chunk_025 k (by omega) h
  else if h : k < 138500 then exact checkRange_sound 138000 500 chunk_026 k (by omega) h
  else if h : k < 139000 then exact checkRange_sound 138500 500 chunk_027 k (by omega) h
  else if h : k < 139500 then exact checkRange_sound 139000 500 chunk_028 k (by omega) h
  else exact checkRange_sound 139500 500 chunk_029 k (by omega) hhi

private theorem group_03 (k : ℕ) (hlo : 140000 ≤ k) (hhi : k < 145000) : checkOne k = true := by
  if h : k < 140500 then exact checkRange_sound 140000 500 chunk_030 k hlo h
  else if h : k < 141000 then exact checkRange_sound 140500 500 chunk_031 k (by omega) h
  else if h : k < 141500 then exact checkRange_sound 141000 500 chunk_032 k (by omega) h
  else if h : k < 142000 then exact checkRange_sound 141500 500 chunk_033 k (by omega) h
  else if h : k < 142500 then exact checkRange_sound 142000 500 chunk_034 k (by omega) h
  else if h : k < 143000 then exact checkRange_sound 142500 500 chunk_035 k (by omega) h
  else if h : k < 143500 then exact checkRange_sound 143000 500 chunk_036 k (by omega) h
  else if h : k < 144000 then exact checkRange_sound 143500 500 chunk_037 k (by omega) h
  else if h : k < 144500 then exact checkRange_sound 144000 500 chunk_038 k (by omega) h
  else exact checkRange_sound 144500 500 chunk_039 k (by omega) hhi

private theorem group_04 (k : ℕ) (hlo : 145000 ≤ k) (hhi : k < 150000) : checkOne k = true := by
  if h : k < 145500 then exact checkRange_sound 145000 500 chunk_040 k hlo h
  else if h : k < 146000 then exact checkRange_sound 145500 500 chunk_041 k (by omega) h
  else if h : k < 146500 then exact checkRange_sound 146000 500 chunk_042 k (by omega) h
  else if h : k < 147000 then exact checkRange_sound 146500 500 chunk_043 k (by omega) h
  else if h : k < 147500 then exact checkRange_sound 147000 500 chunk_044 k (by omega) h
  else if h : k < 148000 then exact checkRange_sound 147500 500 chunk_045 k (by omega) h
  else if h : k < 148500 then exact checkRange_sound 148000 500 chunk_046 k (by omega) h
  else if h : k < 149000 then exact checkRange_sound 148500 500 chunk_047 k (by omega) h
  else if h : k < 149500 then exact checkRange_sound 149000 500 chunk_048 k (by omega) h
  else exact checkRange_sound 149500 500 chunk_049 k (by omega) hhi

private theorem group_05 (k : ℕ) (hlo : 150000 ≤ k) (hhi : k < 155000) : checkOne k = true := by
  if h : k < 150500 then exact checkRange_sound 150000 500 chunk_050 k hlo h
  else if h : k < 151000 then exact checkRange_sound 150500 500 chunk_051 k (by omega) h
  else if h : k < 151500 then exact checkRange_sound 151000 500 chunk_052 k (by omega) h
  else if h : k < 152000 then exact checkRange_sound 151500 500 chunk_053 k (by omega) h
  else if h : k < 152500 then exact checkRange_sound 152000 500 chunk_054 k (by omega) h
  else if h : k < 153000 then exact checkRange_sound 152500 500 chunk_055 k (by omega) h
  else if h : k < 153500 then exact checkRange_sound 153000 500 chunk_056 k (by omega) h
  else if h : k < 154000 then exact checkRange_sound 153500 500 chunk_057 k (by omega) h
  else if h : k < 154500 then exact checkRange_sound 154000 500 chunk_058 k (by omega) h
  else exact checkRange_sound 154500 500 chunk_059 k (by omega) hhi

private theorem group_06 (k : ℕ) (hlo : 155000 ≤ k) (hhi : k < 160000) : checkOne k = true := by
  if h : k < 155500 then exact checkRange_sound 155000 500 chunk_060 k hlo h
  else if h : k < 156000 then exact checkRange_sound 155500 500 chunk_061 k (by omega) h
  else if h : k < 156500 then exact checkRange_sound 156000 500 chunk_062 k (by omega) h
  else if h : k < 157000 then exact checkRange_sound 156500 500 chunk_063 k (by omega) h
  else if h : k < 157500 then exact checkRange_sound 157000 500 chunk_064 k (by omega) h
  else if h : k < 158000 then exact checkRange_sound 157500 500 chunk_065 k (by omega) h
  else if h : k < 158500 then exact checkRange_sound 158000 500 chunk_066 k (by omega) h
  else if h : k < 159000 then exact checkRange_sound 158500 500 chunk_067 k (by omega) h
  else if h : k < 159500 then exact checkRange_sound 159000 500 chunk_068 k (by omega) h
  else exact checkRange_sound 159500 500 chunk_069 k (by omega) hhi

private theorem group_07 (k : ℕ) (hlo : 160000 ≤ k) (hhi : k < 165000) : checkOne k = true := by
  if h : k < 160500 then exact checkRange_sound 160000 500 chunk_070 k hlo h
  else if h : k < 161000 then exact checkRange_sound 160500 500 chunk_071 k (by omega) h
  else if h : k < 161500 then exact checkRange_sound 161000 500 chunk_072 k (by omega) h
  else if h : k < 162000 then exact checkRange_sound 161500 500 chunk_073 k (by omega) h
  else if h : k < 162500 then exact checkRange_sound 162000 500 chunk_074 k (by omega) h
  else if h : k < 163000 then exact checkRange_sound 162500 500 chunk_075 k (by omega) h
  else if h : k < 163500 then exact checkRange_sound 163000 500 chunk_076 k (by omega) h
  else if h : k < 164000 then exact checkRange_sound 163500 500 chunk_077 k (by omega) h
  else if h : k < 164500 then exact checkRange_sound 164000 500 chunk_078 k (by omega) h
  else exact checkRange_sound 164500 500 chunk_079 k (by omega) hhi

private theorem group_08 (k : ℕ) (hlo : 165000 ≤ k) (hhi : k < 170000) : checkOne k = true := by
  if h : k < 165500 then exact checkRange_sound 165000 500 chunk_080 k hlo h
  else if h : k < 166000 then exact checkRange_sound 165500 500 chunk_081 k (by omega) h
  else if h : k < 166500 then exact checkRange_sound 166000 500 chunk_082 k (by omega) h
  else if h : k < 167000 then exact checkRange_sound 166500 500 chunk_083 k (by omega) h
  else if h : k < 167500 then exact checkRange_sound 167000 500 chunk_084 k (by omega) h
  else if h : k < 168000 then exact checkRange_sound 167500 500 chunk_085 k (by omega) h
  else if h : k < 168500 then exact checkRange_sound 168000 500 chunk_086 k (by omega) h
  else if h : k < 169000 then exact checkRange_sound 168500 500 chunk_087 k (by omega) h
  else if h : k < 169500 then exact checkRange_sound 169000 500 chunk_088 k (by omega) h
  else exact checkRange_sound 169500 500 chunk_089 k (by omega) hhi

private theorem group_09 (k : ℕ) (hlo : 170000 ≤ k) (hhi : k < 175000) : checkOne k = true := by
  if h : k < 170500 then exact checkRange_sound 170000 500 chunk_090 k hlo h
  else if h : k < 171000 then exact checkRange_sound 170500 500 chunk_091 k (by omega) h
  else if h : k < 171500 then exact checkRange_sound 171000 500 chunk_092 k (by omega) h
  else if h : k < 172000 then exact checkRange_sound 171500 500 chunk_093 k (by omega) h
  else if h : k < 172500 then exact checkRange_sound 172000 500 chunk_094 k (by omega) h
  else if h : k < 173000 then exact checkRange_sound 172500 500 chunk_095 k (by omega) h
  else if h : k < 173500 then exact checkRange_sound 173000 500 chunk_096 k (by omega) h
  else if h : k < 174000 then exact checkRange_sound 173500 500 chunk_097 k (by omega) h
  else if h : k < 174500 then exact checkRange_sound 174000 500 chunk_098 k (by omega) h
  else exact checkRange_sound 174500 500 chunk_099 k (by omega) hhi

private theorem group_10 (k : ℕ) (hlo : 175000 ≤ k) (hhi : k < 180000) : checkOne k = true := by
  if h : k < 175500 then exact checkRange_sound 175000 500 chunk_100 k hlo h
  else if h : k < 176000 then exact checkRange_sound 175500 500 chunk_101 k (by omega) h
  else if h : k < 176500 then exact checkRange_sound 176000 500 chunk_102 k (by omega) h
  else if h : k < 177000 then exact checkRange_sound 176500 500 chunk_103 k (by omega) h
  else if h : k < 177500 then exact checkRange_sound 177000 500 chunk_104 k (by omega) h
  else if h : k < 178000 then exact checkRange_sound 177500 500 chunk_105 k (by omega) h
  else if h : k < 178500 then exact checkRange_sound 178000 500 chunk_106 k (by omega) h
  else if h : k < 179000 then exact checkRange_sound 178500 500 chunk_107 k (by omega) h
  else if h : k < 179500 then exact checkRange_sound 179000 500 chunk_108 k (by omega) h
  else exact checkRange_sound 179500 500 chunk_109 k (by omega) hhi

private theorem group_11 (k : ℕ) (hlo : 180000 ≤ k) (hhi : k < 185000) : checkOne k = true := by
  if h : k < 180500 then exact checkRange_sound 180000 500 chunk_110 k hlo h
  else if h : k < 181000 then exact checkRange_sound 180500 500 chunk_111 k (by omega) h
  else if h : k < 181500 then exact checkRange_sound 181000 500 chunk_112 k (by omega) h
  else if h : k < 182000 then exact checkRange_sound 181500 500 chunk_113 k (by omega) h
  else if h : k < 182500 then exact checkRange_sound 182000 500 chunk_114 k (by omega) h
  else if h : k < 183000 then exact checkRange_sound 182500 500 chunk_115 k (by omega) h
  else if h : k < 183500 then exact checkRange_sound 183000 500 chunk_116 k (by omega) h
  else if h : k < 184000 then exact checkRange_sound 183500 500 chunk_117 k (by omega) h
  else if h : k < 184500 then exact checkRange_sound 184000 500 chunk_118 k (by omega) h
  else exact checkRange_sound 184500 500 chunk_119 k (by omega) hhi

private theorem group_12 (k : ℕ) (hlo : 185000 ≤ k) (hhi : k < 190000) : checkOne k = true := by
  if h : k < 185500 then exact checkRange_sound 185000 500 chunk_120 k hlo h
  else if h : k < 186000 then exact checkRange_sound 185500 500 chunk_121 k (by omega) h
  else if h : k < 186500 then exact checkRange_sound 186000 500 chunk_122 k (by omega) h
  else if h : k < 187000 then exact checkRange_sound 186500 500 chunk_123 k (by omega) h
  else if h : k < 187500 then exact checkRange_sound 187000 500 chunk_124 k (by omega) h
  else if h : k < 188000 then exact checkRange_sound 187500 500 chunk_125 k (by omega) h
  else if h : k < 188500 then exact checkRange_sound 188000 500 chunk_126 k (by omega) h
  else if h : k < 189000 then exact checkRange_sound 188500 500 chunk_127 k (by omega) h
  else if h : k < 189500 then exact checkRange_sound 189000 500 chunk_128 k (by omega) h
  else exact checkRange_sound 189500 500 chunk_129 k (by omega) hhi

private theorem group_13 (k : ℕ) (hlo : 190000 ≤ k) (hhi : k < 195000) : checkOne k = true := by
  if h : k < 190500 then exact checkRange_sound 190000 500 chunk_130 k hlo h
  else if h : k < 191000 then exact checkRange_sound 190500 500 chunk_131 k (by omega) h
  else if h : k < 191500 then exact checkRange_sound 191000 500 chunk_132 k (by omega) h
  else if h : k < 192000 then exact checkRange_sound 191500 500 chunk_133 k (by omega) h
  else if h : k < 192500 then exact checkRange_sound 192000 500 chunk_134 k (by omega) h
  else if h : k < 193000 then exact checkRange_sound 192500 500 chunk_135 k (by omega) h
  else if h : k < 193500 then exact checkRange_sound 193000 500 chunk_136 k (by omega) h
  else if h : k < 194000 then exact checkRange_sound 193500 500 chunk_137 k (by omega) h
  else if h : k < 194500 then exact checkRange_sound 194000 500 chunk_138 k (by omega) h
  else exact checkRange_sound 194500 500 chunk_139 k (by omega) hhi

private theorem group_14 (k : ℕ) (hlo : 195000 ≤ k) (hhi : k < 200000) : checkOne k = true := by
  if h : k < 195500 then exact checkRange_sound 195000 500 chunk_140 k hlo h
  else if h : k < 196000 then exact checkRange_sound 195500 500 chunk_141 k (by omega) h
  else if h : k < 196500 then exact checkRange_sound 196000 500 chunk_142 k (by omega) h
  else if h : k < 197000 then exact checkRange_sound 196500 500 chunk_143 k (by omega) h
  else if h : k < 197500 then exact checkRange_sound 197000 500 chunk_144 k (by omega) h
  else if h : k < 198000 then exact checkRange_sound 197500 500 chunk_145 k (by omega) h
  else if h : k < 198500 then exact checkRange_sound 198000 500 chunk_146 k (by omega) h
  else if h : k < 199000 then exact checkRange_sound 198500 500 chunk_147 k (by omega) h
  else if h : k < 199500 then exact checkRange_sound 199000 500 chunk_148 k (by omega) h
  else exact checkRange_sound 199500 500 chunk_149 k (by omega) hhi

private theorem checkOne_all (k : ℕ) (hlo : 125000 ≤ k) (hhi : k < 200000) : checkOne k = true := by
  if h : k < 130000 then exact group_00 k hlo h
  else if h : k < 135000 then exact group_01 k (by omega) h
  else if h : k < 140000 then exact group_02 k (by omega) h
  else if h : k < 145000 then exact group_03 k (by omega) h
  else if h : k < 150000 then exact group_04 k (by omega) h
  else if h : k < 155000 then exact group_05 k (by omega) h
  else if h : k < 160000 then exact group_06 k (by omega) h
  else if h : k < 165000 then exact group_07 k (by omega) h
  else if h : k < 170000 then exact group_08 k (by omega) h
  else if h : k < 175000 then exact group_09 k (by omega) h
  else if h : k < 180000 then exact group_10 k (by omega) h
  else if h : k < 185000 then exact group_11 k (by omega) h
  else if h : k < 190000 then exact group_12 k (by omega) h
  else if h : k < 195000 then exact group_13 k (by omega) h
  else exact group_14 k (by omega) hhi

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

end OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hp hlo hhi hmod hw
  set k := p / 8 with hkdef
  have hpeq : p = 8 * k + 3 := by omega
  have heq_exp : (p - 1) / 2 = 4 * k + 1 := by omega
  have hdisj := checkOne_sound (checkOne_all k (by omega) (by omega)) hp (by omega) hpeq
  rcases hdisj with hp_ne | hpp_ne
  · rw [pow2Mod_eq 14 (4 * k + 1) p (by omega), ← heq_exp] at hp_ne
    have hpdvd : p ∣ 2 ^ ((p - 1) / 2) + 1 :=
      (dvd_pow_self p (by norm_num : 5 ≠ 0)).trans hw
    exact not_dvd_succ_of_mod_ne (by omega) hp_ne hpdvd
  · have hpp_gt : 1 < p * p := by nlinarith
    rw [pow2Mod_eq 14 (4 * k + 1) (p * p) hpp_gt, ← heq_exp] at hpp_ne
    have hppdvd : p * p ∣ 2 ^ ((p - 1) / 2) + 1 :=
      (show p * p ∣ p ^ 5 from ⟨p ^ 3, by ring⟩).trans hw
    exact not_dvd_succ_of_mod_ne (by nlinarith) hpp_ne hppdvd
