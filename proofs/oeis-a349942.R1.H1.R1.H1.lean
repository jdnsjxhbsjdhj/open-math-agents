import OMAReductions.R_oeis_a349942_R1_H1_R1
import Mathlib

open OMA.S_oeis_a349942

private theorem bounded349 (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply ( (Set.finite_Iic (25*n)).prod
    ((Set.finite_Iic (25*n)).prod ((Set.finite_Iic (25*n)).prod
      (Set.finite_Iic (25*n))))).subset
  rintro ⟨a,b,c,d⟩ h
  change 25 ∣ c^4+d^2 ∧ a^4+b^2+(c^4+d^2)/25=n at h
  have he := Nat.div_mul_cancel h.1
  have ha := Nat.le_self_pow (by decide : 4 ≠ 0) a
  have hb := Nat.le_self_pow (by decide : 2 ≠ 0) b
  have hc := Nat.le_self_pow (by decide : 4 ≠ 0) c
  have hd := Nat.le_self_pow (by decide : 2 ≠ 0) d
  change a ≤ 25*n ∧ b ≤ 25*n ∧ c ≤ 25*n ∧ d ≤ 25*n
  omega

private theorem mk349 (n a b c d : ℕ) (hp : P n a b c d) :
    0 < OMA.S_oeis_a349942.a n := by
  unfold OMA.S_oeis_a349942.a
  apply (Set.ncard_pos (bounded349 n)).2
  exact ⟨(a,b,c,d), hp⟩

private theorem block0 (n : ℕ) (hl : 0 ≤ n) (hu : n ≤ 14) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 0 0 0 0 0 (by unfold P; decide)
  · exact mk349 1 0 1 0 0 (by unfold P; decide)
  · exact mk349 2 0 1 0 5 (by unfold P; decide)
  · exact mk349 3 0 1 1 7 (by unfold P; decide)
  · exact mk349 4 0 2 0 0 (by unfold P; decide)
  · exact mk349 5 0 2 0 5 (by unfold P; decide)
  · exact mk349 6 0 2 1 7 (by unfold P; decide)
  · exact mk349 7 1 2 1 7 (by unfold P; decide)
  · exact mk349 8 0 2 0 10 (by unfold P; decide)
  · exact mk349 9 0 3 0 0 (by unfold P; decide)
  · exact mk349 10 0 3 0 5 (by unfold P; decide)
  · exact mk349 11 0 3 1 7 (by unfold P; decide)
  · exact mk349 12 1 3 1 7 (by unfold P; decide)
  · exact mk349 13 0 3 0 10 (by unfold P; decide)
  · exact mk349 14 0 1 1 18 (by unfold P; decide)

private theorem block15 (n : ℕ) (hl : 15 ≤ n) (hu : n ≤ 29) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 15 1 1 1 18 (by unfold P; decide)
  · exact mk349 16 0 4 0 0 (by unfold P; decide)
  · exact mk349 17 0 4 0 5 (by unfold P; decide)
  · exact mk349 18 0 3 0 15 (by unfold P; decide)
  · exact mk349 19 0 3 3 13 (by unfold P; decide)
  · exact mk349 20 0 4 0 10 (by unfold P; decide)
  · exact mk349 21 0 1 2 22 (by unfold P; decide)
  · exact mk349 22 0 3 1 18 (by unfold P; decide)
  · exact mk349 23 1 3 1 18 (by unfold P; decide)
  · exact mk349 24 0 2 2 22 (by unfold P; decide)
  · exact mk349 25 0 5 0 0 (by unfold P; decide)
  · exact mk349 26 0 5 0 5 (by unfold P; decide)
  · exact mk349 27 0 5 1 7 (by unfold P; decide)
  · exact mk349 28 1 5 1 7 (by unfold P; decide)
  · exact mk349 29 0 5 0 10 (by unfold P; decide)

private theorem block30 (n : ℕ) (hl : 30 ≤ n) (hu : n ≤ 44) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 30 0 2 5 5 (by unfold P; decide)
  · exact mk349 31 1 2 5 5 (by unfold P; decide)
  · exact mk349 32 0 4 0 20 (by unfold P; decide)
  · exact mk349 33 0 1 2 28 (by unfold P; decide)
  · exact mk349 34 0 5 0 15 (by unfold P; decide)
  · exact mk349 35 0 5 3 13 (by unfold P; decide)
  · exact mk349 36 0 6 0 0 (by unfold P; decide)
  · exact mk349 37 0 6 0 5 (by unfold P; decide)
  · exact mk349 38 0 6 1 7 (by unfold P; decide)
  · exact mk349 39 1 6 1 7 (by unfold P; decide)
  · exact mk349 40 0 6 0 10 (by unfold P; decide)
  · exact mk349 41 0 5 0 20 (by unfold P; decide)
  · exact mk349 42 0 1 1 32 (by unfold P; decide)
  · exact mk349 43 0 3 5 15 (by unfold P; decide)
  · exact mk349 44 1 3 5 15 (by unfold P; decide)

private theorem block45 (n : ℕ) (hl : 45 ≤ n) (hu : n ≤ 59) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 45 0 6 0 15 (by unfold P; decide)
  · exact mk349 46 0 6 3 13 (by unfold P; decide)
  · exact mk349 47 1 6 3 13 (by unfold P; decide)
  · exact mk349 48 0 4 2 28 (by unfold P; decide)
  · exact mk349 49 0 7 0 0 (by unfold P; decide)
  · exact mk349 50 0 7 0 5 (by unfold P; decide)
  · exact mk349 51 0 7 1 7 (by unfold P; decide)
  · exact mk349 52 0 6 0 20 (by unfold P; decide)
  · exact mk349 53 0 7 0 10 (by unfold P; decide)
  · exact mk349 54 0 5 5 10 (by unfold P; decide)
  · exact mk349 55 1 5 5 10 (by unfold P; decide)
  · exact mk349 56 0 6 2 22 (by unfold P; decide)
  · exact mk349 57 0 4 1 32 (by unfold P; decide)
  · exact mk349 58 0 7 0 15 (by unfold P; decide)
  · exact mk349 59 0 7 3 13 (by unfold P; decide)

private theorem block60 (n : ℕ) (hl : 60 ≤ n) (hu : n ≤ 74) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 60 1 7 3 13 (by unfold P; decide)
  · exact mk349 61 0 6 0 25 (by unfold P; decide)
  · exact mk349 62 0 7 1 18 (by unfold P; decide)
  · exact mk349 63 1 7 1 18 (by unfold P; decide)
  · exact mk349 64 0 8 0 0 (by unfold P; decide)
  · exact mk349 65 0 8 0 5 (by unfold P; decide)
  · exact mk349 66 0 8 1 7 (by unfold P; decide)
  · exact mk349 67 0 3 3 37 (by unfold P; decide)
  · exact mk349 68 0 8 0 10 (by unfold P; decide)
  · exact mk349 69 0 7 2 22 (by unfold P; decide)
  · exact mk349 70 0 3 3 38 (by unfold P; decide)
  · exact mk349 71 1 3 3 38 (by unfold P; decide)
  · exact mk349 72 0 6 0 30 (by unfold P; decide)
  · exact mk349 73 0 8 0 15 (by unfold P; decide)
  · exact mk349 74 0 7 0 25 (by unfold P; decide)

private theorem block75 (n : ℕ) (hl : 75 ≤ n) (hu : n ≤ 89) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 75 0 1 1 43 (by unfold P; decide)
  · exact mk349 76 1 1 1 43 (by unfold P; decide)
  · exact mk349 77 0 8 1 18 (by unfold P; decide)
  · exact mk349 78 0 2 1 43 (by unfold P; decide)
  · exact mk349 79 1 2 1 43 (by unfold P; decide)
  · exact mk349 80 0 8 0 20 (by unfold P; decide)
  · exact mk349 81 0 9 0 0 (by unfold P; decide)
  · exact mk349 82 0 9 0 5 (by unfold P; decide)
  · exact mk349 83 0 9 1 7 (by unfold P; decide)
  · exact mk349 84 0 8 2 22 (by unfold P; decide)
  · exact mk349 85 0 9 0 10 (by unfold P; decide)
  · exact mk349 86 0 5 3 38 (by unfold P; decide)
  · exact mk349 87 1 5 3 38 (by unfold P; decide)
  · exact mk349 88 0 6 6 2 (by unfold P; decide)
  · exact mk349 89 0 8 0 25 (by unfold P; decide)

private theorem block90 (n : ℕ) (hl : 90 ≤ n) (hu : n ≤ 104) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 90 0 9 0 15 (by unfold P; decide)
  · exact mk349 91 0 9 3 13 (by unfold P; decide)
  · exact mk349 92 1 9 3 13 (by unfold P; decide)
  · exact mk349 93 0 2 2 47 (by unfold P; decide)
  · exact mk349 94 0 9 1 18 (by unfold P; decide)
  · exact mk349 95 1 9 1 18 (by unfold P; decide)
  · exact mk349 96 0 8 2 28 (by unfold P; decide)
  · exact mk349 97 0 9 0 20 (by unfold P; decide)
  · exact mk349 98 0 7 0 35 (by unfold P; decide)
  · exact mk349 99 0 5 1 43 (by unfold P; decide)
  · exact mk349 100 0 10 0 0 (by unfold P; decide)
  · exact mk349 101 0 10 0 5 (by unfold P; decide)
  · exact mk349 102 0 10 1 7 (by unfold P; decide)
  · exact mk349 103 1 10 1 7 (by unfold P; decide)
  · exact mk349 104 0 10 0 10 (by unfold P; decide)

private theorem block105 (n : ℕ) (hl : 105 ≤ n) (hu : n ≤ 119) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 105 0 8 1 32 (by unfold P; decide)
  · exact mk349 106 0 9 0 25 (by unfold P; decide)
  · exact mk349 107 0 7 3 37 (by unfold P; decide)
  · exact mk349 108 1 7 3 37 (by unfold P; decide)
  · exact mk349 109 0 10 0 15 (by unfold P; decide)
  · exact mk349 110 0 6 1 43 (by unfold P; decide)
  · exact mk349 111 1 6 1 43 (by unfold P; decide)
  · exact mk349 112 2 8 2 28 (by unfold P; decide)
  · exact mk349 113 0 8 0 35 (by unfold P; decide)
  · exact mk349 114 0 5 2 47 (by unfold P; decide)
  · exact mk349 115 0 9 5 15 (by unfold P; decide)
  · exact mk349 116 0 10 0 20 (by unfold P; decide)
  · exact mk349 117 0 9 0 30 (by unfold P; decide)
  · exact mk349 118 0 3 7 18 (by unfold P; decide)
  · exact mk349 119 1 3 7 18 (by unfold P; decide)

private theorem block120 (n : ℕ) (hl : 120 ≤ n) (hu : n ≤ 134) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 120 0 10 2 22 (by unfold P; decide)
  · exact mk349 121 0 11 0 0 (by unfold P; decide)
  · exact mk349 122 0 11 0 5 (by unfold P; decide)
  · exact mk349 123 0 11 1 7 (by unfold P; decide)
  · exact mk349 124 1 11 1 7 (by unfold P; decide)
  · exact mk349 125 0 11 0 10 (by unfold P; decide)
  · exact mk349 126 0 10 5 5 (by unfold P; decide)
  · exact mk349 127 1 10 5 5 (by unfold P; decide)
  · exact mk349 128 0 8 0 40 (by unfold P; decide)
  · exact mk349 129 0 4 2 53 (by unfold P; decide)
  · exact mk349 130 0 11 0 15 (by unfold P; decide)
  · exact mk349 131 0 1 1 57 (by unfold P; decide)
  · exact mk349 132 0 10 2 28 (by unfold P; decide)
  · exact mk349 133 0 9 6 2 (by unfold P; decide)
  · exact mk349 134 0 11 1 18 (by unfold P; decide)

private theorem block135 (n : ℕ) (hl : 135 ≤ n) (hu : n ≤ 149) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 135 1 11 1 18 (by unfold P; decide)
  · exact mk349 136 0 10 0 30 (by unfold P; decide)
  · exact mk349 137 0 11 0 20 (by unfold P; decide)
  · exact mk349 138 0 8 1 43 (by unfold P; decide)
  · exact mk349 139 0 3 1 57 (by unfold P; decide)
  · exact mk349 140 1 3 1 57 (by unfold P; decide)
  · exact mk349 141 0 10 1 32 (by unfold P; decide)
  · exact mk349 142 0 9 3 38 (by unfold P; decide)
  · exact mk349 143 1 9 3 38 (by unfold P; decide)
  · exact mk349 144 0 12 0 0 (by unfold P; decide)
  · exact mk349 145 0 12 0 5 (by unfold P; decide)
  · exact mk349 146 0 11 0 25 (by unfold P; decide)
  · exact mk349 147 0 11 5 5 (by unfold P; decide)
  · exact mk349 148 0 12 0 10 (by unfold P; decide)
  · exact mk349 149 0 10 0 35 (by unfold P; decide)

private theorem block150 (n : ℕ) (hl : 150 ≤ n) (hu : n ≤ 164) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 150 0 11 5 10 (by unfold P; decide)
  · exact mk349 151 1 11 5 10 (by unfold P; decide)
  · exact mk349 152 0 10 6 2 (by unfold P; decide)
  · exact mk349 153 0 12 0 15 (by unfold P; decide)
  · exact mk349 154 0 12 3 13 (by unfold P; decide)
  · exact mk349 155 0 9 1 43 (by unfold P; decide)
  · exact mk349 156 1 9 1 43 (by unfold P; decide)
  · exact mk349 157 0 11 0 30 (by unfold P; decide)
  · exact mk349 158 0 10 3 37 (by unfold P; decide)
  · exact mk349 159 1 10 3 37 (by unfold P; decide)
  · exact mk349 160 0 12 0 20 (by unfold P; decide)
  · exact mk349 161 0 10 3 38 (by unfold P; decide)
  · exact mk349 162 0 9 0 45 (by unfold P; decide)
  · exact mk349 163 0 1 3 63 (by unfold P; decide)
  · exact mk349 164 0 10 0 40 (by unfold P; decide)

private theorem block165 (n : ℕ) (hl : 165 ≤ n) (hu : n ≤ 179) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 165 0 10 4 37 (by unfold P; decide)
  · exact mk349 166 0 6 1 57 (by unfold P; decide)
  · exact mk349 167 1 6 1 57 (by unfold P; decide)
  · exact mk349 168 0 10 4 38 (by unfold P; decide)
  · exact mk349 169 0 13 0 0 (by unfold P; decide)
  · exact mk349 170 0 13 0 5 (by unfold P; decide)
  · exact mk349 171 0 13 1 7 (by unfold P; decide)
  · exact mk349 172 1 13 1 7 (by unfold P; decide)
  · exact mk349 173 0 13 0 10 (by unfold P; decide)
  · exact mk349 174 0 10 1 43 (by unfold P; decide)
  · exact mk349 175 1 10 1 43 (by unfold P; decide)
  · exact mk349 176 0 12 2 28 (by unfold P; decide)
  · exact mk349 177 0 8 2 53 (by unfold P; decide)
  · exact mk349 178 0 13 0 15 (by unfold P; decide)
  · exact mk349 179 0 7 1 57 (by unfold P; decide)

private theorem block180 (n : ℕ) (hl : 180 ≤ n) (hu : n ≤ 194) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 180 0 12 0 30 (by unfold P; decide)
  · exact mk349 181 0 10 0 45 (by unfold P; decide)
  · exact mk349 182 0 13 1 18 (by unfold P; decide)
  · exact mk349 183 1 13 1 18 (by unfold P; decide)
  · exact mk349 184 2 10 4 38 (by unfold P; decide)
  · exact mk349 185 0 13 0 20 (by unfold P; decide)
  · exact mk349 186 0 1 1 68 (by unfold P; decide)
  · exact mk349 187 0 5 3 63 (by unfold P; decide)
  · exact mk349 188 1 5 3 63 (by unfold P; decide)
  · exact mk349 189 0 2 1 68 (by unfold P; decide)
  · exact mk349 190 0 9 7 18 (by unfold P; decide)
  · exact mk349 191 1 9 7 18 (by unfold P; decide)
  · exact mk349 192 2 12 2 28 (by unfold P; decide)
  · exact mk349 193 0 12 0 35 (by unfold P; decide)
  · exact mk349 194 0 13 0 25 (by unfold P; decide)

private theorem block195 (n : ℕ) (hl : 195 ≤ n) (hu : n ≤ 209) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 195 0 11 1 43 (by unfold P; decide)
  · exact mk349 196 0 14 0 0 (by unfold P; decide)
  · exact mk349 197 0 14 0 5 (by unfold P; decide)
  · exact mk349 198 0 14 1 7 (by unfold P; decide)
  · exact mk349 199 1 14 1 7 (by unfold P; decide)
  · exact mk349 200 0 14 0 10 (by unfold P; decide)
  · exact mk349 201 0 4 1 68 (by unfold P; decide)
  · exact mk349 202 0 11 0 45 (by unfold P; decide)
  · exact mk349 203 0 13 5 15 (by unfold P; decide)
  · exact mk349 204 1 13 5 15 (by unfold P; decide)
  · exact mk349 205 0 14 0 15 (by unfold P; decide)
  · exact mk349 206 0 14 3 13 (by unfold P; decide)
  · exact mk349 207 1 14 3 13 (by unfold P; decide)
  · exact mk349 208 0 12 0 40 (by unfold P; decide)
  · exact mk349 209 0 14 1 18 (by unfold P; decide)

private theorem block210 (n : ℕ) (hl : 210 ≤ n) (hu : n ≤ 224) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 210 0 13 1 32 (by unfold P; decide)
  · exact mk349 211 0 9 1 57 (by unfold P; decide)
  · exact mk349 212 0 14 0 20 (by unfold P; decide)
  · exact mk349 213 0 10 2 53 (by unfold P; decide)
  · exact mk349 214 1 10 2 53 (by unfold P; decide)
  · exact mk349 215 3 11 1 18 (by unfold P; decide)
  · exact mk349 216 0 14 2 22 (by unfold P; decide)
  · exact mk349 217 0 3 2 72 (by unfold P; decide)
  · exact mk349 218 0 13 0 35 (by unfold P; decide)
  · exact mk349 219 0 13 5 25 (by unfold P; decide)
  · exact mk349 220 1 13 5 25 (by unfold P; decide)
  · exact mk349 221 0 14 0 25 (by unfold P; decide)
  · exact mk349 222 0 14 5 5 (by unfold P; decide)
  · exact mk349 223 1 14 5 5 (by unfold P; decide)
  · exact mk349 224 0 4 2 72 (by unfold P; decide)

private theorem block225 (n : ℕ) (hl : 225 ≤ n) (hu : n ≤ 239) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 225 0 15 0 0 (by unfold P; decide)
  · exact mk349 226 0 15 0 5 (by unfold P; decide)
  · exact mk349 227 0 15 1 7 (by unfold P; decide)
  · exact mk349 228 0 14 2 28 (by unfold P; decide)
  · exact mk349 229 0 15 0 10 (by unfold P; decide)
  · exact mk349 230 0 10 1 57 (by unfold P; decide)
  · exact mk349 231 1 10 1 57 (by unfold P; decide)
  · exact mk349 232 0 14 0 30 (by unfold P; decide)
  · exact mk349 233 0 13 0 40 (by unfold P; decide)
  · exact mk349 234 0 15 0 15 (by unfold P; decide)
  · exact mk349 235 0 15 3 13 (by unfold P; decide)
  · exact mk349 236 1 15 3 13 (by unfold P; decide)
  · exact mk349 237 0 14 1 32 (by unfold P; decide)
  · exact mk349 238 0 15 1 18 (by unfold P; decide)
  · exact mk349 239 1 15 1 18 (by unfold P; decide)

private theorem block240 (n : ℕ) (hl : 240 ≤ n) (hu : n ≤ 254) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 240 2 4 2 72 (by unfold P; decide)
  · exact mk349 241 0 15 0 20 (by unfold P; decide)
  · exact mk349 242 0 11 0 55 (by unfold P; decide)
  · exact mk349 243 0 13 1 43 (by unfold P; decide)
  · exact mk349 244 0 12 0 50 (by unfold P; decide)
  · exact mk349 245 0 14 0 35 (by unfold P; decide)
  · exact mk349 246 0 14 5 25 (by unfold P; decide)
  · exact mk349 247 1 14 5 25 (by unfold P; decide)
  · exact mk349 248 0 2 2 78 (by unfold P; decide)
  · exact mk349 249 0 8 1 68 (by unfold P; decide)
  · exact mk349 250 0 15 0 25 (by unfold P; decide)
  · exact mk349 251 0 11 1 57 (by unfold P; decide)
  · exact mk349 252 1 11 1 57 (by unfold P; decide)
  · exact mk349 253 0 3 2 78 (by unfold P; decide)
  · exact mk349 254 0 14 3 37 (by unfold P; decide)

private theorem block255 (n : ℕ) (hl : 255 ≤ n) (hu : n ≤ 269) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 255 1 14 3 37 (by unfold P; decide)
  · exact mk349 256 0 16 0 0 (by unfold P; decide)
  · exact mk349 257 0 16 0 5 (by unfold P; decide)
  · exact mk349 258 0 16 1 7 (by unfold P; decide)
  · exact mk349 259 0 15 5 15 (by unfold P; decide)
  · exact mk349 260 0 16 0 10 (by unfold P; decide)
  · exact mk349 261 0 15 0 30 (by unfold P; decide)
  · exact mk349 262 0 10 3 63 (by unfold P; decide)
  · exact mk349 263 1 10 3 63 (by unfold P; decide)
  · exact mk349 264 0 14 4 38 (by unfold P; decide)
  · exact mk349 265 0 16 0 15 (by unfold P; decide)
  · exact mk349 266 0 15 1 32 (by unfold P; decide)
  · exact mk349 267 0 11 5 55 (by unfold P; decide)
  · exact mk349 268 1 11 5 55 (by unfold P; decide)
  · exact mk349 269 0 13 0 50 (by unfold P; decide)

private theorem block270 (n : ℕ) (hl : 270 ≤ n) (hu : n ≤ 284) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 270 0 14 1 43 (by unfold P; decide)
  · exact mk349 271 1 14 1 43 (by unfold P; decide)
  · exact mk349 272 0 16 0 20 (by unfold P; decide)
  · exact mk349 273 0 2 1 82 (by unfold P; decide)
  · exact mk349 274 0 15 0 35 (by unfold P; decide)
  · exact mk349 275 0 15 5 25 (by unfold P; decide)
  · exact mk349 276 0 16 2 22 (by unfold P; decide)
  · exact mk349 277 0 14 0 45 (by unfold P; decide)
  · exact mk349 278 0 3 1 82 (by unfold P; decide)
  · exact mk349 279 1 3 1 82 (by unfold P; decide)
  · exact mk349 280 0 6 2 78 (by unfold P; decide)
  · exact mk349 281 0 16 0 25 (by unfold P; decide)
  · exact mk349 282 0 13 2 53 (by unfold P; decide)
  · exact mk349 283 0 15 3 37 (by unfold P; decide)
  · exact mk349 284 1 15 3 37 (by unfold P; decide)

private theorem block285 (n : ℕ) (hl : 285 ≤ n) (hu : n ≤ 299) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 285 0 10 1 68 (by unfold P; decide)
  · exact mk349 286 0 15 3 38 (by unfold P; decide)
  · exact mk349 287 1 15 3 38 (by unfold P; decide)
  · exact mk349 288 0 12 0 60 (by unfold P; decide)
  · exact mk349 289 0 17 0 0 (by unfold P; decide)
  · exact mk349 290 0 17 0 5 (by unfold P; decide)
  · exact mk349 291 0 17 1 7 (by unfold P; decide)
  · exact mk349 292 0 16 0 30 (by unfold P; decide)
  · exact mk349 293 0 17 0 10 (by unfold P; decide)
  · exact mk349 294 0 5 1 82 (by unfold P; decide)
  · exact mk349 295 1 5 1 82 (by unfold P; decide)
  · exact mk349 296 0 14 0 50 (by unfold P; decide)
  · exact mk349 297 0 16 1 32 (by unfold P; decide)
  · exact mk349 298 0 17 0 15 (by unfold P; decide)
  · exact mk349 299 0 15 1 43 (by unfold P; decide)

private theorem block300 (n : ℕ) (hl : 300 ≤ n) (hu : n ≤ 300) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349 300 1 15 1 43 (by unfold P; decide)

theorem OMA.solution : OMA.R_oeis_a349942_R1_H1_R1.H1 := by
  intro n hu
  by_cases h14 : n ≤ 14
  · exact block0 n (by omega) h14
  by_cases h29 : n ≤ 29
  · exact block15 n (by omega) h29
  by_cases h44 : n ≤ 44
  · exact block30 n (by omega) h44
  by_cases h59 : n ≤ 59
  · exact block45 n (by omega) h59
  by_cases h74 : n ≤ 74
  · exact block60 n (by omega) h74
  by_cases h89 : n ≤ 89
  · exact block75 n (by omega) h89
  by_cases h104 : n ≤ 104
  · exact block90 n (by omega) h104
  by_cases h119 : n ≤ 119
  · exact block105 n (by omega) h119
  by_cases h134 : n ≤ 134
  · exact block120 n (by omega) h134
  by_cases h149 : n ≤ 149
  · exact block135 n (by omega) h149
  by_cases h164 : n ≤ 164
  · exact block150 n (by omega) h164
  by_cases h179 : n ≤ 179
  · exact block165 n (by omega) h179
  by_cases h194 : n ≤ 194
  · exact block180 n (by omega) h194
  by_cases h209 : n ≤ 209
  · exact block195 n (by omega) h209
  by_cases h224 : n ≤ 224
  · exact block210 n (by omega) h224
  by_cases h239 : n ≤ 239
  · exact block225 n (by omega) h239
  by_cases h254 : n ≤ 254
  · exact block240 n (by omega) h254
  by_cases h269 : n ≤ 269
  · exact block255 n (by omega) h269
  by_cases h284 : n ≤ 284
  · exact block270 n (by omega) h284
  by_cases h299 : n ≤ 299
  · exact block285 n (by omega) h299
  by_cases h300 : n ≤ 300
  · exact block300 n (by omega) h300
  · omega
