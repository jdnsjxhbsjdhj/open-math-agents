import OMAReductions.R_oeis_a291150_R1_H1_R1
import Mathlib
open OMA.S_oeis_a291150

private theorem bounded291 (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply ((Set.finite_Iic (2*n+1)).prod
    ((Set.finite_Iic (2*n+1)).prod ((Set.finite_Iic (2*n+1)).prod
      (Set.finite_Iic (2*n+1))))).subset
  rintro ⟨x,y,z,w⟩ h
  change x^2+y^2+z^2+4*w^2=2*n+1 ∧ x≤y ∧ y≤z ∧ _ at h
  have hx := Nat.le_self_pow (by decide : 2 ≠ 0) x
  have hy := Nat.le_self_pow (by decide : 2 ≠ 0) y
  have hz := Nat.le_self_pow (by decide : 2 ≠ 0) z
  have hw := Nat.le_self_pow (by decide : 2 ≠ 0) w
  change x≤2*n+1 ∧ y≤2*n+1 ∧ z≤2*n+1 ∧ w≤2*n+1
  omega

private theorem mk291 (n x y z w : ℕ) (hp : P n x y z w) :
    0 < OMA.S_oeis_a291150.a n := by
  unfold OMA.S_oeis_a291150.a
  apply (Set.ncard_pos (bounded291 n)).2
  exact ⟨(x,y,z,w), hp⟩

private theorem block0 (n : ℕ) (hl : 0 ≤ n) (hu : n ≤ 14) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 0 0 0 1 0 (by unfold P; norm_num)
  · exact mk291 1 1 1 1 0 (by unfold P; norm_num)
  · exact mk291 2 0 0 1 1 (by unfold P; norm_num)
  · exact mk291 3 1 1 1 1 (by unfold P; norm_num)
  · exact mk291 4 0 0 3 0 (by unfold P; norm_num)
  · exact mk291 5 1 1 3 0 (by unfold P; norm_num)
  · exact mk291 6 0 0 3 1 (by unfold P; norm_num)
  · exact mk291 7 1 1 3 1 (by unfold P; norm_num)
  · exact mk291 8 0 0 1 2 (by unfold P; norm_num)
  · exact mk291 9 1 1 1 2 (by unfold P; norm_num)
  · exact mk291 10 1 2 4 0 (by unfold P; norm_num)
  · exact mk291 11 1 3 3 1 (by unfold P; norm_num)
  · exact mk291 12 0 0 3 2 (by unfold P; norm_num)
  · exact mk291 13 1 1 3 2 (by unfold P; norm_num)
  · exact mk291 14 2 3 4 0 (by unfold P; norm_num)

private theorem block15 (n : ℕ) (hl : 15 ≤ n) (hu : n ≤ 29) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 15 1 1 5 1 (by unfold P; norm_num)
  · exact mk291 16 2 2 3 2 (by unfold P; norm_num)
  · exact mk291 17 1 3 3 2 (by unfold P; norm_num)
  · exact mk291 18 0 0 1 3 (by unfold P; norm_num)
  · exact mk291 19 1 1 1 3 (by unfold P; norm_num)
  · exact mk291 20 1 2 6 0 (by unfold P; norm_num)
  · exact mk291 21 1 1 5 2 (by unfold P; norm_num)
  · exact mk291 22 0 0 3 3 (by unfold P; norm_num)
  · exact mk291 23 1 1 3 3 (by unfold P; norm_num)
  · exact mk291 24 0 0 7 0 (by unfold P; norm_num)
  · exact mk291 25 1 3 5 2 (by unfold P; norm_num)
  · exact mk291 26 0 0 7 1 (by unfold P; norm_num)
  · exact mk291 27 1 3 3 3 (by unfold P; norm_num)
  · exact mk291 28 1 2 4 3 (by unfold P; norm_num)
  · exact mk291 29 1 3 7 0 (by unfold P; norm_num)

private theorem block30 (n : ℕ) (hl : 30 ≤ n) (hu : n ≤ 44) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 30 2 2 7 1 (by unfold P; norm_num)
  · exact mk291 31 1 1 5 3 (by unfold P; norm_num)
  · exact mk291 32 0 0 1 4 (by unfold P; norm_num)
  · exact mk291 33 1 1 1 4 (by unfold P; norm_num)
  · exact mk291 34 1 2 8 0 (by unfold P; norm_num)
  · exact mk291 35 1 3 5 3 (by unfold P; norm_num)
  · exact mk291 36 0 0 3 4 (by unfold P; norm_num)
  · exact mk291 37 1 1 3 4 (by unfold P; norm_num)
  · exact mk291 38 1 2 6 3 (by unfold P; norm_num)
  · exact mk291 39 1 5 7 1 (by unfold P; norm_num)
  · exact mk291 40 2 2 3 4 (by unfold P; norm_num)
  · exact mk291 41 1 3 3 4 (by unfold P; norm_num)
  · exact mk291 42 0 0 7 3 (by unfold P; norm_num)
  · exact mk291 43 1 5 5 3 (by unfold P; norm_num)
  · exact mk291 44 1 4 6 3 (by unfold P; norm_num)

private theorem block45 (n : ℕ) (hl : 45 ≤ n) (hu : n ≤ 59) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 45 1 1 5 4 (by unfold P; norm_num)
  · exact mk291 46 2 2 7 3 (by unfold P; norm_num)
  · exact mk291 47 1 3 7 3 (by unfold P; norm_num)
  · exact mk291 48 2 2 5 4 (by unfold P; norm_num)
  · exact mk291 49 1 3 5 4 (by unfold P; norm_num)
  · exact mk291 50 0 0 1 5 (by unfold P; norm_num)
  · exact mk291 51 1 1 1 5 (by unfold P; norm_num)
  · exact mk291 52 1 2 6 4 (by unfold P; norm_num)
  · exact mk291 53 1 3 9 2 (by unfold P; norm_num)
  · exact mk291 54 0 0 3 5 (by unfold P; norm_num)
  · exact mk291 55 1 1 3 5 (by unfold P; norm_num)
  · exact mk291 56 0 0 7 4 (by unfold P; norm_num)
  · exact mk291 57 1 5 5 4 (by unfold P; norm_num)
  · exact mk291 58 1 4 6 4 (by unfold P; norm_num)
  · exact mk291 59 1 3 3 5 (by unfold P; norm_num)

private theorem block60 (n : ℕ) (hl : 60 ≤ n) (hu : n ≤ 74) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 60 1 2 4 5 (by unfold P; norm_num)
  · exact mk291 61 1 1 11 0 (by unfold P; norm_num)
  · exact mk291 62 2 2 9 3 (by unfold P; norm_num)
  · exact mk291 63 1 1 5 5 (by unfold P; norm_num)
  · exact mk291 64 2 3 4 5 (by unfold P; norm_num)
  · exact mk291 65 1 7 9 0 (by unfold P; norm_num)
  · exact mk291 66 1 2 8 4 (by unfold P; norm_num)
  · exact mk291 67 1 3 5 5 (by unfold P; norm_num)
  · exact mk291 68 1 6 6 4 (by unfold P; norm_num)
  · exact mk291 69 1 1 11 2 (by unfold P; norm_num)
  · exact mk291 70 1 2 6 5 (by unfold P; norm_num)
  · exact mk291 71 1 5 9 3 (by unfold P; norm_num)
  · exact mk291 72 0 0 1 6 (by unfold P; norm_num)
  · exact mk291 73 1 1 1 6 (by unfold P; norm_num)
  · exact mk291 74 0 0 7 5 (by unfold P; norm_num)

private theorem block75 (n : ℕ) (hl : 75 ≤ n) (hu : n ≤ 89) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 75 1 5 5 5 (by unfold P; norm_num)
  · exact mk291 76 0 0 3 6 (by unfold P; norm_num)
  · exact mk291 77 1 1 3 6 (by unfold P; norm_num)
  · exact mk291 78 2 2 7 5 (by unfold P; norm_num)
  · exact mk291 79 1 1 11 3 (by unfold P; norm_num)
  · exact mk291 80 2 2 3 6 (by unfold P; norm_num)
  · exact mk291 81 1 3 3 6 (by unfold P; norm_num)
  · exact mk291 82 1 2 4 6 (by unfold P; norm_num)
  · exact mk291 83 1 7 9 3 (by unfold P; norm_num)
  · exact mk291 84 1 2 8 5 (by unfold P; norm_num)
  · exact mk291 85 1 1 5 6 (by unfold P; norm_num)
  · exact mk291 86 1 6 6 5 (by unfold P; norm_num)
  · exact mk291 87 1 5 7 5 (by unfold P; norm_num)
  · exact mk291 88 2 2 5 6 (by unfold P; norm_num)
  · exact mk291 89 1 3 5 6 (by unfold P; norm_num)

private theorem block90 (n : ℕ) (hl : 90 ≤ n) (hu : n ≤ 104) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 90 1 8 10 2 (by unfold P; norm_num)
  · exact mk291 91 1 5 11 3 (by unfold P; norm_num)
  · exact mk291 92 1 2 6 6 (by unfold P; norm_num)
  · exact mk291 93 1 1 11 4 (by unfold P; norm_num)
  · exact mk291 94 2 2 9 5 (by unfold P; norm_num)
  · exact mk291 95 1 3 9 5 (by unfold P; norm_num)
  · exact mk291 96 0 0 7 6 (by unfold P; norm_num)
  · exact mk291 97 1 5 5 6 (by unfold P; norm_num)
  · exact mk291 98 0 0 1 7 (by unfold P; norm_num)
  · exact mk291 99 1 1 1 7 (by unfold P; norm_num)
  · exact mk291 100 1 6 10 4 (by unfold P; norm_num)
  · exact mk291 101 1 3 7 6 (by unfold P; norm_num)
  · exact mk291 102 0 0 3 7 (by unfold P; norm_num)
  · exact mk291 103 1 1 3 7 (by unfold P; norm_num)
  · exact mk291 104 2 5 6 6 (by unfold P; norm_num)

private theorem block105 (n : ℕ) (hl : 105 ≤ n) (hu : n ≤ 119) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 105 1 5 11 4 (by unfold P; norm_num)
  · exact mk291 106 1 2 8 6 (by unfold P; norm_num)
  · exact mk291 107 1 3 3 7 (by unfold P; norm_num)
  · exact mk291 108 1 2 4 7 (by unfold P; norm_num)
  · exact mk291 109 1 5 7 6 (by unfold P; norm_num)
  · exact mk291 110 2 3 8 6 (by unfold P; norm_num)
  · exact mk291 111 1 1 5 7 (by unfold P; norm_num)
  · exact mk291 112 0 0 15 0 (by unfold P; norm_num)
  · exact mk291 113 3 7 13 0 (by unfold P; norm_num)
  · exact mk291 114 0 0 15 1 (by unfold P; norm_num)
  · exact mk291 115 1 3 5 7 (by unfold P; norm_num)
  · exact mk291 116 1 6 14 0 (by unfold P; norm_num)
  · exact mk291 117 1 3 9 6 (by unfold P; norm_num)
  · exact mk291 118 1 2 6 7 (by unfold P; norm_num)
  · exact mk291 119 1 3 15 1 (by unfold P; norm_num)

private theorem block120 (n : ℕ) (hl : 120 ≤ n) (hu : n ≤ 134) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 120 0 0 15 2 (by unfold P; norm_num)
  · exact mk291 121 1 11 11 0 (by unfold P; norm_num)
  · exact mk291 122 0 0 7 7 (by unfold P; norm_num)
  · exact mk291 123 1 5 5 7 (by unfold P; norm_num)
  · exact mk291 124 1 2 10 6 (by unfold P; norm_num)
  · exact mk291 125 1 3 15 2 (by unfold P; norm_num)
  · exact mk291 126 2 2 7 7 (by unfold P; norm_num)
  · exact mk291 127 1 3 7 7 (by unfold P; norm_num)
  · exact mk291 128 0 0 1 8 (by unfold P; norm_num)
  · exact mk291 129 1 1 1 8 (by unfold P; norm_num)
  · exact mk291 130 0 0 15 3 (by unfold P; norm_num)
  · exact mk291 131 3 7 13 3 (by unfold P; norm_num)
  · exact mk291 132 0 0 3 8 (by unfold P; norm_num)
  · exact mk291 133 1 1 3 8 (by unfold P; norm_num)
  · exact mk291 134 1 6 6 7 (by unfold P; norm_num)

private theorem block135 (n : ℕ) (hl : 135 ≤ n) (hu : n ≤ 149) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 135 1 3 15 3 (by unfold P; norm_num)
  · exact mk291 136 2 2 3 8 (by unfold P; norm_num)
  · exact mk291 137 1 3 3 8 (by unfold P; norm_num)
  · exact mk291 138 1 2 4 8 (by unfold P; norm_num)
  · exact mk291 139 1 11 11 3 (by unfold P; norm_num)
  · exact mk291 140 1 6 10 6 (by unfold P; norm_num)
  · exact mk291 141 1 1 5 8 (by unfold P; norm_num)
  · exact mk291 142 2 2 9 7 (by unfold P; norm_num)
  · exact mk291 143 1 3 9 7 (by unfold P; norm_num)
  · exact mk291 144 0 0 15 4 (by unfold P; norm_num)
  · exact mk291 145 1 3 5 8 (by unfold P; norm_num)
  · exact mk291 146 2 8 9 6 (by unfold P; norm_num)
  · exact mk291 147 1 11 13 1 (by unfold P; norm_num)
  · exact mk291 148 1 2 6 8 (by unfold P; norm_num)
  · exact mk291 149 1 3 15 4 (by unfold P; norm_num)

private theorem block150 (n : ℕ) (hl : 150 ≤ n) (hu : n ≤ 164) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 150 1 2 10 7 (by unfold P; norm_num)
  · exact mk291 151 1 5 9 7 (by unfold P; norm_num)
  · exact mk291 152 0 0 7 8 (by unfold P; norm_num)
  · exact mk291 153 1 5 5 8 (by unfold P; norm_num)
  · exact mk291 154 1 4 6 8 (by unfold P; norm_num)
  · exact mk291 155 5 5 15 3 (by unfold P; norm_num)
  · exact mk291 156 2 2 7 8 (by unfold P; norm_num)
  · exact mk291 157 1 3 7 8 (by unfold P; norm_num)
  · exact mk291 158 2 5 12 6 (by unfold P; norm_num)
  · exact mk291 159 1 1 11 7 (by unfold P; norm_num)
  · exact mk291 160 2 5 6 8 (by unfold P; norm_num)
  · exact mk291 161 3 5 17 0 (by unfold P; norm_num)
  · exact mk291 162 0 0 1 9 (by unfold P; norm_num)
  · exact mk291 163 1 1 1 9 (by unfold P; norm_num)
  · exact mk291 164 1 2 18 0 (by unfold P; norm_num)

private theorem block165 (n : ℕ) (hl : 165 ≤ n) (hu : n ≤ 179) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 165 1 5 7 8 (by unfold P; norm_num)
  · exact mk291 166 0 0 3 9 (by unfold P; norm_num)
  · exact mk291 167 1 1 3 9 (by unfold P; norm_num)
  · exact mk291 168 2 4 11 7 (by unfold P; norm_num)
  · exact mk291 169 1 7 17 0 (by unfold P; norm_num)
  · exact mk291 170 1 12 14 0 (by unfold P; norm_num)
  · exact mk291 171 1 3 3 9 (by unfold P; norm_num)
  · exact mk291 172 1 2 4 9 (by unfold P; norm_num)
  · exact mk291 173 1 3 9 8 (by unfold P; norm_num)
  · exact mk291 174 2 5 8 8 (by unfold P; norm_num)
  · exact mk291 175 1 1 5 9 (by unfold P; norm_num)
  · exact mk291 176 2 3 4 9 (by unfold P; norm_num)
  · exact mk291 177 1 7 17 2 (by unfold P; norm_num)
  · exact mk291 178 1 12 14 2 (by unfold P; norm_num)
  · exact mk291 179 1 3 5 9 (by unfold P; norm_num)

private theorem block180 (n : ℕ) (hl : 180 ≤ n) (hu : n ≤ 194) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 180 1 2 10 8 (by unfold P; norm_num)
  · exact mk291 181 1 5 9 8 (by unfold P; norm_num)
  · exact mk291 182 1 2 6 9 (by unfold P; norm_num)
  · exact mk291 183 1 7 11 7 (by unfold P; norm_num)
  · exact mk291 184 0 0 15 6 (by unfold P; norm_num)
  · exact mk291 185 3 7 13 6 (by unfold P; norm_num)
  · exact mk291 186 0 0 7 9 (by unfold P; norm_num)
  · exact mk291 187 1 5 5 9 (by unfold P; norm_num)
  · exact mk291 188 1 4 6 9 (by unfold P; norm_num)
  · exact mk291 189 1 1 11 8 (by unfold P; norm_num)
  · exact mk291 190 2 2 7 9 (by unfold P; norm_num)
  · exact mk291 191 1 3 7 9 (by unfold P; norm_num)
  · exact mk291 192 2 4 19 1 (by unfold P; norm_num)
  · exact mk291 193 1 7 9 8 (by unfold P; norm_num)
  · exact mk291 194 2 4 15 6 (by unfold P; norm_num)

private theorem block195 (n : ℕ) (hl : 195 ≤ n) (hu : n ≤ 209) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 195 1 11 13 5 (by unfold P; norm_num)
  · exact mk291 196 1 2 8 9 (by unfold P; norm_num)
  · exact mk291 197 1 5 15 6 (by unfold P; norm_num)
  · exact mk291 198 1 6 6 9 (by unfold P; norm_num)
  · exact mk291 199 1 5 7 9 (by unfold P; norm_num)
  · exact mk291 200 0 0 1 10 (by unfold P; norm_num)
  · exact mk291 201 1 1 1 10 (by unfold P; norm_num)
  · exact mk291 202 1 2 16 6 (by unfold P; norm_num)
  · exact mk291 203 5 11 15 3 (by unfold P; norm_num)
  · exact mk291 204 0 0 3 10 (by unfold P; norm_num)
  · exact mk291 205 1 1 3 10 (by unfold P; norm_num)
  · exact mk291 206 2 2 9 9 (by unfold P; norm_num)
  · exact mk291 207 1 3 9 9 (by unfold P; norm_num)
  · exact mk291 208 2 2 3 10 (by unfold P; norm_num)
  · exact mk291 209 1 3 3 10 (by unfold P; norm_num)

private theorem block210 (n : ℕ) (hl : 210 ≤ n) (hu : n ≤ 224) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 210 0 0 15 7 (by unfold P; norm_num)
  · exact mk291 211 3 5 17 5 (by unfold P; norm_num)
  · exact mk291 212 1 10 18 0 (by unfold P; norm_num)
  · exact mk291 213 1 1 5 10 (by unfold P; norm_num)
  · exact mk291 214 1 2 10 9 (by unfold P; norm_num)
  · exact mk291 215 1 3 15 7 (by unfold P; norm_num)
  · exact mk291 216 2 2 5 10 (by unfold P; norm_num)
  · exact mk291 217 1 3 5 10 (by unfold P; norm_num)
  · exact mk291 218 2 8 15 6 (by unfold P; norm_num)
  · exact mk291 219 1 7 17 5 (by unfold P; norm_num)
  · exact mk291 220 1 2 6 10 (by unfold P; norm_num)
  · exact mk291 221 1 9 19 0 (by unfold P; norm_num)
  · exact mk291 222 2 4 5 10 (by unfold P; norm_num)
  · exact mk291 223 1 1 11 9 (by unfold P; norm_num)
  · exact mk291 224 0 0 7 10 (by unfold P; norm_num)

private theorem block225 (n : ℕ) (hl : 225 ≤ n) (hu : n ≤ 239) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 225 1 5 5 10 (by unfold P; norm_num)
  · exact mk291 226 1 4 6 10 (by unfold P; norm_num)
  · exact mk291 227 1 7 9 9 (by unfold P; norm_num)
  · exact mk291 228 1 2 16 7 (by unfold P; norm_num)
  · exact mk291 229 1 3 7 10 (by unfold P; norm_num)
  · exact mk291 230 1 6 10 9 (by unfold P; norm_num)
  · exact mk291 231 1 13 17 1 (by unfold P; norm_num)
  · exact mk291 232 2 4 11 9 (by unfold P; norm_num)
  · exact mk291 233 1 15 15 2 (by unfold P; norm_num)
  · exact mk291 234 1 2 8 10 (by unfold P; norm_num)
  · exact mk291 235 1 5 11 9 (by unfold P; norm_num)
  · exact mk291 236 1 2 18 6 (by unfold P; norm_num)
  · exact mk291 237 1 5 7 10 (by unfold P; norm_num)
  · exact mk291 238 2 3 8 10 (by unfold P; norm_num)
  · exact mk291 239 1 9 19 3 (by unfold P; norm_num)

private theorem block240 (n : ℕ) (hl : 240 ≤ n) (hu : n ≤ 254) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 240 0 0 15 8 (by unfold P; norm_num)
  · exact mk291 241 1 7 17 6 (by unfold P; norm_num)
  · exact mk291 242 0 0 1 11 (by unfold P; norm_num)
  · exact mk291 243 1 1 1 11 (by unfold P; norm_num)
  · exact mk291 244 1 6 14 8 (by unfold P; norm_num)
  · exact mk291 245 1 3 9 10 (by unfold P; norm_num)
  · exact mk291 246 0 0 3 11 (by unfold P; norm_num)
  · exact mk291 247 1 1 3 11 (by unfold P; norm_num)
  · exact mk291 248 2 5 12 9 (by unfold P; norm_num)
  · exact mk291 249 1 11 11 8 (by unfold P; norm_num)
  · exact mk291 250 1 10 20 0 (by unfold P; norm_num)
  · exact mk291 251 1 3 3 11 (by unfold P; norm_num)
  · exact mk291 252 1 2 4 11 (by unfold P; norm_num)
  · exact mk291 253 1 5 9 10 (by unfold P; norm_num)
  · exact mk291 254 3 4 22 0 (by unfold P; norm_num)

private theorem block255 (n : ℕ) (hl : 255 ≤ n) (hu : n ≤ 269) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 255 1 1 5 11 (by unfold P; norm_num)
  · exact mk291 256 2 3 4 11 (by unfold P; norm_num)
  · exact mk291 257 1 15 15 4 (by unfold P; norm_num)
  · exact mk291 258 1 2 16 8 (by unfold P; norm_num)
  · exact mk291 259 1 3 5 11 (by unfold P; norm_num)
  · exact mk291 260 1 6 22 0 (by unfold P; norm_num)
  · exact mk291 261 1 1 11 10 (by unfold P; norm_num)
  · exact mk291 262 1 2 6 11 (by unfold P; norm_num)
  · exact mk291 263 3 5 13 9 (by unfold P; norm_num)
  · exact mk291 264 2 4 5 11 (by unfold P; norm_num)
  · exact mk291 265 1 7 9 10 (by unfold P; norm_num)
  · exact mk291 266 0 0 7 11 (by unfold P; norm_num)
  · exact mk291 267 1 5 5 11 (by unfold P; norm_num)
  · exact mk291 268 1 4 6 11 (by unfold P; norm_num)
  · exact mk291 269 1 3 23 0 (by unfold P; norm_num)

private theorem block270 (n : ℕ) (hl : 270 ≤ n) (hu : n ≤ 284) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 270 2 2 7 11 (by unfold P; norm_num)
  · exact mk291 271 1 3 7 11 (by unfold P; norm_num)
  · exact mk291 272 3 4 6 11 (by unfold P; norm_num)
  · exact mk291 273 1 5 11 10 (by unfold P; norm_num)
  · exact mk291 274 0 0 15 9 (by unfold P; norm_num)
  · exact mk291 275 1 15 15 5 (by unfold P; norm_num)
  · exact mk291 276 1 2 8 11 (by unfold P; norm_num)
  · exact mk291 277 1 3 23 2 (by unfold P; norm_num)
  · exact mk291 278 1 6 6 11 (by unfold P; norm_num)
  · exact mk291 279 1 3 15 9 (by unfold P; norm_num)
  · exact mk291 280 2 3 8 11 (by unfold P; norm_num)
  · exact mk291 281 1 11 21 0 (by unfold P; norm_num)
  · exact mk291 282 1 8 10 10 (by unfold P; norm_num)
  · exact mk291 283 1 11 11 9 (by unfold P; norm_num)
  · exact mk291 284 1 10 18 6 (by unfold P; norm_num)

private theorem block285 (n : ℕ) (hl : 285 ≤ n) (hu : n ≤ 299) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 285 1 7 11 10 (by unfold P; norm_num)
  · exact mk291 286 2 2 9 11 (by unfold P; norm_num)
  · exact mk291 287 1 3 9 11 (by unfold P; norm_num)
  · exact mk291 288 0 0 1 12 (by unfold P; norm_num)
  · exact mk291 289 1 1 1 12 (by unfold P; norm_num)
  · exact mk291 290 2 12 17 6 (by unfold P; norm_num)
  · exact mk291 291 1 7 23 1 (by unfold P; norm_num)
  · exact mk291 292 0 0 3 12 (by unfold P; norm_num)
  · exact mk291 293 1 1 3 12 (by unfold P; norm_num)
  · exact mk291 294 1 2 10 11 (by unfold P; norm_num)
  · exact mk291 295 1 5 9 11 (by unfold P; norm_num)
  · exact mk291 296 2 2 3 12 (by unfold P; norm_num)
  · exact mk291 297 1 3 3 12 (by unfold P; norm_num)
  · exact mk291 298 1 2 4 12 (by unfold P; norm_num)
  · exact mk291 299 1 11 21 3 (by unfold P; norm_num)

private theorem block300 (n : ℕ) (hl : 300 ≤ n) (hu : n ≤ 300) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 300 1 2 20 7 (by unfold P; norm_num)

theorem OMA.solution : OMA.R_oeis_a291150_R1_H1_R1.H1 := by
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
