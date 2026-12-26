import OMAReductions.R_oeis_a388408_R1_H1_R1

-- Step oeis-a388408.R1.H1.R1.H1
-- Credit: @TurtlesMaster1

private def powModAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let h := powModAux a m fuel (e / 2)
      if e % 2 = 0 then (h * h) % m
      else (((h * h) % m) * (a % m)) % m

private lemma powModAux_spec (a m : ℕ) :
    ∀ fuel e, e < 2 ^ fuel → ((powModAux a m fuel e : ℕ) : ZMod m) = (a : ZMod m) ^ e
  | 0, e, he => by
    have h0 : e = 0 := by omega
    subst h0
    simp [powModAux, ZMod.natCast_mod]
  | fuel + 1, e, he => by
    simp only [powModAux]
    split_ifs with h0 hev
    · subst h0
      simp [ZMod.natCast_mod]
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      have hih := powModAux_spec a m fuel (e / 2) hlt
      simp only [ZMod.natCast_mod, Nat.cast_mul, hih]
      rw [← pow_add, show e / 2 + e / 2 = e by omega]
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      have hih := powModAux_spec a m fuel (e / 2) hlt
      simp only [ZMod.natCast_mod, Nat.cast_mul, hih]
      rw [← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

private def divWit (k : ℕ) : ℕ × Bool :=
  match k with
  | 0 => (3, true)
  | 1 => (5, true)
  | 3 => (5, false)
  | 4 => (7, false)
  | 5 => (5, true)
  | 6 => (11, true)
  | 7 => (5, false)
  | 8 => (439, false)
  | 9 => (5, true)
  | 10 => (7, false)
  | 11 => (5, false)
  | 12 => (31, false)
  | 13 => (5, true)
  | 14 => (17, false)
  | 15 => (5, false)
  | 16 => (7, false)
  | 17 => (5, true)
  | 18 => (401, true)
  | 19 => (5, false)
  | 20 => (89, true)
  | 21 => (5, true)
  | 22 => (7, false)
  | 23 => (5, false)
  | 24 => (9439, false)
  | 25 => (5, true)
  | 26 => (11, true)
  | 27 => (5, false)
  | 28 => (7, false)
  | 29 => (5, true)
  | 30 => (17, false)
  | 31 => (5, false)
  | 32 => (19, true)
  | 33 => (5, true)
  | 34 => (7, false)
  | 35 => (5, false)
  | 36 => (11, true)
  | 37 => (5, true)
  | 38 => (17, true)
  | 39 => (5, false)
  | 40 => (7, false)
  | 41 => (5, true)
  | 42 => (31, false)
  | 43 => (5, false)
  | 44 => (359, false)
  | 45 => (5, true)
  | 46 => (7, false)
  | 47 => (5, false)
  | 48 => (59, true)
  | 49 => (5, true)
  | 50 => (19, true)
  | 51 => (5, false)
  | 52 => (7, false)
  | 53 => (5, true)
  | 54 => (17, true)
  | 55 => (5, false)
  | 56 => (11, true)
  | 57 => (5, true)
  | 58 => (7, false)
  | 59 => (5, false)
  | 60 => (6263, false)
  | 61 => (5, true)
  | 62 => (17, false)
  | 63 => (5, false)
  | 64 => (7, false)
  | 65 => (5, true)
  | 66 => (11, true)
  | 67 => (5, false)
  | 68 => (19, true)
  | 69 => (5, true)
  | 70 => (7, false)
  | 71 => (5, false)
  | 72 => (23, false)
  | 73 => (5, true)
  | 74 => (17471593, false)
  | 75 => (5, false)
  | 76 => (7, false)
  | 77 => (5, true)
  | 78 => (17, false)
  | 79 => (5, false)
  | 80 => (342607, false)
  | 81 => (5, true)
  | 82 => (7, false)
  | 83 => (5, false)
  | 84 => (43, true)
  | 85 => (5, true)
  | 86 => (11, true)
  | 87 => (5, false)
  | 88 => (7, false)
  | 89 => (5, true)
  | 90 => (107, true)
  | 91 => (5, false)
  | 92 => (103841, false)
  | 93 => (5, true)
  | 94 => (7, false)
  | 95 => (5, false)
  | 96 => (11, true)
  | 97 => (5, true)
  | 98 => (71, false)
  | 99 => (5, false)
  | 100 => (7, false)
  | 101 => (5, true)
  | 102 => (17, true)
  | 103 => (5, false)
  | 104 => (19, true)
  | 105 => (5, true)
  | 106 => (7, false)
  | 107 => (5, false)
  | 108 => (89, true)
  | 109 => (5, true)
  | 110 => (17, false)
  | 111 => (5, false)
  | 112 => (7, false)
  | 113 => (5, true)
  | 114 => (521, true)
  | 115 => (5, false)
  | 116 => (11, true)
  | 117 => (5, true)
  | 118 => (7, false)
  | 119 => (5, false)
  | 120 => (4092839, false)
  | 121 => (5, true)
  | 122 => (19, true)
  | 123 => (5, false)
  | 124 => (7, false)
  | 125 => (5, true)
  | 126 => (11, true)
  | 127 => (5, false)
  | 128 => (79, false)
  | 129 => (5, true)
  | 130 => (7, false)
  | 131 => (5, false)
  | 132 => (31, false)
  | 133 => (5, true)
  | 134 => (17, true)
  | 135 => (5, false)
  | 136 => (7, false)
  | 137 => (5, true)
  | 138 => (23, false)
  | 139 => (5, false)
  | 140 => (19, true)
  | 141 => (5, true)
  | 142 => (7, false)
  | 143 => (5, false)
  | 144 => (601, false)
  | 145 => (5, true)
  | 146 => (11, true)
  | 147 => (5, false)
  | 148 => (7, false)
  | 149 => (5, true)
  | 150 => (17, true)
  | 151 => (5, false)
  | 152 => (89, false)
  | 153 => (5, true)
  | 154 => (7, false)
  | 155 => (5, false)
  | 156 => (11, true)
  | 157 => (5, true)
  | 158 => (17, false)
  | 159 => (5, false)
  | 160 => (7, false)
  | 161 => (5, true)
  | 162 => (31, false)
  | 163 => (5, false)
  | 164 => (59, true)
  | 165 => (5, true)
  | 166 => (7, false)
  | 167 => (5, false)
  | 168 => (43, true)
  | 169 => (5, true)
  | 170 => (61007, false)
  | 171 => (5, false)
  | 172 => (7, false)
  | 173 => (5, true)
  | 174 => (17, false)
  | 175 => (5, false)
  | 176 => (11, true)
  | 177 => (5, true)
  | 178 => (7, false)
  | 179 => (5, false)
  | 180 => (47, false)
  | 181 => (5, true)
  | 182 => (17, true)
  | 183 => (5, false)
  | 184 => (7, false)
  | 185 => (5, true)
  | 186 => (11, true)
  | 187 => (5, false)
  | 188 => (431, false)
  | 189 => (5, true)
  | 190 => (7, false)
  | 191 => (5, false)
  | 192 => (31, false)
  | 193 => (5, true)
  | 194 => (19, true)
  | 195 => (5, false)
  | 196 => (7, false)
  | 197 => (5, true)
  | 198 => (17, true)
  | 199 => (5, false)
  | 200 => (727, false)
  | 201 => (5, true)
  | 202 => (7, false)
  | 203 => (5, false)
  | 204 => (23, false)
  | 205 => (5, true)
  | 206 => (11, true)
  | 207 => (5, false)
  | 208 => (7, false)
  | 209 => (5, true)
  | 210 => (43, true)
  | 211 => (5, false)
  | 212 => (19, true)
  | 213 => (5, true)
  | 214 => (7, false)
  | 215 => (5, false)
  | 216 => (11, true)
  | 217 => (5, true)
  | 218 => (83, true)
  | 219 => (5, false)
  | 220 => (7, false)
  | 221 => (5, true)
  | 222 => (17, false)
  | 223 => (5, false)
  | 224 => (311, false)
  | 225 => (5, true)
  | 226 => (7, false)
  | 227 => (5, false)
  | 228 => (41843, true)
  | 229 => (5, true)
  | 230 => (17, true)
  | 231 => (5, false)
  | 232 => (7, false)
  | 233 => (5, true)
  | 234 => (192737, true)
  | 235 => (5, false)
  | 236 => (11, true)
  | 237 => (5, true)
  | 238 => (7, false)
  | 239 => (5, false)
  | 240 => (89, false)
  | 241 => (5, true)
  | 242 => (10243, true)
  | 243 => (5, false)
  | 244 => (7, false)
  | 245 => (5, true)
  | 246 => (11, true)
  | 247 => (5, false)
  | 248 => (19, true)
  | 249 => (5, true)
  | 250 => (7, false)
  | 251 => (5, false)
  | 252 => (31, false)
  | 253 => (5, true)
  | 254 => (17, false)
  | 255 => (5, false)
  | 256 => (7, false)
  | 257 => (5, true)
  | 258 => (719, false)
  | 259 => (5, false)
  | 260 => (353, false)
  | 261 => (5, true)
  | 262 => (7, false)
  | 263 => (5, false)
  | 264 => (2226937, true)
  | 265 => (5, true)
  | 266 => (11, true)
  | 267 => (5, false)
  | 268 => (7, false)
  | 269 => (5, true)
  | 270 => (17, false)
  | 271 => (5, false)
  | 272 => (47, false)
  | 273 => (5, true)
  | 274 => (7, false)
  | 275 => (5, false)
  | 276 => (11, true)
  | 277 => (5, true)
  | 278 => (17, true)
  | 279 => (5, false)
  | 280 => (7, false)
  | 281 => (5, true)
  | 282 => (31, false)
  | 283 => (5, false)
  | 284 => (19, true)
  | 285 => (5, true)
  | 286 => (7, false)
  | 287 => (5, false)
  | 288 => (1777, true)
  | 289 => (5, true)
  | 290 => (563, true)
  | 291 => (5, false)
  | 292 => (7, false)
  | 293 => (5, true)
  | 294 => (17, true)
  | 295 => (5, false)
  | 296 => (11, true)
  | 297 => (5, true)
  | 298 => (7, false)
  | 299 => (5, false)
  | 300 => (83, true)
  | _ => (3, true)

private abbrev Check388408 (k : ℕ) : Prop :=
  k = 2 ∨
  (let (d, isPlus) := divWit k
   1 < d ∧ d < 50000000 ∧ (k ≥ 16 ∨ d < 128 * 3 ^ k - 1) ∧
   if isPlus then (128 * powModAux 3 d 9 k + 1) % d = 0
   else (128 * powModAux 3 d 9 k) % d = 1)

private lemma chk_0 : ∀ i < 50, Check388408 (0 + i) := by decide +kernel
private lemma chk_1 : ∀ i < 50, Check388408 (50 + i) := by decide +kernel
private lemma chk_2 : ∀ i < 50, Check388408 (100 + i) := by decide +kernel
private lemma chk_3 : ∀ i < 50, Check388408 (150 + i) := by decide +kernel
private lemma chk_4 : ∀ i < 50, Check388408 (200 + i) := by decide +kernel
private lemma chk_5 : ∀ i < 51, Check388408 (250 + i) := by decide +kernel

private lemma check_le_300 (k : ℕ) (hk : k ≤ 300) : Check388408 k := by
  by_cases h0 : k < 50
  · have := chk_0 k h0; simpa using this
  · by_cases h1 : k < 100
    · have := chk_1 (k - 50) (by omega); rwa [show 50 + (k - 50) = k by omega] at this
    · by_cases h2 : k < 150
      · have := chk_2 (k - 100) (by omega); rwa [show 100 + (k - 100) = k by omega] at this
      · by_cases h3 : k < 200
        · have := chk_3 (k - 150) (by omega); rwa [show 150 + (k - 150) = k by omega] at this
        · by_cases h4 : k < 250
          · have := chk_4 (k - 200) (by omega); rwa [show 200 + (k - 200) = k by omega] at this
          · have := chk_5 (k - 250) (by omega); rwa [show 250 + (k - 250) = k by omega] at this

private lemma pow3_ge_16 (k : ℕ) (hk : 16 ≤ k) : 50000000 < 128 * 3 ^ k - 1 := by
  have h1 : 3 ^ 16 ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk
  have h2 : 50000000 < 128 * 3 ^ 16 - 1 := by decide
  omega

theorem OMA.solution : OMA.R_oeis_a388408_R1_H1_R1.H1 := by
  intro k hk hne2 ⟨hpPlus, hpMinus⟩
  change (128 * 3 ^ k + 1).Prime at hpPlus
  change (128 * 3 ^ k - 1).Prime at hpMinus
  rcases check_le_300 k hk with h2 | h
  · exact hne2 h2
  · dsimp only at h
    rcases hval : divWit k with ⟨d, isPlus⟩
    rw [hval] at h
    dsimp only at h
    rcases h with ⟨hd1, hd50, hlt_or, hmod⟩
    have hdlt : d < 128 * 3 ^ k - 1 := by
      rcases hlt_or with hk16 | hlt
      · exact lt_trans hd50 (pow3_ge_16 k hk16)
      · exact hlt
    have hk512 : k < 2 ^ 9 := by omega
    have hspec := powModAux_spec 3 d 9 k hk512
    cases isPlus
    · simp only [Bool.false_eq_true, ite_false] at hmod
      have hge1 : 1 ≤ 128 * 3 ^ k := by
        have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
        omega
      have hz : ((128 * 3 ^ k - 1 : ℕ) : ZMod d) = 0 := by
        rw [Nat.cast_sub hge1, Nat.cast_mul, Nat.cast_pow, ← hspec, Nat.cast_one]
        have h1 : ((128 * powModAux 3 d 9 k : ℕ) : ZMod d) = (1 : ZMod d) := by
          rw [← ZMod.natCast_mod, hmod, Nat.cast_one]
        rw [Nat.cast_mul] at h1
        rw [h1, sub_self]
      have hdvd : d ∣ 128 * 3 ^ k - 1 := (ZMod.natCast_eq_zero_iff _ d).mp hz
      rcases hpMinus.eq_one_or_self_of_dvd d hdvd with h | h <;> omega
    · simp only [ite_true] at hmod
      have hz : ((128 * 3 ^ k + 1 : ℕ) : ZMod d) = 0 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ← hspec, Nat.cast_one]
        have h0 : ((128 * powModAux 3 d 9 k + 1 : ℕ) : ZMod d) = 0 := by
          rw [← ZMod.natCast_mod, hmod, Nat.cast_zero]
        simpa [Nat.cast_add, Nat.cast_mul] using h0
      have hdvd : d ∣ 128 * 3 ^ k + 1 := (ZMod.natCast_eq_zero_iff _ d).mp hz
      rcases hpPlus.eq_one_or_self_of_dvd d hdvd with h | h <;> omega
