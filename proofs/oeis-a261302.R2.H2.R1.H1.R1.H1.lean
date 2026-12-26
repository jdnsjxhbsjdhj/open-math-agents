import OMAReductions.R_oeis_a261302_R2_H2_R1_H1_R1

-- Step oeis-a261302.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a261302.R2.H2.R1.H1.R1
-- Credit: @bobcy2015

open OMA.S_oeis_a261302 (a)

set_option maxRecDepth 10000 in
lemma block_101_130 : ∀ n : ℕ, 101 ≤ n → n ≤ 130 → 3 ≤ a n → a n ^ 2 ≤ 2 * n + 1 →
    a (n - 1) = a n + 1 → Nat.gcd (a (n - 1)) (2 * (n - 1) + 1) = 1 →
    ¬ a n ∣ (2 * n + 1) := by
  intro n hlo hhi h3 hsq hprev hgcd
  have hn : n = 101 ∨ n = 102 ∨ n = 103 ∨ n = 104 ∨ n = 105 ∨ n = 106 ∨ n = 107 ∨ n = 108 ∨ n = 109 ∨ n = 110 ∨ n = 111 ∨ n = 112 ∨ n = 113 ∨ n = 114 ∨ n = 115 ∨ n = 116 ∨ n = 117 ∨ n = 118 ∨ n = 119 ∨ n = 120 ∨ n = 121 ∨ n = 122 ∨ n = 123 ∨ n = 124 ∨ n = 125 ∨ n = 126 ∨ n = 127 ∨ n = 128 ∨ n = 129 ∨ n = 130 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ha : a 101 = 123 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (123 ^ 2 ≤ 203)) hsq)
  · have ha : a 102 = 122 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (122 ^ 2 ≤ 205)) hsq)
  · have ha : a 103 = 121 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (121 ^ 2 ≤ 207)) hsq)
  · have ha : a 104 = 120 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (120 ^ 2 ≤ 209)) hsq)
  · have ha : a 105 = 119 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (119 ^ 2 ≤ 211)) hsq)
  · have ha : a 106 = 118 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (118 ^ 2 ≤ 213)) hsq)
  · have ha : a 107 = 117 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (117 ^ 2 ≤ 215)) hsq)
  · have ha : a 108 = 116 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (116 ^ 2 ≤ 217)) hsq)
  · have ha : a 109 = 115 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (115 ^ 2 ≤ 219)) hsq)
  · have ha : a 110 = 114 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (114 ^ 2 ≤ 221)) hsq)
  · have ha : a 111 = 113 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (113 ^ 2 ≤ 223)) hsq)
  · have ha : a 112 = 112 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (112 ^ 2 ≤ 225)) hsq)
  · have ha : a 113 = 111 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (111 ^ 2 ≤ 227)) hsq)
  · have ha : a 114 = 110 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (110 ^ 2 ≤ 229)) hsq)
  · have ha : a 115 = 109 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (109 ^ 2 ≤ 231)) hsq)
  · have ha : a 116 = 108 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (108 ^ 2 ≤ 233)) hsq)
  · have ha : a 117 = 107 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (107 ^ 2 ≤ 235)) hsq)
  · have ha : a 118 = 106 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (106 ^ 2 ≤ 237)) hsq)
  · have ha : a 119 = 105 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (105 ^ 2 ≤ 239)) hsq)
  · have ha : a 120 = 104 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (104 ^ 2 ≤ 241)) hsq)
  · have ha : a 121 = 103 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (103 ^ 2 ≤ 243)) hsq)
  · have ha : a 122 = 102 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (102 ^ 2 ≤ 245)) hsq)
  · have ha : a 123 = 101 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (101 ^ 2 ≤ 247)) hsq)
  · have ha : a 124 = 100 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (100 ^ 2 ≤ 249)) hsq)
  · have ha : a 125 = 99 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (99 ^ 2 ≤ 251)) hsq)
  · have ha : a 126 = 98 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (98 ^ 2 ≤ 253)) hsq)
  · have ha : a 127 = 97 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (97 ^ 2 ≤ 255)) hsq)
  · have ha : a 128 = 96 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (96 ^ 2 ≤ 257)) hsq)
  · have ha : a 129 = 95 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (95 ^ 2 ≤ 259)) hsq)
  · have ha : a 130 = 94 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (94 ^ 2 ≤ 261)) hsq)

set_option maxRecDepth 10000 in
lemma block_131_160 : ∀ n : ℕ, 131 ≤ n → n ≤ 160 → 3 ≤ a n → a n ^ 2 ≤ 2 * n + 1 →
    a (n - 1) = a n + 1 → Nat.gcd (a (n - 1)) (2 * (n - 1) + 1) = 1 →
    ¬ a n ∣ (2 * n + 1) := by
  intro n hlo hhi h3 hsq hprev hgcd
  have hn : n = 131 ∨ n = 132 ∨ n = 133 ∨ n = 134 ∨ n = 135 ∨ n = 136 ∨ n = 137 ∨ n = 138 ∨ n = 139 ∨ n = 140 ∨ n = 141 ∨ n = 142 ∨ n = 143 ∨ n = 144 ∨ n = 145 ∨ n = 146 ∨ n = 147 ∨ n = 148 ∨ n = 149 ∨ n = 150 ∨ n = 151 ∨ n = 152 ∨ n = 153 ∨ n = 154 ∨ n = 155 ∨ n = 156 ∨ n = 157 ∨ n = 158 ∨ n = 159 ∨ n = 160 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ha : a 131 = 93 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (93 ^ 2 ≤ 263)) hsq)
  · have ha : a 132 = 92 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (92 ^ 2 ≤ 265)) hsq)
  · have ha : a 133 = 91 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (91 ^ 2 ≤ 267)) hsq)
  · have ha : a 134 = 90 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (90 ^ 2 ≤ 269)) hsq)
  · have ha : a 135 = 89 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (89 ^ 2 ≤ 271)) hsq)
  · have ha : a 136 = 88 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (88 ^ 2 ≤ 273)) hsq)
  · have ha : a 137 = 87 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (87 ^ 2 ≤ 275)) hsq)
  · have ha : a 138 = 86 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (86 ^ 2 ≤ 277)) hsq)
  · have ha : a 139 = 85 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (85 ^ 2 ≤ 279)) hsq)
  · have ha : a 140 = 84 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (84 ^ 2 ≤ 281)) hsq)
  · have ha : a 141 = 83 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (83 ^ 2 ≤ 283)) hsq)
  · have ha : a 142 = 82 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (82 ^ 2 ≤ 285)) hsq)
  · have ha : a 143 = 81 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (81 ^ 2 ≤ 287)) hsq)
  · have ha : a 144 = 80 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (80 ^ 2 ≤ 289)) hsq)
  · have ha : a 145 = 79 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (79 ^ 2 ≤ 291)) hsq)
  · have ha : a 146 = 78 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (78 ^ 2 ≤ 293)) hsq)
  · have ha : a 147 = 77 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (77 ^ 2 ≤ 295)) hsq)
  · have ha : a 148 = 76 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (76 ^ 2 ≤ 297)) hsq)
  · have ha : a 149 = 75 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (75 ^ 2 ≤ 299)) hsq)
  · have ha : a 150 = 74 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (74 ^ 2 ≤ 301)) hsq)
  · have ha : a 151 = 73 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (73 ^ 2 ≤ 303)) hsq)
  · have ha : a 152 = 72 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (72 ^ 2 ≤ 305)) hsq)
  · have ha : a 153 = 71 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (71 ^ 2 ≤ 307)) hsq)
  · have ha : a 154 = 70 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (70 ^ 2 ≤ 309)) hsq)
  · have ha : a 155 = 69 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (69 ^ 2 ≤ 311)) hsq)
  · have ha : a 156 = 68 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (68 ^ 2 ≤ 313)) hsq)
  · have ha : a 157 = 67 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (67 ^ 2 ≤ 315)) hsq)
  · have ha : a 158 = 66 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (66 ^ 2 ≤ 317)) hsq)
  · have ha : a 159 = 65 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (65 ^ 2 ≤ 319)) hsq)
  · have ha : a 160 = 64 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (64 ^ 2 ≤ 321)) hsq)

set_option maxRecDepth 10000 in
lemma block_161_190 : ∀ n : ℕ, 161 ≤ n → n ≤ 190 → 3 ≤ a n → a n ^ 2 ≤ 2 * n + 1 →
    a (n - 1) = a n + 1 → Nat.gcd (a (n - 1)) (2 * (n - 1) + 1) = 1 →
    ¬ a n ∣ (2 * n + 1) := by
  intro n hlo hhi h3 hsq hprev hgcd
  have hn : n = 161 ∨ n = 162 ∨ n = 163 ∨ n = 164 ∨ n = 165 ∨ n = 166 ∨ n = 167 ∨ n = 168 ∨ n = 169 ∨ n = 170 ∨ n = 171 ∨ n = 172 ∨ n = 173 ∨ n = 174 ∨ n = 175 ∨ n = 176 ∨ n = 177 ∨ n = 178 ∨ n = 179 ∨ n = 180 ∨ n = 181 ∨ n = 182 ∨ n = 183 ∨ n = 184 ∨ n = 185 ∨ n = 186 ∨ n = 187 ∨ n = 188 ∨ n = 189 ∨ n = 190 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ha : a 161 = 63 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (63 ^ 2 ≤ 323)) hsq)
  · have ha : a 162 = 62 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (62 ^ 2 ≤ 325)) hsq)
  · have ha : a 163 = 61 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (61 ^ 2 ≤ 327)) hsq)
  · have ha : a 164 = 60 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (60 ^ 2 ≤ 329)) hsq)
  · have ha : a 165 = 59 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (59 ^ 2 ≤ 331)) hsq)
  · have ha : a 166 = 58 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (58 ^ 2 ≤ 333)) hsq)
  · have ha : a 167 = 57 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (57 ^ 2 ≤ 335)) hsq)
  · have ha : a 168 = 56 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (56 ^ 2 ≤ 337)) hsq)
  · have ha : a 169 = 55 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (55 ^ 2 ≤ 339)) hsq)
  · have ha : a 170 = 54 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (54 ^ 2 ≤ 341)) hsq)
  · have ha : a 171 = 53 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (53 ^ 2 ≤ 343)) hsq)
  · have ha : a 172 = 52 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (52 ^ 2 ≤ 345)) hsq)
  · have ha : a 173 = 51 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (51 ^ 2 ≤ 347)) hsq)
  · have ha : a 174 = 50 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (50 ^ 2 ≤ 349)) hsq)
  · have ha : a 175 = 49 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (49 ^ 2 ≤ 351)) hsq)
  · have ha : a 176 = 48 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (48 ^ 2 ≤ 353)) hsq)
  · have ha : a 177 = 47 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (47 ^ 2 ≤ 355)) hsq)
  · have ha : a 178 = 46 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (46 ^ 2 ≤ 357)) hsq)
  · have ha : a 179 = 45 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (45 ^ 2 ≤ 359)) hsq)
  · have ha : a 180 = 44 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (44 ^ 2 ≤ 361)) hsq)
  · have ha : a 181 = 43 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (43 ^ 2 ≤ 363)) hsq)
  · have ha : a 182 = 42 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (42 ^ 2 ≤ 365)) hsq)
  · have ha : a 183 = 41 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (41 ^ 2 ≤ 367)) hsq)
  · have ha : a 184 = 40 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (40 ^ 2 ≤ 369)) hsq)
  · have ha : a 185 = 39 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (39 ^ 2 ≤ 371)) hsq)
  · have ha : a 186 = 38 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (38 ^ 2 ≤ 373)) hsq)
  · have ha : a 187 = 37 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (37 ^ 2 ≤ 375)) hsq)
  · have ha : a 188 = 36 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (36 ^ 2 ≤ 377)) hsq)
  · have ha : a 189 = 35 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (35 ^ 2 ≤ 379)) hsq)
  · have ha : a 190 = 34 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (34 ^ 2 ≤ 381)) hsq)

set_option maxRecDepth 10000 in
lemma block_191_220 : ∀ n : ℕ, 191 ≤ n → n ≤ 220 → 3 ≤ a n → a n ^ 2 ≤ 2 * n + 1 →
    a (n - 1) = a n + 1 → Nat.gcd (a (n - 1)) (2 * (n - 1) + 1) = 1 →
    ¬ a n ∣ (2 * n + 1) := by
  intro n hlo hhi h3 hsq hprev hgcd
  have hn : n = 191 ∨ n = 192 ∨ n = 193 ∨ n = 194 ∨ n = 195 ∨ n = 196 ∨ n = 197 ∨ n = 198 ∨ n = 199 ∨ n = 200 ∨ n = 201 ∨ n = 202 ∨ n = 203 ∨ n = 204 ∨ n = 205 ∨ n = 206 ∨ n = 207 ∨ n = 208 ∨ n = 209 ∨ n = 210 ∨ n = 211 ∨ n = 212 ∨ n = 213 ∨ n = 214 ∨ n = 215 ∨ n = 216 ∨ n = 217 ∨ n = 218 ∨ n = 219 ∨ n = 220 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ha : a 191 = 33 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (33 ^ 2 ≤ 383)) hsq)
  · have ha : a 192 = 32 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (32 ^ 2 ≤ 385)) hsq)
  · have ha : a 193 = 31 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (31 ^ 2 ≤ 387)) hsq)
  · have ha : a 194 = 30 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (30 ^ 2 ≤ 389)) hsq)
  · have ha : a 195 = 29 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (29 ^ 2 ≤ 391)) hsq)
  · have ha : a 196 = 28 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (28 ^ 2 ≤ 393)) hsq)
  · have ha : a 197 = 27 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (27 ^ 2 ≤ 395)) hsq)
  · have ha : a 198 = 26 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (26 ^ 2 ≤ 397)) hsq)
  · have ha : a 199 = 25 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (25 ^ 2 ≤ 399)) hsq)
  · have ha : a 200 = 24 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (24 ^ 2 ≤ 401)) hsq)
  · have ha : a 201 = 23 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (23 ^ 2 ≤ 403)) hsq)
  · have ha : a 202 = 22 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (22 ^ 2 ≤ 405)) hsq)
  · have ha : a 203 = 21 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (21 ^ 2 ≤ 407)) hsq)
  · have ha : a 204 = 20 := by rfl
    rw [ha]
    exact (by decide : ¬ (20 ∣ 409))
  · have ha : a 205 = 19 := by rfl
    rw [ha]
    exact (by decide : ¬ (19 ∣ 411))
  · have ha : a 206 = 18 := by rfl
    rw [ha]
    exact (by decide : ¬ (18 ∣ 413))
  · have ha : a 207 = 17 := by rfl
    rw [ha]
    exact (by decide : ¬ (17 ∣ 415))
  · have ha : a 208 = 16 := by rfl
    rw [ha]
    exact (by decide : ¬ (16 ∣ 417))
  · have ha : a 209 = 15 := by rfl
    rw [ha]
    exact (by decide : ¬ (15 ∣ 419))
  · have ha : a 210 = 14 := by rfl
    rw [ha]
    exact (by decide : ¬ (14 ∣ 421))
  · have ha : a 211 = 13 := by rfl
    rw [ha]
    exact (by decide : ¬ (13 ∣ 423))
  · have ha : a 212 = 12 := by rfl
    rw [ha]
    exact (by decide : ¬ (12 ∣ 425))
  · have ha : a 213 = 11 := by rfl
    rw [ha]
    exact (by decide : ¬ (11 ∣ 427))
  · have ha : a 214 = 10 := by rfl
    rw [ha]
    exact (by decide : ¬ (10 ∣ 429))
  · have ha : a 215 = 9 := by rfl
    rw [ha]
    exact (by decide : ¬ (9 ∣ 431))
  · have ha : a 216 = 8 := by rfl
    rw [ha]
    exact (by decide : ¬ (8 ∣ 433))
  · have ha : a 217 = 7 := by rfl
    rw [ha]
    exact (by decide : ¬ (7 ∣ 435))
  · have ha : a 218 = 6 := by rfl
    rw [ha]
    exact (by decide : ¬ (6 ∣ 437))
  · have ha : a 219 = 5 := by rfl
    rw [ha]
    exact (by decide : ¬ (5 ∣ 439))
  · have ha : a 220 = 4 := by rfl
    rw [ha]
    exact (by decide : ¬ (4 ∣ 441))

set_option maxRecDepth 10000 in
lemma block_221_250 : ∀ n : ℕ, 221 ≤ n → n ≤ 250 → 3 ≤ a n → a n ^ 2 ≤ 2 * n + 1 →
    a (n - 1) = a n + 1 → Nat.gcd (a (n - 1)) (2 * (n - 1) + 1) = 1 →
    ¬ a n ∣ (2 * n + 1) := by
  intro n hlo hhi h3 hsq hprev hgcd
  have hn : n = 221 ∨ n = 222 ∨ n = 223 ∨ n = 224 ∨ n = 225 ∨ n = 226 ∨ n = 227 ∨ n = 228 ∨ n = 229 ∨ n = 230 ∨ n = 231 ∨ n = 232 ∨ n = 233 ∨ n = 234 ∨ n = 235 ∨ n = 236 ∨ n = 237 ∨ n = 238 ∨ n = 239 ∨ n = 240 ∨ n = 241 ∨ n = 242 ∨ n = 243 ∨ n = 244 ∨ n = 245 ∨ n = 246 ∨ n = 247 ∨ n = 248 ∨ n = 249 ∨ n = 250 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ha : a 221 = 3 := by rfl
    rw [ha]
    exact (by decide : ¬ (3 ∣ 443))
  · have ha : a 222 = 2 := by rfl
    rw [ha] at h3
    exact False.elim ((by decide : ¬ (3 ≤ 2)) h3)
  · have ha : a 223 = 1 := by rfl
    rw [ha] at h3
    exact False.elim ((by decide : ¬ (3 ≤ 1)) h3)
  · have ha : a 224 = 0 := by rfl
    rw [ha] at h3
    exact False.elim ((by decide : ¬ (3 ≤ 0)) h3)
  · have ha : a 225 = 449 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (449 ^ 2 ≤ 451)) hsq)
  · have ha : a 226 = 448 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (448 ^ 2 ≤ 453)) hsq)
  · have ha : a 227 = 447 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (447 ^ 2 ≤ 455)) hsq)
  · have ha : a 228 = 446 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (446 ^ 2 ≤ 457)) hsq)
  · have ha : a 229 = 445 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (445 ^ 2 ≤ 459)) hsq)
  · have ha : a 230 = 444 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (444 ^ 2 ≤ 461)) hsq)
  · have ha : a 231 = 443 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (443 ^ 2 ≤ 463)) hsq)
  · have ha : a 232 = 442 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (442 ^ 2 ≤ 465)) hsq)
  · have ha : a 233 = 441 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (441 ^ 2 ≤ 467)) hsq)
  · have ha : a 234 = 440 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (440 ^ 2 ≤ 469)) hsq)
  · have ha : a 235 = 439 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (439 ^ 2 ≤ 471)) hsq)
  · have ha : a 236 = 438 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (438 ^ 2 ≤ 473)) hsq)
  · have ha : a 237 = 437 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (437 ^ 2 ≤ 475)) hsq)
  · have ha : a 238 = 418 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (418 ^ 2 ≤ 477)) hsq)
  · have ha : a 239 = 417 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (417 ^ 2 ≤ 479)) hsq)
  · have ha : a 240 = 416 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (416 ^ 2 ≤ 481)) hsq)
  · have ha : a 241 = 403 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (403 ^ 2 ≤ 483)) hsq)
  · have ha : a 242 = 402 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (402 ^ 2 ≤ 485)) hsq)
  · have ha : a 243 = 401 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (401 ^ 2 ≤ 487)) hsq)
  · have ha : a 244 = 400 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (400 ^ 2 ≤ 489)) hsq)
  · have ha : a 245 = 399 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (399 ^ 2 ≤ 491)) hsq)
  · have ha : a 246 = 398 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (398 ^ 2 ≤ 493)) hsq)
  · have ha : a 247 = 397 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (397 ^ 2 ≤ 495)) hsq)
  · have ha : a 248 = 396 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (396 ^ 2 ≤ 497)) hsq)
  · have ha : a 249 = 395 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (395 ^ 2 ≤ 499)) hsq)
  · have ha : a 250 = 394 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (394 ^ 2 ≤ 501)) hsq)

set_option maxRecDepth 10000 in
lemma block_251_280 : ∀ n : ℕ, 251 ≤ n → n ≤ 280 → 3 ≤ a n → a n ^ 2 ≤ 2 * n + 1 →
    a (n - 1) = a n + 1 → Nat.gcd (a (n - 1)) (2 * (n - 1) + 1) = 1 →
    ¬ a n ∣ (2 * n + 1) := by
  intro n hlo hhi h3 hsq hprev hgcd
  have hn : n = 251 ∨ n = 252 ∨ n = 253 ∨ n = 254 ∨ n = 255 ∨ n = 256 ∨ n = 257 ∨ n = 258 ∨ n = 259 ∨ n = 260 ∨ n = 261 ∨ n = 262 ∨ n = 263 ∨ n = 264 ∨ n = 265 ∨ n = 266 ∨ n = 267 ∨ n = 268 ∨ n = 269 ∨ n = 270 ∨ n = 271 ∨ n = 272 ∨ n = 273 ∨ n = 274 ∨ n = 275 ∨ n = 276 ∨ n = 277 ∨ n = 278 ∨ n = 279 ∨ n = 280 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ha : a 251 = 393 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (393 ^ 2 ≤ 503)) hsq)
  · have ha : a 252 = 392 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (392 ^ 2 ≤ 505)) hsq)
  · have ha : a 253 = 391 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (391 ^ 2 ≤ 507)) hsq)
  · have ha : a 254 = 390 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (390 ^ 2 ≤ 509)) hsq)
  · have ha : a 255 = 389 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (389 ^ 2 ≤ 511)) hsq)
  · have ha : a 256 = 388 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (388 ^ 2 ≤ 513)) hsq)
  · have ha : a 257 = 387 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (387 ^ 2 ≤ 515)) hsq)
  · have ha : a 258 = 386 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (386 ^ 2 ≤ 517)) hsq)
  · have ha : a 259 = 385 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (385 ^ 2 ≤ 519)) hsq)
  · have ha : a 260 = 384 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (384 ^ 2 ≤ 521)) hsq)
  · have ha : a 261 = 383 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (383 ^ 2 ≤ 523)) hsq)
  · have ha : a 262 = 382 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (382 ^ 2 ≤ 525)) hsq)
  · have ha : a 263 = 381 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (381 ^ 2 ≤ 527)) hsq)
  · have ha : a 264 = 380 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (380 ^ 2 ≤ 529)) hsq)
  · have ha : a 265 = 379 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (379 ^ 2 ≤ 531)) hsq)
  · have ha : a 266 = 378 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (378 ^ 2 ≤ 533)) hsq)
  · have ha : a 267 = 377 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (377 ^ 2 ≤ 535)) hsq)
  · have ha : a 268 = 376 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (376 ^ 2 ≤ 537)) hsq)
  · have ha : a 269 = 375 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (375 ^ 2 ≤ 539)) hsq)
  · have ha : a 270 = 374 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (374 ^ 2 ≤ 541)) hsq)
  · have ha : a 271 = 373 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (373 ^ 2 ≤ 543)) hsq)
  · have ha : a 272 = 372 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (372 ^ 2 ≤ 545)) hsq)
  · have ha : a 273 = 371 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (371 ^ 2 ≤ 547)) hsq)
  · have ha : a 274 = 370 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (370 ^ 2 ≤ 549)) hsq)
  · have ha : a 275 = 369 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (369 ^ 2 ≤ 551)) hsq)
  · have ha : a 276 = 368 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (368 ^ 2 ≤ 553)) hsq)
  · have ha : a 277 = 367 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (367 ^ 2 ≤ 555)) hsq)
  · have ha : a 278 = 366 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (366 ^ 2 ≤ 557)) hsq)
  · have ha : a 279 = 365 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (365 ^ 2 ≤ 559)) hsq)
  · have ha : a 280 = 364 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (364 ^ 2 ≤ 561)) hsq)

set_option maxRecDepth 10000 in
lemma block_281_310 : ∀ n : ℕ, 281 ≤ n → n ≤ 310 → 3 ≤ a n → a n ^ 2 ≤ 2 * n + 1 →
    a (n - 1) = a n + 1 → Nat.gcd (a (n - 1)) (2 * (n - 1) + 1) = 1 →
    ¬ a n ∣ (2 * n + 1) := by
  intro n hlo hhi h3 hsq hprev hgcd
  have hn : n = 281 ∨ n = 282 ∨ n = 283 ∨ n = 284 ∨ n = 285 ∨ n = 286 ∨ n = 287 ∨ n = 288 ∨ n = 289 ∨ n = 290 ∨ n = 291 ∨ n = 292 ∨ n = 293 ∨ n = 294 ∨ n = 295 ∨ n = 296 ∨ n = 297 ∨ n = 298 ∨ n = 299 ∨ n = 300 ∨ n = 301 ∨ n = 302 ∨ n = 303 ∨ n = 304 ∨ n = 305 ∨ n = 306 ∨ n = 307 ∨ n = 308 ∨ n = 309 ∨ n = 310 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ha : a 281 = 363 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (363 ^ 2 ≤ 563)) hsq)
  · have ha : a 282 = 362 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (362 ^ 2 ≤ 565)) hsq)
  · have ha : a 283 = 361 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (361 ^ 2 ≤ 567)) hsq)
  · have ha : a 284 = 360 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (360 ^ 2 ≤ 569)) hsq)
  · have ha : a 285 = 359 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (359 ^ 2 ≤ 571)) hsq)
  · have ha : a 286 = 358 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (358 ^ 2 ≤ 573)) hsq)
  · have ha : a 287 = 357 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (357 ^ 2 ≤ 575)) hsq)
  · have ha : a 288 = 356 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (356 ^ 2 ≤ 577)) hsq)
  · have ha : a 289 = 355 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (355 ^ 2 ≤ 579)) hsq)
  · have ha : a 290 = 354 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (354 ^ 2 ≤ 581)) hsq)
  · have ha : a 291 = 353 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (353 ^ 2 ≤ 583)) hsq)
  · have ha : a 292 = 352 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (352 ^ 2 ≤ 585)) hsq)
  · have ha : a 293 = 351 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (351 ^ 2 ≤ 587)) hsq)
  · have ha : a 294 = 350 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (350 ^ 2 ≤ 589)) hsq)
  · have ha : a 295 = 349 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (349 ^ 2 ≤ 591)) hsq)
  · have ha : a 296 = 348 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (348 ^ 2 ≤ 593)) hsq)
  · have ha : a 297 = 347 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (347 ^ 2 ≤ 595)) hsq)
  · have ha : a 298 = 346 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (346 ^ 2 ≤ 597)) hsq)
  · have ha : a 299 = 345 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (345 ^ 2 ≤ 599)) hsq)
  · have ha : a 300 = 344 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (344 ^ 2 ≤ 601)) hsq)
  · have ha : a 301 = 343 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (343 ^ 2 ≤ 603)) hsq)
  · have ha : a 302 = 342 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (342 ^ 2 ≤ 605)) hsq)
  · have ha : a 303 = 341 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (341 ^ 2 ≤ 607)) hsq)
  · have ha : a 304 = 340 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (340 ^ 2 ≤ 609)) hsq)
  · have ha : a 305 = 339 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (339 ^ 2 ≤ 611)) hsq)
  · have ha : a 306 = 338 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (338 ^ 2 ≤ 613)) hsq)
  · have ha : a 307 = 337 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (337 ^ 2 ≤ 615)) hsq)
  · have ha : a 308 = 336 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (336 ^ 2 ≤ 617)) hsq)
  · have ha : a 309 = 335 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (335 ^ 2 ≤ 619)) hsq)
  · have ha : a 310 = 334 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (334 ^ 2 ≤ 621)) hsq)

set_option maxRecDepth 10000 in
lemma block_311_340 : ∀ n : ℕ, 311 ≤ n → n ≤ 340 → 3 ≤ a n → a n ^ 2 ≤ 2 * n + 1 →
    a (n - 1) = a n + 1 → Nat.gcd (a (n - 1)) (2 * (n - 1) + 1) = 1 →
    ¬ a n ∣ (2 * n + 1) := by
  intro n hlo hhi h3 hsq hprev hgcd
  have hn : n = 311 ∨ n = 312 ∨ n = 313 ∨ n = 314 ∨ n = 315 ∨ n = 316 ∨ n = 317 ∨ n = 318 ∨ n = 319 ∨ n = 320 ∨ n = 321 ∨ n = 322 ∨ n = 323 ∨ n = 324 ∨ n = 325 ∨ n = 326 ∨ n = 327 ∨ n = 328 ∨ n = 329 ∨ n = 330 ∨ n = 331 ∨ n = 332 ∨ n = 333 ∨ n = 334 ∨ n = 335 ∨ n = 336 ∨ n = 337 ∨ n = 338 ∨ n = 339 ∨ n = 340 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ha : a 311 = 333 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (333 ^ 2 ≤ 623)) hsq)
  · have ha : a 312 = 332 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (332 ^ 2 ≤ 625)) hsq)
  · have ha : a 313 = 331 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (331 ^ 2 ≤ 627)) hsq)
  · have ha : a 314 = 330 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (330 ^ 2 ≤ 629)) hsq)
  · have ha : a 315 = 329 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (329 ^ 2 ≤ 631)) hsq)
  · have ha : a 316 = 328 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (328 ^ 2 ≤ 633)) hsq)
  · have ha : a 317 = 327 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (327 ^ 2 ≤ 635)) hsq)
  · have ha : a 318 = 326 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (326 ^ 2 ≤ 637)) hsq)
  · have ha : a 319 = 325 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (325 ^ 2 ≤ 639)) hsq)
  · have ha : a 320 = 324 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (324 ^ 2 ≤ 641)) hsq)
  · have ha : a 321 = 323 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (323 ^ 2 ≤ 643)) hsq)
  · have ha : a 322 = 322 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (322 ^ 2 ≤ 645)) hsq)
  · have ha : a 323 = 321 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (321 ^ 2 ≤ 647)) hsq)
  · have ha : a 324 = 320 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (320 ^ 2 ≤ 649)) hsq)
  · have ha : a 325 = 319 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (319 ^ 2 ≤ 651)) hsq)
  · have ha : a 326 = 318 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (318 ^ 2 ≤ 653)) hsq)
  · have ha : a 327 = 317 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (317 ^ 2 ≤ 655)) hsq)
  · have ha : a 328 = 316 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (316 ^ 2 ≤ 657)) hsq)
  · have ha : a 329 = 315 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (315 ^ 2 ≤ 659)) hsq)
  · have ha : a 330 = 314 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (314 ^ 2 ≤ 661)) hsq)
  · have ha : a 331 = 313 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (313 ^ 2 ≤ 663)) hsq)
  · have ha : a 332 = 312 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (312 ^ 2 ≤ 665)) hsq)
  · have ha : a 333 = 311 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (311 ^ 2 ≤ 667)) hsq)
  · have ha : a 334 = 310 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (310 ^ 2 ≤ 669)) hsq)
  · have ha : a 335 = 309 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (309 ^ 2 ≤ 671)) hsq)
  · have ha : a 336 = 308 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (308 ^ 2 ≤ 673)) hsq)
  · have ha : a 337 = 307 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (307 ^ 2 ≤ 675)) hsq)
  · have ha : a 338 = 306 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (306 ^ 2 ≤ 677)) hsq)
  · have ha : a 339 = 305 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (305 ^ 2 ≤ 679)) hsq)
  · have ha : a 340 = 304 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (304 ^ 2 ≤ 681)) hsq)

set_option maxRecDepth 10000 in
lemma block_341_370 : ∀ n : ℕ, 341 ≤ n → n ≤ 370 → 3 ≤ a n → a n ^ 2 ≤ 2 * n + 1 →
    a (n - 1) = a n + 1 → Nat.gcd (a (n - 1)) (2 * (n - 1) + 1) = 1 →
    ¬ a n ∣ (2 * n + 1) := by
  intro n hlo hhi h3 hsq hprev hgcd
  have hn : n = 341 ∨ n = 342 ∨ n = 343 ∨ n = 344 ∨ n = 345 ∨ n = 346 ∨ n = 347 ∨ n = 348 ∨ n = 349 ∨ n = 350 ∨ n = 351 ∨ n = 352 ∨ n = 353 ∨ n = 354 ∨ n = 355 ∨ n = 356 ∨ n = 357 ∨ n = 358 ∨ n = 359 ∨ n = 360 ∨ n = 361 ∨ n = 362 ∨ n = 363 ∨ n = 364 ∨ n = 365 ∨ n = 366 ∨ n = 367 ∨ n = 368 ∨ n = 369 ∨ n = 370 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ha : a 341 = 303 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (303 ^ 2 ≤ 683)) hsq)
  · have ha : a 342 = 302 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (302 ^ 2 ≤ 685)) hsq)
  · have ha : a 343 = 301 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (301 ^ 2 ≤ 687)) hsq)
  · have ha : a 344 = 300 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (300 ^ 2 ≤ 689)) hsq)
  · have ha : a 345 = 299 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (299 ^ 2 ≤ 691)) hsq)
  · have ha : a 346 = 298 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (298 ^ 2 ≤ 693)) hsq)
  · have ha : a 347 = 297 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (297 ^ 2 ≤ 695)) hsq)
  · have ha : a 348 = 296 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (296 ^ 2 ≤ 697)) hsq)
  · have ha : a 349 = 295 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (295 ^ 2 ≤ 699)) hsq)
  · have ha : a 350 = 294 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (294 ^ 2 ≤ 701)) hsq)
  · have ha : a 351 = 293 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (293 ^ 2 ≤ 703)) hsq)
  · have ha : a 352 = 292 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (292 ^ 2 ≤ 705)) hsq)
  · have ha : a 353 = 291 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (291 ^ 2 ≤ 707)) hsq)
  · have ha : a 354 = 290 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (290 ^ 2 ≤ 709)) hsq)
  · have ha : a 355 = 289 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (289 ^ 2 ≤ 711)) hsq)
  · have ha : a 356 = 288 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (288 ^ 2 ≤ 713)) hsq)
  · have ha : a 357 = 287 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (287 ^ 2 ≤ 715)) hsq)
  · have ha : a 358 = 286 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (286 ^ 2 ≤ 717)) hsq)
  · have ha : a 359 = 285 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (285 ^ 2 ≤ 719)) hsq)
  · have ha : a 360 = 284 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (284 ^ 2 ≤ 721)) hsq)
  · have ha : a 361 = 283 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (283 ^ 2 ≤ 723)) hsq)
  · have ha : a 362 = 282 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (282 ^ 2 ≤ 725)) hsq)
  · have ha : a 363 = 281 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (281 ^ 2 ≤ 727)) hsq)
  · have ha : a 364 = 280 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (280 ^ 2 ≤ 729)) hsq)
  · have ha : a 365 = 279 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (279 ^ 2 ≤ 731)) hsq)
  · have ha : a 366 = 278 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (278 ^ 2 ≤ 733)) hsq)
  · have ha : a 367 = 277 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (277 ^ 2 ≤ 735)) hsq)
  · have ha : a 368 = 276 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (276 ^ 2 ≤ 737)) hsq)
  · have ha : a 369 = 275 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (275 ^ 2 ≤ 739)) hsq)
  · have ha : a 370 = 274 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (274 ^ 2 ≤ 741)) hsq)

set_option maxRecDepth 10000 in
lemma block_371_400 : ∀ n : ℕ, 371 ≤ n → n ≤ 400 → 3 ≤ a n → a n ^ 2 ≤ 2 * n + 1 →
    a (n - 1) = a n + 1 → Nat.gcd (a (n - 1)) (2 * (n - 1) + 1) = 1 →
    ¬ a n ∣ (2 * n + 1) := by
  intro n hlo hhi h3 hsq hprev hgcd
  have hn : n = 371 ∨ n = 372 ∨ n = 373 ∨ n = 374 ∨ n = 375 ∨ n = 376 ∨ n = 377 ∨ n = 378 ∨ n = 379 ∨ n = 380 ∨ n = 381 ∨ n = 382 ∨ n = 383 ∨ n = 384 ∨ n = 385 ∨ n = 386 ∨ n = 387 ∨ n = 388 ∨ n = 389 ∨ n = 390 ∨ n = 391 ∨ n = 392 ∨ n = 393 ∨ n = 394 ∨ n = 395 ∨ n = 396 ∨ n = 397 ∨ n = 398 ∨ n = 399 ∨ n = 400 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ha : a 371 = 273 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (273 ^ 2 ≤ 743)) hsq)
  · have ha : a 372 = 272 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (272 ^ 2 ≤ 745)) hsq)
  · have ha : a 373 = 271 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (271 ^ 2 ≤ 747)) hsq)
  · have ha : a 374 = 270 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (270 ^ 2 ≤ 749)) hsq)
  · have ha : a 375 = 269 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (269 ^ 2 ≤ 751)) hsq)
  · have ha : a 376 = 268 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (268 ^ 2 ≤ 753)) hsq)
  · have ha : a 377 = 267 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (267 ^ 2 ≤ 755)) hsq)
  · have ha : a 378 = 266 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (266 ^ 2 ≤ 757)) hsq)
  · have ha : a 379 = 265 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (265 ^ 2 ≤ 759)) hsq)
  · have ha : a 380 = 264 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (264 ^ 2 ≤ 761)) hsq)
  · have ha : a 381 = 263 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (263 ^ 2 ≤ 763)) hsq)
  · have ha : a 382 = 262 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (262 ^ 2 ≤ 765)) hsq)
  · have ha : a 383 = 261 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (261 ^ 2 ≤ 767)) hsq)
  · have ha : a 384 = 260 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (260 ^ 2 ≤ 769)) hsq)
  · have ha : a 385 = 259 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (259 ^ 2 ≤ 771)) hsq)
  · have ha : a 386 = 258 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (258 ^ 2 ≤ 773)) hsq)
  · have ha : a 387 = 257 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (257 ^ 2 ≤ 775)) hsq)
  · have ha : a 388 = 256 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (256 ^ 2 ≤ 777)) hsq)
  · have ha : a 389 = 255 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (255 ^ 2 ≤ 779)) hsq)
  · have ha : a 390 = 254 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (254 ^ 2 ≤ 781)) hsq)
  · have ha : a 391 = 253 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (253 ^ 2 ≤ 783)) hsq)
  · have ha : a 392 = 252 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (252 ^ 2 ≤ 785)) hsq)
  · have ha : a 393 = 251 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (251 ^ 2 ≤ 787)) hsq)
  · have ha : a 394 = 250 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (250 ^ 2 ≤ 789)) hsq)
  · have ha : a 395 = 249 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (249 ^ 2 ≤ 791)) hsq)
  · have ha : a 396 = 248 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (248 ^ 2 ≤ 793)) hsq)
  · have ha : a 397 = 247 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (247 ^ 2 ≤ 795)) hsq)
  · have ha : a 398 = 246 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (246 ^ 2 ≤ 797)) hsq)
  · have ha : a 399 = 245 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (245 ^ 2 ≤ 799)) hsq)
  · have ha : a 400 = 244 := by rfl
    rw [ha] at hsq
    exact False.elim ((by decide : ¬ (244 ^ 2 ≤ 801)) hsq)

theorem OMA.solution : OMA.R_oeis_a261302_R2_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a261302_R2_H2_R1_H1_R1.H1
  intro n h100 h400 h3 hsq hprev hgcd
  by_cases h130 : n ≤ 130
  · exact block_101_130 n (by omega) h130 h3 hsq hprev hgcd
  · by_cases h160 : n ≤ 160
    · exact block_131_160 n (by omega) h160 h3 hsq hprev hgcd
    · by_cases h190 : n ≤ 190
      · exact block_161_190 n (by omega) h190 h3 hsq hprev hgcd
      · by_cases h220 : n ≤ 220
        · exact block_191_220 n (by omega) h220 h3 hsq hprev hgcd
        · by_cases h250 : n ≤ 250
          · exact block_221_250 n (by omega) h250 h3 hsq hprev hgcd
          · by_cases h280 : n ≤ 280
            · exact block_251_280 n (by omega) h280 h3 hsq hprev hgcd
            · by_cases h310 : n ≤ 310
              · exact block_281_310 n (by omega) h310 h3 hsq hprev hgcd
              · by_cases h340 : n ≤ 340
                · exact block_311_340 n (by omega) h340 h3 hsq hprev hgcd
                · by_cases h370 : n ≤ 370
                  · exact block_341_370 n (by omega) h370 h3 hsq hprev hgcd
                  · exact block_371_400 n (by omega) h400 h3 hsq hprev hgcd
