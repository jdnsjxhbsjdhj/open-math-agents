import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R2_H2_R2

open Finset

private def trial (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 10201) &&
    (List.range 99).all fun i => decide (i + 2 = p ∨ p % (i + 2) ≠ 0)

private theorem trial_sound (p : ℕ) (h : trial p = true) : p.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, ?_⟩
  intro m hm hs hd
  have hu : p.sqrt < 101 := Nat.sqrt_lt.mpr h.1.2
  have he := h.2 (m - 2) (by omega)
  rw [Nat.sub_add_cancel hm] at he
  have hl := hs.trans_lt (Nat.sqrt_lt_self h.1.1)
  exact he.resolve_left hl.ne (Nat.mod_eq_zero_of_dvd hd)

-- Each prime p covers all remaining starting points through p.
private def covers (b a : ℕ) : List ℕ → Bool
  | [] => decide (b < a)
  | p :: ps => decide (p ≤ a + 39) && trial p && covers b (p + 1) ps

private theorem covers_sound (ps : List ℕ) (a b : ℕ) (h : covers b a ps = true)
    (n : ℕ) (ha : a ≤ n) (hn : n ≤ b) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  induction ps generalizing a with
  | nil =>
    simp only [covers, decide_eq_true_eq] at h
    omega
  | cons p ps ih =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hp : n ≤ p
    · exact ⟨p, mem_Icc.mpr ⟨hp, h.1.1.trans (Nat.add_le_add_right ha 39)⟩, trial_sound p h.1.2⟩
    · exact ih (p + 1) h.2 (by omega)

private theorem block0 (n : ℕ) (ha : 0 ≤ n) (hb : n ≤ 601) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [37, 73, 113, 151, 191, 229, 269, 307, 347, 383, 421, 461, 499, 523, 563, 601] 0 601 _ n ha hb
  decide +kernel

private theorem block16 (n : ℕ) (ha : 602 ≤ n) (hb : n ≤ 1163) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [641, 677, 709, 743, 773, 811, 839, 877, 911, 947, 983, 1021, 1061, 1097, 1129, 1163] 602 1163 _ n ha hb
  decide +kernel

private theorem block32 (n : ℕ) (ha : 1164 ≤ n) (hb : n ≤ 1733) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [1201, 1237, 1277, 1307, 1327, 1367, 1399, 1439, 1471, 1511, 1549, 1583, 1621, 1657, 1697, 1733] 1164 1733 _ n ha hb
  decide +kernel

private theorem block48 (n : ℕ) (ha : 1734 ≤ n) (hb : n ≤ 2251) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [1759, 1789, 1823, 1861, 1901, 1933, 1973, 2011, 2039, 2069, 2099, 2137, 2161, 2179, 2213, 2251] 1734 2251 _ n ha hb
  decide +kernel

private theorem block64 (n : ℕ) (ha : 2252 ≤ n) (hb : n ≤ 2803) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [2287, 2311, 2351, 2389, 2423, 2459, 2477, 2503, 2543, 2579, 2617, 2657, 2693, 2731, 2767, 2803] 2252 2803 _ n ha hb
  decide +kernel

private theorem block80 (n : ℕ) (ha : 2804 ≤ n) (hb : n ≤ 3331) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [2843, 2879, 2917, 2957, 2971, 3011, 3049, 3089, 3121, 3137, 3169, 3209, 3229, 3259, 3299, 3331] 2804 3331 _ n ha hb
  decide +kernel

private theorem block96 (n : ℕ) (ha : 3332 ≤ n) (hb : n ≤ 3863) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [3371, 3407, 3433, 3469, 3499, 3539, 3571, 3607, 3643, 3677, 3709, 3739, 3779, 3803, 3833, 3863] 3332 3863 _ n ha hb
  decide +kernel

private theorem block112 (n : ℕ) (ha : 3864 ≤ n) (hb : n ≤ 4397) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [3889, 3929, 3967, 4007, 4027, 4057, 4093, 4133, 4159, 4177, 4217, 4253, 4289, 4327, 4363, 4397] 3864 4397 _ n ha hb
  decide +kernel

private theorem block128 (n : ℕ) (ha : 4398 ≤ n) (hb : n ≤ 4943) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [4423, 4463, 4493, 4523, 4561, 4597, 4637, 4673, 4703, 4733, 4759, 4799, 4831, 4871, 4909, 4943] 4398 4943 _ n ha hb
  decide +kernel

private theorem block144 (n : ℕ) (ha : 4944 ≤ n) (hb : n ≤ 5483) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [4973, 5011, 5051, 5087, 5119, 5153, 5189, 5227, 5261, 5297, 5333, 5351, 5387, 5419, 5449, 5483] 4944 5483 _ n ha hb
  decide +kernel

private theorem block160 (n : ℕ) (ha : 5484 ≤ n) (hb : n ≤ 6011) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [5521, 5557, 5591, 5623, 5659, 5693, 5717, 5749, 5783, 5821, 5861, 5897, 5927, 5953, 5987, 6011] 5484 6011 _ n ha hb
  decide +kernel

private theorem block176 (n : ℕ) (ha : 6012 ≤ n) (hb : n ≤ 6569) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [6047, 6079, 6113, 6151, 6173, 6211, 6247, 6287, 6323, 6361, 6397, 6427, 6451, 6491, 6529, 6569] 6012 6569 _ n ha hb
  decide +kernel

private theorem block192 (n : ℕ) (ha : 6570 ≤ n) (hb : n ≤ 7109) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [6607, 6637, 6673, 6709, 6737, 6763, 6803, 6841, 6871, 6911, 6949, 6983, 7019, 7057, 7079, 7109] 6570 7109 _ n ha hb
  decide +kernel

private theorem block208 (n : ℕ) (ha : 7110 ≤ n) (hb : n ≤ 7607) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [7129, 7159, 7193, 7229, 7253, 7283, 7321, 7351, 7369, 7393, 7433, 7459, 7499, 7537, 7577, 7607] 7110 7607 _ n ha hb
  decide +kernel

private theorem block224 (n : ℕ) (ha : 7608 ≤ n) (hb : n ≤ 8161) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [7643, 7681, 7717, 7757, 7793, 7829, 7867, 7907, 7937, 7963, 7993, 8017, 8053, 8093, 8123, 8161] 7608 8161 _ n ha hb
  decide +kernel

private theorem block240 (n : ℕ) (ha : 8162 ≤ n) (hb : n ≤ 8719) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [8191, 8231, 8269, 8297, 8329, 8369, 8389, 8429, 8467, 8501, 8539, 8573, 8609, 8647, 8681, 8719] 8162 8719 _ n ha hb
  decide +kernel

private theorem block256 (n : ℕ) (ha : 8720 ≤ n) (hb : n ≤ 9281) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [8753, 8783, 8821, 8861, 8893, 8933, 8971, 9011, 9049, 9067, 9103, 9137, 9173, 9209, 9241, 9281] 8720 9281 _ n ha hb
  decide +kernel

private theorem block272 (n : ℕ) (ha : 9282 ≤ n) (hb : n ≤ 9839) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [9319, 9349, 9377, 9413, 9439, 9479, 9511, 9551, 9587, 9623, 9661, 9697, 9733, 9769, 9803, 9839] 9282 9839 _ n ha hb
  decide +kernel

private theorem block288 (n : ℕ) (ha : 9840 ≤ n) (hb : n ≤ 10009) :
    ∃ p ∈ Icc n (n + 39), p.Prime := by
  apply covers_sound [9871, 9907, 9941, 9973, 10009] 9840 10009 _ n ha hb
  decide +kernel

theorem OMA.solution : OMA.R_Erdos931_erdos_931_variants_exists_prime_R2_H2_R2.H1 := by
  intro n hn
  by_cases h0 : n ≤ 601
  · exact block0 n (by omega) h0
  by_cases h16 : n ≤ 1163
  · exact block16 n (by omega) h16
  by_cases h32 : n ≤ 1733
  · exact block32 n (by omega) h32
  by_cases h48 : n ≤ 2251
  · exact block48 n (by omega) h48
  by_cases h64 : n ≤ 2803
  · exact block64 n (by omega) h64
  by_cases h80 : n ≤ 3331
  · exact block80 n (by omega) h80
  by_cases h96 : n ≤ 3863
  · exact block96 n (by omega) h96
  by_cases h112 : n ≤ 4397
  · exact block112 n (by omega) h112
  by_cases h128 : n ≤ 4943
  · exact block128 n (by omega) h128
  by_cases h144 : n ≤ 5483
  · exact block144 n (by omega) h144
  by_cases h160 : n ≤ 6011
  · exact block160 n (by omega) h160
  by_cases h176 : n ≤ 6569
  · exact block176 n (by omega) h176
  by_cases h192 : n ≤ 7109
  · exact block192 n (by omega) h192
  by_cases h208 : n ≤ 7607
  · exact block208 n (by omega) h208
  by_cases h224 : n ≤ 8161
  · exact block224 n (by omega) h224
  by_cases h240 : n ≤ 8719
  · exact block240 n (by omega) h240
  by_cases h256 : n ≤ 9281
  · exact block256 n (by omega) h256
  by_cases h272 : n ≤ 9839
  · exact block272 n (by omega) h272
  exact block288 n (by omega) (by omega)
