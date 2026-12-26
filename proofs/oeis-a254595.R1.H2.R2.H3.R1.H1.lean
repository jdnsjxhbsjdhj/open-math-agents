import OMAReductions.R_oeis_a254595_R1_H2_R2_H3_R1

-- Step oeis-a254595.R1.H2.R2.H3.R1.H1: hypothesis H1 of reduction oeis-a254595.R1.H2.R2.H3.R1
-- Credit: @mattdax

/-!
For 101 through 400, choose witnesses in the two required congruence
classes by checking a single packed product. The three generating polynomials
record x(x+1), y(3y+1)/2 and (z+1)(3z+2)/2. Lifting a triple to
(2x+1,6y+1,6z+5) converts these exponents to the given quadratic form.
The shift in the third summand includes the case of last coordinate five.
-/

-- Credit: @lastguru-net for the packed product and sparse coefficient lemmas of A254617.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/230270 (via LTS Wiki)
-- The quadratic summands, cropped ranges, lookup certificate and congruences
-- below are adapted to A254595.
namespace PentagonalBounds

open Finset

private abbrev width := 28
private abbrev radix := 2 ^ width
private abbrev limit := 250000

private def tri (i : ℕ) := i * (i + 1)
private def pentPlus (i : ℕ) := i * (3 * i + 1) / 2
private def pentMinus (i : ℕ) := (i + 1) * (3 * i + 2) / 2

-- A balanced dyadic tree evaluates the sparse base-2^28 polynomial.
private def pack (pos digit : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => digit i
  | k + 1 =>
    let j := i + 2 ^ k
    pack pos digit i k + (pack pos digit j k <<< (width * (pos j - pos i)))

private def encode (pos digit : ℕ → ℕ) (k : ℕ) : ℕ :=
  pack pos digit 0 k <<< (width * pos 0)

private def input (pos : ℕ → ℕ) : ℕ := encode pos (fun i => if pos i ≤ limit then 1 else 0) 9

private def product : ℕ := input tri * input pentPlus * input pentMinus
private theorem shift_eq (a n : ℕ) : a <<< (width * n) = a * radix ^ n := by
  rw [Nat.shiftLeft_eq, pow_mul]

private theorem pack_eq {f : ℕ → ℕ} (h : Monotone f) (d : ℕ → ℕ) (i k : ℕ) :
    pack f d i k = ∑ j ∈ range (2 ^ k), d (i + j) * radix ^ (f (i + j) - f i) := by
  induction k generalizing i with
  | zero => simp [pack]
  | succ k ih =>
    simp only [pack, ih, shift_eq]
    rw [pow_succ, Nat.mul_two, sum_range_add, sum_mul]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [mul_assoc, ← pow_add]
    simp only [← Nat.add_assoc]
    congr 2
    have hb := h (Nat.le_add_right i (2 ^ k))
    have hc := h (Nat.le_add_right (i + 2 ^ k) j)
    omega

private theorem encode_eq {f : ℕ → ℕ} (h : Monotone f) (d : ℕ → ℕ) (k : ℕ) :
    encode f d k = ∑ i ∈ range (2 ^ k), d i * radix ^ f i := by
  rw [encode, shift_eq, pack_eq h, sum_mul]
  apply sum_congr rfl
  intro i hi
  simp only [zero_add, mul_assoc, ← pow_add]
  rw [Nat.sub_add_cancel (h (Nat.zero_le i))]

private def crop (f : ℕ → ℕ) : Finset ℕ := (range (2 ^ 9)).filter (fun i => f i ≤ limit)

private theorem input_eq {f : ℕ → ℕ} (h : Monotone f) :
    input f = ∑ i ∈ crop f, radix ^ f i := by
  rw [input, encode_eq h, crop, sum_filter]
  apply sum_congr rfl
  intro i hi
  split_ifs <;> simp

private theorem monoTri : Monotone tri := by
  intro i j h
  exact Nat.mul_le_mul h (by omega)

private theorem monoPlus : Monotone pentPlus := by
  intro i j h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

private theorem monoMinus : Monotone pentMinus := by
  intro i j h
  exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))

private def triples : Finset (ℕ × ℕ × ℕ) := crop tri ×ˢ (crop pentPlus ×ˢ crop pentMinus)

private def exponent (p : ℕ × ℕ × ℕ) := tri p.1 + pentPlus p.2.1 + pentMinus p.2.2

private theorem mul_three_sums (s t u : Finset ℕ) (f g h : ℕ → ℕ) :
    ((∑ i ∈ s, radix ^ f i) * (∑ i ∈ t, radix ^ g i)) * (∑ i ∈ u, radix ^ h i) =
      ∑ p ∈ s ×ˢ (t ×ˢ u), radix ^ (f p.1 + g p.2.1 + h p.2.2) := by
  rw [sum_mul]
  simp only [sum_product, sum_mul, mul_assoc]
  apply sum_congr rfl
  intro i hi
  simp only [mul_sum]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro k hk
  simp only [← pow_add, Nat.add_assoc]

private theorem product_eq : product = ∑ p ∈ triples, radix ^ exponent p :=
  (congrArg₂ (· * ·) (congrArg₂ (· * ·) (input_eq monoTri) (input_eq monoPlus))
    (input_eq monoMinus)).trans (mul_three_sums _ _ _ tri pentPlus pentMinus)

private theorem small_crop (f : ℕ → ℕ) : (crop f).card ≤ 2 ^ 9 := by
  simpa only [crop, card_range] using card_filter_le (s := range (2 ^ 9)) (p := fun i => f i ≤ limit)

private theorem small_triples : triples.card < radix :=
  ((card_product (crop tri) (crop pentPlus ×ˢ crop pentMinus)).trans
    (congrArg ((crop tri).card * ·) (card_product (crop pentPlus) (crop pentMinus)))).trans_lt
    ((Nat.mul_le_mul (small_crop tri)
      (Nat.mul_le_mul (small_crop pentPlus) (small_crop pentMinus))).trans_lt (by decide))

private def read (a k : ℕ) : ℕ := a / radix ^ k % radix

private theorem read_land (a b k : ℕ) : read (a &&& b) k = read a k &&& read b k := by
  simp only [read, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

private theorem read_parts {lo mid hi k : ℕ} (hl : lo < radix ^ k) (hm : mid < radix) :
    read (lo + radix ^ k * (mid + radix * hi)) k = mid := by
  rw [read, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

private theorem read_sum {α : Type*} (s : Finset α) (f d : α → ℕ) (k : ℕ)
    (hl : (∑ i ∈ s.filter (fun i => f i < k), d i * radix ^ f i) < radix ^ k)
    (hm : (∑ i ∈ s.filter (fun i => f i = k), d i) < radix) :
    read (∑ i ∈ s, d i * radix ^ f i) k = ∑ i ∈ s.filter (fun i => f i = k), d i := by
  let hi := ∑ i ∈ s.filter (fun i => k < f i), d i * radix ^ (f i - (k + 1))
  have he : (∑ i ∈ s, d i * radix ^ f i) =
      (∑ i ∈ s.filter (fun i => f i < k), d i * radix ^ f i) + radix ^ k *
        ((∑ i ∈ s.filter (fun i => f i = k), d i) + radix * hi) := by
    dsimp only [hi]
    simp only [sum_filter, mul_add, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rcases lt_trichotomy (f i) k with h | h | h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · simp [h, mul_comm]
    · simp only [h, h.ne', not_lt_of_ge h.le, if_false, if_true, mul_zero, zero_add]
      rw [← mul_assoc (radix ^ k), ← pow_succ]
      calc
        d i * radix ^ f i = d i * radix ^ ((k + 1) + (f i - (k + 1))) :=
          congrArg (fun e => d i * radix ^ e) (Nat.add_sub_of_le h).symm
        _ = _ := by rw [pow_add]; ac_rfl
  rw [he]
  exact read_parts hl hm

private theorem read_simple {α : Type*} (s : Finset α) (f : α → ℕ) (hcard : s.card < radix)
    (m : ℕ) : read (∑ i ∈ s, radix ^ f i) m = (s.filter (fun p => f p = m)).card := by
  have hm : (∑ i ∈ s.filter (fun i => f i = m), 1) < radix := by
    simpa using (card_filter_le _ _).trans_lt hcard
  have hlo : (∑ i ∈ s.filter (fun i => f i < m), 1 * radix ^ f i) < radix ^ m := by
    cases m with
    | zero => simp
    | succ k =>
      let low := s.filter (fun i => f i < k + 1)
      have hb : ∀ i ∈ low, 1 * radix ^ f i ≤ radix ^ k := by
        intro i hi
        rw [one_mul]
        have hh : f i < k + 1 := (mem_filter.mp hi).2
        exact Nat.pow_le_pow_right (by decide : 0 < radix) (Nat.le_of_lt_succ hh)
      calc
        _ ≤ ∑ _ ∈ low, radix ^ k := sum_le_sum hb
        _ = low.card * radix ^ k := by simp
        _ < radix ^ (k + 1) := by
          rw [pow_succ, mul_comm (radix ^ k)]
          exact Nat.mul_lt_mul_of_pos_right ((card_filter_le _ _).trans_lt hcard) (by positivity)
  simpa using read_sum s f (fun _ => 1) m hlo hm

private theorem read_product (m : ℕ) :
    read product m = (triples.filter (fun p => exponent p = m)).card :=
  (congrArg (fun z => read z m) product_eq).trans (read_simple triples exponent small_triples m)

-- Witness positions in increasing order, their counts and the inverse lookup.
private def positions0 : Array ℕ := #[
  14089, 14544, 15974, 16429, 16962, 17859, 18457, 18522, 19237, 19952, 20277, 21057, 21707, 22058, 22149, 22162,
  22409, 23514, 24424, 24697, 25139, 25152, 25347, 26257, 26439, 26608, 27284, 27349, 28142, 28337, 28649, 28714,
  29247, 29429, 29559, 29884, 30014, 30287, 30352, 30534, 31782, 32107, 32432, 33017, 33069, 33524, 34447, 34902
]

private def positions1 : Array ℕ := #[
  34928, 35292, 35994, 37112, 37294, 37359, 37723, 38022, 38347, 38997, 39608, 40167, 40258, 42442, 42819, 42832,
  43274, 43937, 44067, 44119, 44457, 45029, 46004, 47122, 47577, 47824, 48084, 48734, 49449, 49462, 49579, 50008,
  50307, 51282, 51308, 51724, 52452, 52764, 52894, 53167, 54454, 55299, 55949, 56807, 57132, 58224, 58744, 58952
]

private def positions2 : Array ℕ := #[
  59277, 59459, 60837, 60954, 61097, 61474, 62189, 62839, 63099, 63177, 63814, 64139, 64477, 65049, 65322, 66024,
  66193, 66752, 69469, 69482, 70002, 70392, 70964, 71757, 72394, 72602, 73239, 74149, 74487, 75397, 76749, 76762,
  77308, 77477, 79154, 79609, 80064, 80207, 82222, 82612, 82924, 83158, 83769, 84159, 84302, 85927, 87162, 87344
]

private def positions3 : Array ℕ := #[
  88072, 88579, 89229, 89983, 91049, 93129, 94169, 94767, 95807, 95989, 96054, 97497, 99174, 99512, 100227, 100682,
  101137, 101514, 101774, 102333, 102502, 104049, 104179, 105089, 105232, 107637, 108183, 109184, 110458, 111004, 112369, 112499,
  112577, 113097, 114332, 114514, 114787, 115099, 116529, 116802, 117192, 117244, 117517, 117608, 117647, 118622, 119519, 119792
]

private def positions4 : Array ℕ := #[
  121339, 122197, 122249, 122379, 122444, 123107, 123614, 126812, 129022, 129542, 130114, 131622, 131804, 132454, 133533, 134534,
  134547, 135262, 136172, 136757, 139032, 139552, 140267, 141554, 141827, 142217, 142269, 142399, 142672, 143179, 144219, 146039,
  146637, 147222, 147274, 148899, 150992, 151564, 151837, 152227, 152552, 153007, 153683, 154372, 154567, 155659, 156504, 158324
]

private def positions5 : Array ℕ := #[
  160482, 161197, 162692, 164564, 164694, 165422, 165929, 166579, 166657, 168672, 169127, 171389, 173664, 175289, 175432, 177252,
  179397, 181074, 182504, 183219, 184584, 184714, 186859, 187392, 187587, 191942, 192267, 192319, 193229, 194269, 194594, 194867,
  196232, 197974, 198312, 199157, 199417, 199729, 200327, 200704, 201237, 201874, 202459, 202524, 205319, 205332, 205462, 208712
]

private def positions6 : Array ℕ := #[
  210337, 211104, 215992, 216252, 219892, 220477, 225183, 231644, 235089, 236558, 239457, 240497
]

private def positions : Array (Array ℕ) := #[
  positions0, positions1, positions2, positions3, positions4, positions5, positions6
]

private def counts0 : Array ℕ := #[
  101, 109, 113, 103, 104, 105, 106, 124, 115, 102, 117, 121, 112, 111, 123, 108,
  118, 129, 132, 128, 116, 120, 107, 114, 130, 119, 143, 134, 133, 110, 126, 122,
  138, 147, 141, 140, 135, 152, 131, 165, 136, 159, 156, 180, 144, 127, 146, 125
]

private def counts1 : Array ℕ := #[
  145, 154, 157, 164, 172, 161, 137, 169, 160, 151, 139, 188, 150, 182, 148, 149,
  155, 186, 142, 153, 158, 167, 171, 184, 175, 191, 178, 202, 163, 176, 206, 193,
  177, 187, 173, 174, 170, 183, 166, 181, 197, 162, 199, 213, 185, 168, 195, 234
]

private def counts2 : Array ℕ := #[
  212, 207, 205, 222, 179, 194, 211, 221, 192, 190, 204, 198, 210, 189, 224, 254,
  200, 239, 208, 236, 203, 232, 216, 209, 217, 223, 201, 225, 230, 226, 214, 249,
  196, 219, 266, 259, 227, 218, 215, 228, 220, 238, 229, 280, 256, 250, 257, 231
]

private def counts3 : Array ℕ := #[
  237, 243, 244, 270, 252, 273, 242, 255, 241, 275, 260, 272, 245, 282, 235, 233,
  251, 265, 277, 246, 267, 248, 278, 298, 263, 285, 279, 261, 264, 240, 284, 274,
  247, 311, 281, 296, 258, 253, 303, 283, 286, 323, 297, 276, 344, 316, 299, 290
]

private def counts4 : Array ℕ := #[
  301, 269, 292, 268, 295, 312, 271, 322, 288, 325, 315, 262, 300, 307, 289, 354,
  337, 326, 314, 287, 291, 294, 320, 313, 317, 293, 329, 360, 304, 319, 310, 308,
  306, 318, 340, 302, 328, 345, 332, 370, 327, 324, 350, 333, 343, 331, 351, 309
]

private def counts5 : Array ℕ := #[
  374, 353, 342, 356, 348, 383, 305, 359, 321, 385, 371, 368, 364, 349, 330, 357,
  376, 347, 334, 394, 392, 341, 389, 339, 399, 363, 352, 388, 398, 358, 346, 335,
  381, 362, 390, 365, 382, 396, 336, 355, 372, 366, 367, 373, 378, 384, 361, 375
]

private def counts6 : Array ℕ := #[
  338, 377, 369, 400, 395, 380, 379, 397, 391, 387, 386, 393
]

private def counts : Array (Array ℕ) := #[
  counts0, counts1, counts2, counts3, counts4, counts5, counts6
]

private def seek0 : Array ℕ := #[
  0, 9, 3, 4, 5, 6, 22, 15, 1, 29, 13, 12, 2, 23, 8, 20,
  10, 16, 25, 21, 11, 31, 14, 7, 47, 30, 45, 19, 17, 24, 38, 18,
  28, 27, 36, 40, 54, 32, 58, 35, 34, 66, 26, 44, 48, 46, 33, 62
]

private def seek1 : Array ℕ := #[
  63, 60, 57, 37, 67, 49, 64, 42, 50, 68, 41, 56, 53, 89, 76, 51,
  39, 86, 69, 93, 55, 84, 70, 52, 82, 83, 72, 77, 80, 74, 100, 43,
  87, 61, 85, 71, 92, 65, 81, 59, 109, 105, 73, 104, 79, 101, 94, 128
]

private def seek2 : Array ℕ := #[
  88, 107, 90, 112, 122, 75, 116, 106, 98, 78, 97, 114, 119, 108, 102, 96,
  91, 126, 134, 118, 120, 133, 129, 136, 103, 99, 121, 110, 123, 125, 132, 135,
  138, 124, 143, 117, 159, 95, 158, 115, 144, 137, 113, 173, 152, 150, 145, 146
]

private def seek3 : Array ℕ := #[
  156, 163, 176, 165, 127, 141, 160, 148, 181, 111, 151, 140, 142, 180, 131, 154,
  171, 203, 168, 172, 161, 130, 164, 195, 193, 147, 198, 155, 149, 175, 153, 187,
  162, 166, 170, 139, 178, 157, 183, 174, 169, 184, 211, 200, 206, 191, 212, 194
]

private def seek4 : Array ℕ := #[
  217, 213, 196, 179, 186, 167, 190, 204, 192, 227, 182, 220, 246, 224, 205, 223,
  239, 222, 177, 197, 215, 210, 202, 189, 216, 225, 221, 214, 248, 199, 185, 233,
  201, 209, 232, 228, 218, 254, 237, 230, 235, 258, 271, 278, 208, 288, 263, 226
]

private def seek5 : Array ℕ := #[
  261, 242, 236, 188, 229, 270, 257, 244, 253, 234, 238, 266, 241, 207, 279, 243,
  255, 269, 247, 219, 286, 273, 265, 252, 275, 281, 282, 251, 290, 231, 250, 280,
  283, 240, 287, 256, 289, 284, 294, 293, 272, 276, 245, 285, 249, 298, 297, 267
]

private def seek6 : Array ℕ := #[
  262, 274, 296, 260, 299, 259, 292, 277, 295, 268, 264, 291
]

private def seek : Array (Array ℕ) := #[
  seek0, seek1, seek2, seek3, seek4, seek5, seek6
]

private def entries := 300
private def get (xs : Array (Array ℕ)) (i fallback : ℕ) : ℕ :=
  (xs.getD (i / 48) #[]).getD (i % 48) fallback
private def pos (i : ℕ) : ℕ := if i < entries then get positions i limit else limit
private def digit (i : ℕ) : ℕ := if i < entries then get counts i 0 else 0
private def maskDigit (i : ℕ) : ℕ := if i < entries then radix - 1 else 0
private def locate (i : ℕ) : ℕ := get seek i 0
private def mask : ℕ := encode pos maskDigit 9
private def expected : ℕ := encode pos digit 9

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem certified : product &&& mask = expected := by decide +kernel
private def valid (i : ℕ) : Bool := decide
  (0 < pos i ∧ pos i < limit ∧ digit i < radix ∧ locate i < entries ∧
    digit (locate i) = i + 101 ∧ (i + 1 < entries → pos i < pos (i + 1)) ∧
    pos i % 13 = 10 ∧ pos i % 169 ≠ 49)

-- Check the finite table in small blocks to bound kernel memory usage.
private def validBlock (q : ℕ) : Bool :=
  (List.range 128).all (fun j =>
    if 128 * q + j < entries then valid (128 * q + j) else true)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3000 in
private theorem validBlock_0 : validBlock 0 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3000 in
private theorem validBlock_1 : validBlock 1 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3000 in
private theorem validBlock_2 : validBlock 2 = true := by decide +kernel

private theorem checked_block {q : ℕ} (hq : q < 3) : validBlock q = true := by
  interval_cases q
  · exact validBlock_0
  · exact validBlock_1
  · exact validBlock_2

private theorem data_ok {i : ℕ} (hi : i < entries) :
    0 < pos i ∧ pos i < limit ∧ digit i < radix ∧ locate i < entries ∧
    digit (locate i) = i + 101 ∧ (i + 1 < entries → pos i < pos (i + 1)) ∧
    pos i % 13 = 10 ∧ pos i % 169 ≠ 49 := by
  have hq : i / 128 < 3 := by change i < 300 at hi; omega
  have hb : (List.range 128).all (fun j =>
      if 128 * (i / 128) + j < entries then valid (128 * (i / 128) + j) else true) = true :=
    checked_block hq
  have hv := List.all_eq_true.mp hb (i % 128) (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  rw [Nat.div_add_mod, if_pos hi] at hv
  exact of_decide_eq_true hv

private theorem strict_positions {i j : ℕ} (hij : i < j) (hj : j < entries) : pos i < pos j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := (data_ok (i := j) (by omega)).2.2.2.2.2.1 hj
    by_cases h : i = j
    · simpa [h] using hstep
    · exact (ih (by omega) (by omega)).trans hstep

private theorem mono_pos : Monotone pos := by
  intro i j h
  by_cases hj : j < entries
  · rcases h.lt_or_eq with he | rfl
    · exact (strict_positions he hj).le
    · rfl
  · rw [show pos j = limit from if_neg hj]
    by_cases hi : i < entries
    · exact (data_ok hi).2.1.le
    · rw [show pos i = limit from if_neg hi]

private theorem geometric (k : ℕ) : (∑ j ∈ range k, (radix - 1) * radix ^ j) < radix ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    calc
      _ < radix ^ k + (radix - 1) * radix ^ k := Nat.add_lt_add_right ih _
      _ = 1 * radix ^ k + (radix - 1) * radix ^ k :=
        congrArg (· + (radix - 1) * radix ^ k) (one_mul _).symm
      _ = _ := by
        rw [← add_mul, show 1 + (radix - 1) = radix by decide, mul_comm]

private theorem sparse_read (d : ℕ → ℕ) (hz : ∀ i, entries ≤ i → d i = 0)
    (hb : ∀ i < entries, d i < radix) {i : ℕ} (hi : i < entries) :
    read (encode pos d 9) (pos i) = d i := by
  rw [encode_eq mono_pos]
  have he : (∑ j ∈ range (2 ^ 9), d j * radix ^ pos j) = ∑ j ∈ range entries, d j * radix ^ pos j := by
    rw [show range entries = (range (2 ^ 9)).filter (· < entries) by
      ext j
      simp only [mem_range, mem_filter]
      constructor
      · intro h; exact ⟨h.trans (by decide),h⟩
      · exact And.right]
    rw [sum_filter]
    apply sum_congr rfl
    intro j hj
    split_ifs with h
    · rfl
    · simp [hz j (by omega)]
  rw [he]
  let low := (range entries).filter (fun j => pos j < pos i)
  have hinj : Set.InjOn pos (range entries : Set ℕ) := by
    intro j hj k hk heq
    have hj' := mem_range.mp (mem_coe.mp hj)
    have hk' := mem_range.mp (mem_coe.mp hk)
    rcases lt_trichotomy j k with h | h | h
    · exact ((strict_positions h hk').ne heq).elim
    · exact h
    · exact ((strict_positions h hj').ne' heq).elim
  have hmid : (range entries).filter (fun j => pos j = pos i) = {i} := by
    ext j
    simp only [mem_filter, mem_singleton, mem_range]
    constructor
    · rintro ⟨h,heq⟩
      exact hinj (by simpa using h) (by simpa using hi) heq
    · rintro rfl; exact ⟨hi,rfl⟩
  have hlo : (∑ j ∈ low, d j * radix ^ pos j) < radix ^ pos i := calc
    _ ≤ ∑ j ∈ low, (radix - 1) * radix ^ pos j := by
      apply sum_le_sum
      intro j hj
      exact Nat.mul_le_mul_right _ (by have := hb j (mem_range.mp (mem_filter.mp hj).1); omega)
    _ = ∑ k ∈ low.image pos, (radix - 1) * radix ^ k := by
      rw [sum_image]
      intro j hj k hk hk'
      exact hinj (mem_coe.mpr (mem_filter.mp hj).1) (mem_coe.mpr (mem_filter.mp hk).1) hk'
    _ ≤ ∑ j ∈ range (pos i), (radix - 1) * radix ^ j := by
      apply sum_le_sum_of_subset
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (mem_filter.mp hk).2
    _ < _ := geometric _
  rw [read_sum (range entries) pos d (pos i) hlo (by rw [hmid,sum_singleton]; exact hb i hi),
    hmid, sum_singleton]

private theorem decoded {i : ℕ} (hi : i < entries) : read product (pos i) = digit i := by
  have hm : read mask (pos i) = radix - 1 :=
    (sparse_read maskDigit (fun j h => if_neg (by omega))
      (fun j h => by rw [maskDigit, if_pos h]; decide) hi).trans (if_pos hi)
  have hv : read expected (pos i) = digit i :=
    sparse_read digit (fun j h => if_neg (by omega)) (fun j h => (data_ok h).2.2.1) hi
  calc
    read product (pos i) = read product (pos i) % radix := (Nat.mod_mod _ _).symm
    _ = read product (pos i) &&& (radix - 1) := (Nat.and_two_pow_sub_one_eq_mod _ _).symm
    _ = read product (pos i) &&& read mask (pos i) := congrArg (read product (pos i) &&& ·) hm.symm
    _ = read (product &&& mask) (pos i) := (read_land _ _ _).symm
    _ = read expected (pos i) := congrArg (fun z => read z (pos i)) certified
    _ = digit i := hv

private theorem crop_mem {f : ℕ → ℕ} (hm : Monotone f) (hlarge : limit < f (2 ^ 9))
    {i m : ℕ} (h : f i ≤ m) (hm' : m ≤ limit) : i ∈ crop f := by
  refine mem_filter.mpr ⟨mem_range.mpr ?_, h.trans hm'⟩
  by_contra! hbig
  exact (hlarge.trans_le (hm hbig)).not_ge (h.trans hm')

/-- Parameterization of exactly the three specified residue classes. -/
private def lifted (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (2 * p.1 + 1, 6 * p.2.1 + 1, 6 * p.2.2 + 5)

private theorem lifted_injective : Function.Injective lifted := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
  simp only [lifted, Prod.mk.injEq] at h ⊢
  omega

private def form (t : ℕ × ℕ × ℕ) : ℕ := 6 * t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2

private theorem normalized (p : ℕ × ℕ × ℕ) :
    form (lifted p) = 24 * exponent p + 8 := by
  obtain ⟨x,y,z⟩ := p
  have hy : 2 * pentPlus y = y * (3 * y + 1) := by
    apply Nat.mul_div_cancel'
    rcases Nat.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (3 * (k + k) + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
  have hz : 2 * pentMinus z = (z + 1) * (3 * z + 2) := by
    apply Nat.mul_div_cancel'
    rcases Nat.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(2 * k + 1) * (3 * k + 1), by ring⟩
    · exact ⟨(k + 1) * (6 * k + 5), by ring⟩
  calc
    _ = 24 * (x * (x + 1)) + 12 * (y * (3 * y + 1)) +
        12 * ((z + 1) * (3 * z + 2)) + 8 := by
      simp only [form, lifted]
      ring
    _ = _ := by
      rw [← hy, ← hz]
      simp only [exponent, tri]
      ring

private def solutions (m : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | t.1 % 2 = 1 ∧ t.2.1 % 6 = 1 ∧ t.2.2 % 6 = 5 ∧ form t = 24 * m + 8}

private theorem solutions_eq_image (m : ℕ) (hm : m ≤ limit) :
    solutions m = lifted '' (↑(triples.filter (fun p => exponent p = m)) : Set (ℕ × ℕ × ℕ)) := by
  ext t
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, triples, Finset.mem_product]
  constructor
  · rintro ⟨ha, hb, hc, he⟩
    let p := (t.1 / 2, t.2.1 / 6, t.2.2 / 6)
    have hp : lifted p = t := by
      apply Prod.ext
      · change 2 * (t.1 / 2) + 1 = t.1
        omega
      · apply Prod.ext
        · change 6 * (t.2.1 / 6) + 1 = t.2.1
          omega
        · change 6 * (t.2.2 / 6) + 5 = t.2.2
          omega
    have hvalue : exponent p = m := by
      have hf := normalized p
      rw [hp, he] at hf
      omega
    have hs : tri p.1 + pentPlus p.2.1 + pentMinus p.2.2 = m := hvalue
    refine ⟨p, ⟨⟨?_, ?_, ?_⟩, hvalue⟩, hp⟩
    · exact crop_mem monoTri (by decide) (by omega) hm
    · exact crop_mem monoPlus (by decide) (by omega) hm
    · exact crop_mem monoMinus (by decide) (by omega) hm
  · rintro ⟨p, ⟨_, he⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (2 * p.1 + 1) % 2 = 1
      omega
    · change (6 * p.2.1 + 1) % 6 = 1
      omega
    · change (6 * p.2.2 + 5) % 6 = 5
      omega
    · rw [normalized, he]

private theorem count_eq_read (m : ℕ) (hm : m ≤ limit) :
    (solutions m).ncard = read product m := by
  rw [solutions_eq_image m hm, Set.ncard_image_of_injective _ lifted_injective,
    Set.ncard_coe_finset, read_product]

end PentagonalBounds

open PentagonalBounds

theorem OMA.solution : OMA.R_oeis_a254595_R1_H2_R2_H3_R1.H1 := by
  intro n hlo hhi
  let j := n - 101
  have hj : j < entries := by change j < 300; dsimp [j]; omega
  have h := data_ok hj
  let i := locate j
  have hi : i < entries := h.2.2.2.1
  have ht := data_ok hi
  obtain ⟨h13, h169⟩ := ht.2.2.2.2.2.2
  refine ⟨pos i, ht.1, h13, h169, ?_⟩
  exact (count_eq_read _ ht.2.1.le).trans
    ((decoded hi).trans (h.2.2.2.2.1.trans (by dsimp [j]; omega)))
