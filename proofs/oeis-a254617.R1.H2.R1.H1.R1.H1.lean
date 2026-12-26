import OMAReductions.R_oeis_a254617_R1_H2_R1_H1_R1

-- Step oeis-a254617.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a254617.R1.H2.R1.H1.R1
-- Credit: @mattdax

/-!
For each of the 150 even values above 100 through 400, the table supplies
a positive index in the generating function for triangular and generalized
pentagonal sums. Each of the three cropped lists has at most 512 entries,
so no coefficient can carry into the next digit in base 2^28. A single
masked product checks all requested coefficients exactly. Finally, the
change of variables from the parent reduction gives the filtered ternary
count, including the special third coordinate 1.
-/

-- Credit: @lastguru-net for the packed generating function and sparse digit lemmas
-- from the accepted proof of A254617.R2.H1 via the LTS Wiki.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/230270
-- This certificate uses smaller bounds and an independent parity-specific table.

namespace PentagonalBounds

open Finset

private abbrev width := 28
private abbrev radix := 2 ^ width
private abbrev limit := 130000

private def tri (i : ℕ) := i * (i + 1) / 2
private def pentPlus (i : ℕ) := i * (3 * i + 1) / 2
private def pentMinus (i : ℕ) := i * (3 * i - 1) / 2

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
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

private theorem monoPlus : Monotone pentPlus := by
  intro i j h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

private theorem monoMinus : Monotone pentMinus := by
  intro i j h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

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

private def positions0 : Array ℕ := #[
  5328, 5783, 5893, 5963, 6113, 6672, 6827, 7167, 7268, 7828, 7855, 8023, 8773, 8938, 9038, 9358,
  9367, 9962, 10313, 10333, 10513, 10557, 11118, 11397, 11468, 11612, 11993, 12678, 12937, 13498, 14730, 14807,
  15052, 15577, 15602, 16473, 16673, 17013, 17333, 17788, 17838, 17942, 18055, 18297, 18657, 18943, 19130, 19823
]

private def positions1 : Array ℕ := #[
  20222, 20257, 21022, 21093, 21478, 21652, 22518, 24317, 24417, 24438, 24677, 25517, 25768, 25913, 26133, 26613,
  27218, 27548, 28078, 28373, 28867, 29707, 29772, 30353, 30477, 32192, 32528, 33672, 33788, 34348, 34698, 35127,
  35302, 35538, 36857, 37022, 37962, 38023, 38578, 38977, 39362, 39878, 41082, 41113, 42092, 42148, 42797, 43227
]

private def positions2 : Array ℕ := #[
  43567, 45152, 46138, 46712, 47097, 48637, 49232, 49398, 49463, 50163, 50168, 50707, 51673, 52082, 53237, 53577,
  54473, 55238, 56258, 56398, 57822, 58022, 59627, 59632, 59898, 59998, 60922, 61557, 61788, 62092, 62572, 62792,
  63818, 64182, 65137, 65302, 65458, 66012, 66158, 66733, 67797, 68833, 69917, 70918, 74818, 74913, 75123, 75797
]

private def positions3 : Array ℕ := #[
  77062, 79008, 79333, 80032, 84932, 86808
]

private def positions : Array (Array ℕ) := #[
  positions0, positions1, positions2, positions3
]

private def counts0 : Array ℕ := #[
  106, 102, 104, 108, 110, 120, 112, 116, 124, 118, 114, 122, 130, 128, 126, 132,
  136, 134, 142, 138, 140, 146, 144, 148, 152, 150, 154, 156, 158, 162, 164, 160,
  166, 172, 170, 186, 174, 168, 194, 188, 182, 196, 180, 178, 176, 190, 184, 192
]

private def counts1 : Array ℕ := #[
  202, 200, 222, 210, 204, 206, 198, 218, 216, 228, 212, 230, 238, 234, 224, 208,
  226, 214, 232, 240, 242, 256, 244, 258, 220, 248, 246, 260, 252, 278, 268, 270,
  236, 254, 262, 280, 272, 274, 264, 286, 266, 250, 290, 294, 282, 292, 284, 288
]

private def counts2 : Array ℕ := #[
  298, 276, 310, 304, 308, 312, 334, 296, 318, 302, 314, 300, 306, 328, 320, 330,
  340, 342, 322, 338, 360, 324, 316, 344, 326, 352, 370, 354, 346, 372, 332, 362,
  364, 356, 336, 348, 350, 368, 366, 358, 382, 384, 396, 374, 376, 388, 392, 398
]

private def counts3 : Array ℕ := #[
  394, 386, 390, 380, 378, 400
]

private def counts : Array (Array ℕ) := #[
  counts0, counts1, counts2, counts3
]

private def seek0 : Array ℕ := #[
  1, 2, 0, 3, 4, 6, 10, 7, 9, 5, 11, 8, 14, 13, 12, 15,
  17, 16, 19, 20, 18, 22, 21, 23, 25, 24, 26, 27, 28, 31, 29, 30,
  32, 37, 34, 33, 36, 44, 43, 42, 40, 46, 35, 39, 45, 47, 38, 41
]

private def seek1 : Array ℕ := #[
  54, 49, 48, 52, 53, 63, 51, 58, 65, 56, 55, 72, 50, 62, 64, 57,
  59, 66, 61, 80, 60, 67, 68, 70, 74, 73, 89, 76, 81, 69, 71, 75,
  82, 86, 88, 78, 79, 84, 85, 97, 77, 83, 92, 94, 87, 95, 90, 93
]

private def seek2 : Array ℕ := #[
  91, 103, 96, 107, 105, 99, 108, 100, 98, 101, 106, 118, 104, 110, 114, 117,
  120, 109, 111, 126, 102, 130, 115, 112, 113, 119, 124, 131, 132, 121, 123, 129,
  135, 116, 127, 128, 134, 133, 122, 125, 139, 140, 148, 147, 136, 137, 145, 141
]

private def seek3 : Array ℕ := #[
  146, 142, 144, 138, 143, 149
]

private def seek : Array (Array ℕ) := #[
  seek0, seek1, seek2, seek3
]

private def entries := 150
private def get (xs : Array (Array ℕ)) (i fallback : ℕ) : ℕ :=
  (xs.getD (i / 48) #[]).getD (i % 48) fallback
private def pos (i : ℕ) : ℕ := if i < entries then get positions i limit else limit
private def digit (i : ℕ) : ℕ := if i < entries then get counts i 0 else 0
private def maskDigit (i : ℕ) : ℕ := if i < entries then radix - 1 else 0
private def locate (i : ℕ) : ℕ := get seek i 0
private def mask : ℕ := encode pos maskDigit 8
private def expected : ℕ := encode pos digit 8

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem certified : product &&& mask = expected := by decide +kernel

private def valid (i : ℕ) : Bool := decide
  (0 < pos i ∧ pos i < limit ∧ digit i < radix ∧ locate i < entries ∧
    digit (locate i) = 2 * i + 102 ∧ (i + 1 < entries → pos i < pos (i + 1)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
private theorem valid_table : (List.range entries).all valid = true := by
  decide +kernel

private theorem data_ok {i : ℕ} (hi : i < entries) :
    0 < pos i ∧ pos i < limit ∧ digit i < radix ∧ locate i < entries ∧
    digit (locate i) = 2 * i + 102 ∧ (i + 1 < entries → pos i < pos (i + 1)) :=
  of_decide_eq_true (List.all_eq_true.mp valid_table i (List.mem_range.mpr hi))

private theorem strict_positions {i j : ℕ} (hij : i < j) (hj : j < entries) : pos i < pos j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := (data_ok (i := j) (by omega)).2.2.2.2.2 hj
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
    read (encode pos d 8) (pos i) = d i := by
  rw [encode_eq mono_pos]
  have he : (∑ j ∈ range (2 ^ 8), d j * radix ^ pos j) = ∑ j ∈ range entries, d j * radix ^ pos j := by
    rw [show range entries = (range (2 ^ 8)).filter (· < entries) by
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

open OMA.S_oeis_a254617

private theorem index_le_tri (i : ℕ) : i ≤ tri i := by
  by_cases hi : i = 0
  · simp [hi, tri]
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    exact Nat.mul_le_mul_left _ (by omega)

private theorem index_le_plus (i : ℕ) : i ≤ pentPlus i := by
  by_cases hi : i = 0
  · simp [hi, pentPlus]
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    exact Nat.mul_le_mul_left _ (by omega)

private theorem index_le_minus (i : ℕ) : i ≤ pentMinus i := by
  by_cases hi : i = 0
  · simp [hi, pentMinus]
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    exact Nat.mul_le_mul_left _ (by omega)

private theorem crop_mem {f : ℕ → ℕ} (hm : Monotone f) (hlarge : limit < f (2 ^ 9))
    {i m : ℕ} (h : f i ≤ m) (hm' : m ≤ limit) : i ∈ crop f := by
  refine mem_filter.mpr ⟨mem_range.mpr ?_, h.trans hm'⟩
  by_contra! hbig
  exact (hlarge.trans_le (hm hbig)).not_ge (h.trans hm')

private theorem r_eq_read (m : ℕ) (hm : m ≤ limit) : r m = read product m := by
  refine (congrArg Finset.card (show
    ((range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)).filter (fun p => exponent p = m)) =
      triples.filter (fun p => exponent p = m) from ?_)).trans (read_product m).symm
  ext p
  simp only [mem_filter, mem_product, mem_range, triples]
  constructor
  · rintro ⟨_,h⟩
    have ht : tri p.1 + pentPlus p.2.1 + pentMinus p.2.2 = m := h
    exact ⟨⟨crop_mem monoTri (by decide) (by omega) hm,
      crop_mem monoPlus (by decide) (by omega) hm,
      crop_mem monoMinus (by decide) (by omega) hm⟩,h⟩
  · rintro ⟨_,h⟩
    have ht : tri p.1 + pentPlus p.2.1 + pentMinus p.2.2 = m := h
    exact ⟨⟨by have := index_le_tri p.1; omega, by have := index_le_plus p.2.1; omega,
      by have := index_le_minus p.2.2; omega⟩,h⟩

end PentagonalBounds

-- Credit for r_eq_ternary, ternary_auto_invariants and the final filter equality
-- goes to @science-prince for the merged parent reduction A254617.R1.H2.R1 via the LTS Wiki.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/347737
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/reductions/oeis-a254617.R1.H2.R1.lean
namespace TernaryChange

open OMA.S_oeis_a254617

private lemma two_dvd_tri (x : ℕ) : 2 ∣ x * (x + 1) :=
  (Nat.even_mul_succ_self x).two_dvd

private lemma two_dvd_pent_pos (y : ℕ) : 2 ∣ y * (3 * y + 1) := by
  rcases Nat.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (3 * (k + k) + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩

private lemma two_dvd_pent_neg (z : ℕ) : 2 ∣ z * (3 * z - 1) := by
  cases z with
  | zero => simp
  | succ n =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨(2 * k + 1) * (3 * k + 1), ?_⟩
      have h : 3 * (k + k + 1) - 1 = 6 * k + 2 := by omega
      rw [h]; ring
    · refine ⟨(k + 1) * (6 * k + 5), ?_⟩
      have h : 3 * (2 * k + 1 + 1) - 1 = 6 * k + 5 := by omega
      rw [h]; ring

private lemma ternary_auto_invariants {m a b c : ℕ}
    (h : 3 * a ^ 2 + b ^ 2 + c ^ 2 = 24 * m + 5) (ha : a % 2 = 1) :
    b % 2 = 1 ∧ c % 2 = 1 ∧ b % 3 ≠ 0 ∧ c % 3 ≠ 0 := by
  have hsq4 : ∀ n : ℕ, n % 2 = 0 → n ^ 2 % 4 = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hn
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  have hsq4_odd : ∀ n : ℕ, n % 2 = 1 → n ^ 2 % 4 = 1 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.odd_iff.mpr hn
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega
  have ha4 : a ^ 2 % 4 = 1 := hsq4_odd a ha
  have hb2 : b % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · rcases Nat.mod_two_eq_zero_or_one c with hc0 | hc1
      · have := hsq4 b hb0; have := hsq4 c hc0; omega
      · have := hsq4 b hb0; have := hsq4_odd c hc1; omega
    · exact hb1
  have hc2 : c % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one c with hc0 | hc1
    · have := hsq4_odd b hb2
      have := hsq4 c hc0
      omega
    · exact hc1
  have hsq3 : ∀ n : ℕ, n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
    intro n
    rw [pow_two, Nat.mul_mod]
    have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
    match n % 3, hlt with
    | 0, _ => left; decide
    | 1, _ => right; decide
    | 2, _ => right; decide
  have hb3 : b % 3 ≠ 0 := by
    intro h0
    have h1 : b ^ 2 % 3 = 0 := by rw [pow_two, Nat.mul_mod, h0]
    rcases hsq3 c with hc | hc <;> omega
  have hc3 : c % 3 ≠ 0 := by
    intro h0
    have h1 : c ^ 2 % 3 = 0 := by rw [pow_two, Nat.mul_mod, h0]
    rcases hsq3 b with hb | hb <;> omega
  exact ⟨hb2, hc2, hb3, hc3⟩

private lemma r_eq_ternary (m : ℕ) :
    r m =
      ((Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6)).filter
        (fun q => 3 * q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 24 * m + 5 ∧
          q.1 % 2 = 1 ∧ q.2.1 % 6 = 1 ∧ (q.2.2 % 6 = 5 ∨ q.2.2 = 1))).card := by
  unfold r
  apply Finset.card_bij
    (fun p _ => (2 * p.1 + 1, 6 * p.2.1 + 1, if p.2.2 = 0 then 1 else 6 * p.2.2 - 1))
  · intro ⟨x, y, z⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    obtain ⟨⟨_, _, _⟩, heq⟩ := hp
    have hmul :
        24 * (x * (x + 1) / 2) + 24 * (y * (3 * y + 1) / 2) +
          24 * (z * (3 * z - 1) / 2) = 24 * m := by omega
    have hx_id : 24 * (x * (x + 1) / 2) = 12 * (x * (x + 1)) := by
      obtain ⟨k, hk⟩ := two_dvd_tri x
      rw [hk]; omega
    have hy_id : 24 * (y * (3 * y + 1) / 2) = 12 * (y * (3 * y + 1)) := by
      obtain ⟨k, hk⟩ := two_dvd_pent_pos y
      rw [hk]; omega
    have hz_id : 24 * (z * (3 * z - 1) / 2) = 12 * (z * (3 * z - 1)) := by
      obtain ⟨k, hk⟩ := two_dvd_pent_neg z
      rw [hk]; omega
    rw [hx_id, hy_id, hz_id] at hmul
    have hsum :
        3 * (2 * x + 1) ^ 2 + (6 * y + 1) ^ 2 +
          (if z = 0 then 1 else 6 * z - 1) ^ 2 = 24 * m + 5 := by
      cases z with
      | zero =>
        simp only [↓reduceIte, zero_mul, mul_zero, add_zero] at hmul ⊢
        linarith
      | succ n =>
        have hn : 6 * (n + 1) - 1 = 6 * n + 5 := by omega
        have hsn : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
        simp only [Nat.add_one_ne_zero, ↓reduceIte, hn, hsn] at hmul ⊢
        linarith
    refine ⟨⟨?_, ?_, ?_⟩, hsum, by omega, by omega, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · cases z with
      | zero => right; rfl
      | succ n =>
        left
        simp only [Nat.add_one_ne_zero, ↓reduceIte]
        omega
  · intro ⟨x1, y1, z1⟩ h1 ⟨x2, y2, z2⟩ h2 heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hx, hy, hz⟩ := heq
    have hx' : x1 = x2 := by omega
    have hy' : y1 = y2 := by omega
    have hz' : z1 = z2 := by
      cases z1 <;> cases z2 <;> simp at hz <;> omega
    exact Prod.ext hx' (Prod.ext hy' hz')
  · intro ⟨a, b, c⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    obtain ⟨_, hsum, ha, hb, hc⟩ := hq
    let x := a / 2
    let y := b / 6
    let z := if c = 1 then 0 else (c + 1) / 6
    have hax : 2 * x + 1 = a := by omega
    have hby : 6 * y + 1 = b := by omega
    have hcz : (if z = 0 then 1 else 6 * z - 1) = c := by
      rcases hc with hc5 | hc1
      · have hne : c ≠ 1 := by omega
        have hz_eq : z = (c + 1) / 6 := by dsimp [z]; rw [if_neg hne]
        have hz_pos : z ≠ 0 := by rw [hz_eq]; omega
        rw [if_neg hz_pos, hz_eq]
        omega
      · subst hc1
        simp [z]
    have hmul : 12 * (x * (x + 1)) + 12 * (y * (3 * y + 1)) + 12 * (z * (3 * z - 1)) = 24 * m := by
      rw [← hax, ← hby, ← hcz] at hsum
      cases hz0 : z with
      | zero =>
        simp only [hz0, ↓reduceIte, zero_mul, mul_zero, add_zero] at hsum ⊢
        linarith
      | succ n =>
        have hn : 6 * (n + 1) - 1 = 6 * n + 5 := by omega
        have hsn : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
        simp only [hz0, Nat.add_one_ne_zero, ↓reduceIte, hn, hsn] at hsum ⊢
        linarith
    have hx_id : 24 * (x * (x + 1) / 2) = 12 * (x * (x + 1)) := by
      obtain ⟨k, hk⟩ := two_dvd_tri x
      rw [hk]; omega
    have hy_id : 24 * (y * (3 * y + 1) / 2) = 12 * (y * (3 * y + 1)) := by
      obtain ⟨k, hk⟩ := two_dvd_pent_pos y
      rw [hk]; omega
    have hz_id : 24 * (z * (3 * z - 1) / 2) = 12 * (z * (3 * z - 1)) := by
      obtain ⟨k, hk⟩ := two_dvd_pent_neg z
      rw [hk]; omega
    have htri : x * (x + 1) / 2 + y * (3 * y + 1) / 2 + z * (3 * z - 1) / 2 = m := by
      omega
    have hxm : x ≤ m := by
      have : x * (x + 1) / 2 ≤ m := by omega
      have : x * (x + 1) ≤ 2 * m := by
        obtain ⟨k, hk⟩ := two_dvd_tri x
        omega
      nlinarith
    have hym : y ≤ m := by
      have : y * (3 * y + 1) / 2 ≤ m := by omega
      have : y * (3 * y + 1) ≤ 2 * m := by
        obtain ⟨k, hk⟩ := two_dvd_pent_pos y
        omega
      nlinarith
    have hzm : z ≤ m := by
      have : z * (3 * z - 1) / 2 ≤ m := by omega
      cases hz0 : z with
      | zero => omega
      | succ n =>
        have hsn : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
        have hle : (n + 1) * (3 * n + 2) ≤ 2 * m := by
          obtain ⟨k, hk⟩ := two_dvd_pent_neg (n + 1)
          rw [hz0, hsn] at this
          rw [hsn] at hk
          omega
        nlinarith only [hle]
    refine ⟨(x, y, z), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega, by omega⟩, htri⟩
    · exact Prod.ext hax (Prod.ext hby hcz)

private lemma filtered_eq : ∀ m : ℕ,
      ((Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6)).filter
        (fun q => 3 * q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 24 * m + 5 ∧
          q.1 % 2 = 1 ∧ q.2.1 % 2 = 1 ∧ q.2.2 % 2 = 1 ∧
          q.2.1 % 3 ≠ 0 ∧ q.2.2 % 3 ≠ 0 ∧
          q.2.1 % 6 = 1 ∧ (q.2.2 % 6 = 5 ∨ q.2.2 = 1))).card = r m := by
    intro m
    rw [r_eq_ternary m]
    congr 1
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨hmem, hsum, ha, _, _, _, _, hb6, hc6⟩
      exact ⟨hmem, hsum, ha, hb6, hc6⟩
    · rintro ⟨hmem, hsum, ha, hb6, hc6⟩
      obtain ⟨hb2, hc2, hb3, hc3⟩ := ternary_auto_invariants hsum ha
      exact ⟨hmem, hsum, ha, hb2, hc2, hb3, hc3, hb6, hc6⟩

end TernaryChange

open OMA.S_oeis_a254617 PentagonalBounds TernaryChange

theorem OMA.solution : OMA.R_oeis_a254617_R1_H2_R1_H1_R1.H1 := by
  intro n hn hn' hp
  obtain ⟨q, hq⟩ := hp
  let j := (n - 102) / 2
  have hj : j < entries := by change j < 150; dsimp [j]; omega
  have h := data_ok hj
  let i := locate j
  have hi : i < entries := h.2.2.2.1
  have ht := data_ok hi
  refine ⟨pos i, ht.1, ?_⟩
  rw [filtered_eq, r_eq_read _ ht.2.1.le, decoded hi]
  exact h.2.2.2.2.1.trans (by dsimp [j]; omega)
