import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 3 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 3 of the center.
The branching certificates have 144747 leaves before up to 9 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 176 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3

variable {e : Nat}

/-- Colourings (true = red) whose cells in `[e, 278 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 279 ∧ ∀ x, e ≤ x → x < 279 - e → c x = c (278 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
-- Each lane has 279 usable bits and 281 padding bits. For red triples
-- it suffices to mask once after gathering all differences. To use
-- an unmasked shift we check the padding on the source, including
-- the previous lane when a left shift crosses a lane boundary.
lemma right_bit {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma left_bit {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (d r : Nat) : Nat :=
  let d2 := Nat.add d d
  let near := Nat.shiftRight r d
  let far := Nat.shiftRight r d2
  Nat.lor (Nat.lor (Nat.land near far)
                   (Nat.shiftLeft (Nat.land r far) d))
          (Nat.shiftLeft (Nat.land r near) d2)
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rw [show Nat.add d d = 2 * d from (two_mul d).symm] at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := right_bit hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := right_bit hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := left_bit hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := right_bit hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := left_bit hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := right_bit hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def forceBlue17 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma forceBlue17_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (forceBlue17 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def twoBlue17At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma twoBlue17At_sub {M u b d i} (h : Bit (twoBlue17At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => twoBlue17At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc twoBlue17At_sub) h
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 512 ∧ k ≤ 256 ∧ ∀ y, y < 512 → p.testBit y = true →
    y + k < 560 ∧ y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 512)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 512 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 512 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2.2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := (hq _ (hsmall _ hpx) hpx).1
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).2.1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat256 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
lemma pat256_ok : SwpOk pat256 256 := by decide +kernel
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x33333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 512 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
  (swp (tiles g pat2) 2
  (swp (tiles g pat4) 4
  (swp (tiles g pat8) 8
  (swp (tiles g pat16) 16
  (swp (tiles g pat32) 32
  (swp (tiles g pat64) 64
  (swp (tiles g pat128) 128
  (swp (tiles g pat256) 256
  m)))))))))
lemma xor_all : ∀ x, x < 512 → (((((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128) ^^^ 256) = 511 - x := by
  decide +kernel
lemma xor512 {x k : Nat} (hx : x < 512) (hk : k < 512) : x ^^^ k < 512 :=
  Nat.xor_lt_two_pow (n := 9) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 512) (h : AtBit j (rev g m) x) :
    AtBit j m (511 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor512 hx (by decide : 1 < 512)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor512 b0 (by decide : 2 < 512)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor512 b1 (by decide : 4 < 512)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor512 b2 (by decide : 8 < 512)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor512 b3 (by decide : 16 < 512)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor512 b4 (by decide : 32 < 512)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor512 b5 (by decide : 64 < 512)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor512 b6 (by decide : 128 < 512)
  have h8 := swp_at pat256_ok hj b7 h7
  have b8 := xor512 b7 (by decide : 256 < 512)
  rwa [xor_all x hx] at h8
/-- The cells in `[e, 278 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (279 - 2 * e)) e) (low 279)
lemma maskE_lt : maskE e < 2 ^ 560 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 279 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 233) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 233) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 511 - (x + 233) = 278 - x by omega] at h1
    have hc := hf (278 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 d r0) 139 s.2)) M
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 d r0) 139 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 r0
    (fun d hd1 hd15 => forceBlue17_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
-- Split cells in order of decreasing frequency. A short index
-- names the most common cells. The last 8 indices also take four
-- more bits. Soundness of the case split holds for every cell.
def choices : Nat := 0x1028242823060cbfc37007dbf824f77a851e0257b3f1e61a7787c30217c3c43ce70e0b5d4167d0a066eb6f88c5e2613b8c40e9793b5c2297721856f41b888482a46ba1b674760c46a2c72b759a3f5012112e6703798c501c35d8e412bb65b4e2690b892d81a0c072dc3d8f48c3664391aa43228e8764e679a5a664672fcfcbd680c878d1541c0b6be278f8b04022358ee8153b50e6b23d25d4cc34e275826c482f0e4b155928bc992eae5269b4f9556cb85baa896af2faeca6cc3e91d5acb2e2d1926648a48fe6d2d1b8b24d302b948422b195949e33b116a4c28a88c4685d3012a6161260dea3421d4d6c5292c0a863549c542b3

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 120 i then Nat.add i (Nat.mul 8 (Nat.land (Nat.shiftRight a 8) 15)) else i
  Nat.land (Nat.shiftRight choices (Nat.mul j 9)) 511

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 120 (indexOf a) then 12 else 8)

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 279 s :=
  branch p h1 h2

lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
/-- An avoiding colouring whose pairs inside the pair `(139 - q, 139 + q)` are equal. -/
lemma not_goal {c : Nat → Bool} {q : Nat}
    (hs : ∀ i : Nat, i < q → c (139 - i) = c (139 + i))
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal (140 - q) 279 c := by
  rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
  · refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
    cases b <;> simp at ht <;> omega
  · apply hns
    refine ⟨rfl, fun x hx1 hx2 => ?_⟩
    by_cases hx : x ≤ 139
    · have h := hs (139 - x) (by omega)
      rwa [show 139 - (139 - x) = x by omega, show 139 + (139 - x) = 278 - x by omega] at h
    · have h := hs (x - 139) (by omega)
      rw [show 139 - (x - 139) = 278 - x by omega, show 139 + (x - 139) = x by omega] at h
      exact h.symm

def prescribed (c : Nat → Bool) (l : List (Nat × Bool)) : Prop :=
  ∀ p ∈ l, c p.1 = p.2

def mask (b : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (p, v) :: rest => if v = b then Nat.lor (mask b rest) (Nat.shiftLeft 1 p) else mask b rest

theorem mask_fact {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l) (b : Bool) :
    Fact 279 c b 0 (mask b l) := by
  induction l with
  | nil => exact fact_zero
  | cons head tail ih =>
    obtain ⟨p, v⟩ := head
    have hTail : prescribed c tail := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases he : v = b
    · have hp : c p = b := (hl (p, v) (List.mem_cons_self ..)).trans he
      simpa only [mask, if_pos he] using fact_bit (ih hTail) hp
    · simpa only [mask, if_neg he] using ih hTail

theorem close_prescribed {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l)
    (hn : ¬ Goal e 279 c) (hc : ClosedState e 279 (mask true l, mask false l)) : False :=
  hc c hn (mask_fact hl true) (mask_fact hl false)

theorem opposite {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all


-- After each propagation pass, repack the lanes that have not closed yet.
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      let off := Nat.shiftLeft 560 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 560 l.count) l.red r.red,
        joinBits (Nat.mul 560 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (560 * j) →
      Fact 279 c true j s.1 → Fact 279 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 279 c true k (compact g a s).red ∧
        Fact 279 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 560 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 560 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560*l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560*j' + x + off = 560*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 560))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 9 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (560 * j) = true from ha]
  cases eq : (diffuse 9 (Nat.land s.1 s.2)).testBit (560 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 (Nat.land s.1 s.2) (560 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail (e : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance e g (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail e tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal e 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail e rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance e g (tiles g (low 279)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (e g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail e [3, 2, 2, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast e g h code s = true) : ClosedState e 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast e g h code s = true := by decide +kernel) :
    ClosedState e 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState (140 - 4) 279 (0x4000a100000000000000000000000000000000, 0x410410840410400000000000000000000000000000) :=
  (br 112
(br 151
(br 164
(br 202
(br 113
(br 90
(br 66
(k 7 10 0x7e6b3337df89f12c282a4d198b31c333187ec323195e149424078ae0f0f5091340f354fc5a78812134a44d095f7054bf09ebc42f91f537013da9a661244789fb6fd346407ff8c491335c581ea12aebe61b87d9f90243d4850093f4dd5c0d53c4856fb4fd0f0b)
(k 7 12 0x27d7e0b6f03cc24ad97b9489e602cd5be666e318009a8b64e9a320133e358243d5fc2a05a69984a4ceb825330cc02b66a0993fb015b2658c9c713186f76484464e71337c24ce7c3c9f1924e067267e2c160060c01251c4673e12aeca27d0619d89481fa5f713466fc4d0b3f))
(k 7 12 0x10f082c049fa843c20b4d05d65e109f6b113389a4fca02d3457054ce7dd62c4cc58240b02c64a4093384d07ec7b82ca4bc049fab841601f6127eae16b3d0f0240a97b8120bcd8b00f2685c5b382155e2c6e0eb0a19002a66b169a162b833850ca689f850666a4fc2a788784b588f27e9342ca50400b7816d60a82c844d07fc7ea1e0ff82abe60b41293f))
(br 127
(k 8 12 0x9228c28fc1843f8d0a05e020626c2df8a75721431a70bc6b0f5004668531414d00400cae6bc6664fc85e2df6310ccd6143c2cf48703e248942df83109e6626b414d00418978998785b78d6a706b410b39417b78170a82629a37802ae8901602a70cd240c709387a491b17a1682095d4c6143c2441358dece1e99cde0a93724cc5d00a99a4a08fd3ec152503132923f1bf9c3343c9c7e3784d045c731fb5ab81621c5cd67e4389a576b1359c2ec38ba0c28de0730309490bb0a262e935bd046f3f898b)
(br 155
(k 8 12 0x5d04c2f0911e223f210034284b982f1084a68218b148a8fa97982f32848ea65211622f090650973216c4853410c58ea3780948a8c9622e9bcd1e4209aca3f21d1087014110c2a880cad80d741a818870ca522a7fd6049bc6404132e809eb01850f037c58b6e132948a80202cd40b3fc907d9b8220ca489b92125e048541af59b81826c3a88414d3ac3d4245b1440209eb3785052498caa27e2a4d2133)
(br 162
(k 7 11 0x35c620050a5e604cde6e669e36885092f310421b10c482120b3303787a858fa89c1be142d046104202de05c298a8a6833df006e244b6805cc12ba81bec2dd47685a6a08fc81ed8825349e143c850f406660546e66378f43c1b39842896f51013f)
(br 99
(br 204
(k 8 13 0x19432858fd4085462c9fca5387f857cc2f905837abb2a78ae058ff084f0cc02dfe1fa93f5ed3c41b0b0f1f5099cd1ed3c43c0333d328fa87d381794c190b0e9a7ea1354ebe7c24e0c7cb16e101eb0a18d5d953c0c888752f630eb9a708fd4f6143e7c2bc5b84438c73eae9e2789e9e20f8b8797b83d35e688507aa4887576f4f0dfca1253f353401018631f8e6934f792751a8354d0d5ec4f775850f31)
(br 197
(k 7 11 0x5e850f1255ef433079c2aeca398de49005ad5c5d85410dee9385944f35a0ab8d66f194d7c232e6878ff82097b781e079783285414901f65f74d0781ee67a43ac4292f053c2ae005cc85947f40c485341faa00b333d2481edf12139745d4fb0305d6f54903c9e13cd505bd5c2ba7b89c01d124c1e2ffa3e401ed415d850f5)
(k 7 11 0x3455dc5aa06d0f3d892b80812e795dc4020600c2513cf094040f0de79e06f6fd1f927b87af58faba82694a24d682bb0a1a2e2335714e66062b8572ee885729251fd0df120313d5c3d4042eb98dc04cde9e6216a4a9e8b4157851fb)))
(br 85
(k 7 11 0x3697db44ba148843ea5e60a8de3d1ff19049669e9bc2c192926400bfc9a8647f161ccd67b621e08316de07fc9e528b130e7263f8042c7335d89eab8134f1f813031080203098fa9799260aa78c80ba70526326008e2d1008c44d3d5c5d02606e22ba0cda324f43a9482dbc658c14a9c9c6a3692662993f010f69)
(k 7 12 0x6b3d084688c8e66ff1cc3d44d03d505ad5c668ff99aca6683d5cc3cf42c0c47e9a42134644d37893f9a35d3879edf8132102c1ff3788e79a490f07fce67e7aa20423ede20211f0b3dcd0fe191798fa826ae098786539b3a8a4c587a0f4263ea09afb90aa21ea018a87a589082165514d0840b0ff85d416b3d13c4d5c0ff9789ac7a098d67a9e607fd4436059e8c8363585e2411ff3d850f29)))))))
(br 214
(br 181
(br 187
(k 8 14 0x21c5e158361e1a004bc42ca0859c7a0ffa1c4227c206e8209f26e4bd0a1790c08771f0b4eeea0d4f42ba48bc442274e16348ce4e3244ddc0985e2de823d0676fe32f530de5e21818b02149379680b7521c9d3402bca414933784e32097938b677758b384e3871795871dc97a24750bc4b6143d441ffb102e896161c422607842afb87f19aa3fe7a44b7994573562524248ef9221811be3513a68bf7e33fa9724f35f70f3d03d3e296f2f09)
(br 197
(k 6 11 0x16efd62d670807fd953d53ee2c15c9a9ea9f61607a88980fd92b7a93ec7f904c4d6b615b01021774d0012928978ac08277f918cffaa07e04328de6d66f5704f72df637f92f09)
(k 8 15 0x1390a3e14dac0342e9c0b53130ba263501b4faa13be0a8855d2f31e4df0a93ad84fb8130821810997a90aa602e04c2d63e5a006015958f7c2b819085ea07ed740d3ec2464b28410b278280f57318480785e480f0b531921041f92dfe161ff35437c9e70505eaba07ea84cfd82b85a98410b0518daa129f6260144ca6350b41a428516c0ab797a94f6e3f6020bc4e15aff9b9162a0f8125)))
(br 187
(br 153
(k 7 9 0x16c28fca08c24eba22c4c1bc26ff222fa03cc42e8fda081ea73d09e410794b78482b85539bcb404871c21207fcf6c4089e8ae26174e379c67a0d9487a6f510eb01089e875f19e86a8226121e06c3d6207fdaa1e12512b0d)
(k 7 13 0x99d43e1406908379080ad81a0fd89c055c090ad7402144ac36145c0a4a2ea144c45e02b6008b6a30ace2d8bc4049493c049493d9427094a4f55c04c083fe1b3db131c3d13d945eadfe03f5324f34c2ee40799320b6773512be68b60d128ee4e7ea1274c57658b2100deb27035dc45c090202b605ebbe1a148fd4678b77632fc9))
(br 175
(k 7 12 0x1ab06429280f5118cae122204cb46b2b2144935eca780635883093f1850f1b04c17d86842ee078840ffa082fb572db2a78b6d60b0601e3f25f61f2d05bcf2bc19ddaa7584213d94156c0447241f6796c0fa88262b04e7c28094f024ac3d174243c0c15868250d415717)
(k 8 13 0x3425630090544912672f1025e429a5d04d8ddc5b0b9215b0184eae2e0449cd325c90de421189010bec8316c049c20db63f28216e9ae843b385d8717410d86c2811094361410a1e1ace897703f6b617d96c1593c7ec972409012ae2312026a02e9a5d77176142b0153c214953c258c13c2c2e3f202212c7a61586dc804c28096309614a5fdc0a8084a328160d8f242d89d901733a6888bb0a63056222d01510020a0d003920bc273d01891157004c4a6bb857c901134895d855379))))
(br 196
(br 46
(br 181
(k 8 13 0xb601e7e2f6d2ea022fee4fb0a76d08c7f9ecbd57fc27db08d3924097a9f893813690ee1dd3f55f2d21eda3499f5e62fe5a53f43ba797e888f8b66924c122206e129e4a2c4fd4e935ff0ee5b6d00afe028a92c58fd861275393e308056c9f5306825ec17a8c8ae260fd94c1a0281004248793c0c037f0029eae124a13d94656f2c5ac77d503c7f2dc58771f0b6709a0f510de2a4d3f87e2c1f0b03d4ebd092f0423d65194d6132622045dc0b4986a04891948424690681e8b05a4d4d020681ea75f920489133f1095ff6d1f9)
(k 8 13 0x38888ee060883c6f0a1dc0c09848691284bac29f88ea04c984988be94c85090f0e2ca270cae600596c69c13094041200835964c04a6a4dc20b6eb6d73268562dd4840103cae26099bc44b18106f57e702f77313329086de36aa48482bc1c285b7b0244409459ae0dc41135c3f64a15c7ee0c04153f240f0148f1f10a4a6d1b50a22ea16214fe3f6271b4111f887ed6dd40b638fc581f278988407869ec9b38ee04aeb0a0249493048880ab86f110686f11017f1261a0986f0988be90a539e83f6de120d016d89))
(br 186
(br 181
(k 8 10 0xfe6d0bd44f03e3f612f63f8b14f1f111b47f2882461b1115ffe51b24f050fc2f4d510b6537b0b6022f5251fc46fc2b1b43e4de1008dc8faf9a789a07d7cd3e9fca123f230861697b324022f52503f25e6716cee2db097f88885534081544045ac16c41f1a44b3f20fc5b423c217a8467c1f8b4bd84878c21867cb6f601454057f2500a8530ad9fc34b38f88861eb1930200845bcbc1f676d8b)
(k 6 9 0x4c2878fc41c30a1ea2268f61e3f18b6710615e0c24a70a0f611e516d071645928fd80e48120455e145b129b42dc586f2f09110189))
(br 88
(k 8 13 0x12636893532575384933f1024177a0df682160ae9ea821041ea661e2be69e03f9327af9b4a7cb72509eca1badd042d7d47e4025d4251fb5704a023202802928fd8084aea9e0fe226d19134776d5167036240fd93e0b348fcb68931f707c3f33e0fb87c2c499882f71f0fca7b48889e054ad263ee054ac094f04e4c7ec94cf94128fd87c25752247302db44acea25e85e3fa0b3a254e2c2789fa9264f12513e7c670d8ce0f99cf81337bf885e24f1b41ea533f16fb0bc47aa7bd410b0f)
(k 7 11 0xd2223f6198f81f0fdb4bd89ec904f697b897ff29c9f7b0998f35b07b4298c79b48da5f6ea05fb733e691f0f033b6ccb1c7ec34a7ccc7e2c753847c1fb4f054639dd9c7c36e38da5f6691a56dd62c348da5f6ea089a43608998850b671f0f6fb))))
(br 184
(br 94
(k 7 11 0x4f2fb067da5d1f37c9327e6928120504cc7751f214250531f24a42e889be4a6600c61096144d4c3a9288c482ba14ac85131f17411f91d416d9ddcc919888673f8fa828fe985731a7e8c21fdf22592da1dcc792004077229a08bd68c21d482528ff0f901763c9ad067da5d0cc5c7c442b9091232013258c19332527)
(br 226
(br 46
(k 8 13 0x5c0b2911411f0125f267f099e6d1cc0487a9cf3c4404b98dc942dd40b0fc73cb4bb0262e05233a243d5dc45d43397d9685a68d3730651fe1b117612661b885c2128494d386b03e1a2d3d0b042376b0844c130859425d729bb930ca2600a6fda1276496c41be0ae4b28ca223fdac71dc822e10414050cb29294826249bc1365770dcb40cf4137c98303d49a2204ccc94142c17a8447cd70fe382264c1858062bb28b8ae358be4dc897325094f)
(br 186
(k 6 9 0x687888999b91741fa1772a09587e20a45c3e4198b8f87e2204bd4cc953c318443188852216dc919f683ead5d1743eead99e1)
(br 88
(k 6 8 0xf12b0953c15af9829931be674e161a05326ba279281f0243c4ac5cbdc2b07d7cc290a4ad7427af9adc0c99c7b9286f14d382609828be61ea374f0b04c292b1741)
(k 8 11 0xa574ac15d943c57a0f34f0573210a9c2c3407ea642e560943cd3cbdc4f017449ff8833d0cc5227be1600b72169edf682dee17b2637cce9c2c042be6534fc21c2be699b92b004c7d7cca7842b82ee61e61985c520b879f09581907ee5cc2a574f2f7033a7334b42c10d3f08111f07dcc6e0482d353f4c01a14225209a370b4f044f65392278ae2411044642508c28122b13c1627be6604d3c0fd2b1741ed))))
(br 70
(k 6 11 0x1d43ee33cb53dc088947c6f148be7765640c9eb857171fd722f307ccca217dabf680b14e480b1f733a70372b5f34c8522f32886e6617261a3a8663e07c3d51eee108a4374f050ed331f2dd3)
(k 8 13 0x5a16e982fb0b538ac37b449ebdd85614f0938177873dd402f5dd4170cc2c31208850d0b2fb2d4d04a534e2dc7a160a75eee4c10a5f217148fa0885171386b8885ba85f23111244b9e78596a680929a70d616834f42c1bb596e129889825d729bb930222f52f317e8051697997d8088f9ef4f3c293b963020444a32210902eba7bff8fa83e1283f8ccbcfb4342dd31f709f2612ddeb8bb4d0878414c7dd84170d05c7cac0287c84bae1f4f27e5))))
(br 82
(k 8 12 0x102b6632f0dece0a04aeaee7b03176241f70f9ec64c1bac2812babb974d10a6091f98508bd8c875852145c28ada159c21495d7243385a261b12da1ec0c2dbd83e226b9282813088ea133f1850440925031b022ea045a47c014453c836b2fb3b45f600f4c1ad25b7bc903ee088fc285a38cbec240c5dc40fcb5cb436968683f065bdc7dc409f96929da25035bdc3ee06cb732251f907ed2252d7b022ba2167da5d4348fe83209b106f38f1116894140fb8db3ed225851f33)
(br 70
(br 181
(k 7 11 0xb43242d625ada0fd8225aba29cdee3ee1b75cb4193686f023f64a6b8b616c4a9e0a531f90d2da1a2c5b4b5ec1a652ba220a575b5d46907f4f69111ddda04cca9ed2da3482cb43680a3281af9251f)
(k 8 11 0x3485b4633d83425288428506c9b6afc87b4f0345b01df8731131a141aa2562e0b8ea423aa78432604c3d45710b9a884283043c27d13291dc177b0ad7464515885c830061a1113c15ac2bf09f40a2652e2fee2e813930d890ee27b48f8ee17fc1fa9893d3dca64adaea1fcbecee045dc017763ff1e7a20a69c2993696d0d0442d0d07a058305a6ed65f610622d23e09f6e65f61bbb826055b7b71c9))
(br 46
(br 226
(k 8 13 0xb02cfc42e05948290b85a68e17b0425f219d88332f9091b466169a3b912da12999f96807ab784a6e160242ca433b690a33174a4248521e10a4029b40911290b4d751c24270869e13f10902f093f57094d38669f89e83284b6e7e227761e994fc2dc8594122e835f4a64c6a888051b4230ae25f621592ee10a26e3be048ee693f11dccc1cc6ed9af37734e4b681238bfb87177c919888f8da630067e202414e70489bfbb89020938999284105016c437097b4f)
(k 7 11 0x753b974117b2142e42b38930d89093690d3de4b68f65d0ee1a0864d7404813a682a727bd979849a8b3a242dbae4b6ed85216a68067ea71ac0fd4179242272607edae4a2159226111f1ae12f69ee21620b4d33066850b14b845d4d7504a528913e250933a701f8fdb5ccc94ea5d935ff))
(br 226
(br 34
(k 8 14 0x1725604229d37515f093c3da7a082b01869ecfc2f90be63d0a594af843f517ba78820a5d7842f72b0be6b9411a4bdd3ebedbdc16a4cfc07cf77f729e088033288226e25f619e147cba49a9c342dbec29c6f3280ccfa79a268df4e8216e105c66a7007c6372d0840c888be4f64cfc0ff0bdc1e25f207ff083fe1b0ff853372561c4bec045c5fdd9208894cc7c2e48252be6f69fda1593c2b7086c9370b2868652b9f13cbdc199684b267e0ca051f4f5382e253f41bb)
(k 7 12 0x290b0bc7ea0685a69762f99302f1f8908a69f84e15d8b91fa868ede11fa97b949763f5172b01bdf958b8e11ff07cdf6160ff9b25e5cf69586ff68f80ff2b5d0cc96eca5040665e25e0f50669eabf650f1065631dc22662fb128788fd41fb99f0179a0253420ca53ccd66f73a60a57cc14af9f69bec37d8589eabe6066124b1ef760147ced7bb9414f))
(k 6 7 0x4980fb9fa86958ebc2174f726a700b70909996f68ba16868ba750b435b4128fd81a5a7533bb)))))))))
(br 184
(br 159
(br 161
(k 8 12 0xb47b0d74d0806f19b8f42f3283315bf0502d93df828167aa6021e891089e8dec50e168a9ad0681a0207d94d72c27a053ff01a6e1854cb105a4c34f405c5882b205a7829ab589100d1744ed875cf61113d73077220103b4d2d5385a54c88c6cf007acec07d9e92685bd42c1bd684660aee5b222930e1381113aea0866170f4db498935591aa1078c414f36fd009ff8536da85244f05352509)
(br 179
(k 7 10 0x48ae489b889110329e61191096b0a3220682a22ae0ff424eb11896f14c1128c4b38a608d8833530325eb11157061751cc343a89c3e4644624111d81a2e044362644f406445045316c2232764d8d63ff4c88d0822ce17afc4fb75a991f24fb113305)
(k 7 11 0x172c754198297a859570ae241b625ccf42cb582888a1145b6259c5703312224d873714db5404ab86a691911893d052b69b017995a464a42f82c65ac4414178c86a055b05905b788b56259dd402e17a9d8c88c881ff9904820b28442508ba948251d97a844cc1167190563)))
(br 109
(br 162
(k 7 12 0x22404d385015b0c4869bc3d955a42b178515455d90ac5c7c114089144e6809a70abae60056c014ffc06442f90aa5f2b202dbc27a62b8537043022a2083b750ec072c17c90ec802670b3846f04cce1a162e178d2161781a17523b314d)
(k 8 12 0x731dc8429b11109625d404ca411029da04136b4ec3e02822f8635f1f931a4691a9d8015731929b469905244590b784d69209481445d41bd5cbe40a93104e6179057c08ab80ac6398f85c5aae390a06e44b62281104aa0a0aaca2499424f42084b7807ff4ccaea420ff8ea328885aa82ab9022a2078c29b390b025622c24f485318430292334f6532b02e82178885962dbdcc3b048820a106fc0973042121d85b28a62902978083b3103ba4e48897c08ba0b754d19))
(br 99
(br 161
(br 145
(k 8 13 0xac5c1561e85ec3587da4c931d575bd41335997ac15868ee52509dd24bc4435ddcd3c60faaf95a3f1270436e1f43ff6e3129932b42fc98be9fae36fb4de6f602fa7bfff6bdf28b73503ea9ebe3f25b95ac73185807d9247d41ea9ebf6a1dd26ebb72b44e7b5f8b5521417bac450aaac975250ef161c7ae14774283fe323290948326db7a8c6114fb0468420d69b64fb265bf4fc5dd2470bb964354115435410b053b)
(br 110
(k 7 11 0x4c421ac88196509ea5ea0f56b111a435828894fb37aa852447544899923b26e1894e0bd484b764a953a44312d0b0562d0d172f15213eccdd4440667e22292050223f30a5aba38596ba708b85262286145e61a9983120a48c84149530b3b)
(k 8 15 0x16ec94c022ea7fa16844fc53eccc531dc5311490bd417076754189db85730113f1a9168cf0a47e445d4758b05a6b8899856a0c487fa17c9f88da9c9db8050cd244407e2d2dfaee4fb0bce444a7fe0dcc8c92504a5ea22320cc7d17948894e12a44bcc55d93ff0ce642f305e5ea22336e0525e63311044d55f717dcbcc08aaec9ff81133990f505e626910bcc9f627d8c88b9b189b5096943220be78c3fe4910a44cc6b143c66b1ff0b42d2aac82541a7490925ea6b91d937)))
(br 163
(k 7 10 0xa9a0a469896f57751115c1895da444b79d6d6baeb0a0de65e22852157485730842846977c9112f4d8104f22449d62f116d244911f0f5b5cc912c522893d1948402c895b9237a9ddd6225e9a1b725221bd5ac7a051157011bc2b491a43c56e8502f7f76f1fdd943d2497ac887a0bd6452427906eade17ab7d95a55c117386505e689a825202d04ca9e1164a11b7550563)
(br 162
(k 7 12 0xd991732689869d724199a4335d7504244b9b69b26c8ccbd3434443acd8372133812446d8907b2289029ff8310cd95340ff5a47d4bee3313766dc8410cda4512538874d0d0fecb980801d9092a67092764692980213d9736d1b801ed16262d2438ba680a712ea3e282d35d85)
(br 168
(k 8 11 0xd50be8b17c35411302ab888ae13754cc5d3694c4d33005eb710926f4fb3309edeeeae22ea0882f112f38103b4d1d476ba2204534df1203f3934e0447c47c1f55d9298114d3332422224ff4209487c45ac14b493611224ff43d4f464ba8ec9f6890bc45bc20f9d3c155c0408e48491191016aa0a0153c8b4889e08ae50415576403d6f34fbdf053337c0477d04a4d300f88ff6afa08c53c249945f13df0dad21173555763)
(k 6 10 0x4d8d25d11024a69cec47321112f3042226607a6f1f9459cc010f51106f4288aea681fe92808db25850deee3787a776901115789)))))
(br 129
(br 161
(k 6 10 0xd6820f559064e6184b4a13988b59e85a3601716d96b1cc910bb72330b5c3b222d67a9a5083df1d080a15868b5af6448d0804ccdc0d8494fd9184ccd48105d3b41051915)
(k 7 11 0x6b1115c21690ae4222538cc2fc9ab9e81413485ac4486cf4896bd9084ccb40629a5a42174331f2d1b5a4f4150519010024203e223121087671c0ca02b68521198115c81028c8212d08a0411069e8142c1e888146d1b46604d40cc08146e0ca436e0885819889098a68428c8d622833d5769026c296845ac41bb861852d0018957113d0641133050226521815d75))
(br 114
(k 8 13 0xa40c0625629e3030a595f40195f2f065f4a456ce6b1b0cb026b0cada1a6be5e6428cb9b3908ae0025a66d626cb6ea0c4b4ce04dc44ba8425a109745f00df5cc108912f110afb98212d01be8fa979873af87fc436e0c4b5026e662141b037353042be18c3fd6485222038e208829f6252d81beab89831be89905dc86ce81a5a0165a6e660b4c634b6db8062fc2b98c80b6506463898672475018ea0369e32442244b480be8135f7369dc73015f573d)
(br 104
(br 163
(k 6 10 0xfa2f9ecbc4f691b05d411ff0522c811741566dc1ff0aa164f016aa3a845047fc155c278bc410b054d0bede38df41b5f0305e83021163febf410515)
(br 161
(k 6 10 0x359e86c6e09a04152f339c5e4f3d904d5c3705da90449d04546b1bb93ff0ea1ea43a681ff0516d0e26ae02c15020d37850b2874d10e0b33370ca0232c08a826015721)
(k 8 11 0x4d044e0cc850a76086048509e2b1f9174d3537242a3d02132f36cb1ce8ee2d8f88942b9085972269798ccaed204c02220265e6233a10c0aeba881df002111b02dc8624218ddc5d110aa2218d577c134bf4115d752a90b4998112f0283f02448141144814ffc420231adc1308823da3eabb20ec44134f04c6b0988aa84a112e8c64188b4ba90e4887aee35889ff9a655210157c7)))
(k 7 11 0x199d8b633298135789750aad28104ddca61d89e2ee69349c140c208119b03e222ae896f07d415d467108f80b3d1b5bc3eab8e0c92f53022b641156f0d36e224d477089a5542cf426d48d34fb34c5e22ea044cc9c1526a781133410519)))))))
(br 159
(br 176
(br 178
(k 5 7 0x676d318250133588013305029f58a7924a026f82f525013303)
(br 214
(k 7 10 0x1be01c89b4128fd808572b00f2f11024acf415ab808092b03170198084b58368080fbb6978884b780100be1016d730e2c2126226a02d600801359133c662201ebc2026a88b6849ec481119808378583fe6f51896d67)
(k 8 13 0x29c2c8fd8fca4750b0a40b539f839859ec994ebfe3ea1f8ac19d7d4fda4670b8f94e1633c9801b8ac82b5d0af66c43f0b291f927c671a40333859f9685d29751bc35d88a450988a4e66b0b3da700b0fff19cc0b6b3d930cf2621c5c87d9292b0f3052de399e8e636b7b38093d3184644399d4f41482db59e2467198288716425a4520b030f1122cf295889870fb9643c128ae378127b123ee1ed222444020f6259c2247e56408b38de049ec487ba858111d622ae00c88b8f835848186b330240f6b893d06b893d679335)))
(br 170
(br 196
(k 7 11 0x90dc44a8524240c0314c5313e3e2276d6064441242444ff43988b0c49e84884b58129e001191109896f0c25137b244445ae444a65137ad8a6116a86f11018901b385bb914e2c8b250a7160b3b0829e207dca64117921ef6119f2442d3c0d7171e0de7164e3201116705)
(k 7 12 0x5a62160576f4f0798b4806112440605a2d261f113b1bc0a0367124111fe984f40096845be240504a1220895220a2c8a13ff5ca09623e2d311cf0af3411100cd21fb0150eb1111f1014190b0220b63a67652ba0495c1b4ed5c440a6573b6b15ca444f4c62987622ce26d425092d48126b3b059f))
(br 161
(k 8 11 0x1fb1d80928089e8c90d23f67fa9212165ac6b04a7828056b0140476ac9264a13226af60480fc91a4b402dacf54c0b278fc3f6b0505c0aad01ed252124a01605b59ea986605b5829aa335681424d6a422c5c1129150b4dc1365a11617301141db148a75a0d444a6c2d67a08216208166ab2d60a1684ea90533b0150f1d69aa89198711744ed8d742921982841079d8d5dba929095d)
(k 8 12 0x2a4225cc3f602cfcecb4062de19b24fda4b427067b20b3f05a925244b61ac9eb60a044f41d8882b8802ac4053b69c90944402e4c88c8a614d6c1fd3305a9351b437c496808b09386744b09bc0a3f61f3502212671a453610d6223e08949e9228907cb5bc91016d62911053b5d0ce4f07b19009daf802125e064bc090190497cf9dbd80ccf66d2276ba220c8089dbd824458a44403cbfc11693b270ce4b52333e5d0563))))
(br 129
(br 161
(br 180
(k 7 9 0x1e36890249a15116295f0f3b027750f116ea1e97e4c3a88836f61e6a0c22267522c94266191a6120b1ed7c3ceda450ac8ac05a08d65617c6c523fb721acac5bb210685121850a5a362f8244e5c876be82521e03fe20f482d09ac2f3589c2d0f0933b5)
(k 8 12 0x52d6fa2a4a4140139ee2a96919353b200999b8012d3a869204a4c6a4543b004cc1f9db643b694d0fc0a4ec046614d4988ae382694ec815693302bb226854ced4284dc2c5e60661ea6bd9b507e6e059ec5a2a4bc4535a73c341a5246c6b022d60a045ac4931094d0f63650e787701009b709d7c6c7531690f06ca907b5ec83a835a6846b0900999b80a068010d33310057bd9002197b5f4f1b25f691b1535))
(br 170
(br 196
(k 7 13 0x6c22be0d05e706890c84810c4b48340171242ae2202d62d5170a0043c2c83d5c940097624660c8dfa130af619c1b48345720cda661ac3e7c016e609015789113d0113316c65ac0ccde7d3c1409358110107c12da9e5b8b69226988225b652181)
(k 8 12 0x935ae389431128372695f2512330d0b011010ccec7d5a61992401046a40f269d9498862c910a3ea2c89da76e215a61e60f31cf00280a147d42c0142989d928ae15c44cc4da91644d310b53a179e1ad21685a15c44ec04308770aee0d2140cc486bb533612d00f09330f85202227a0c8079d888768519290445a1933050da9b4e97222521256c1f1126c1f116521815d003d4bce0c273c1b83c03d4bce0d5c24ec1119e3e024eda6141b614240910a121e22667a03e140f054ec048788998285221819f))
(br 155
(k 6 9 0xaa16a4290e901293b5d0059f87cec0426cd80265c90d02212249948574b41502212d6345943b0101e76079443f15a91129126a7111883b4d3f0543e5d6521c7)
(br 179
(k 8 14 0x48834c4db8aebe7a053500a4b520c27b12048ee693d01fd26b053b5d1a40a9996c856d0fda83f0cc7d7cec1347e66d20dc2c0a99af8d7b36a1a0616d3d890050bd71ac7ced74b4198129a57310ae43120487cba57110660597d5e4cad0f8780d0f907e1ad2012db935b5207c52be0b01f0f01e5203ca47d057c7c41ce4c0f8a5043d7c1f2e85eb80f293105a1639af9f9d81442216763e1b47ed5a3f0687e4c3699d385f3f5387c3cd4f4134ed5207cba823f0f290446e153305c7)
(k 5 8 0x3eb50cea44433050b52b033694d0db9ee6227a052d)))))
(br 179
(br 196
(br 168
(br 114
(k 7 11 0x3d15d7ed415c46d5d404b4857115fd7021048faaf8db163f601e62120fdaf9ae225b4ae3f76f5a2b9dc6d5f3f0893d6da70ae2203c457c108894c672446c11215f6d16e22550e60f5f3b091f06b0f090fc84224677a310f3d145ca368947e45d0ada992890f5f0d)
(k 8 12 0x27a9c3798a68be37988789ea707e41f70f0629a378143ced7e4a70ed341b15d543d890f8f30b0629a02a78896f028753115d54343c3b1b8bd41ec4b6d3b480585e62ea9a15c153c2baa912eaad0bd12de15d545d890d044143ed403c6c442ba7d81e22760455d22aa3e1bf4c310ce82169a2a42cd21d8f9f8de1897c6f0b8f30aa5f6f02912550db51121a05690f87a88089feba9122f11feab5b402978aa7e2a1ac2a2f2782208ba85828175a9a5b936ce2883cec10e9f6db3691551f8b))
(k 8 13 0x7608d4805a942a88055b10ea6099b0de1369088d20787a6142c987a6f42848884a1aba094258509434910bc45bc255e25d406a68dea0d570ac3b0f5d00a3da68330515a92ec5829add4974199286c981811690156c08a6854055ba910ada9101e4d0b0f9dae8ae8907e45ec6d094045bc0ad2f6ae68a447c050d3123b850fae848b60ad481f911283eeef60ac7c47630c4aec983e02ad8b60305e660a2a1282117b78220ab6ea0069f64e91129ddec1f3487ec42909d861031b6159c2db7a145c61895d8b19))
(br 178
(k 8 13 0x429dcb6048180f43e1544b44db25a4368311fa8adb49681f0898c152118c147f4408158f246f108520ab63203e35b260660ac6028ac580c8484d8cd9373240a32c08a94819280f02e31694d03f69c90b50f1734c2a8a4cb41a535265a1983f291525030d0148b1f80db54584a0a8894ec8aa0d1f81ada06a68587c9360a9b4a47e0fd367dc0a9f828149f8a8229a19a6c1f9083f26f52fc96d0d03fa229b1f6900f03ca5160fc9cd8f881b151a2422f6dc9adc7)
(br 202
(br 168
(br 104
(k 7 11 0x3c932683da44d0054dd7ad07e0f55690b0fc6e0d8a8160fd3e1c77568917708805e717a1c7efb5055c7709f622770fc87c5045736819e90255ddc178c8fc2bc889e65e8223da2a8fda43d7c0f03f5da63b9ae2215c453cc571902f575f1fb415d)
(k 8 14 0x7b78fda43e135bc0a3bcbf49a085a47cfc2c6980f26b798b481e01eba68234c83da9e2bf08d33b5055c5e0d6d72aa081141d3ed4f10f5f1f00a571f0ba1e4d0835a13c17b47f5c3487aa858480f0934c69de882f61cd075c3d7c2f87d382a9e8842c0583c7d5a601e375a03e44afda82be3e4c8e6208f8733d2887af9fc983e0b2f8be411f10415f6f15c1e0a0257c7f4c9904212048e509ed5f1f55135325f3f8b))
(k 8 12 0xd3511f2d0458fca095457d35f24da64281b879b96ec372b8fae98581497ee993dcc5a44f707ca207c9af89ee1f1b83e0fb48785969284205c3e2ca207949360510842520261420c5b7c4ba926530d75f42c98f716290f0307ec44eb8589b0f1f029c2eb8587d44d703d0b2febc28398e612bebb1f514c3fbae0243f4c7e4cb406c3dbc1af874cad0f0902f921511f1a6a21617c7aa32607c5ee3e2029ad120fd8f8a08214fb085474c4f166983c7702a080902f48842a9f60150544692729195d))
(br 168
(k 8 13 0x2e954d9708fe980b18baa6841050fa78aa890ae44b6b4912bb721a55436f197625cc2244c7a1a05990f02097cb7e980b754d02416014247a069557c312ab7dc8d9e3225bdcc05990f5109e3e0fd87d04508fe982f92b787d562c3195da49b36ae807849897c04e9b5edeb42aaf8f80f3d0512f10b69742abe1b26028d96d8924c9e089784183e157094ee0f88807b6868ae0fec889ff82bafc98aed94f091372b92975047ed3cc1f0ae226d6926d220fd81e1adabb720bcb7078af8c4570b932129)
(k 7 11 0x1590a1e5394867264a1a7534ca20ff50ada1f10ada1f510663e0f908533d721555a64c940b87853ecb990a9b0f6243db4358143cdc1f21522158d21f12daa202a1987af6af82a42a25b5a64c340fcd90b42078b84d8685e70a1f1210a450a03cf4df12a244856112121f6e06c1f731f55f1f1935d2d)))))
(br 114
(br 194
(k 8 12 0x750cf36079908680ccbc421a521f1a906687d74da5d41ded55421810daaaa969c713a1ecd96e439e1e8266e2e6dc843e4342c067108fa96f68684263067b91b4136e3ea39826ae82aa488ce1a81244ae0f4122336c7db8e02c3f0781e5741ad1dd22810a2576d13cc258fb71ced7c428531301b1ecf3aea01e3622133381e82445dd541e858cebe1b8e6a0d824771686a227a1a8cc3b88a14ec4c9b428bb2f8fa8be82e654db8821ece48868132906426363b8359d8c5b338092f2919c226521815d)
(k 7 11 0xba322b8ce051b50b07b689868148fccada5d2181057556d15ced8f1c14c2f5f285f78c54120a4bca2174bc24430206d02bad63e8a4565f0ac2f5f5110b382f10857506b990b68fa3ea7a8fa5e2c6036442d8510ae829c757132f3))
(br 109
(br 194
(br 155
(k 6 12 0x89d4a49f676318c09f65a9c7113a948777527ea44f879998d9f2417b38ba25174b4cc148f2ac28ca0cd1eca2a7321)
(k 8 14 0x66098260de76426773770163c440919e1e03d7844ce6091119eeb116d857505e2e016a4e100ace290f05e2cec4c08814ee3c7181a29652f6d630772200f915513c93381e27ea45d4f9d9c21b339aba876af9d9b3523555110550f545b68028ff88b6520858980b1e093b63c70110587982e1e1a19a149142a9da8ba47a4554ecb416d0a76ba19c44d42a4471d5419e7c4404416a49f3b696319))
(k 5 8 0x638a9c70d0766d2144c133e194ed5254888cb18c6269751ec72181))
(k 6 8 0x106132f12b820486a4363c5d18c0a90c0d48c902204d6220789aa82204b1a04ec110683f2181a9c7))))))))
(br 109
(br 146
(br 163
(br 152
(k 7 12 0x5905a2cd23982c7f23042f5c0ed9e4ec18b09d82d2c7a205a7b0a0d382c605969f8097317d722fb48d86abb03c242dbc04c71320b4f8a681ed3f27c81ed8b0ff17cfe4c7d71a4b47c06f2cad1659012d21eac8dfad7684975698b0b79)
(br 82
(k 7 10 0x59680b4fd080529d71533ec7a2548113bc70c7521b61423833e1ecbfc16216862cd41ca9052778e0b928168b350113f42d70ca4e25631d553664082f05015cc446d29836e70a63070db8e2145f293b2500b6fd73501690a169a92f800b4803da778e00165d92f9fc9a803a9b38448fd710bae37b3845bc47f23b5a4a911639f1f)
(br 117
(k 6 9 0xe61ff17856209fd983caf8139fb4a2c1d8c3305619c59783c0a484101d24ac01cbe6a9f413f6f)
(br 145
(k 7 11 0x1162fb316dbc3c978f4debe0f6f217cb4f29bc05a2dcc3cdc857ca8b493d0905b488ed912d88bc9eaccc7608de3f3504411912dbc809829f05ea4e08f6b7de58d940b07a754905c5873bb0ed11790bd30e6227e22c7fc63023be8b790b6505)
(k 8 10 0x1b44e1179e03b4efd4827690142769a922c297685802bf824a024ed8b0b0de1604dd849658b00f3652f2b1702c2725094258bed1245602d941f70be494be2da57de46f103c622a49bf5c17005a4b41ef187b0a40a48012d038ac3d8b6f790f466858d9412f9d30ce923342cf41ee685a925f2b219d248133b28ca7f21bcca16f31627d9c6f652040a45b389103ec1e2d97b45a7e3e03f458fefd48913d014bc2c82ad929924884a045b0acde2dc5b28382f5905796373)))))
(br 169
(br 156
(k 8 11 0x2859c261e1a1f83c7c0986817cacc084c7f7c8f046850fa12858c8b13170811fe99ba85f257204561427630a1b52041213dfa91f3b04c8b22d761ea121784c493284ab822d27a409d04fd9604544947a04120490e277643a3c120fc090e26a61e19e3d020be058c2b4589b988839c5d98eade088cb82b3304eb023fa05f026e0be043e844282beb4981118c12b2143dbf5c03c4d43c0f87c38379a87858117f764b98982ca287983c265949e2c3fd3a8d24e762ec342f9590d2128f95d8490937b9878ca2f8bb5636d)
(k 7 11 0x4602f60084c342d8348c06dbf1c1a73016d16d6616dbc055c17c8921287158781f859a5b43e2143e08b683e021f6b8e379b23e1185f1f01036db0a6e378abc9688b2fbcb1c0f21cb2638590e2f0bc2eb4dc105bd0e623787941490f282cbb25f15530dd651785f8ec60b293d2730fd0eca2a223c839b4bc8f38edea0fd175a3c8163117dab488bcf35456d81))
(br 155
(k 8 12 0xeede893604c3c328fe8a87e3ba20ec2875cda176db71c37e7cbd8c118f0692b6d03b36024d80b1dd136ba8be05e16da158bc7374ca228738b8f90cb17be5ec60a885153b054b63de4128447c0bf3db4228a1da3e231e27c54248a88845354fb689f0d42f44590de12490b6900b8b69451d750c60f87ec6be4a0ebc8319288517878fe1d7c3cc38c64a621362fa13731982791d0b692d33)
(k 8 12 0x151e0936b191e0916c0436804943c402cfd9c5f22b3742b1f97809b80b250f0122f2b792d08b09711bc1bc2c3c7ebe0203c7622f6cca3db51101408c589ba82f8bc35b58c029d827831f3eae0130a378242f9aa4434055c3cc2885690483405b406b886f0129802711a5e4247404c057c850e67a0212aeea02615b3bc88c378f67ae602da02c0b69010d25659791d2d89))))
(br 156
(br 98
(br 178
(k 6 8 0x1fa109838731283b18456503ec65f023180787d88a5e1246328ce319497822670336284fe1a08c080a724be0473193166925076327)
(k 8 13 0x45142101a6365178b8863843cd14c5b40d0258c8f18ddc1a17849187521914c4178a90c099875111d614c60d17445771b4342bb28491b88c62299c3321811907569218ea3a879a2988751cc44756d0f301f696311878d83e22c9d8c1f4303c345c1c0ccce22fe3881fb7b8f2309c3a320ea3a219d5b4108bc7f426226702036879993a18339fea149473459361e226d7507350f417b69181fd2f81036171b91805fa4bcca46af1e19f5d6217c08663a32093d2bf2902a52118bb29025e23cda86231b07c1))
(br 82
(br 125
(k 6 10 0xeba98e043a83fe1a8fcbc7c44f71e05f02c68fa918c431945f2f63050c6dfa1185190e6b20d964718d994a6ec23d47c2c63478646d7c0324ade2161b6f07)
(k 8 12 0x704812ca194be3232848284c0d2a5ec07752a408d48686f3b0ef343b3f430633b549184613437b0076f8175333106d069d41dbc2c5ec74de3a83c281d5b4bd403edb42594de0ec605f30a2f05c97cd08f8384a3c8c6c070070947864150c0d10f3417c838cb1e3ed7232a40650ced539ad707a6f1117c8076d651f630fe8f050de42849db1ba8b80e1907b7e1ff18c32076f07a329e62235c8c07630c67f1e00e113b631903ec654d8c0b28636d47a05d41ff1329))
(br 170
(k 7 12 0x3a71052daae1bc3cc4a6d0dfca6a0734917c849bc2c52760e1e81221050174110277ca16de205048101502824799503c27653360073fd18c2181b5e54923d02521b063456d285fcf5640260ae2812111e8138481bb3fd3b00e816db5298b)
(br 178
(k 7 12 0xff90e1e6520fe3f618c5c43c0948fa0829810680f539b78f412c79a160f61f6f632f90825e074f42c1e8f9059a5f2b20750a0bb1e681794c08260bca4458c3a3e31bdc58ce7f1180ec6088c6ce1d8118c0e19c250763190fece2114c0ef81d50c08671900f91119070cc29658163273f)
(br 186
(k 6 12 0x327a0e81943408193300f9a2e2963658b01a637f00a4ed95b58c1c08b2874053c20532888dd45b28383a5db28ce1de5693b6319039ac823bace0e08875426333813f)
(k 8 12 0x1ae1fb4511065298f01157e1457b31c1fb6ba2c09ae14ae8052f94bd832a7e8b229e13f4563029cd15ded94262046d114502a6d31b2949fa18070ce634f12f4918c327a20470b18b97c8f4074648436b18bb2c580e00e22da8a330ca8a228cec632338380e83b03da8a0c83bda860899d8cccec07465941d33c13f0271e05222dac6194a46367190118118db409c082665633b29027162e0ecfd9c1c218fca2c08879a2f3c8f0641fb387b51604089fbb50c670981922dc28bda22c6761fd028663b533411f))))))
(br 126
(br 162
(br 132
(k 7 11 0x6f0103c8c1242c250e0e07d8c4383864043383e5f26646ba1fce36a06901230ba90d013110f998232f91e9bc13df07fb5b4046da5f2ba08f84230f1fb50e7c219c0e3e1f828600aec1ccf4defe009b8583d7f10e3dcd73e13843b1d4260bfcec0504a9cd0b4d79)
(br 164
(k 7 13 0x2482f9731b4021ede00c48730b0b6e61ece0e384234785b38f600bf8163a4d897903f1e610749a020de621fafa8fc8160497c9bc7d4719bdb46f810f30743c6109efbb73ce10de1fa1e1d2da021d3fc1104e50246f81cd0b0bbca5f20f45f2130f5012163bc208c741e9bdb4120de4e3a7e39a1f0fb533)
(br 180
(k 6 10 0x5f20b6f0980580b780b3d01d00e685b78c86505e665f21201231b1bc032820ade16ce4280a05b78be404012321)
(k 8 12 0x4c21e04be41ff4389c290e09025348c0cc3c25247b0c6bea7643d49f80f26928740cdd4ec4da94f103de7928394233a90f1335e5bc00eb6de3f010048c1bf95d5e4210defece37c48681ab55481a03a751f5cd0747f1fe6dd795e4fc43a8042db7b19281dcd124deeaf26202666c60f809d4f22240471084056c078f902029bc05d4cc74eda42c36836c6d20046c7cb50be46bb181e2027ed205f201071b2d4090f331f2504909da998b50f90fc3e2d3521a0def61f0179d9))))
(br 155
(k 8 11 0x1ce2d9c520de3aeb1202487db9c5b38ba7513948290d24c4fda14d8b686d890ca1fb9c5b3876751394928386a47b4812a0ec82c1ff022825e3aa3c2d74a400ebbb6249ce3e2d9ea409d34fe861262c0904e1ef40b4394ae81fcc81f073a85868ea4383ae9124484e1dda37a241f8fe97bba1b6827430270e0ba9f66a349d85ba8e81f062d235a900b3b54deae8380b1f9b934130f432533)
(br 163
(br 179
(k 7 10 0x52458859c10b9821bf22442e7c22ec1652ca3346c24f40fbc8661b350b63cab81f822e2443c6c73216501e2e488d84b7809e90e6dece05948195a43c2420858de21ede2e024ae1f60b05f2ca3d732105)
(br 173
(k 7 10 0x4ef2162926eb7ef8661b110900b650cb9a3fe5202cbd17c97994245b07fccdbc5c141f3a89d5207f7c095d62c9de422cdeb633790ff46537efae9d83817650e8679302e861fda0de861e0bc597605d0c3f5c433f27c1)
(k 7 11 0x1433c991245b393b98ce274d02eca0446d127a050916502b7b38787905073051ff05de52f96f0cebb16f603b6833430df3eed7350b6ae05a687a2db7b9bc888088fff08f2045e47e4bea045e796ec6d08c593ba8911b0481201ef636227a3a89c10f849f043d24594deeece02c25ce37b387966939a2d70e17739809cd0b3fd797521051d)))
(br 159
(k 7 13 0x249d23abcb38219d42d62ff6733d073498b3798c1c3d1522eca7507a6f171488865399e9bc041bfa56c0773153be114887a6f6d0b670d2fc6e122ff616de4586e16017c8f9d6e46a822e3cb38ffc78076f072bc859e952de2ee60a004434102f2300416f42ccce50343c0501404c6e606a1a8fb8786803523c8343d39491cd0535750b1709)
(k 7 11 0x348e9e41a0da1b138e1182603cd5bc041c3799d352623c0be47c5c62bd09330f0026613b6c48350b0798e7160e7162645816dedb6a0134901f692e6cf17263782e120a45b1298b7b685b3501751c233b9c58fc9c09032b6b78d8122e1cc4c0b6f671f0da1fa1704c05378089239b7b6da8ce8935270f0743)))))
(br 111
(br 163
(br 82
(k 8 11 0x247cd62ca0ac2f5f1f21b3831b28f809612c5950cf43482a915d1f07f2ca09436f162d267012656d0bc44a67a1788123e6de023647a214f7b50e3c01004bfc03ae9487c308450a3a4496c6db10101c731788c29265b163690492b1e9bc3f42b378b865d91e824de76864e1bd62d22f82c7c1e8f81fe83b3acd243493c280edeea1e8cd3f96f431bc47b299f8123f9196c7347b6f0135)
(k 7 12 0xdf790bcbdda47e4ac6c9697cfc798f174be2fb4865d92f9f9387a0167aea0ae3d8d24633f0ca7edee60be4e5605686348d404fecc10d04fdbc5405a48de3c9885d79351bc924e565481fa907c03c7057c16d25a660f81fa8608676625f69273f1d))
(br 169
(k 8 13 0x3388c08cdf22ba0de21ededa0217eccde230696f13b6b181e18c8cde13dcec1f2c73f331bc18b49f93809682324dd81bcecbe463656d0c92dc10de2a373b013f23c0237a3c6f011507f82750028f0f365336d5ccac07cdbc13b61386c824bd49d94ce0d2e6560adae7fb0f662e43d4cd07a8586732938d43f5bdb4438afb5661ccad9e3c14938e7335ccad9c1799ae65687b3035cd0fd6f010f43)
(k 7 11 0x1e6612122661f1e860083fef8f3c8df631842f17cbc404dc3f1d013be02cd2623a24800f4c39788c22d8087dc29b2433f0f332d002ea430eac2015d00256125d4012d71184750fc3f3d379680998e80d0100d3d378096802584021e7a67436d89)))
(br 101
(br 171
(k 7 12 0x78b82179199b4910ade42d158161ff0f33ed01e0685982b62e195b5155d0c16416fc0da2eb608a297b28792a7bd6c2fb87e1f6cf22570beec7363fe08cac16a4585d40d48b384406a5f5217bc83f2f9b5313633edbcc880bfd8570d02b9bf8111fead8737913c285b014ede5ae270113be5208ce1fda860e61f70a5b0117367916319)
(br 181
(br 163
(k 7 14 0x4405588082d5d05829bc858110bd4c2cd4043a8582f1d9884a1a686db11622d250dbaeb1350114c4109053253b97a2427910280ab7ae0ff8621362861e0145a115b0120287db29b43ff62c61e412ee0c4243ff621e6656416a685a7e17b3f26a310f0b1d)
(k 8 12 0x14ccbae1585e4a5b3bf182b4d35c2f312445f7a1e128603ada01e303c1785e1eda630e988496801ada121e0201fc22604e9ac2269ae01162770a13b087b684a1805cba129ac20e80ba85aa1b686f6d231e404a68136d0f4361085096d0f270a19da68b20b1d012d89044224b5b4b12fcbc4402efc1416a85be5360bad97a980815bc9be1f06968f62b17ad09198c8901097f))
(br 176
(k 7 10 0xfa917012d00f177103c452b6d01e2e4501571d44dc88082d4d7901e5ae203d0c0adcde4b5b6241782e890b79142b752044a415978ba2489676d02f591793881119e45e45b44b8b095279010442f174482f48a25e59db5cc058ae1e5d03cbc5c00b89b4017989097f)
(k 7 11 0xe145636d05e2e70a28083f3c8080179185b50c30805e42483bc6125f71758908a22045151202003125a057322425fc368d222f2215ecda113505e732109a42293b1626a8a2f8b41312020445958b49499d8c2cb4a2c8b3b3385f8b0de023ac2b4c48e81358426248a1f83a7326f08c6b10f3b4319))))
(k 8 11 0x441133f6bd833a9d48081f1103823530219c8d020b6a4071c2a4044398b64ae848a0739905e7bf9320de842ea59c342b06d6593158d431b684705140b441111f650ac6365c10080b208f8992b16e0f686dc127332042259a075c875d97c8632f50b4446d2090e3eabbd7652042f51144408a2b1b293811b69037a0785282cbae1090210d9de90e9905842dd0fd0155f30543fca5059447b4107b41c0533013b43))))))
(br 102
(br 111
(br 169
(br 82
(k 8 11 0x1382e1f13675c6914939286b37baa3c5bc985eeb72903013263a948de01a485eb97229275d0de3e59ba86f47817b79ece2b00b6f02d9db624248494266061a12602d627882dbc1ec3e320227882dd6cc4f15ca4c06a485b3809b90136f2623d242c0cd46b05f22b1fb91acb96f0acbeab91b4231f07c7612dab1a78a4848ce1feba8669fc97edd5bc2c5ca48677f32f12e5bc0f33a46b2f1cd0aee63d467018b53363e3299f)
(br 117
(k 6 9 0x19036b0104640dacdeba03cdbc0f36b9f2909f494f1245fec928a4fc0ce685f372de1d47cc49196bb3)
(br 103
(k 6 9 0x8ac27ee4bc4be48cce01773d2e305ec60309490bb260b00c240124c4e07824f9984903d916e120b536b)
(k 8 10 0x6b671acce4797c9196601b9a16deea172de2989011bc02f8d247485825bdb43337c18058c490bc52091d419550b6f07cc9233926ec178df9f8092f0bf65e2f10b6f632cc9233926ec0691852024989c0c29da81ea428f984bab58522f0342c5f2debb6e319b60be4550b6f036cdb460bc84eba0d01b51b419630640c06b6926ba1f01251746b2e417cb68f9b784817a979865240f9979b58350f50cae5bc2c549b66dcf124de3fb720089f6f6d1f3b37573))))
(br 163
(br 179
(k 7 10 0x18c058a43c04d4db8549469058e85214e089d7409c27acba05ede12e6148a83e2d70a4124e2981f07c9784aadbbc8b73d358b707f0d996f26245cc6f6d0e83dcd03c0f3d35db80b896f5d0935)
(k 8 12 0x37b180330a49ac0f98bdd5bc1bcbd8c13ae81db82f30a485d0342b59121f3394bdbc75e42418cf36ed2078136e6a19cff4c6026dcf206bb2600969496300b1d0a577045d3dbb80f49077841d12455f41d096903b10ba0f9ecd43c0f318f63a1d41e6a3fef07cf20e83d6ed24fc20c76ed25d2d0935d0305e5e63a8f8c60f981b4878911f32480b078f984e92ba2e5bc0fb72f1d09b3))
(br 157
(k 7 12 0x27c2b0d05475b7790c93d0bcd9c3401db80f1101ecf9e0bcc4407b3e7db86b480f0d00f3d3586db9a8e6399e8e692126ec57c6298a606179a3c35ad764c0bafb42d7620160587968685a0f983c35ac068583e6de4907e07cc1f6ce2b0f0d736d07ccea1fe818e6399f83e6d60f99a49b1f0f0d8fb305a1e1b83dac1acdc1e1b061b8922f0f8f23)
(br 161
(br 184
(k 7 12 0x531d4b574118277716f1d09ac77174b40474493585e6bb30faba522a14cfa5f2491f4a6d66e18c2c186e47f58230a9ae9720db373092c209f345489f34fc5ae0febadb87a490bc936ec60045e69ea1a5544f9635855b90f9a4b084e663a0732f536b0163ea1782ee427d9493709)
(k 8 11 0x5a06d8b083486d881e1d23a107a1bb5d882d07ae9186e27cac4e3a8a120a98c2d1d0106a6314d764c10f48e71e07db5d9ac4358dc3d249f43d74c11d230542e968ba1a1f63077c4207f4855f41ad764d4c0407d4828a92166d21f649631240680985cc60c9db8009a43ecf4921eba0611fb3509f040407e091827b560a28e84b881e2d29849be8fb62d6c201ad3664511c783a1a9a5f45a5302f13f159b8522a1a0206a7c74f196e5ed209c836e27c8c3d745d4f8aa166a974239f451d05e5f2105f5ac45493709a9))
(k 7 12 0x6a06a126604f3212f23a5883a77298276107e4b92f30111795d00f5482f093363239f01b2603a3e21f87e999182e43cde5545bbcaa43401e7a1b2619e1a6646d21659801044341f1d333c91ec8185d5e407869e406240d72f108db96a3b421bee417061ac7c40bd76133235d2d)))))
(br 101
(br 156
(br 159
(k 7 12 0x1acccae192a4388bb99521d585c5acda1905761731c5ac3222fa15dd47103f65d07ecedc6840c198b83222c6121fe6a4110121e52045d45c37e840c22756b7123c01837997afbb1ef8bee1ddf88d09986414030c2fa02d0baa993a3a85db46db519c66a1a90d)
(k 7 12 0x714eba805a90cb187801476a6f43e2b8755433298d635e4abba8ae5207cc66c610ee23a061902fa103154ea1ca5edb6a0bd044937f29db1ab84a2833b9ce86463114655ecc05771a16b2a403dac740f983d4ed5dc4240c578f01e0e99f1866a9830bd2f6d0edc43b330740f9ba9096323))
(br 132
(br 159
(k 7 10 0x6ba019d5e4530e2330500d4d742981bca08fc54a983e1fb549981105750757133ca752fa0252475050154de40cd408f28224ff47e56af2ea5f95816750f8561fcf0ac3aa78beda878530f9db8a61f30b33ee4751598cdfa10fa90d)
(k 7 12 0xcc0457598ba2e584497757097908c0f1183adcb9823f059e3ec61f661b3a2e4710f5d2a58c39c58c77eb3152ba09ea58c2497ab84a281a1daeaa48c3315cd404ab8cced52021c5b6123ac780427b70eb72e62fc03c6731cc5e17df9c4258cbf02d72129a082d65214dac8c709d84eba2f09577903))
(br 108
(k 7 10 0x1d4d40f9b38896de303e6cee61a0684e1986a28790d89bf079e3031c6061a462a86d67e102807cc1ffb901f6c61ee73ace1e5ce2436cc3cbf82c2dc9c2b0d7f5ea285a9e4ac3432229e40c15c44d41a2e4b9bd1cd6ebee22f2eb1215c1e1d195509)
(br 84
(k 8 13 0x2d4cd75d408ccd74b4790465a8f0255a398243c0d747d4002664a5a2b40c3b527e1536e4d078c8a9191d00088c4848664502c7ba833a93a952de6ad07819a831d481223c135aae04b1bc818013515d1422f781d353480d48b9090255c32e7e425cc6f8221ded05298d26fd490716136ef23200f010f9253c96aa879110ceb719dce4cea1d4a439d9b387ce842892a802b3672d03e22424e66b4f35e8880f89010a4576b3783dd41b5cc1f9e7185ad66667a25e552cefe1ad34ae54b1ab459b39c609290f030d)
(br 180
(br 68
(k 7 11 0x22126608bc84603ca5261b3a0447e463331a8290504938294f31276b7a368cd9c35fc3f8ff5d40f8e8da45ac4127faea660d7160094828249c645a822f2ea1ac12458a413be5ee228a506a410dc80a098b0f222524e30434291834208bcb584c981866270123e208c7c4cc4e3386dc8091f1024756b330cc67cf0d932d)
(k 8 13 0x31864932d0a5d4298f1e526079b84a40c4996a3c93384a42949976bea0f09030465a588b58909750473b1e59a4c523a83c240c7d47c429bc8b50918c64637f2c4465a66148539e1adf415df47ec11022fa3f63e28a293b114536a0cca76a298b47c463044a75a3f2f2068259912028b6c56616239bc81b5a24257d40325b66b117d42626e460819fc32524e114ac5a115d42d1153a7f2b5f51f91d44ea2958799261e04a06e21b5fc061ac3d41e5a660a5ac59e783db5073b6a158529303c10d))
(br 68
(br 196
(k 7 11 0xab84a742281293330124d62089a44e12ea0162c4547d88b42790955190345c84a2d26024524c4985eaaae12f2064a90f6bb1032e407b5c58198b0224e0742316d6660880c117545051146b8b530db3aa2bc82722819d6842449c49264f16b5e81e93670d7f)
(k 7 12 0x5a3a8b4451fd4818524527152062289cb304d48caa87516998b104999149caa3a169d42d3a8f8b5c1d07e39a06752701ff35afc145a5304818520914c131632aaf203fe6b33931183a879480fb3679d0454f16b1d41e52677f09db3672c526d649aa4a90f29030d))
(k 0 0 0x0)))))))
(br 146
(br 61
(br 169
(k 8 13 0x14ba915523fa02e4f6a1b73e2434358be61d1606f6aa6332b85809493593cd7a03e12d644b7808be41ba48221207b203b336381012ae062ef259966ae19dbdb40bb5804491ac92ae1206438896d090540937b6c58f2333a8b61e17026a046d43682566018462f3cd5088dbae08b180611045b73ed51445e7831b4858da527667cd8d13b9d80b061a4a4d50506889661ab3dbdb6d5d40247f42484a0d8ed4090258f7ea43f1bcd6123580536e7ba8d606bd8b012bb0f29279f)
(k 8 14 0x37805663c80880b586b6600b7ab8480142e0c14b18bbc81d691a86369a922c121d112126a0e912011dd127fa9b2f3074cc2c631779758118d6602825020162c12b357451720504b191cf8233323c4600a3c5987987c8580200803136623d9792d0456b050128a6a1185a020099e125a59ec68a126601dd72cc139e8b3e5988a0a67849296622849ab884640d9824091181202fa0c222d50084b1d48b3350dc2cb3d90b8710b148eb5702c75ac1da9e283b20e85a4816690bd5c17829258cd937b7097903))
(br 81
(br 156
(k 7 12 0xc83319017cb180c7d424191bc0a67179e1bc0a290d2c612676a0740c052f4258ea51401412c666a923284ee6d045161d5b4679e1b4bc46d110dedb9f6a8a078b33588da868a6418b622a1b50a41fbf5220af41e1fa8e77366015d57b16292707)
(k 8 13 0xc81c24cb4cc0f6a31801291901d4972b500c33525fae4530fc80c29048cd4af89262907fee43ccb32e4a463091f579172324383c1c3c8c8f2065a8fd4d20e120246409039335017c9bdcbc80f17c838062f9790ec597206e066f17cb78a0adc2764318c83575073743c8658c3a0a5e22cc12ae04815cc16a04842f909b7092120382878885b84b6800868384a357557012f23b12162cc1c079146a1f6d4341c3703f233b763798118c1725e69212ae062a4b3029a83804b79a80863cf15cd514092b96609b7791917))
(br 86
(k 6 10 0x68324f83a285a3f24f81a45b314a4c7d416d98a43c228ca4c0b037450b1f5172f61e0e6a0533ef62d3b0349bdccf8191f00e2a8a4fdcd989f375981c2c2fcfb720f9f29a9)
(br 156
(k 7 13 0x158be4dd156a1142f9b537a9b902f91240a9e36a17c8f838032ffe780a0e93d48490280cdc3a1bcd60eaf6a8a1206474439ac1c541ac1ed55ecc00df42442838a80d69e22203270701ecc57018871107094900eeade0651413ba8383c13838ea76ae1d058b01907bf065ac4901dac6b3b5703fe4f1050f29)
(k 7 10 0x71e425261e60404814cc64453c8180282ad6227f202524156b6f13c83c5805f25a6f7ef2006f21d058b03e6de2f6fc14230220e0e8dc0de52424a90c8b41a0140cd417c925bc47a48ff8730701c3bcd9ec88ab91be2c07829480d0fb317)))))
(br 86
(br 156
(k 7 13 0x23f047c2287c47cd352033a9b9370783b548f803a0b420a817253ea6e413e7833033b0740fdcd89c0ea515fefc33876a95f51f04e1f5cf03e9e07f95e08054f38504ec636fd4a298233d4dcd981a630e807c16703e762281f053c5f70533702bfefd485874ae4ac541e318e9572fcfa2a9e2ba0835afdd2060a1e765c80a192040abee6e816e5fc158fa07722a0fa929)
(k 7 12 0x1fb30587fef45005a97f01352a4a9011662e564c8522e03ff3b829316aa42d9c3406d480d00b664a8a0685eca6459ae7640421b53276e304b44da90685b488a07acc9c2cd0514ec5c17588057b13aa417b358dc80d5c9b876a9050dd6f620695c1706bfd9a284d1347f402b5d8d485805e28a6ea60a8212f1370db7933503))
(br 156
(br 149
(k 7 11 0xeb599c6b01c0fd998536b0d62212ae8a76821eca43c015731f8203e66045b55cec1dc1454f01e3e450a43745c12b0dca601869b92f91ff01efa22079597a358a57a820fa79721f0fb5a9)
(br 119
(k 6 8 0x179c0b1817984b18180963570c68a15ae89e2b7b007524507c2927b4b1938c80a069d5ac069d4c6e62e09d0456520286d730ac08226d22c9dd473634f07)
(br 169
(k 7 11 0x12923a84e660a2480f0b05171bc0f98c2857ed3c5d5bc1f20dd4162c0898ceade31906ea0a169e0763e08a2a0b9401a781205750b02a2f91f01942eb16d603c14093684474b8c3c15d41fb0822a0f1f5e9720f7515c08e301eebd20a6f0ac258c38fa4d62a090329)
(k 7 11 0x490a681756f1d414179b195c0c8285cf1998bce0454a46b3780e99c0805bd14b184913de866d62903410634118ef6a5ca56120664e0a6f142d63a81f522e16b42d6e515a284892409d5bc0be53d7b5205f2f69e0c69e4f7a660b1613c0902bae780d1f3a88858810482232c6750092bdf01a81bd27a9297f))))
(br 132
(k 6 9 0x1537253d2212a40f1c682ff7e078e6221609c3fe8226a783fe1e520a2a4345bbcc086b0fb0703c0f1ff05b30ed52134d44d7918ea4b72693f2835755489a4e1e70af5ca0f2b09)
(k 8 12 0xb31529e2b31142526d604a4c84079bcaa41ff04c98121e5209e2d76207d98d6b93c84da91fcaeea8a12108264cd4548149ade5522207e7b48685484db81292278734f11052a5260f0d350b0825f2050dc139084a48050b0f25a3caa44fca12d7b2169ac560d24c8b6b24cac8c105ae2c140f32ee4c0f32b0541ff749ac1412825222c12926bd92cc07ed06a5140954b941f722e48413260ff8241f90243c1f9795abaaa404879394db80a09568121e1264c1e6a3064c290f0d0b5d)))))))
(br 95
(br 126
(br 169
(br 99
(br 111
(k 6 9 0x10885e1f32d5cb6eda17c82cd9218650574278f98326cf297b180f9e69ec9f550f11542c27430bc07ac2c3813431f31f0f)
(k 8 13 0x45aec5f30602db53f10f121a08630f10bd341e1dad42a43c58cfe57e502d34d73d90c3cccc401eae6d2620781e0f54f13caf82b83d4d5d4f2160f88cea07cea760fd4b1cf8e54d03e6ca1e09c411f0f33434f0cd0b4d0161ea9e3a44f30f533374640057ecbca91d87aec96a124012f5fb3b57412909c2f922c4f3c3505a7c3c3503d45ee61a83e606dacf87b68f20bdcd06d20bd41ada54efcfb182f010ee02ca9f5755))
(br 104
(k 6 12 0x862610db42e808fa0f513df174870b6a2e8eb3e765398ca70430b374f1f5c13741b5fec6de34186e26179a5b902130f521cdd7ccc13d9194ea8300ab82f998bccbba1b19)
(k 8 12 0x3a4e90105f2631b8303c08c0bf86e16ab602668901e02ce877e098ea138904d3eaa398110503c4e7d3c27895bfc491b43d44f5b1287e8ba43411946f106595240f0f50b6da3e6e6cf166c8cc574dba862430100421c887531cf81e87069e06594eaaa0a078430f4f1b2e61ab05b26e0687aa81f1201f9a92268ff61e5e210cdf9ccc4c0c978ea63368043d41759ec12d1f50cdb86d0f506735cc6689832ca1e363684c057310c1f225547d70448829987d6d7491626179a8489011f5b78c05730f18ce70119670b)))
(br 159
(k 8 12 0x19aa45f27bc8755f408f20042266860b163c9480a1ff0295f5ddd1da17790f266863c809df331f868ea0b8690cd47dc0b50ccd520284419017902ef2002660a87160694ada080519004220579089196740c58574d8b84b98320220a860d3300563dfa99f06a323306411336f11e4ea0d890b4ea538025bb2a91ca5fa7987424cc430f58c350a56c0464bc045f43ca7c173511097504489010d57244ea0045ea40b888355c2db1805cbc45226a023203a01af1df0ff833220497e196b1133050b)
(br 164
(k 8 12 0x13ed44ec6010c14f1f168638336da9180b2d8901107f54278f98bdb41796ef849186d2d8fd8256dc105b110a5b7049c0a5b40417848882f10b149d21f31743d4244c8720a2c310907c5a163b6b026609fa2ca0280ba2324660adfe160351133e48fc58631982f38225d0b622677e3186b2217c83f63a66122d8b6ee3a88889e317f8b64f079799cd4075cd3c36e4a243f040417448cc5219db4f2066636f7cd05cff062c1705eee1b33092719)
(br 149
(k 7 12 0x54855090085a8ed083b1d01017ced04762c1422cec7424ccf2a9c7010ec83c05a4ef0b075e48307404814183a037e5b8ba1e24d1041b53c4bf7d0a1e2f81f369311d090ce1a10ae87479318377c1dbb41f24a79010b332d)
(k 8 13 0x20afa06271c05ede040f0f29f1c95d9b5546e9125ebf6e9415f03f4550b2245ecefa24442dfe1d7243f43ae4aec2c820a3203a18b4979982f0f031250e9699c0876ae0ccbc6e8cae757af1df36833dde901441dd06c2e5e22138ec770586cd6446419968111d0cd8c3ab08ae1d1113c661b632705ec68539c5eae10774e520978884d250c5dc37220232f21215f1c2a5958c4e790d2f2b70db7705ebe838e5d608be39c5e8212f2ae084ec189dc09ba2f094d011929)))))
(br 146
(br 169
(br 156
(k 8 12 0x34a10ca07ea8589da89c530161e8bb5139d863a96781aa615e0817ab281e263e0ccee1eea689179e5099b1da83307b181e520a85e330cc32cac7164f06678874f158d21e15d980fc12904ccf758b2708b276311645632f902f905878a285367a2a783f5ccf06a161e6789e2dd40d43c43c520bc53c690f0b334d50f11cd04990f58b13b56d0bcce2b055948506f686f4200f127b50a7053c561821e212429482c3f5c0f03ca4398fc59ce03c7cbc42c4c45458d767a28340f4593da866273b11f23383a963df)
(br 196
(k 7 10 0xf6013540b01571aa08e1c3602126a8062c07ea8b50d010b6d1d475b3016dace1986c4f0a0255c2a1a46cb6da023200b0f831f0078788c60c2cdc1d5062c54078498e1609dd62c0122dd56c6b9aedf2ca2709e8bcfb5456d81)
(k 8 12 0x13c19d40b1321db2992b02cae114241b2905b6c483e1de010f859f85218fb4ca0bc77c4c02161e4c866008785c59d8372b8582a633100513160483e1636a059431a15a4be40b02f7c0b73130126243a7d81b6d89010fb5c70b94f015cb2b15cdab31cc253da4c41b9da1e207983282522b9da36b487884a7873ed195a41fa63ab465ed418b5f073148a958650aa0c5ec8655737c1e21954dcc6e574f15cad6d8b0b79)))
(br 163
(br 179
(k 7 11 0x585cb40aad8be040f648362f6d05505f4695b89eae0bcfa562a17c9417690f2914c1787eaf8af9205dd85b0b66a5f0205efa6b821e8165ed2da0155fed790db795f0f91b40fd858e8be2a6a8202d9a9e5045b2f1553328bc583986c7cc128797b685e9137522f2c607cd940b1a43cf4912f570bc079e8bdcc17fb4d50474c481f22362440f893d0ca1e3ba2f0b1d09)
(k 7 10 0x7885865732b9966e858ea7863653a817f7858ec58318788b958ea31b2863653a82a56f25233817958eb162b02408258160c58ca34958ca2bdf096345081152b33861911d1160f357507e2b5706d163f02f7d172b152a44f17bb86c163a0bddc171b2a46d750b0fefb3))
(k 8 13 0x96d0da1d69204139e660ce06a51417c8accc028785f36b5246031c5daa29988aae08b0969790777929598f2771798481a0cfa45e61202af1206a69015ae88da112d23a291b4991a42c762c044f8d62d14cc025a4c42e4f02e2de605d4014488c0756ba2850766c8b009690f31136851d4fb0181a902c6336a7803168979224ee18c2566da0769f6120d316131202af8e18c943a0bdb4c603da4760c6902c76240b0be6d03c25a41602c7017b915da86918896d2247400ad86d2f9b44d98178bc462022b3723792d)))
(br 156
(br 214
(br 82
(k 7 12 0x18c0fbb8cc199b595724f30eb191867a9074cc670d0ce3a284be74aeeafe1be12409796c810518d5ccd0c04948d7810266609b6a180b22dcc4dd481419b5726b87f7c6d73634f18c5098c7c440bd70a77245b9ba8045041f0f1094f3292f00d0ba709f5cb91486a730b75310246a730c75231b7b82208a198c83231f044d56d75b91b07)
(k 8 13 0x7318f80717252c63e8210cc62114b2e68ae335098d9a15ca505d40a5d41a29a2ce81150bf812291fcc58ccc01a1e616d607983c46620cbd5ca404cbcc9933633107a71140544427d714222d72f1fc2aca0f021ae132f32b86eee0e08a047f213334327477368a66e15073f81179eda0e26aeea07cea0e5486d2f1f0453a538ca3e03d60cdaea0f9f7240a746d0eada5e60e3e61d46d088f87a826113687881f6db90440f83b6cc8861521e27e20fbe1f89d514cc8320c096d6557634f))
(br 186
(k 8 13 0x1162687020cf8b810490ccc1b5162c32c59dabb186487b186d08a2ab808c0b199bf8088aa2916a93f8e80f3b03f3b6088a281d13ec44eccd0c453488a81115a73c0153c7e8a431ec1e3f6902227b4b2c59db18c8148343363a906f04accf04da45088b5cbc29653a8136be08ed0c1f8ab6a443149db1a783b6321825e533d99f89e27886621235f04d73b290f01167ba978c6290ea260da3f9e3b634f658b07)
(br 193
(k 8 11 0xc602b09576301f32982c23a758b9d4514382530cc9e198e95c1d6ba843f1c0d95902573b06dc90be843c27dc199d4b1918561101109331d1421e088c26d0ec8a22faaeea00a1f524099b1bf83f620cda8a3e114444f6d7507ec3e75326a41f22dd42e889d4ec7d4bcc4f15e081a755335c20c6df47cd78101f11f07cbcea58c058d99c521a0639e35c90da6b42458a46d0b3b750f07)
(br 169
(k 7 11 0x8b078f806914ac9e3f60d89e0f345a28fe781343052654f0a49e118d878f89e148469eca4087ea125e1950c46365782279ae1e5383c6b87d153e0413f5d14cf1f6329c328cf3f12519b1a785e4145afc6b9fa90424d70bc44c2c3d0cec1513c7c0b07c15292b0a43c3403c53d16b906c621f9e47c9798640ac0f16f7252ff3363a9)
(k 7 11 0xaea41991e390a5708ccc0299bf8cf608f8741a859d451da2333430660a810ca2d81f92fa2783f5f4427bd83ecf0af0514443b307b4cd0c64198572b451f91147dc571f04313d168a0a3215c2417fa28262784a182999d840d980fc9091f30ccb65e45832334f05a963)))))
(br 111
(br 82
(br 169
(k 7 12 0x351045ca1b9a8475168e60685ea836a19f8c9d0db4086f6824e320681e26a07aaf80f1e97d0344135b901b303e8207cc65aa2706e584e0d1a84e0d5d0f10bdc62068d418b49749c3c41f6ab5c1a351749d050c24139784e1e24f1740d13a197d04a40f510f54433a988852d219d75cd710c7c03d6d5043ee69a4890f54d8faba9a8b5106233a3e20cdb9e89750d0b)
(k 6 10 0x1b6240788f98dfe7f32f19090e91d03e62608a14b5b424214c64e12328607cce60f9b6ce809245f4042f11787cc1f21a0938cd985a02474860e87b311f811830086dc824b4cc2f9d23))
(k 7 11 0x16aa58c1c0105c8096998e9186d21c041c0a808cd98271901c27197903f2663a43e7824e86058243d4b304b980c839a7a80dc83d98a8320b4ccc11a85a6772460c9cc5a124657ecc114f26244a18f9848ea782d1d0bc32ae41c54a4138dae63e62d00e2a1d41dcee6cc2f04e323e605e020f98bc9c65cc3547cc5aa199c485e2e9a83e62f27191d092b))
(br 186
(k 7 9 0x11424ccf22d06109331160f096d053170602f164485c3c255d0c01319b24d45bc95c0104401db09330a407808a412a1c3cc425b5fc0629bba8607d98a45fdb882bf160a5040fd7944341314d458862198922521050c4101890f0919)
(br 176
(k 7 12 0x418b552162a42c24449d3fb2831058093105d4968081220948ae16ea338b402d9dfea4fc0661602ae9d0cc33317f0122219ba8da03120ae221e55c050c05bcbf9b33a534e1490c1e21676ada014139a0c19dcecc523fe0cdfc46b387066fe36c4848093310c33548752f6d7f17166839d2907f6d4f3009d6249d2a4896d7f670b0f)
(k 8 13 0x12d3f1063fe004b61c3c0f20c87012d0650c16ef8d622ff7e0780e9f8096800b5828c63c8096bf8fe231ff8c3f6b0117fba7190420a531680a1858ea650641ebe521d4830ca0ee8178808c90cea3f032ce29b5a085c5807aa0858a41042c762420df80c9d486d66a23d48f76f127aa0df88610d06243d42c16c182c0c9d4d45aba80f56b0f99da1a098a68ea03a165d076f286d683161120223c702e0e98919680c4bc2c04640c4943a5afe224292fd717b8752f311ae2d6b1ecc44f32941430f09)))))))
(br 88
(br 186
(br 94
(br 156
(k 7 11 0x22b6b18cf0319e8aea15c4d0c0fa288a433b0fc4bd452f476d58ccc015fdd41d185fd6206e24281025e3e6a8a2210ccc7445031a41d408443f693b63191ba15811958c15048184f3595444328fe89422ea0a398ae73651307)
(k 7 13 0xd3019093d698091903aa9a80f8895fcd43a128cde1209eb4c00092978cf68788008443a33da82aaf2be58829410247ea025d4191fb08a0db9eb4d743c821dcde555a60f020d4179958de554641aa299a2ff2a852b7669f8bc818b87ea6e8b82b4908115559983e928a8c9489a0a0fa5e0b8d64a0e2a873f030417d05d4f740ba9c38660b9fe84829cde13d43))
(br 104
(br 163
(k 6 9 0x13c5dd334bc8ba0db4cd3268fabc8fc83c5d368862206d242b2f255b8bd2f1025e563f1506d3e1a5b4222506c5d0c3f041fa1821a09f8a8197345d0c3c434d3b)
(br 82
(k 6 10 0x35d4f84fd17704656903428fd0c2e818073ee255813be551f8ba3350b6a0be0a18d83697af68aa3f0f9348dbae23ecab0f12f20da8e1d73b9f07)
(k 8 12 0x562e06f20ec0c8102a4d3b03791fc9f0eda40c17174860bc2a9f3f6a0fc67c86760e3f90c1729c9ad206f23ea5e610c0321791745d21806d2f23ea0ba06df791740440c85bef23ea3f21be06ba9f13dc286408256937d740c31a7cf8409967c369e863eb6a1760420ae81a7c00ec6854f74f104fc9a8676660ba118f810b1a75d030564f079f03c54e08120454c71ee5e1e25611ee1e24a9f17a658f71b4f43c1)))
(br 99
(br 101
(k 7 10 0xb8d36fcba60687422868d61f332e6843229fa9078d5c336f6fce33f53047cc3c4ac5d2f50c21dedbd38ba172f41a9740c049f7fb532ccb5bc4996b7588d85da47f0c8f82e19384179f33430f)
(br 113
(k 6 9 0x2f41e0b8631f1d4b5634f1075147f2b98d0d3e7c1e45c459f4f0d4088fcf87aa97a3f8ba0f6a03c6d45d0b878f8424f2dc5da4172f82e5dbd79d3)
(k 8 12 0xaa1e253bc8078a61e23e63627cd23a6205d0c8a790f233610f12f2b155a6188f2abc617a419b57df8cbcae040f0f20600d0f343e0d2b0431d2e81d3b285e4f0780eaad307c570ebc8320f838d8fe0f8ce9809a60c81f30f071b850f3ca0b95cf2cd428f2570d2b091731b83d78c37854f162d2430f036b15c2b03d967c4f87d3c1ea75510c5d3a90e245d1a48ae20ebc8189e0f071b13)))
(br 129
(k 8 14 0x16a0788343e4d301e256d3ed7907a321d4084d0769de48a066a3853e607a78af80e63068561b9343b9a0609a9e2b034502d330ec64757d40dc3313034f4f13103c0cc327abeba76ed20f39603ef43c4f45f07907cb17c3c4ac6c72bc97abea0b4be7e2bd0f1d35d0c69e03b03071958c428398d3c53da407318f80389a4814350ed04fccf07704ad167c0cc54ac004c25a2782999b809819986b099985613c1070ac646c2f1f8ac1e07666be60c8cd75041c66662215f3e13d02b45190194f3b0707a13e10d67e4f05339f43)
(k 7 11 0x2040a666e06d30ae7c189af3c9f1904406168098ccc4143bc9e80d87861031ac7e0e810fc14ccdc03a763240814ccff74179b8f26083c1c6cac830feb040353709ba2f14f863c26603e7c1be1193d43)))))
(br 179
(br 184
(br 146
(k 7 11 0x7894e290f506819570658f04b72d08b9f341053a62dd7c41e3279624cb4149786dce320cb19280bc3c424ac064a504230f1d30662c192b8dd196393ed5f0a65707012ae1d193500f99195848092b3043e0f14f291836e1f8b17)
(br 126
(k 7 11 0x12890288cb42d4889a42061769c3f820b53406efbf8ea29da4b474cc0f69c3efe538183d89755702993d707b0a269484a4fb3888f317e87e5a41f2220aea108f45f2eb5d38ed1cc7c57c608b47c4713b5d1f19)
(k 8 11 0x294f499264d890529e0a75e4c2114d3a1825d703a73092f70526e0e8a425041a560769c0bf5a43424cde9c374d1f92d03b4e0a65e22109a7a69d9883499ba9c2068b42d341685c8c0626689417f305c3c424ac14c382199db84863c219b5c6a0d1885d39e82309988376b148581de3012d70a6b94a18192927b8340d00c336e01864a75c890cba87e4c190320ee60b40cdc2a066c4018fc8326a12231d2b1b)))
(br 196
(k 8 12 0x15a4c646c0724d4e0be820f3b1f19d30458b8fd95a9c2b5387637260604a3f602d56241c2242e9d260607eccdfc340acf5fc6097fb5c153f9980d253bab8181da9cbfc3bd7030d8aeaa328a3f83a0719807849eabc483d0495cb61d5522c6b09094b65e607dcec02ed92f3e99263632ea0ec27828434e26a9cc42c278e87e76d20ac340a2bd38561584e4c57a7310762a870d66e21933f250300941250247f2baffa0c1e7ea1123b8fb41d380966c487859e89e9302a560f2781fb07932501f3130f0b1b43)
(br 190
(k 8 11 0xd30661e2ab26126aa4a0b0f90b9ae0b9f82fa6d25a0180624c0c944981f6af8688b498a43e2538ac0788dc9eb818a7498186893d70a47ec0c8785799d85f5c3e25a3e0cb264204b84370f329a7d35d14ed214ae80aa729ca4942b709e82561096145d12948d80a1260ca78fc92948f43185eeb793158321e5237ae29c564a016af4e0f3d053262e958d86829690b5260d0b526064a02a07621b8864cfd48f173f43)
(br 202
(k 7 11 0x2ab4c2c0f29752283a9980c0c51666eba6d23a009268ce9ba8d317cc99261374c2c3e41347ec3fa6d25a4a08589190290292ebb8818090f0071f0f7107c8b1497881fbd1052215b1f7119d35d0632504a3f21e13dc94bcc27b92a9842a7b92838211e8243f6935c7e0a4a320603f6824a3489a8a028bd44d310d89a0f3d251f900e5205d71c3da6900a1e298b40bae4f7253f3343)
(k 7 12 0x45431741a060aa7f44869690c0d0b5745d1554cae6f95d8c6b954b41a1e21834bcc940dc4037ae14e1fb25d7415d036995444e9807a89878d954341c348e807c7d64c550f11543e418ebb4969280fd92819fc930789680788fd928afd250b4847f0bc4b77c2c3e47f00f1f90fd9281893b703c4c4b5a4343190a1fb4107ef5c94538b5a406c3c4ad4e0f250d4333)))))
(br 193
(br 156
(k 7 12 0x55571a4751e0fd9543e0e0fd833c08398c7d740a41d54560a58c07e785611c1071f0d074c13f07ec22f3cfc7d040e9bdc3f16aa04629571deb8061d1fb33d5435c226a4667b18fa780240c7ec6d0d194651e848fc865b10f345e78467d0499704ad14298162c8b298056305878387a318f78c631f1c415fc27a28850f3b2975)
(br 180
(br 126
(k 6 9 0x3047d8e746701ecf020e0ec5fe1f630ebf926048841e57dc24a69c0c230ccca5ea2044666221fc46663a048426b0b4981968073c9798cc295775)
(k 8 12 0x451428a661179cc6f2142668a1f88112975792f70765212c985647984633c84d3a28f89268b0ac23935ff06e161587e34e07f5a5d5179c070f35009a73064c092b450d009637f4782284b1852230f22c1e445d4a479228497b8182d47b1852233c94e8a063e23a8bdcb10f350a1032358869e82d230ca67931633a561a3c88c328fc948521691878f2158f88e753079a9820f0d93031b))
(br 196
(k 7 10 0x1f55070a1309f8856a72aaff8093309aa737530dc12afce068a1556a05878381e07c9818680a4086c7f3d1e45745030901fadb9ea9c583f9295c4595c96dc1e0726074cc051eab8123d0f0b75)
(br 132
(k 5 8 0xe14ba8551d89455cf03450452b169d40c1f0d6332b94bae982b2300e2c03295579)
(br 204
(k 8 12 0x1c51e3303b3103453a8ea1f112608437276e29d8c931f50b03d71d4368f01615dffe4c0bcdffe4dd75c0fc4ad1414824443ac606b2f31129751f9033100194d3b18d60f42e9c0757d49e160a0d6170a212975d3791d418ccc8cb4169181e19b1c98180fd7d6c4b4290f1acea10b3c994e048a4b13f52b19c63338dc99883d2d3385aea5383c0c2f3c0300e9c00f2cc4ac1173e75d419889d493032d790d)
(k 8 10 0xaa1e21c40caa0258cce4c942a8386307930f8078d9541c1199968639303b50d23ca7030198d878958c603930d0110ea08f8631101d3e980607557901e22a80e4c557525055250f1163da1f11f03ca40f0ce0e630940f064c341cc3c55445a08aa0fa0cf98f882b0d03a3e75d304326ab961d74c6355257915407033a806df02d1f90331042eba60181c372d55791d403c1d5604c12983e7408bc8ca465a53a4c070f030d0b0f9))))))
(br 207
(br 156
(br 174
(k 7 11 0x7383b16052767e820c60789f88ca3f9f16aa0f8769fa6087c7c41fb0cb823ed26b8aeaa1184c7cd4090fd8328284aa8921304cc6ca3f9e9e03c62c7e1f11809850fd81981df8fa65b100cae123f20f32147d048be2ca7e2179947e2f3c45903620bc3c4a43ec204a437232f7d0f4242322dcc2a1d65c12b)
(br 164
(k 7 11 0xba2c1487a0509c59da08a6050337e05f34191dde859e86b3b00ac62e121c70403e08f8335958c5cbd05e27a65cd0b3b290f0263e85052ca04596c40e91eb90a051489b880eb2e087ec6b029d83f6266617d824852ca13071aeca0a4a7608b0765cf1f634f01cce3883e0e2e01b623f666199a8332f0246c04999fa81997c7b948e2334f07a11b2b8823093317c12b)
(k 6 8 0x5b5824748c148ac7ec3e0d824850f9b916291355070dd160c9483c5618c64048a43c560e3eba11856fe33c7c0902c4d54036090f129c12b070d)))
(br 161
(br 180
(k 7 11 0x32569329028936b3708c84148c856e70b8a4d60e1ae4c35919585f70517ddce0f65a733090d76207858172295a9c433585c521e127a6b8526ba19d809878d881a7383c8c240f19864a4ac15b581f36b329c46507092c4e22487cc1c4c49148cc98d82917a161e7608c121e2109ac2cb41b824a69c37052ca6b0993d3)
(br 164
(k 8 12 0xdcbed0a03dac264a034941c009a711690d0fe630903f2c6264a6610a563f20270ae25f605a22661a0fd93dc22b8832178481226663f24b9e0279e078500243c7e58c37ba3fc7e73c0253cc48b0381412829eee24a3499f0a0258c0c8247e73c3184b6c63194f725333b0cc5745030a292b88b11903bae12588244ccc7e40bd464c266766a06dc40f13d7cccc6a03666456915c94bdc93538681b39958b5c23f50d62a37933fc1)
(k 7 11 0x2ada8788c7260a709633324cd32a85b887c809b199819d8b19fdc5a49403f79e564a29d26498faeb8fc3b316903fb793016af4e298249308c255d54d5140483c4521585e6c1198883c64ed42514a4c0719b042c3e412b881c3f98c242666539dca72c4b4cf3da405d38121393350d)))
(br 146
(k 6 11 0x573515c3a028bd328284b1bc881099a86a1a18c3fda0f87c4d45718c3e42c0ed04a409a0c596ac10f1376dc3e2ef20e4980f10949bc92649bc8f2161f2056122379172d)
(br 126
(k 7 10 0x14e0769da41f176315604c08383b0519c7c09811929c07065e47c6b839db1ae81246c66bac63c81e4bfdae5f266ba46348461986616d6118dae8e968520a69c6533c983c1c16a3ee662207b3bf99e792d0d)
(br 111
(k 7 10 0x8a038132e8396b185d071aec61d01232c9eb8ad74b48c01fce2958958d641b3c9ce813931e411174accc8cb4341f8ac93536083c1c07c8dc4119d826691f073503384c1f064c0701f04ac09838786826318c8761db29ac290c926d6ce0a43d43e649a4898382983ed3ec53174b585ac2b248f43d35eed5865931823a561785d65b10f09233343)
(k 7 9 0x2f05114258c014a7097963192c4c6232d0d6828b5f8d76253813410f0b05e878919585d03a76bee834e1a9043c250c0230667623c918092b0130b0f8941a1a742c4cc7e436e785666de663024670b0f7f0d))))))
(br 180
(k 8 11 0x8cd64c8b308a4ac14878925f077ae53263ea078676a07a4cd4342b00c8b753502d1618c269c078849c252118d42c3c7d40f0fe661b42c533b6a03c2cd434f4078af981e203858a41a1e00c321e2019a8320d41c5bebbc818fa8364c6c0199e1d8880b62fe660b42d0fb529c1f9f3a3a9163f61689367149789262d0f1b50ce852f306f0211333b14e0f0b19e4d1622dd4a73c1c31d381f9e1053c293cb07e6f4044142795d4032d79d3)
(br 196
(k 7 10 0x7e3c0f838b8818f00c570faa838587f930551883c99fa8670d86d8955073f80c2c343c84a2c6d0f88aa313f59307489d149805d31e41e7afe03d5405d304c6c1c2dd47f4081f1b7502c3467da99ebfe17e9d81819575545)
(k 8 12 0x1261a159261ad3791e44981e7a078d81fa7961481fb6083c992868ea07e40c5eb95d74c750381e25a60a2c6555e40b7974c1eafa8b5344e9fcf69c53930092f1ea799cc3c342c3e419a28159798521f3a2274c0f1b071fc9308819986b0407885adca7498fa856159e81e22b1b0d29c563a8c7260e958d85a2782963930e89a5a3f206620c6634e2696831148fcbae9bcb4809aa8ab820e1a60e162ab4ca5d43f1179ec15545056620531e2d371580e198b5503e9e2d0520eaa75d37917)))))))
(br 81
(br 179
(br 184
(br 146
(k 8 13 0x1a12230dcd9012aebe82520d21e212291880941d90630941374523184878af87a1e9880e0e968885d381e909896e0c8b43fa2badda4f42c2f322432da104a45408252bf632035701302047b4d232c6bf262cc7cb3a70dc8c02e691f52706444546e1b9022e558ca2abe1e2529e0543a0603fa4e89691901c323e232e40aa0af80aa0506e45ca62c1b0a82b162b9963a1203862d92d0d06fb2208c1810f117290d92d37232b)
(br 126
(br 163
(k 6 8 0x3b2d6081f2221af644ddd1ac2405b385aad893de3044124987887a2084ab842094d290d6163942c241da0afa2c4d4f05)
(k 8 13 0x5213c614b284de3134a59c134a54e06893d05c7f21a78288b050240a5a231d45b120163b22035ac840cbcc07d7cb427d3a1e086b029b85f048140fb94fdabe1e3befe0b47f416d7fc3e41f16f6888d402a782d0b09df05a46429a0150c5f3b42cb474cc089df48a79845fdac0b5362448f1a9c41297f3d052a70e7c63fa1f62694e7ff222103012fe0c425348f640d0a4f40ec7122048f44435fc3b0244262270357))
(br 161
(k 8 14 0x412707084a2f945c94835049c058c4240d0357c43b41d908c84b53418848136e0d1237a066440f321d70d262f653260dc42461b89a4e0a0156f726929ec7e4c15989a33ae0b8c115d7269394a79661a75cf40dec57cc4a13cca45fb3d0b9fd0ca422997582353b19a184248884a4370a43c43a4d4f27a70321e2733f9a44a60c94c5415048e8c13d0d8fe673090754c1715ad06e5990e483b420e99d384d210d4748c571b8d9c9208a94818b4963b25a910d2b)
(k 7 15 0x23312d00a533b4315c27e94fdaa66a0647f2d7b3a8afae0ad4ea66a298fe237f6bfe168254d190ed0f91116d4dfcbdc16c64458d066615d0c058674e1885cad7fca9ad7f0d013c23114817d0431e13b19bfd3966109ace331b105c62125605f8c0a1fc328253164e14912be1942db20cafb8c1d2300b06582be7ae2743294f0460bb6434b46cb04a41a86192b1b))))
(br 178
(br 196
(k 7 12 0x1727e171727e0f0b888269983c8cc40685f6a19fd0bed425b8fd16c442c8a00c0d2fd4d03454b603cc456fed21e936072f10b632222b1f6fb24c07edc98e9fd0f118f72227e0f0ff162e0e819e380c74bc4638e888581a268589a8a3fc998f78d93f4585b1937c091342f163fa06c20ba2c7f45ad27)
(br 132
(k 6 7 0xa74caa3209c7f4056303052050158c0cd334c3c407e98596f782b7f0410b4d1fc0f1692b2d0d)
(br 204
(k 7 10 0x1f8ad0ad3dcc40cd95b84d231498e985b318c8522dbe852c606aa568a40503c4fc4f07864b28789f94ec81e3fb72700da608aa806268061e522331c700b3f15aa81e0b03c57b2520f43c9a0ff9652932b310d)
(k 7 10 0x195948523e208858682dd30a434060d8340796066320329272500655cb0a43406da81a3e01c58271901949281a03ca4c414aa834471c3f2a806018645ba6018655494128b63f40b4f43cc4221a161f2698340d2b1141a22929381a69834442c4d0ad15260c80d8e520189ba6018edc80f2907b7a2b930d31ad))))
(br 190
(br 164
(k 7 10 0x1b62407948c67e364e0f43d6d8931e98530f318c977138e8540c02cdc5c054485ca729d3054152906e15293b030561a498ac2b27290b4c93683b1397ab1b29f8d838448688a0247f423124e7a0a47fda148fc941584835140d5c1281a04758197e80d03150090243e24f5b4270585a139843f1ec4866c5a4741265ee2707f69be6db13d570616d690884adea8f6333)
(k 7 11 0x36893059fb18b10f90364644d883f890b691d2d01a271531858b49689c8a3a11574078ac25164eae060571e1380da64a5a0a45606ba20d5429158181588ae9b624341c05cc62dd30d2c218deca554941a6c5a602da554b474771283e8a6a05256064987f4d743f13c1e3f1743c4bfc2b0ac2562d2158fd141eb688a17ad1f8ba0b16292719))
(br 196
(br 163
(k 8 13 0x1ac5f55364be07958246c0584916a60257c0f0b113d117ba090255424584240c911b5a403dfcc7f522ee2684e558b086161ea67bc6268aa1d57e4c7d42fc9b4f940d9542402445ec1b06c3f46255690aa16a67a1f6e07ec4551d8581f5f930ec3e36aac5826f6bb8940f10963b20fe221f26d5f22c5da5ec2b1ea2c8bd90ec3ee551347da5140fd8eda4059a4edbec3d1f54307b6603877ed0f8bd8214d36b4d883dd92f85e2c9cfc1383ccc0a96cec090549b164e063941e120889e3a0f8bd305)
(k 8 13 0xfd86bf89a7f3245a8fd97ab7c340c0d2123b12ea5387658a847ec8c4988c1a620614e123b138e17a9afbe6100c028fe80b62fe3f60da7a128106c4a1809308b10588d39221a7a078210491e99543d03c36271c088374c034ff5b5220eb121a2205a99ebf8026c4cc0903c3624f50c22bb86b371ea98340f498768627114ac240d5c53013dcb645c9fa6551fb02a1b8260d571c07e6ed63686166aeaa118dc481a1348cf653869880bda86916f6561be135bd4bd71cdf17a97d9da18175b5085b8b1fd163be5f677270307))
(br 202
(br 181
(k 8 13 0x228459384ebfda1687c8ea2718805750b691d09c2e0f89da403d55ae1fb231f87cb4948918cae1d5f0a40fc3e4c52be029090b4f5543c9a161f21547ebe196bfa60742d54441d118be7f122681e4d1d1498b4e384e32a0441079da6927e10d2df0f0929094093d194e13d27a70947f9270634122c9d341e7a0a3498e0fe631136df8b4b7d814cf5b53f41fb17e93dc3f2d23ea0a41ffc2051a4da0fb88a281f2f7da2980aff202f69289ea0a7dac22083f416fc698b102054fd00fd050f6929273f43)
(k 8 13 0x18e55478ba0a71c6945310314e8663e9955b42d13817c3db3a65a272502931030aebe4587c53b3a60a40f0b03c8b14b7a811632bf6af87c94e2b9187da5571c14e9ae84e364272f53f1b1aa253f05ea5307fa1f3be5f617994fac9c0d0c1c251884b1236f1c442ebb9ae34a29746b948fc6bad974150c940c0f8e83f2d2502c3e016d21e538eaa0f6b443082f64d8b050bf161086c5fa7eb84d27a867e13caa2a00a86089ea0a681e87e8fd50dc25f05cb11ea6836f655690f292719))
(br 181
(k 8 12 0x9caad28a29c56d21f2d0aad2ea3a1383f61709caad2062a87c6b918163f98c3c69f7c1f1fcdad208d543e47ecb71a61f23e425a4a1a6552fb1287c8ea448475c931483a466213c7ef4c07848a463235569c71124a111fc0329c1e2b7f6f1ed31c07ae369fc07621fc2ca7d91fd7c1e085a5b2565a1a03ee2253b68b434a71143f6821583f5c630c74e123182e98148789369ce72b07869289a0953424036109b164f0504aed1698c242513cb7e169b1a70c61fb2518c44816d292743)
(k 7 10 0xa745026250c0fed0d8e8a04c486b4caa1571c5d155140d2b039b03e292706814848de04890486c8c2797983c174c2b04a638e0b8a456ba1b24a561a054a64a17430b40d1f101a2a06a9e4a849c0c0fe38d97d0d5507)))))))
(br 186
(br 119
(br 163
(k 8 13 0x18e7c8605d143e4321054a4fc16da40cbe0955465bd9a46c24290f8da54888ce1b6369225826087ea2236845a4ed0cf43c4910d3e7f003c11da186b5b9f1510c3ca53c5f7283c0a819140f43062f2453488a31b490cf4639f610ff180f173f0127d34b187d15c110c2e1e5256063253b83b0f95b03430123ca081af81f44455541f56ca40c5c03a19ec3a508194214be8882e4f639f8b)
(k 8 14 0x31818b19e83f15b1cfbf805ee4a62c0557dca4ac7e0a4c42e1e0623e04fe09e3bc5d5a84053bc78fe9164f2df873c17dd7d6fc211ebe2a9f825381a8f408a97981bc83e8a8278a9b6d4a900d3f163fa45e7dc94e196b923d037b5a2a9f820b97c434f0f291f4be1ae7f84558b0a4aa658d878482a07c1a2a6f83e5e61833e2e550db6b98f983a5f48f7317030b62eaa23cdbc6361e560e022120e0117506c4818ed9b44515fcf422b680945630558b044ac241e7c02514790da10357))
(br 129
(br 161
(br 163
(k 6 9 0x17e2c2db7eb7da58c03d24244f6ca2c15345d31bd86f99a18665d7905ea1fd01413be66d23a015ec50a4943c656029ae2c2f53c07413b092e94f252915)
(k 8 13 0x6e9e4d4591234a284bbb7e85e7021a514249ff87f5dc324946f33b089ff9fdd8d841aa2d0845770290a5fe44756ac6a82909117f9054bce04c1408df3ff115fe58c1fd771144586a4450c68adfa0762a1fd1fe4475417aa48d94d0ab5979d5835888481132949ac56040a704440a6ad24ab7482c58cf2508b5d08382f5771fcf7c0297a8bccef5604d05e91e56bc62d4f20a29092f508b05151fc3a5d116ba104d1d0b45445a093446ac168ab7c22d60e8718e87d8bd1d7f31fd0fe77e37df18c1e6ddfccbf0fb2f511096133))
(k 7 13 0x19bf88620c11a1759f0703a2f5334f8c81d464a41403d96ac6e14832921219864167c6cb684f15b4869df65191b630752909012c608a12c6321ac11329aca4546b148483cfc080c2693d888bd5b50c3099bac4942430862f534988a60d8c2b8cdac708537273116d7f03534bab085a37c6c0f296963193d))
(br 99
(br 161
(br 184
(k 6 10 0xe714a08aa0958cba82bf4e104c53434bb86c8bc205dc10ff65f08860d8a575040e9cf8c9262560b8824a158be835a0788ac73e505f732692a0a484d25058b)
(br 169
(k 8 12 0xa71177a0a268348b07828889a0d914354e4591641d905c3c177c1bea9dcc11af3e84771dc8ba1e31fd1031f2a111036296535ef87d8295f13e730f45de81495e58529aca3bb542f5a103dbf78fa4199ac57c6a66a8fe5e61587f9aa2f31bf5dc5d114769bbfae1582f1606c19332f56a8ee7f6fd8fb0bcdaade23fa3b969aa095dc7f4220ffcbf604aff23fbd31ea0973dbf77d8c03c35b50f103ee4525ea26b584d258ba149)
(k 7 11 0x79294d48691a928df639f330633b190ff2810c97a82f519df3b4bcc2f57700f1b3ba7ed49f769db099a18174d1c2d250cf8e8221fd0d685fcdf37c22c2c645817cf4d1902ec64d07fad0749ac23fa34ab58caea406f084fd0a4c58088ca8524a1e32b5745)))
(br 155
(k 6 8 0x31c5bc81122db5143cb6822df638307011334302e70af4a60c31149283e98435088b15a2b1998bde11ac05bd8b304fa60b99597a730f079f)
(k 8 12 0x19b0a0c09ac26606656c21983c45b50e2448a182694a1888c879910693691756a80d0ad155c1da1914ea32228f2866622fe0cdfc1d17a8cc26a188b6b1d2a888c82e2f43e7caa0e0a03ca43547f41c6619751547402266fe1bf6a1e0f3f7a094aa158d8dfab22c730f6d9f0704fd7fb6a878c15a2916f2c21282b079f2f5194903c5205ea320eaa0c8730c87838d81700a0eab160d28b525637cdfbd398387cfb282b076adbd8b9f0c2df69790456d5706c0f2919430a4f2044a46427cbd77c2f511337f3d63)))
(br 104
(br 169
(k 8 11 0x191b2f6ac13fd23283dd0646c0ec4a1f3f56ca20f4caa458ea0cb1a79ae751565ea0d3ade87cf82841b28daea3586333134648320ecb288ee8197515856d60fc1ed95503e7d94543f3a81e566f0235925d20643c6c813704bb20ed6c64252f301e2e07ba4a10fb256fd09a2e01f162f7a3d81f164a3fa3f865250f0953446ac2d8ca3d42065560cb5a087f0e7189ed6371f21163c60f4996044f13c3f0fe332d59d22df18cde80fd50bcc2f3456fc08d945a138c8b6b19251503)
(br 159
(k 6 9 0xa1032ad8c229dc083d113a82ff34844ed8c6417cf69c129a40d3c033b011413d1140e2de43382825050327c9f0c9d963199281c080f250da9)
(k 8 11 0x18da6a40c318bcda4408a98c9a2e322046419639f03b61030ee045ea7817982a0a682f3050225e7c25fb4878031515866630fc11943063834305e6eb0219c2286754089a269ffb18c8321fd0cc32764089a3222268dc1bafe0484408b8c20ac0b4a2e484255814429a2282f51925152f302bc601534bcc26b7ebb89e71ec85d2688dc8251508b5b08be453bc78112d8a84f054d193ff0379)))
(br 94
(k 8 14 0x1d1a82a4d6903004179490f257c6c22aa60ac0818b9022b8187a05639f204030ceee64a99ef186719053790308604bcc81c949006631918d02667e278208d53514ce3233054303fdd810d62a24d58199c5f299e89f631140c4d339049e4579045433a888cec63215622c61d0d62286509140c18ef7749f3e660afe1067fba27d96ac15524d62a194ff760407f47e220d6a4d58193e319559455111073eea22894d94d030507)
(k 7 9 0x2ac6e0667064c6033bd9f4f376c8280663023b247a9bc8c64491444641101822c6667a20d8c13cec0e3c319f8ac630fc44f40ca23ba9e0a3201a3c0519308875307fba2302660643b8f030de044f050743))))))
(br 200
(br 161
(br 184
(k 7 14 0x1525501ad7a0a509dd2444242f942e96f080d0b54809312d4d05d35752ac58b709458c40789880d0f118c1b7bda024a4295e86e59aebabe092e6b73d108dc2e4c1343f4496931092639618c3c4e6359b86e054d0b016522e9e05cd4aa0a824a9ad1972609491498804988b8a931cb0d2b)
(br 178
(k 8 12 0x22c05bf9764c3f14a782e0b0fc82e1f8859a8233d02ca4c43c8b0c64c7f07864a4311fa295825175a6cc351f8370b050948b5bad11e365b03c324a520e0522eb6053022481e5212624afe0538b175505fec2ad1fcb65d3f135451fd07e6e3ba681cfe0f8b481eba16c3c44d0b172d00ce487c5a6cc17184148acc60495fc6f929ab56810c839158c3f192678443e4d27e1607ae81b09aee9e166a26869290f2788a292b31b1)
(br 169
(k 7 11 0x2783c0357f0408daba95407af85cba7652078fc314f371762c127949a5a552dc8b06d7c440fa94ed4766326168ba763d974d414ae8ba2f9e2e8d4491b0345caa3a834aa52222decc29e30646a92621e1212662923f174a4292d4fc481690d2b)
(k 8 12 0x1ac11dc2b0d012ef265e606bf9427b2e8348c15956d476c124c3b84959aa28560788a9e069828a57621dcf6454f0bad68f2d239d06af605236f669b306a697b0d576c42e9db04056f612ae1da6856ba6a8a320271c1a30b5c05eb2211b5c706d0918930d7f056ba5a8155f93c70151bb5aae4c34348692f3ab5088bad883188c99d41d5560855b51d8b82bb51dae9420255d545d3b354533))))
(br 146
(k 7 12 0x2c2ef23c81aa2998294f05cad16f302ea08ea4678e244938f0b2d0ce3e0b73d0b9303a1716f222d5d1407e22428b0b6457d2b1522c747722c255c1b0bee12161f0b752d21f663204a2c4582e5ee58e6161e121520d0f172bb30dc8c04b6803c5caca408a2c58a87e0a61c69831e56c8a62148b849310b378107)
(br 126
(k 7 11 0xd9186f6218d03622745a8e99d0a048f1c4ea06c434948ef12f2ea204c76201236215d0841322630f442096d232d0f20220b56094099b186a1a5e4da029ad8850a242c2ef2a95b7505c295b398525fb10221202267ca5e8e6ce1e7a161afe3746e45d58ca12c60d8248c18c97742485952752937174b9291d45ca931098107)
(br 111
(k 6 10 0xf01e52ce0cd98159ac1f7b19b31d01f129d0d0295f0f27853ae024521e4f01292292b311628f19039f8a907883292b9d0d630b5261c6663a9e03d0d830fe3e7409070f23)
(k 8 12 0xa9499a919083391e38357c26b1d522d231537a670d0b0292b0d182165a33982568a2e01ec2121a60c8a01e3b4253c191e3879c91e425621d17441df8621218d8b4b18c962450248c5588b1bf88a22b1acc3516822b7998bc85a11637f14e0f9d1691c78333cba883792d08e740af3e74b56d0450ba7498e5312b7902255b1c98d6092b330fc199895d4942046ad1f3a67b680b6704ac62e0d46d298badd0d4835a1330f7f0d3d)))))
(br 161
(br 184
(br 196
(k 6 9 0xd7568111f9752a916d915a6d984fc62d4ea455285ec7b1f9ed022ae409854ca1115879cc7adb508c05adcfc64c9304d381d1bd0aa8091f922c2509e716cba255ff751f5)
(br 212
(k 6 11 0x2db1d1e0682959868fc9585f158fc8c44797e974a44107d426dcc10d93037c94f04104dbd99481a434e2841d1eaa16cee7e22f313c1f90695ec8561d53a9)
(br 180
(k 6 9 0x111b6a13f15fb03bb7ce0a6058c2ff04a408894ba8ee458885a11db04aeb4212c09f897b94e1685a3ea53aa4612d413f11f114e5fe169f89426175d3)
(br 132
(k 6 8 0x8b2e5053406a6968520c424529aea1725316aa0295647d994a788a025348c5701c54a41ac54a412b30d2b)
(k 8 14 0x1547d4bec0eaa836d410aa8561b820a4ac0908441451f10fc8369c11444a557648b13c17992c9948eafe59ab8b618954958c3a048612d0c27e24a7fe049087764d72a843ce02d128fce5ba85a1a5e6154958c2c3e406908c2756b8561a8a00faa6948311f509115847e5d432515855461d725025921d4ffd845982f3cb35b0d2d05998d3954fc4d5179ba83f12f36fd2ce043a9ff8550fcdf96a1f97545611115455451d69)))))
(br 169
(k 7 14 0x1924a148aeb4c916b481109159a8f60d03c27a9c0d0fdfb51d9f8815b52b03c0d568ac6f928d4fc45d3188d4bfcec80f088ac34113b0fc422559ac56a4bcc370ba0b37810ca6b0b45d58d612a62e8af043abb91437c25fe4dfa22ed9166af60481e2b170d856d61d74ca574114a69c50b48ea8a292b0dcf)
(br 174
(k 7 11 0x5e61854cd4a722caf3c4fb7b93f921586e09666b1dc1b4214cee3cb314cbceac188a64ca114834ac255c0bcc44ec2f3ab0cf9f70935ed83ad70bceac348e83b2fd0efb43f9b7a83f7be3faba0feb7c3b1bd47e4458c2584235c8ea37f3c7ec77c238dd39e14a2c7fc14df37dac1ff6109a1330bf45fe028ab0af8d4c2b2684b08fe83f1db0882b09d51a46a15aeb0be8ba6963a9)
(k 7 10 0x1523d8575f0f935da4a9adc70846e3354868ba0d31c0ff9486979808c7878b904989a42e5e753661a852ba025024a6607e29250a67c7fc1494f2466560a5561694d842981253f1a97f017a998e9740957a128434498ac64bb9fdf4772d09a923))))
(br 156
(k 7 11 0x13a02834058b04b190255824115b424f40a8163b10150229844298102ba805a9012ab054099b1bf8220886822ea0173d8c750dcbcc14848785611c107e6ea7020e1b4a114db4678469c572b097f45050d48e95ddc08ab906a11d33c70363e8487827a983f5c566e0e274da7a01c0b060ccfe04dc37ccd040e99d3865df0e8788aa92b096323)
(br 146
(k 5 8 0x37833336919685f908a44636a3ecde6046c966f25a1bf821ba9bc8372b0d8107)
(k 8 12 0xfe3c0966070d01158425d62430969181236d428a3a55b1bf88ab33f8357f758f066561e4b4333cbac49921b7264c473a1a7a4e93a0db3b26ceb30d1620708a531e0a4fd26419586ceb1818f540bd58cac360e74632e8189b959061e1a5a463605e73aea63026047531bc875894ea049d40b1d8874dcb647a3587484174be43a66125a0e83a6ba11dc25038e461e58c5d014d5d5fc1b028116b8491835a90a4348b04875b9295d8107d3)))))))
(br 179
(br 60
(br 126
(br 184
(br 92
(k 7 11 0x1b875262d03a9e0197ff0eb8f6a09dbd81988bf8731f11986b413b1919c0f37699812765a3e07a893148f89a47d40643e41f969b1044a43cc0cae8852fd0fc93dda4edd404ab8740cc98ae03097355)
(k 7 10 0x2d231060a1691848b1e103ee2e1188482696f0ecb580788497c8192b9e8d62909e10d61229310461341d97d1ac2d13003137d01941291d45a2e0a122a86b1f191a512ea17c969083b075540c0d07cea22fe045ad9a3a955a46426b59cc895fb2257fc5519c1969e858211ad3e212ae0981d65358487a80fbbf098840b094d04c1a5c42c14c16b374f))
(br 178
(k 6 8 0x1481fd0303cb42c2687c4f29ad06c0487d8b4e3841ac41e6d7b220c243c2d17885ae2110b0d)
(br 190
(k 6 9 0x3482c34848c8b11f02da4b474030d053c253801b99086e4d7c07c6d7c933d05c031b090f29c2d01fbdf7103a101fb71033b0b5d)
(k 8 11 0x1a5c466124e03a061096b881b9486d7c1709075d0cc1aec4cdfc449e8bcc0184ac7640782da4ccb404f65f4be0e1a0746c4f2901f410cc3ed3ecee1b090665a1fb1c7052ea2d05a3e17ec40cbd89c028c95dd425a419b482f814cec4192b84ba858e83b86c2562d21dab171091f15cfa4f15d7ca71c1ac243cb1048f8085c464ae0d87afc9893065057c10d390784a407825b20e07d3ec64070c832b603710b5d3b))))
(br 146
(br 114
(k 7 10 0x7d4ed825a01eabe5a1f2214425a158ec65a407608684201ab832c60c8f80d169e8730f1208e6365b9ccf41aca63c5ca1eabe1f2318422a3e8733d5f0847a16ae1b42c122107a1e21ef28423d1f55fb76979)
(k 8 12 0x14c39b231af84982068ed82d26387c858570d15c34818e835b48ec280e570d09118fa5256098651f31943d424148fa07b31b20f5348381eabe12f2ae3c81057de5ac197d29150d3823483fcaa90cad382123a9e0c799870b4f48c31c1afbb20341e1c0cbe8b4f6cc07cc4c0f93d0b05a1a035b43d57c714e1f23b6a3b71c5a071f0be4d6099ac3d4071b1125a548185a0b193d69090f))
(br 111
(k 8 12 0x48e999e5d4093130f0d6d056d90af0435741e246903c091f9cd5b82a520a41d0ad8b58b31d4f0693d090f271917c0b3702c0d5f5d02f1310a49cdc34948a8270c8cda427299dea411bb8091f9697915a4f823a9e012d24e0d09eeada9139521b7a1743a46f61e076a41d07e080f5d075e47e414c7e5e504039a6a40494cdc2a1d79310735f35d88ba304d30a3a123594938299b855aca90f0d2b03)
(br 101
(br 176
(k 7 10 0x2b0f8903ccc0b49d489af25a0b42ec492b88cc0a77d74af8202d36a44d79030167d8903c3e8fa1edb12e2079627fa225b423c2664382d261aec50e56f2018064a19816a6b6b1a97f)
(br 186
(k 6 9 0x32790190fb399007898180f892db114c383c8a4c5345d0a6196b79e1062fa3c85cc15d6b2b0d26604ae2c129ceda6242d170f09)
(k 8 11 0x174ec03f6064a17520ee240b33790931481893348a424cea40b1586726f26205f2e107b48795f18e2d253c85a08122d10e0b2d214525f3096931331144a14a4c9314e0ae804d695bc98e12ab4d3522c4125656c9bc9898e4995a164a14c5a228a4edc5747b168ed5af282063f235a645f93106d63ab1c692d0f090240fc73f82385047723a5b0e0532b797f8f1e453d9cc8f2c1047720fb03d66265b0e54a9c719895831690f090c1ad79064f2c15d93031f1)))
(k 7 13 0xa7159680f890b928682683c94341c21c2709691d1282b079282a5a1a6600be4249a9ea769451d128538e762781256074b412c20ec2843f49b84d1fd09134848c0fa2a564d252900b4d159680b4d07857264a1b52149ac0d2101d13cd3da781047cdac24234f4d069a9ad2b49c08da4747729d68fc81304f9c15e3b159a4c529ee58922fa870d2b79)))))
(br 111
(br 163
(k 6 9 0x91580717887af8b304afe680f5f1679a566b85127ba2101f66136e109f817887856fc12609a42ab7182060bc40ec43df4156b29)
(br 169
(k 8 13 0xaa275ff1a85f1593f35ba0ad748ed4171ad48994f024ac7cc10c1ea9e3f631ac5417f8c5e29e2b0470e2f13f13c0fb3f6b373305f227b58fcdd4c16fa65544c9af8735f2b0dd321b9b42c154284e52869e318022c9652743291521c432f1373fc103416cd5ed5435272641617a90249e22f8598e5d293b0341a4344db4291a835762435cdb820fda8461f0f963af8122e1182c09b707ec6c75f0bb481fd313ae96829d7068cd2b2990a664e3a9124e6a1f9d842898481a560ac9ca4373fc1430f)
(br 161
(k 8 12 0x123a0f7d6762e8fc843852d0687812a60698c0a424c975b7d7c3c0797b834ad74a131943d63b820b40b2fe0e982d1fd298370b06f18fd0a47d4dc3abf829e0b47f409531753211afe095bc80a53c992b1a4fee47f40e85e094c0b87885772090bc42c0b0b9487d481273a98078af8c416d2432d024e7531e41604b490cb4bd43f588a45421812d252c60299a78c24ae147e05f65abe50b7cd42b304df2fb2d69231d33)
(k 7 11 0x2b6903d7c125a16dacc1794300f35a90243b5f330b6d21713c739b95bc8311582e1f17a9789b962dd631e45b03c7f621f22847f45f0f92c424312fb691d332d2307436e38b43d820685a3fa174b705e42d05e21eda012270a07e5f692d231d3389))))
(br 126
(br 190
(k 7 12 0x21c2e7082ca574870995e241c09078fc17dcfcdc3f21194242c448f21d33b10864c70ee9180f55095f2d02dca5962c278a5957f74333290807998281e0b27b2848c8373983413da6c47404b190e0957255f03d173229de41a1d0b0e1297113ae818d66744884050869c3f41f9687e1e2e1969c2c6e4dcfd3c8729d74096302c7e2e40cb9074f372943)
(br 181
(k 8 13 0x3abe26087029e047623abfba02c87020281616d887d9f801a7d884fe70b5f370648608c757c430d08c2e432f82cb42b8582908ea430fc67098fd8383f290064a5b0b0d03a3f0b2d07e1498b4808938950ed4317907e0e6b9a058a4810d6a4fc2696b5dc81f5074c4c716dbb48ea2d1731c0e6a0d4d2271d04db50f84671788260e81d883a212302717e819b95ca57e1c0d02ca45f205f3c7bb026eb9c07afc382d63a7df1858f083d7c169e646134c6588783834d38e98c0c4c3195c865f207dac43c2f90b0509)
(br 163
(k 6 8 0x1ad6c292c417294f05cb7298b65dd00c8b058290805bfd828ee26b483b05250309fba216509)
(k 8 11 0x861387d74090246effe63da8aa738b3506fc62f90e214d2310e9a3ea1ca59cdd10b28165f4582bc814db82c291f98b481629028b8d6a4018480626050440309028b47e44589a1c172a8488b1343824d40fe390cba17c940fafe3974ec1575c761fc7351fd070993f371324c9f81c380e0505c0c26a43c024d5138e0481a8ed7f75adfc09c941c6fae895c414843160a7184e0a12761b884550efc6053b09790357))))
(br 146
(br 196
(k 7 12 0xd578906d0fa782b16118fc158b07d4c08096d8924d5f1c150dc2b060aa7d96c1304c12da026cd5e241c1964c848bdd19424643701643661ce1616d7e1cdc8c058e8173f158b0be4560ac8d5ca71d0903)
(br 132
(k 6 9 0x2c529e4385a121e03832cb160b704fc548185209192502d090f10e0e7e1a07cd63285c58190789480f52d1f4f79)
(br 108
(k 5 10 0xc18b304240c091908b7d2f826121e0125f30a620662c090f53b290e7f8e067066d810d)
(br 204
(k 7 12 0x49852094f0243c0240f291f54f08412dd43878b28fc0917e4c1e049962c7f6e1b96e1215c1e260900f14f45b1eeb286e7e1610a1e4f0364c0798c948cb4214243f1c0f03c341c04878fd267621cfc234f0dd0e018487d4832878c38ac21012dd1f55f932cc1203d382f937234f7931)
(k 8 12 0x23538fcb4a715ca47f8e53852090f518d94132b8dd05e43f0786849ad46eb1e096928341992807651f1166e94a081e0f51f8711f410b15e4cef1c4f4983aca498347307d53c243d4370760619570ea0bc845a0873411f11161ea411bb268bed0fd10edd0f10dd04df0f50b79037504dd5b33232d0ae63790302464949313c0f0b025ba870f1650738b570787a8fc2b83ca415defb5e429b541c70f95f)))))
(br 86
(k 8 12 0x31e0a18148ab5802a19d81a1482c5f04dc6710cee1c1c0b86e214384d0b053b4301fd1fb43353307f4168f8a843415439fcd6a4451328a0b1d12852104a57d321b9049a178e0a5da4a128bec3213494cc7e40b43a14530397ddf885897af584287ed08464589ba1c1c9d0c2b0b30fb4f05909620b3704e078fe8387b1fb10cc72f53f9d89cccaf0e6a265f46e2b874291587052be0dd3d0e861b85afb816158a80b25570dc10569fa9493c298731084b9299b8588a0d99a903)
(k 7 12 0x571387a7066ad87416270e034d2268383a664e350f6d20b218a4ed52121e041296b1507f304f35c61fce1215c24530e5603c0f1f307a848b1370676226b8c2c4c2b8983bc6130a10962274e173ce2f90bc53473bcaf9b8560ec663a576509234f))))))
(br 111
(br 119
(k 7 11 0xba757109ef2278294f1fe787e0ea7e087393cbe2637e84b487b8818094f1589e3e60553f3c359582a9f82218a47d249fe40dc15f07ccac67bd8357b7d10c3d4243c1c03ef601844498569090f1f8d21487854110f2be923a9e082d62a0f2b19)
(k 8 12 0x13c853195e0838cc31958c807cc1fc6560627c40793e7c5bcc1c335e7845a9e57cac9e2d4bd437690650c3c0d244313c8629bc8187de12783e4ca18de2497183f9bce1e0e26120b80ca7b1cf82b2781bc809194309f21a7865633f3306e7e1f958869f82358c8560bd6f41965632147e19670985e25084d3d49f2e85ef4851f864940c3c1ca40781c4c03d3c4c049babeca32c600e5d490f16a690d2e219290f5f1f81d491b82187a489815190567c375f294f03b1))
(br 126
(br 129
(k 6 10 0x1905004b28c94809825957c869e336302927e7853820e16f741233021ae1c0ec38865f4f1313c2607f0e03a7afd09b8430f188be9e13d8c9a5d290903)
(k 8 13 0x2689e6e060cbbac63218c641bf5c61c1d2b9cd3ec149897c943109405bd155cd7ddc0c244f05d338101c3867dd37414398f986a1e271603c145f0789833830c42e3325811c45d8701414aec3a7d81e13c5de5dc2783c5c940c241c27805b98b1fd608018b848050999e2c0481816e4090f1fd07e2e4f22c7e4f29c107117ba00d3ec8412320284987813844fb50fc9f825201d02ce648280ae1138b007bb83898dd7700e270f0212668619cdc2fb38ceb7ba097f))
(br 146
(br 119
(k 7 10 0x12ae2d894084f790998b27825155c0c01fb6cfbeccc58990ae2245b6cfbe824cfab89a78733ec593c1e120e45a6407948d25632c58ff803328ff85b650a40df4429e458116527c753c690f0919)
(br 169
(k 7 10 0xfe1c078371f5078bc8b81e0a85fead63a91b7067d3c3e9582b81f181ea922b899953c019a80a0284f9e7c3c2467098fcdd4384d942b8063989a08dd63651779026e6048120509cc8782b8113ec0c54d40fa922b02124242b755f4540c2484b758cdd104541467ab9321e73139f8b)
(k 7 11 0x136758109e6e278a81865dd0a8c8812d18c641897cac3118c3abe9e0bc581848c14f001b4ab67ea5827e2040ef18dc0cac24988c61b8741d87039f4f0937412019a80137b5b8206019acc83b8255c19c08a818b885cf0c8306a6b4741dd43c75b9e060225fe660bfda6a420474dbc683cf639f8b45)))
(br 86
(k 8 14 0x3f81718efc1129c100729016fd94ed0c22c293b15b0352c68a2056605108ca1902558dd8ccefe054a440902d62a560a6061c290a5822f5bd1599cdc1e7c5c9b86e861022a2e19c3c5cb320253b151919a186b1543bf86b1519ca11787078b0c1159f27dfc0cf6b0fb208b8d60653df67c540b8ac38381f4ffc0e4115190dc438386457050ca43e85e2c4cbe82ed5338ff9582e7f032c63fe0645c104ec667c54a44366384156b082765f1ff0ce1ca4325bf5c407a137b103)
(br 156
(k 8 12 0x14c397ca92b012a92b081b104a290c4c0902514860980703090f1494f0a10301e2d20e19a1a4819b490c4ec41ff12424a43c2d43c57c086c41229b500e33433be104587090fa8b6631b04a4ac06619b11ff290a40cb180a6762121e0398cdd7f00e2624b1848191d064fe630f10a80731e48fa2118c4c128aaf6601e0406124258ec4098386083c0902062a206c5fc038781270ee998658ca53c4f05c4258a7a483205e041c0727b18f81d45359c257210501ff6e998658c050f298b65)
(k 7 11 0x1ff27dc9ba1c21e04cc3286082d6562790d983344d3cdc2d8663a270f620dc1e3fe0813337a78729057130740f5ade30869a5887cd0e1e2929e5882083c4941ed4521c7cf663b8e743e48cc941d62d20c6760e588324a7733430f09)))))))))))))
(br 178
(br 100
(br 111
(br 161
(br 102
(k 8 14 0x1f435a689a35a38b828d68f49007db982925851e3c9c40411c9a0d730524858370387d61cf731f466d6c38d1cc1e5249f0ee48c2e47d2749c30981a09ea924d791b8291afad7621042e078687d807d9cdc45b908022a9eb7e03c5dac16cc4683d744123795342f0d4bd4c617aecd823078be574184448c75f4193b936c2b73182235938e91a414d7902613d7adacc2e646878fa1324b1807d82b987ccd603b94619f51ed3d5253427ae78fa467b1d7107b0fb1ae4414791acf6e20e361912327493709)
(br 151
(k 5 8 0x54260bd5ec5a1be98f62d4d0904ca67b148085d3487a741683da4017b15b1)
(br 158
(k 8 12 0x4d124fab62604aca9a2e04bce27aa481e5e9aa60b4a6c2298085a178f00a2d1054d34cf658d21e21fce14cdc24a78e861a0a9a6892053287858612d05c341716ae8012d02e4ea63b1a4606a25235a4553c69036343ecc4d1a43c0f13094ba03f43da45406a35347d0f172908cf2004f242172f50f29224807229fa373d4cdc3d898f2255304a69792d0d3ca8d174d05d8c16a6871230f5d01dc68278d3ffd504f1ae246128081d89504b49ef21f87111231049e3f53451d09)
(br 179
(k 7 10 0x842a0553c290f14c2a7e104b42e0f4d270521f6532b0791c5be1a9a2e1b86b4d7904e2b235b530bcfa278bf05329f9f4a454138284d211c42b79532300a9a3f091dcb09a42035345c1da685e6e03ada983b16ca82d31ad0b4345409025ac429387e17b087fa98420f883e26585cec9d4c5693871531f10ff231d8d)
(k 8 12 0x14c10a683c241e63c54a429bb9bf4536123034092101a1f3a2b5e40691ada981181c7c57403a6868b80501d963c01cfc487ad1bf4363ecc5634531351420a6bc82b625c83ad50901e2e3ca9b085b1e46478943e878b9485d23098f29b01b66078f1e41e3b69151e456bc91a980747015954f692b423615d2d1e4792903ec1f660781a9a462e3c885096b298a671186a607ef3ccf7f909d52b5dc17a983c8dc24a67dc34961231d8d27)))))
(br 157
(br 144
(k 7 10 0x4c2e44765112331c781fe0b28078ee398df4235309467a391942c60faa0fc4450a428c86514d04fc1d4f10aa60983879c83a129943a7e03958fa01f6c0883c7b287919a801cd57d299f89c43c4c038782607e3cfc178f86a0e1e7e2398fc36b287e4888da1a9a63c07054c6ca6d83ee3183d6e3c3ec630adc9f88266dc92b0d)
(k 7 10 0xdb3162070d6f01c1581e231a59b300faa8f2c5661ac61425e6a0acca5ea770d0b60e068ba238faa4736a519449329f44c7d0260eca52007354f11e0e69037243d96cc1a97c8b411a9a7e2221a50b55f47106b554c6db8891abd53545d118f652339))
(br 163
(br 179
(k 6 10 0x117d214240a1ec3e55a2d9b5a4b46f09c271a8882ac8116b3786b5b07d828b89a16db63cdba07ccdec847d0bc0e7d6f0d4350f10d444e242844d24e0a2a01cb6d606a2227970553)
(k 7 11 0x12eb31d1672a39079274b828eb08a225c86cc3cac82b2e0a03d4434938126ade1e5544e07c24d414e42728acc3b0050f95b55138053907e0a6f2f35971d110b2f2025e6944e06aa66911970535d971d00e09350d44401ea72e6a3a730a1a5bdbe390725aa2255a49c2d83859a5165544e0af212ad24ee209c1c6f588732e5a625280eb35b01dba69277d63))
(br 169
(k 8 12 0x139ec8f134a15d27111be661dad44aad27631a403e56c947ec0bd5e49eb40439829ac509ec34f20580b2e6a5ea36c44abd502e5ea1a88c7b288f6905cb20229fb2e648bd422d21e6a5f216c94b20e20bbe1b671736506a9ad6222e0d56c068d5ad346b37530fcde0fca4141f49efc2db9b8d98a8081e0450a1ed20049c4dd5250c6115513b55e45b0115bdf710d0129e4d0132e0b0f351339)
(br 162
(br 149
(k 8 11 0xfa16d85d5a83af2c24e4d89ba10d37483a115b7a2b25c75849d8c024443415af23ac24eee11a6f2a4a81a950b034220c2a66f2ad3362e87ec110d01e256591db518c6e1d8c21f23b2e660de54d2790d2227218cac2d8697a8465e3c0509c84178342f2f553371361a508bf5a45310bca6823efc3ec7f506c6508950763fb0bc68f8c798f3424e3a2fc5c5f83c2e1f63fa1561f21e17110fa5e6179b81f62fbf8305c1f20b9349c2b0d535b01)
(k 6 9 0x2726d0a66022142436c28da2362428da232e26c831bc286e0a120780a2b6205494f60ae6d0a110d9701a5))
(k 8 12 0xa2202044046a8465c110133134bd1f83e5cd48c0784c0f052c434449b02a5eb104cde420a828880d281145022850d012148563008d59107614696345090098488813096379024069436c9c742d9354c3a02418170e93e08021bc1829061ac608994004de0c351d8026e2e0b1e20d221e1066a0a692997c863171094d060202832a345d1f3c351f15a1fbd503d546aba226ea146087ec26446a1424212530f2a1c905271d712339))))))
(br 113
(br 146
(br 102
(br 161
(k 7 11 0x9c553d4049af7c1ac59392b6b6233d748c0e2e8e2208aca82a6a0e32b6a0e93917bf9e8a3d8f63bcf05c9c0b1fa346b9b3ea2c45a434b7995a69cb52a6c2db88de6912d9dc2f517b48895a3b88e7da972b705c8f7a5f82eef1a6a876b5112042f7b927ed68128b61412779)
(k 7 12 0x1b9193c188b3ca9847a593c18385ebf1c52c137d08fb907a8bc71414b3720c837103a3d3d41c52c22026b75a69070d04c0720dc52de72c0d09e21ea2f7690f3917e5113bc83bcf2145ea6a3d84e5b2f5794b03ccb7079b492ea525df4d44705eae66b5b20e94732f79110638317a2acc4713d52d46541f4f2b61ea45879a0c792f1d19))
(br 82
(k 6 9 0x4598f6a01cd806c183864b12c6340c9c23c2c3b0202c7465440471ec6940b07c4705e0816d2ba23847238306923830b0d39)
(k 8 12 0x1ca5c4c639e4445439038724697530e60ef41a5e4e52ef60f2232e022f31a27030062d839a9c8b879971d00ff4b5ec183723a880b35070665d4c8314873664500ec52e2a28a5c74fc392945d39bd1321fe1b8728e1cc1de872f6261c92e4b8dcc757bd4f17a6e161452e1fe12416a297bd47531068e072ba970ff0e52e5f8891a9727bd41151452e28808a48584e1788a0cb8c84127031d8b)))
(br 151
(br 90
(k 7 12 0x2d1061f101c70e408a847e44e1f1010721f93f13b4872034f72510a9611094f62d0104a59390e4b724169f887c20cb25ee410f97b1f17904a02116664a5903005927204b92721fccc0decd414c2ab12502b62b206056c4b40fc824a2a5305e373f597f95)
(k 7 12 0x14d0601882537f8b2fdce3f80147e7370417b10494541280a987f530064940506fc56f62ccc41a38533f14e2c2c1b998013323655fcb14585a198d4700762973f596b0b5ca2bb89e4790645bcaa2972101e12418580f2f000928ff2a6e7e0fe926e174441925bf8b411529))
(br 96
(br 181
(k 7 12 0x4a8071f01c2c94041d2704a0f6a07e3a332e2889c288fa3463888580a5c288f86b594ac681f9fc8085a5f94ec04f3809e52f00cfeca29965ae6c1785b1a9e2f6d401288fa3446f3858788d6b59370bc24de8062080f39ad4c26278332e511d11a496b598b)
(k 8 11 0x9e0f458c8b4168085a0b05ad6b34205fe4f020bd4226a720b5e4419053cd404ec1fc471a2cc5938fe4d9680ca92e06aa6fe021652e0b3539178f14c7e0f25c168d590f25b2a11e46832d210e31a0042c3c0087968017938871010f0e6b639a9b7d65fc5c3407a345d1aac8f24245a353cec410589e5e056f41ba096c688d6b59950165e05ac92a06cd84e011d8d7369ea4af280259798d1703))
(br 101
(k 7 11 0xe4022ebd0d00239002fe393717410b01ca9a0ef42e2c1ac75240041a032d6b53109f81705d040b8fa8e4d42900c722e1a161e0b82c52b10fea63f87804b114c5a4629bf939781bc789cb47f0c8324e3b2e00125034f720c2e0b819a8234b992fea60a4060c8b4b8e852971727394f)
(br 86
(k 8 12 0xd02a831fd644db496ca9385b2e02c8aa13504434e4088a837810829e1df3bfa9876358a4de0c950352b36349d968082a114e62b1a0545b2a114747f075154c452c53c2529152f27016422353c5e3885a9895cb12b96e225452214d068292f65a0938a8080b3507514e49519f2b1a33e542c0482c4a760a86e1b93e7cab483735d6841ad2533c3727950e49a0935455903)
(k 7 11 0x1a82e82298566c05d040f0b9a82e0f0d9b0f103282049af7c1aa29ce788a06da88f094fa0e2e05d0417354539114170d1e48a6b36220e31514a0c583c4a9dc0f13ca2c941d455302945a09291473b1154f0728d4f35ac81e5052c13ca7d1727))))))
(br 117
(br 161
(br 102
(k 7 12 0x24c58b7272480be77b164e938638d4a963ea4a08927e9e0fd1a1a42124698d2709a2353c5c97ce2ef5249f0c1a895047d493f4510ad2352e8c311b909c6e16e4e822e49d262e044584ef296a60e52cb1497d55)
(br 158
(k 6 10 0x128d24e349a8477901ed26a0052d664b929e2906a0692bf8290be2c941c5c29bc81d542584e2c176915a6a170fc941c1925e184bd05262c30978fe6614115a6a253f4b5345)
(br 151
(k 6 8 0x25810104fd9494a40412a987e5a0fc943405b36491761c37f004332d30cd5490078df41181b1)
(br 179
(k 7 10 0x439f6c43f0fd0a0d314b04a7e521f4ec1d8b6544a96896a63ac2438969e616df92a830a09cfc58a1e7c42e16a098d68312d0d8d00d4b0d36245459f84125292704129651f4ca53e32b2f)
(k 8 13 0x3f8b0ff5606c79852c07b28cb56521142ad6d9db803988f880eabc63f914fc525986c6812838178f29a2a587e0c282814517241ad07498b354326a8bce044b09ef23130e2d2586c420d688276038b82b22f2483024a523f80eb6174ad068b838fe3ee0b5fc2914c5b5af207716ba0e9f6820b93ecc3b37301a5b1375a9f60e7f2051f670e1a6b52a0835aa63a2b41ca62e8a2e80ee0505762c2d69b18d27)))))
(br 146
(br 155
(k 7 13 0x3250a18e0306520963fe6f398c83ca58fec7a1c38d2c9316375951166cc1cde92a4f1042e9cdec5d68744b05e922ea0c5aca284588d28a21101b115af28b08b6fdf0b21a42d69390a0bccd2561a03060b2ad275d0e4b21c9662cd45aacbc888418b002392c72da43cb5593b07)
(k 7 11 0x20988d280d63479c825b4b180408add98856f02f0726a82b6023cc2a5a98c82dbcb184f0a166cc440de1f2f2355b01022a16aa584c1716c08ad87e878021159691ec3469238adbd410b6f69e04dbcc0187597904485a104d4245d50274b5b01353907))
(br 151
(k 7 12 0x98fe6f12c4c345702911c702f2e2119263625ade1f434a6072f2952d5b31c3f388de3f069581a625b361fee841c96e488a5808950c45da42932e08fe1ac60cc0fda51e6242a22ea1c64a588494a4258971c222852cc92d9db181)
(k 7 11 0x4b94c00bfb2917024b865bf259647e82598de1332cb878b25fb1bc96a641b2c68b1810959b1cd9a5e7417071ec66170c64f2aff861a0b58c16b185922ee8220f024e238d2a10b8228a6a0d3914c1f1c81b1aca1bacc2d6da6c6308882a276ca115426a40ca82d310d4b3f018f))))
(br 119
(br 146
(k 6 9 0x34adbd9c89861848c80c794883a0564026b66a0e1f56c851c90a395b4b16cb28e321a4879b5d1c8bab904ac818b80200a6e043ead964643bf1a6c0959031d)
(k 8 12 0x644f2d0b43fcbe180041d945c059084b7f1c8b9e878427e0964217c3590d0b42e10cd8042d238952d3f5102eca0d1ec170d2d9704c5a2791c5ce410afd843721ac49bd0f53988b6e1f60724e1f6960857ed1c10afd8437200a5c1a26dfe549506a587d9facc781d4513c5c9e61080d471c8044c439cc9c1c8e834c41cb2823770947178d01a1ff2dc09bd08717b908426349f0c95228120f213f5903))
(br 115
(br 158
(k 8 13 0x5e828a4b92c467f4f531682da1096120989613250717d30b4353b05dbd53450239e5d003160bcf496a61152c22010735178f07f0392a0e84b91fc0e163f81d344b03878b8688f0384b0787175154c08baa9613071712c096311e690d4bb7a0f4b238355049091d07f2f25530d42d06aa62d096a613074f14929d85d53550524e299288d091684a35537f0d26a1aa967f31a78d21e1482d342f8b25071705c08a485c241f8583a9e234414d1709e8d271d2f534503)
(br 144
(k 5 7 0x2d2385a1d0665a467a1689d3d0f0d003cbc454c53011955)
(br 109
(k 5 8 0x2493b2804a67f1547406a3c3f01cc4cd8c3f0102c1ff4a81d0f3331232d)
(k 8 12 0x2785c0c3ec3d0a60e061e1fc2d631140d2c7fc0d01a0f65631548c9d0345c378ad83ec5ea6071a0e8650f01c5a92c6248b945a48e89a45116920e22882f2522e229e43f8b5303083093f81cb12d6308e5a46254b445d888bb122d688c7418b0d2452450341c5c39a78240fb4b09e177905d14bd4c0e349c018495a0d2d07a03e31fc341781948b8030fb01d944c3f438030b3d0469e55238120b3f4b00e4b472a80e3401ab41a3f272f5301))))
(br 110
(br 127
(br 96
(k 7 10 0x2547d79d7a27aafa82885de802a55f5790a29ea8b1bc0d5117411752a0bc1e28b3308d16069fa00c240f8c81d445ea8c58fd82e1787886f2823bd00c5af210b0c0f9331d1fc012d1fc0e546b20c84b23592c8321bd00c0e7f170d8d)
(k 7 11 0x21258256379c241172c8d590921030410b81939bc0b819ce167209d110d0e63f98d274b59c31448b3c84d283f80434658695832868b8785122de802030ff961a03ec3f66a3f869c8ba0859e809030410903e702287d8187891a160363565ac114f206124211a962b230de034a05b01232d06a022d86bf9e8022e416d67a09f942c938799f50d8d0903172f))
(k 7 11 0x2c40e004cc33191c84c1818c0a88063909130f7724e868323d81849080608ce4711b831805cd6d45fc340021f672961308cca13510705e060830f12f9693900617bb94e5a43c245c17001170d26cfe0c44c06542c18afa8310b130c41f50b171723123210b1cb09278862161ed24a92a260a336270d08d2a1047c43420a58beb4045c0d05e02463921792d))
(k 7 12 0x1190aa0e0660e4b0226004342901d24096f1902f9690f04f9408a58690b130b7ca4a0e09a6c13711b869c8b8c61318d24490dc4c955ade99879a108c2605a4ca988195cc090027a2f32595cf9495316d232102c11f29ec7202c3c4ada43f8681a560de5fa5b017b79172d)))))))
(br 76
(br 114
(br 162
(br 188
(k 7 12 0xd0212891c784607de05b032f30d0cc8c16f0c5b2f3030f2235f900cc65e61a204bccfe239199c688f06c08b646a3361456c1466cb67e238f05fa5b2f303036a7d96c7ec5ff1f100d065fb0a0f883e44246660fd8151fb17e99815ad510d010364606c8e3c14423c33f03e43f62fd2b5b0d97)
(br 212
(k 7 13 0x391fc04015b01f14d013cc780fc87c494249b91abd4712484560fef2f0c9212f31924a1e020dc8e133ff16c840053dd9d920043c092f31f1253903136020bcc0c10e480928063914614269c90bcd28464280cbcc5b07e4940416c0f6c263bc082f3a516c0c0724634280411c0ce4a2921180c024261898032300878d91e770ee9a28adbc9fc094ee3f27f90f01670d)
(br 204
(k 8 12 0x25c02468508c235b08e3c85a507c59207de04602efd3063368d8dab72e3e2f61b86e0090ad8371e6493dc130b69a42f34a30c26214d12819c8a585009360bd70c1f0b0601ad8062b042c38d4d00c3c6c07b696d62251b42636804841e37921b4c6a21252c9b861b47e441848f4fc0fc80a69ec3d9ca53186c1fb250033617ec2c196e84030080301db05ea4a0045eac9e96d0044da5110f90f456119b330d)
(k 6 10 0x63019f88036111f781e92e845b6764d2842061b992b60886f926480d280c94e46486602b51c928773f81e02ce288461f922d9fc2f43c848e87bc50e1822a209621a511cf790d))))
(br 176
(br 157
(k 7 10 0x3387d3f971c82d8f88db92d216c8c0ea501ce6b5fe43c07cb8735a0361ed20189a7f9a51cd68f88f601eb6f41181df4970f5a6e43d9c5eafc818d7e56ef44b2f2b8619eb419cfdecc90f6919cd1c9a5cf)
(k 7 11 0x19c5ea39072a52f52d81819b7995b938e1a744851f73bac604c9018695b397b0a1c3070e4039ce1a96041ffa7b85e672a50325131fc2201bd86300bf8b52d76d4402a5810b32f39b0cc0433a503251525419a3808674a1798857b16cd12d90d68f88179c790856e8c798f0c4285fb1e63690f670f616e7fc3f22fd0f69a13983))
(br 155
(k 6 10 0x394ea0f4c0231fd9556808e60e3c078be7434ab494ad011503003291c928bd2f49b5a098873de674046c4c2d202203b129ad15a5)
(k 8 14 0x260601806f6834edc8399d0e4d41a8ce830048426d273a606929326b55f1c32630d40c611190f904f25a4a5d4649a87a831b48426d2734a098232f0d613c9a50275a35391115c3913072c73a528040fcdc564ac2528f602522ad206fa0d43c03c8c6e5c47b4850e19b83cd4e506055d694978149dd680818a83d94818a12556806d2269a9c898380074c66a57b190e4a51c8492f0f24a7225d297a83900929dd5dec0c0ae4a72129a6940c4c15a038f4a529a44535398309))))
(br 110
(br 162
(br 204
(k 8 12 0x1de569394b02015ef4abf94b62c258c281805a883f4c16e5484fc099b81f6130aa883d842df78a5519585007d89456f4c0febf87ea31e145bc122d82b620921a5ad01017a61b0b6ce037f013075b13807809db240c942c61694090329406262c6940642f27202dbb1e048840c0bcc0ce4199083c045c87e8661e24e3612424de2b0243c1cc7866078ccbd404874c8c01a0c04a26482a060042d6dfc3741786ce158118f0303c046c8c52b3ca32a0a97d51a0b33b10d)
(br 184
(k 7 13 0xa21a509c803ef034067292003a792042031e27529d823a88cb23bb8970d242951e16a2264788ea209216721402179918dd68010302c4937a38a23e34a2c6940252a886ca8a5295850a02fd02e3cf374d46b40477e98364e463d84e7e22144787de0616dfc7f510d17)
(k 8 12 0x3a011b0fd1fab2c2e0187ea58e5809963f57f9506f10809864636cb034087348c6d1c0d87eb2c0d87eb2c8e0207e91dfe5403c8c6c5c00246361a0681c0240fbc9b0086918b86f9798682d8fd8bf43406557e6340057e400a7b8fbb3c3400a848f0680d7e5fc42818381fb17e61435a647de0e49403818046183c0c8fbc12e853603d9d43de4612bf80487b3a8466021a1f208c4ab68f5281de6c8c02363b9fc1e8243c059c36b4144dfa60d2f308f51497f0666e5101950b)))
(br 155
(k 7 9 0x34032501e7401830e803b786db4839c92962299d01c39349aa560f4c51011ad8f0340c04568ee3c9506b163a2c654ec34a58a435b0ba62c940c9c511921112a8276a23ee15a238e03b1a515)
(br 99
(k 8 15 0x19a9404643bbc9141946c4af2f60601898225284ec632138d21a2c5a48a6a73062958c214d46c37929e74d4a0200477858fbe9a9415c2c7dc4a1afe08a364ed352800d2b48071b453509506038d869c823096460d01e910a01f63fa913bb391f7836354a22892c2230f236250d2f07f1f7730586c8a61929c818b895191fccc0cc04724631872277909c04646c11807a48501f3217238d0770d49d8524465e1fc8a2e3539031d)
(k 8 13 0x64ea05c6404b10a4040c0308c6af68311433cd7bc8e74031704636004d40c76e42127507a201289069db13f830c8d630617390542117032c410b0ce48e740f42c5cc3157f0fb002033f8aa0c26c6c8ca57f58ce8378fb96dfc5ee434c33788fad2ac25c335391fa80d0e40eacde1bc2c99291b0f1bc03060941bad050adb6f4c064ad20bf42cf63574c061b2535391306c1a068250d691160d2f350315214460d00d4b458a86d561303016ce0d0351c1791eac0b130304f69250966e17a61b391707))))
(br 108
(br 176
(k 8 11 0x25f0c0700c182b9443fe3421cbcc7d4015700eca8151292757a3fbdcb8a90661ce8b328bca352e2e172c3074b598fe469e41d447d2040ea25297152b1fc83098834b07885773960210602527fa5050a58aee44f97893f9a522a2e56c5d44b30dfb3031741836cf9d04c815100ecc9f7f26c1c032d86c4b09c3a0c045634008a9fc158b856131b04cda4d81e3d9c0ac5ecc36b284c6c133683ee698f677f99d970f)
(br 155
(k 7 10 0x11e4780c18335126d3e03b31d08d454b1becc853688a3a0f27c3a691b514fd442897e89f513f15b3e1e5228a94de4fa841d332fb0adc7550c9ad279f52b689fc907407874ff48079f6f16b3ea2a5498b15)
(br 169
(k 7 11 0x6aa49943cc6372f3a00c183655018eb3e01a7e1411a3e336279f0083f3b2280422cf8926340c0ca22a26f9f55ad151540f16cef16458088b2710f560489356878b06d0e090fef8d03051556198636320081c2801032317)
(k 8 13 0x190040c7501e78032fb274069200446062eb60c8f2ea236d066469d25c0232118040c74030dc92f611b680f678325c073a00464a53c818bdc8d5118071c01190040c13ef6568d07948064615e953a52954665c44d3166de014baa80f293fd293a054a54af608c9d4a2e06d2fa20d8c8313e463b8e33825bbd98dfa61b15436ce2e8306c973320c014bbbaaa7c74644f8ebf83a1e45c791d10a3a03d203607b3f78b8cd8b07ec8c0f9b01eee023b1aa50309))))
(br 94
(br 117
(br 155
(k 8 13 0x18072a1980e155a4f80e953492a1d9f8501cd56481b740181f344eb403e7f34a49cad1a406654ec3a0cd6cf93c680251381a4bf9bb083f55500eb52a9f292f08ab103a498e19b2495b41a9fa89504630980e13ed9266c64e0cd8c0713b59f6f0328720a7c3787866c4a6943486e4a47095041d076b44a1faaa0731f30fc3f4ed923ee8732495634a0772a52346543f115c84a1998c7734fc40fd16a1fa222359a832b5a12a761d27859f51)
(k 6 11 0x31a1402aa37e141304d444412ad4171dae415e692939f8851146e52cde13ad633acf856e689825cd2902f5a290105c09cf89248217ad8d06bcd292f03))
(br 115
(k 7 11 0x87a3a0bc742e061452e3a0101b28372f1fab0c1180cdc521e8327c5228d6827d5d3c16922b9943e4e44c03004075a008ca9603125ce7328b0c4ce45c1c1e9c8c60107292062e5988c39179e89224c688d17229c83cb088d3c8bf762c3de39492f031d09)
(k 7 11 0xe4b0226408e85507171941218c2907215b6044c0570131958c8481c5f4c23ce8238921631b267e047416d54631ccf838ba8809428a40c04819390213c17cd15c26b40c03018d0859f47c0a884a1293f9a824fa488e2e10b3edb0227d5c5703093913b3)))
(br 98
(br 117
(br 176
(k 8 13 0x4a288b80337d8902a25887eaa29e2d20b54a1fab7d88fe071a4b546e4658bf47fad254d25b620ba04812d51790ff96470ff96472fd1fcb400e5fb961fe01f7d7e67c28963965ad213a37660185e65b624f8bccaefe16a8d68fe74b8cdd47b2a88bc685728a385115ca21ff965fa2761d066f70033fd8e5ad4bf4fd45125025552c40cfd5a409c028e43ac695fc3f52e4bccae0f03ad00ea20c7639607c6cd9a34a0793cf948660b87e6740ba09930e257f97)
(k 8 13 0x523214818c60104ec73e0a72c0da4550062a80def2c7ea138967ca40300cd412b189e7cfc428a5cd40317017699b03f69fa4f3f0a0944514b791a299b1149e7c0231a14468a66c116a93cfaa85214f487d292f1153e178d03ad07006fe528f29506602d2076223d8c8f0795bada501510cd4b2e5a4f92d66b119266038888f954f9f883347ca9a5849f8551032060bc0cfd443a388e5fa01a94fd458d283f52f0672c0c96540f0bd454a3492a9fa17981c0f9c925279f2981))
(br 111
(k 8 12 0xb0d21017cb96a74342d03b18b8971301c5c2301a11a4a88580d17972d4700f061716207c301ee6740925ebee168d0931a0048fa6e40bc8d25444e98c34330bd2442472e5a6e1180d7218c64061205c0c979d0d25c4937858a237858631797cd25c3ec4bcedc89d0b29071de0d0b0340d0343f5a44298fbc854e88c345e5cb43c008c80c0c6925e321d2ee0211924bc0c240305e607c998081f32e1e6b4791727232d1d)
(k 8 12 0x23c08985f9cd1c1f60e18c1c5ea38c93efe122e0494a52868589723c2d241ce5c161a2e8e5a05302260c6237f0aee36f05e1679671909038b87307b4ae43185fbc0111ca858b661428ff5a2391bc96e9827c8e0e2ea20161e0603c0c9c0f23806031a9708f02a227662b4740301c2c52260e8b4290e823332d01e91549d0d20ef49d0f08f2a5a023274d81d68ec6811ca96a893a0344923952d97ab)))
(br 104
(br 82
(k 8 13 0x23caa778e01954949d2ad664a1a0a904150aada16156cc2a018da3e680aaa85981955bfc19019ce0e368e019542f34940181c4c0186d1cb9411511c161bc1c6e7436b4151946c124182412c5eab062a1781a0e024940c6c3c4b120eac2c405034a324940c0303a05545538c3ed061a2a7ea00ca5019c92a0c06f2436742da418c46729d0e44eac1300f3a130b0720e8e360183c422139d401e491c835b023a87e4720d6838636f027934a13bf84e6f070d159f)
(k 6 12 0x37c30de0c262044d440dce825b49c801371b830041fab48180203007975a28cf83843e5809634a51812f4102a35a1febdcb27c37358cca5b92955c9f51cd3f514a01575f10d153f))
(br 82
(br 144
(k 7 10 0x168672d0d0b43e20caa2ab00eca36739e038121c83a7e81207cd2ac6f4288c72365bde19544b3ab2740e3619d9a8d06ca37a5a08c6c7f51391f70d1701c1208ef4f6049ca7e81d77048720f9a01c722e7b026671f99d0d35)
(k 8 12 0x5981a249bc390688c0eca2ea21cb341a1caf45a0d170f10340efde9f06b2a88071b09170a2068db2956038d8490eb10a84f30d5999d440987556ac0e91ac46380838de6d6c680d392f437f2b380d3f82d6d2303b3b286a06d981a06cf82d038261a9e75a0fa8e4d59f3544030088c0bf357a7a130d1cd5808ce5247f16f7d00f7a12378df1a2cc34e5940b4075a01f780412869c91ac456c69de253907cd1b0b))
(k 6 10 0x7ff94252c26206f408eb6f4b40b5bc722617e5007130b01c952d79cd5102f661685c3c4b11d29613ab0246c39b37904236336b44c3a048b8365b1a07fc27560e842492d1b974f))))))))
(br 94
(br 156
(br 113
(br 152
(k 8 12 0x114637f0c68a3306555444503233bd7f59011a119064fe666308f9a21173ca0ccbf34837a22aaac8648ca04cc192102c19b95551b5114c67f0ee5099919fcbc1981914feb215605466c191445119d1184286f53f58c8c33648b9cd1f8352fbd957f05ee3fcf0be241ad044c25ff728a4e0651c3f864d49fa18c53717f182b6d119c94f0648467b19623214cbc7a14f25adfe8405e78cf56b8936a17fb94539)
(br 147
(k 7 12 0xd682b2067d0889cb885505e525caabfc878aa1ca7e7b185097a9c8cd8803eab72831e5089e9fa2a87867a5aa84ecf95b963230ea7618cea5e0bd8cea769e2c8bca4b54d8651797a85e5fe8515a821483cdd65e917889390a751d42f0f115955070ab6a31cd82b6e59ec67ea4e20ab45cd6de8cf6315d9eb518caeca29113f5390bc67aaaf56e258969f7229415945)
(br 127
(k 8 12 0x11e11d54647c08d082f50fcde3811d3ef5459616b5581919bebd1640d4ec0d1dac392391a1d4de848e5e9e0fd4fc1c9fa9a85ca584f540d56c9d36075a50a3c59238c8883704c3c2c07a0ac86b0659735568fbeaa0e3d8060cd26579c2f0e3612f59529360ce49922f5a1394f0669b2f07f25f26fa7890565adfcd50074159110448c1feb49dbf0211a7ea4e06acf1109eb505640c590599223c269ea65113f53945)
(k 8 12 0x3186da8c0e8ac413d8c73be0e5294a0655c088c8f9c908191f68871479c9186f87fd04a54904a781ff4106524a4196fb5bfacbd91e1923407594f100eb2920380d1a6f528e4fc66af4aa0e3589e3435bf81997fde9541d654a1d92592728e03866fe6118c7f1299c094b1e018441f17ac64a04f7a0e229e2358d68e2949192f0195f301d3f55403a7ea953c2281d654b6e01d241c8cb5803b1072d6fe155643b39074fd4701ca955d3f5ff4a4031d2526b11b94115))))
(br 119
(br 158
(k 7 9 0xc4c31818b992234783a326481e081d18c0d64261230d2cea04296b229152144e0418f0e8428813cd47149d8a8a256de8508fea8a58471fee564271294819aa656186ab28179b9e3547131707)
(k 8 12 0x2e1d0740717510eb86550aa8e2ae7e68039b5bc543860563dc297fd2f8103e67a46adf0c2f92f090065e469486307dd5b53c03170816d0e85e22323b8181d56e564408c7725221452218103e17b18b83a88030905ec61481c094214c085206550759df097025500c4c148186b14819aa568a445541c2ca7884850390a06aa01f6c8d032e4bca60454288525e2233d0a1a88aa8380cd683b188d23adc59b9ad2e4a40c5c19b5b1a8e156df3c03350d4c2319182e55adb91d27))
(br 117
(br 155
(br 151
(k 3 4 0x213304253a2b1)
(br 158
(k 6 9 0x4c422897c80e3584f351c1fa8864a44788ac40ca09b7442484e82761643e49233f444e82220eaa04a0faa37c1cbf2467b683b41355b52c26375b59213f4fd57229411145)
(k 7 11 0x3ac944452e5bca2822c5bc5caaa8e18de2f903ea21851566e4450b2bd11b9292f0112f290c6032f106b290711590840fa143d5418fa4bca5477c011e92903b10cc0bcf27546606fe1645effa350235ada1d8c656dc8a4bf24318450a9fa2cdb8a41137b9643a0dc76b6e50514290443b8555007c9faa7e8290f91aac888353f507f9d9924a7e205f929209876061141ad0727)))
(k 8 14 0x30c5ec62c8e42f290bcb2c20601e0832b10646b0985e59610345110b23589b8d614c8616b597f03530ad27099bf54c3052b25113111ac6fdf12c9e1437cdba82208a88c351df05ff7a0a504ac9cc3355f474d6b547e5597b0ee52cc3130fdbd8c1aeb634099f8864a4cc84eb4b9290bfd0a07c852767e20c84eb6340c94979381f89549d246b5c94ac8186a9de1822d608b785b194285b1947888ad8f2e45357aa96249ac5511dad641f864197d0f95c94818c34933504c317133907))
(k 7 11 0x460a6040e260388c2f907c1d8c5c230651707630ad07171aa073fd688d4c0c148ff817a85c1d8c5303272f08d4463018322301e08c61d0b849aa5c98c1794819aa262e0e01c8c1fedc240c07135339ab))))
(br 132
(br 161
(br 115
(k 6 9 0x5201009b714939320541cee52aa14a3c68274909212c2228270fd104948a0e525e1044c7a3273c2401d34097f350b1140e521149c455d024d6e40339e3525074739)
(k 7 12 0x1332b4c29826351c1285e6a1d3876e4e46a3848a51729e0b39c30174a7a1fe940863dfbd9e798d4709c096108ab9270fe4d4e4791cd1c8cbd4d3423c6830d6c1ce44c23f4887c323c683f83c3ec1cbca4c330d9a61dc8383e65c97b0cb707879b71d550959b306b11166325e4729001392f23a654c568a49c2094b0c8f1a099c85ca59ace4b30078cb96b292f0715))
(k 8 15 0x34f058c232aa94b30452e45032a88f56cd4054e3ce4698480d5561956d44f4063d4dfc004cd1c29a883b82f6f5b01534d0ad28158be4254402dbc2b96dbd9544074c1bc241cee4163197c8928e120e8928ea6cea21bc6f5153150e44b01ab1864b5911ceeca0449c72fa05e3ab21366aa3204527ef166132f533956226a7216628b35cfbc5b2cc511305b495167cd353919a38a3a618d4463ad0cac601f2f2b602520a946140084c546709e788eab33c135bb312cd51315ef0975617c92c2f9131535395507))
(br 108
(br 146
(k 7 10 0x1028ce02ac80259888114907164145431ad5bd4b06320048d071501412c3590304bc34f1114590749054b2da379660e040080306008ef0ff5181c703e32aad1deee0052e1ff82bf22374459b305ee0b2f9e2d88116417467fc4bade087c8c83be7860d693c6965148501031d)
(k 8 13 0x69332b4f6ce02a1c018301483631e40c7d47c401a99382d809fc14753db39a8970e998099640c7d47c497528fe5903351031e0a422d69a9dfa4b2064f860063453514b88a0d5154c3a1481fc259cd54c3a0203fe5443b38ec68185200d4d9e94fc41e381c8319004418084f1a51818f14c0e326f5e40510854a62d9dc74042989c1d010f96785729a7e8a633bb8ebcc68184204edc7f2600e04548100d4d9c5306711018305a5470a43783e60fa5132960d9c9d0c801a50321d3))
(br 84
(br 146
(k 8 13 0x408982ec0c7b1c6507294a56d078ca8e32a61e464759c24893023a094e44c36c08075fb0bdc074d43f347cc6687db84acd9863811140c1900d4a12288e406260c832920784acc880ce4bc81e37649a80f350c87c80701ae80701e69b8060183ad95d2401864941b80f6b8e00cdc395779ad0066e6a01a5c0f129caea0a98750cac80788d8d280f12ae85ed6a0bc81e6a73060513581c7033b9b501296ed5df9a7779ad0f3de04cb9a8c80959031d05)
(br 126
(k 4 7 0x10d2c988f0cc18280d23eaeb274a2651)
(br 196
(k 8 13 0x1fc289420a3a3225ca246070a2971d0a24d02a9808ca384d77c083d02bfa0c04115687f19d354cece63c26a989a3f1d09a051d014794d5300837558140aef53f42f13b4d530142302a68ef79788a2af243b4d9d02ff0dc9a7e28a005359c941acfe534ed4c2ff0fd95792671d3903a0509590300f3987e87cd4c05e22d978cb1c04673906b3d7f03534d0fea67504c215303026fa3249acea673263a802061fc0e44064ece60c26adb1d02390040c037f5305a5)
(br 96
(k 8 12 0x193b0504c3905214a84251008a205192040ac6ce20481213b14c0763f3702395d2047214604038e00735e6b59c051065ea52896606563c8502805cdad07c926092a727924202a9425392c841051e64eb41f2ce2983a02a4d4cbd4a5995033344949934ef1d92e3a0a0c8747efc440a8a5cb39e0940c1926803530fc43032601864143fc40a8a5cb39f2a0992613650483f810fc0cab2691a980691194d62103ff9c0f3bd53050f933)
(k 7 11 0x1a4008c87c8724b8e4f63c1354c3a012f01564453c89b3a016b474e40c5314e4c9a00d4d060b4a0e406a6831283a1cc780c12b3d2ae80b6f272068a0e40c25a567ad074029700b2e398f03b7919e8a07cb3929c81a7ba083a13bde0128a5e563c1d14c26ca8e978e40c408964c00c18957f5305a53f)))))
(br 68
(br 196
(br 102
(k 7 12 0xea489ec2266d6018ea64bdbfa786b013fb3828d6209253d678600f67030900613260e83afe03053d0ce82930fe190500b924201dac1fcb5829980182a4b3e6a381281c081c258c80c22a0c081fb124d79a820e2a01c0920b38c8a56b749041d09030555)
(k 8 15 0x303815ec051d4199a3b4c155520c812a80eb40c80823828a819280284818e9380ca782b4c064741419038aaab783a2088b5a7b8f02a3d10e489309928759c0aa98120a9354c95140c0380d07560041c0603ee8aaa9c83a0c9ea3c0a8caacb85c94c3e453410192100c4df4a7921e84c06132648a0c550540cbf455ad05b0a8c808151f5750242a064a0f8b6067f7b0524c694f004339f88197e80223b3d68536b045de394f2c43901217b4da5))
(br 204
(k 7 11 0x1663c04b0d640c2cc9d28721663cf4590300a1e5ecb3265ef4a3e20fd4b3862c9e938039300393217b0a501c9909fa84d2100d4b262687e879f829832944f4c065b56401a9d584ba7a987eb06590504a07a78fd436c0ac87a806dd03ec03b559c31555)
(k 8 12 0x827259029a2a09c9640c671643a664e0a6048fa9040ce44997b86b05415920c3a2f415649cf49324c7c415270140f93314926ce834a205643a4780c840ff19a0ab25200ce52e0e5031e0294c0d6459299345305a56712e5fa2520526679021f20ab21d33472974c4081d64078880339530ed58475309d4b063a8eaa6035900c7414811fa902b2c300c3900d66040e8e3a80cad5ff411555)))
(br 52
(br 188
(br 161
(k 7 10 0x132c84729004262384e82520d65282b3020d65efe012ca98a81f91d4c43de11ef5664c528148ffa43f58d15278111a7e47534d05e02468ff4a149787d85e131d27e47178ad880204e8e022f1d2941285e9fa024e3f80634550455238fe122599d7a17948cd476b415905)
(k 8 14 0x57a5150e8294aa6fe699665284888599334c1d6551c111c23a8aaa980920d2b4c41470836547550834ad317b9a8e0a8828eaabf6208249065eca5e8ff9af351c52c1e987ea249051d56bec07fccd1da634c4433aca0d8c2da980d280ffa3a884a2392d665d567c414640940465a606142ac8a8142507ea88caa8257503fab11519a50cc2213a6c1f2288a99373a09a3fa029b838f81))
(br 146
(k 7 9 0x383a01d1d4e041c89902b3660c2225284a73b60601a995a0e018de0e0aca5bec42a3f288604542380e5f060eb725eb203cd1d822cdc87c83e83d1c1d2f81c905e7ea076c5068e920755ca201d1d4c535f315c4914dad1f340e8ff8543ec69bc834b59b94105)
(k 8 13 0x231c8ad1acd9064f020544f1a09aa68a7204ac8390e5648129153bc21399300e6667148297818b233c9830a15d406a60fe08f8867392c6049c019980182b29089ace6a00a6bb93314526ce03e2b2046e45414a506941f1c851428a41d0182de87c733fe014465fead02981a51f09412b3c98c92114806ce1e73820412c82819d91e032104f73b03290590bfc9d4b022a1d9de4a17882d6b217b625e514b8e82998b241964249ad4d04149a0ca943940c7a8b3e6a3821a50eb060a51d3)))
(br 146
(k 7 11 0x3f60adcb3c77e78d441b90a203cf0540772dee1e014448311ca53f5158100a2915033b294a2528192822599720aea0d4ec428a454441c05e6b07530501c815c9480f295c82a1461ae6c584540d6410b02a38e1df728a0b373def2063a2cf3c351679e20dcb7b878811500f967889482ac81fbd11845ee0f0303e502c1632539)
(k 8 12 0xe4bdcd40c1387c811d0978ff4a6a1654a6a27b901fb0e8287c8920e892b20a0e919aa3998250e87ab26ad334c13a08f476e4014d6f4061c9294a390f14c29818f2199ac08aaccc9208726a3f8ccfe415642c8e4d4751dac0f564d40fd30050352ac805618067aa5593569dc91a250833f1019a8393525bd1060a29a8878052f1c9447424afd9f4a61aacf3407ac68320f2f100e926b410559476711d72179040333e051c3c206951c3f127699d87917ba3b4c94006820a3e2078b90541270412ffcd475929))))))))
(br 196
(br 114
(br 68
(k 7 12 0x68243ea01087bcbc4d20c241b0d0dc0309608fe1bde1067a0909506421a3eb4a0f88cf606e74365c1f93c366e0c9c10b792d20d9d0360df4f41b00607388da9a0c242d8940c4d04d286c20e3d9c01c909507421a42721f800c79f81a7a008240c849b2e4a50d9d670841f60500ee403091b59)
(k 7 10 0x8502d2ba8b2060959ce4390724201acdc87f826a980813e3026ea0a2759c13029086d2846830341b9781a9f781a1f0141aea6186d35644e896840532826a63600b1f0630fa4037d5314c0f3ace72160ea0a3f06811010cea6ffde1f89a3f0320c347d6941f1f88c9d0d9799))
(br 108
(k 7 11 0x5ff0a0e7f06c0506ee4bfc0dc282e1ad20b154324d96dfc7c041b0280581a98340aff4a018aa0f8d87e960149200898d85838091fb3bf8173d1f8b9031b0d23205ee485690355b359055b959488850706a04541e90846363fa6d9c1be907ace1b375300a020d1d4d2322ea202e1afe0544453011903f071b0962b17017e8f8ffc0edea3f18f670d9d97)
(br 96
(br 84
(k 8 11 0x4cd391703e3205ee613ca37671f49d3eb385ecc130030d04406727a2f560df3437178de82f172a899272421061a1640f34fc4728dd46f407478f90672ce00d1e7de019f88ff5fa07402fe3e1b89e206bf893e79abf23063c7ce45c14030340214c64747c37a5d94ac5108c1b2f7a13a0ede03a880107592740f2f9a028bd17070bdc56afc84a5ff7b820957e52e1a09af4172f104413073bcd391b)
(k 7 11 0x1cb342f4cc9c726485ffc939cd9f0e4a51c836a52c9457d7340e9981d51674f114a39b12947212338779aa33e035fc0107036120514451058f16c6708c78041ce45c7c3919c1d1bcd0753c4378c87c461d01cab59ce86815598681200422d649071b391797))
(br 102
(br 84
(k 7 11 0x3d0f492e63a6e4bc41ef28df343d00c7f3d17047af48bc41f0c9d3d674d02e0305c370c0d3d01a1f634848fe22fb955b32c5d21cc1df47f162227d1ba787275018b8323e8dc1d54bc0778ce6094f1f45caa7a0a2c6740fba92e3a2d808c80504d9809cd34d8818020303e76e6f1f4bc491496707cc5e2492b04f5cd4917887cccd7d13071b)
(br 64
(k 7 11 0x14ace1b00c0eaa17f92e7e20067201cfc534bfca51f4100c0eaa9e206f2583aa8a87e550511e64819093ace12ef6e2ab662740766b12765c6edc5505e3f955530faaa2a1b01ee4bd99c15fc03a0554390f874f6cea33e2a8f54a0075167c31fcf5340fcb8d801804bc1c3d7f0011175690099f070747afe3e0a3a83d693923c7c029a40c711955b317)
(k 7 10 0x7b1c8fd42e00a5e27a2cd54fd44f2cd56dd3c42aa78812519f0a2b33d0120e362e154544f2a8296229425620a0260e12362746c0083aad9cf9db8f8aa0ff032071b170012583aaacc19024ce13071bb797)))
(br 110
(br 84
(k 8 12 0xa12f0dcd8673d0d809024e86d281a51036de0ba8cd81e9d889441be91b9c4043aa7ea3cc3aa7e8f9a43f8b86d28fa9423fd28288fa9e86da67601a2e537f039b80701a7e83b720da0c2e1bd2118a12f079def274a5349d8d3cd34d094a3d00e27d2299ba759c2306ea666ce838d803530881c1fcf54ca10903e688f50919fc71568bf4042fd12afc8680101b7e844371fd03f2ea28ba59c389e80d081109a5691739)
(k 6 9 0x7e9cb481fa0d13da6dc14a722ed29e229441370e6743fc092783f6dc0300fa6a5007863d026943d0453c098fbd3693917b9))
(k 6 8 0x3aa372699544a9e213cf8150dcb8b8748327aced3513a6ac1d4e93a4e83f780d9d971b0b))))))
(br 64
(br 156
(br 104
(k 8 12 0x1b8ba8823319c82fd500e72c603174ed59323eba564208249e72a501cbc0f7447fc2fe959830823fe4f0fa7ab207fa46e3fbe978b8280bfe6d8c4dc285e97fefb183e220f062866d6203c5bcb20f3a0f8b8d84f2f01c076301ac7369d00ec6812ff651034a529f8de5126e95946300ec7369d2f4b0b27e0340ec6ca5603902b109e6f0f907e93880717eaa86581c97d11136f62b49cb239070d21139b10315)
(br 108
(k 5 9 0x10b2807e0e6c8c6e343d16a4636b202d28811503667597b06c3d675351)
(k 8 14 0x9d6fb1118d8e231a04543aa20118361cdaa9fc1c617f4a5a988f3a4452e0d543e87a8965e2e1c9d43a34bd83368a854d9cad36d363d1f177f1427a0747cf69e6700c226a87cce6da3ce2230634bdaa85511ea12f1e9cb4ad4479ca6c7c5c8c1407d9d06530907c6369138eea107cbe4c64681da918d88108fe9175c4441f7b0e82aa83718fa4bc5c0e918d83d8f888d1f1701cc737ca23c440687d4cf7423f81f6c079be91862e1fa98c68f7b37675159)))
(br 132
(br 176
(k 7 11 0x61a1c270091ad2060f5872f3a01944139684e065a871d3693923039d30dc38249dc30716a161427ac3515b0d536d2da8fbbfa68fe0301f7321bd047fc034e86e9d4100cab9d0fd2f5b00209037702f0539831bc09031b29294694d1a47a0ab30e27afe12cc3674d16d87660460711671b9d1362708a689b2f050046c63b30359)
(k 7 10 0x1b2aa6433c140c271b2cc0a035509d34742f701c9c20c24e74c2799072821c9384e419caa94808bab494a1b1f072d2038f8f896a0e63d4a3e0194c03071f1410e469038193847829c811051a48c69b30355595d))
(br 180
(br 146
(k 6 9 0x1c460608103a789fa90454a40181c5507321371e3bc0b061ba983c096608829c8308154c8c11070359)
(br 126
(k 6 10 0x14446dee28de87c16da8435a08c061f92def0fc98a59d09c27ad0463f3de5a9a0465aa2560b59ccb210b12d219339)
(k 8 11 0x29472432659a4cce1b0e4ea5286e74a5644ec98a5290dac87f801c99081e9cc98724ed2a6b38a54d25cac1f591b0b007361082694b13926d865999c524f13d1446793a500cea0ff1b591f113a3e392c867818370ba56700307cb1bc2c6d34831b8b23952ce948ce1b14aa20f8dac830e040eceb3262c8e401fa53ab29e2523e2820f5341c9e80c84991061ed897fa699906018f564a41d0465fe038f882d230b41cfc45305a9f6e261c9031b27)))
(br 108
(k 6 10 0x90e983e6906c377b00e362a00c1e3aa8fe0f8818447f6d295ec61c0c194a1e8da37921f19d107863dbf8a67b030a4ce2c8572e373a1f202903597b154362a0460636a69dad0d)
(k 8 13 0xbc54361a1fa27b4d342948f9721049fb4c418bcf4830901ff0fd3f20cf45e468bc6c84364c1d46c7c48f338ce367e55126b30fd24d663e2274f4a413a3fe7b2630e76cc9ace0058609031b2cc4b599caa86ac83655638a2168d82d3d274722d2193285069d3bcfe012d4d13a135bc4bea1181dfc70d9caa1b590d001930025a9d1b1fca53ea982d80cd969273ace1a55ad09326b389a2b1b126420b4ac6c1ca4c56a683169273acebf22cc513959550d690b)))))
(br 208
(br 156
(br 108
(k 5 9 0x238d19c3ab7c2c6cfe156d48d640da50aae201aa60e1fe907467533751)
(br 102
(k 7 10 0x3eaa9fc29c681581ef82672160756a509a4071f398d0742c8c6c1f17f8bdc3487d7c43b3897ba585e1c8d8587607d3c4169e02d4d9c059c8bbf96a17b93c48f1f28471830bc68e9334fe45c2ce48c141c88d4ca50c828aa1b710c6070f8b82f9231b0a6050b67e906c8f0e63f0753673751)
(k 7 12 0x23091bcb2702e0e0bed8aa118bb88170fb05c24dd4404ce6ac271c83965b10178d270168d1739231b01cb8da82e3e1213c4541caac1d88558302ff4fd41d89fcec23178d05d4a06e7123124ca0e2e72160a1c87c130d8071501d4d540297a8bf48176304e14550b88b882e53375147)))
(br 132
(br 176
(k 7 10 0x3f81d9c77030a45a07132cefe037d0565a0708e37d1c1532ce2b7f3704d23149c8ac1181c9c0dc44d1c964997f0390b4d0ee8fef214e46c8c00636728e990161f6b36626566fa1a5a2721f6599a207df65299d)
(k 8 12 0xe91a290307c9a01872ca052941074609a402a5af8949c8d2158389a99231a471158394819380e01fbc2c7f039487c0716cb8ef2d2309d652f500b1e221940b1ece720164a72047d29d8d148e9051f59b6617de068e04ea69185f780941c2d34e402934e47f4c05238a41482c79c40894838d204494a41f6cc44538597191f4d24c964ef2907024b2238127d291b0725211e3452b20a99230355))
(br 180
(k 8 13 0x126290590b036b32e933f120c031a69674a4bdc3469604065a9a5d4590219d2f7930d25ee52723e205fe9e29a2b0bfe642ff0d2dee72524e1d801e6858afbc4eb184f02138184ec08272303cd6f72745a4ec0852071a204a4acbfc812340c11819691e16b194b025281e69f8852cd07c704032d394709d6f79902cac3bcb64c16f785a682d9339d31448e41cc83be0c1c54a4971a56471293900e2a530355)
(k 8 12 0x4f3993d31bdc9c03164a554419493a21443061b3993126421b3389db32764c7c4aa38a74a56434272a81d47c46cbdc7e55590751b1f11fc9cb829a50fcb4c3a018a4032740792362d8a6fa17d54cdc4d1cceb3868168d9042d0b48d1e5c073f8b6c99d168a1931425fa52720a6cefe0d8a41f7c343e413ce74c83284b53a4e9486b4858aa3f938da8305b67532cbf8d2290319cb31b52ce868f60e9389d6701c6cfc8e559799))))
(br 220
(br 52
(br 176
(k 7 13 0x288f8971b17bde2ab78109cf2ef4041400ecee6215316a882d5101c021f1b2b0054761b3966aa0b60e26178958dac812838da68fa6d418373a52162881b5900e371b1e64e9449d59290373a06c1b8d9d9b008f86719c07131b9d9799)
(br 162
(k 5 7 0x1193a3a3439930b89a410143f13301402068ed30b)
(k 8 14 0x7785816b20fe340e9fcbcc80255058aa166faaa164a0e49c8103aaae9492e2a8aa0325291542a80e38558d1d023bd0fa38fcab2f32064ef8f3bc0d1da60149799c703751811641495542c28a3a641b2c80e23998d055052ff56815918d88d2399164166c2e7d3f4128d8660347698148c92aa81f470abde522e1646c0d9493b4c0b04a7252aa00c4e4600c144e40a8de8525603aa8ab2e23e752e3e8eba0e8aac77783855810ebbc7c02074fcab2f324c8721640a3c07391f9fc1)))
(br 40
(br 108
(k 5 8 0x7ed38e1d13e0ead34c2963a38fc07a434aa8533e3f590468e3188c3a7e5597)
(br 132
(k 7 11 0x91b01564d34d1669246884972cd99181dc0fbe34151c06c69651a5f4e49c8f11804ef034708f2305038012516636d2060440e01ef002d64a04814ef7d6919550e41c838a819071b08f1a2a9d564064953f404564bdc50e48443e1e2d2c139059f29)
(k 8 12 0x16554a45e918b2521f2aa389755155642302d9b8d054734e4f2c2aac8292713c279cc9e991a092c9420da98678fd5f90b23fe1133930360ff9787e964a434072ca2a1fa2ce0432b2aad36e1621e20a08c6c0b1a1193807dfc1d234f14682ac80a038a805158d0c603818471ff48be041a2a4e106411ff278286c6081865021f8edfc3b0715390260e18c3ecfa2a04cbc5d28d0bedc129eebd4df0d410559299f)))
(br 28
(br 85
(k 8 11 0x84340d2a94855594992e931553c51d744ba38397781806aa522e0ac3d39d3002322c832520a00c5c2766aa15414362b0f42f4f404864cc34180dd9e4ce9486858058289c058db7a38124693c43616b20329e0b390265eeb205ce6ac3600c642b0e40cfc54a67c3f0ac7e12930a4552788ac520788a4fc07a40a67d947e00c4e460e808dc6807550ce294f19f59032aa0d9799)
(br 67
(br 108
(k 7 10 0x1a6551548e92699024f83aa8f86504aa80f16547027650483cf948a2533280e03093f01cc1d543d4554fb28fc240980c1c1d01470512f7a04f4c873f672a88d2742c1d2e3611c553a83290d)
(br 84
(k 7 11 0x5200ece9a0994e189d290b4ac6c341b063ad06ef809028b9c94836b33e009670d4d01a02232bd30a6361942f6605290136601c246c0ab2aa0020d291f0062e0143c4a40101a0206371a148020d118d958651b5982603055547)
(k 7 11 0x4f499640d2a9489315566dc1443646972b05ef87279608c0a1f6b0d897c155475d097cb2b0064e0481554a4550f846560b7bc04290304636051d471701fcb510ce0a7f09e28d052328ac823b50340e918d8460b1a1f4705e3f15054361f611dbe3fab1628e363184f3783ef8fc5594120110f1472f105299f)))
(br 157
(k 7 10 0x18ce1a1c92f1e1c81834b41ca5c6c594113473a606d667c9330ca4364bb38687d88e2906c4332268ab9f037bca4bc118db780d293908f1e4c86cbb293e0d3f80d4d1321d8d1b231664c0d9753)
(br 58
(k 8 13 0x6f03ece550503e08c6c0b1a8f3e0235cd95448c0bc40373ef8d05471701b598d00d8495878a5c06c24acb2478d07c7326ba14c4d0d84958be5817279064f0b84b489f4f104e369f8d59039d36993b724c125924c4f958fc554f149a7e87e556903da123a986a8865108246c0d849f8069789cd9423068481a1705478d1541b2f322c8ac0d3d03d9906cac34aa37a3a981b09c6964172a86cac036e77a1a235cd5664240d4c8398bbaac8068f954bc4032e82f3e0d8d47050b)
(br 49
(br 193
(br 127
(k 6 10 0x24c9a5e108d9327e27c843a034f4cb3f99a100c4e0d1f968014a33e99650f117b87e82468747e1f97e738d99cb47)
(k 8 12 0xdf19ac5ba7d9849db969e86f0a46c40a3a8cf82c03c51d44398a902431b32ca3f80c0b74d340d01c986efcb327cfe7a0371073a69f0b435b4243f80c5c471d01e0c6b08f323fe32444d50dc184942c91ac8d737f90b47e485c41e885345220ac91b337e0a129b455198882aacdb836550e836556990e588d05475d2cc390184814472d1734c1b0153ccffc550db983605210b0da360e828de05159f1967e3d03c43fcb4706c873f00c0a81478d995fb))
(br 175
(k 6 10 0x759f0eb3e3f8b435440d17f9920d264535a064e06c2442059e8d35d93008b482cfac83d8d2509788882cf949c87a5508c6e5cd30d80d0500ab6361600c94471d170aa3a0d9901)
(br 181
(k 6 9 0xea1f07c643b9607d1c522e064a44f3e40a5c0269805cb4721002364d0a4536f510caa26f7780414642c970a65e31a0fd4c491f848478d05cb99)
(k 8 13 0x2851e010523c06a6012d37e7f6478b4ae05a7c9f99536d0a53e0b6586582bf80e65fe418d1e010523d06110083df9b403409aa6304c0c241111e015b1848f01d100d1e22bf60a4782227032d7f902c3f4727c8f32a609d343f139553eb20258e642a8b807089ccf948f64b9ec7e29816343e9fa2d47190f502926a659463018488d7306c7a8f0440f2c14018489f6316c231e08818288e298123c01032d5fb7f908d027f19c11058f0040c471f87e479907538fd))))
(k 6 10 0x138521a24f2c824b9382b1085a64346c06a88e74c1f25d1b321f88583e2e8e25c522e468a52f32aa08c6c0ab2814127202ac81311024290563012221d23519f))))))
(br 84
(br 176
(k 7 11 0x15e9859052897b0c03a98b53a365503ec0a3e8153ccbe2550b53a15af88d93a527fe01c6c14c1c6cac1b4d0f43d670dc993a53be3fa04262d0da36149659e76cc0daca0c00cf59c36a69d99)
(k 8 12 0xe44bce9ec7897633a80469391b0ac52010a4e40c3d2698e528200a8111f785a031e332cc0200bd37a2b05205bd15978531bde068e0f801d687ed494036f806e7de144940ec94b534e74c01c0a2fde08c25022c82928288146494054ce3a7e8395d12e08a20b94a640380ac3810cf4832fab2d2aa0aa7505590ea2e53510a20f9d4145c0f82c18b75914e36666c030a40ac631d686f14c141d577c530bc7a0a04c1c6c1729399f))
(br 108
(k 7 11 0x2a89d0d0e9f803c708c0b3e118ea387f0d0a61b1a4e5b97d4554f101d231b8d07a9e203d9d0fb3e8687e94ac81fa0f306c553dcb007670919d4c1d8137052554f118c4f8fc09021a1fa06c7ece05156072fa47b0f87e8d0fd2358e1d06e580a238f61f9f672aa78f2a888e41aa8034707d54740da98ab061a0206c1fa7e472a81b9d0d97)
(br 68
(k 6 11 0x292c1b09598b3672aa788aa588246e35643e87e80ab24f8340d87e965a77c60cf93a02efa36150fd01565a46409caab2ba2cbbc5ecca40d8361a13ce74c2cb386e591b3f6993)
(k 8 11 0x74146f4058d2ff0fb3897c1550aa4123b7b88e55592901f510bfc3e0a9e227405592f702a1f6163d3beca1fa0540a9e60f89c153919034329f454e47d7bdf4f1299f08c3e13f3a3051fa5940d8c8ab66fa5204a743a87da4038d83e0b3fd2007561b1959be97b8b8aa4d06c821ce9c989724c141d23bd05a0b1a1f00782aa8e0f812058d0cea27d07424ac12ce4092b12ca23ebea154140fb3a8a788371ab33e0d87c1b9717cb)))))))
(br 52
(br 232
(br 156
(k 6 10 0x118d80e8483b637a0a024ac093f51474c8360231e75a2ff59011a9b39f842ca1b998d2941be6c1c2b231b0bd155be6d4a8e0b80eaab20a0b8ea7611a066c2ffe5234092b37510b)
(k 8 12 0x6018d9551c28aa8e81bb386d4c008d936ce5a1a03e038e14a8ed300276664b8d8850097d802761f55c75f90b2aa9304e0d1b08c0e3708df556343729ad991331a970b2069708e723e0e6943e8caa80700a7a836b37d03292525c5901e643700df4a554071946f1b59819550071f79a1b8bef4142c3709b5f9037d2923caa06c04479cb3cfecba3f79b64cc686f052883656599fd649b186fe6e9a1617a363fd9a3a665c029b80efa2cdf41f71867fe02ef929bbf80092a7a9c4b31ff7cb3257d03290d17))
(br 244
(br 156
(k 7 11 0x14b29903736565100f5a118e23b51998d294a20bfc13158f93b5a0e360a736e53e872e28e0bac828583e24cd687201c6c0767ad0b03e2ad07638fe08071b1be6e0acda895a159447c2f50f87f250f97e8375a16b2144df072fd06eb417acdb7c512fd1f470d)
(br 180
(k 7 12 0x27604a4102a26e9d388fe08b400c1ca45a82294065fe14a5c5fe5f611f02028a40cfc4ec01bb8154e94c08060fde206944097ac78f8296758c065fe00cbfce4df2749deb2ff07322df1f114b3a5fa3f820bfc723ba04b30e64d3efbc0cb51c9b2047c73a6408ef071de6e36cd877898582a52325b564ee0734030bfc2ff2939c155)
(br 108
(k 6 8 0x149dc123c067e4780c03cbe6a380eabde06c8329049f8aa01528038da39565f3403c1c7)
(k 8 13 0x2b296f46cb4671360600e38746f351da60e86e26292cb055416c046c2686d4e6c2959801711b7d0c31ce3d459c011b3706e74344700ab22a9480701d45661c828a400838fa3e6873824a0a55403299dc5997a804051481838b39dc10bd158d8378f050b2d47ef08e6f94f58bd49d1365a15ce8039b23e74fc7ac2ccae74bd7bc0d959de9a970b252a6ce8f8ef06cbee749b17a928037d4eef948fc8159342cb3292511c9d292fb0a54d0dace747cbf423b89673a2cc68655ea3cb806711b966fa9d291f10d17))))
(br 180
(k 7 14 0x3e04ac8558d1547e642acc8552ff590231b2a97f8231b08d57bc0303203c91b338b2ab5a779d858599f69962b304833c09d858365952832811ba8afaa3966514c965547c0ec7c0d9547cbfd1e5f341f107f646274fed8c550e6453b9200c8c721caa8897f8aa00c5fe2b4caa8581f13993ad0254217e9989fadc90a3921c8742439931f12a8fe08ad0b0ccfe232ff0e43323932d)
(k 7 10 0xc720d3a1a15634550b2744eb3a693a0b290dad0294b8529ee3ee1a002067f4e8684d0d0fb6605470b00103476093a1a53de2e06855ad0b055ad144bec054c964ec2cbfc2a8a29914564eeb44dafa936aa2c9d97f83e3820d1f9f))))
(br 232
(br 40
(br 132
(br 104
(k 7 11 0x6c1c2dd986c6554011050339471380a005a46417ad981aa928061c8059b26c46fa068e05ea5bb3008c88e3b4d8b6fa06abde01c19053910a11073a815652acc2117d0afb2f75921422c10f10539690270702b1802c6cd815072703ad9f0b3237d0ad4f36fbf96a118fb9c9b92e1f700c1b23b504e075ae20018fd255f90bf46fafcda8ee5bad030142f50d9190adf079f9b0d)
(k 7 12 0x29c83469bff783e2674c02848390281d9a3f78050e6cd1c36d469ccb4806e58d8b3390f80559da8681b0959f7a3823f4a97be643c42b2c89b05046361980e060bde558067f07fe6cad0f8076ae20a1a8f1a13932aa1698c3e85118071b3947036b3470d97))
(k 7 11 0xcd1c1f5507f274b8e155a4555f9970468e11cc8720289d4a589c97fa643c40de58b11b0ec151e340e58c275609b6307831b0e420acbd85f6b50d2b2a5344e6bd43b388ce2f517fcdafcc1828a5050c6853b81039054712cfc31d2b2e88254d82a05fc1325992116f76084e393f0715299f))
(br 156
(br 104
(k 7 12 0x473901307631b14a39651500cea0fb8894b7a1c964f4a525050de0ff9be0454cd28806632723c3272a5050136515294649d8d22272cd294429d844e53c15c41960c1431b2814566d3d41c898c981152ac3f0523055fcdf1365ea118301403ab1710a9b1f1022e382669f8a83f4830b24e6ac3a924070d831841911170505fec6569840c07113a8a59918c9b033fc9157d)
(k 7 11 0x12560120ba89ca38ab336a024d39608c0d5155022c925390362a82d88395f90917e49b38aaa897fa38a3321e2195962a1b0673f0de5ac804c3502a22a026c46c56aa89bad170b14f5ad2c4bfcec151c67039fc0dd691ccc685505005550759034762a8afa40d42b8a88aa1b01a8ea204554eab36a069d694118d91a590463d172b510db5a0d991540bc6ac8120d99059b0b))
(br 132
(br 85
(k 6 10 0x3bc1b66036cc3c40d003cd0559f785855668afbc2b0d9747003aaf78353c41b8d07c1b2f3202575088caa80e33bf8685b9b1fc59adbb89fbc190df0fd39b3250329)
(br 175
(k 6 9 0x2385981a382eb4d23a8590b0fc4a40c941e85a6428b28a27a002061636560b6057f2d4e40456c681a381f739094a5ad03290d)
(br 67
(k 7 12 0x25d1b323180a3a3783e0a0216605ef8d03471d455238084e04814940ca407122076701c14bd47f036ce0f9223918320683c2877938341d4a214640eaa2da140a5683a380877ef11c524a07b677834ce7502def472a834043a0151cd20f10ad0d77a3c685606a68142c0508f9a8f50929039b)
(br 58
(k 7 12 0x7c11e3416971f70f868390fa39288dcb0ab1a03cbcc81b2b0b0730fb2a788ac070f42c6b97cd1cc0501d5c6a3f78030fccb48063a8e494d202f4c158071a120f42d2e8dcd05e29e24780e34151fbc2d40cac234240a725a81a386cd88e07d1c94d26980f82a7892f9a668fe03058d47ef3b)
(k 7 11 0xa164d0ab2e2ac6cc9de288f8cd5100101f7e682858a21454cb3cd066023f8182f7c68cdef974701c472a8c80223f781948529480a8e7229815fc1d01a169a77839a886c8c34acb4035342c1b06c0a8f1a11c144d0929039b)))))
(k 7 12 0x1b472a81b472cd54743f98f367153136364db396868511496555a40462a86eb6340c74a50186c7e2953c1f294071a42002bf201d6c68da3b4c0952816a208c23017d108075f956a381f01098d2143f2eab8e4183619d4c2c4db3c981b1529ad0d99))))
(br 156
(k 7 10 0x11a0a0d836d25f2278a372c092c43c458828f80a75b36463615b36460b1a8e9900c3481b88073b4e8eae36a02883058fd0d20d1508e0a2f1a00c54031b234820ab336035022a05a503fe0b8d8030fb3e8c97165150f6170f105693929)
(br 108
(k 6 9 0x1f2e823bd3d954973fef05509c7052aab214d28aa01c6c07472af7cbe680701f7b1f04a502e7ba5d305917035569)
(br 132
(k 7 11 0x1c0ab31588f691df9a166fa0ff82cdb48194aab4c07cbf56aba00107cd1f0e406524a0ac1c03ee52ee061583e68b39dc123c08c6c0b1a065bde8e2cedc5ab8a689a0de59585995f58b32b2f525cbf405fa0737675a02a3f4052340dc4b32bb54711cb21793b66150f1006215ff1ff037d64d806b42d81dab88471788eb3661780fb9b031b2b290d)
(k 7 11 0x1c433d280e4c8f01ac8e21ee947327a65507e3d0dc9817ecdc7eac83325418a41fc9acd647fc498a4149eac86f25c4340e64f4c00da564691653c4a5540ec16340e42505bd1597fe092611c69685a1697a85a9f60f9d8720b7bc0ed4599293a1cc15664b9a276cf04332d2ff4f1475d)))))))))))))
(br 184
(br 94
(br 146
(br 117
(br 155
(br 132
(k 6 9 0x1144505b016fdd09c6f5b0bd1403d5acef2f5b01291902741298f092b7104a49c0f86b1929278d12452ef2f07)
(br 66
(k 6 10 0x4a2dac8fb84b6a094c41d2ceca788f470015b7510a771e0dee324e00764be760fda3a92823fb5879413e7adaeed814a1f2bec64a6781cc6755dd1)
(br 77
(k 7 11 0x8e59db167bc01b94b7b61d587bc3a91fbe543fc1d115640ef08330f5593251f6ca50e8d2b29fb24381fbde5281faa21f64f310ea4a31844eab218d6476dc8f1458c0387ab0edc6f288a2070f51bca259c3db5f)
(k 7 12 0x1c22f9166dd745eaddfec593f9d91785e85094a4e9b70c64ade622e84a596901c34ac89467745d7501c689d8971cd40ffa881f60fd38c1f6b3861998cbd7c3a8e8a51cdb9280e6316e33ba353aac863250a20fd1cd643d76c511cd86b3a2be1f22dfa4c7a52883b070ef1d1c30ba81c9e5f929e212802528ff051db096971f24070ec4b8e6a2eba8de63d298e070f50deeb862f5f6d))))
(br 161
(br 132
(k 5 7 0xbeb41f8c9749d92940678cbdf403ec64225ebe09d040c9391634452f0729)
(br 77
(k 7 12 0x529d942db3096d646781caf42db14ca54be0b092f2a1fe14cdc5235b0c0e0559b7188822f08b42d5309ca943ddb8c37f2e138e6c31159d90128c949c9425fb08665c128c9ce94730321ea07d4bcc3282d6c3595f)
(k 7 11 0x5d348e3d91a4a40b7e7500a292f5f03b0e5080a5f913d876c4310bd7c941cbd80a4a1c8525ebe9e21f2598963981c6153e317ca4c45f0bc4a42fac972527093f678cbf246c9b6bbc2568b6f625c7227d90a574ec1c5baeb654cb7026fa47df8bf641403e5ec3ee12da97e6dc5d008720eae1cc4c4b8ff82f337732f1022179978ac86619976bdb5f41)))
(br 163
(k 8 12 0x2b008b8451705f669ea731644b5b01110d2c60becc45f412cd62208b4ac837805a5ec2597a97a235a620cc3b5b6342966220b682de03b20295b4b63428045c1c0ea82df0a0b8275b4b05cd9416f01530b2164a386960e9d5be14a5208bc71e8e197e920bda40edec60110f9590f51783987a8bc5c178eda0b78b69602be166dc17acec97c2f9784a17dac8e2f590f94f105ebe5feca480754f8c11bf075bf640bc565ac756f5f4105)
(k 7 11 0xc60104f6d7ca604d24448f4182e382fab94422022f80211a59102205d902386bea563004ab124df41130837a3b504ecb342088b626da09f546fdb03e56c0764016181f135410ed4101290ed2741ab5f0739))))
(br 113
(br 152
(k 8 10 0xa7a21657416b605998e906a3fab36e198a3a25b5f345364d9798cca2161ea05e6c60fe99859783b84db97c6c93bbcbc0b3bc4ebb76128e36a198d36e5f6c938ad34dbb64770b45590bf0961284c322186b404d685849add94597030a28e34db827e11651d2fb20de5a9787896a8217a8928593d17809b541975f10ad12da88ad3496da36ac60f49507ea7ef6c14734bfb7db6b221284a5b351deb50969750b19)
(br 92
(k 7 11 0xe206195f9067456c1256416488487a8133a80f6d04833d370030edd475b7db41003db910e5b21c9d6e60c3d47aba0f60c0460c267281df07b070a0f644a5688f60c658c02576a08cacbd803415357)
(br 102
(k 6 10 0x95d4250942db272239c2b915d045ca9a78ae8ae470b1045d913ddb89133d9030d68e2388308a7aa5ec812571d29e2bd470b0d2c616e0c829647b719)
(k 8 12 0x11e2f42c64f61d8e4d92398cba0601863c718e0463030e55c2c9422ecbd8984710475255d0ff072822084e0cb28dc3957bd4f032828fb220af44529505ec030c92db832668ff40c20a39d8cd4719504030c9287f8030ca38726e1cabde85a98531f2e98c47cd8618f3a93c082752db8024bd644b74a8e139b212dbd2b18c83237019bdad0ce1119256311c1109816475588ecb7ac7b25d3983))))
(br 115
(br 152
(k 6 9 0x17c4d8449598a2c60484a08adb087c04642f4b8970a62f762604a1c5fc6c21e87a136e0c25e4e0d9ad774513c410971974903)
(k 8 13 0x389725030bec638c48c62f92818d94115db25f6d07390be07bbebf76364be4e5ec60d51ea588b88262e896bf820ca37fafa5e885f2f3d116339830510723112e204d5c87399152c1ce44b0b69602322ec5eb60245ebe7b2345f5a03a3c5ee61c8735a8aae096ec3d2f5d05ee68e06a608817ad9487c045102b97b28292f4b2700897a49becaaea2c612c7f307db281f65e520232026352e1154cbc4715f8d841e84db839ba45e124e0239e613baecba48478d5d80fb228386145112f290317))
(br 114
(br 92
(k 7 11 0x14c728f03864497500ec70900fb6260c9e8193d4b1f00e1967098327a1ea5807ab3848327b6eda1d5b40860456ed81b9add4c3901c8ae8b70920cf41e9862673be40c28910380c24304e7444cc13d73065b7dd05bf6bd928481ec943e5da2216eb2f6d27a32c60c924534b039f1a98481804bf98d39a0fd065b5641cc122273227a3980b208f9994652104a656373391357)
(br 68
(k 6 10 0x1837a7306194e54c012334a609cc194c9403e6ca12722cc061242018d296a6f62e8030c94c0e6a0f9d57734091edc8da3384803093d6959)
(br 84
(k 7 9 0x52c1851495329473bb13032329cc1902209c89849c70c86e06a64a1260c28a4a9849510e625cdbb1c8987f8721cc186ea62b73409d69cb6839a9a8906530c7824a72937a1b84c7a09dd85ee11c1c4781bd07afa1b84c1c4781cd4959)
(k 7 11 0xb232c120c19597706406a6418eab3020396d2f9590920e494b25f207e3024b779ac1130ea5f2ad182064aa6ba125ec28a48570e6ca0ef62ba0494e44ca5063697b0646eb4b192825d6a2c09cc196a369a8474934824e6a38d6f4ec1ac96d30a4ba4836b2b49cbd86e018df70a490068a72d24a0516dc781018ae1941c03714b39ad5331))))
(br 119
(k 8 11 0x5c0848a4858c8e82f035b806008ca388e0044784010c83a88b82b989381d31077641cc8f9e0e2e1480c688f8102c1d447b024c4164081cd46c82d5d025685bd97b0741391310e0b949d40c3aa48a43d16c06dc640b829438bdc81816258b8756d0bf08cbb80ef5b6e3a6cadd5c0c2f6c82c0f985ab83e6e31c99edc6424224b76e4a0e869569cb6a2a3c18575b43aeb0216d3623c3ec853223490fb20b2eb6896239876f6a258977261db99a8f0e018056e4729170759)
(k 7 13 0x167b0de490b1d00b096f171904b010c8b8383a039d564239660463a3d4c0e0e894253aacc0ae87f8472045b0773130dc478ffb991d4c03f4946474c470b34070ff1029239bd18e638125131946e07f81fb7a8ea6024be4733d33525643064464742c0137c65db1f2e5c26d0cba2c612422c1911d1251c645c0749302eac70380fd2c986650b1d195f67))))))
(br 126
(br 109
(k 8 10 0x950c188c81f60825cd0dec7503e0e75890ed1f6d56804d2ba928e11cd07b5ed0c4c13b1912109fd123e4493a1833bb8f849cd1de349c491bc84ac641bc0a32422d8ee4c82fb46fd08938cb38264989751d01f78d0ca0203ec258cac643103fc1fbda07eda9c23bf6a347dc3bc6938465cb84458222634232359c3ec7aee3e86005ed1a004471a4e11873853188c7e423272b0960999496031237d051a2359c7313db431f0717)
(br 113
(k 7 12 0x47d047f930fe3ef1a2191a060bf1a066e0c95cde4c894b74af6421280c105ec7cc4f1740c86674a261921488abd284e1493e958c1f1384a99c7ceb4a3a8097e827b38f819a513ba9280fa93d6e95ed0e0c066879a4e13c647c12684cefe108bebb2719751d)
(br 114
(k 6 8 0x262b8657c7c0592484015f2f0840fe0816fa0f9848986d0cd044c211cdac257e9449007c6493a8ce211f5fbb)
(k 8 11 0x4cac249084c6d24afba8277517296732be9017430382e32564187727778ebab78b91f27506764ea0c3fc4e87da0cc10cb9af80eb967847398183e865e63f998631f71cc9c645c751fc0619271d8d056ae230742e3e124ccae0e83e2f724e0f7343d1ad7c7c751d49d24bc5f27892ea0d616311d08262be577608e0c26218c431991d08c139d6e401190e98af8022381877032709f8c27490aec6011f178dab))))
(br 151
(br 114
(br 76
(k 7 11 0x298947dc04a74356d5f084ae10a992ba857108484a018fb9d54dec810fe21a6b3a98135bec7dcf6a76f5a1444c00f8c962b020198cf61a4d5d57c1da196e34894255b3575536120c43134087e27b012d2eabe4783ee254307dc4a3493dc6ab6eaa70a09a04750ae7b422b90af857c71065b5f04b353f125755339)
(br 96
(k 7 10 0x4b5304a86086042ce410b9ce62604e046b39c4d4c2c338860c6b53434ce682fbd338ca4214ef45900d4dac32a983e626ce668725e273873937a42165ecc8329097e8ec2105e265210ff25057c98320bda18280c829b412f608464109e84c7b055700643211ac3fe430553cd1ec128a6f687922cdd97a7b09c1b7)
(br 196
(k 7 11 0xf60842a322204c0ddc6b1e93219db8984872044fc44aea0210ff25bb4309acb320bc4a217887cc4d342c891ec846b2584d06dd4c09a2f5367134843fcb70f8e4b7755906415298827e229a6818e4059d96e4aeb7a0b2336ef60a02232c71f07d4563fbd81839b290a24e43f84aec3d1cd6eceda36dac5d8941755f)
(k 7 11 0x4c83e39dc8121cb9deaf85f3f939996dc1c814bccab7014b726a9858961320cf6cb32085c125130a8b70b19c954c090285765c900ac6cf0686016e58229a181fe59b700aca83991f12f704cbe2f90ef4298590c19aeafb585308ae84289a9a1c486b5ba18736b5f1f141))))
(br 113
(br 66
(k 8 12 0x12a3799a9d89c3d9aba8019d4d4322a0640406755303e6a1a97e898ea3f85410e0d5d1cee579c03ebe3fc88cac81a97e9995c4c570cc182d8167602321aba88e15cecf60c9299a1a9b588163638d90ed5c4d0c15c4d1c3fe2bacc2827152cdc8e90ffc1811bf1519291063e6191d54c130b026f63d89fa4f7a25422711f03e6a4eb3b20c852ae0c85775490645457132506442ada48015b12b7c322a137b434f)
(k 8 14 0x1651a2cba8591f4c85cbdc1a1a7859468f93c59164f619306f6869e3f25ee2f964534190641e6979067aea16eea4a0c8b686218f96eeaf60a89a15331342a32533b4f352642f76421b7254f0111921822ebb60557fbc9e5e087069e2f80675b7593d27064595d4c83b8343072b24c8063935bd10c29a1865de096426735842ca325fa1fe065ad647f943660ef40647edd663406492210a84d0c949904d0c43255885b43194244296d0d260dec29a0f648399bd4f47))
(br 117
(br 155
(k 7 12 0x7e23905c7c2dc7dc768e00232635b01b249e341702e4e1985cd4bcd51383ecc4ac12c93b2990950c2e3f20c6b62e31929382f723a189a62769e16c04661dc798c0b8cc718fe49eae94b295b0947613c7fca40c650412938424f350644f354118e695f18e692d9a9d8c935253175)
(k 7 12 0x14b1a584c02278a40c30c0d247361a581f018b88252260037e3505d0464311a9cd060ba0a184231756f1113cea138968f82132926cb0c4d3c04d240c5c25a39488be821751d4d401319c673032705f0c032d2be22b7531026060a52c576f19019756f098e61303db415f0eade38e6cb62c8ea620ca0b7808332ca678c33490353))
(br 110
(k 7 12 0x15a1f2743651716d3a0664e8619178100601c890a648ee442f2888e42b602328f041314c82cef1c0c45c240671f70fb2b319909273cd47058163d86ab5859d998f6059dc48162e8286189049e997553)
(k 7 12 0xda8663bd0965eef63f29e2983fa49b4ec7e46aea10cc62e3fa9938178107743173310a42321d5ccfea66216e2f9a12734497b14ef53c064191f7812dd4c5e351c238ee2e86630fc4720c6b2be7b0868ea611cee862e3fca18d647310d1d4c398c98c7743178d18c17432b0850fb058987740b6ac83173537551)))))
(br 161
(br 186
(br 117
(k 8 13 0x23f28c21a58474229a582520530584ec30a482d8c8394c5eb6343249405364a4ec291431bb35a0e82359337a468b8522c8a57c29172f238e32642e1f6564385317458d31ef16e5f6b38c0e2e05d051c229c811195082ec2925e004c230a4a988dad0731572347246a6524e92cdb96e02a0ac51c24f4830ad8b8a75b1a620a441052518872a59ca4149391643b1bb2032b6b929172f4f)
(br 113
(k 6 8 0x594f2f26482279aa3a984a2f0768fde2f819e6aeac9ec8847bd364e49a0d4ae8f9a2ea8426b58bb7a664541073b2994f1d)
(br 115
(k 8 11 0x89174cfbc7a0bcf0c471e8beae18b653c944c4917914d617fbe244ca48f425df95c7a5e6207a4b6fbad15b1bb2994f5317e8d17924cc14d86fc47ef1ec485f2f304a68ed61153f42652424be22773498862d9236653c7477b08d94166d6857cd3f111c3d23e6dd857ad23f4829bd268533d268b90f123934a734bc111dc3a6697fa795c04464ee7fe09ef0a462473f10ae47114754c209f8847bf2097f8890e3123bbb081f6b9184ef86cf0495b070888eee320c4748ea601c4d320957ad8d17)
(k 8 12 0x5c13f5de347421cad771d21c2143bb8bc6a385b9289821a4bba047413f0c1c2f8111a8e3b9891b6e122e0baec430b978178d11c174fe9178990bf782e9e7fa11d32618bc69b2048b97b0a482e45cbd847701231ca9a6861dbac8509cabf4839130a57c771742566444f4ca34b24c8c98db7ad118ba2f8beb2d2723a46964652057446bba04748db7ad0eeb24607f422bab70e9178ce6819818d472917b3))))
(br 96
(k 8 14 0xefad532c809d5acddc910555602a63bd8c295680c08b815016ec0b94f480824b9cc82f56059719a6a39ec9c82959814ff40a964a407495711ad0d5fa4b20a020b8540b6c82cb82f47d4b29efb216764d4e504399dc4cd99d00a02a602a742a53bd004723a33407990aaae5c1321e141306604ee52022e017642eb31a7619473bd530281fe398c4177a9202853779de6dd83f10ff276f432b9bdcb81309486b4e405f27e2779abd1c80b2a0d79b760fe7341f5bd490b01435cdb75993)
(br 76
(br 114
(k 6 8 0x1344aa60a812a7c649075695f14cea668092dd82b8983824211eedc15a7bb0a157e5c6195c4c250904c42be0f6d2b656a284b2f255339)
(k 8 12 0x5f0994eac2a4d0af9a27baf8be2b2e01cbe02f6f345ad53ab3914d5a3905f150fd0247701994f704d2dc54054c7de3426978267b099774f78d0534f7cd4d0119b572e04c0ea483a7a4b53ab269c803b2e924b89d5e685b532acbd2ef63d874492f19a3b769a3f29e02e2a5e05415bb1f99b0545729f4a344c82a5ef605a64747e42695c4c2e1502fe31526a98fb8085f02476ac03ac21f6be0715972b01a9c9289869399d02539ab0e5354c9b085135f971575))
(br 66
(br 81
(k 7 13 0x2d57c1c92ba802acd74ff4534482a860205fab17c540a4bb20b3900a155f973b0143b5d14d0c09f1a2a4d3bd91344d1f7170393b3ad58140a472227675158a839891cdae4d7c7c44d5e95a3ee134d93f197134045f13f64e4ec029fea6c53397535014520a4550c028e80a0ec04729aa616028524f15d92cc1d052245356148aaf82aab171f9)
(k 6 10 0x2b54c5f5b876751d66c170fb85f293b3fdb30156b5f93590265f1245eac2b2e17e4c1a92ba803a7bec82a4d353b3914c53010284f532f9c8265f0bcb82e5f2dc145f93593d))
(k 8 11 0x4d25dec4beca64ed3c2eacba9323a8e672be2cdbc983d8965c72072ba5eb75993015bf011ca5cec4ccb8e5d449a48b2933902a4a939703a0239026172e4992616b27a2c8acad1cc98a6158aa18154fd91341ca6a980526a78e85978fc97b81326ba8bf2605cac056f6664e5c153aa4d642fbaa4c02a795a7b9397016ea26a7dd80993593d1b3560e829b22a4d093561536414174d1f90149a268594902dd97c55d4152b0b25302bce21bb005972fd2edc87f8b2124dc9aa6162481489395f932f35)))))
(br 171
(br 96
(k 8 11 0x25dec9d1f10cb31a41864b39d6527413a18b8760f8bf0bb8099d85c9c463d85c8d59a14ec041c8519c9c0ee150c054c07d057a0024e338fbfacc8a0c1914c044180a19d8b24b80505ec14414a99c9307c044f06254bb679b052671f599d02a9202dd82a4e0420a85152154c04e52080a85bd0aa899a5ea09de9e20b6c9df2ab276004ec2359e6c4fb011f052766689b538dad271781)
(k 7 12 0x1193a631182b026231967028d9b1044620c08ee530d605d5642fc89c603a4885318115041ed43175119c4675970ce48e09fd8cea0260e533b05f60e30a99baee2e860cea6328bd680e77024e002a65f09c3e2f564182824d7ca663de2990602a9a180843532f85c9cbc29bfa765c5f2985d44051dca64182ba841633aa4e74272989591057f593d))
(br 101
(br 186
(k 8 11 0x156be3a023b32214cc41314ef402a78eec99a14a0afb88b25f052220583633905599af8e8024503a625f75537f0227500a4d3b015308914c8809d57c2fd980275055905f11ab0beb3667682f3300845ac42127653c147464050092589130a40b0611dca5f1209d84d31251348f7aa622405e160ae8629ff609280a5eb94bca28e3a04765cd304a65f56b3039b2e6a38e67709511743)
(k 7 10 0x2e13c147455918054dfc07cfe4d530100a17c1504ec13d64de0a06a17caa23e3a322984d3b05ca60376065040ade108214717032a68210424170e8595a4d450c0cbd81054d3411ab0be820a323a8375))
(k 8 11 0x448c5305414040769e0a3ac6c70942e7b1ee4c993bc030a76408049c768980477351ec51124271a2f323e0e0caa2ce0480bca6ac5d958c55855ac0429a68495193002d603945245604008a82501530043fe6b5904202597b12e4f3b0bf477ef2093c7c353bd749c7414641f71248d053b00a323b83e0ff692c08170e84a7fa3e09c9ed8109fe82e8a88130a9282d9bdc15ee4c7b468fb815291ed1a0a7602204fc452610284d02a9854264a26a3449559021967cd1710582e10c29b9a1df349e41051d2743)))))))
(br 100
(br 122
(br 151
(br 104
(k 6 8 0xb1b9058820b091047d4f15c2c20a5848984b10b2801b1005bf06812f00c19110de4bb904f7c342f814115)
(br 99
(k 7 12 0x20c0fb49738968d170c7d54b2100692699628ed60be342f478858b86b331ac032f9d31cae6ca429a10c843571c3982d1d0c8413d0f4d2f2412a19d65b0a608025a239cc88c606263f85d85e491f52fd4111ef4cc2f419e52fd476b0168e420666e8247550cc7f6509425633f8dd042487cc956217baf41e232f3c183e64941474f05)
(k 8 12 0x19460b2a58a8962600594d600906254b7b0535417d97fbaefc0a87e9cc1304c3f45300472cae6960288ed3130bc921031208f885a8ec21047c431990585bc1476502782df52c4f4e5407dcc8ca2a092829e0a11c12a9ab8982557238285a9a16661680c43ed721a167a0c42d4d323780c0d4b1508e410b02c0be733071952668404bf194f02d72238cb582bf83737988372d40b58812f102012fb9210862d6f00d35c3398640c0300b1e045447245fcbf3331d549e0cd0c320443572197f6b05b1)))
(br 158
(br 146
(br 84
(k 6 10 0x5a1e6e52cf0574057307137d8d3dcbba218b053c191069eee26d1c574c67a96029da6e84d3dc1d720158c0ed248844355cbd608c1ede547)
(k 8 14 0x7d41e69e5b8965a5f411045b2c9825e83ced53dffc0a95e445a8ed041c1337d2d8d3dd7ccbf07981e6654f07fecc03cd829e52c60285f4129036cd5c168082fb509ba22ae5b0704c1a55af8158d2c3f7b40ffa08224f15035870741b69be0f90821245ad63c700e1e601c6303db87987e8c64518c678faa2da8c7823181c3cd3c3b01c3cd65a40f300a290b6cc3cc3f4b2415d0b6322fe055620d2c8339c682919ca5e80b1ae6870074fd3b412cd997ae50769f68217dc5ef1a411badff7ae5830947))
(br 126
(k 7 10 0x1204817995b41d2f753c258ca4bab098380be55e89a421cc9637414f093b01641090be462081772962584d584e841acca220052c1c1bba058161a05838981e2bd00b076d8fc803ed3b410929)
(br 161
(k 8 12 0x24096d41e6c1ab4f0b6e21891c0427b83824096acc407415f11f0438a7bb4a79d804a3929670e0ec8c252701c126a474f08eb60392a1c130b31a121c874f1725e1fa0788bdc13cc3ec1cc4910d0b07e476110482f3ff048383504a427daf99a44f3507fca10729845046950868d2349d938535c9a53c27ba08820d4f30b3d0dfa2f30de683ab5626c22822f30126babb629835842706d0978098394c13694f04d533b0b3145)
(k 7 9 0xa47e43c429410b4d21a88ad23ea64e08414b149da784b0b022fe079965a4045fd2c2e84208981fa226912ce5110b45052d2149143f46520d2d92045fe843fdab95142cf48101cad7fa1470d))))
(br 102
(br 146
(k 8 13 0x5c0ab32d433630705caf45f3b65caf6fd7d47e40897b87c67f6802d2f6174bdc7e45c9056e3e25cadda57fc7d42343809c1d888ccc2303e20f9113880a7a87980e0100502230441efd4230441f6ed4b40077407a8382a5868da9a2761ea120ae76c201c3d6d48f214b60896c1c3d53d6cc64490452c259b81bb091b99364117df87607ab085e6627122110f56dda84828b54b07b410fbb105d410f509130136e4f0155c34987736afe225ae44b0504a7a9020987b303)
(k 7 11 0x422dc842427a58a8730891e4e9e0a12c4b1f9043664b1f12075cff410b5c27024e2cc5c8d24a78263fe268c145b70753c10a5acd5c9c0c6b0b8263fe2548b3a2b81825d98b80f3b36b7f110068a17270dc30920a3f8057f950d081b38f01909667d082960685835bfabc6828b82d6b1adfd7e1af74262f5cad60a16b13347))
(br 95
(k 8 12 0x1e61fa10c7c4623f8ba08a87331991349626df95c2c7f06202b5bfca88d0dd05fc5c468c91a02a0bf9ac20df82d6262298e50b0500a8213ce668e00a162919015fcb9078852824e0050d3a30c9e6220143cc6bb5951b594114880bf869e8094cbf85a6b0b4c4662103cc825287a611d3ec3fe409680aed8088e1511c4115d15fc083817efe682120a238912da7a92c812941151955)
(br 88
(br 186
(br 66
(k 7 11 0x2041a030b5540d169e85a8e13dc7c59e219a8fa80a0ab2af41281827ac78b2a38f53c23918b8a47e40f4741b7a0ca8e6602f384f3474f0b8534b1188e090509aac7888605c163dc1541464863084426258a819a8fada8264b10c9fa8e0caa88d2f9a78197e293d3b)
(k 7 11 0x257c6f4558d1729ba60240a6b17dc058f15500a122e0490c680a8d04c0555f384f5653ebfda58e78309125cf637a8e0498204f8dcc0284b2bf88ca739941465131f504709c109e68f1e36e2dc0a158f10fadc826033055405398260583478d1a64a1710612b147bd4f))
(br 179
(k 7 11 0xb02d544b26e983215575065a074717e46b58320765331fcf4329e8ca6b25d5e9832135511065e7d32b0651ac15fc5a6614c1afe7a16e985aaa0fb8d22ab08becb43accf5c9420898544653349d81b889e0342cf43b1831f2a1283f2761f706b04eb2d334743)
(k 7 11 0xa53c31bf8bd1f907a9050c2c318c8b42981cec0b2d08f050d1c291e8264b1e8f88260a4d6fe7a1610821f5a5795ac7f1b8870607bd470d046088396820c2f5070f5090519550167a12d8c2d0391d5e9811d2c7a1b3a0220a0e2a919688f637f409867311c4703ed3c7304a0e7845610488829862a1cc7e45f6179cc3b8222aff82f452f30837e1ff12dcc1ff2f63ab039b)))
(br 81
(br 179
(k 8 11 0x6382a84c0813a5aa838d3085541d33dd043a63b47d4cd348cb405e344b310d37c538f14222255435a621a198ec9cf4088f49108b58682e2ffca96e9bf8c1951d83402d4c42d64682d94cc4aa59221141b5e98533306616d602a7884655c949ea18292701f6533d3110c124203e21f69e1421f69e4e0a138078f192cc47f40914c882fba598a9d580c53ead2c52b109e07893e1ce603a0938310f103f20f92d60a784a3b4143bf1503)
(br 186
(k 7 12 0xa22465a1143445230527a02a7b1bf84fd30431a328153d1c0ac3f48e6225a7822527a8610774650428e9a05bf23f6c430dfc107552b4771e9f020842429ab02aa1185436a1e223c6829b0a86d476821fcc24422e585c665abbf5bf05418a5d5ab814878906acf429c0a3c497328403d8c0a3c542923c53454bab4f03)
(k 7 11 0x1d1e3f9e8fe0a2f8247f3d02b1809d3029191e55810b9733d02e1f67290848c308b3a2d8f4b1502c0fb4f02c1282408ffc177f311584121e205dcc0f127905173c22b082444146538dfc0c6b41c02b18bcd152c7193cc3ec8a5211a1f62e2909ab03)))
(br 186
(k 8 12 0x1a43b0fb20a786eab8700c018f885c2b81da88681019da084620c2fbb020ed040d3f0c7315c7f20652c3ef741f43ec3d4e612873b400d3dc7c47d42f9f6819038a833ba2f6a01825eef68c9da083e201b49068f700cbfed44f77685ad3829eaa10e0c0197fa0c0197f83806075f300c03074fd00c345b6a02a04b35e8041c0721a9803093faf98fe0318c0203074fd3b073095506487b64090f440181c838f155bf00e912ff3989ee43834fc147)
(br 179
(k 7 11 0x1f71dcc87d258aa0956328ac382c0b8ed3ec2d311832a0becbfd82768601ca62db5608058f299d8197e32c382c07833300e5fa258fa886ae03897077e1a8e4382c070540d946e84a38b301c0613ce87105662abf60ab74dd0a8396a0fa79dbb65a02c156ead87c8c88807da58070f56018985bbae210e2e821a6d53c07470073b570b3155)
(k 7 9 0x25a084b0fb991561f6454f2ac2c2cc3eeae1c376075c1705815411f1030070e731662e820b0dc31fc05f5e063cd5024dcc15d05c1c0c070d47011070220aab232d37604059cc140be6961f69e2cc3ee1eac23d3c3ecb38700f6a8273150355)))))))))
(br 90
(br 111
(br 152
(k 8 12 0x2446061916819b100a761f9430ab4943169185ab3be2cc6430a46c49109298ee48b091818461d88d3bc16300c3b191848ccd0c9c2fc492a613b49c8c852140b068609d7c853b1915a3d8fc8ecb4133d84e47825303010c171182e22b5dd148c16f6bd818be568d4ec665c45184c1712b4041c48c01534f73b031a860c885371890e2a606129702f3ed91318eb649dade6a6c171232739)
(br 117
(k 7 11 0x380c8f00828295a4f60692004e60601806c2011905b100f7e2f9784c23c0d159407162321fef7c1d8c349381a485e004bc17b84f7a037e0e44d267d401a3c037e2f09d278c066f6fc0cd28f672923d832be5e820a523282705bf11e060b40e6c19018d02798182df97a3e64959071b697a994261387cc041c16cd882f6690339b3)
(br 173
(k 7 11 0x2272368387a148241414b8207bd0f549830e6093da3c0cb31242464049cc18d7395287365979d5f2cc830517c121387a9cd256400a950c04a9415ba7258ce8b104a48b37b7d030e61ea3881ea0fb58b6a4966997d0713)
(br 103
(k 6 7 0x283d5f1014123980b1a477aa601ef413809681253488193a0b4060bc6d6b201c04b13d002720a13a5456489225a02465f87ae66b21f8c4f31ad7e090fb2f5035f)
(k 8 11 0x17d6201c07d739b32cc04072184e72261653b662191272008e50a0e2623c8c5513968c70391a98922b0099484b323c8c6b01590640e089c80a44d689c042d4e91af922295ee253a8f1647207a8083898fb983ed9a799676e8d07366ca048cb1e235995bec092d130e44a048127237dcbbd92e049c80e0193d4e634b524530ecb44609d88392d09892654690d9827a89a48421f310d3ea4f5492f509bd47)))))
(br 113
(br 146
(br 186
(k 7 14 0x63bdd701232220b8b55a0665bb483038b85ad25ee0c32206190bd4220e6a0197c2e0553dd9e5a0c79f963abfe418c62f9642e2232064c3225905b1930c8d6804536a12da0d683a445c0c112ff96da822588252ebe018b8221f2d0d4779411056b4be17044b4ad1dc1)
(br 175
(k 6 8 0xe96803b51241e6df122062db50f5590b12dbd818b6948320d7cb20896c3e5a1839fda477b39)
(k 8 12 0x2d652946a8398ce44c2dd6dec03ad968192e3a00c5c5a18c06f62d3900c3b2e18dec5b4a03a3207975882424879a545a35c1ed5056424b183aca124251e5883a3b7da7d84bc78060e2e038b23222832d6c5e5e3c0dec970490f397450c8e81081cb82c8f97a80c1cb73c0260d8c5a1aec41225dec575925c75141304b181956834b82d2f81a0ce409a5c7004a0daaca942ca29c85939074e6bf2e3209aac0a75b6a822fa1164ed37ea08a75632830711)))
(br 96
(k 8 12 0x41b28e6b1082ca07ab98480196c6a5898430ca3d942d8d0a5010cb29283f40f98f6ca130625a35cc8401cb8025fc5cc827672025ec09a0d2c83092da503ea3e390bdc29c789285c1987a94c75fc42180cb6349d2420f1cff4a082838d01026e6413903a072e760091a973303b977309ee76820620c2694b41cf940ed7de087259a7b9da789061dcfac680e01da963820ef2c0ed8dda78806c11dd06771a5fe0765c3b393527bd)
(br 101
(k 7 10 0x7f0cdd8fe19970847f531fcb404018f0fe5e29884040e858b4e438d246b05876e62e3ea0dcb5065c0c534180b7f2da514c5a1705e1f30e5cc04cb6b8e40d7c732cd5c537f20d8ef41f1ca5c49b107cc9273b31d27)
(k 8 12 0x1f887c455819491ff6dcc4486105673cec1d164fc4251154c2e228eeb8a19b05c932e017b1f9122be479bf422915903d5ca920b28a96a6234dc8f00df962e62a4e17e4a2a2496835888fa80263275f06a277f59006430f8863510c845319272508610928c943831f97b084b5943f89632b225422711f1024d57c0e795da0f8e4d57c397683e6ab21a8a63243252720cc7219298e437b1f907f9510a023e7b0550c7c47b1f92d41a5))))
(br 119
(k 8 13 0xa419971a45a7202b024e0f9892b70fb4d8158127591fcc72e2745b2e7a2049c15108085b2e8f1e0b55a290848c9c29010f62d56db85b0a239702bc6399181f309b7590b21d28497040a838ed2723e09a4ec0081341ad472d390305a29132fc2965152440af18ca3c47f59685a0bd4461fb5170702a5a1d0a45c040445a0616838acdc681d1901cb80181c4c07157b020ada580e032db98982f5008390e0103152d3912427aa5879891032dc924b07054965b6a0a9022db712407b57fdc35955)
(br 117
(k 8 14 0x8aca08a07869201c395281a4df80c4612f5f03e31cd862630c0f5270352a4d883f20b8324a4e4082f814120596940041d82f68102e7b03491145f411332aa94865010e43df19371a6215b560e01c5b36a10c8ab071680bd87b1f91384e762d8f04e8a30b983f887d6b41c390fc585178d4cbc0c032a6061cc0a28321cc0b1a3c32948090a03eab7ad0f93c68ad27009784e018bed5642d2b44416f2939c83aa8e6c1349c673188e682be1cc04b48f811029939b19363d8a724051eca53a54b)
(br 158
(k 7 11 0x262d12d4cbe0984b0f312ced7f4c12a99823a01c4c45125fc2f4b114754c234c5a6ffa245cd3dced1d5f3b0017f0029ee76e61da76e20a69ee76023a5a0618e0ca63192c2660a9bd8735318e0d7c1cc0dc404dcc134b11070dabe13012d55)
(br 144
(k 6 9 0x64190113abe530ccb48cf40dd7c04010703e0232aa12cc21f60c4755abe07a898e1131ec4e555fb705a962a83a62be460397c1d2d02e7b690757c5a6205ac1711d554903)
(k 8 13 0x5a4611a3b4c2d5500fff383ef0c1ff6523018f40305a46ab1a0aabec600fb27aa9a5db8a40cbe6c3d09adc920b948035309222158f9688e3d1d2301c7a162327f5f630a7c649148197846470b42dc1550925a025855a231d0a45c1783ece692a6071a4e07a1f7c606554a43d0bd2c0ea340c2d01aecf48d4c3592c3d5a63d03ec230312d234b558d053e35ba58a4bd7cb10c51a96291301)))))))
(br 98
(br 111
(br 101
(k 7 9 0x631371e1b2e1cd7c5f8514524641ed7ec42129aec1094c04bc8c0eae524370eaf8f61b2e062ec4cc11d05e1617df8dc5108c9c754d0c72aa8012327268a23297cbdcc2882d245173092820f32f372d)
(br 79
(k 6 11 0x13a5302f5e83ec5cbec6ca429342ff383ecddad6614c42e60bc3ec8f009094d345f370d42d21938e918be641105ff40b2f8905340fb3749)
(br 57
(k 8 12 0x1ec349703a0607bb1f90976b851673a031686803b18ee0eb081cba48531ae740e9a1681dcc8f9408c047b970302e06ee1ec0c342fb98dc1ee5c0c541c24c2803684022b2e06232d0f300c1a0798012d0cf082b96aa5c8bf961258c4777a78225c29016b12e0e260ed985a16a684e0049cb4748f6c9725c4c39a8a5eccbb1cecc53106378506968372fb070cb58089d0cb2962510641d258c1a8e85e6b24a682d8f73232fd)
(k 7 10 0x3592e921a47b294c00b294d0cb3429bc6349191241724c288c9765868020f30370417b51f053014301b2f3a3f20e046823e211e9846118b8019b970d2d013070105f731317ca6d70a084640ede2141c86920e64213a9a18e609d24dcb48c09827231d29a196610b792464012cc3473b5c2906076f1bd4a51491cc4937232d7f5db))))
(br 117
(br 146
(k 6 12 0x4b804320bec043d81cb8381a4bc2804b4124df620090b02a2b32d2145137c0838926f192952e07b610a964bd9882de33a208366320ca2e7b290357)
(k 8 12 0x1024e344ae9b8d5d93a0be895dbc22ce9fe5c34149781f707e72c5e62022085a620d970522f010f62f37886cbed83d838365c13c683a06bdcb9880345e5f8c525eae06408b47f0d0510d651052400dec345bce660d14b650d1a286de42208340fb0b5041a9601806821c6cac3870b40fbab81a086cb80deb6825a026351172c420883c6730d4b096b101a4806b10d0fb10c06ae6220504634080681216529a5))
(br 119
(k 6 9 0xae43c68bebf2bcb811818be2d0b86cb9bf0c132595c03378eaa81a01a0606ce8fc8062db5079cb80d0b513d)
(k 8 14 0xdc4781d5512e600223732d2101afe378c90a23dcc8c32a597e729e81f2d9187db980968b82d0b1306241b5107943d990a34a01afe430040c7e406bf81a076a7a1614a16511310c4311bb8861a2d2105e16a887d8a2ca0336aa3c22fa69a21e344cafcae932e0a64e46bb08c1ff1343ae325afcae92072f86018740108f6c208dc8f00b991df96aa807fc8cb4dd39afdd8e61351d317e2fcbee82d2f8fea72f0e092d608d94937b76298b42d0d9704c4b53510b3dab))))
(br 146
(br 102
(br 111
(k 8 11 0xbe6cc65a38ddac07214649ea0180e1911cb18c0ec2968c63203614903a07a87cc04b449030045303006e22f8096906013683da80e025240f2c35888d6020b4a6d6069eb6e014642e9d8740c8d2491ad6079924038283ae37a0b43cc03009dc6df82d970042d030f3b74f500e721d804647b1d81e5afc8b64500189730e8d649852d0146485388de02028c8320f6a08dc40e0ee140a82888043a339608dc4005ac7313892451e01232d1666bbd008fa6b249cc4c1c49074a12d888283a016f194f5db)
(br 119
(br 49
(k 7 10 0x70c80e8f01c3803571ff0640616c7a5810df9acbd20a4ed8b76b050b721bf2b85f9bc92827617c9243cf6f851c2fd6cb40056c64010707fc05170481afc80707fcd632b60ff8240d5c0441c070e0c80c7fc1d0884c3fe496bdb0f5)
(k 7 11 0x23d24d61af86fd1c390345a1ea068b70c70a380d270e73f2dbcc0be47fcd61ea408b70d843b5ec2d569a57ff2c7d403d4928fc203d4645ac2057c30902c6800b587a91a49c3e1cb3b2443b191681ed5ff4c30761ea5f92c937e6320096840a481464492d6106f0f50b032de47bf0ae92b71ff0bfb72115c03b71f31225a1947a4e1e5800c4969c20903879f5))
(br 113
(k 8 13 0x12c8237dc40341bf17e47a04dccc414f50f312f1e258c91a0c81c061ea4789632837e7601d3ec0303e7896a206bcb4b5b0f875c400cdc3a665e0747132d6d2c64478f8ecb5047d40701e63a325f86bb1495d8ba1206012e6be03b7b7e17bb9dd96240dfbea083581d88e6a28fb604f1f0207a93d41f918cef2ce41d23d2c5125a38c6952fcd62220ca6115b4b0bf6a0f31d0f519d100e09b89c830b99187b1c4eca5110f5090301d03d444c2e6a22d4033b0f5091957)
(k 6 8 0x41307002de322481813409682661a481d8826a200544009c8885a070b41e60c81ed446dc1923c0c01b79839457e408a04640727682b6b507d14b))))
(br 78
(br 117
(k 8 11 0x5249780202e38f6074a004b4077b6f1bc81110c67223c8605942f9c8997e1ca7a8187d40f184cca6f01290cb0e10e073600e6c030387a8762d8f278d01c32de004065a1d806012d0f50640e2fd87fc0dece6cc00846c4012d00a5ea111aba2db131bc041c0e844141061402a6de32088b4017b38c0b7e1ce2600b29c9676e3982ed81cb800826238e0096d286f01070411ffb3057017b29b78c8be3987fcde10e760ecbb617c93ccb11317c3bc60754dbc4565d18151)
(br 113
(k 7 12 0x5a17650987a01b28035f044b6dc00e4506be1700c225a1eaba398641edec184c03176317a7b2f60c5153012513b3d8992e5117db0e441de99484a625c645c27a2086cc0cdea89ea383d85b651151018bab86dcb8186e8493a5c0b51191d)
(br 111
(k 8 11 0x1ca715f392143d1116672850bd43fa0fcbb77c8c04b46509afc193d6304ca2b30e47101235f9666f0726f07130b48f6c6f1becd622f4ca42a27ae6298842658944119ca7aa48099c9d9ec0e5944c925b3e6bf2cc4910a89ea3846034194c11a98b36d217b0320731eb832149c8898eb1048a40406be5988cb31e888615d0301f21f4f517d84b387012db70ba2e80c48026f598de3da4a88c86101031d)
(k 7 12 0x324739bd837b98096800b78c8b80b472246f0773130124651c5c01408647544148088f1ff01d1e16a29700e03730f51c104bccde6f6ae72276608a72f601cae72039180d4c07bba2f6339830ae02008c89229031700c4600e26011180c3ed7e3d7304c233d472dab))))
(k 7 11 0x17c0f32097824a58be47399196dd8232d419c88508c4407012d124263d630122602246062e0260e03090034a098380ec4490043cc015d232d73006be01a49b8d823f2bd80e2601f69602378c8b8913b63c3b6d230f4440b378850f87da583d731cae69642023242c0bbd3243cc7341132d51)))
(br 126
(br 162
(br 110
(k 7 13 0x8c8492170f404d0dbc1301d28de21010162621391f95f50de020300c1f568091839850e48d2a0c8241c9187e76ca51c97e8727a22024e46784d281a48392f50e4441c8481872021bcd7b6358185e392f503e25f23101232112c6b092941f9012841f989390b131f500c031084c031084f840301c4d04e4047da823e08c3eeb46b1042c189043ed2c4c188bdbfe12321013b)
(k 7 14 0x12c8e1a2548c7eec1cd2d777a03cd7c7c041ed08271272106465ea11888131f1c808720fb1e87e200c244672ba1bc7a221c8982337ed8f404022011f5235f08d2426825892a01230f31f732952a3d008094903371b036f2bd91e0f31f5e918db559cd24960b885bc7a225e9bc2b43eef52c6f023bd734b210112c0fb8521402392100bdb850711c7b4b891351))
(k 6 10 0x8d35061c809393b12898233f1068b808cf53a36be0f6874a44a883983c49c898517f144020e2e04d07172f84c045f2686d0741839838489812be3672064010717513b41))
(br 110
(br 162
(br 202
(k 7 10 0x11823bf0108c861bc46be2027a2244f719010443a0123027be4281475024a8536f02a7b80a38863f80802467a6609cbd52a0280d82d3dcc614063c0478da7ba09f8cb820a18288c044317c4fc4308048cf49c08ee21880c68e201414f73903)
(br 226
(br 34
(k 7 12 0x3072261ca5c0c611c808d840cd86a3d4a19a9436020366c0da5054420219236d272077e569861b0d0720644d282481e19bc490b1b412140200dba387262bf2044342e998021a8e01c8c6c1322406941ca5f0c6207b6238089841bbe8500474cd1225c345c2c0125c026e00ae8130b391b3d)
(k 8 11 0x5c9e85c6f08c1a5e0d9c988160f1658d7725cb2efc7187eb2d727bc21e944e1058177f4b7a04b81db97868362f2f75f10e71e87e97c82606eb6f40d170b06c2f0fd6597a8e03406199ea985988120b0012324adc0cbc7a218026e25c0cad01071b5f123c060bd4d7a378bcc4cc058985d0903890070e0e80cbc06d6858b8090261d24872f90741d2301804bc0e9180c037e218e4a51c8185e13010b1b411f5))
(br 46
(br 238
(k 8 12 0x4e118c2063e2364782101a505e12060ca140210818a81ca48191e01231b01a37ed036cb0598b481b5a0848e118d8081b5f10549282063e37fb7e118048e4a8063c81256141f101a511c3e2062847c48d690b1a54b818dfa025f61abf2108414701a5f616a6086fc0309c065c49b123c0246367a10cbd50a0f888a5402cc53dc43c682e8220988f880826eb47c4044d82a16563c0f8bd90c408bd4150b2a66058625ea11296544382e948747010d2fd)
(k 7 11 0xf897c81a5e834bf42c2382d4c2a194236f9f517ced8167a214734a4a92b0a662542c34bf4c44391c33d5a7a6e161a06837db1e8f837a54b964fc47c57d409058f41707e216270f8a99792e004876e4e36be21382752a9d6a542f1865f2bf05de81f153313329407124390e5e0b17074ad17e808460300978012307c40cdc678183e2ad01071b41))
(k 7 10 0x4063e21c868d82140694011b9740c7c400819751c110e40c021b7e3d806084937e0fba531004065d470725ea1c8180400e6c026e390fb00edc357e425d047c4972ea38014bf58166e390d3d))))
(br 74
(br 202
(k 7 11 0x46812700a1ea6b10209193f81c86a612421ab82f0c7a3882148e4c4028a805271c86202a77e0a78682058e4c43902a3ed824828b8c307028a88e3906b054708cc4040fb2c82e824ea6ae0625d7c4823127401348380e3781402326600c797e8534300401051902a428980838e1210b82743530e91ed8c609c64149d10c07275323194920504661271c84605015303bf1b)
(k 8 11 0x52861f19025f1e06838b86da3ac81a2fca01d1c06838bda83123a994a0ff2756418bf80c5c340e9880a0c90c1d03534712a0359004062e1b6a30d64031709917868b9883a0c80c030d170fea63f82aca3f28fb81886c54a75a1d05e320306c060e2e17e062ebfe2388eb21d01c03572ff8bf282ff038a932475356819470d80d64118d83662451d0042ff0700e3fa1100e3fa11570317b527))
(br 66
(br 202
(k 7 11 0x5909d24bc0c05164246c5312403a9b78530b050430b533d330590a9ec14a6323180a6f01071b016094902f172c8287a80af62c8e54c0d3f4052480721a9b780524a892f871e4b9645e04c2c522984abafc0c029bc172c91ed82f65bf1b04c03171bca206d3d46f310b533de1)
(k 7 12 0x22360161fe04bd8d8987b290143937838d8a80352c25a189d2c485e36a625962095f8dac82f25868232586a063c02c792a3ad2a6a0befc7bbfda1afe0d838b8a60dac8bf1b188e84b5f818b81a838375a25152f54c1b5917e365fde8c47414e180620444020307bf01c065e2e3ea009db1b5906c1ef6a288e623a0f4030d4b17e527))
(k 7 12 0x5cbc0dc31e8b1bb17c84772360b964bdc3d04212e7b71945f2328be76c7a9fa026f659b70d0263290bd9642e3de1470549923a98470061ea8fe1150c409e1533b072031b14d1c94c30d8968eb211cc4188ed1d3f572010dbced3c4bfc6a3f90c7dd1f847408cfc4030d311727))))
(br 111
(br 162
(k 7 13 0xf507d93d636cc429b91dac2f95e88f1a23c8c068292034837a06d04aff9c20fb0f3027067e46de57b1f1009116f2c44c0db31c45e68f025840cfc6dc238181f0f30d082064a00c3a82470bd59e1f0d335f9034244256207116f0e61d095889806b5a7ad98058f99f44c048f8bdcdd44a383461276b03222276f0123c270101b2a01370d602954716a01331d23db)
(k 8 14 0x5fb30e424192cce76c5f5b80e0e8de6b01192fd1840e1acde0233b63e0c80c07124dc5fadb126fce400464038fc88e7673b64e014642f907166320041e2449512fd167122304a720e0e6be2f905249bc676c7d0419eb8035302a3834491183cc00a14640e1f641238340d01c1a1e60647c41b82b52fd03a33b63e114e4063180c7c40300d3d467ae5fa39d8460e84966230740efc014046411b082ff3bcb39db278d))
(k 7 11 0x49108169409e352e920977a4e8a09d2c840b8f8b40bc093812e2504ec412d138180bbfc48258bbf82208bfc48f81cc6a28ff12172702857e72d2cff125a1b678605a96421691a0980e24876b06b030ee3e348786cc13c5af6d6e2f7856e4e00c93abb452c5d045a0de01b9ab8b803732102de5b7688033b576b8d0547))))))))
(br 122
(br 132
(br 113
(br 126
(k 7 9 0xca4b1b873017d200b981908e93981873772d47230d60663b56fe616394194f30b471bbf85c859cdfc0edc8e1772343ed7dc0fb4f07d411b973030744884594bd4d618c224e31ef8dea11010f51909)
(k 7 11 0x966697dc3ea27bf2f5ca1f50900c0ffa0df88637c7e5fc2accdfc218fcaba08582f77f07d45ee0e9381849e8657739a0c213983fe737f8d1ce735747a5808d95ceee66195dc0caeb981848ae0cc79ce20b78558ebf90c0e5e2038921ff32d788bf34cc2d1c23c617303230e22f5a89e4e0603d5223a0cc3d58c642412ed564066ad2c650b4702f52708998ba1f65090755))
(k 7 11 0x74a0400e050694a4082272f030ae4b035529007d34b0bc1d17b292c0c24e1385fc161785ac1bd2080660ae63f852c2dee53c57e1290b99b03093dab16e41a53040115dbff851c1de9287cd47070b4138183a58385050c4103a50ae06aa520061eaaa07cc0cf4216950c0e03470913))
(br 84
(br 107
(k 7 12 0x9e570ae6a730536e4b4112c06a1ab98d2807d978988072f1294bdc2f14101cd6dc31298a541068068f310fb4bc301ca0d3cd410f293cbdc169991506dc9a03cc348207d94cc52cf403ab857657303957410bc41e67a35a3c0753314b5509237f97883829abafb8bc50c33298f45303ab988818f01c5752b7d0ccdac5eb857dc23f850cbc400c780f34841e968ae06075547)
(br 113
(k 8 11 0x4fd31ac2f105d3bbd07987aaaac84fa50bd0f54fd30e695630c10f5cd39ae8323aaa12259cc840d03cc0fb3fda69565e2661bfd94124d0242f765b74f108cd07983a82fe607ac7a99a0f35ea7a83bcad60e2121ea0cdbaa9e8650ffe683fe5e215d041ffbd11e5e3ca1ca3fe5e20cba5bccf9c7f366a3d420bf997b1ebd26682f1332b866f53d40bc59a663a2bc4bc6f795ac5eba4d65e2049af348f01b9908ef2d0180e322b8b4332a05a3ed7e51d8030f901cbfdbe39c15d5547)
(k 8 15 0x20447031ca3161a9a58d301c8ea5536f0721a0cfac725a148d69ea0e734c4334c684310646a43bd331be1a531e23f2188061977298c331de86da8cd191877a31e119a62a6767a9a02407da5948186b3982d954b2b04e98ca4b0323b19b2b5a381a016919fcbc47f2f9f511f94cef49d0ccb42f5308afe1ad635c6b6e9e064018c8fc97b81282079897be450d2919abd4d03ed2c2b906661a018765ee83537f3313dab)))
(br 180
(br 146
(k 7 12 0x3267624c474f113070649877f0409ab83f2c18311710945701e6e1291f91120c2573c163391576e04c73219304d6e1229db0210988c98a55c00908179cd70447e4760466c0382c60c29eeb11bdfb444764e0600c247783828c10958898c103932d)
(k 8 14 0xa4819b1026bde18d02764e17b8122ca2deb9c194bde4c8403e2275f1c15f72b9ae8a17b89c84a4082bee8a1036a8252c604af442292f724f9cb12cb9c422927c30300499a78de884d6290125ee2114f082d04b58a504f410e3c3984c2435f95823b2f79303212042d1d027cdb120a1832048190c8406416c4032196e278e6828231f320cbeac26f401c5a475670a680921bb96e82b105e7334738412238824f109050dc12066c4179c238285a190924d7dac0010ff730393210121fe5f29d3))
(br 164
(br 96
(k 8 11 0x5885fb0625c1a501a5fa3957ccb1e13505301031ac1f9608940694b14092606570dc9210530103478c116c069409c08163dac49e6809734199b629e200b4a17b84c199b62be69e76609839a5314d831e14cec0fbf280b1abe62c417345a23d3df06965460f38b75e8499a60dbc987a13028420147e77e4dddbfc10c6c380dedf9c14cd9341010e6a680e26ca3a53427c20904c19e72dc410ff6b05b133)
(k 8 13 0x6b5ba083ba5039a7904ee94b12c4c416c2875be82663f2305925207cb52217eef99868760ec8453c20573db5c90236a6639874ed3c9d7cc1f51ad6e82026298f0bf4370c0253c14261022a825200a6b3710d886e02a7812530614a0c9d2814c18ae5b82d8a79eaf98f8800828a4415b8480a0f9adc24524e9e064ec60a7816a7989d682663f20a43d4a63e2048a400c97a99c7fdbda811044bd4cc7e40713df04ed3c9c0c0494865291947309130125ee06e7612820a9e2082919aca425ee41b70dc6b299083ea2d133193a525))
(br 92
(k 8 13 0x949d2b5a080499ac84326aa0487a10e9803b118c2496aa0a1ac63622a06504a47f3943ea960a504634a1488421310307d40941d315d564d7cc1e8a784b22c4966e02848761f529410591f50dc0949d286fa682d607d64c84d308213562f887d64d567ccb1049645215443ca3106b152b1485501a584a08752a80cd6de4d7cc7c4108a4bc043cabe727863d0432662384141f593d369012825903282522dc84294118821310304b0941d300c0538804640963559325)
(br 76
(br 204
(k 7 11 0x4d0f43d4d230de3d4d19a4f509d3c40c4ec53c258983ea00cbdc3ea0f35729e120426f287d40f30ac266e2743ed2d7cc3418df4df4c409b80139a58eb02420bc4423187da79cc4e9408aae4d0aa78534f731302a576ff39c3ec573944b1f5537321037f9ccbcc7d5f437f9cc73e71f5530bc43fe2f39e68c371f3861c3630fb370393)
(k 7 10 0x388e9a05505c2474b01f9033844a47071319a4ae12041a0983a3a6d8837030f880739194fa06e3ea9faa61be6819280d3903eaa6cd03479303f9b87d8689e5a169629e01c983dab098a47f2ab4c1b86e5fb360727dabe60c8fe1a00e4df40c80e4d4c932d4795))
(br 68
(k 8 12 0x2409d88253c00d140f620380c25642a81c9af9839b10487ab104a4c5559b900b620c80c2455935f31f116412166c41d095f30aa4fb1074242a81c9e69280e210240e6600e9eb62094f39413d6c63c53d7cc0180e661201c9e6a38932107d4b2521b8a45ee1493a7839019d4840914a789e49908ea525f4a12c12066b108a40982453ae098244e819497b91e094226630494228a064e9f86108a40914812c6588a49c0f32f74f3d69)
(k 7 10 0x2a82b0d0b5550439c0cd42b0d03326aa0846f261584e9af9882d10238655126fe031265fa5abfe3ea2a82be70b40a096b4169f28559369e08f8802bfa58031ac6416c41901848650300f9c2d559347))))))))
(br 114
(br 92
(br 146
(k 7 12 0x59688b36ea607887d4b407a8e54c32768fac180fa96864bcc1084c7d60c1c60c7287d72cb44abf2963e01c32d14b5bb6891190c3344672e0c608cc8819e50190f50f1c1250f9247b58c076f83e2da09c898218c4c0c324aae00c45020087e22285071d4bcc1da081ded81c8f3902916307d46f986fc3d56ee70034a812f32d5d)
(br 126
(k 6 9 0x5c824af8e0e589d16e080487a87d9ccee342ba0d3b6a00c3d53a76820ccae0a4e466d4296b8ac16f69747f043c41f58c6c6bdd07c7218968ce4b83090034e9798ea018373211f5)
(br 111
(k 6 9 0x1a9798fa83ab384eddb40f1394d4e51adb8db3901a08653a9a872035ff02901099c9d4bcc7d5748318722063740b0660c88c832c3065836ebf9d63)
(br 151
(k 7 10 0xe53b5d0ecd42c8a2216561f2b0434671487cd1a731cc0e484fe4e66aca025ac5bacb3902019c8e61a4202572b2b1292f1f50a6261df389607f94245d136b07e46bae9d94a0875691d4d4168c672d2bfe0d2257ffd7e50970a293b31)
(k 7 12 0x33a14ec2918b185d9b77c089d29339fc4eb3b98d613cc7d4c454cb2081065fabe23e217e85fa3f2abe615e5f281f10c5a57c46a3ea961a224243586454a44205434ac1652794248e794d415e5a344be50d0425e23fc48fa8d62941c31d40fb2095882b11f118c29158ab48263990cb82139253103)))))
(br 162
(br 164
(k 8 10 0x86959a3916e36214241b278996e434a04c0521a5124735b898d8fa8f8809b084d3b850e44d851f1a50a70a09a3e30a0206620159897d87c3cfb4cf0ccbf42c1376c832fd210d8f88680d3987609b08942fd338500c0d65128cc84041b4485303730d63fe0292d4c3b0145e3921997e89c286b39668668f0ec049e0a2d8ee5e604facef92648473edc86948504dc417e8799123f21a1580401050051b2fd1333df47)
(br 180
(k 8 13 0x734a1c8180bf4047c21099c90aea05fa3e0204402427210a250aea5ef4a308bfe722ff9f88287acc34a9b3f1164db21392f7031f104d0210a24760bf4e42fd1f1f101198360729b1f13f12f718272309f88a7dfce068e00d240cc280477828e40c874c85039010ec3e30aa6309025e6b26fa4df813179e6826724080d276c7687e25e6761f9ef12c3ad28284229a5808422ffbac08ef3f1608b2211f903b755)
(br 188
(k 7 10 0x423ea1fe5fa0601988850280817e8280c7877c7a48012fd05002b60097ec281a381905018074c6087880b9e19a8f33b0f8c2833f063fbc151c4dc79b6023eaa0acbf424bf88211f52f71589a0030fb2fd0f32b310bf41e634b3c4d2fd1f50b7ff0d)
(k 8 11 0x1c8726201a38020dd24052103d307e4623337427122980ce5052dc4c6c4712c3ec2587c8fcbde1fc51edc84341fc5240a8e0280a10a5ad9b401019bdb813e512c261e63eaa00203370066e3a8e52c874c17ea58409f8e79b8262247d47e53434042b6067e2108eb4a3a8d8f881f90473c841b86e06d616c0c84bc2244db49acf1b0db70669b85409c2885340cfc46120cb70a24e9ba850b0ca66e06720852c83130b56d19c0826224bf52c9b0b86098d82a14f9c5e66e0bf7b42f35b21030d3169))))
(br 102
(br 84
(k 8 11 0x14a583ea0297b93a1ace1ccd642061d4818f15c0cbdc292682f7530bdc3ed2c370cb700575cd1d6dc055beb8fa85302b98033a8fa8393f1e5b72f71cacdef39449cdbf39469cdb70d1b01b2a24be96ea60196e360ff872a986b9b39cad60a01872033f118c02033b0067e21788533f1033b3504919332063c1a14cec0e57351c2f72e476fe223afa972259ccbdcb9b71f51ac52b70f30dc3eb70c76a1b9d87c0c9da3ca8251f90eb02033b5dcd55)
(br 68
(k 7 11 0x3a8f8b5c3f21d47c5ae41a50031c97b8fc8755f3608f880529af9eb8d81c87c7c57cc4080cfc7351c81079aa800cfc7346caa019d425814649103551f519a06238cc3794d46718c1a75290a629108881836b88475c393a97b81e61a35c0c9d751f51b69)
(k 8 12 0x522f0309a06360297fc76aa04f341fdccbdc151c210bdca4810279a391481e183ea19cb9292f2f720d2839b3828cf9a8e082260c829c8d77ff0fc8208bdcfc734ec0c6c292ff84a3f2409daaae817e8f8818560bf4aed434051d4063e20d1b014030d8857e5a8068f3b49076060d6bcd470cd028cda80a03d40ae60ca3e69daa8ea1f0a47e4291ac522f71f90a4751f500cbdc7c70c1301814031c8bdc7e42b0fa89a1ced97b8f88d8608ecbdc141c80cfc48f31804299f8819de6a381f0f31de22bfe018e47e4532f985303cd3b555dcb)))
(br 192
(br 164
(k 7 10 0x2159a409fe81305df0a60a020026602b54050107531820260ef8980306360298214884d60a2a60898666b8f880a76a606109944b09022013358c7e41414c08412910828a81f4ca1ea051f54fd35f044c4711d9c02c28d872238288e318521014eb853353a5)
(k 8 13 0x6752a81cc188ea63234d2c8e431e209ee326355c1042a504c6edc259375c0875e9429eb8ddb97bb4c392774c391021e6429dbad28420e55c57004d73fd1cb1af88987dd7151ca718fa96ebe3ae395303316900aea0983b2f70fc7354c0c75039c875cd000e681a981e140381a480c24fb03535ff75039c988ea3a8d809130724d1f5530303f21ff9b6e6a0a429031ad1c54393a872aaa600c7e4750d84214c3fd7fc0cd401a9806260190a383b0fc81aae686301eb9ae6307c40ce423fcdeee7530355c15d))
(br 202
(br 52
(k 6 9 0x1307491240313cd028ea6995464398980a2acd03085ef8120c163e54248020a064098206260534b033a148aae802b6c4c2a0220c6f7c0486e470583204210515a543)
(k 8 11 0x26d30855481018834ad30e626aaba0261ba9e683fa9e6cbca875131d52405695d4a5a4c41cf344cca294aa270201a9402268e6279a2aa4a98580994c6c041329ef8120d8259aa74a86208299b8d8a74a2981fa583475f334caa2992401899025349cd4720ca652f6853cd47430071a019f8826b3e154dd5a4c4034e8961240a9e64b3706402d2a1a3c1836550140303e6a3898189b8186eaa084960500d247d4490985e0565cd47530b6fb))
(k 7 11 0x14d74e40a444541f8307262a6860ea6f0600406ee11e87060a4200c1c14a1828a8390e50c6c1f40a3f2874a0fc81898ea19c434a328da18397ff03531f5003215707ddc1cc180626120c4540e47e4c436260e03243220843633060a005210c48ecf4a862e9ae1f92f72091c851c9881a9f28030fae8239581ca81f4743c1))))))
(br 110
(br 202
(br 76
(k 7 10 0x58d3c223b84492554c2cb4cb238d3c3ca0131f35304ca61f6171a00da1a9df8e6a2b14714c00406a68610a1d332163e7fe54b42f341502d4c13026348185a9b7d85321928868e066c5a4530b1d1d52a432d4f)
(br 84
(k 6 10 0x29c6813299bf34d44f2e8752d0751b2d0753da47e40e8b232c300e22528f4bc4e2a69e6a5ee0f50c03006540d9ad250f34668981f543538d4709e3a11819bd0147d41f58d492dd3)
(k 7 11 0x23c30d91ae52f7e117f9a1f5394bdd6402b87951a2f545639a8e08cb74c028b51c2ff0c37c209651e1e50cea39a8e0e8233f12dd35d0ff0b42dd334c1e97b91c21d32d34cd32d5f111da7ca18c060080fbc1b1d27cd5dcb0875dc30d99b960ca81028a94c43af89682d4f14f349f2c7d48d11a261529821b10ffe11023a53cd042bfcd0a6e61b8d2d4743)))
(br 162
(br 226
(k 7 11 0x687aea069183137034909afa81b5f101e24f5f52f71621b5f11f50395f52797b8071bafa93c7d42c04c7d42d9a308e61b2301f7a69627b4ec40080d4c3d490985afa98b488e5f102cd35f11f500b3d02c6cbdc8e118369221d35f55d0c5960b02d1cbe24f32c1b0b053bf278f42cc402ccc0429df82e951d7d44747b821c7c4572d7c4530b1f543)
(k 7 10 0x9e13c7c4c4072ea383629988691bb70d216bf218869850b3d0d04206230083105a4df8f74c7502c3417b97c47c41b2a02fcb1f15f10342d0c044fc47c42fb11cbe23e28609e4e721c96e060893b4cfc4212242c621ad22d805d2e497e80b4902834bcd305facf0b0d37955ff1f5))
(br 152
(k 6 9 0x1a6162d2620a6d20616434f1a63ee0180b0353408fc9592e028586c05d37509ea6e101f94f25064728e6a4087e408a040c327e2ba0376b9606d4c0ae10bf53b5cd474327)
(k 8 12 0x2b09d29af8ba8fa9a6043216510d4c7d1f944303f226530b0530d0b10d3c298530b0db508610c1b1e216a63f256034553a659754dd4bf6f48109e0a422c46c27d8944690b6504e0f9a260985634a7818354f654088e0d68e869e0a2a2191c231b1d40c279881847e37f9a8e864ea64a0365eeba95029858fc97ba780b1f91960bcd4703fa98fc85869585b82c52be25bf297b814c7e57c5745135058faba9ca25368810940ec4d4e55d2759))))
(br 98
(br 111
(br 152
(k 7 10 0x10a430048537848165f09d74b41ef184e926a93dbd0e253a0bf0a6349025bc645d1797e0fc8be43c12987df185d0966869091a4b4a7c70a0b4308cafd88ee2d9749030009e9381819938fc81f609ccd4ed46fa38664f828616ba60b93c88c1d316a2e4e0210ed4078e99065d47c1332d23)
(br 117
(k 5 7 0x9db16b0d18c0c8382d0fbb1034904f507656f00c83a48c10c83b587d84f036529)
(br 96
(k 7 9 0x2fca209c94b20798ba4832832c44c03cd241c5d9407ce143211818b849ba01ed41a3e621a24066585fb7a0e92a6068bdc12320c1e72a118dc1e6248db492307170516f0101849bf1e91ae88903efa14126f7041e6fea14dd246498d432d)
(br 103
(k 7 10 0x1b0653bd02407d5170235f05ec201539103049c330c343ec3042c36e40d5888d7c23539d0dd58b5c290a7a0f435c64ba48181a07c040d0fbb82fd339514dc6491eb0f284f31eaf87980f155c1232d)
(k 7 10 0x3410d241c1306248123e62617fc6132487d8e92f38cde3e6122e3067432be304a73a1bc445d85119682e60ce88603531a63e1562574b4ff40fb012b25f672c48f0b5848d24df862981211825740d0b5910c53031700311aee0806230f32dcf14c2309816925a6582f6317b85ac89de73bd240c8798ab821f6be0be7ce2731a484ed31f170773)))))
(br 117
(k 7 12 0x2ea22c8863f8a25b2b961a196621a0b95c9e658682e4f73af98bc4f31490d61f665094c4a40c311648407d8b93c73af9834bcca2798a48a6de10604fa1285d94a694e70f99aca62cac5242d0b81d65336f0b22d950d47)
(br 115
(k 8 12 0xd306a1a2991a381647182173a0591d4c2332c43470a6833d23858697ede8438301c29031309647032aa99288e248470d21b09e88e13010e61a39a48180b4b1b8493d6995483473ff035a65502c338347df0ba3fe0bf41e61a2483fa18ad87dc7ca955cc8cb4169788620604da6062120b530361e3155a69214d0c0b419685a273d12a01174ccb74c45004b443225749c0c8c740837a127a3104682118ff87a0d0b48c2554398241ff659041e27323b501e2aa6bc1d35f)
(k 6 9 0x2d4a399780bb9ace18130b2c9e84a591ce7309172fc92098f9806acf2b9a9a38059cc8cb4179746f11b9969083211b989239919683247059cd940643ece7c66f0730fb2d230917d3))))
(br 102
(br 111
(br 170
(k 8 12 0x83cd398ddac37065cd2407e527348305b72dc735bafc1e87a9cd6e16220680e2e5f8e61de35f19aaa0d0b719706413e6905741907c93ad20c8b85eda0da111f9cd5db7041bf8505f6b4119152921405074480519630142247f34a62604e0e3ed6e614dac8305370d605828c87a6b891d0be29e0f43e6e39a3fe93c271ae686a836a2f88da6a3ea398d20b0f4bdc01ae9a8881105711ac5e4e0d4746b1eaec4f2db8481d01d8d241d3d51)
(br 146
(k 7 10 0x1b4ba1443cc16039a82887988ae9c802a3afa81ded5f076c32a0465e60204c7b120883fa0246c2ba5a33cdc176305abfe1f90445a4e184539e1fd0254ced741847e5c46b3b8ba5a5098416c4cb5a8bd0513ddf9a13e3c6dc7e424740c495b82263bf0f40a3583858b73d0741408a1402911d6b090076731a4a8817b72919)
(br 162
(k 6 8 0x1b9a08ebea690d0b0341f07fb5057c06b088e1d0bf0b47cd0347cce5430818033f10f9981f3300a3d011cd62062361275d)
(k 8 13 0x14b2c2e067e2148522e14afeb8e458b183571390a2ce24824b70b13070c6920bdc05ac1d04944f464279af832076b064048ced8280709148985d319c8525d2f8536e327a823e174610158c023224422ba1703bd002323e5b97ce401b58295fb704c322e9ced8025b818ba727a820c8741c8741d1b43a127e229b76900e9f881826dcd42ff5a891089c80c030c8e9f88033f13b064a5740eae41d0914818be69381c9380f83d883e126b6e007b75f32dce65efae0e91e071f350b4f))))
(br 113
(br 146
(br 132
(k 7 12 0x632903fa332312ca63c0f0225f5c67a2aff8291f70ae9b294beb87985d3192845573185eeba2233d14747e403ab8ae1d67b79da8ba633b06157bf25896b729074b9cf2b84938196e03cd073cc6079852071ac3cc3d55c3a8798bca2091d00f373514719)
(k 7 11 0x337a37d93c43cc16a3afa825658f43cc825eb84570f3178091d3d07cc6570ea0f6af84b4f9a087c42f209281d0303a129719b715c488c8f8ea3a166a08a50da8e81922632385e2f741a5891b51d1912e510f30a31e75199d96ca922110e8b40257e1eb96e106b1aefc3d72c2db7cd2fa8fc812eb8184a7241ba8b43cc6314c0cef2d3b5d))
(br 96
(k 6 9 0x5d44170640bdba5944192dd9c2e1788336ed6163fca32d6ed603f1e962e8206616ba952d)
(k 8 12 0x3b07d2a169d57412ced74644b2f8eb6e6ad6026dd3c079f69972a3a8ed74a43adc8ea6a13b9425b58ba5282323a8d4370b4f17e4b1716809105fc7fc04de8122e290bcdac45d45f8a45c398885a78ba171742fca395a42e9e4e065e09c6be505cd682ba16db83584c18bf048b818655c3a8129e32048b40c19358d617bf1ac2e4f09271d2e40e9398c641493df8318c8ff82e4f53e302d33bd1485c9e1203a3e0c9d97b8e5b7276b7f3d)))
(k 7 11 0xe10799e80dc31fcf405d251ce13d27cd01a399249c06a597c8f4975c3238390647ce375e13de500e26491cc658bc76d270c2052fbcbc070ddbcc24de8e14b01d257c7bc0707cd7c5f20ca04cf0749db0f5064f55429052924b09e6bb12dcbee5bb5a585f41279481978d609e4f62514916ebee09c35acb7214bc30414b6b4715)))
(br 126
(br 92
(k 8 11 0x8d12d042aa34c32ba0a591a0e85a968247ba1548cf40b52c413d11a4e07c6390b42d312a918485e6590617da878848e61e601273ed1f5e1106120bb9817418484217731f58d01d5512dac2fba39cd7626e16b9c3a8b4ddac192b8ec2d1f555090dc19831ac0619172941052f434f08191701f61e66e52ea0e83a122307784174b6c4521e60c82e2e96877043c5545c82d5d0f1b10dc168f9d6e40cda8ea1f1f50f10913a1eb187a8dca5049d03ed8c033719c2e9686414370e818482e16ae98c031821f5012d1d238d1b)
(k 8 11 0x24742aae9072a5a461c31a3a02449078d1708c0208c857449950016f01c1e6471a2e5aa22342d062c574aa2f6c53c74bd0648f03f7aa810af42cf57405de842ef8d952d3948304a7803f7968730915c2c0c72857b5bd091cd4465542bb985773030044e3b07612515519005de5b1a2e0a0baeb3a2f4bc5d0fb0f4dc1905831fc708771a41750cac6aa320aa0cba878b18dc6c00a09d441319fc414b154eaae0613d8c013abf8aa755719051729))
(br 90
(br 96
(k 8 13 0xec668d8e83f11c80e3f24a033ca4e1f91db719a0180905bdcb3b0120a1b2d9500b06028244c0dc180a09130a81b830d60a2b1e24a09109831b0d7622b7a024053b3300812cd119022a04824a78b34465ff823608424c10d63fe1333b105271d04c2a0cc3fe2109050246cb50c1e8136f5620d9483bd20c7fc5ebbcb8420c8260e828301ea4f38f0ec0d3ea0ec0c138f4f5738d0ae196507cc950673090517)
(k 6 9 0x9ef4f4bd05005bd371b83025412a828492507aadc6c4c06c0d97b97c72cec02996942f71b25431504e7a2b81863195504e327f09cfe2b819e8061955050270fb208c86541a51517))
(k 6 10 0x1bc0720cf414b4030e8921182cf556052d5d00e018920fdebf1e8d8970315c059cf9d07de0e00fbeaeef1905170835d5f006ae0ca58960ff84457ef031beae320a1b1729))))))))))
(br 190
(br 94
(br 146
(br 169
(br 156
(k 7 10 0x1a9cd9834c4765bb110583072260300f0b6503cbc67e48272f2887c8bd2fd1ddda382a9809d2f543913ab0e64623d982226a22e428144ce790a2ffea9390aa2961c8986f05f0e14ac3249cec0cad468525e1861e6734b09a883527391115)
(k 7 11 0x288bb81452ac05a8d98e67fd6e899c80f6d2ad15d9054dad106d5b15695f1955616d2c7313151739971de1f2fd066b4bb0c8b86f16d4625ec0596db40b1ed6d4c16c9c44f62db68a815769382cd1054da4f0e2890e65135b17393503fd517b0464e221945e2e021b4540088e0b512fd530040b0609f65fa0243854bd762f021245455814bcabbb53035d))
(br 163
(k 8 12 0x5980b2e0a9dc4a0216d4c01151a80115598b801cb87c8173ff07cb1831a88b81787caf9b62e2a024a720e64d66345cc4aa21bca29355855cc1d6485ddc49854291705e2a31c9af87c9280bd811045c5441f1c82ea20eb8d9cf8830aca92a35054fd449a98119f18654da2a1fe5fa2ba0c01d5a98c6288bc449703368ad68510285928636f18d456631d58c6110082b5ff2f151745)
(br 161
(k 7 11 0x8ad532ec94a12ad32022dead331a559789f05bb1d450d23a284142b2e1de5e44021754c6fa48a894c9048db30a48a89f2e9a586ac4b8482277cfdd828ea29982515004ae828565c5d0a80c8d28029712ebb2200417526ae5deca54b84505bb2513025bb45114035604abb7726a615b3e8d13e0b768a05fbb25ab010135a04cbc5843fd49971d71)
(k 7 11 0x5101f1101a55d0da7b0ba8cfc78088f92202ba12326e649928012505e6ba26aec6166136d04c22b66a41832adc18884e7c30d68db41e4bd8632ac8d92f696558a632c1828882e59bd808d1051cc1726b3135d7139))))
(br 126
(br 114
(k 6 9 0x103098231fb0cf763f3a094be3f60ba950ff3b1fc703e2551528078282601210c60acf4b068603e50c03b1c02ef5f2f00a3233e38ba062dc4c6d0490a1d284321517b)
(br 109
(k 7 11 0x1603d7532f6320ca670ff0f4331c9f070890f2b1121e3e0121e564a19d121ef6862607f1c108926781330926f09f08930312862476d3e025bc0f05249987a124cc6f0181890140b012107c4ece323a03a939a1f0de861ff41fe1edca18f87818d9404649f070caffae1058fd40f0ff432b17)
(k 7 10 0x3e5d2180819010ad0e9405c04640e20c2e5686de13aba0e0ea1c688609e3a060ba1808c6070c62e860be323a0c8b809789e0779c1d6b2bbb0be6391804741d438dab05d1907d0e940081c884e6f46816d3ded0e944c9f004a500a789f2a174c74ace8706002f60c8f879621903f666864e06486debb4f1d05)))
(br 156
(br 119
(k 7 10 0x329085c0b81ce41d8c914238eb88520d51c5c1f349c2cb581dc7ba383aca420478f73b034e847bd3284db4a63429075142e8d179bc0c9080e2ea25604c1c1d8d0740e272f0748a076f03ae200dde1f07c303e0e5eb205c260e324740987594cf473b71394f)
(br 113
(br 90
(k 7 11 0x6228e8590311476f4389190dec0eb881e590a75b1a0a9935b7a649c8383a8a4e3d8dc1cb2ab85407470e4f61d0e44717abdc7b87c8b223c68470eb89cbfe829839ce782a0e5c476ecec0aaecec330f01d6403e6950dec191d1f)
(k 8 12 0x958301d7c11590661f2058ca4225f3dd9d91ef634466323a08a3a7e039c807219155c430bd6b530e44c1d1c0cc1c8a062a3887e8a3b9a4e0186656a286571199768a3ee228cc7d4c450cae232a28fb842451f8308ac208e4286ca2b91d4c331c90c450a41c0c54ee3403a3852a18b23907473b03a32478f91e04b25c48c1cb88470459464099cb88234a76864201c7243018a91e088c886923886725eca4df01cec3e09a1806f62c46427431d330f))
(k 8 12 0x2740e20d0cf4510760e72260e8e20393f4944275953c56139144f711dbb230771fa28e84e5e0e83a561d8753eec29279c8189d0559d939c83a152c431150a32076f01c4c71219768a11ecfef1c9d87604c196b3b39116b45d8c94938381816c2b09e4d281d1f0bcad448501f27792612743330293b1788892649784e7e668a02f29c92282266568961339172704c172b05c079485c3e4447c46a3d411e5ef2b49c0bd49dca9613393b078115)))
(br 96
(br 186
(k 8 11 0x15a02322b4640f025882ab20609fb35a2dac574048fc3f6e26a11a9ee46aeab7645d215c4330b809a8c8e8e2070741d3b4483a0392a7ec8bdcd02915324143fdb21eba195c4590717392b41d0b872029f9d97f8253305ee17ff29f8512ffbd1065ff1a77b2768331d07fca0f6af345c057361c05833b2ff0fd7a02a786b0bd58d62a2782e692dd80a8a4477a1e23726b44f14a347e761f8b87c912333543)
(br 114
(br 164
(k 7 12 0x12a981fb0ec0496ed2e29a0c7b9508402973b8f07b051307cc3d650fd41e0b0600306ca1a879ec4a420144c1cb28ca0f05832dc0aa6ce3dc4807fe687cf60a02c84fcee9403f0ff5ea98597e8ecf60d5454abb2533)
(k 7 13 0x25cb20052e59039525e6407c06e28f35392f47b990a29725c0c97330ff950e44a6b8e00a02324eb18bd0f8908b3122ca759ce4195bfd9c5319c0088c3fd6e42cae6078737a009d85802b387985663c1284919598133176dee568970f96f7bd1627ea1ade8e7bb252ed647ec972cbd96203df5641f12539035d))
(br 90
(k 6 10 0xc033517899039700413248a8169403b2eee839925f671c250f90625d9007ab41c78b9c94a7b0e94a2e056949404b4a0a260ee944a2a1fa59aadcc05bc97b1283cbb3b05a58343)
(br 82
(k 7 12 0x5c8f3539364f639c719c2e1287e2e7b334300732d92e92e092ad03979900206baf6065ef8f17390941597194ce3fef680f9570100affa0adf9c817ab978f0952e2d87e9ee1f97bb23f2a2665e813150bf43ea358855c143fe950cec2e90c84432901f2ba4367067e114594e45c07465740ebb80b3ded433302eba1aa18540842574674305a51f)
(k 7 10 0x2ec6d10eec5d21b7d9d9ec95590ca5d1855641b29a9c90c5c7b175642e098a8723da182d286a5d8ec19590b875740bf475dc1d0b1ec2f4a8666365743a14c833f5431f700f8e998031e4b80a0206ba14c2b0e83433b8d)))))
(br 86
(br 161
(k 7 11 0xa64ba49b83a12b3099049339a3a4e4c83a121e0a1c8ac9d0ec6857530026921c483f5434ca28e93d590eb122845d94cf388a4a90c7dc4b90c7dc3c56272904e86e735899274526486179592e4313886771a529215dd8a8153510c7309a519c990857d24132e108428604af82cbc0ec21251543bb93)
(br 171
(k 7 10 0x25e74f6498ce6a72419ec2fc98721e5f62643c971cc992a266759c7d246719ce5b71c93295564a82c188a25c02a59321530812b009981fa5951b5145d80842294b24c4f7a762a8602f274302ce6ac392644e0f15b98024093877c09789d81bb2b451517)
(k 7 11 0xa23ac705ea60549a181d7117cd91d1907ea051d0ba19380502e022a1b4d64c64008a8c601e42897135933912a2a01792428933a04c7278e0993b0fcac182b99a98da010ae12e480c180fdb77b219302ec604a5bbd0b61f6570266324845201494cc2717011543a5)))
(br 101
(br 186
(k 7 10 0x595d010b3663646b7a0a3a0e85d59b30b2ba5306a2c93e86f474140c2e67e45c170ea78170783a2f5da7d5de84f05299762f9a2895a180753f64be0a03ae31207764869e17ab05f596d0b2bb221ab64be3a17b339)
(k 8 11 0x7249ae80f3901eba1db9176ec2c058793f6409cb8a6138f01f2ed3eac5da7828e84ccc2782a4e950cd91758ebe1736463ec8f8781f295ef653c1cafc981f595d85993b76c97b8f886d390018f21bd8971cd5906004cc74147ed3c21a89588605ce42ca785cfe4271e03c2c2110d3c16947c59072268343072b25e965cc02de9b8431f274da721e16275ec4301edfef74a4789444b7fbd9c872b36e0b2ba06c7174da89395f9335))
(br 151
(k 8 12 0xba1c8f6390ff0f2653c391471c7c0857ce64c951c9261fc70ac2c828f80a1f0b25e27326ba0e4f61fc70ac10b281f7219842ca1f21cddc9ae815cd90f834f050a6830f9096ee4c279d84909c3894cc550c7e4bdc0b8ac0fa187a88389cb1c863e0a218860605c3c434f00486565e2a0011fb5d325ec0c1f02b0c33b681e7b1f654319c0199d742f8789404bc23dec7c7b5d19db594e64cd40eeb404568cc0802060ba020a17425170115391060a198293b094cc29172f154327)
(br 91
(k 7 10 0xf926467b17c0f17390e4288e71c8119ce57497431f92f725c36945260789b38150fa783c5ce4d4598591707390136d3314cbd153b0112783cbfef42f2b174327174b23901f23fe0aa1cb82a591c9332e6c9321e4f498fa8f88159324c930959087272e1764ce4d40ed984322a983322a49124f091dab0434f01e8466159b31a064c28635bd4549152703)
(k 7 10 0x74158aec81087fc982a56ba07425228a8082b2e860ac590acc9390ff935d00524a78aec9b26c8782a9e931f51f10e412766ac2a03a591fbd9054f1584337056be2a12861591fb094e4971cbdaec99a80bf7a12d91dab06e5d532842c402bf9a663a0a0395c0513ca50c2114af88d4fd91527)))))))))
(br 100
(br 157
(br 111
(br 98
(k 6 9 0x1c8a062fccb561bb580ee64606b78d7951bda6ba106c64605e3ccbf20e1f23db68a1b36a5)
(br 90
(k 6 9 0x74ff6cc46b208e566d4a318f607c7c58c3545111143c40f9a95a1f07cd41d3f7f503c3a0e9f91c6b0ae32e1a8350f10d5c43589b3044508eb8918c68f1a8c68fcf18c3c435719739)
(k 8 12 0xa5022469e61ec6317976525c74b32dd12099adc5bcd64252cc4612cb9f8115d91e99681a23871448fb86b7980d230359423c2336c63891ca82dcf035c40c38918e9fc68de1c948a503b1034de07c3ed64650da19c90f107c7313d43e6d7923b7101fd5138939b3106db47b28a15d06a3c442ea866c8f18c1b921ed09c87880eb7fa34762446a3a3e72e2461f40c47651ec654723cfc478f9a992478f8688865470b4f67e0d0f117a8e3f324345a166222321034ca0687d81bfa81f1f8357c71acc1d6b1f10fb8571970f)))
(k 8 13 0x1361a1a697ba130711ac45208ac60fc1a961151a9603c9f9e5e0e060681b764736142060e29ca4244740d3c8ce44711c47230711d01e939e3ea47034f97ab25c2bc3072971e58d2871391485362329641f8352e6d140f9703150d7911083f17639701625ac8b9c92a394b80b87da5ac88959226348d08d38156f2bc30267d328791b4e8e0890ba73905e5cf434069f9568e08a1a7eb21a47fce20647fc473fab8e49c83b0f08739e48fab0c7e474f9703b3))
(br 175
(br 185
(br 111
(br 90
(k 6 10 0xd8e12eb36d07decd4e4a52940306008a8a51a91c1447e109ea925287a8489a180125006d2ad97092153f2b51d0cb4098b4040fc80a184e39231ac0623971d)
(br 82
(br 101
(k 6 9 0x1d2304d0c0e80b7f82db1a52c4a543cb2c40e8283ecbde143bb092be168743eca72e0a632ff607df187fd0fb7351)
(br 79
(k 5 8 0x211acb6220880d24b46b8308f0300828a8920050dac09231d)
(k 8 13 0x8710d980721805cc1402b9b9c4c47a82b58070510c24c721bfe8c71c8f9a89ea108069ea132e6580c511d5f490040f98487e5f73b306edfa6de30da0e230747c8638c765d240131c7ca5430765dac0e83b2eaa16c0c231d1f500473b307cf8c118e91e06922cd6c3ad67ebf21f6418751a1fec26926b04f9c13e39702692520180410f089d98da218e8433718fdaad21bfe91abe0e90c3e6a08826fee138b47c4ab2edf200dae3f2d0b5557e426dc010021273b313d57a2b0ea48de20e8dc3ec9ea1f36b12e724313db)))
(k 7 12 0x2e4be926b5970806118e9f8125bccd4e49500874fc7c6b0983a3d817ae4ab215a86220309404434b8e9f968288ef0806951452e3a7eaa05439a98543fc7663af802032d1ac1f713918e9f85a474a8463a0d598d20c262985c5a5f732fc5307db58be6926e1fb6c54511d2b)))
(br 126
(k 4 6 0x16e8612274a05c5a7a4b00ee3e11351)
(br 101
(k 6 10 0x3c267204d3c171684c3e5c2d1581ff3987d8787187d879cf85441d0743e0187554288042c865a7e58acd3c13c1693c6bf358a2e61e0a10c7576218a4e40142c5286b1a5a7)
(k 8 13 0x4c6ee85b6620ce41a950e8284b090971bba1c8b46d25c780ecc950e83f1e0d61b84d3a0d0e94730484559299b88a435b08a123a060a01f77e96b3086458f0088ae6062a7e0871aa60d71bba295cc43b7376344c244b1cfc2262a01824bd0540c0f53589f0d98a7b50ed0c8f1f2cc09f3d880ed243d1a4253b5a1ed86655b7017398fd109412b3588726f8b4f625a5434f0547))))
(br 35
(br 161
(br 122
(k 7 12 0xeb7e93ca14f32708e9e67258846b159b98528d03d52c4c1ca78dc434710c8a3a2c63f43f26f5184ffcb122b7cae84ef855a5839564647d980e45099b012874a114458f3508e82cf5908dea6f90a4fff7d742587ff7e7e651501)
(br 117
(k 6 11 0x2fc6c01a7ff5a228e89c1d3b8d10d2e5a7e11a376652a183f210cb7e372e2fc6ca43c0014f305bf2c5246cb1470433bbf2588a43493f4f)
(k 8 12 0x8f2e39130840d049fac81ca7a592e4b87aa487207d8e94d3cc1ff09e96a73601ab1141d0755400a1969f86587d9cc24b321a38788ab131886b621914753c07514fd64142514d551a14a7e8608e92213f97162b28d5d2d05a922114cdc49634f042ba290a7768d14838b28db316400efae9185a010b6950c0fcc75a5b2e1e218a6021f812927b97002970f2853c492853cdbe018d231d1b)))
(br 151
(k 6 9 0xa731808ae8096831859050d888fa882a0501391c2260244e9c13027c1e4b2a58a813211b015332d0b6f6044cc152de496a78011bcc44cc2d96a0f243c23888110933a70543)
(br 111
(k 7 11 0x50121966011258cb12c8e4020a326a80624136a897431c8882a8309b19065301454041c11aa683df4ba180b8f9f92e0f8b8171fe15501ab31a4f10691473190691d71744410ae80879c889236444f3513d2e8d27391d23)
(k 7 11 0x435b0f9c8280a51230260e29e34e4860988c0a662cd2e720440a72860291c7a39aa076cc1f91d4414641443e404008faea5cb441a388f6a2d948b61f3511c29a72cf85752e72aa12c47761184d474c58b246421d58b14f05bb0010e88d3eae5c12e1eac0a43d99c81e07a387fc3f1121f6050f73042e61483aaa16c4473c921191842d0189e1513d))))
(br 260
(br 20
(k 7 11 0xda7e1d05beb928d96e7bd301503970063633433f2d0454be79f88e4b8ef0aa863218463aa2565d82da6228b39e7e0581d0b3902eecf40250c177a8f4e04c343229c16290d030d2031a4075cf61d2d0354b8e06c1aa78a3da81b1763948172a87b4e1a2a9a85836d2720a436161986d1c3308c6d447218c6c2d9085a37923d8134e2d33a5430f)
(br 101
(k 7 9 0x4b92e3aabc20e8061d5525c8615a163a025a7e046377605b842d73512b08705e48e88e0b08e477a720c616474358d285ea1a3843bd0bbba705b76a503a7b19511661e2118aa6a16293900c395b148ec6100a945b5133037760b46e946529a8e4a182e01aaaac5b0e85a7b031b970f)
(br 111
(k 8 11 0xbd254bac83a218c32e0600c7404fc2392e3a7e1147785542f802032d08c74fc0d036d40d09c7585663417e3423bb0fb106c61dbf2b0e60a0eb588d7d1316d940701a498e0088ce4055896d0f6c012184349b1166cc32dd9481dcb0343aff221bb97e34631184632925ec0e5c3ec0057d5a566076cc471a2916613210384618c25ec0e5edc0e832220a599958c1d230840e0a82808096fd08d84150103bf0f)
(k 8 13 0x1cc543c2d97e2a874e5b914160142ef4008ec683bc20525b16c2ce43401d9cb92e3a1e078970f5b06a97396d31897031d655505ada1c8b73c3a072b60a25d988e3c16d0c16947582aac1642415566e02aad6c0082415563a15033f12e219f969541d0865a1d3f0156634431540c3992484d63ea098cb661982e88926b05596fc3c0f5e839d10fefc2c03638352b1a04b73468fa8037e421ac274a013343a74702189d2d38961351d3))))
(br 151
(k 6 8 0x1d885a020cf4f7b030acb82600cb4632d898d82d4f1062389ad87828332d158261e0284c5b64b2a78a9720902a5b3305a743)
(br 109
(k 6 10 0xca3e7ed30867ed32d0861d1b1974cac1ff2c8921300ba2bf654704c2365d30e3234903a46ca36238ca161301a430ef0f19e878130d016059a879c8f6322d0161b191d55)
(k 8 12 0x1669e5381a1e167a2cc0b050f278174e8e05ca4a70b07c0287859aaa8433f0f66a4308c753c16c7cd48608c877a598911f23650d40409cd48c75bfc3c6c098686408e174e1a4a875140c5a11c23d3859a9c825d581e0a0bdc3c6c2c0286c3c130a81236078bdc153cb75ed3a3a1dd83aab0aa1240cb46c03153f0747e0e9e91c1f1a89c13168063aaa47ab04c09838c6065a1ac7b49031d1b4f9706b050a818b30f02e9d1c1d03a926b1f07497252d02b7e029ac7cc4b88c75253c0b0f1b59))))))
(br 103
(br 169
(br 111
(k 6 10 0x18cc71a9c8832343027859a9c801f6763ea1e92865ea1248cac13bf984e38ca6830f430500f53436b010017f36f942df492d23c39afc9c3f27afc3f4315f1808a8e7015303)
(k 8 13 0x14d5627d389e13c9c56522a04f03352dd1a4e0cc537214879a34369f0c02a04292184e512f5bd144ac29937060a9620c142a031e29aac4fa70564f2915033f0b4004cc065a7e8d05c17abf6922a02c86760a661e00fe75e99a18671b4e3588dbd0509a7a380602cbc8e1e1c8272e9e098fc172fab13cc8e019f93c4697958a89b1ce788d5d13cd49e9d540ba59242624ac496290a50e9c1ce490fb0b1351d3))
(br 151
(k 7 10 0x48c787a8809c835dac892207954565c151924f22020629d3ecb1538ff81ea38e40a15629707a36254fc143f4b8a90aa2025a214b407e5a661e0a018db0a01a152485831b0a4659f958051b0f04cbf054f150c6098540453920240a8ed3950146b0487d80105b133a743)
(k 8 14 0x37b18042f0f4dd3fab05e7a02c7401df4723c027e0a1728d599509c04138796e495909e3474565f8a6832f0fea5e927e36465a0280a3a02a9a9d0c21d4404518f0027e004151c42968034fa687020369c5953848266b234d61ff591849ec42442415564614c0ad602a9c24260b42ff3b61274304e3a30968b20a046491d0fab03fa1e315970a70fb6f50985a53ef886a65ea095be863a2fc8d2f43150103)))
(br 85
(br 155
(k 6 10 0x150122b4c2982acc45008a8180964f06aa0a069a646aaae813d3b70995d55698781a1da182d1e9c1d8273b69030115d011c83b6927551507086262182887290441a01b115a5)
(br 95
(k 7 11 0x44b69746c2a025a2c4da2263c705a31d3ca81e3689430428600954545505122ab661640431812024fca25cfdc2aa5bc68f6650b691b31d24512021e363229f0da620c142600b3cd500938ac555465054650f01098be1303202130fb71b07)
(k 7 11 0x103168c78e01cc4e9e25b404c6860879222888284f6625d67220605b27d9d93a184e02aacb84f66c62469c0521e7a36da2240caa2189c6c741b018a808c80200ee8aad3130134f032ad982789a0c32aa0a25d54551d9ed36062a00c027e55468be592ccca2a39add32269e018da0214a36dc591565c729e41806321300826da7fe00cd827433b0f1b07)))
(br 193
(br 169
(br 58
(k 6 11 0xb4636982ad3d2c540c948f01e38a7418912f501ad98c911f0f9112bf26f9044bf7b435a38361e01088ac0fb4b170d063550697a84402034ab4f0202844a615035d)
(k 8 13 0x5a360b44e0661aa8a822ac88e0a1b027bfa115032500da78e036064e53e99c2d302a1b03106ca2f0d97a8a3021eaaba0a6153f0a205170af0aa82a768d87c050a86d543c1b0a9587e6591d951a6e8548d47bfa70d2ac5523c6c1b593551e1b1700d018f96a812062ec7d3888366f11ace44050046e0c1552f7409eca2f554b0aa4f4b03ab1cc4b3f006d613dcd2d1c14018bc85876b01ed6bf051b530023604434d22d55027d5b294873b3870ad6e004953d2c568463c2da1bf03154f5))
(k 7 11 0x29c771c0e94405629703fe7e6f0162f3d0251c14238ed5863d711e54011f1b232d03a12010011d05143c60115971565ea55ae8748c0c0ba5a023d018d8005c67f2e063185a02962a174b415290aa5b620fcaa5b2e0a0b46c2e96828055d63d88060fc0c542d0597e5a5))
(br 202
(br 58
(br 169
(k 6 11 0x1ec3d5439250367269a8e39ae27d808ff4556997a9a63787d4eaa03156462ad387db7c8970faa97e82781d15d055862585415033f00a0a9fa9ccc094144c4b154f4743)
(k 8 13 0x52e13dc75140c0e83f23cac6809a52e4b80b5502b2a7ea23e5a03a46a297c70541e2882cbdc4e2643c511d0a9f805c08282501a7474309c014cc220dc48d24e02120083a4f621c89ecc6903e7a4703f2a0f8e9f99a3c3482cf72aaa1eda74d441f6b89c5d472acb806288150103054731e7e0092f1e14c142aa733470de3582a380ae13d08e2a9e0e8494f153f274319))
(br 169
(k 7 10 0xa9f81b4f47438f0195414f12aa035d0856b878d80617dc79f80ddf878674e478953d1d0c040de391b0f092360982a7a386f150279e11044543d565c2ff08e9e10a5fe361f2e052abc21487806688691553b7caac6ae813c540cfc028782541dfd384a9e05b3fbfa717a2a2dd3a797fa3805406fc3c3689801bf154f1b4327)
(k 8 12 0x408d218475146302a5fec2864e03c6c1d028540e5c056541f1d2d0a72706cfc741387dc4b4e8e1d77e062a86020fa341e5508f1e72006434fd7214660543c9e068e044b522ab2e288bbb610c3c3a21a3854cc5390817ab7a837d642530aa18192aaa02037aeba0361e0200ae948150169228470ea78e13d00c5401428d87cb815cb4c91c052b4332ff1d06c0547154f05347050a60547150c2113314c046c3c991e8831297b91a47fde8fb815332ff47a7432719)))
(k 8 12 0xa23a478e4b84a8e87e24040ed583e07c6542f0f91d1b232d25c975d0052e3a15030de491f9680d13018471d23ab1ec031d05047be02d1c069d0c01cb8152d63d88aa17409038e4081f951bd7404b544238244c3790a88a7950543a510c430141ff014ca42489cd997aa382950c469cc72d0d5ec7c1b019a1a3d389c15742ad98b107c4e8e6621819541442d8a5d662a89c046c7400d26c410b7a88060d956445f25cfc5c5549b31519)))))))
(br 114
(br 164
(br 96
(k 8 12 0xa606c189e394687823c37330ff955312a1ff065fa0989f926700426db002a60289b899928252fcd28128080a6571a54f02e2471008571f92c57e432d8a7ef9980fb99efcad3889a500c032107e45fe4a10924217104642851ff48d81f52133c1f3be16665a1060a4b098135b6b19a3f68a7b83f4f7250100aa74f630157694a70d6150982d883f2d1b074efa48154cbfa70b3314eca5300414345bed4c2fd2d538583f533347e5a363289e0a01838f3b)
(br 86
(k 7 9 0x2a66434a00a3612292dcae43d215c2915030a695f400a1e36123586cac25290ac0f2bb291e962b8190b894e2994b4e199694b06d6129481e006960c8402c183c2b0a6490ff032d1b37)
(k 7 13 0x538494e3b3e90816eba9c7d41a6e358ac6b371ac8474d8a9ca4027be521a72485c41cc4c21831f0247321a73b0ecbe604c42e2149d8faeb86610b89a85389485c4359694330694e47eb9d8148ee94bdc1bd21985233026666a3ea19869be181f332878051c879280d250343e0c06e3ea4a1fe1b87a98124de3421b71b7d200f7c42e25ee248fa26014471ab7211f5d72d1b)))
(br 180
(br 146
(k 7 10 0x1288c020601be771035f0bfcda0e6457c5fa3b03ff22b181928981dc0838e44500171252f70bf4760092f381a9804f7e041c45026e2e7df008180988837099ff92b18b6b17139a70393080d283e08624185bd5be720602e20263e3888ef8a7d301072d)
(br 126
(k 6 9 0x6128811f3b04642036cf1a52bf3a1581bb72490201052dc8f5c00b585f15918d8847cb42b066549d0cb58033729004010321a7)
(br 96
(k 7 11 0x7ec0c724a2d0b48f8105a36c60945b4a48c79c80e33ce8682391192def3a00fbfae39251681afc84e8f87fac40f8e46cb401d8d3872818fd81a5601d38cb8f106f943ea724a16e3e10d3a9856fa0bc41b732f70bea5ef9635a7888fb53f2db82ac8f88b1030061fe5fa06bbf6f7cd5902be703a716ca80519478ce248db18191f01ccc2dedc7c080aa7033b)
(br 111
(k 7 11 0x395916eb208c921e219db96eb82484d645a3e390e4d4631d8ca530f2c89224c681e4909db9697f5c7d40565faa6018987f89d1f1c8781cb8a743ec4e8f8acbf5b60080c736eb207c723e208c72df2dbd72d2f71b472488940c0d613cd0f519c2213b7590ce1f61e5f9d0d)
(k 8 11 0x8ab1084d6274bdca565121ac246b8a8fb4e2583e74a42321111cfae0d01b369d2f72b0c63e0947c4e4030d0721f1f118c0103d7094034eac869481f12d3182d1d8f8a604010305ee4212949c962250d65a509d29631363b4ec08b2731e538299d0a4df5c1beb88a22891f5053a2ed9ae77ca04c7fc2111158a674bdc0c031be119b070b2cb2f9481e6692b3a5512179ad536df459d0dc3)))))
(br 188
(k 7 12 0x2763c539a8042aefa374e87f97e9f818418c9fa8334eaa01b0f523ac94e0fc561fc303d46c8eb39618c9ee25e3c7f0c36bf3a1a3185b3b4298c11c7e472f3b1e1f80276408066c1fcd8788542066c7c9b230431e0bc6ffa4051c428fd8d1e0fc3f0ff2f10137332d)
(br 196
(k 6 8 0xaa1b8aaa7b7031b41f235402dae204ab6e21584b6e6e0617e59d120fadd167434250da3655070da9d1283868ce1119db53b1e2dc6c554fd0841332aa8424f47a77139)
(k 7 12 0xc6aa391060fd928d16d488b2a7df890716eb20f390564aa70316e36148ac5b8d91f24e52f8afcb381307899d0d0033f01e3dba63956e03d436e21e20f9635500f163553925106251861b6d89070b6e21f7390b6229107ec64a0619c36255f9094a40fb87adc31a6d7c47c7c67402f31f19d1f703ed0d5f07e294631bb7d716fafa65a18ce20607c6741b2d8f3969)))))
(br 122
(br 107
(k 8 12 0xd51c3d4506a5d711554a5a349740c8a08a1eaba41a3838483481ca8bd08a7eaaa9e2bb6213f0ca43980e03f487aa803ecbc41fa44b9dc30e20645589e8e201d881a0cef4aaba0e8e1617a4f350b1c24f0342fa44f37c30e2cae12587da502fc2e2120cc0427a87d284f709be5eee26a0786859e8061969e38abb2b84cc709d9c52c3a4e9b1333b00c42c1d2b8848d67323cbc400867be19a3ce101db57e92947a760434b1e0bc79457bd6b710b4743)
(br 113
(br 164
(k 7 12 0x9e6e21a505c4210821cba5093f03a2ebf06e2f74fb104f633b13c2ee212278342cf4059d8773347ca84b20c33b125e582cec3347cab588f730ec2c8404494e61c6960c24139d8cc19bf88bdf2ec53c4b3959a8f0b1747)
(k 7 12 0x33e919064440bf48dc9c198c84206e200590b8ae818059e82aae8d42d1dc4e4238d26991c2c766c8d372d2305d557106ea5332d0040ded4d21201331745d5527b8818d30903c0b1d3d0d6ba8e336215464715b8049e97b95574550b034513c7e05f4c350e3bebaaa1202eaa5e6585cfc1727e99b80faaae85c036f5acaa170b4707))
(k 8 12 0x1f51c473580ec4493585b81a2a5ac843810b1cb5d0050fa4005947113836c50e94a447059a6474b02d7305e98862591ed6168e460180b83ae4bd2c466e0352eaa83a580755230bd5d71224298eb8808aa0e27a187e653a4fea968a06122e82e8390c5513a2819781b86520640c87d81a16520216e120b03450e41f627c183971871753a8a168e48f22ce859184e2388e77ca7d1b8b60371433dab)))
(br 98
(br 111
(br 157
(k 6 9 0x1a007e49167c2c341c228fc523586818d35d1b4358ec435b8fa4e617c36d43574d741f22cf845830d9b01f9f07d741c1a27c1a6e1d45df23)
(br 175
(k 7 9 0x3183a02321a4ba025a214745238c751469b10301325168190a039f0711c1a0a93e1e9fa2990a6369253749f070d6130a2e2491c17349f96824b087e02063a860950617434f8a1031d23)
(k 8 12 0x64062905202630c6de629a514c2e1f968de3a66861685c3398f8cde1200cc62986a49bade1613eb2170f27c54a41c0ea183f0f34c74dd472d07e5a24b982e17df8ca1f8d78c3ed3e1e24a383918254bb4a021072a8e4a85c748cb4011191e010921f30f85a54310a860e85429e90119db00aca8bb4a021068f2a465a0b80687d81ae823839f079b053430867e5a4612212ff203516842d610865a08fa474040c0f4b4041700c3f852d43a50a64603ec5ca6ce20d0c839f0870a232d6b0465a07da1806239f490737)))
(br 117
(k 7 10 0x5cfc813e9967d14274370c3f56586b37433f066868e006e32a218266b033313a3a4e8bc7e653f5459fb110c8106e182e8e12a17012d02e6e874a01e15033ea20069f3e21886061ac0c7d819f2f04a174300c37819f3f29)
(k 8 12 0x12217191860f362188f4705f0c1cdc038b81190ae8432a1bc46162e5ba60a72c12c8e0c239d023334300c9d23451d9f096124f13e770c274fd48c9e0f983c31875c4fd42411968d4079197b8461c48c767c4eea86859e89f3f505b9629a0d0c4508e0e7c24fc010047c0ecf9f863b11541d249d0d0753a155752a5a47a64f8833d14dad0c431f106198ea19f93a4f82c1c861a274832d5d2743a4a968583b3e44874849d2ca3a5333432347ab)))
(br 102
(br 111
(br 162
(k 6 10 0xe47c5c65c1f89d9ad2be25cce541394562074cc8d3c44909c8ee5745d0e83d24a78adc5d1f51cc7ab72fa83c694f2f7d70749991ae833cd95470b)
(k 8 12 0xd459d0c81c239f0ba0f1206808b09a9c8723ae24f99c7e07464f423318752544230398bb2d7d4e5a45d0edc89fbd05d3e7e8a0382e9c8757d5a45d06476e4170767d149f0bfd74a7349c138389c849adb81c47cd4e42c1480c1c1d239f4f029270524f9a14eb80e008c8fae80eb891814938183cf85ee9f658075893a788ba0389e2e26a03cf8f83f179705ee0f9e69e8760513e3e3be1490b02767172e86d079f29390f))
(br 113
(k 8 12 0x9e1ff13c445c8a5749c030689e293900f9d808c96d288a0dd3c290f079f09f45572e96e1985c8a3a0767c7f940b9c83b3e9e0cc74b49f0b49f3b4f5017ae13c2ce4194f8ff293ecd02c53ae05da4170b149c8015d068747dc43cf405c9e2a23e970641ff39b388f735b8bc5ac2e0ce54b40ff9cd9c2e1e168e1c8071128cf829171167c0745ee4174fa2f29382e148518f19c1c7e7c3c0370ff9733952d3f)
(k 6 10 0x73079b0fcdc9f0fc72d24505d0b9cc78341d998bcc8f6f39f1fe50a4238fa7888f1f1c8342c529c8b81f9b83cf87801b5df8d65fb104d449730c71479f909152c1749c0d3e3f2915)))
(br 104
(br 82
(k 7 11 0xca370b0aa9f170353f3b561620b5d91025395501ce33e2e0a2e821a7d7c49f85e91c292e22600ae2190e2ca0241fd0fb276707390441f60c978149f1383a18b82e5d4f85d39068fce8d843b110d622e87686065e3f0ca2e5d05c6e27b889ee13b431b01c711963ed0c4080cbc3c40701c3971654f9f15)
(k 7 12 0x2e0dc2fc04a5654f73b43204073e2a1757c2613e0a1b3f072ba0284c074b9fe1175502a760810d4f8a9f80caea746f4d7e349f0d8869f1d81b430ae0f3e4a260950c81102034283928bf05026e20e4080cbc01b88389c90d7c41c8aca773e2a4f80710d5e7c140e28607659f15174f))
(br 96
(br 82
(br 164
(br 113
(k 7 12 0x5ae20b42dc9711b3384a1d06c165a664185ee121c7241d33b14f0fea7f11c4272ffcd067b64fb897b8480c99a3dbfc2f7734fa88329988d1efe238e6858b94ad10cc944e2958c9f331f706539a7aba46ca58302e0e0b9983ae33e5ee0b82ee60bcfa88cd1b03a9e20f34f13d5aec4006946ff331fcce71e3ea6685c427a1999a53710174f3cf8f9f0b3b)
(k 8 11 0x29a3c5319a3c8f4f50b032660747cf9d80e6e0b84c1ac04079a6e2a17a3e62f13d35912170127e77cae9024deac47a49bc07ab78fc2419a3c0232ca2140a938c8090a2119464cc6f20e143f0107cd0ca926f194fc007246f09c28f9ac76cbd17b8bf494f1125639a77d23594c6b1e8030749cd3707cc7f500d4c7f50e8c2079a920493d43e6d6048985ee4f108c7e168753c6bd4118181fe42fea1240d6221cd65711b))
(br 156
(k 6 7 0x11e102771e3e408760a1cb8d885102c7918aa1dc680ba0c15542c02cef3c588d8760a2205cce133b511f07)
(k 8 14 0x34e868d42c0072ff1b0f8071b2885507050bef4b9680740735091b0f123d56024f407651b08f07ef1a828595601c2407651b973917009390167a47560f734de2276d7e2453d4f4e40e04cde1203a3e9e24e85b2d8807490e4246f274e594070ec0f365ce1084242d4e97e80ee699526fc090421d71653d231b00207cee041c6f0ec3a3e321181b6f1e8f968550b0b53c42e72a207f52ffbd0aa01c6c0783bd2ff0928ac43c43a4cb9a2f70b43d834f10928833623e8d074232d07cecb100c5a4607550b055d)))
(br 90
(k 7 11 0x4a84187c1424739717039250ba343e0f3e20cf4260ca27622a0242a83bd01324884bfe34b41b85f36697f8bdfa4cc74884259a4911b88e8d81397fc18ec09d887ea13092519e0f92f7042128d2ff2d1c40da7c2437b1331d03fe4606676712f709170543)
(k 8 12 0x12e0bfcb43a9e2028743d029685ae8071b0f82c0c82cb8b805c1c141d510b05c7e7c0285817511f1620b0505d4417e15500ab51bc1d168285aaf282896ca82a82944b576374c4a9683a1700fde28ca968f82d9504e4a968d8bcb81d9f8d2f43a3a46c0a0ddf8b82a195d236120746efc1d513b033271d11e962e27c73c19cc9c5c141701ff62762bca02a7ea761d8d067562560c145f944bfc510f925474df97fe685feb78d1b2d433f)))
(k 7 10 0x171f0243d1a01d2c7a3701c0623095503701119f8e23e1621e638f08f89f169180e4a974b6c43c554b1038878daaa9d211388f8487803cfc1821952d8d050233f692547c708fae403d88ba71230f15500f13f0f96871878aa8e23e0e1c53a3e460778c4ea7c078ae968fa78d88783238818052d070c624814deba5a0c8ed885a169c4745d9d238d1b)))))))))
(br 196
(br 94
(br 151
(br 113
(br 164
(k 8 12 0x1261f09b1e03cbec2643ed948e9a02b602fb2107ed9c9e02335b0ee3e0793c0f1953cbec07a38ca9f9203c3ea9e82b6f6260ce4c013b9ff8ee850eccc7c010223201337f530012fd672780f4f12b1e77671f0ec5fa3a992670f1f851c4020bce141f30bec3c0484179c781e02ce2142f37b8f325c40f99083e67ea648ec3c053d6e0c0ec3ee8264cf894cc8f0085f2660f1c40f010bf24fa53ec021f69f333f2105fca88c7826e21287bc90821e1f33b5b0123c648820276b607cecf73e07ec4c1fb0125334f15)
(br 170
(k 7 10 0x662a129ed6c9108ae8331110a327601f0793223f260645408c8a140edae14660ec41354c2a760849eb64a7b07f592519104fb059d8f8ceba648ec410a8cad8880882490fe83b4f3388854004d64ca7bdad8014f192f6009db5cd80232b382da0acb588a98014f059db536b917f)
(k 7 11 0x8db6b7f0672e7f00ae80856dec041921e3ef6721ac0c02fee203364929dc64bfc8bd8080600908cc833db382d90809dae8c808bf9c809ea6b6f6fe508ece4063c19818d60aaad88155597077551101e23223e4194c3309bde393b0f1065ea1dae8564c831b83b53076a60f834d0aa78a603cec443b911f01c7)))
(br 114
(br 127
(k 7 10 0x852db247f0ee91011919e3dec16d9ce433808c80d741f0186d0436e9b5a03cec7c040ca4336030139c70ccda7f043365b0100cfe01611b4c92866c2792ad809c9063dad806143b5b91267328bc6b2dd9d057c7dd4008c90111018d639a5c290a24093596e26661b614639ec4ada72199ec0f771f6743)
(br 99
(k 6 8 0x2dd64851640e44431d4214385836b1cc39af8197b3adbac98e43833d075b7122010f1fc70db0a1f4321406893913)
(k 8 11 0x4c393a87b88436d04c540401ce9b5744316c0c32f61ac841faaddd44c1e8ea276e219f801c919db4e43c911d5b70c0a8083e6d7b191100c2e81bd81f0101e380fb289a1bb8448ec6404850300ab087c046459037b04c2219c26da3e032b44119c65216d1f01c709665211744488805b4f489133919c265d067063e0184c54098f6dd0a129b4e46d418fed8c90f5047c3d2ed750a1cd9c733d1fcd224e419898e66d3db711755f)))
(br 117
(br 155
(k 7 10 0x1cc84753323f44124a16f5a87c51c96d75b123c2fd2d84e5b6d0269f664ad8b610a884e7cec0ef27ac09a78fd9299a183784a3f666950427e7686088649289e313b6f5b75055c9255880cc911c72c455116481a43ced3c2e555b3901)
(k 7 10 0x61a48a2962180c4c24405ed8e19a19624f10bab781dae9421909bd818035501186194930c55014b378060f00f65862622fa0e44c61d881803208c44c2f10b1c316d845d5bc057c0cd0dbc13d05fd45b0e60cfe5d231e6c195be3122258225eb632c708421c9436f0106133430abc613c8259e34b010353))
(k 8 13 0xa6eafe638a630a15b5d4047701eb60f99c21eda262143e0c0f03d94fe4753430042e0aa3f8e0dcc43eea10a250c4c7500b55c7205d45687ddd0c1e97d02eab2da2c886b6770657dec2e8c8b8858f1571c44bf91c008fb9dc3d0c59259fc2db6a15cdd54d9d4407d8665834310d3a178131cea01bf8279cc78138b83e76ba7b190111c87ced3cad0e4ec3e1f8e05e826299123060de6276b69eea023a802856b01d859e818ee5e6601e3e07cd04ec2d9c24906cb32472143534d))))
(br 181
(br 113
(br 152
(k 8 11 0x142013b12e274fb03e27476143001768596f4d3e0089c279f04fb3b27474381044020fd89c7a0f89e7c4f93903d6008fda3a1bf821978fd92e0950c04ecaa04cc25e600b884a773367d0c9c0c9725cfe2d809780b0917c97410f96f02c117f4b816059e80f681f9f07c4fa6550ff09cff4225c0225d3ce941433b1ce2e87a88047c27d44e94fb4368822fe2c904049d1c74df87fc150ff89bd25e13ec3fe76750249a1fb37993b58762f4fb119)
(br 182
(k 6 9 0x5b071656247114429a1653ec47075880454642cc99421555004bd44ba7de781810c04bc540051d0401510651e228097a980901597f)
(br 177
(k 6 8 0x3d0981edf4b84a4e8e863f8ba1218514b3be1799fc3faca2f7830dad88bccfe4e138ba7f3b9703)
(br 127
(k 8 13 0x2567c0213a182f9304c023ee008c2014709938183203550599f5b6e8541947804017f11f3fda5e07ceb3e07c65543fc288bead1e013f90981f7138183e2fd4347110040cc987ec02270333526274308a06aa4a07707009fc013f92f030ea1e119fc7e21f1440eea5e079fcf8460700c9f073701c555405a683c47804fe542fe7a0384e4fb3f818043a7343c098079ce96b4143473b)
(k 7 10 0xba062380fb89d1dac260601c655403f602868e21802432f0032611f349a4e7e060caa92803dec08078147ba82f9376c8869a062fdd202268d776e9033f1020e038caa87f065d20e06011d2829f43473b15)))))
(br 117
(k 7 11 0x133787f4903064fe2c9fcbbb10bc040d7c0432f47016b04281f23fa02aa32de178d69f619115842f71859476b01035304d2cc2b590a26099066d752ab78976f89c7c4861ee5c021ee5c4e7e27e0c84b420185030707e21f1541584ec313851f35d0701c02ea3783e3e677804fc1fd00cbf4c9019db0a281d426df3f6a07ed1c04075be7c37e18983f3b0fee4fb852547274381)
(br 114
(k 6 9 0x64300c7f01aca0c23c480c4c242ddac03495908f76512c898383d75006f628ba87806ba7f5f0c72305e029743470c247ef1fc047f0c25e0fda3aedd88eb7590353)
(br 115
(k 8 12 0x17a882202322ec5e12fe3a8303b6137403765107c436116c04bc642f3745e02fea67a0c2ea4389176011f07130a6021383f9397a985084cba49f8801130870ff978f48013fa9979f8073fdd80e7f2f02412848ecba49fe8475310c74218e94cbc027bd49771d97610300d0610eec31511d049031d31d7c440e0491c030110c0f2e0191c23819edd87a2ae390c4707515323)
(k 8 13 0x9839fcd301f0e7e0201cb9647f2ab7819038b87a0cb7846ee0f4644323090490b751bc9f4943811d102409fe8892a87b786e07ecea62db0a17c82e163e0e2603df68f8c826861e14e04dc191d0f5fc2f13287e04cbc4ca3fca1ec640e248939a861e4090d051d9d440306409c765c172f030918643f48184c1c04d1eeca21145cbe0401618025e04d3c13015d8c23f92f03003452185801196f01f60c97885a88fe21862023fa10c64fe0311846027f23fd0979e8e90fd4182f834f37449514147534d)))))
(br 169
(br 146
(br 117
(k 8 12 0x4c6d7509c5109b6888db0a22ea8f62882d9fca4ac85e0a2209c3ceb0a6d96c046415b6ada8a30c5fdeba20f1c04079d41f31fb7882e1ebb6568ea0a1f8814052487aac802756f5b10a11873ae1822028f98119f3f2f278119e01508649c3d9b24e7e052f032c92b45d141fe49562ef72e1384e92c959031b40bea813116d45026da5b7b142c34b10f022207ab0c4c27ded80942060c826030ed3df645109840a0a5ecc3806110085ea64808f98d9413f0f5b2739)
(br 180
(k 6 11 0x779bcfc475379feb686f897b1307532b78bd760b0603c5e65050124603ab530f7662982801215b6ce1c1b5bd0b662056c48d09785e61ea0aeab22c94451026e60f507acd98011fab17)
(br 187
(k 7 11 0x2c8090581eb207d0b3a88ce30ccaa6972627d440121eac3b787079d566cc439450646b30a22f50a982f3f114e45d2eac2c8f611515688a1d5467cff524de2284f3e3e32aacb30f3913)
(k 8 13 0x3ab3f52ac3feb51475830abef08a28b88309b881371491c7242ef6040ee93c14e9179fcc7f56a604402a2ab1727156a68309803134920c27922887f562ef648805530b9380981a48a2055584f25ec3d6c93006ac32a98ca2ea26c8f7a60b8bebb1f36c82ea21ea1ec2ea2ca2627eb4be5909cbe598320c260f97b00139ab288ba58530a212278e2c84c76939a43e45f0f8826d2121662665ec3c7c05014e4cf1c89a4400d58b903060d605a7a8061e4fbaa0902752f055337))))
(br 161
(br 132
(k 7 10 0x1784d56a29ec974f1f902a020b669394ba7bd9747ec2d8089a8a08e9eb66c94dfdec4b9f883d74ec4716cb21c89d98134b23d5986ab0983123f7f48bc092848f560c53c4ce5341785e935a4fc29de9f3f12cd624afc9fb213391527)
(br 117
(k 6 10 0x4e3d85e4f5a3903f1274904e5e0a5dc284ed9391be264d0c43c4f9651d4c23a68cb59d85d0c4ec39251f11fd0897253d89c0aad25d360e9c9cfad273f0ecea50934a1c9273945)
(k 7 11 0x4d9814ce0ce3e776594b827cf3908a2d89e0fcf67972c8675b397b1328439135989e1ca6cee8b560e44c2cc9816394dc3679d0962f2693855bf92964135b7b164ab3bc279f05471beba5b13002275b05e0a18a69fc8271cad8980a8e9e760e45f56050bc3dc993ce5345907b6a98a69c89a298604b0c7f48e5d9645b39136753)))
(br 156
(k 7 11 0xfc5de513b05c9c450b8f83f13b19e8a3e08eb22e098283f13b228262e2a4f021384e76860bfc174708515191b54d3c428a879d8099d96411098ba28f8258472f56b3b0db7f1145150284dbcaa297662e16cca2e08a2a844c9ce4252c81e26368e2536b3b2cc0b420e5b45314ce4ec81599420ac3594575)
(k 8 13 0x10a26cf2e07d748a07c455a4f024b9448c8517a8442985445141f0789aab32938b8274ba10a2590f6709e0b4d116ac74a7c3853670f1339005423db3824c44cea61539450008a9b84b154d6e9c8b9f84e072028f9b640a9c8043c7e432d60050c15394f3b0e40150e5ca216dec656d391301fb1da1cb8e66551530e5659c230047cf63b4ed411f156e69e0ca829f65927391747019e937b3a7410c153e0c8107c04de0b61f07db4f66d92a1b38753d9f88ff47b1f89511308c511f06d23517b17d3))))
(br 163
(br 161
(br 117
(k 7 10 0x59164d366016542f1ac636a2e9eda686c41d93a189a269785517269c80a6b1f52564358e453492f24cfc0b768a08a6b117d175220b2e014ec0535a0805951767e27829d8c239550f908a966b40842bf3582a6874a59ac718fe96cbd4c3f811701)
(k 8 14 0x114bb6a011c903921c8b87b0f0e4742566cc7b0b28a9129ad8ee03d652212535d9308a120b83a124e0476f52f52da9808170e938a61d01bb1742e12424765c1d05d74e6ac00576442ed1c054c0e52e011fb4f10d2e3a51c5b7116d0c04ecb12c4028258806ec33c7a88ea1cd0728e9e124e0ef8f2eaa3a0a05e93561e88595020e5ec1c809145c971d090cb22004ecb13351c9c9e3a0a127762f094f6728a0e4fe405ddba43904e7f1f65e3fa13ba4272f4701534d))
(br 146
(k 8 12 0x8508b8881d107b921c8b88a28ea3a811050ba2a5ad8022ca288b06911a401771daa24887c9324cbe8021e1222f63e558915bb38b27a165f4655310a39015f4b931023a8fe90342b366da0ee3b8896cbc043be38293e251fc8911f02cbe03daa2245bc5e0938e36ba85a88093d178eb42409fcacd98e8429798a26fd1751b70a1645f6623220b2da0be8c0896b31d22f7d05244b35b490b9b445146d8447f437edc89b68f98506f6f13eb481d3b6de282de0b82ed296a63e90a394b05dac4417229d42539815b0115)
(br 126
(k 7 11 0x41812e95d8e82938048e922fe0ade109bc3d0fc864c5f0bd58ce2117c749db593c3add908e8280833829951c32a3808923bb689200b284bd85c05c7ec3d7b1f8639a4e1a5eccd1f9387a3282a24ce3e1e206c4ac0b048151267751d51)
(k 8 13 0x929a38310a14131090fe53c4147534d14c1843fb2222ada9809124511ab009b72facd981054d1cb2d610e0cb71d4f0df6e592390828598147f433a99060a8e4e017bc07e54ce4511277504217b30ce3d85530473b8505054a2229e817476701f3b0ff0861f3b470511398f012d844516055605d44b20116d45813d8749c4b0e9cd983b08a223e274317411453907c27bf87c45ec0e5ad0419485747c68b893839714f1d059f))))
(br 175
(br 161
(br 127
(k 7 10 0x1543ec2a8fded93c4d0982a7f11cf9392655aa82aab4989f65b013f907b56937d0ba49ad8089a8a26722a84b2613d35567f20287f3f937d09a052749a3802ef9aa728a37a83ab6022776115760a9359)
(k 8 14 0xe8b2936909e551d051640edd8e44f2aac8281565c7204938e84e2f56151ec1567c9c74b20b739e0482a8edd964140acb83a0aa4cfeec0559b912215074149c4909855272e074148eb20e813ab7b391f52f302a133b8149c93126f6120e8ec131dbdb485dab498882aafa7dec14e45d025ec4f188091d550e45eac2b2e3e8240ab21e1382e15451241324bb8242b2e02812055559d9))
(k 8 13 0x28e8ab22a7a1d4c0904eae24058339009b30b2d60a3a189ac43ca8b603563582a9bf88608a0a22428448514ca2227f23ad08a2267a0113b830547398f00575bb224fea3a604c7511d58271d3a82dd8045fc15d564230aacc750eb061dcf107923dd08fe761e13c8d4c14e404e3a42158b91a8cf8598ec485311a8e3813530142e6a873216507a97562582a9918460f47cdd58ae888220092c2da5b2a9c982237065b1110f0ba82344443d4d9654b05833955))
(k 7 10 0xa6ab166cdd5a61c92697851260fd8ed365ddc11f78ab26bdcbc8839b17526c2237c5b9b615307e2b022eeac29ddc9976974d77450303f66205144776409fc465e11429f68fbacda5c3a87d7449af94dec134089327a6893115d5345398f))))))
(br 82
(br 164
(br 202
(k 8 10 0x264d20069cde1042416e7051ac9235828de5882c14cf851c14409988599a98b133050271e0299f09e80c97a984cc2f50700f4e0bed3c140470854cc5b7129c2a0f760acb8180342c78096f28c880553010de9ea0653d4d2120525ca2a66607c143f16c1404852d9c8a600c263ead32e29a8b891e378c8052fb1c808de01830bd4220300801c7d723a98de42cb8bd4f35402851f53913071b)
(br 181
(k 6 10 0x1e96ade514b822a73d938250ee226783496d4f63f219e4baa3ee0e845aa3ee2128a7810fb14b4e12208f62f0d8f60d47e7050041f7514b84cf19890447e7275337)
(k 8 11 0x5381b4c1edf44c811514e7b0120c5b7b7105a5014a50923c321454c134a620a7a52fb017d1440469c24254182d2b88c7a5244f6320c81b4a620c81501a57d16d06d3018fa1b69c248305a571c92114a261ca969cab34d454a620480085d289bec481cc28047dc4e2990a011f713d28b136c4c9c1c010069436c4c9c1df402a0c2753073701f665515d80fbbb092131ec16952e9e3f208d44530ecb8cf2511c76ec723ee01d440e91cba9411391f711b)))
(br 176
(br 144
(k 6 10 0x18b86c52bf81e23287e818fc8008a888e42d82aae2efe066a125151f4e22e0610a033f11b7246cab179d1f702b088bce8f80884c6c11150755)
(br 84
(k 7 11 0x3fda84e8d83c798e21127a3139b31136a0145d12720f4e0ae710103018b4ced98aea10b8db12022ae748ce455c4802591c872d2018bd095588872036a2efe3ee001b57139009f28bdda4bf4914180239132fb0e2373f9044a7017d15c4ed41d541c4fa3e89c483852ed8220171177f224b31bfb4b359179d1f)
(k 8 13 0xd9182a992ca594e120396d1f706e0eaa1faa20a21b890701100b88bbf846b39d1f051e1173daed4e5518e023fd280d87e9280371146945ce47dc2886c5c0081859945c45ce400a728ea5177f1f708e0f4e004597d1644c1d56d428e3828a3c484880f6aa80108849446c1c0054752b8da96400b8a77b45dfc7d3c43df6aec3f200c0e12b3a718e023fd282518d08b313890d9c8fb8fe3f8e47dc4483d3da851890056a771673bda2e0021389071b1f0f1)))
(br 168
(br 144
(k 6 9 0x5fadaaa022363ee019341b393b1dc076d38aad68530851b771d1f70e45d1257a4d77033b0326aa14220e2a1d553f10530e4443ae29d1b0913b19551f)
(k 8 13 0x2a8fa806c04ef84e40eeb81d0053f5541dd71f58f302882c7d404ec030daaa019d8fa9f883ee52d3811334285fa0218a9c151129403063eaabae174da1e20b1b45736808fb82beb8bf40417e80b6aa869ab80eda027672d208d0a033f100608d3c404ef5c06c04ece451054856d6955b52048123224042cd624fb44cf980a16aa4e8db780650923711d1b064026d27d90201b15a83229b8f6aaa880ed31b55453112121bedfe123a469d112021feb7dc41c6ce4114086ea2145541b8901a51f))
(br 182
(br 144
(k 6 9 0x12463652bf8ee0d95677e106df4472798762eaad983a3612e20629c7815031b604f6ce45554230e2aa3b0101276261c44c0c3b9d1b07)
(br 194
(k 7 11 0xa51da4e76ad855116dae813d3528a2231b69390e63c07a9e27615414b13d715109c1b39b306db6448cdc43b8443e41206c24a29e2089dcd30db4afa9d808c82884e274c1d871091643e624045b012e19f3ed0251c0bd594092f900f684da4e46c7d2cc5ea111c44c3487c80c485b69395507)
(k 8 12 0x1903d38e406c8dc4337f0bc0c6d848021f23217ab6d923307270150d8360a76020288c1c9da8c7800dfce4ec324e404130d8134a590327710a3a60460213cbdce4ec510cbda1339271b1440a87e9c86eb2aa0e1124e1caa8ec0406ce4ec04c6ce404d29640c9dc4118cc9c01046364f393b8f113a60045b393b08c6d0fe9f426724e3608c04a25916c3fa7d164365b133955074f100e00f6c7980087c8c801ed099454ae244839c93b4fa133f11b07270f169)))
(br 180
(br 204
(k 6 11 0x1f9d1b0703e3b190102fa702026c6f7c22e22e3e044fc4a517273901f46c5f7c224e2c6ecb2973b0326c020466c23fcee24047d42c4bd3c49cb29755)
(k 8 11 0x769d8f002769d1906c1c1cb894e3b190383b4ec793a009d8c8360e3e9e20e69c890d8f8b5d7002320d838f9d858018e45c9c1dc1b07033f13b0a6323f2e044e4390e6763cd32cc6c64008d8380d83e9828eb9d8061b27410552f0d87e89d038de9851172a83200838da08fa7883207007df089397f9a60c81c6c7c3c57c0031d2735ced3c6d403aa8110e80cfc46f2883203ae761604d033f13b01d565c01005172a889c8330e45c447611cec780214c6c7464330a22fa61b002138955071fe1))
(k 8 13 0x97055a4ec1880b4c5101869a104db46c1a55cb6621454e0489b4e992e2d9b5a46c04ec1c08e0ab508e5dc40c0db6ce12389b2e760225d4dc46434aa827b8feb49d83b694bc789fa2980d918e8045c7c0da9cb876030ed6dc91d8091216c04ec4da5c42516c362e004013b3687623da044022e00e480097fa789d8fe8aa1b136915400ad823da2e3e09870adaa8a8ca6b248ca2a00a987e23b131b97073927))))))
(br 202
(br 90
(br 158
(k 7 13 0x218d24e32022192f3b1e598119d8f13dc0c6d1b4525cb325805c7c175c4b113f23c788a0607eaf4c59ad812b36d0462201098f827971d1b7105415b30985305114175605ee9eae54b153f10d1c1fcbc8e0a1ec5301573fd583f4515030a72fa5d581627a604db45f372382f717d0443bdb3151b07)
(k 7 10 0x450a70bc70554e8a0fc542f7a74301114050fc5447a7432707f0aeb8023e8a0ab841b05de8a7bd4103a15250597b809a7124120a8e877607b7ff29d3dc0d15640754cf42b875240c194784607660e8ae1d2083b7a7a2493c5ca411eef51c143723886c71d086c71dbd1b97))
(br 122
(k 8 14 0x11c59b319006ba0e1cb1c622f700cf63963f2b482c841576991c06241c3223f94449541d05758e3e039bc01c4c0bcabdbb00c075559394df8e004d38e72160080e721c9e86aa7ba087e0b04e9a825e02a829ef762582c27b93a085f225a0978b67eb2068a073ca1615c0b6f0478299f3dd8e7940705824737a8e008651e01eec0c1e8082602a3dd800b946fce31476f334143)
(br 66
(br 110
(k 7 13 0x19018480839537f0e41c1c8b918391b0027b071c8b8f8066ad010fa98faad71c72160a809ce556060e4784e060a2e064240a3292465db1243ec0524df838dcb80239016a67a0140911044260e72360a8920b9ca7981c888964e2e5e13ac81a28191b00a071b830de0e2606c14474bf08a87211d44de661b5343)
(k 7 11 0x3914c3b8e3e038665c379458e0d9c8f84e6f2042aa206c5c0315bb03706530a89fa2e728a06e1d23a98d85d99f38bbbf1b15433f02d9741d54391b1f005035d0360e0d8140dee5c050140c6f0dc05038a9c8ba06368ab21c82c3908c6f071c8d80717511fd3))
(k 8 12 0x22b4c311178423f0cb83de1015c28e869a065ec030029ee720ae5febea4d7b450150e8feac7848e867e0842e8e024e46c70a386f190136f317ba29c8dac886008652102c5c150bf39cc780e4563869710159f36507015e771055bcd14e46cfc7c0b5e83205f51f2f97b2e83ac859008b232390771c7c0ee3859f81447dec642ba5c2c8040157891c8fbd8590b0fa5d741c1d175a472b78151c4747d5daa2391f0dae60c8a805191d97c7e155))))
(br 58
(br 122
(br 158
(k 7 11 0x1a647b5252c8320ba24aae21283848e2b523c1e255b774da48c11c36d45969b30bae2015c48c3695c36cc470955c1c2c47058ae1281f9130b6d89430347a0682f0f12c824570b7ff03096be60346eda83a58ba128208974da1b5bcc11b5570b5545)
(k 8 11 0x9034501b02030708909c72184486a1ab912219885d1fb172ad541c04598c84480ab8cd0c059125a98a386913a605504099905aa83b782a838f80713028580915512160e1a0491e01cd88d0439898142d141539c943d0b034950cc7ec0433b54743bb23cb1598571ff06e577ff3f12c125e8a06b20896d690fe382f358571ec4b105847091f1014ef2a0244e24050586b37093343a5))
(br 146
(k 8 10 0xf9745c5d011e11f91f7b710f606e5c75c42bbd838f0ae95c5d140c4bb4c454bde97e97c2ad5c7d6a971dc701f4b8e938be2885f2e3b8e1447dec41855ec2bf08722fd25db6ffe7e2e8a320e5b41ca28a8396d418722a5fa1a672260c8136d12eace455ec1ca782a4127dcaf84b514b83e975d26c25c4a88bb2ef64da28ab1109827136d2ada655a7a59564f12c27a66e04f7ff273f15391707)
(br 186
(br 164
(k 6 9 0x1cb689932d1278a80a4d1360c02a7b4c9a261993c54940280a26153701d627734e0c3e45281c4c5721db7b10277331d)
(k 8 13 0x803060d2c2260bf92d202da17f92e4513324d35b017b12e363ae2005ec3a457f02272818f12e453304a4d88936f68aae598ae129112966234b8e8592ff22992779707d4154f32cb4bdb88183945036b21d010225fe45045a5ec1fcbfcd21f7b0f9214b14b8182a3d8fd8f6d202e208a04135ec84b2152cc0a2e02598020fbd8d8eed8c80fd8b8080c5904c940ca363f20fb0474465db3f27b4c5ce44483edb278b8131b453915c264b8a87ff4559037b07))
(br 194
(k 7 11 0x8621a387f4ebd8517f1706b61d9bfac8687e5f13b2e397b0f60a2744ea59fa2d9ac802814e8db22839c8bc78337b25443330b8ad2816c7ec13690447e5edc58e2c8137b36cb609845145ce41c593d85d7b1d1901b2e2c8ca73661cf6c329cc78725fab239d1b)
(k 8 11 0x6c130a80838392ff0e5a40715c360b8283a41ab03977b0be1d394be38152fd14a39132945494394bbd8750c970a5130a928750c0540c940a81aca2886a50fe0ab322ac8060fc0ecc071b0266e9b05977b1f90250b838fc80d808c92e0605494be28a5c5c1c7ec4e91a0417034502a5fa1344c2a4a4b8cc750c018a20fda02eca067d06c1e5dec25c0c97431314bda2c46eec07d8dcbce8a297170d2b)))))
(br 214
(br 122
(br 164
(k 7 13 0x9100b0f127904f4bd4701004640e325126d04d6c4f1501a501d2a00a280f12953ee57a23a0999b8410137a8f760220a0f534a789e4705b5d2b8804e241c1a7201ca6821e878b784b099342a020d055620b33a531)
(k 7 10 0x175662302d15c40cec4345d59ac43923710b258979b84600802466e00a866d5c597145030035d072aa03457d114b239711900f1208b8184dac8884f26d06ec534dac81a2831010315f50fd80e980faa79aa6d4155453905559078dc88e11dc4fa177a0227139171c5543ea584c55a59bc268f1282259bc0952d048e0b39310d07))
(k 8 13 0x59000845c435fc011444b590d071706c2282acc3f659916f40c17064e23a9a4e6385cc701a2e0f7a02582be8c820ab828540d15655401de80960afa320a81acaa802d2afe3814b6e2a04c2b6edf609856f47ec950c0a615c94481507a125013887c00af91554e53c430260e1a02d0c0b51006070d97ad0158f10f104f43154100d07132040352868ade92832031fc357c071040c810825e068a2946d8acb818189045695fc345c389746438818a6661b431d2b))
(br 226
(br 34
(br 122
(k 6 10 0x6908c026914b6212808681a3c528fa80f10b39c7224aa239c4fa3702c36ec553d82e554486ac85969059c838332713c448fabe840816fcccde940702c3347711bdd816893943)
(br 90
(k 5 9 0x2a86170e2863a00a86f74a0189d7b07b71034e8e8d8099bbd874165c0b93fcf034559)
(k 8 13 0x70740a818bcb90c7b004530a81b8836157d02a020a819ba29f88a1c46c1b4d0a84c1ca5c6e75ec388d8e8071b59011397127514409b8113971034733b1e04d02b204c6da6720e2e3e12e39450728a2e05c2a0ef61d3f18eda1141c541f5741c7139170530acd92ee20ef7c206dc40155d140c7d2f43ddfdc9b83acaa829b891430c62ae2a1afe03a3615bb074f60d9703015330d9b8708c415b97b0ecbb8a181b253d94c97129ec54514b8b8381d2282a1880f7236f60d979d2b)))
(br 46
(k 8 12 0x3a038b9148610c4c2e2746c1cb88720e2e9a0345c8a1b591f097070683b8e00d4c3d9240c540317453f18e0b8ca2a0f360f6ba0605c7ce5c78426d5c0571450dce20eb2aa01c00838f809032763c490d8141e5dec014765f1c97007ae4a27bde9369d0073b2ef62a8f65ea7b9739e06b28a075f402899b83a06c4e5c0a928261504d060af74ae2869e1120ef60681a4485c62721e2d20027d38c4a741ca5c71f14c0e44be94a2c4264e011637200dfd2999b88e390e632adce612420037e0a094fa57143a7)
(br 90
(k 6 9 0x9032763c490983cbbd83e1c4ee3b2f8e0186c0a150064b76970ab6eb28a4b8a70a838f74afa2f40553a0dda5c1553d29b80a814940f147bb0077b13977143)
(k 7 10 0x5c2280e363eb216e8ab23d8b2da5700f2e2bc2aa05d045902e3e837201c358e05d057a721637a940727034072ff0f40b1718b49c8788310f120838a3dddea1d38013d83e4f1e5d8177f1f0d02c7b6f07c160dbb07c9c1c3d8189d7b8f0aa0aafd3a36f60e0b8317b0b818b91b0c41541179d0d970c40da081bbd0bbb0626614d04e2311b97432b))))
(br 46
(br 250
(br 122
(k 7 10 0x44838077b03c407310d01e3af8ed2004892aae9121a0e00a971c7c01df433371fb1c80a80be8666f4a86012f6062a86e25a746eb207be1b80803004daaa9e721c8b30d9d265660579d329609039b45)
(k 8 12 0x5037b0360e98a1a684ebd8997c28838b84e8dbd80e2e9a2286d647c0771c077b9704c2a52805f402899ba18039c813077b970067e2393b47e21f8a0bda283a7b02b7a1d3dbe8051337432731c0e064040fb66382e5f2c83cd8be2c854bf722597d04dc59e3916747d3c3d8080b84f3901565ed5d140c0ef092e5f0ea7e38150105c2a02aca28c813570a897ab0a9ff877170a82ada0b9a626590cb2e2bb6fa0037325d5a987d73172c845e11f8f61703159b001173f17a729e069277b0359370755))
(k 8 12 0xa4103977b63805c0dec051d971ed1400503597b4521a093962166e41e258afab48a506f4a3f6273f006e7892878a648e6212447313344a0a18391fc7864844da864e011664b41279c9e85e390e73c025c73cdc05408345409a98994b5994201237d570345a70058e008c81f8ee38598ed21c40c332e09e0493e9dc4e41b8b2bae253839a72c88ab45916425ed5c0c2bb8815e317a0ca7397d194555))
(br 122
(k 7 10 0x6389d62054c50c035059e0f1451145c8d2621e220a3a193b7822859eb4c43229881634dc51edfe454f1c44d0b21836b3cf49ccf554541390e4571044c2a8a225050eec0359ac42581837033f03212c3337b903cf554559)
(k 7 12 0x281cbb1c2dc6da58e2539005c3545ee3cc1dbb0074c50c6d4c7b0b86cb95812e9e61ba88da9bd839450e65c5c0a6067e7b1ca2ac80ccb8e8fe06e0a072e0067f72b2f61ed2e06deda5c45caca29ca7831430b8031446d4dec1b1d2b27176192b072f60e51402a32728b9e2e4b8e9f815970a2f632c7e100ae22cd2ee2022bae259aba28183a7d195955)))))))))
(br 181
(br 164
(br 186
(br 111
(k 7 10 0x179bd040140423610fb084a613db05400a7aa9dfc68a611d4c2a088ec680247ca98c17a9242a3e2c25a7e0b58c2d610924224978c2630fb1bc2623db0a25a7a6200c050142f580ef0888891d4fd07c4b58461054a60216dbe4de64fb11194f50f00c88d3d4447447828a91a261875d7a3f18c1f1618d2d4f)
(k 7 12 0x454f49150922a9a46d3807e904147dc63453f02a8a0ac381f72f507dd84154fb0fb0821229d581443e580a8299a7064870115bf0fe1dab074140b495625e21da634553c4fb37c9f6630114d855c0c136fd16515326482249621e9e1094f8414f45314c4109a72c40f27a0828a6469041429df81f71ba084d3cff817fec47c5ec308f88fb849378a9620a5ffc22d47))
(br 144
(k 6 8 0x9ac309a5a7a14c5a1e361693f5c618a8a60e968da081e14c5a1e361240c54c40a8294c378a8820bc22d47)
(br 179
(k 8 13 0x50220b8e029288506cfc94b46f134360e9f8f68e0a4201e58a782a38de23a786f42848143c6c4c0342841476f0827a1b0570f93d8943d1c140b03ec824685a681f641058288e0f16a346cfd4c292fd0f1a04a820a5e3786546b8c5ee1e4f07c44a820a362341ede4682a38370417f5cb46df828825ddf9441b22c6b29bcfc542517b80a82311e8c68d589ba052685824fc5f84a123e207ca544b3fe2c4178e251fb47a7)
(k 7 10 0x5380ca08c43c6c20a98321e0484aa74e8e06d3dc5f22f729c1305410bf04a0929f809a70d6160a168fba380a20b942a04d382607795ac151c2d1b6fdf2040a298559402c3c0985a0a9818a69567e165a7a076345a1e83a8f0491878d9c24097aa61341054815309c684a42815ec05032cade0da4f087825d70f809a9efa692a0128125e53fd3f2d4751))))
(br 168
(k 8 12 0x28068a0a68914cc5368506460740c572ac7443d5aa9ae36471a6a874c60746c0d8ea691b7822044fc5aec612ac65a1d2351005191d06b888d8e9185a026ac11046ac8c4588828e822d0865240a2a072e418540583b1a36153fd054a401c6c2a6201c6cb1238a8880ea21084e25bc28b195c3f0441e089f8d8e80446c24745a0bc6d4d348c018481c227108e13134e0593c823f0851c2c53d5168e220851d4457710501)
(br 180
(k 8 11 0x146141cb412e288fa3828539785191d022fe5a8619b185447cb48c9525430d3ee6c45fc6b8c838238d34c11b7c8f75ed42577d55a42f327da14323e5ac61388d5111e1916a88fa3813c283aa807022de12134d10a26a3a7022c446e20bc141da7119166c292c43f107b511b62d24e53814057f0448b2707014bf1b230572f7411075d156404476ac0ea09541471af90a0e05159703)
(br 188
(k 7 12 0x32b5002327f002060173f41057f2904ec6008189a00a795465a5ec2688e479f82bf80511e7ea21ea144fcdc8cbd03fcfc9a0200f24289b918625507410a887f854fc8e031a268ab1a419f89a09dbe150651e7fac67efe2341b126acfd8c8c8d0c5344d134ff451153f01690473602cfda609f7031f360658f3fe53fd51054df626c489a09e98210ff11fca7fa153f51011f2d)
(br 192
(k 7 12 0x13de2d2e18c0219050d8573f6b89a9ee01564074142a2e7e0494c29eb8b23f62e6787ed3dd350402ab9ae0a8fda7ba783f6048c650e7f6eb8825913d7a41274f7a7034535c319f880711a7bebad42684d1d3f4f7010b10a3f0301f97ca6808fdb49af2e0d3512f90da363d27bebb1874470874c698f7b4be44d2246c07a8a3821513f4f7011f2d)
(k 7 12 0xaeb8180153ec3582ede781bd83e5a4b98c060087c6401b018d0062cbfd2e324e3b45111caa021f23e5a1439e0a00b43361251a9ee50ebcb88ded29d1a9ee4e0fc4f08c12825e29846352fda3091a02974f71f103451d))))))
(br 169
(br 146
(br 180
(k 8 14 0x3e598881706c4c7c32cc8cb674e0226dcc5591814444f58508d1fe42a7b8082301002a30abf20896602165085ebbe8526c4436c7f836460dc280b4817aefd5a85b636cbccb3892cdc48f96fafc5fa1befe61307d9fe8df1f2df2db51011f2d29c8522f7c538a444655101194e146b4a2c524e2a21c174e09d6c5407a80211878b59b381027dafc87d8118f508a6154fbbf9b0a42971010024288e85be4ae0043c016fd3c78408c780635a4598b04c011503d4e15bf2927049ab170990a01159703)
(br 168
(k 8 12 0x1e3f14eac0a1fd3854832cd334e1500d06369c69c2abf2118141fdf538d02aca2f9098a6134fb0f6d5153104e25bc6d0acb815b306d13b31b69c2c08b69c46c7b0e626da9f607defb4e40275a08f68fc88131f0ff58c8f91fe9a413ad116d046a6137b510554e13edbe43e5704c37a70362712298362aa22984c43948a9897ab481f710541f6f90555e87b40a94cda0c57f563fdae07e18879b97a94ec613ece5b4d50365ea6d6ac7fb5cbf43ec2997a94ec606d44391115bf14c1115570f901)
(k 6 9 0xb834edad8a97f800a146c011bd0a2a27bab46d7c43cb417ab982a6dad819c27ff0b6721ed2054268209efa14137304cdb1503cf7b)))
(br 161
(br 180
(k 8 13 0xa1712182a2347c5a61f6014521ea70fd80514a08521e22d397a36fe6c2344dbec1fb02c53968d7114e4a2986e150c041245c0a1245c522a014522a00a491fb5fb174d4106c8e1f2e358d622c32cc0a02b5a385e4903d1a1f6208d6e32487df8dac81bdf2ac0cef8da48008df3898491b06ca4540dd080ad8948868d0a9ec6f7c3ec1167e21e4ba0a345c8753854a4508bc19df054a6021e2485c9b478ac68ddf8974589f63f18d175727)
(br 164
(k 7 12 0x561427ad855ee5c0ca522aa72f503120948fc554e5f602fb29150bee9cbd407e454265f6b6f617e2a370a14e3f6b6633ae1494042990e1b152f514fbec6538820fc046c56fcae0953fe1b98da69c63131f4966514e5ea85bf0937e29bb0bd41f24f717f87c4478053dda6346a806c40cb4ad8193f1252f154f27)
(k 8 12 0x56173c568d934ad33c6c0a9e0d9345c1c9a55adf257152702f56152c813474f06c3c429881e4ed20ca09aad25345c590c41fbcb134f036e61f9ef62140216428023f6d21347ec0150a9e9efaf2e09a3f632709e4e2799f4fdbae4b9644f74f1669c7ed1453a7b81041e9ef439f0a1344d172ce9ca64289988089e279482b2e13d3dd1420826458aa7af986f9df4fd2ff09a57e515c1900b7c878321bdc3e413ccbddbdd3ef542db7b93dc053da49ce4940474fb2f5394bbd8260365eaa6153101c7)))
(br 126
(k 7 12 0x9c48f809aa1461485276ab7c84e5fe0da9f5c118d97cab0d832b487a88b84bdd025a4160c774a69c04510f8a44bdd1aa8502c7d43c3980a143cc6ab1873090136e1795a44ce41b18cb43f1c83e5a1e12ce401378daf8534e0a4a26f010d5254f3145cce44f1c53aec23516945802511f02c3e3780800b996918d8de1b288de01a7295d)
(br 171
(k 7 11 0x5fe1e4f1b392280f278dbd8047b51c2ff17a8fc8ed91d73903e2251106153f3101c70d72707d1e0402ba011428d89cb8155b054fc2d89a9c132cc7b055b4f47044da8521454a642898d9c8a6299022a134fb21402c2f58660c11994bd40aa78884c6c9c0f539069e298541502c19f83f2e888142fb851b0143)
(br 186
(k 7 12 0x26d696808008b84e348204da43c1ba984d3ce4214c65fe721a4692ff39012500cb7c8bde35ae027b5d14c00df8a8bd5f102a00a9dfc682a5309a0a68d60c9b6f4ca358082dbd064daca428ca5ea02004092f336a7a9f44c7d423044025a16df49959a153d4eb2f313db0830ab7c8dc06fc3cbd248650f08cc77b065999454392486d4939a7a8da637d134f43)
(k 7 11 0x5807a08c53c029ee078be4287ecbfda9fae724a0976b55ce8798c020263f238eb879143497c1f3a153f39c70da018d0dedaab0deb30f1953c045485208df00801692fd1f50e402dfdb0f37c7d014f1343))))))
(br 175
(br 161
(br 144
(k 7 11 0x174709390462474f1ec391317c5d2c5ef8412521e591247f12422bbc22483fe491d0904e3a5d5f09cb6ac24988a8ba7b1ecba348787b5b0ea7be8b61d0221ebabe13c730f7b04cb23487ae813919ed3c742442928723f1214c29ee2357c6b4cf4f0828d4f74d272d1b)
(br 102
(k 5 7 0x3489a025359e7e8a9500a46010151c22962238d0fb08a0105002617323bf1b5d)
(k 8 12 0x5fd3ae8228e974276c4512a54ba359d617dadbda1828ba1317e0a291f8a83f4321da6bb4ed23484d054fc950cb41b39c244f2ba58251d2b9740fb73a685a98555d14c1694cbed0c5334ca8d234ca88e159b5d010d2ba08ddc1b02b5a8a7f06c8d4c749e34691399e53a7b84f72713dc3f64a3a8a0534e358a535fc03d7e46c29349e91914299189a0a0fd9a69c5202ba048690529ca882208fb8be494150b5ac3f6906dc215530143bb1164e0c26f353028261427f6938a714d049faa27ad4539)))
(br 146
(k 7 11 0x485973d8e4288f8022146c912dd98fcb8b3008fae96966230222d1f1485a530b6cc29118d85ddba78d01057016d05b660276723da3e723698c011d0232208814742353003125a3ea297c7)
(k 8 11 0xd2421452eb6a602074d2be114741435919925b01537f25cb4348b65ce4224898d014be38222d82a5d0c13d14741160f84d28648923b61134e39c823454b9a43480a5cb46318c1ddf16c842a530119271b08553168471197430458e214bfc6a82eb8c7d708f3cf214bff8468b586c9e0a8e2286731e3f8b44616a898e348171084d447cb40400b48a406c8ca21e2d1f39d3)))
(br 163
(br 186
(br 164
(k 7 10 0x5994c5720d8c83470502127828e80b4e02356051cc829b7ea62354c531cd7e0adf202ab9023d8fc058d694f150304fa711c8414992390445e1533d1457e0747c48f3da3a7a83a120e854141d20805150ea79b63d88802d21efa14401bf0f21405018d531b)
(k 7 12 0xd144500da58c5397f8db290a4279f89e362ad2720204de52789a3f06e34b5a58c29135a45a032a1fe34818b13495a70530321453950a65ef5a371e636d54db1b2ff8d1dc4f209e9562c04742d05a7e21474f5d1b6a29005b6818b01e9a036020ff4296f901030f7b00115038d695d0119139176145d1160b220634815695500a3a2d299e83a378a70a1e4d1b0197))
(k 8 12 0x1bca2390ba14bd908a2952e8b87a10a686c10b4a89681229a70103487cb65442a9a1a8a5c8522885531ed0a0a86731e3490c5d450348dd8ae915640a6829ee8a7205505ae4300a3b8e2b5dd1410a0bb677415d9734d1a6fb0a4a71094c2abf64a1ec3a7e0243d4f74f126382a4a0e9ee54c41ec14840487a9ee9c0fdcc129f906fc1454255343010310a0148cb9ec10b1e3e7b5136cd25991e60b0f90a3fd69512d01952cc08c88ed117b510b30288bbcb83a1506c2ade44836ed511f054a411a701c755))
(k 7 11 0xa686d3063510231f21c9bf6c7fa038eaa8f0913b82a530155c7478024bc780a008a808eacc4054f1c1723439ab02a98a60b828a9da29929769d140e6c1c8690f089de5f1cc71ce98c7395888c2d174ef8f2e2e9f49b53408ab9b156cf4118cbbba281808d997440d9cacd808d586c9a46b3390362216d98771ecba2236463d808b5a820fab115d03978f9d))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 4) 279 (0x440008180000000000000000000000000000000, 0x10842410400000000000000000000000000000) :=
  (br 161
(br 151
(br 117
(br 111
(k 6 10 0x190293ad815f1b7e86438f0ea41ac3363ac0b02199117e7a2fd320a4238c6105d2bd64e128ed0cfc4b3e82a38e34b2b01)
(k 8 11 0x3f99ad06e88d12115642184c53276184f45e2c0405c04a3d101ad48bc58fb9e868a18d59c7ee09e2c5cad040684fb0d4d2124406b8e6ca90be31930dd14fb2b26c3f0684a9fd4986210d4fbd11c7db2332e60c2632a470fdd2a549e45cac0c98449244020a1fa3fe19cfe4005bc78c64910082be84a9f8ac1f7c649c3990055a0d64c01ab3f204020a42b6034190081ef923b3f0767e1fcc59028e0a42004910fe406b44f0507e02c3167a01ee4d86e49085f30cc64d9d2a0084941c5172b25))
(br 101
(br 111
(k 7 10 0x2453656488869b3c9c662023ae148f526f9c7feeb77066473d1c254c43b27010eddc17653989ff9dca8013135914d012a7e77d64e75a7ec0a5f6023ac06443087f52c3107f72cbf473f9f58952fb1a9924a0fc654ec37983d3d40f2f2586b0fe7613ff77a3)
(br 84
(k 7 12 0x170295c2501655fc219d80fb9896caa69164d06a9f6771297b88e4d1f71352c1fbf93656a4ab278fdcce2ac0a997f26ca8680843e6ad1c170d7566d82cabf88b0354e632a9b2201b2235646b6ac1f889644ee7637a894134b407ada2559340f9250ab57a702f57314d3b77950358bab15af225c517a3)
(k 7 11 0x2c583f5314d0ce1e4d991462e0a9ab178b238fba0811e2c5c25b08353eac4727828a317c5250079a5d5a398a2fa542f56ae1326a7655815332a628bd1851ea82d539897ca851989a842990093ff00c287fec2a731953b4d77)))
(br 125
(k 7 11 0x4fd8a0501c1f317808d824958dcc89302531930595818c982e0685e292a7835010941e2c4dfc3085f73214944c06b996c0d25219305f80ad8b430c292958d8d1345cc015b2101a1e16efcac6e668c6880484009086b86b6458c21253ecc31786429a29b0d21730d4310689b0c2c2498b0c0581a85312d2b1b4d)
(br 85
(k 7 14 0xca424c899120fdac7757004010d689222b43f43e23b011ac26ee7fb46432600dd1a31dd5c27147700af8cd75a5e6d1a30996bdb7f9111c0c9ad2d6c770d5de0bcc03236fd627de8d190d580990d18d8362653c4d162d82c00d18d9090210c6c7c4279dc373206e64166a00a19d83bf3956967f118913c3f0d9d6279ffbbf382c3b9d86b5b7b0a9210ff258b954705)
(br 77
(k 8 12 0xfed34363b824345acee138a1dc7786094d017a7a92c12ee22549dcc20fc8256d7a35603dc445487b9328b13c161ac3a226ae0ee8f4e026ee0b311dc771de8d19461ef320b622d17916e2c4ca2c1609770164ba347560130731472145fb7ebbd18d80cbaca8d6193508b476b0795b11688c8797589730d80e0387c92b160ff25e22f2a30ea623acc9dbba690823ea8fe1a06c0f721a377077a3939d946360fd62562c4204c1e9ea44f4889352182575958b471105)
(k 8 13 0x36253451d5801570fc3b0b3b8968e4c21a6794013110ad6ee9a420244c079891dbb84a684d2c03dad1c149114e054710d353d412834075b2bc980d730eddd34c43ba684a02bb9798774d0924489251261a057716f26055b4b7921077094d11c0f725130a347ab01b56a79901af22d9884a219dd1c992a3b8687ba71dc343e491790efbf461de14ed3487443d40fec4c36960efa34e1969e641284ba29653ab8253f1e44b4e19427be250da3930d9089506c3d168e1082602d2b16d621471105e7))))))
(br 123
(br 101
(br 110
(k 8 11 0x62f65e4b0b264623d9e42cec28cec2c5485c58160342d3c168293a370d02e9f9eeca7002c20042e9c1a1ea39c36ecc6541a9885dca87fe738fe9ac7dbb831950953b9db54c4d43ec5df3977173e01ef66a0bdceef2a05e628b353f903ff35bb130baf26479b90ef350b8b14e9eeb5128267912c166e184d4ec3d4c4a7094c453989a94f2a73cf8a7314f8312f2f729c795f1e70bbb45)
(k 8 12 0x3ca28632afe3703ca5e58b94b0843c2eac078dc2c4c3138c5c45b91762e17b8cc52c54ac1179c9f21003c62e2a0041f8bbfd58bb1facf81e662006ac5caf325c4250121153f9005520bdd8846b27816420a13edca30b1461666dcadc5eade41ce3161953707f61613c9476afbb0c53e18ca8d43cdfc0590d189c59ce2107e76e3079988434602cc40b0f37f0fc3d85a79b827792d9ceee0ef9d1f6139f146423f70b0f99))
(br 81
(br 117
(k 7 11 0x8a9f4d00125430f6794aad8c28a15e9a6a5783929884b12497745c097ba4d110bdc96027f22492c7f44b005532b1b3f164d857838895e950bcd95e950b809288d27a87ee9612a79ad3f7e3313a41fac5175b0498b4692c07e331452b)
(br 149
(k 6 9 0x11639b8cc52c18a289b45a309028775184e284531258869f8b13e35af02c073104a626a18b167d142534a908a5ea617712b52070c4354d27f1517541aa28fdc0b950137)
(k 8 12 0x10bcadc784b1fd1ffea80921770a7dd5714fbafe12cc4128d6dc4b314511231dd0b15fbb3e9a0123ca5d48094d45d51ba967f8f493fb057a6839fc278c5352f74426289f05de9ac0d5798a6848ae55976ab7913fa413269889aab8b4b3fa4807fc5ee83ce28f317bafe6eab89f0927c1716096621fa1891407af9f0c516bb0bdd4de71109b458f3b84abbf389b7e47abcaf7707dd9d)))
(br 76
(br 117
(k 8 11 0x22c1ff3980f5f107fedc352c4587fc94fc5f9f89317ba17880fc607fe4d16926e2792c1ac454b9312c92766a2583c5a681360765dd454f1bbc64935c58076500e1f6d649c308f5070f219901c4b711ac21734fb0bc4414938ce69624cd40d3f7db0070fb990b97d80387d878429eb16b612eecaf3522c9642007242eaf07250824f8d0850256d186b2b26125fc07258b0955a12c5936077f4b452b)
(br 105
(k 8 11 0x618ca164b0070984a692c1ff19949626a9de44f2589e887a8a33f03f57f3f990579fd84e7b077f138b0fc974e29d2c076508a0e261141b6a06abcd425994268a0e2229d2caf1d83f5aa29d141d94fed379c0941d346e130df8c8b08ba2ae5f8d14da283a6b2ce85b75c787f6e21abb8562543495453ba6da8d557258dc334beefe20ff0b39c961fa9a4a4592d94034d74447bfc8f2953b3fb7f49)
(k 8 12 0x4d1148f229a8fde641de678c779309093114ef4fa27ee6e07d91e45d11303bb0abf388aa3230fdd241fba488a22ab88b46465601cf3a2254043f7770941fd6145233707f7ce27a4898130f529f9c1df44d4498ed14fed24094d514458b234d4b00f8b27a48519296ecd0f8be714e3ba8c6e939604f9c3d8367c3ce8947d6ee921f322580b3ca5946266583f41fe585a79e8812db8fc37a74be7077689b8eeaea3cb00d3be8d197e4b5b250f64a16dec2ccb770f499321)))
(br 86
(br 117
(k 6 11 0xf3fce358d68b1aefc071fc86a07d7e7c39924c49a4e1822d5dca2c0f3936b2595932316dd328a61d793c138398aca5d928498bab17dd0352f14f3719665adc964cab8b21)
(k 8 14 0x1de548a5624cacbf73cce18abe349848dc44959765d83fcac6f260710f5ab45c4a6a581635cc81635cca480b4c8fef38286ec528c6e1942f144cf2b14443d4c53155d4609bcaa3c362a2d9462aba8cb705a69286a2283b444cf2a2d8a7f6ffce2adc47f110dd47a238946dbd11f3147567fe28e54a31718a8aa93888ab80bc7ab934270e3172afe7f6920b97ee795126aca313e95e74d251152a05f455c68a2d1b2ceee81ba8c94519a87c9825c5877d1a349ab21))
(k 8 13 0x711454aa6f3828d5490fec4b07e7dd8b12a0f308a47aa561be282ef2cde564c6583fe543543fe54d59f454d01a88bbf6926e7d71162e49a788b0fd6b13c1fcef332045d5232b0be4233703f749cb2b930a7e795124a7e702c8d140b894d4b096561cfcaa31e43d26641ce174e9651a4c9908af39d5f3a9a2255e2bf84c52bc3fc2f9d3594a74bdd09e03e66bc2313d40e7faf2b6513456965b8842587e85b070fb05d04ac2796c3f53e3887dccb581e4ffd863c571ce6fae08b1e61572acffde74427a958dce799714915c3)))))
(br 88
(br 179
(br 156
(k 7 11 0x150d52a0a8b628151b2548e0a18454a91f11165e37450366ece028bc6e1f9facaa683e207e6f821b8bbe315fc1563ef2b162a0f454138382a38352707dc9fb2a9b5e0cd05170f234bfa4aeba781fb0fbca83f6e9173f0fc0fbca8283dcd468951f73f158b017d70f2783f6d73fc51d64226c5e070dc901ebc9b38b545e3795062e94f07f3ce0dc68d6e90b37674d25)
(br 188
(k 8 12 0x1262724c36564986cdc085f47b563a4fa1622dbfc9c140c784f4fa368e0253167930f417738fae70b47057f0253c95f167b5604f109a23ffe76ff25470529c10918ee5b1febed7831239192c9ab9ba0511c1289ee764263a21f8161f9fa9d86e87f9f8c4959c3f5168174e096a45e8582d7c8310b1f9788a73105f09ea6807ee3cfb60b9da7e862268ad1a8f6a1f8e7db47a90fd43f173747a270ecc41f8fe95ad89a2b22cf41da7e8930ffa93f189287d8313f50fd57c499f81e2be4dad4c4941fc58ba284d9e885348d2b1b15)
(br 164
(k 7 12 0x5586c6700a094869df47a6706a53929ff8ff40e365fa6e1dc84029d8f46c0ec6c188586c97ad9d340b92ab82e17d8d4053b11c7dd040524c321f815bfc840cc28159c1fa38ac851fc58b9287e10a0e8f1a051b15)
(br 196
(k 8 13 0x2397ea9c498d70d4fc91361b5e26b394e0d6ba292821339294e2b29cf4933f45126151ba28ce055f46e8bda1f6ad26458a9fa86f335927ce15450546ece4a821e92c2a371b5f03b3d4d00a4667e902f13d4d8b1fc3b477d06c3fe0d959b8580142baef204e0a461f8960a2bd28e3081fd3d158b170231ea38d815869fa8ec7f5f04765211bd381f70d25930ce1a0f4369c612289cec4d8692a693605d6c361d85d15841fb251531)
(k 7 10 0x104ec45305375e1a0da4c450f105427af338ec570aa2a09284e0551c3f4518aae22c7f4613b1527ef0af8a02a38561c48b3beb07e76324e07f53dc6da7ba3d48a9280a1508c9c27b351a8e5fe0298442191bd42b4fd85d77917)))))
(br 186
(br 110
(k 7 11 0xb4342d5175c3fb3883f227dbffcd869287eacd129a85a711c4ec24f39b99a5780d5ff25124cfaf6f73f50fecb4c42504b3605495c6bc42a66c959c3fe543b0422a47730193ff9103928953ff7704af2038bd47fe7636863bd9e0f6f712ae29fa33e286927eb1514444db3dbdc714fd62d789b0d1361a4faf1361a17993ee613ff1ce7ffaa377195259f)
(br 112
(k 6 11 0x76450fc340ff9d041e24a08a5e3f0d878b84049582a7e62d2375ce1ec583daf095707a4ae70fc7b7e1e8fe2c545c6700e9f61b01c9454ae864581b7a0343f5c8b3f9f)
(br 117
(k 7 9 0x2e7e8d0055fd038ba08173f468d91a46878c2195fd065567f3e2f8942e2197ee40b97c6c4f05d04c634850c42e0e309e4308bb7e6cbc5fd1eafa59585f3705f459503b616b9f7f27c694f87f2abe0fe4fcaf03fa5ec27a2f561e91c611e91d7f40ba3c687a312b10c54878ca819dd173f258b)
(k 7 12 0x865f07afe2188a4aaf0c2af3d17578b03f174f9e8434f85cfc56fa8e1057c4f9f10c38a2ebc748441cee7c8d01e9223e90fdf45d1c141732c4605f3cf52c3d07ac2466e02ee23b01e76159d27e8d2503c5fad24fa6a8ec0fc5f3face73ff3d07e4a2d10c3c0f1723471b))))
(br 193
(br 156
(k 7 13 0x18654af7500d8f3d470fc6c54ca87aea13ebc2e3b096551c144581ed222e7ba81e1b8a5783e352778168d6b85e3d6ba34fd4230ff2fd047af8a8a57ca98a1875c378d2397e86895a901bcab5ab83f22fd0f8888db47e90d254d)
(br 188
(k 7 12 0x258b39c0973c0ff7fe77305a3828739f8c69c5a03fcfc624a2d8943c45384bc33107fb985aa70b479329c964708c0f4acbdc5e696475b1b0e67e358d662399f878862129fc58360fc5d1406daaa494aca91524a368e2a114fd5e3b08bce3da72a4b42bf9dc43ff8f8b5d146f757d4952b50d254d)
(br 196
(k 7 12 0x1a1fe11584eb4e0d8b95208ac25fa1a1347e5d40ba38fd928548ba08d64a075e9174705095357f40af26a77d0bf4be308ec4a9a268de9f5d141507f9f40fd9280a2e8f5211584fe14fae8a4a0b94e1347e58495d5e413584bf437239369c1175d34b50fd84faf2fd47250de71a4471f71bd49f64a0a83fc1b47a901b2fd0aebf24bae02a38680b9f8d48051707dc95d42fd0d790f)
(k 8 12 0xc4d7453c836772bd6c53ab9262a8a2b9261b189143c494341d5145a3f23889fbe745d735c7531790247e0856c10ad9fc99ba6e97b0c7a9a3994e930aa282a36be1ce6f8a095ce6f2608a5e7262a0f69c57ba984bf45a18503ce2d4692a69892662ab85a6286d842b253707b8a0856c1597ee78d87867370cf867a9a161ad21284b6b479e825b9e3f5524a3abc828234b0a8a9253ca38d9520367e8aa925114eaa979c517))))
(br 207
(br 96
(k 8 12 0xb520615fd710554928028bd489d1b44869a80a02ba9c41f88d82e0b520d9f0943b7502e0eee688ee5f63b9ac88cf3b97db04570d8ec30b3c142a2e4ae21c46d121a860ff5247da70265e60a1dc365e70a05e7a27fe0d856740297bb9ce7055acbcf6c34268586c1b4f014050bd13742a3f87f0b03fdcf9c176e445701087fa4c5a7534363456cfe6de78284a2b52125cf262a46c73cf9cfb60b9e1b6220afe042e7259304c155cc30d81e6379f157195)
(br 107
(k 6 12 0x3fc982496043278615e4dba03ee4d2cc7441bfc7707310c43718c9a2c841b0fd4160fb314b4d015fc71015155d2422ab80afefa00d31d1215520e9a6880d31857f67)
(br 110
(k 7 11 0x4514fc6bba807d7453105e66e30cdc2c8930b44ee0fcad494c434d13b8d7d10d1c43b984ffc34950c0de36a4374503f1cfa9d5023453710bb8ce4b3e549dc450c28aefae034eedb311162c0351776743fcd41bf389f1940a584aa729e441a0ab8eb87e1facf86e16318d0369fa375240a0d2536d3baa22cfc5ae698c98a90692b387f8dd9d2d95)
(k 8 13 0x11a24a362cdc541fc58282fb9b0cd62a19c7e3f98c08313fc3dd0e69600b2b021f8c8a95c840c59e54711142377313eab8484f73b09ac12878adc6b433f61822a54fd44b4a92a9f5c06928926b3f553be92a5a626f260d71621c98a8750649454ffba08bc6ae1201b863f04a770d29d14c5a47712a187f3e6f8a1c7ba06674ac1522f3a579e960070d42c6958a8e725ce8213e9199c246b1909649738fe8095f77d61371b))))
(br 156
(k 6 9 0xfa9d07f9e36088d1cf089d82bb8ee3b89f5e4a1a08f56ee0980bbd050aa2c580883f53717cea2bb857a7ea2ca82f30d254d)
(br 188
(k 6 10 0xb62acfff6c168ef3d3c3b6d8d56a3ff494706dd789476ee8eea1f8458b89d5fb2d5b011dbaf2547a903ea0964cc53dd9e0fcfd4d7254d45)
(k 8 13 0x4541790f3261a3c8ee8a1e48bae3ea3f0fcdb3c84a5e69a129e4373f9324d7c930263d0fc50dcf29a161a02f303a7b92a285e6179c29dc2f3250d04511c516bc98b48a99d3b40fba2cfeaf815f7a9a0f0d17a5ea68fbd49142d3f41dcffc8f3bce86877309ff805bba6cea288af25fa0852fd8f7905526015dc629a8a766a10b3a9618879854b1504b3da93c8f22b1601fae3ea1e8ac798b4102a5662229fe283b7506c4f050220aeaf209ef20a1ba94717)))))))
(br 81
(br 179
(br 117
(br 98
(k 7 10 0x1fb97ca91fb842f22e32ea6545f0ad3dc5b8c3f4c4d4e927a92d1a137961e0398f18d82e0c6d5532a458c4d514469889b0ff3c91a6242188622e0e1b69fa0f90ff11c5ea43e87fa2caf07e861e31fd313525)
(br 164
(k 5 7 0x559f9ee28eb214d0d44d312567d1cab1a835959f01c6a21258b)
(k 8 12 0x1b97c3527ea62c9b0340d2504a9b2b6a068d64b25071fb8dd5f268f4d4469acbcd361289b2b6a17c964a0e3f704b268b0f534d67f4c43c8b89b2a268767b8b3509b2a26a2cd4945f05c6b168222cd42698ca85c4deeafa28db5b061c1136577c4a7fe029847f44591ea425569acdcf8ff87a6eaf82be5484c41098cfa680f17234c418caabe7d1c951bf2a6a0bad854aac7f6546fab4c27fe0289ac23fa6a8a1057c75eeb145ca99525065d6616481fd614506a5ef5e07f4ad3ff35959f8b27)))
(br 125
(k 7 10 0x2fde2818a6c6bc65636050b6611fd108952bb505f7f107c99ad182b130fa3125090f27f64fd4e2815fc9f4593e4d929886a04b167ea413e7f609584d4c4243d44dee8f4194d84df8860d494c40243c9b25319f214d)
(br 149
(k 7 10 0x1587712ab98877571168c84094c4d40b953728c45129dd46121833e7ee6f8a27cdc8e2540f3547270500710af92a352ba318a62039add2566e361375f3e0781d87abb83b5fb6131354d)
(br 101
(k 8 11 0xd447252f515af2b61b8b63e7b630b6d5c5ad1953b6094d552c212b52352b5b9b0143f7c50d53e211dcff77e5494e42128161e6abf69a15d0eac7f44a8fdcaf7ddb01b2ba99b27c6e06efc434617e37c64f85ead6c7f7ac13c3c14539883d342b06cd43cc4aa7c0f129aa6908059be29fb845cf9162e45af938771fd1df557287567fe4f956472ac3d6c0fe62ead8aae55bf85ff28c65486188594eaf9f4d3fb)
(k 6 10 0x62ab8311b058de6af0177e7d34373ba6c2be4cd47eeae4a8fdc860a2ad94264212b6aaba3028539b8990f580a7f3fb7d)))))
(br 186
(br 112
(k 7 11 0xfdc090707a9b7e5f8560f5a0ac4579ad014565fd1961e4f0ded08aae7f06c55a4195a88a7f6078450f13f27d58ae0c8a8392af8151b28ddc6128e24764a861e87f4601c948aae458ac545c4d09a26c2195f8240a8f47f4af7d8b9f)
(br 110
(k 8 13 0x3d8453ba7e9fa87ea3b96dc812c5a38a3773f5094772fc6c3f2c770f6084ffcef2c6ee50c0f93d88e374fd2bc3c1faca914678387b4735af8b9f08ecd23d3ccd3f5079d8943ba6ebdec09a78468e09a5857928eddcdd3fb046ee1dced843ffaf35090f523d020f466bc049199c7ac37e0af25eb4915f162a23070657a2d256d40923686767b1dcb72c3ba181fa6a57cf878248495fce2606c08ebaf19252131)
(k 7 11 0x184578ccf8170d4ee9fe70f0500ff9533c5d3e27ebc9f398b87cf293c090fab0dc420f07f91a6228d7c150ff08c7a15518a35fcb0f04696119b8ce23a3019074b1960f1a2a62365615271838c928bf193d136211241cc4dc12a384a862a41507199f2f828be050ae3ba5eea495e2a2be7c358fe6e48e2e05de4173f95f3dab8b)))
(br 193
(br 196
(k 8 11 0x11e23f38fe3711e12b0bc9e861252a67d1c309144b164b2b150be1b85c59ce7387986685f3c58e9af1d2162e1e8e0a078150ff08c6115096b4bfa6203f68c0fd310127a670b0f2b1b0239f897e8947d4090946401a56624ac3da0976c54ad89584798fad02509db08a5ea3bd18ca3c250dd15879c37108be121f263d87b790b0f68e2f51c7b790b8b042de212bc8f6bfa1855e4a204c24adf622834fd4e90bc70e9f9cc43f50f4ce1607a42620b8fb0436e19d7ec4262de2094842509484c4118bf67a36670b790f4d)
(k 8 14 0x9f08cc5343cd192b5e328102a370f4c434f31e0d88b2a0151c05584c4ac3409acf5f860a82b5f1e06c0836051eb0df8158f217f702f3bf1340a321477f2ac28a15987263980bd24ad1df88e06cc4ac3384dfb093a26b3c086da84a08e7e29d1feb5e63c054998aae4fa68c53d7f450ae5bdb16e051e15c958434fec450851519409288f459f13b1e1a0e08f5e4a3b8c2b627eebd924a1a16c36b40f1f8250d4d0ff14158685b482b3f81e2b1f1c5238b811c8d856c157f950c2058b08e8b0343c3e53411c59fa9))
(br 183
(k 7 10 0x55814059e8ac6c4e8daad9e960c58a4e958d9b8af1e4fdf1412424c4114b93572540cbe81c144583c0f4fcf4486a028340faf0f911ab471560dd4868f20398b4a542f4f31657878588a3f51d9ecaf0f3135044110f91a81f9e0139d0f510da8f66a07319f4d)
(br 185
(k 6 9 0x2f3494e8452f31d7be7f707150b71f2320354d090f516ea481bfdb1fdc96070cefeeff1e1a8269881bbf2b670fee24343d5a8fed14354a916c517a961)
(k 8 12 0x142a4d4500ca7ba7ec96a43f8311a9ffa6a2ca8db056c3821a1a8db7f95a90abe12ac0bd3b6f6b75e179b0417992d481bcd173c25eb2f30cbd83805110228a96088388a5e6678966485a7c8a2227fac0d7b53fd622e7899799d662f19b69d6500bd21fda75fdebd6dec05649fc0d3f92c7f0178ebfd02b61fd88b9e0d837c63381a423513eb2f303f72b188ce9daff7313ab6324e8351456ad9ab0bcc780d5842f3eb8f7905f79e1b19e16171f71289d2303add49163148cdcae096568c18896553e354d45d5))))))
(br 179
(br 74
(br 117
(k 8 11 0x9b21990b725dd0950fd8b00fd0ff954f90a693e0f907fcc9f83eaf87f50f0fe6ac8664371947f242563627c862185c941c17a902f3e5f8841ff15879a2e553f43587825078b12c3fe1e62581ead7560b9ac2798653d46efc2522dcb2a17c94179f8f7210f906c17a9066ac171d8943642f28e05e26ebf66b0846edd07625214d254172505c84aed415a365f6862da6c345a83e55a4e56e0cf8d6108d84b74a799d336258cee8d6e937250731)
(br 125
(k 6 8 0x1b86f2a3f79904b3e458dc432a9a255fc1fb879b8309fdbc80b2d951ba4f21254d310be5487825072b3702412839b8992bbf4d1b)
(k 8 12 0x7f31dd0d803fd94c7740d07f9e4794a9d61a62429a459169a09d2a1f210bca38295613e7e4713e7f64a9d98a6909163f0355eca12988a3211b92a3fb1ceca422b9fb98d3aaf748b0846e1b8853cdce7e4f8a3170dd172a9fa7381e1ea3953cc1302d7ef9c843e51c174451b28433228f76ac4cc59327e0a518dbe84204b3e429a4c91eac18a3956bf2b1b86efa519ce6e42360166e993f0dc6c3c8b9562195470523)))
(br 60
(br 101
(br 112
(k 6 8 0x327ee3fe708fed56058c1190f3f7d71688a07cc80f0b250321f3e2b9fbbe8170902e823fe9917eb677e11343f7e10b07eea90f1b79)
(k 8 11 0xa30f11b01e1207858620f519526e36078c41bb90d642314b152b2549f03c2c8403c2c849f5603c846241254633e2a0fd4f2a5faf842bf0f12a9fa0c8fc3e43cc21311b470bf0f0767ef4eee15e547ee8a1ed1cbf150fdca71f8799b87f654868fdc3f75fbc878dcc97e5f8dd3f427d58857e1f212bc83b0f9168611da187732f21e0ed0c1d9fc8b4f32b72128ec0b4f9fd84a9fd9ddf92a2508c370d6f5254bf3b8521314d))
(br 96
(k 7 11 0x4a8dbe8311b031a71f8d85b3fd1e7ae4df418a680ff9521886953193d13bc3e249ca919081e5fd79484211cf2a6fa2086bc212dca918433b27ebca71f83cc71c98fc3fe55f41410bc862bf95208423b578621890a18bfab0fc561e65f8843fc632a4a3e81e3f35f381e6314b12a4e3121df8d83f1b0629a07f9fca97e21af9f15)
(br 111
(k 7 10 0x3c624229e8c6efa07ee6efa12a1e29e64d0bc5ce6e4239cd6e3370c43718a786f525696460ae8c10f9c62bf094d02f14f1f8aea42b3f70bc43e6e70737671f4953c8bc44a8fe93df87e6e01e314b03fc6279bf4d211ac4f0fe5c63faa94b2b15)
(k 8 13 0x5b050adf828d3f6fc1e72a2d9fbbe835d5895ab1fbbe8a95803fefd359c937d091f42a02d3532ce33838ce7d04e955b153f7371475615054577d03cdc07fcad1c9816dc82a1ff2a9a427e01dac9607ee0f54b9306f87fcfb3a6848932687a84d4cb3838937d3387e2a7ee6e0cb4f320fa6e5602a573f90bc4de7d4a32b87f9f812374b0171ea0681e9ee79996b9310c1a793ac94169fa9e54a70b44a1a236f510c7795854d2131))))
(k 8 11 0x3fee88e0a3ac8e1bdd22c45caabd1c15f41b06d160b8ab3f0d62e551c148c13c1cdc0b60e6e1e4a86e6aff3201cdc0b3f80e4bba094641a92cd84a68128ca6d340a024169a05e28ff326e7e17cbf2ba3085bf2b064253418a78990f129f80fd3107e3e616566e36ce0fcdc0966d346e134941c258dc7f4fa7f160ba64361161fad64b312b0d4350d10cec310c4944d13f46a7f3f2a6e8145c6b09e67e6bbf1b4715)))
(br 74
(br 193
(br 111
(k 7 12 0xc4851c32f949f0ff1890a6823e788fa73115a5ce806879afc5ba904952c29604f36fde709212328d32fa095bf2ba32a4dc73e189945bf0384e9fa94d670c46195e42be0d61f60e61909895871e1afa7c4a8798b80e21314702f13290c797ea9619915)
(br 110
(k 7 10 0x228ca3c844fa662c2303d9c2333839b80243fc967c84fc1512b3f164f90a380f213380d0ff0b0dd0fd0587fca99609ebc3e41087e795e0377c4a37ed7908c213d7b387fcfe185783597741533df815055ba4ad22285fa1a026bc967c1c03c340ca075c1a4ad22280d3fb205ffc96540d0343c0da70ce1219259f2131)
(k 7 9 0x2531086b40f307f81a9f1298f39ce8e1948401cc4dd9e64652d465862f8427e109886b9547370848e549f8d635908d60e63322a2662c213762c8b993f05c170705d2a1e6329ce3281358e5e773214705)))
(br 110
(k 7 11 0x2db922cab07fc124a42108d805495c72c670ffb743f70c3fc0dcf2361e3b9904a425c9d8bf129df2f0c8e01e8c095e43fd7f4a3bf1b4300f374592ae2111df1671af4fd00ff7195259f043320ce7f6071b2d0071b433b08e04b753c3d45fa590a0ddd339fd81a07ec58eb0d131c476430ce7f72b0a42374123b8653da43b43072531)
(br 108
(k 7 11 0x2a2f99f160fddf4120559ea3958b0ff0246e1e7e05e2c39a7c142a1e8e01d6d3e1d81db59081c3ed3e2a6219cdc0af9f5eb2149118124f57d0243f75f670f1f47dab5f837c95f97c1c0f25423795f21151b)
(k 7 11 0x2f85fab104c45428c624228d7c6297d62a41254afd845fab4b2300c83989b80f46ce01c3721cb06e0e07fb94857c4f0bfaafcb2783988a8d83f52185cdd374fd7eac1705f0737c3188ac584607f337fa3d4c4852421231b0be17ab10c039dcf854b985768afb90bc8b87a2c1418d790c8b18ca83205558b90401c422e1e0970a0e21311b18430b880aaf07199f1547))))
(br 117
(k 7 11 0x9e3f37096629a0c4fc248783626f8c0fce7f86248fd3e641705d040b83956e2038ccf83587d48d67d0920e62bfa0cdf8da3956188ce9f60b928ab0641d25866b1b5fd1565fd27aa7ac171883a59591e4888b1e6a1fa8d61fe4c9f82e8f520d732173f07f4c435cfa3838476bab8b)
(k 8 14 0x9e2598a6ee88e0a00d47fe077f50f3fb4705e708fba00f168e0a06d12268cee91603913168e0a7f606c01325074f314d02bc1c94c5351f745f458254943fe2d1c17ad2404dfccbba024fcaf47ab17e8e362662c0f2ae2d1c15f407f8d8146586cac57c492c0a8f564603c6c45d19fc1b13f9cdf14049f87f461f80f465b0f0b69f311fbfcc89ec30038998a78af9f658c70f9d7e1bab60392988b63f998b355d606e1464259b094d67))))))))
(br 151
(br 125
(br 185
(br 166
(k 7 12 0x5b5f03d0f45cc9d9a8b72a49a5407f46cac518b49af929265ccc81b5fef05c15c384dd0958d96eb5e4934c8c2b607f4ac6c5cccc39a89a9907f330e0b4ac6e54040be2b308be990f1b43d0d6926952d0365693250d1d71e26a4c0ec3ec847b323ee0bec2fb32c7687e87d0d6958d82e53d4631b3207f714ac17de288d49998b870a16da346cac2b932543)
(br 110
(k 8 12 0x2cd45a0709b30b498899793d9ac780cd6988326a1420f42facb6625b2a0207ddda4d97e9881f70361e5fa3b3d98cca54a10fb96cd5d4061312d3f8971fdae612e6c9b2d315d60c990f6ad25c78d25a623600aeb4d8795a2fd618f1360361e17e9895bcd68c526dd6627ad25a0bc6107cfade58a7afe161a1e8213161b987a084d79eeb0c98c187a8b01f70f7962868f64f707dd123d83ee4b2fdcf0d1d61e6a62160a10f0d79027ad17e95869b93d311b43)
(br 159
(k 6 10 0x9e63263ac5898f21ccbc059ccbde4ac1abac5a881e9e4342cb60f6359251a76ea3dab434c61e643a928be9901e7a164c8021fdb0df8e9130b870dc5)
(br 89
(k 6 11 0x1ce2d44070346b1e0384aea0c6b46b1f3623f5c7516e3cd4a10d0ad27c79d5bec923a9371fc662f23600bcf8f0d034b66906536cf1daf23b5b35752242bcf4393)
(k 7 14 0x7cc790066c84433acc8867502f6f930dc5033161d76c6c193a90f140afad0d1e4d8252d9ac9b144384c5b6f319928bab6b9805c5a887e3600e4abe0b0b90f1423fac4c1fed24ac7a362f301f3178982f0f9958f46f2412ba9d6890d3ffe30369975bf0b4042183e71fd6890940b4c8fb8792b1b19516d15a020d54404263d656b0bc80c78d249a64315135755b0f)))))
(br 169
(br 176
(k 7 10 0x1324d1370c0fe64562a0aeb4f69a0864d32096225fa0db0c435a9a7fe6221e841b4992d18ad4b0057dc0a9584798b982c864c0da1c56642b67c85366c3985a64135f04498b98982a365639c16278613e739b156f13c1112879951ea0b87c5)
(k 8 13 0x6a0de1e33c443e9f8b3e4c8258b358101b17ef044d49921e2eb41b0aab40a1f2531499a32648bc50ad16322a0da6a19398a34cb87fc52516c3fc58c43e41f2d9d833366a01b0a98959344d3b62e780b8b628fa1bd83f9214382a1b0562c4c908a39987b7ad1ac15a259b1b2b4b1342a423168c4cf48ac39f887a313e4118cd8ab786f43e28a27e07cc329b2b1b1f06c3fb870426f133d30e2a9f606c87a32fb22c95bd48b18a7f25f69b5b0501))
(br 193
(br 179
(k 8 12 0x15ac531e642d13e0d814d5d56c0ba7f14363e1e0fc3aadf18d86a3aadc9a5805d053e3fe0aee47f0f8a9307f3e1fc3cc80f1697e078f9996968717c625f5a563746418254f84a9fbf3f37e280ca0a1cde0d44a83c67b161c6625f1e9467e3e623cfc1664068358f3f1ff0962f0d0bd0e4b3fe90bdbc1ff0f982e314b11e2e312fe32b1502df1a580d312f1b458c78307fc5e0698cf908e33112a5a8f066d6989ae38584b6b00d734c6b71efc8fe39f3d4d)
(k 7 9 0x26a64361a3468c4d36e39d6044d0286cf60db8ee6028d81e8a86d84150525751906d320435af29a03e6adaea05843261f31532da042e683931504326e303e67a1620cc53e0b4b4d0d8f))
(br 153
(k 7 12 0x87ad116d3d9d421cc4c226147923601f70f0b1304c6e4c0599236569a0d9e40f39a1c7e1b7d036566f4398887d1a39907fe224397b84a87a321c87311bc2d323ee1c61e73c91bc56d0d)
(k 7 12 0x735128c6f430fea32b28c4c364c8f03d0c793987a1e1a478a81ecf86bf81b473201716a202e2c4c0ca3c2cf5344ca04031eb60ca1d068b035863f18c980b71a04e6c219510610cf1834c4064c67c310b3d032c73121c5a6a5821a8fac047b45a8c7f206bfb8936504c3403d61cc266599878f051ccb79327a28e65950d0202ade622683f91fd153f011921)))))
(br 153
(br 185
(k 7 12 0x3ca586adea2323448b15a892a18516d126513504a96da0290e5113db24c1b0fba6bc80943ab90edb8a8621c4c43b6e280a09a730b13510578b0ef2fe0091315e2c386d50b792c471057c07a0858c44d468c344b08ec2238c828db10ced3409c536c1524062fed243c58711c16c473ff1fe9d894652ca105b3fd1ff9d89465bc28d048e8620af84d6931135175)
(br 113
(k 7 11 0x22320250952444a2878b350708712888224e0e0ff68ddd0c11c266ad1d85dd448721c87d71a97891354106413d56c4a32f26dc885587c9798ec6aa7d832964c8264227dcaf3bcbba388ba80de1687c511070512f5ab0fefa51db910a27fa0985ac27f60993356268f28e863f711770d)
(br 107
(br 176
(k 8 12 0x1b616a228bb802c9e924c84a164f4f5eb7d09a1053cc3ce61647516d06d314b1cc861b42e8d446d21a8c3fcb6bfbee8839a89fe8fec1f52c927f605e2fefa51eb6d1f44388ea27d731f666343e92f0c07dde5fc1ffa5b698b4e8b081923eedafbd6259dc87073fb096863f721c96c50712d225392d1e8ea803988879c11c2b838598d380b7918a6b15250e2b94e2643e4c3bd3a1899db62e3b68936d7f7d11)
(k 6 10 0x43abe2928d41c68b0820bea1d3ec44f66d849510fbbfa2c21bc734751c977097a20969c3e226a9380fa8e4bb83a18249fea9c95aa09446443fd05f1f79117775))
(k 7 9 0x1f43bba83fdbeb686c98038684fb0743012694cbbbaabe2807062e6421783f418a7985a587a82dc625eeeea0683a4a68fa0ea22fb2601da29236b45f4a336c3e2807216880ed1494d0ee1a3ba1877431d47743111461a43d14d4bd5))))
(br 145
(br 179
(br 101
(br 117
(k 6 8 0x13d161fb871c7b08ba093613d84959be70b918caf1c5cfa1c61629327918df98e430c23fb43958b83)
(k 8 12 0x246542c045373e23cea63077e0ed2a621610d2a164dcff3cc87ee3b14eeef2a302c5e0bcfe584738bc2dac4a8fe87ddc2fb8fec3c5d58919518e763597d086250cd89ba12f9f07695310c73fb1a85e7662c2022778ed70650a540b1d58e6276ee9a3871c12b7aa181d859fc9363fe0366c244fd19078e1d8c27f686d74202d841f858910d99773f707ee3bbcc7885e104e3fac2863cd18be2851f38257547a7e49060b18f320b1bd50dac350d5d49925cd71d3cec45c38c71ff0950dbd654538e7110f99133ce0bc53f705))
(k 8 15 0x2551c140ff2616bc56f0dead62626a583a9dbb9087ee0a0c2776fc5558ea10d8e8e763f707716420bce220ef26086c276108ee629e69a97a21d47eede1304c3b9fbb7c980169911773f76fc516c1ab1c867610a64fdc4415f410cecfc1439b5a82256b4fcac15a2f342f1b7130fd2c3f709e685cd22edc3b1fb9fb587e63a785c7eedf8a17d321fda19329e213b18e4347951fb82c39c623d3c2ebf606a12e4baa785e6d0e1326a9f264ed2a9e3f704a49a2d6dfec10c7f167f26583210515))
(br 185
(k 7 11 0x51dcbccedd40e098774d4bd112a2602d06d609b092aee9a14212d78a05490ead62111e543aa1a8409838be2c381fcc486173221dd5068f051d4a30c26ba1430b12aea142c2eb3143834d024d617c53d)
(br 170
(k 7 10 0x3b8280577493e88f05151071e55a65dcf40d446444f80b3222ee0eec2dea00a7aee7fe1a9e4da913fd1b52234a7c059977114f3b07b9254a443d1886f990167ceddc44840958447059b031e71eaac17b78f5342ad07ce8e0a22ee0dfb683119195)
(k 7 14 0x163c43898141c87268224d0738bddc44fdf15bc0fdfac4c9fbe4bb84c9fdbaeb49e3f78f18a7efaa5098aee2660c04e2bb9fb9fc44f401d1e9f9207d4f09a3ee6222ff2a08a3c0f76a8440593dcd32c3a2913f71304c889fbbb80a82af69f931e07050d2846a844bedecd512c0a2202f59387a053ac767b1a2264c9e9fb8273d17618f43))))
(br 169
(br 117
(k 7 11 0x341906a78324206583c903dc44842f51b050fee4a0dd48353f15683b354f1bc0a4217092562b4c52c6c9c43d088725d08d86c0842870218b05dc6575a27c8436171f10f4206cae6c352c9b025c99b4f20c3242de1aa7c993b07f24732e48225fa19d9084c9d9380f47431b0501)
(br 109
(k 7 13 0x22681ee87a381134470f927c4d43bb2648502a3e788109a68774d3b3113e9a1bcff602b61a8019f2f82c9f470f908e1f221dd93e07859a9d8fc5902508089f0950f940b4c87e780b57c8023fa00d5878a1854087603166a216043be4a8476026346420ef460221f1443f5d1c08d90a0117)
(k 7 11 0x42f5f4a3a491622c2c43834fa38884ff397f51c0fc503ac7d43d7a6a8f170e3f89f8b470253d9aa7e2d240d53d43d8a3f89f1147e72648e924cc39da790a043470b4f9d8252da389f47e78b111168e45d1c39082691cec81a3490010f47871b)))
(br 177
(br 113
(k 8 12 0x22c9408f3822021d62d4792423f70f428c34a33547210f41ec44d53c31d466a8e427611df4013d1b1fb859463d00b35a303de51cc5065f53c470f484c71aa79d8017d1e8d84e2d9a834fdd7c638087aea1e816fa31c04ea769e02f9c110103503cec068d44840a809fb800f39e884017d1b9903e85cca2dfc5102cf534288082d80e580b01ab2d0a22892c083fb2728808c8db1536d062251750dbe72792801e70b7f4795)
(br 117
(k 7 11 0x1e8b9361912a41108cb7ad98e108f4950bb78c9281fcbfab8d2c6c04254b495c77f7147ac25eb89622951905c7dc4a969d44b195b254ea15a62a2324a07ea256094fd3ccc3e3031e31fc9c63e6fee194b1b81)
(k 7 12 0x2551ceb3b8586809bfbbacee1a2206c641be323c32960bb782e270a1a3460f8ec1b35c702c372a26904161b06d2cfe5be40853cc2c12a3f9a3f0b01b46367bd603fe7e161b03fe1b3f71a589ea2547dc4ba2de32076632a5b07fa6a0da303fa3fd75ca85c7ddc041bc640c85ca9880b398c9081087e3e69e68e17f8c3e6194b1b81)))
(k 0 0 0x0))))))
(br 156
(br 149
(br 179
(br 169
(br 111
(k 6 10 0x43a8e284dc6cc8a8879904b4383f92fb0fada15fa30bc2f91890a68968737c4b2f50f8b9d601f3d7465f75e8e07c6a2713cbe5f75a37a87c4944f2f8962f6f309d83960f9288d3f70fdf37)
(k 8 12 0xa319cfc8ea20507c250fb5fac5f60bee658a1a89534c48e1ea1b8144d4b1348462eb87f61c871ae286b4bee1f14a14d312ac6ff48ba3ea85f6d72690e28f15be64675105c7ee6e17d934879919cdc6f05cdd0ea262288a203e61f2d60b5e17475b035af47287146f2861c433243843d61fb9162eb6a2ca15e178b510940951fac0f977af116316f0488685343f5483e7ee128beebc51a1c52f))
(br 166
(k 7 11 0x108fed086ad107f585140143fd3f5321577a9fb162ae2d7c0847f46cab474cd3ca817dccd084d8788d88b8a1e887b50c48636669c75a6efc9b2103cc20be866cd5343503e6b2a450f45e43175a01097db8877a7e93edf582861bf1a9d6423fa2f8d43d1461c7f426a649d6a11cbea35628814d76d6c1f747e9324d62da8515b359baf0b69baf229365b956d)
(br 167
(k 7 11 0x17a69fe86c1dd34fedbcceb1fd210513d0d9fd9d61fddb01f27f61dcd76ce92f5470f61f3fb1aa69b6389fd8a828629782f1771b8fd3685117a82a3807dc867ec0a8e0dc68a9d6109fe86c7a12a8422df88634bd366c1447a3e828e9052f3ff1448b2382ed9a87a11cfe43d4fb05134be17c580a8ea27f618a511f35f07a3e7d62881b8a5eda1e8bf058fd05e9a47519b5b)
(k 8 12 0x546e050c43f0f99bad95e640f8286b9dd521e1ab657c5144451a8c5340f62c5417c58352f314d0373fd1e8a817c59a84a35314d6f3211165e1fbed9c4458a9169a22f7d1cfec143d22c549a37238314d13544650dc6e348447458353d0d8c5352c7f4078d9420795a25312b5ae6a429a255435a1a9297a846a68f889a8a5fa09e8b35628f8a547e6c07f72a458b050f6643f7c50bc0897a28212fa14d57c7))))
(br 169
(br 186
(k 8 12 0x5be917c18babc140782ff0f17df05ea5fd2fbaf01e5fe4a3623876318d0c51a9e0c73c9fa17faf8ecfc1f86c3690b2a881f2cf28c36bee07cab49fa5f71a1f324c80961efde62b62f09742af65511941ee23c18289628b2d5c58360470c361897d081f2cf178c40da855e1f2cf0f6f70ebef08d0811eb67d7a7e8e14587f86c5087978a10f2bc1790d0f594336635a238bc3611d7f4235e11c63aa0851c9b74a7e186c07c87e9169e03e5be44b3ff312fa1254d)
(br 183
(k 6 11 0x365e0502f52fb4316a0de7c68a28ea11f09b4247ef2f911ca21b1aaefa14d4b0364dd5137bc4d0d942a23ebfa11477320968461ceb55153417b593c8b8a1349b4ba11bd7)
(k 8 12 0x87c54d88b684d0f70116fd36ebcdea805110da2263917566c0d928223fd6d517101efaa6284a9b4207a6403cbf7553450879be7f8b9e2851c6ba695e8e6fd09286e0f70bd45b7ac508d87e06e1c1b658d0ce3ed70f990a12f0fc50365fa11cbf58b6a1876a2fd8d036fefae0beb45fb421e12ccf861b1b5425e4a9b361a2853c9a2658a4da10f702dd6ea8254d0d07c4d5ad1f8d094228ea19ba9)))
(br 175
(k 7 10 0x2108455966410b282845d515e43869a518d89a11c1421238d821af4d8d2706c0a2be284e254dbb08e0a25d08a39b0906c1353ccbe7f657997ac9532e490d5865eb0fdc5f211fd1d6cb929b6d51)
(br 167
(br 193
(k 7 10 0xed0f1f0151c1a8f89d342ff29e541872b171a2a4d4511a2a02a38211114242bfa50b3a6868674d144513fb1340a51355b0612f8fd139b6a23ef607a1ef3208e28d5211e8225e9a17994771f516d)
(k 7 13 0x1be649a511e89a0f43de64772ae1c1eea2187324a9e87b80f79919d349c6d8be8b0cbb68fd623cabd8da33ed86a88f9ad8361e9bd342691c1ef4232b6a883d37a688e4391e84da0ee1fb161eea2b65e06c9bde0d86d8d991dd349c196ae846f96d512108eab51028aed1f6dcc116b55f78a307934ab8b0d5568fb64e01f324d3d06ab62556c228a778b0f705))
(k 6 10 0x9a12d36ec4b50b7a282d43c4714238429b92860238aae2b862b78897a68b530a6a5a28094c534843fb0506ba6a297e942128d97a8d73b1f9b0238a088112fa14d57c777)))))
(br 169
(br 179
(br 125
(k 7 10 0x310dcfc093a435ad370b736236b4becc43726c1fd697df49361475b0e372fb8d1b0f10e6f0be6e17dc38d8790ea30a8a26e7f8a0966c2562d495a250c91f36622ef749b090350fad32c1ff4988e3e7bb25371b4d)
(br 109
(k 7 13 0xde1fe80fe51d2c3e56c18d6d18a38f2dd088f328bc13314d0bc4d25b2c58f8908608263e1f8a7ee05b328bc3d1c145c3517d82fbeb650548e0ff5dc07c9381f24a1feb4d00adeaeb07e5f67fb465e17d80f3f62947164d1bc1705470f918bc2459348fd275d18fadd7847eb0be1e5e24b1b)
(k 8 12 0x8bad4bdd15e1b4d0e22eaf470531457a68269887c9c58a1ebba07ee7fa0f8c78f95c2db88134f37e287a828883f5187f175637e288e4b4794e1ea0c69d8aca258dee8eb2f13ac9c1fb9fea3c443fb57314af8b08b0f9af0ba3ad8361703eefebafa305871bcc52f7017a48b4b12d923f70b8e90526d923f76f118f28caf0adeb27c91d332c5116b045bc1397bba5460a26a5ad9d606f1adf22bd1f25ac962344697d87a3976474d051b15)))
(br 167
(br 186
(br 125
(k 6 7 0x3f04f7fad310248704f4831092fc6878de1307ca1bf4f2846fbf289fe28d11328464a19b4d)
(k 8 14 0x11c4c1b51c3689a6a4f5819492aceb133fdd111ce907b8ca329b4d1104c5b027465b87eb06427a2315161ee2d8c888286f92db28492f0d89a475fd098be2d9cc648163e4b747164d05edf20506d251d97ac11c65240656cbfc2f91d16da5eaca23afe88b6298a5f6eb6d18a5eee267fa11c64471db143d404a68141949099798a62878da7f0fc41f23f1616c3e407cc5f5a6d359445440da388d28fad6d3668a6cbd594c911c258b5b27e93636bfa45835c5916479fbeb2f71115))
(br 109
(k 7 11 0x1bc6f0f9248ce7e24a38de490df32873f1251dbc404878eb8a1d5b4ef7704c953476ad8ee62b69fe9f9461feb8a387a85b711367fa1a28dbe43e3ad256c193ac4709e88bedbe41975a49feb6b28a14d868ea45a8c7faca133ad25b450d1821af71feba89a475fd146c54d13772f032b6d09dc3d8a518ea5fd6d5f1b417dbadb4757749471b)
(k 7 9 0x34434870ab6813d14ebb826e8b55142684e743423ee9160aefde0ce15c36fd0c80dc68ab6a866c458887f0e29a1ea23ba3b8ee5e2119d0271628c3fd426a89e2c38c3991bd346d8b150f7)))
(br 176
(k 8 11 0x1ac621f29d07f9e3f727a871447e482a62a6a2cd89d4d6281fbe7a6c469c1b0bcbb26cc7753a9a97aa1b61cc5514e9a29dd5051714e80fcf087acc5340f01ef9e634e13f74a38a22263460c7103687832b63e6f249b1b91c27aa0fddc4479094e8b361f8fdc9f8a220a2b48f50b7944fc0908ab4a21e04eeca109b7850cdaf89fcfc4dd080bdf1473c4c3f144c87c8fcc54f04d5b9e50cd8090b512840b13bb4d67)
(k 7 11 0x994405c1444050161f55c421ca3920aee18a196f112658a77d506c220b8ecefaa0a03f4219c506d359c9c9d0ee7faa22883dc284ec212fb4db6b78894ebb07b89a2283de9d2c1de881ee2211447753adfaa356a4d571354288b86cff5dc1437a649e4da96775))))
(br 157
(br 167
(br 193
(k 7 12 0x15bf0034c69d961c0adfb7cc830c36345534c91b0bc150f30118f0774d1fd192fbf054956aa6dd9e8670891e199f7bf11e63a247bfee806c7bfb83d068788ebb4db509a3f7722c8e0f70c8470f9a17b3551)
(k 7 12 0x543ccf43dcd15107a1ee11d243fbc78641eeca3d338be8b0de7fa7e2fa2d940f73d2f1515b06c3d9ea6806aefce9a7a1ee2fead8a339fc33f7dfa6ad8c10d06c9a134bc6ac8b0f77bc90357ba103f9abdd08352f92fe89a26ee3fa11c3f48b2f11e99c3bc591d256d44bc0c9dcde064ee9b77de689dc239956c643fab5101ea23496ed340fed9f2ab6117f0f7dd))
(k 7 12 0x1446f4f33c79a207b81ee1aaec26d0a56a66cf584512649a1ee07b89830abe8b78881f9b6700da5efdd84d136d6a5bc268963e26b7d4cdeaba81ee9b18a37537062f4d4501ef2a5393514f44426a295c68c7e48995613136549b1bd504d1e09a1fed78f9b670d))
(br 145
(br 179
(br 101
(k 7 11 0x228fdd463698bae14e6a628e084158afb9245b1444628b8b511459b0143f755d388a95128421f20f1067f6629a708174f8b962562c21c219fd9fc8fec5d586247a72fc1f20f114431603d4e6a22df87f642629a29cfdf14bc372792a173f07f23fa1dcc23fb565e82c589b0d27e942454a9fa83ca14a92a681fd83e3fbce7e45c5bb)
(br 117
(k 7 10 0x4fd8d3f9905f1a096551d343fd16dbc4212297c5807f8c47ee7f32c526c9b3132537ce2ee54bb4518c6a691e31044be2dbc27a69161fbed8423f75b26cbe373d87f69b8326c7f63cfc079771a2e5da34bb8b954705)
(br 189
(k 7 11 0x21d8a4d5590e61468983f72382fb6d1a98cc837214d08ada309fbe2b7822f9c8e1a98c7994950f54d4b17dc7f20dcfdc429e66d8218d5feb97e211fd0f501fd5f1be0e3c1fb2ed8bae1fdd5e71fedf410a68df8a2ee54d5458b6503d767d1c5464203f6efe51bdd8b81febb954705)
(k 7 12 0x6f01e621ef321fbe28423f7050264b0b75a1fd2382ea8271e2f03110cbef551e22c158acb92628c4e3367fb0e03f8b0434e108698a6a58dd109163ff1e47a398a21c5b28298a4b08fd2c504245658b05873fb04c07eedf4efb323545d8c514bf9d3439cfddbdba1ce7eede5f8a0a98b65451fb88a629fb87a83f7d5e70511))))
(k 5 8 0x34407b82cd8340150c4d02badd811130f7710ee0f74dba84c09869d5840278b0e1ee9bd58f))
(k 8 12 0x17140410828dfecff746f1b82ed8bb1fd3d01191be23db67ea21a0dd6c96dd1ba3fd82ed87f71e7e549e80bf8a36f00afe1087a883f05c50858a618a243469b5e042629a26842d70d8f16a0f628212f0946c7a9a0232054fc003da3e00ada86fc3c439fa8c3e802631a2a0247a3290a883e278d0f990241fe6181ed09784df800ba89776ec5119409c38d0637e092f214daf9b)))))
(br 111
(br 149
(br 186
(br 108
(k 7 10 0x422aa3953c8bf1502ffeb150bfd6c3cfdc11cc4ac5f07f9f80098644fdc9143124ca51dfaa41c3f917883f95f671128e1fcafb28473e8fe4d4be438a6cbec3387d9565e3b6575e1ea2438425f13b03187108a91c5c07fca86e0e3f751af8ad0701d227ee0ec1c2f30fdf6e450c2fb0ac863f7dbaf0f8d)
(br 96
(k 7 13 0xaf0acc494f22ac435e1d25fe4a0e1f20dc5fd003de1fd23d98838f63e8c48902f4afd79a83117e7d136db8951157d6427e1fe558d4714d90afd782895883e93f0ff2d950bb953c808c295910d4bb05af05fdcf1f2ecbfc008786f760043c872b0d736315fde93501e6fde0e2e36ddd5e1a8ab10c6979947b72218afc2fbaf0743)
(br 110
(k 6 11 0x47f657cd97908eb4de589e10878928381ae5f3964f0b43c4941da4178385f5e6a6236ebc6dc8891dbaf06e5f250dfabc1fac916102b0fdb91e72c37bb04b3ff25317743)
(br 166
(k 6 9 0xe950ff00701eb49504038d6b435039287e9892a5787e8625f87e92a15e0e1fa1e0befc3fc3c4957c1435e0e8695cb)
(k 8 11 0x5f5f762e5f1e45787eaf8e20700e9b7326cd6bc5c0bc88b40b8d76c288bcd66ebccb188352f9b075b0f02e0e1690de4e25f8df013f705c1c0b9fb8cb871ec5c1f3cc52c0391ae62bdcc3c44b4117010c6cdd7af85f712192a710866ebc9b07cb0048648804fdc4ded8eb309ff91ae39b2faf05d9e9b2fe8cb1717d78e9eb4da783988a8860b4cb0b80ad802610f45fb7227ee2f85d523a4c48d5f4f0737)))))
(br 179
(br 166
(k 8 11 0x16a0791015c3d683d08b5ad9b13642ab790429a16a5f60e5607f48707a124cbf4d15d68581f77d089b03e29d8761f226cec4383a6c0721c847f686b57c10a69ae3b0f1583e2b43cad4485038be1597ec889bbf17ca187070df342435a0397c421b75a1f0e771b338e0ac7f40963fb7e5607f4ac1e6bf6a0563fb7e1c615366f915423fabe421456eae541ba6d3ec873121cac03d34c4058795978625f04cf18feb08991fd9b0f5135)
(br 196
(k 7 11 0xc24b0a8db77309bc883fa6dc8821ddfa4612f3ff1444d23f4edad82f4d0a82f2b03d456e6ebc0517890e914d988879b2b01e561365ea2443d4ffd34c4bc2fa3a4c188a8dcac4ceb82a372b264be3e1ea38e3b90e2f0549a07f49eb0e0547e90f91444d313b09aaf0f887fb5c07ecbf6a684028b70fd28f3602d3ec562f21c1fd0f512a6ec6397a8962f5b313707)
(k 8 13 0x12c425b47950b66e7ee4d802cc8fb885e1ba5884ac638e07cfdc373b82f524a11c3e4be1b81e378d9918e38381fb81cdc2a561086eeb05fd3360e9a097ac0a1fbc895f3621e844a0e5484a0e2691ebc2b3f75b09b0f2b0fdc0e6e078c536b42c9b16c912df59fb838c3d082556d0cd83846958a89e3f8ebe03f5c2b269421f5a1f83e9b0f5106ebe07d0f91faf05fab61f3f70f8d991365b2b0b4dc1ffa6c854da798628d5f2b1513f49b2516db75e5d8561fe312d47950d)))
(br 109
(br 166
(k 7 11 0x6a959901250af8386b92b88f23517c8c2db65910be6151c284c23f22791e46a6785990f11c474b0130a5f20950c6a953f2449b0d0d6152abf260341c21ef8432a1081c95c4db50956c322308840e308846a21e841fb42861e04951ab0dac28318500d31ad4a8798845086a6406d0d68386218644a1850f359b2b)
(k 8 12 0x5fa252b81c70611f04a8e428797ae3bb865a10be0f95e385687020f8fdc86c32226e0426cac549b47a1071227717c2866decad6c3c5f0e6629b2b150a19b2dbd912ee1f4ffdb63989eacb37228f5e03cd1c314de6491038a10767afb9030a44eda39f8be3f0f4bf0a17e245fd854717c0967990f00e85254fcdc4dc0a5c982dbba24e99baf1321e44a38dc2471ab02d3203abd6c07472582fe915a106f2221c5416da9bc2896371424f52f0f9b812b0d))
(br 193
(br 88
(k 6 11 0x2be542b0965a0acdc963a49534d7578b43c2c03c3c59656bed221cb6543440a0c1286d08384a2551c9bce0faf35)
(br 81
(k 7 12 0x4ad496abc0e0dc1e5631c701cc3e43cac0387a6858076780e6e1ae85062a10879584a1e908a1ad074d310210faf106a12b075f0d00ec4a629a5ea2fd0561607af8fe382f5814182a4da107005d0958783d1598a6d79a88130c2884ef128a12b0d070429a28434f25609a2b0d070b0c30a2101b420ebf5a0a1312bc3fed4ae542b4acc42b0b03c5260f0ed0fd0f2b5f35a3)
(k 7 12 0x8f2a6b952c208f323f0f8e1082c10858961680e1f6af278a989592a8e4a842872b5f056be21cac3e64343c8421a561082c2bc1d7e21312b12c42df95afd6885ad03c2bad0d3ccc85680f10ff252bb595a3)))
(k 7 12 0x134346b8e30a068e140c4d71c26988169883d342cbe1aee6aa8cb75e1aa6f020629a1b065189aa33f109a179e2698d08389d0d2542dbb9a836bc22462d21a2a684a177350710c8a1dc5c774307053ca9fb83e8dcbf42c5e97ea3a1c88ee0e6a3b84b77285b7227ee0965655a3ca968c56dc882b2584b6ddd0c1b87b1407cac9543d689070ddfbb)))))
(br 157
(br 167
(br 109
(k 7 12 0x2e264343d23d0a772b3501abe0672f718bd9a873db0d2b5b0f05b23e6d94ac542546b260d6143d7c954d8038d43d25dc95096fc0e35851372a74c2d095d18957702f531e07a495b4ded868ea2ae549b653f0b685aff0be1e732560a17b54cdb28b67a1cd6d2449850f3547)
(k 8 12 0x257541a11efc0b0f3779cd4064261ea3c5172890b04c7a629a0bd314d1c66a1e1628c0b350fbf2b2f0dfa46ed868ce470f4a1672f3511e0553cc7a67db0d07a07b3979acfb86b1502aca27ab5c38e73507d91e09abf66b425e7b920686735a1079b1328f0acd41a00b7b3506a5e1a56b61e05eb69b1a958a80e0687a4c357190b7e429dc1cae8cbf0d61c6b1465f65b87070bd0781e566b522842b5b357b06a547cce7dd4797))
(br 155
(br 109
(k 6 9 0xa98f0391e27db7c2643c7e3c366c07cfcd47f71a86bbe3fb8bd66db61b222586fca8ab3cac0be1e621c543fce30fc72b3512a5625df8d4a107a385)
(k 8 11 0xfc4f30d42c387ece1f8561a9601a8505838620350a1e1fe9625df9584bdd0310f34b3703dc60719efc0797e626f8d43fc347e9657365e255d40e8f14fce42df9520e03cad2cd4d54287392e56441a9591c1f7cdd17c62cf0b44a5697361b762171c8a4283885c7133520faa4db1cb60ac5614150cf36b60e1a01a0e6edd0dc0fd48b69b0d47870c4a91f87c5b0d2b4b8f97))
(k 8 13 0x1add95a64915f1f671529653f782b174ca9e6f542568c25d09acd803cacbe3d259a8ca8c28719705b03f265cf483153061580e63de5e0ac2c41959074e629523cd6ec0998856adc7aacae5d2f5417996c01ef2b61f514be480ec94fbcdc78e725cd8968f03dd8070f49896072b97d56702b970cb6932f7de4891f7bb4b0980add801cae8e1c2b2ed69f605b974f55fb584f6c16a972b76338252f54b9b83850d)))
(br 153
(br 109
(k 8 10 0x519585611cbe1aa3e36d06179350c287463228c640921e930928cad0c10aff61ebe5ab8c5ea39b09586b6b3862a49763e5633812490ceda5e0259c0949db0d09332749f57c0fe816b7d2125c6da62566a1e0c24e5fe1b4d4bec17eac3437cf593ed86d713ace6e9db01eee429d8e603ddfa76cd4e917a96c7136db7ac9d251c5f158350fcd88e37caf85f656db5ee00e1e56049b57d9c238856c47e32141aa38ad6fa401cea1e8e07981cadcc6dc28276deb0949a3af)
(k 8 13 0xf5ebb1c40e0482f6d07af2700e4b0d0f210e177c36ec3688512f54c4b40e1a3681d0c9cfec2ec4d8425868da86259fdea8c99b132124f5efa6a9470a001a7fe5eda16261e47af06fd093583c8f5f360980e8e4b12cff451c280983c6826bcffc9e1c51c297f5e324268acc40f50b0257cffc35b428e158409af0c8121341e135eda57932afa38d9b00e86579a807df03d375e01da40f03cfdc0fbe9b6d0dbb00e6d0d02fcc5761ada561b4c5769a861b6fc65d181f324d09af2767))
(br 169
(br 109
(br 167
(k 8 13 0xb6922a0ee195b0f05f69b6516d251cff43f042490f1fcc97c248a8921e561c5251fac471fca1c1cf14bfac0bc6643ce62f97cd8682b2f8783e62da4a3849473103f992f8787742ba5251cec1b57c2b0ff1d2ca2f1a10f0812fb65479b3510f320752fb1f33b83e7d6928e1db922f5568d66cee178f5af88e2f93bd5a355f9308e872f91ddd6870103e687eb65339f8a11f34380083fadb3f63e6872fb04a35af724bb99299005435a07e3421e6b3621c7f2129321f1a5e23a684ee3f949eb2ba3)
(k 8 12 0x8f0c812037250a9b8f26db485190fc85284bd4acdd9c9b2f825460163e6562647ccfcdc4301a1881fe167efea10b1e62189a85c350f1e32b031353f06c9a58081f93834766206a565f4b0346a8f360acbe4e2f81f3152b0dc52843e1d676870a568563f249fe885e3248ffac9c1251c3c0f239f84a0591c3cacd419c94fcc5315b42fbfb92958352f1425fa6d850f0d370a1252b1b44b2484a7f426e50c380d12d7bcd849a12b5b4316b4fc04a10d0924b3704a563e68785eba381))
(br 125
(br 88
(k 6 9 0x270684e0d250d48621a69d836a8435a442a58b856ed0c75c06a5d09acd88602d240d0822fde0bd4a588607e02962e1f6566e142130d6909c5c2743c5)
(br 144
(k 7 9 0x20d3d9b82f869ba787e355182dc3a6ebc9c0fe866c343c0498856808343185a35f930041a008a8af1509c1a350f9b15a0d9915b72bf4602e7f025c8167e0203c2cbe1a6e001a32fb02a1ad197dcdd78159b0946b470a0d312b)
(k 8 13 0x326218a8dacac4d8784b9b0c988486b150ae8e1c4f158141893c289954879329e0583cacbe1a01e9656992f9f9b8c51f06a6e7fa10e626b0a286b44d9b087c53f2797e1f325f0d18a192b430121e0ca6d36bc18af8fc56150ac04cd98a680535af97e560906a4c9f814bec15a7acdc3878be059c6629e07d87cc4385a7d82e9904939f86a31048e31f8f985959b80f4899a326c621f9b90e219bc7899c7a301002af42d6812860579ff92c2989590a4dd7af80f4399278d)))
(br 117
(br 179
(k 7 12 0x4d90a1d94188bfac3fa30c4d4c5188689f61a9bf46df2de215952350ad0f467e0acbeca975938626b5e0acbc372443df8472b4ae8e3615ac39d7c35172ed0d1c13d1b0f7e196348664143110c628e05e6ccba31ac17e3312b4b)
(k 7 11 0x4d86c18871e3a89b0d832f523cd71592eead625d768e1adc65e7125e8c8f20cbd4d647f1cd95a5c28c51470a62560afbeec4b0acbc2f9b90a0fb7793c1dab50d7f4c6349c0d1f81a852b97810ac059b06a3f470da50c2d195cb89b4726c9b2ff11c4da397ff5b289908e760d318d5fd25c07cdaf250a56a8c1731498d2b27af))
(k 7 11 0x62029626800e5f2887762ec02e2e90f4705018a691c4d56ee1910c830990613258504a4e6fc28316293b6c083a4951c9ebfac23f49c440cb80f9902f768e4fd60a920931a56370bbc903e60f58d851317626e9494729c7e310dc134087e02631abb4b009fa4e95b01990f017882f1eb8d010f99a3007c8273ff3501e93a44e07c80c687843e9bb470587))))
(br 177
(br 109
(br 167
(k 7 11 0x17cabb629589b0d1f4566a1321a352b09b0d1a978af8195fb719ead8781897885e2e6394625e25e562a094ac059597eac4ce781a2531210e33d1fcc82f10f5f03c1320b1fd2f10f3f92b35a31f4e6e31b7d607cc9e7d6df275e4835dd109feb280f31f31c63e67e38d3d42fd87980261e31f30f3d47)
(k 7 10 0xbc07ab09e92e14790acd42fd18f7343f71a83f51a7e0225417cfee54fc642b18a7f61b8c58ada7e860f84cbfb8f932c2f210a8e7630bc98a3e871e03d7c5f0783b433f4707cbb07bc84a2fd3117c0b0f372b350965625a143c188626e561f611cfc7d3fa8dd7c1f32edccaf6c2bc50d81))
(br 125
(k 7 11 0xd405430c95e0c52c5e609a6b5e125e3aabeee6c26a1886321f635ce188dc315d95a5c0851b084d793836e390fac7d05096573610eecdc21f591e3f7614d89b2b4b10c614d98aed360c51ed8fec0a28dc65e7d04b097628cc4566b375e1fb87a7f61fd8f85eda15805dda697e9b42b1f350620f35a31901)
(k 7 12 0xa38024210dba9a40abc1f4347bb097021027ffce4b9b1ce4b472706a99272180be826f3dd8bb2728d0c04f403d40b8431e438dc911c422576cbfa7ffce23a5c083e886372408f2bb67ffcf5e4e11f9c2b8d07fce7a0f4fd2c184d50c1bbfa93828350698818a69086a8e867580a2792bb71a324e1b61b1a570217817a69097c315da3f380f5471589b7f5218daf0115)))
(br 185
(br 117
(br 167
(k 6 8 0x17f43ff23e6f8c35dc937c6438a32b1f310c680800d1b68024c8f9ed8fec95138631e239acddf8628d4bc57ce317ece62fd978bf70e5e207cfac7319492b51)
(k 8 12 0x13a58961a93897371e18a7f6861086eda7106d31c72850cffd361a00a867f71e4d83faeac70fec7fe866a020867dc179eb09ac4baed1c51e588497315d95a580c585fcc0f37f52ec62e656a20dea4a6a4a9b63b355b1ac960ffd3ecde72a2b487d6764e02320a3958d2fe892563e61fd8bd2fc60c4ac7197afe90e438f983e66e0c4fe486340406a561e211525776f20acfec1587faec7cc42623bcac43469612d1c439789c65e4b5f0b4094c71cd421db4c4c5430da625a1a0fed0e3c951a8324212c5e2beeb6da32b5181))
(k 7 13 0x12c9c4b9b06b1e4313656966382d31219d86b369a02062bb759b0db8ea2010c2a31e0966c12baa88068c0d68c049c6413f5a6c28cdb6828b6c783ff5b27028adf4ed8ed366a1e18804048658943d49ebd77fb63ff2709c6ef49acda6828406547f48710d2abf2b0952abf6a15a572e0f9a1c041883cacbea2da0250e0249978572e1321e565f5135a3af))
(br 167
(k 7 11 0x24288f98bb172f816bf9a8b6979589903fe54ac2fc993217d6851db03fcbe54adb42b35a30bf3f27a36641780958a8a98f5195a5f8563e7322527056160515b3fb0a3dada5ebe287a4a3321a002872f17494664e105873512f103f40ff0b2f2b350f2fc09e930d7f1a39f76ec5d85976bf312f4d)
(k 7 12 0xc44dc704b2b2f5d807959792d0e031e02b51310ae543546035471c0d4ac0d5f51750b66a134344d35c725415a1c2cb5439886969324c8b61a43d6b68d68c044c97e89a4b3fb5d95a6aa98f8106d0f814d5d456e398eda00ade68a25350119))))))))
(br 166
(br 81
(br 164
(br 169
(k 7 13 0x579ac88da028097d86e0087bd0a890a08cbedb417ab68465e64e10a5f60b8c58b42a217da0578151c264f56f5012fb10bda01a128400c58ac009fee297d8058b15b17ac9e1c91046d5896d1436a50efc287fa0278b9250d7a17ac9c944487309e482f535eb0356d493fdaf5177)
(k 8 13 0x20047dc4a32af0c5870104e3ee2519670770a10fd64f5e03fb430e02ae231b427015df83d4976cdaa30a3149cc53fd10a2607f44c13db084ff6bd45de242329c56046670f50fc5046429b6a159358a2ae2c214d628fb8ab8b1586a5783242629a57e2929dc9c19059dc0430b680a0d47dc0f97a92b38c8559fec591c2b05ea32a136846c3161f61568e0a13db62c488b03e51eac3fd142267fe509dc7f4842b1880237c9dc9c4b1619c262b3f523877010b0f35af5191))
(br 188
(br 149
(k 6 10 0x560da1e61084512d6b69895812d6b6c5a888b01050945b02b31b5250d16c044d9095e6a6d4593)
(k 8 12 0x9326c08a22b0948b26094c536bc010c2a2da1904a7351158629a228964ebc01061015b128c81ac584a561f610f7c08fe5110eb6035e2b0a01ffada2f789c4d2fc566ebc02d35567a0ab8b270d4ad6c54055c6fc2805517716a4dd081351db851444d676d0d07f5363fd75893672ae1cffc47158274fd5f0ac3cc15a4988273536aae2d46be246aad8b62585035ed5a8b6dfdb852d557aa1a2694536d5134a30b021166c13559ff8ab07bad89326a2cdbf80feafd8561fd0f33508e8b5bab51af9d))
(br 132
(k 6 10 0x40aab07aea0155879750166a020a1e1b5d44e865129b752ac05e413d79fe2824545945f228b3d78139fa80727b91505b670fb6aade44881d441ff12cde3d1fd1535018b)
(br 196
(br 92
(k 7 12 0x15f560597aa205c482878ac07e9057ec4112802af08aaf01510fd1504f5e01ab04adfe1d495040959d5fba1fa0a37a5ea010b058b0820b104010bb918ee807f3d7a24169c0f107f8c40f10f005c499c3c34313993e682ea01e2a21e6faf0aeaf410580f695e0c4bd4ced70d0a24aea059ae8a023ea6396caf31d9dcc890048c2c33d7804012345ef93)
(br 76
(k 8 12 0x7a03c4e9c21c7ec04769d895d433c08cf5e2b47ec04eaa3161fc42c038493a07002ae77ce877e6c383d3858983f5ad07a8842c08055e5fa114fd4228087ed681a8557928a958894e8999ca70375c5646098aebca71375afe0f0129c57f692bac9811afd8581f707debc8a16046bf6af0b0f01e3ee08c9c2301453f5ad1d400f79d47dc7793077af1300e23ef1843d338fe84eb407343b9fa8961fa0b0f3b08a7ea470273a230ba73544533c084f5ed73a80fed0fb95e67b50d254d)
(k 7 12 0x3702123a7129f8210ff4702509670ce1f6421f2603f423213387a68a1074e85e898794e2584c3e4c57122884d459d810d6219326918560f306151910fc5dc3c02c388c04322261ea2df211207a10ad6c28d0cd86a14559e80f3a4585fb131587a8bb97ad7826ab9e80a460162c3d07b222107e8070f9bdaf0f51010b)))
(br 92
(br 212
(k 7 11 0x86448a0a203e2d0c2e38daf222813288a28b0b8e08c85e6044283e62c270ff24ee409c293615da8561fa1598c887e6295a292d7821a10142b1533cb810c3d083ee7642a2e3808bd0b0945163895042fe1ef72c04e26f42c3c4ea2897134e0cf8a4a26d9c8933a08462584e242cfc4339298809efa841c9d6100fdf128b26288074107e9883fc11a240e82cbc52b0d)
(br 220
(k 6 10 0x21911dc1cec071caf2249d3241ebddc0aed42b270576a3f5e7591252ac011190bc8ebaf1195f123bce889ab0a3423b8090c88b621fb4b742287acdf8925070d)
(k 8 13 0x678515c0e02286146b82d716775d1616044503d723101ea820fc53b01c7126c5850430a039af0a8b020bd5142f51f01c931587f8450f103d5043f1587ee297fd78515f900a1fa028ac36b3c9afc87f8da62ea4a368ce2136c0836cdb38c26fc2c4ba8ce02f217a676dc50890ff03f6e44b31dd04ea2a275c02822275c45010f1c5a71df72002d741454481e24167c5083ce1297998c998a6281fa93315fb1266233e2979958d70708c849d671b455aba45849d770acb5c59baf37c616fe0b6cc59b24c2333e284285516d890f0d)))
(br 84
(k 8 12 0x2bc4884d2307a10c322021513fd137700fbe2692eac494e53899344d2895d7868af512b88c5086846289de383808a2215167400f37438e086844b2200e6ddf2577a28daf246146f45604c57224e84c0ff2b4525af1137a5e9f82604e26f43c6f1099496146253a2726188314b285137a5ea0516d8589d70620e269a04d7f1221042261fe57912da4488c8411945b4229187b9aa262bc26a3420e62561a2bd4462c3842ab3d57142c7510704342452301ad)
(k 8 11 0x4842688b8a46da48822dab080eb5a1850679b7942c0801e84ad8b0e11a280e3810942d7074dd5112da49842074d26c4e6ada95d0c288a1af430a45078124c674d2744d28c485121910b6cf45428395d79286f0f510e260e9308c096708b0a2508c07ba5c4b687a8a13f5001234ea2e5df8962584d14132507102ce1307dc0485340f311bda22e391a4a821461c079c9ea9fa8079c9ea8214d8dcb0018d150431a9a1c646af6d0040f7a107510fd2b0d)))))))
(br 101
(br 149
(k 7 11 0x2f845c502d36b457c391664870a857572a256bc8b132d621051b7141d81f366a9a02de4c8da6100858790bbd01661914d8145585ded781f3093106d0bab02c0485441584ccaad895159acda2d792a9909a62028aca126cb6769a16076a10b22cd83b315b9935010f7)
(br 157
(k 6 10 0x10b7e0f705b354aa458435855113228afb081ef2a265859c344c934d4d112b4e4db5134269a8fecddf81fdd10ad16b69b0f701a8687cc80b2bab9700f7351fd51af)
(k 8 10 0x5c3200d7cb802185b52e07fdb54614014d93228a0c28c84222a1c7f41907cd7f0f0a269443f43cccdd7b387908aa26a02338cea202c84ce2b4d51404640783cc9921004ce6ade22c4a45a28a8558042e2c165c0b02c3c1e62117c1717c3e51c098ac3e42eac312f8820b8fa3a644597c1e602166aa35f2213417c5b5054843bc8d58c28f1f40f35fa3d78a7016629a6a059080b79160aebc4c9a808a95e02ebcac02808cf0baf8bab9757)))
(br 91
(br 123
(k 6 8 0x10d2c1c689352e2426cbc77462a6456fb12438562a0f5e6281b3226a58af3a0d66c9b0daf15e5615c38d5454b0723)
(br 144
(k 6 8 0x1715339260d45f0793670d04395abd58991aab86acf262f8675fdd4c8be00f72e30f992b15af)
(br 95
(k 7 13 0x85215783fbc881f54499083d4930aae6e82183eaabcb5854d00683efea8fb5e0d52b6b0b2713a22bed4fa0c4890b4d49a584d98c08079b3bd7a27767425a689be73589712058d57244a6c3fc864c8c57b2c7344af90e4d9c0704b619d0948a0f0a0388442a566e84da4612c430a228dca12296dac1e04d14285b956b245842b2544d158eb326a7e28d9baf15)
(k 6 10 0xae234d0233387fa69a80a99f150c4604e1c9a67af0719cafdd02e2b2392abf5e11286952b23ab0892bd7ca80e89112af9103929dd0d34af12a46dd151ba1fa0b054af67954d9b8d))))
(br 96
(br 109
(br 167
(br 196
(k 7 10 0x17a254d17a20af9f84a5f2b0f300e9204c921e624adb7880a498f244916896c1c1256c1dfd43fa5e82b2c589242a24495b6f12463c894d92207cd6c1dfd43fa22523b62fb0b7225fe1faca48a240e1ea1de246505ff7a750f9065e15b1f910ca015b07050f)
(k 7 11 0x1b62648d12da4c828597b4ed0c1c0f03f495320f8b83fd8910e0f5db850044e24bfeadcaa7e86087c3c764881c950c7305a2cb50f39503e1e2f9e0955b6de309825078103d4896d108b60e926202612b2c8908052d9183982ad81fe92b8b2c483987aa3c144305c959646ac68a84c90bffac959407cc0acb56015b070f9))
(k 7 11 0x779183cd7e16c3446850708e5400c89020110f3c10e3e14c447c280b4b028084a8781350710eca464221803eac6ac21a3b8eec2860a1a86d5aca81e6a1a6da1c2922711deca196876c955b6d238901c36e240e0aea0117))
(br 95
(k 7 12 0x4489a999d118d62b7e0283b9a9b6264c44885af9ddd1133a234d15f3b26268adf87f801170286a15e579c2543fdf6264c3cc1508635af04e242e0a1e0ae078d871124483c38980e04e2409d783e892b3bba0940fba03ab81dcd6bcbf95dd10b2a973a234d085254d0078daf2b1531)
(k 8 12 0xfaa0ac2aba0405af01421c486b5e95ab2315e2e2acae15af2ac8e54172244a17790af42928a98a184ac3cc9340432acb5e2a1082cdc680b90cafe907050261acff55f560587254430b89fb2b1ba2ae0b92b960ba56343500a6a2e822581ea02ab81e361c542ac3e53235a107d3635af01416b5d5821ab028580a2dd5c3ca918082e00a0e421a10e42170505c028bc38a8089dab0a85f21498bd358b05af97)))
(br 179
(br 196
(k 8 13 0x4c8b726ae03dcff45b0511e3fd99578700c53532761ee1d85b43ca9ceee3fadeafa24390e18645176c87309de264ec2fdb371e02fbaf3ad311bc5603eb48b3b6b18cc97c6f6e86f178c5cc8bad8a843989b8ac1ff05268625f931368a47c38e98b1befd6e659c0c27ea9a187bc0fed93312f82193268142ca700b167621d7c873b6f992300e7ea0ec0fd9dab6862c2c10e1e6be2765799cfd44387e99c3e642be440f5a058fd5169307ee64ecc401f37f58b079a08076f16e87ef681fb320b5f51)
(k 7 12 0x3ccb38215f01e645493ef00f5e286455e0388ada2299e44eb1fe937b60fadd7f6af8ae16c1faca119d6e6eb468ed8db2dd7d582df6b3b68b60f321a10eab2fb571dc8f3b80f937a85e7da37ad0d68629fef69d97dc383a1843b6ad8145fd02dab6ce5588427eeda282fb6d8726428c3b68bf56b64610e3fab605487215b4fd022c3f5ac548b875bab5795))
(br 149
(k 8 13 0x18a51675f06d511b43dc678790f8b37321a4886da1076c5ed91224c510eda0731ed142af912bdc4ff4954403d082b89250f70614fd250941c9d0c0526818a5a685fed04217df262fccb786b928689a2b4ca287b812cd86806add083992a10947f47692868c28ada50c286bb2b7ca84c21bf5c6f32d09876ca1af9151352ad0ed1145265a0daa2562fccad8944dce81fdd1185aadb9b1373217d0e9faa2b75e07b8854ded96d45b5145585f253fd05f89abdb517195)
(br 167
(br 125
(k 7 9 0x135320d5321226a66349c0be292b2616c3461438bf0ff2735996f021189ac98273fe84e1ff5a03e7812870250e2e43879acccb8211024bba093110446b2ee8257c508dab61a951cc730f359951)
(k 8 12 0x374a2109a3ba06a24a107086454413b1ede9707bee803a44946abea25feca1320b2e21f140ade01cc53201c9d0c934c9aa897c8dd490af26dd06b1257997d2ac979987265260f72665c54071a82f13516c792203dc3ed0e0e2443f5f45aca01c0fd1fa9a9880e86068d406ad83ccb78a895842028549c014d7453a688ab7821d1157a2fa438b7bb3a1ee2acca55adce8ab0de5f9943b78ad88d990f526c5fdb0ff5c45b4565895195))
(k 8 11 0x275709e2428c48a322070510e478a93912a30a44a749d01ee9b12961452c9d21ca136a8c4b7c280e2ad44d56887bc4828996d4e8daa1071854203fe625f18bdb3312daa2244d4996d0c3333a16d435a0f2ece1a2589c21510da4c9aa8a6d9c214b67f795450689a117743dc4551359d21cce0a82a678d2708a0a9d3161c2b156f0ac1a6ba287b91e438653fd25210959c9945510781))))))))
(br 171
(br 96
(br 132
(k 7 12 0x15c052c578ee02ae9d3d33c03cc479c5fd511e42fb4139ab3e0c4b9e9456c14404d406e1ea203de67a1838578f2e901e73fb0161ba0f9eecf44325dd4372186e6a03a2ae0a2149c6bc2bc881272a404d41e814dfc242f480e056ec0f78258761f17687ed05d404017904bdd2f01634af510fc6242ba41ea1ede0977651379a8647e8541ef5b15)
(br 167
(k 8 12 0x1dc3a189b41145170e6a678d44e1fd808cfe70ffce6b361a96c540627f69b0f90d02f1c7b17d87c6787dcc271f73b4307cc0a1ecc4eb07c042217da64bac0f4582807b991f29f765119b1f726c3d2f4143e56cd546444d868638e5582105006ac2c3e4750071c9b29cc436643b00f92fb3fb014307382c3f483d4d4988701153100b0e189ecd9aab8c10d1443e407c365e646496decdd375bc1fd64952b6772f07f4495b51ef1aa1a15a4ea47706256b6f72e29c612fd0d9b359d)
(k 8 12 0xa22150c8535150a20d99144d56c3d0348640a14026aa216005023b50c5b358515870f479050bf85791507b561503cc760a1f21387a15014bcc82727e8923d003062a16cbd2f3af7920540a1e37a5e646e8f53485105bc54c4ecd53c81258970431f110cee0c04140282e05464402a580f0b43898260293a18b64dc193622219dc08b60621f21a17da187fe6b920ca2b0607f3160b0e3e203e71c4b0447f60a6a0871f5052fd433b010712e260290e270ad510e3e23ba0f24a71e46a43053b015721)))
(br 101
(br 145
(br 179
(k 7 13 0x3ff18e434fd3b00517bb558ee42f20178a99613f75483fa0994f50f05eede43ba6988b6db0fe9bb7a817bb27a89905a69b899a7176c29a627fe6a06332050a10b314d2ec1fd3115359b284992653c2ef22681a435c8fdc4d0f9265e72c17bbe505cab5da1c583fe0b1783c8f8bdde280d65cc9c62a0161eb96bbc5076836115e3b3f9774d313fb)
(k 7 12 0x7b35e13105a68174e05dd453988d4a75f31445a70b0d026821543826175f76068ab4bd54285613af2f05c17114d5d4450d06a1fd75af9b0ad4d6297d321a3160c87eb21d850c13af2700baf0ee27af8bab114ea06a56139d0eb321331afa797))
(br 157
(k 7 11 0x13212fbcd454e38a9c96a831c926499175b4db0bc8222d9ed22c20f70b6c2a7ef02e3e22a45854f366aea01ee169a4bcc825e7a6c44353bd6c17e9acdb0a28960d58522265856d4416cdc1f332e229324d0b9b670d04b9abd92f539207b8a735ef2a44cbd933521f2eb61a87f44b82a4d35a9a19baf)
(k 7 13 0x4b3797e4bbb38c578ea623ef7e4b9b0763fb43284d49c3cb6c3fa9fa0f2637e7f630a6cd4047f71fcfec516d25ca2b600b4d1f3bb4bee805dda69452c99289080dbb04fd1da1dd9166a4e0c26a7fe3fb014b83fe1fc8646e16a30a0a21e1526d7cdb3932314c41528afa092e4ca881a014b945056c0101f111bd9fb404facc2ce1a1a8fdc040987936bd442c4d04d3fb05018391)))
(br 86
(br 125
(k 8 12 0x1bb766fc51fca23dc98f626c3feb4a92a6bcf79f332e1fc3e027ee3f89927eab6a4512683774946b6649e044d0281ffc2a462c9c07cccb9a33654a6c36e45361ffda07d0a8d7837a90de511bc8b0a6c04d406e620ff0b511ba2118544c53a1683e6e4c5d9baa2620b4d1bc289fa8876edd9bca2d262288a3dabe0ddbc01fb4dd442f148700be9871b808328ae28ddbc07862166f2e3f8b607eb8b60ba13751990d)
(br 157
(k 6 9 0x4d4b0d25c35cdf3fbd160454cb9ba0b63faa20447f777bca99b351450e08ee90f366e9fc9ba5fd8d0daf)
(br 145
(k 7 12 0x35cc58709a1a434b062e4843d66127430502e21050bfa2a6293e1dbe144dee92e0a49099275fd1bcac54c5314be4bfa6293d4357f2b87af374458c7752c22d9774420a09a7696315bc420a26ca1374b05c420a9e60fe877dd0d5352c1bf15363bd726c7f4179f44996298a27b9dd33221058721cdd43b28373554a6c1b9ab0b7862cc868fdce91b9a8426143051501)
(br 169
(k 7 10 0x62c3a6c34874321c7743a5ea90e5121c541726c54228ecc5452e148707eeb6a24d87ef0e0d43dd364dc1a1d2c540422e88fe2262c3808e7a2a88278718a1a9e43909141b93ec8a4e2e2b021b8178a3b2280b0d01716373502d0e864209d9e224300f9eb1f013f70026e991705)
(k 7 11 0x8b2583fb4da853c424da2868af8710f5fda097762127b9d9383b3fb01430040bc5b6caf0b9ff89ee764e9b350dc421bc4202378840137d10f50dd3fb02c847cffce0ffebd3611b5e4e1a9bc7ee023ee0d4056c543f706f15430357d320357d320f7da9b0ff355b058c5613143f4621ac58432d2b73af5191)))))
(br 125
(k 7 10 0xde6e039590a0681ade0e10ee64507429380bbb0dc2a0f6f9bc501c0c52c1eb72e0561a9617c34566e4c02f143406859a8bc2bcd5066243270340d04b73418698b481a1603cbc0bbb359b4d)
(k 7 11 0x4b1bc450a43c0899af2052e2613604350222f10f74dbfd7ee881450ba5ce8924bc3875108357549d108a924bc38982bab02d352697aa12fa29287851ba6e952272e9b9d0938a09dfc4e1ebd5c0842f3630a6dbe140ac341c3fb284fee0e21850a135096fee7f6218520c0feeb73d141c9e0407b91b36ca4903dcd19b6faf15)))))
(br 176
(br 96
(br 188
(br 162
(k 8 12 0x894981f27926f3c143f510a23f66ba7e912910566c3e59e1e6112da1b61e6d7e49d1fd9b489db4fd02b5f9231fb106872321e249b9d1f110f129d21e6f3eec15a34513f0f96794ef21121f29b050f30896d5f91b646894ea7e87ec3ee57b7c879bcfbb0b13a113b65647561fa88579fd83e5367e0a4486aa58973776519d4d0ff17b36119be854dcebfb82308f5c231fb932bc27894ea690a0fd438a9fd906914493693236d31)
(br 122
(k 7 11 0x7daf09b4b9116a223680bf80998c3937ce00bfd87f6b50237e0ef6a23ce1fe379c68d99310f9af570dec7085ba87af9b892fd1a0c66c6a18dab784bab04c3fc1221eb6afe632e09a34b5d5bb9d)
(br 192
(k 8 13 0x143f5124c3f15c044f561f26b9129ddf03f7b62bb8808051c53a2adf60b2fda8936fb0ff6b960a9457c3e43cc0f907f5628879afbfe81355d12fe4e1355ea43fbd71447ec211fd8ae8942bfda92617762d414890a9580507f65b6d8f87dd46bcfc4ddd976517f1c4b59baf0a94b4dad6ec0fd519d4d0ff35c85b5234ac0095f6a2a519326c57cdbfb885273fb07ec3eeda2bc23121e9bd06139db54d31)
(k 7 10 0x57829457603f6b57fbb0b014bb4d0bfaaf3fd0ffd65a879ed8bfa5e04e1f35eb6a21fe2888993bb07f8899331134a24981eaa21e67fd144fe3b96ebcdf9dbb4c8870a944ac834d0ff4fd3f501fe0a13d586afe0798912ba27941e7565620c553c3fad53f4f231935f))))
(br 153
(br 196
(k 6 8 0xa7188771317a160a1e9b00ba707c9861df29dd3b607bc82dd8263e8280b0f936f0acdb23098f6413b8f6098785c983f87bc9d291db0551)
(k 8 14 0x5126ca2bf21c4143f510ff3c8c437ce61e210503c46d793d582357a798854413409f283e9ebcdf35495420e26cd97893bf5a81e29d34c41dbc096841cab051a22f61130aebd442c3e451144a7313cf694e1f207c8a39e28babb8de00f3db050f517300398d3b79461e646d1e4098176c4d5e85fdcf2d0143de6ef7c7903c141892a6938da650f3225e1dde4ff4579fe8f22591db5143))
(br 167
(br 196
(br 157
(k 6 9 0x2d9dcbf44a3bd380e2684dbc26aad6cab772fef04bb66140cd9ba0f6ac444998a64acd13b89cb93626d94772f2ad6c3f49ba951)
(k 8 12 0x296c008a9440105910020aae00494008a81eaa322071355cc4009464405570b60a004142dbbbad4644029456c5096d47ac1c004fec015588bbbac050f57e9026ae07a23012f0eeaede9a37a5c540751310f900274a8926512f5b16c00adf482853b780a1e090479fbc7701023d72eae0a8ee4608cb83fd118543d40a0217ae60a7587e0f30782f481ea62a323b600a5111910a342d100a1e269440bdb221668c394e871440a1eee288bfaf6a71b687079f88020a5fab60c53418cfd8a9445105259b))
(br 108
(k 7 10 0xf0be1e62d84c9114414ab57db0f0f904251730798a21f9e0089c9d759dc6d938566d9fa887ef683f51cf0fc1e1081e60f050fd45cc2b73856a30e0794f7e32891653f15a887e87c87f81e6783e5ec5fee81cc157a731)
(k 7 11 0x3dc4040fd511b7564e73805288f87afc805bd2ac0a244fd443f42884c3c56bf21fe26f9c46958a89b21933102131e71cfba01e054454234042197085443c4f56079d21087a8800bfe87982f0f0ffe705084211bc3fc63ba078572e0848cae03564d0ca7e0f26a88210f08427e53cc3c7e1fa0fa225e022e61ea37a1fe0a161f2144bc426d8281dcbc3e54644275704e1f2cf0743)))
(k 8 11 0xf20566c620e04c0a9b070f920cb626c1c94d41a87985b077b25c3e6443a0f1c0f07f826620e09507220060c27871c4941d0c57168ae205448d0c3dc3a0c839126c01098cb36624a124dc62b60f92421360050e041ff9abfc28a855c887c84a4d97a9a8424d5596956270db221e90a8a19192e0f49aab0f909a4a6a02004d532fe0fec6a1eb080a1ab82a5588c99078ab58512316c05c416e0454dc095ae14a221cbf43525239b17c2061c54bf54e01f2469a468a83f68d51253107a1))))
(br 101
(br 157
(k 7 13 0x5d8aaac0b4d4c813d526c05a647dc4d0a9292eb70a4b946458506ce0a7b54bc283597910d4d336c20d584ab5725830989aa6bba28be9909b36ea671332e511795815972883dcfe455a656c07badbf95df4268bf24ae275e1f80572c17572e510626e1ee5612fbabebb01e60f7ab0b037319707bccd384f03dee72c161a82f05d3896d4c4169fa85b963569c4a2d0bbb4d95)
(br 145
(k 8 11 0x15c7ae28110985d3d781098a687ef8a4e1358b5f361f429c2da716bc4d4a8af2b5f21938c550d7cddd845314fde441897dd4997daf6f038d3caa85fc2ac26160d5f4a138cac2663334f5f2e17de45f188a81e1066e1e631078acc99621dd8311feeeaf8bb18ca90c05af0b03c7fa078ee5b316ff07f63f7cba199a708776355b4a135312bddc9b0c73ff354d98a28993508576e21427fe6a63060c46ec79522abc1b83c625e094d46f7742169a2b5145faf26499773f7c501)
(br 149
(k 6 9 0x188ab783dd3c244fdc043c1227ee027e264fdc2f8bc06bc3f140b62816a299258dc5f4a897760c404bc1ee2a5626d149b48d08165a0bd4912b10a629742860c4bc5097de80b2f01af4d)
(k 7 12 0x84e23ff01025319522bf8269e58a7ff0a1321e21e8454025a4c48a0b4d9baf012d4808f9813bbdd0056c612b44a6a09b68516d3700f985a8959969901ea2010b4d790027f600b6e2c2bfb387fec54d8a2b64da6841e7152ec0557d043fb028586a6d1fdb087ddb0f20a7fe3fb95010fee5c2f8486755aed342c0485cca8bf89a270d47ee6d018391))))
(br 108
(k 7 11 0x1d67388d7ab8541583c5457130560f15810b6dd9d03c01dbc6e4ac540f0630e2f109d3abd7cb8045fdf624dd0a838179a841c54af2bd6d12577d230f70314d1101fe189081fe189088a6c481ce1fe1607f98a6eece8314d1226efa46158310587fa689f8a7381d3a3ed7d3ab93a0ddcc73c0942db2345910aefb5e1368baea107156f)
(br 110
(br 84
(k 7 11 0xde1303caf5fd5e918133107ab9c26c0ede6245231bc5d98a2ce8de770229ea314f300edf3b129609b110745578af09e882601c3fd8ade23120880f70ff2f6ee541389234275f3bba4ea6c44a18260eafbb67)
(br 60
(k 7 11 0x676d05edf7e1aa961ee7f19e1412c96248a0ac964b425e0e19c074f32f21057afe978848c2115338854b0073fd49572bc5425c295e078941cbc8c5797b398b48462bd784e7721096623bbcc484a27674302a9dbb2749d0ffad057213107edaf7619c247f150ff2519c9b9d2d95)
(k 7 11 0x1ba1fe01efce1e0bc3e34738544667b90b6ec7b0465e670f096ecd53edc57afdafc0fb5f30cebf6218fb224461283f78cd2dbb0252f230f704c13892b80707baba485fb284f767446b2a0473bf8b8dbc5417878468f9b8c94ac8c109cd065ebb674f1bc0ac685e6abf60a8ad8ddd0ff026f6509bb1a13ad027ce0be852c2f6ec69283844888579c09f39780ff87f92a9c232d8d210fd31)))
(br 114
(k 8 13 0x1368a96098225b213f97685196ee68859b4b7aa18aec3e85b783dd3622971226c0f35d813bb31951be252e7421136421e2ecc40f72b10a5856a59880f74b3f726e54dc8c791e66c11c881c09e78a16df1237cd9120b10ad878073102dbc074d9e53b76136db129d2f4b6705dca9b8e2422ee54af2c42b58679725ee857cbb3994d639b2d2c840f7082cb8fb1cd977a8f13f12bc1ee1fa2756caf9b1025e0e4b85ef770ad2566203846af9b03f967dd0c486ec189595e432e62807c5116f5f15)
(k 8 13 0xb92357c232140ecf962b846da3f72841c97e313c831a622a01543cebfd784c2b8576c1ee475607388abb787ee961bd5ebf769c851bf2c7e03dc5e5601cbf4879d0f1bc092bcb04cde1b812ae152b4105613075fa78373f10eae152b0bcde1e378125796378bdc22b7bf891e27f12b007156f3f4f693104e7e21d5c2a5613878ae89027d60e224ce565e6f112561ee054cebe63f519c624b768286158dde704a0af823376e9122f69d5c01caf7b0f762604f3310f2303df44fdd6f0dc1791ea2dc9e67f11f76d896f0f670bc5))))))
(br 149
(k 6 9 0x1c45470809c5233205c04b40d584944d833ba1822dad1c145f10c6a8f5603c048e0d4044d87d85f0f2b1607b8a92f8b2b1505eeebd05e6a56014daf)
(br 167
(k 8 12 0x4200ddc592a01bf03fbba30ad80561f6fac137f70cc285fd08a9366d9c62aac5d3228ad8ab5f4cbf8e213d5dc3e4514582a385155885772a430c4d5340101f928d51f9c0056cd576ab8b411767f28a2b222ad8a7e4aa79766287f762e318b02601314d12a9ac5558d22ff2ae57ac1aa68138aab110049aa69898a2f1f6ee1172eb69b116420b8d44d95bb256acffc1abba6c9b9511450bf5610c6a020895203162ee2cac54171b50f1504ab0ab958b1507fa0213c58757)
(k 7 12 0x20e465614640d471958507ee35610c205db1fdcac8bf83508b150fb958507eebe1fbcc81fea7b95ab6760fec3fa76db453507f68a4c87dcac88c84a9507f72a8a4c9fbab8080ec7f603d442767fe2b0b063160c0ec5504371dc382fc50ac1b082b45c388b3fb83955703f761c51849462a088b26b3929dc64610280ffcc25e091757c50ce1ea23dd86247214d839143))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState (140 - 4) 279 (0x10040008180000000000000000000000000000000, 0x410842410400000000000000000000000000000) :=
  (br 114
(br 116
(br 76
(br 103
(k 7 11 0xf6016bfac33a017c4342d7f52e74333dab89807418a95c042541ba3963057f41defe8b08ee7b005843da499ab83d958ff2c127b5eccc540c7d178da5a98645cc160598e639a8962f1172cac3feb42b946065ec8b094646802fa07967648a0c33c72d23)
(br 99
(k 6 10 0x462bd44074491268b0996ee06ce398acbe990fc57964746125442f2333bf822ea80f2c1ec1a5796ce0af2c8d2c2300dec01b0808a328c0f2ddcaf1187b20a0d84af77493357)
(k 8 11 0x12d243f411d1e3819a497a3fbdd788c5664058493b3da797d5c1c9255c14585ec9235514457b3932c161b1208249617b114f672658f6161b3a96262b808c0ee6cf46365795efe1fc3407af11b9a88f615c04075a2f883fcfc034907dd50f728a747f1eda396ce1a2081fabe28e541a5a46960468a3548dcf1c01abdee646083feb425c1968afcf7bcb007af0b48c2ff19240f0caf0043206fa578061f6d608c3dc824f4b0fd152b)))
(br 88
(br 84
(k 6 9 0x60288dfc4dc11b98232b4b0660a23372d112570c2973a262885ee9656028492199ab81c6eedfefac23303371d)
(k 8 14 0x1aa0a95f040776c768a0113b86833301512e23e0668a3b9e03f33fa3e1f7168680af5e661bc787f97e8b401b8a3c02772a035b59119ca86f823b00111e0959680319ca92200cdccf048a1b9d8b401a28eaf9f68124180cdc259957c4ec3893a23831f2d0068a831d8b460a7b80dcfeb8a0c7d7c833040c762d375f31f106e1e67101837615f1006122b80cdc571c62468da8922f33031308c00d05f4bec2bb29fc663e046361e225854fa836a563a036a29272e184e9f6d5041be52b5f15e232b2d5d))
(br 70
(br 102
(br 85
(k 8 12 0xd106404141f2e91823371543e2a0f804195501a585e202ae86f18d5e87f8153fa7b8d74607bba47c3f4050ac152bbdb7e5cf8e485d2b0c206aa018cec225854aede24456bdec4e8cc4bd112dc47c40ddcae8ae4b0fd1f4115eae37c48896f57b38c30fd2a43e957f30cccc361236d06f1a02ae8cd1b07d9c37bd0b061ad1a857f6958fbd18234ead8147f891f0fd054ce67c6815af68807525601407b67f7bcb0d)
(k 6 9 0x280605e266110fd6f1502f6f1508c661ff0500c4684c367406c691a59b8153388db42347f0fd2372e752c65d1b381f30fd07f4f32bcb150dc3))
(br 98
(k 7 10 0x414f31a91400c547fc371fc83e82fa0fc0441234b0fd11552c1cb15e0dc1034bec0197d836b40a81a7b815289f72d76f4156d9c41525ce815010540cdc3990575322b854966f33d9f2c1bd5c7f4b1f0fd7d7b224010fadf5eae005f4cb4b0322080be8a818fa3ebfe8a2228e352960b63e3523b97dbe87e8a92fbcb12c3faa105b1fbcb7d5d231d)
(br 103
(k 8 12 0x3798490311b08350fd0ff5e84ea580f8c03492742f336f1fc660af65f2002fade510fa6f5700c1b3a9612e34bd7d231f47d3d97c43a3d8763c4bec0fd80311b0af8af4ec03688cc753c43f8cdec34142c05e6665b58a95c040107d617f0d0055c013d8380b1d02c19ed00bd998293a658cc1d8d15fb5241ff1c7b454717d032540dca87f8741275402be2bd34474c117d9aa01a9002912fd950ff9f703fc73bd7d233f)
(k 6 10 0x15c3a2f105076244b122071240c3f07f87471bd231599c300ec493a0ec4a5be858157b28cfa3b324e9f4a57481dcb07ebea75ec3d87e8ca0ff275ec3ec825f23981fa961d0b516f))))
(br 58
(br 103
(k 7 9 0x3e84786b22b82e8e996f692061971a962c9cc82fa659791958032fd00c4604de9d804e3919686f24ab83349030061949057b2f90c20630b88394b3783a01bda4ab88d169785a962caf5f48c169ec340749050b)
(br 85
(k 7 12 0x1bc01a595c24be43dcca78448e898f6c315e01153f9001053f977995f034018a81403193f915e23090681abf86b20043d5860eb786aa5876245f344755c4c0f52b81a0316c0632963397a0ae6b2162b9cc05eb2fe736705ee646578771d2357090411d576f03f45bcb1cd945fc303e0d59007523a4e99c06f682960187b416f082023e2c9cc1f741af152b)
(k 7 11 0x24964542f8485e1b3792cad9c178859bc0b5905036e6158e861038987723092644f03f57e7c42b7349570245f491ce2fa4eac481a490302c2b490b2165f0d9d0be3f6158e91a58de492f8be42f398be925659150778d00607732f9091ccac0b5c80d4bdf07cd1a0b735967c3)))
(br 103
(k 7 12 0xfaae1f55c042a5467e28c1da9d12b49124104cd967d492b092de63590692667e2a062445f860bc7fc20a4be8bd49c32f9186fa1f3178a951b08b6fe0bc745a6651e5a49f8018e8b52407547a20654c882eacd18b322aefa56248b424e68ac2f9590bef5f42c8c2fb924be46b32e0c3320c8cfa7f232c0c66927e124fc49a11647fbbd7d0b05)
(br 85
(k 7 11 0x52481f31f50b01602d74ef3407e9fc82c7d6657cde15cbe40cc8d24066b3f090242319c545d002bee5f23f053f900c06979b459c4687a9cc8f0c051bc0a1ea02b985ac889e92443a5703e1fa591750456d4891ecb22a57016ba451d5f5046b6910d62a06002675e0357a903f43388dfc57c914488cb47307eb2c163a19c150fdcd0d52abea8d59a32b)
(k 7 10 0x280aae0280d8395b38122b03a3056df3a1cd644c8ad255c07cdc546be0fc35641f339924ac5436ac82bd20ace83f09158121586acd1b3e18a31cc2dbc03c7a4af4cb2c1fb46920b5f004461cebdc4bf9d02c0b5fa32b51)))))))
(br 161
(br 76
(br 166
(k 8 11 0x11419d8645e422ed88ac2662aa9c56609e4609588a12c21d8cf5aee0bf56c0690bbcae58c11dbbfac0ec3e74584c11d8cf5aee0bf55a3b770ed6e5634041877c34ad60875d6979b6de5a32201a43d66101026097d30d9c2b4bcda21a42ef4a345dc04f7ccc00b546656465e027aeaa4e18f2d638f54025e562a1b82a254048c0091d695a5815ad8cc09efe88682541f396ab77d149210f7)
(br 145
(k 7 12 0x1a5143cc7abc8a199e4091584696ee452fef528077b06faa8a09357ba07aac841a8898235230977391a230893a22591bbe380dc8d2ddc1c2495a611f70541dcaa4adbc892ef1e0ac4206f4e9ee924b77450f706a8a688960be1f70f390f90dc230f70935c705fa161bc196e540ecd71cb620f074584108967d09237701)
(br 117
(k 7 9 0x493703ee454f72b18bda790343595b28326b33dfbb0b6d6371088a5e0360c320bf60e56ec04011f85615f586d281187db586692370e29642688cc7fe0ccbedffc008cc7dc8a9ee1e53f55a7b2b52cc1955b2b0f7)
(br 103
(k 7 12 0x1127b40107bc681ee22802914ee08ef074ebbb4634f2966884617de8e580123248794e9103ddeccc844911a740e40d017d03dd24843b2f881ee5f63580e1ee0680978db9103405f48f2c0872d24389c805f43d6c3c9c868c6b080267ba4682f33b87ea7017d00f7eb774900b490f729c07472c03405f4d10feb96ee921e29eec1ee0133212fd)
(k 7 10 0x39c97d8017d0e59c3492421c4bec4ec68022fb7d09868137d0726a07bd697d87d2103dcac0f7728986a783b012b54e109cbc96add108017d4e898687c856196dd0997ef7dd832dd099c86ff210f7494b)))))
(br 88
(br 180
(br 86
(k 6 11 0x3043f63b304613b5f33043f65c9d8fe54a2c86df57c12d667410809b835a4ef80412009241e6422b07d456b2fb96037391f93501cbec6f74a93a372ffc10ff)
(br 146
(k 6 9 0x7585f404d47ec792fb1f4f237c10461ea4b0ee5e2114f71659423ab3742373344f21ea37613b)
(k 8 12 0x36779a7e203c46ce40f3a70be3f6229c842c3a7354220f258d849036779aa73f104c96a703c6ce40ea9d3c41b5f1fb351f503f62254bc83f7823b0458218609559c88bc8113f10fda9cec7e4304e5ffcc51f91d87ecd4bdc37f56d4a73b0e4bec0ac3ce1af99a2b0ffd5b50379aa73b4f70e5a2d50e4447c4a70fa371f5dc7d111f93906687d5f4057c7ecd50421388b33a47a44dc009fe9b66136c04bdf41990802ce03889a24bc303c6c4cd1a50d)))
(br 84
(k 6 10 0x3b104dcae13a36211118a6a555710c24bf8b34d44b412a9b97e8792f70dcbfa39350846e1a1e072d2f202aa8e23e808563979351d)
(k 8 12 0x375529c2fd3f01f9bc897e96a3bdabe60e36aaa2a4bf4fcfd43c8546e5fa1c475542c8563afa17e9b9fe5ca83e20d0722a0a8f88139d07e2a1d7d3f5350017d2fd0fb8ec0eaa8ff2c38aa83b7d3f3f59504b450d83f66a3ea5a83c0fd8fa83c54341d0a9fb4af803fc3cfc84079a346c1a91a08763e84267be32df404fcbf42c99414c117d8698a1b97e8cb213b3f150bec8aae1a88bbe1a8953b3f011d43)))
(br 151
(k 8 11 0x2a40d6764552960772f31f4d405a38ea9570b286488345606acaf848b2868c50d3f9915164420900d7d5901ba386213fd024f205567440aac96c064430b387d590483f7d210f1b056597d4e820af87c83794350147e76208415fc7794e87a5ae8ba057545597982bb6f3220d45f67ad30c973a274344e85d697982b10b3a1bb8ee0edde2f121eb16456216705621eb150102b1361be856961d8b26b4e2180277350ed74fc2fb0c2973a0a9d67721df0dd1a3)
(br 102
(br 180
(k 8 13 0xe1b1f15187d61550427d07f878fac27e066d161a30ec3eb0dcaa83bb9079fb7b8fab90ddc610b986ed63e899781f4043fcdc6701fe6efabee7f920885ff17cdbcb1f95b2a444a354b0d6815ad688130ff18408c961fec2def87ab6a12c1f8e8845f72cbe76004fc960fcad72471beaf9aa086618a5e1fe461ac7e1ece0be4563f0ff30c2b079fe5be84861c312c7ebeedb03fc11b63f223961a8442fb401004bdb6fa0447e41b858798390b0f130d)
(k 7 14 0xfcdc2a17c9a27eb460fc543380f3ed7d7768d1e58005f5863f3f50fc3fc3fcb2fd2b87e034fc3c5433bba44d13b0fc5f2304cc0fb86e18fcfd4c1cbdfa34306a065f454790c37d3f5351867ea3ee5cad1dcaf9460fd5c3eb35855e3fa35f71f41e6468fa261e182865fa6e1986aee568d47dc2b79a30d0b))
(br 123
(k 7 12 0x28d0496152b1b8490b210c55f078489e0b03c16966e17c169242046166e24908519be587984615c52b2f1aa6e05b23d53b9be663086f1a4c88256f3a292ae1aca34999041d523147aa03fb47aa46d1492b150eebe0f1b82324af83ccad2c12f941e1a13d479d1730cb77790f4921c3)
(br 158
(k 8 13 0xa80fabeaf83a3caee1ee85779175f4241fae8165f7902c5e3f7d212642f0b1f9b81f9412a85d1b97e8742c7b31cb6f23c9541ad22a96a82608f22236babfca01b7d09060919f9b87e420fddc36121fe1827e6e1782282044bddc3ff088d8481a3f21cb5d01b86248964935124fa38ae869084b41370b1e45d06de46a3e9e4341fcbe9f9093a20b0df44d7c0905f6fa3ea1e4542f37d0d0fb86245f4247d373f990f)
(br 179
(k 8 12 0x6e0842cbf109f57e8c60af8faa70846e472aaa0868cdd7d03cdcfc0ba82fa560902c841bbe8058be44f0f3079b91a5837519181e120eba3e55f0ef1a1e1a4236048eb3bd19081207995be8178919092c2a1583c1e6fa6e7f96317747d62849966e18a82be3fe0486ec53f037cb1b085dc3c199b85a18119b9f72c11aa8865d41254955f539de951da30bf46370de508cce1ad047d4515c52b2f)
(k 6 9 0xa3cb05713c506cee0ea2be9e4333c9168d7c0855c6e5fa1b841131be2b94743e8846e1a1e3c9f4460bcdbe2615ed86e2b6133a30b))))))))
(br 146
(br 149
(br 76
(k 7 11 0xe916ead2c042f05be30d594052c3dc178a81ee96169edcd44ac03dc026a1580504e7461980433775701ef8655eaa584836b8a45cca30b0560c5777211dd221445f22c20172b221a80bf85f6418025ad2539ecd4514895c422f953337)
(br 92
(k 7 10 0x145fcae14575c4618a2163ea15c1602760adfcc757b57d07c0dad1236a6a07b98574c72e8d40433388570b0195a320c8315be80faa58f8773b57aeb8dd8c3091ec7d254ffc7d1fb016f958011b418baee43ca07b8365e1dcbc241ddf55dbc48bf80135a351c5)
(k 8 12 0xae44e377da0566f2208565c4fd42d644dc575195e38c12b069060ed6444a21f76cae4401a31fd46e3963d83cc370ff01e62b83dc3fcdcbe4b90f6020f70ff1c42da3cb2b07e2b7d0ff0c3443e52cfa1e61b8771f9715183707cbd87c3cc3fd641be185a560869cb23babcedc6ed744b0e6a24b0050f53992c3cc34258f8613b5d0e2772b76b20f6eeae3eaea8ca312df58aca3e895a30f5336f071775d51946de628c3d4cc8471488962f011c428828be45841445ec322258bc05fc570047e42051b4c2012f33370b)))
(br 145
(k 7 12 0xee0e910590f7d18f0c3228f0c32266de0441cef187463c1f58446446f17922fa3f907b8dc7d24b0998980e2f837610b8f0507cc420310f561332f0e4058b6626a1d617d0627f61168a5891610a8ee08256fac3a21f584cdbc041a998fab20ccfa160ee6a0e6931ef1c8356f9026fac27701af)
(br 169
(k 8 13 0x774b1dc4c4b010a8020d256b75ea203544023752ce59cc40c84d4400a8d1801a30f50842c8b2223ece03e32ce05146cade0f98144d45cc0bc4d4419afe829b802110283c87cf61f3ca6e98b381c8098a8a58581fa9a873ca0e492b662960c53b0d6d4455ea2fe0e794621076ade01c5150ce3e62ea83bda9ad78b53b9a80d1af8ce0efca591e6ed9f7c6701444a3af5115fd677015d)
(br 177
(k 7 12 0x951bcd4652c042ecbe0b0bb765f0dc2f3585fc4c2e8266aff5e0beb2020056c5d59af15176cb071cb597f951bb76ba419fd7c512ea8c6e1b826fa0c84d45fc2c14791e402da008955915190625606812c202158050bddbb0733f2b2f83f930868fc0a16a22e80a16190a27d1e46a1ea165d610e6160f35d8160f37d95597f67)
(k 7 11 0x85dd2e9402d642fa89656c35fc4aa883121ef009465b1dd2c39f59dc86963c1f07d2b1e0c52c0464106bede020ba566f2fad946b35e03f2f8c484560c17c62422a3201a5605b1564bc19dd7f6732c9e2edd8bb7f2ed743ebf9772d640ebb9657c2cbf81d19370b0533)))))
(br 151
(br 179
(k 7 10 0x3bd1b78be51858770f96398a582e87a906fa2251a88fe660a028f635208eb5d1aacc88a82db0978842dbd82862a314662420c8fc21314bd16707d131f5bd840937bb883212c82c833f0557)
(br 176
(k 8 14 0x61d504f452e74156a87751139106282c3d7f5f4221670c1608947a29dd54b068e4845f5fcd11a26dc951344c205e4899c3267149923d53cc2c45f43c4e8be31111b44e87ea9560f110b350c5aa2ac2c1e60f1fcc445ec1f53a16eec21ce2261c3d14b1389011613dbb8fe1f44c3c0f3fbda0e443fbd998284b4785e7f0a998a321062ee97a3926192c1c66a1e265192d85dcc3d1146c56f03de4b45bc3c4cd1c36d8967)
(k 6 10 0x591022678905d67324c2971f3a3545d112f30831f1117991390de962123d5c1844f44ce3440ac268ea86f6d107459c411f88aec4811570c21e30ab898211f6701e6a7b053343)))
(br 111
(br 149
(br 166
(k 6 8 0xc2a19117cccc52f8c2ba0b1c655640b1595ebe09508893328645854421097427f22fe381797c8497f14259b8842c05908eb3f9314dcc25e4b2b01)
(br 196
(k 7 9 0x1b80f090c4dc090ac626e025e1b80fab89080e6e1e72178e29625958ba1d12c49058ebe8c48401492660f0ff00401337d37bb0c425809b807d8797c8483a0bcdf14acc52585e711d0122fc505838a457f6ac2f013f90f5f51)
(k 8 12 0x9607e490f2f03c71bb18a5848715f2ecbdc41be9f8c484309781630aeb987e1e1c6ec5d414b590865e05a5818645743fc16245c47d7bcb3f0c7ef4b01c61910097989b8594fb16584df0c5595d3f1087817af8254400b8908e8012f04f3178beac9445e013f084012f31373302c108596c3c4ec185b9d7b0161e5917c7dc52c0ae758af675a25c57433008f68300838f68300ad87bdb0085ea018391370d)))
(br 125
(k 7 11 0x112070f0629603714961251a3f331dbbdd096bb09f78048f05e660e9a8c80e02a2be20e44c70701bde1a9cc48480e5da74010698a5803d7a880e03465605f3bac5bb0726a18794342caf00d186581a16a3223d87706da9a83b981628d0c1a1e609d0ff3539196f21b769628c6a0ff43017981c35ed772caf1c8051c97b9a82f71305eef29d4b0d0b0f59)
(k 7 13 0x37578084b591c851bea18440451d7a8c895e258086ebb0e21a3d99ac804dc43c44e40d6ec350f5b2e9764b5183c6fce518dccc04141a9f8e41a07f2ca62a49a8920d57f14e21e1dc2beb2f11d65693475ea20e618129212425f40b297aa117d1989976391766a0d03ccca30652df5641624418696418ee99631373912c1c4346a1886a1faa967226af9d)))
(br 166
(br 81
(br 179
(k 6 9 0xacd59d84771ad792a16e56bccc028583fad0f80a6aeec70718e6fb099ab816c51a8be45042a22b0bc702cb20ff14166e1acdcac2b096123)
(k 8 12 0x16c2a2ef12016eec2d59d0356791067aa2888a66c24881f7ef6d67890eece0d6445f6761314b3ab3a04cd41c346719cccae19db41fe98546443fd771bec267126a83a182dcacea449533066be146742c7c0f99a18248eea2563fa48974ed2fb7581351773507af05f68633ae86648914bbaa5fe24466865f0c3d550c89dada1599858fb9aa911defa058c7b5b4450842c4ada95d09a8664ad098a02e4467de0f7d5c70661ee17c8966b0b3711424399888a02f7c8a661ee562f856ba0b596123))
(br 86
(k 8 13 0x34624d1218384b0d9d2652a0b0661fe56c52309905e8d781943fe67148fbc67218fa4a8a80e4abbf459ebc5d1c5872a0f6291ac91e0fec21ace0665ea2a4ac343eef4ad08b67fb328664aad9b8c50f501c0b1f365eb3bc65a1896d244093361230dbd6d10dbd60e30c8861558f98c26def01f32b230ee560fdab648c79de02487dac2675ea216ebc770a2c2ff2225485ba10c1695af053312c0a7107cce07f544d5dc1c1f584cc95309df455c1f72da645d00d1f70f90beb1643502d04dc12c215c2c0d5b952301)
(k 8 12 0x1a25b619d0d161771a3be24b099c48615b186440e0d10b4bd533c4868314cc20a7d8bfc4b13d1d589430cc861cd9c2ba21a2334fb2fb7586aee0f5e0bc57c330b0781f120b607104cd3ecbec9116d2257b76a460158ee8a5ab83a68a5c4abc090766496198335744be86d6a838a80e9656461ee039a29613338894b2744c12f54c2d18903b38693a1acac5415a37440ecf5e112bece10e345f1f4b1968607ee57cac21952359)))
(br 171
(k 8 12 0x1c8380f749574e80fe9e74486ae9d27445bc022188b66ac2973a72261a3222a3ac664abff7abd787910868084ef46bc070def06add06a1e273a72ce0287f670ad784b9d03c5ace1a1bc714d1053141ace108ec33c537676bd446718a2d670d1a27633922a38b5fde0bed0c33844d40782b8839ba6eb7837d54b016b2dd679d3900b062b0ae4213cd2f74c4152887fdd37b3e28a21537013f)
(br 149
(k 7 12 0x2f83df45a19c2a4b10e5865731b8fe962587859cabe2fdaac8990f748c4891321f23b62643c9915c503ee075fd0c52cdfbc1bca8cb18979586d7f890a1152b0739462374b0f71c4912db98e22a18a7437c90b8a59226e07ddb42647dd6ddc0e17d8cfb667bd816991f7910842fb4b710f39)
(k 8 11 0x3dd6d235e12c44c50f297aaaf15070116f09ee9221cad8613b89888d62d965c43477f2cac2d1c98eaa5ce823d4442f113cf543fa79a6445f43c4c3fb0e67413ceacc40f308626ad1794e8880e68988d1137d1ca7587b6bc8da5907bb45c4058e44c0f83d6a16cb599dd54b890972248b6ebc1befc33079798c22c985dd2d6c30979c8ce9aa613542cceb0872b0bcb6a58d11309616b21f1213a1e26790767)))))))))
(br 134
(br 116
(br 90
(br 100
(k 7 11 0xae61e871951a9185939b882bf83b0fd0ef4416cee244906cebd89d07ab085b7b452c8236d03cc7c895b0fd1ab126ace83e46feae2568ecab7b17c4469daf9e781a581a06e880c0fd1d9a859439cf6d3a014920eaf3b7b57)
(k 8 13 0x2f049d13a6a711f17168ec112e64b231f55c24050fae6ae2601b0cc30140632737d5930c03193de50096c21f7b06bec4822bfbe828897d571300b912b8be96fa7a1e6043b6eaa580c4b115fc8c5f21dec76ae12114ee16dee1d2c73439fc1c6b61fa13a9eb6ee3d57b4b8900d897d2498217d4fe23f2f63d9dc3ab8981a52818716d22919fc439a9140319150f63b35573d31))
(br 74
(k 8 13 0x9439448c2c85e12466c82bf81ab6a0f31f70d890b2273a689c4146aa28346aa2a45842c8685b3b4554e8b1cd706854ace7eab8918d51d848764e93b9f52b206960331f768a79a1cbe16d931c311f754877033b09017820bf0ea5655c0b42d860589ce8160310b1f70d1300ab8b21683cd76160a0768a2543cc6322c202cb21a451daa7442fb48859951f7356a476e20bf6f45a1232aaabf8e4615a1782036d41e60587e0fd0ff02d7cb3823ee3bd9eb22cd6d484611bb84f767a2e88b219e8ac2165690cd94f7cbc13b0337)
(br 66
(br 178
(k 7 10 0x231bc7b22048180624454031b522466e1748e1f14fc0dc8c0657922460315c50478a0a818bdd8a1034f42696030f4094b18afa2d37231727d3d0137bcf37570b05d7d0305d3f231f4089fa7a84603bf15c559)
(br 194
(k 8 12 0x57896e212d446e92be12dc5644e9e8462bda9b858274f46e2e17762bc30b79ab0f1e04584055c6f05e6de1304cff4030e0e16c8c0586ab8fc82f2303ef5eae1457c156f0ee26018707b5c5057a4afbd817055757c11a245eefab2e2c70ae120b48cdc06a588c7b573d0b00104979195e070c8a8123d07a167fa0982ade5e6af8bca057149d2b861c52337070a29195f14f42b88cdc230f992cae7a12c6c3315515f0f3)
(k 7 11 0x2448c066d17c5f438b5350bc557003244d5aebe1e6ba0af1915910df8a03cd7d441c0600eb4c203805bc092cd7abbd844b88235b023370adac8a27143411ad794385b48c0be48d13ab6b8aba2be1c7a1e80e896f2f902a89c55904b13890b7b2d)))
(br 146
(k 8 13 0x230dec83fe1b02ae601846963796be1f40a1b522fa466e1740c0e23f6be3b5d0bee23e464780496951b6455cf42c38ec80fb896862be1c765ec7d418af8315f6cbd87980e2463f72a0a95c7d7c9508c7cb41501f216aef7ca06a71d9233640c0307c3080ae203d95d237300c04c89c48d2c2a189ca310b6cab9df080a0296e9606028fa160380edb8612c8c7d05710dcfa33ea41f584ed757dc0ee41f15d7dc2b88c7c5b4570910ef601c7c47c118f8d4db87a050bc559)
(br 162
(k 7 12 0x2b220f838c79121c1c0444a77546662ad97c40744a7409244f50f8abea016253a15e57b31c198f804daeaaee291823370a91f723c3005c4198281f054881c0407af02a0b6f43836078c39ca166e478a7e44a744ea25f5c4074488f0c3d2744608df627942c01ebc547a0f9ecb70d05034b7df10eda0d3f23c559)
(br 178
(k 8 10 0x463febe3b2015bc688cc141bef35f48cdc375eb142ee2f29e858061180c035dc500907984603d93b5f1cb0dd8a167e0bafa06c30dc1b9181473577d0b15e2a2e918460a05fefaba078a0182c25ce80c258b91e190e38828461d8181b3a97b207e9ea0b0505d4f53f15c55f10bd8607c40d2c2b88f0c05c505feba067e018170c39e1a973a3e918018497fbbc1f21f5cc7edfcf570be559)
(k 7 11 0xd911236be0fd04605370aebe2b86f14f42c118d824119b859f8574ee3896e2478168912c12df7a216ebccba0b713b07ba216cf5c45c0915cf41315cf57c2baeecbd8121195cf717841742ee4a74bddf5c4af368241a258f4462f8605cbc0a815af843091854110cefc14ff14131193a234b0221a170512cae7a2b8bc5124e8264b89717d0b59)))))))
(br 112
(br 151
(k 8 12 0x8172d974137f332f67488088fb85a55d904e1c11597f0d4ba430fc6b0e0680fb978f444d42c3c00be944357f165764414d14881f958ed750c0cc2c4c058986f0b676d19cba4399dfcac1450e2630cfed92ceda5a1b12548489e9d87a56344fea5740c1ea1c0401910020d4cc023ee1e1043eef27b0fd74ad0c1fa98b6471b782f72f3d1706f2f1e9ff826051bec117f13d350b1d6da7587a3797bb888f9b2351bc0a3d398876f1e9f811774880a36c3ea80bd66a16aa1ccb2fa309dd24173b964f4d5872b0d57)
(br 146
(br 102
(k 7 13 0x570f013c82f13b9195c342301d499a0875ff1f1057b5ec691f1f5014ce1e048669161014ce5777b535b7012ae03d6e5e46511920d0f05d901e815fcae3eaf65a8699a119ba0507365d677571f51f19c0fa868283ea7f1669e8784607d68460369a90b)
(br 109
(k 6 8 0x2d9a808064d57c56be4421c056c48b68415b01370be022a461bc005056d7c54248dcaf064043d7c6c479b4c735312bc02bed98707)
(br 179
(k 7 12 0x37879ba7e0a8460fdabc39890e0900e5717987dd2282de119bc7a208a82341090af8f0e626a0ae8215d05ef1c410f883f407c7d404abdaa0e39a82bf4c380ae5818db4af85e1e80d5787cbd906f0f245fc1a8380cdd9c1ebf87a1e0f980fdc89a8d6625e6e4606a1bb2911bdba1ab661c7aee34809e935c7570b)
(k 7 11 0x4c913d0f00e920d2b3108c3a098f55c23370dcfc2455c4c8f0da44f43c2c548b54100e261e6a1776489aa0b1a3ab22489dc438999d7ab90e2d95ddc15af0da1aa08a82417224606a1fa0c85e6d54fb76b986a822a1feb661c5a9b96a135721c0a479b43277670f0b076f))))
(br 161
(k 7 12 0x2c7a090f0120d0322bc66206419e315172b02f520f4242a577607a16048612f3d1b0f5dc3c41364fea4032375b0481d791bcb3d0b6eb0fdaa5046b1b1503cf19ead836188fc467a3a571961aa0919b9c606a2832b62a5e56020350c2e06ae8052eeb82e04ae97b82e6a1beba2e7e761a42eb61515a7eb55da959)
(br 111
(k 8 11 0xe0626e82048791801a1fbcb2b670702a379103f1af4c383806f2905ac121b86a0e03f8d6cacbc8c0401ebc547a0fc1c179981c3686c4f187e448685b38fa079785e121125eba820b8173f1f0bcdc37cbd8574cc0b0bedc5b9f878691ac81841adb1201a350f2b2f83b39ba17c543f0cc6a56bb220c8342e8be761f0f3507af06a15a1244240fe1c1c0b67f257c6092f012351)
(br 101
(k 7 11 0x54ce95ca23a03faee0f84897959ab0ab808590b0b83e6a065bca23a2b8ae512c95a181db51dcc3be54f79180a2a45a0afe179195c04cc6e8020a660352f2c878fb8b6443b9781e0a165fc5917bb83eeeb5480ad8ee451a8b21645c161e3ee078fcb6448c479aa1ac797e4803d645cbddb2b60d4bcb20b82e1a85878fb8b64674011f82e0b3502db23e658c202592b570d)
(k 7 12 0x1581601d9f7eec0f0ae071541007372ba0889670f0b6f01c7d08c480e0fbabd788c11ad8db1207675900ff7555dbc070eb3f780b43e1acfc66ea1c0a67304baedaf5102d6f1706ece6f0b02c77bc288bc7750e2bb782cdbb642c8f8b878b5520a3f83e4873301c7c913767013f8f))))))
(br 98
(br 111
(br 109
(k 7 11 0x10550687bc83086a58f60d0f310020e6ece06a0e6248b8d78658783848b0806e41a8368491610346155010f791cc1adca58aa3b8c2913f9449a87b882f01370042f1d0bcdc24454008fbad87eb2c34ab0045417809b85f65f10f2b61fa1e1d353123)
(k 8 15 0x76240e0b8180d0b0f01c3c878071903af31e9247868ce333cb08198811e18a996714b0b507670348cdc30c8d2c5f1501a060b85e820586919bf28cb1500cffa1f835dc0b356732c0d0b0fc1a2e461eb202f373d0301c06065879f8377cf62a72c1f5a066583ec3e60e6ece109b200e7c4c4bc16cbc5ac7a3a41e1c4201d1abbbcf1ba4bc3c65b58f44203fdac4f5178f4979b918be0bf2c3cc1f8672c3c1f30061bd22a5041b977208c1c0607f6446b071ac0f2c03fa1f20ebcf5f197988a8085d03a5))
(br 117
(br 161
(k 7 11 0x38cc40d1ac33bf76188313d1baec191b97ad8371897a2817989f5ecad0ebc8bb351954a08080f0d17d541ba18f2be174106611ea9a2e612f45047dcc107745aa8a3c87a2fe315a0d3d4f5034f6388bec32f296b6621ee152ba1fe2a5772cb95f59)
(k 7 9 0x8c1c3dc23370fd407cb5919d5e33abc311b809fc78b20f70c42e1f010373f018f05c0f01eb3739647aec0fbf5808461ee621a7a1fa83c59165743fc57a88d70f54ac922570048e572c488c7791b8091800c8bed7af8416f07b85e0d43f56d0e410105b6903a46bc7b57a445b0123513155))
(k 7 13 0xe7a2fa1b129d06e1fe3100f5b19919e8730f29d0f5967a52bc0652c6e0f596755511440f7c301607bc9aa62ae0623a9e0c55c46078685dd83dca27a07a2bcc61c055c71288b60c55c2d9887c38087daf2587b91aa80b0f32c163a0f55c2dbe8f47404007dadf0bc9e8780f1e4c492233d1d0f20d3d05b79d5234b0f70327400c3816873d5707749571247a7d5d03a5ab)))
(br 102
(br 111
(br 82
(k 8 11 0x1120386a660a0092d9c6d86919120a8cc145d035dc82463ac4b152883a240b8f8611f1d88209555d232f77100ece0fc5c3f25e58436e47860710d0f53e828f444df9912e51bbb99a2f7748dc00e6922df644bf8be9ab393e25848db7b3886918581a5d0012f115002c32f16735402fa6e05badd5a93d97415155f4d5c41505d6cbaf2058673702c1f32f765ae84817bbcad861355d173b03)
(k 8 10 0x1bace1b8280119146be440a8280b37076ef86ce0e0db86ce30c352e24610dc041615574551f4161a3ee217c714b412d4370c8c55032fa961daa4546117486821a87dd521a6e0608d556e0280c388691b98060d61a0a17cae56e8d2f2337d904b0d8908c0d890b04b0d89dd0340e035f41f67890348c359b99bd8258a83a242e836a47667a244b61199121a3e46e21b85406b485c5aea84576a408cdcba12173b03e5))
(br 117
(k 7 12 0x17c1eaa1db941f3e0d61e3f93d712ec7a003ca3e00a7cf957740ec1dbc01a96e33a13f9e960faa034720ece0ff4ccbf5707fb9e95d103d78719f13ba2710d23c32a44fa793e792eaa87e08a5d4dc9537601f7791f12a40fbf5aa432f2d36e324414ba95d1c4f20d1da185d3b9f0f03)
(br 113
(br 161
(k 6 8 0x6fb21a0b9d9b23ea58dc175d9da785d2f716c8dcf0d174fea45d5daa8ae18554d93b5d0ecf24faa46a177605ee76ba79170f45ee678f2b7521f4fc5e371f70d0f)
(k 7 11 0x1f3e5b8e7726c8843fc881cd43d541463cfc7d0cc46ca174441f2038687a8355b3647c2306a7fafafe047da1eba5eeaa2edfc014893e461e7ae25d8dc7a001e51f079f00f3e47ecaaee817b879e83e079e81181f943080878fcf8b8e52b83cf4728fcf8a9388f922719555bb2342f76cae53c3707c7d552aa0c23e2d3f122fe573de51c41abe9c594370d5f4bc7d3d0f0d0b))
(k 4 8 0x7b3a890974a9f065b2aa0667c3ce2dd51))))
(br 111
(k 7 11 0x1c54a00946440773b350f0d4e2020a51070e21ec3e9416240387801fb5243dec1baa891449a8915d550f710343b8783a445d07f47c1a174071f0f35713901e6a04bd85d05710123079548ec68791d4f0e27913d4192111490bc8c7a1c4ba6afa1ea503e8f4ec3d7418e08ec121e6343b0f171d08cfa3d370103)
(br 113
(k 7 11 0x4753c3307d355b0fd399ae0d1f4d42c3c87066f6032f01fca0d43df42e947170817ca3e801031d0055c6e07bb8a7803dc3f4d40d774f438921d9c45efae003c6fa6a1b81eee21a161e7a1c4033952a7832f28dcfa03ba1d81b1a0ec0f942d0f81fe53885a6e1a02a50b3f10e0ba555)
(k 7 11 0x2747a5108c5725ce84b3f8f096495700685eaa5ced28a200ab8a287235510e38859183ba7bc83b80ee80d1f1d85f28394f3157017ca5281a71394f01ee161f3a7a02c492f02f74dd274925eae17892e60b4b8d0f54a52e78f6791dc0276ae1e83b9da29c804753c0f43dc3d2497ad84f4b248f43ec49730c44ed2a4831a53d0b0f03ab)))))))
(br 109
(br 98
(br 167
(br 166
(br 194
(k 6 9 0x82be13c46c83b21925bb22e57cadd91f10fd05f0e1f73b97cfd40381fa13f49c3c56cfc71ad9e807caf883fa5f6b67580f1fd2fb071b990743f3039f4072db9172249fc8b6072f11b0f0b)
(br 164
(k 6 7 0xefd64e3b8fb83fa910363f60f4268a4476e283c1c1f713fc0f0e03bb8fe97d8733f30d44e1f79161)
(br 214
(k 6 9 0xb6662846b22020bec4e1ac8b08c20fe938026ab62e87f5222a4ba3f6b742463be843303f63faee5f6139dcd41c27f9881ee9503dcbeca1eb30b2826a13dd1)
(k 8 13 0x4aada840f2fb2441f75b01077998fe97d83b441d01c020f11a20765732546a2fb24405a35fb72689a2e6621185f675f487dd947a03978c11a95a5f6460168d7e878580d8bcbef2c1e09d820397de5ec89f22eaf807f575870401c7f574bec4f935c505f7965f0f0baed27327042760ad8d4072fbd90f1016e787f5749c2e83e49d6c03b453e45b95ef0cc3099918660f70713e744bec1fb139adc800bf9892e67d0665f65b72187046a244f4362f2fb0f0b2ff))))
(br 82
(k 8 12 0x1220fce8274ee49c607b9185e0f79d5b002b7227a175a4861cc3f47d3fc34ad82ee497835313a43e454b4e2ad91a443482cc4e204e32d38a0eaa48877759a8321af586aee3e0e064ee3e0bc61c27eb3b8fe9d6770c9aad8270bcd48c35430275b230d41c2fb138270fd35430f931001235b1423e7e621c88da1cc6a7f3d6125c62f1357709c1f351907c52447e6139426a4397d8a135eb077107e63e079d1b)
(k 8 13 0x27fe889fe4606dc58a0e0fcc5e1e627f8073f9168db88373a1793fdf40723c614ff43c55d05b074f927438d5838d98a9fe3e48922fa0e9232f5b11ee72207c503dd1e4f99d7f0e24e3306c6d00817013697a7cad8ab3316da22d8fc7ce8e93a1b2d2b60cc882f69c501fb6a0390e66d262aa38cbc8f39c88e60e3783e67d17f190e438f9b2ada7c80fe404bc53a235b10e4443bad941949071b15)))
(br 149
(br 101
(k 7 11 0x3880d2596c3dddc3328c360784c8b09227f05e1f30907b8792e847706e3f9912f51d67f20161e20f7fb1f307bb28b61aa548723c61f996cab04c8b0b680fe68ce23fb4b6f301fcd187ba58fe86a09c45a3616d00961a31fd911c6960f03ddf4309dc3f1425daaa4610f791840f7058fe834eb0fd83f6c2db460580b7fb2f375b01)
(br 111
(k 7 10 0xdfa2f577096a971ab3142a1dcbc43c9621c3c96fea4387f356cb422d82f1c53143c09a31b998ab09ea52dc437259461ba8ea5ce458477074967121e8dbe401cb61ef22d81c309fca1c7f68efc3f9438dd221ba1c1c1bf485b3f9e32fc51464b6f3146963fa07a1c6e1ba58c2e92f5ba901)
(br 141
(k 3 4 0x241bd484509c56d)
(br 116
(k 7 12 0x24402b618474cdf4619d0871a87ddb6249119b0d185e151b5cc71ada58023a00475f53a5090e350bd85b42f2d80d1b7c8072f1989d611b4340e12cc44b7d010da013087e83b320ba35bbf12c912f198da4c82c046d28c047f43739b0add48015b0076500f4c38078b2d09b40d4171f5b0f1152b68a025e3f8743170904e32f3309c5)
(k 7 9 0x677e01f2b603521b50c185b514011f99c52841f09dda6a0587c7ddb407b99b0922eb308620d00b4fd38c7ed85b56c04bc0f718a0e9102c0b312a504056c43878166e6636804b2870581a96c052c3dd9403dd96847b2447ddb491613648203c3964161a7141eea95b012f55)))))
(br 179
(k 7 11 0x615b0c8424ba50415b190b6c219375fd9ccc51f586a1b47dfac3409979941b9fd9eb080f3f16d3e43616dbd54643bd192ca3059f8ee1a0a82dbe964402c0b43f49c52c25858bcdd3e402cdc87c56f550e206bfa8777903cdf8d2c6c43b78363e1e58235ad37c3fa3eee21f14718d83fbde0f74beba307)
(k 8 13 0x10f8a3141d3e491a503404bfb0803dd6c06e620f5b0f72f610d9d3d01d89610da0dae793a31291066776143a500b1786ce9e9544c2d8cc0b3f7f0796d06c65ec1c7f0a377a51322489a56d03e9f21b528c891c509f23e6fd18f431fc3d178981787c49fdb47f123a21102c5f921f1e11eb73a114f2db121cdfc31799104c89fa163e795b9da9225a584359c1c5cd0c1cd8514457b23c38b9b0a19f887436f0e61fa048ddbc46d185c46c388cb1f0e0480f8f876f101c73711bc51f3f3))))
(br 102
(br 112
(br 86
(k 7 13 0xd996c878020d5d0e6175041facbb203cbc5d273118041b3201db51e0281c046700bb80e320f88bfea67c7c2a67db2828a07f97dd9a28cbee020d2d3a401a303e6da1ea33b98ce6eaa1617f85feca2e8d71fa30015d8f7046babe676824c8fd4650fd0f43)
(k 7 11 0x1761ea00e16aae6154171f5f52193e550b0f652bc23550044ff2a91bc823550b0d411a09d81a9a4cebc0a4e860ca74550d838733e8d8320b5517b385e0a0bc6caa463e5f2186442bc46da6100be99a1b48c3d42e8c19032660a04c8bf9322a82f1990b8fafa9ae3fe681fa7f178fa18054f30323ea2a87eb284880d180afe338ca359155cd0b0f3d))
(br 84
(br 82
(k 7 10 0x263a43d45e1b4b112264f9540f98986b380da501ccf3e2e87c03df9bc8eb711cd8407489a86aa82b289e60fd13cf2c6583cd3cc0f72fd9fec0dcb2f16fb00f7b92f17f1033bcb284cbc40659402ff60909be97b8910128cfe2f24555940cbca759c1f313cd3d)
(k 7 10 0x17c8fd18fc9f068f21ea4f835cc6e0292a098be47c3ce8f3411abe8c51b28f47ecd2f4130f39f90d2d0760d8feb81f73258366e1a2f4168c0fcf83411abc6e8c3ce343ebf86e07a8dc14cc008cabc371f8c2370d1841905fa6ac3760aff22015e47f25f4a8c05370706eda75b881ea07a8bcdc36d79c46d9173612355))
(br 105
(k 6 9 0x5d97c7e0fa028f07b8ab28fcc154360e02961c65f23fe1bdd8518fdca34aabe001b9e31b065552c07f8b4a38db93f67)
(br 70
(k 7 11 0x1b5227fc68259959e949fe0be96821f6643cf47c245fd5e0f8cbe86700a34345daf0fd1aa80d0f0015d9103aa82a9b8097f93e8a0d4a5413b430130d01d557532064ec23372a6767c7dec08cbe4014b1b1fc961eee43e430f3d01c5d230472b1a2f92a615d1f5571)
(k 8 13 0x1540bd047d19cca76aabe3e8aa9fa914a9f4127cbaaa765f200432aa01c04554f91a0a5dc855d94f89f4bb919c36861e1184b2f99415541ccbe48c9636245467f08d2ee4f4469f8555d00f5e024bfc8e7c3f9e8b97c808d55743fc3691cfa587e27f8861f412a97c81f7325a8e37641e97c87aca1302e3e0e51439790f89fe86768219482962e8e43ee7521525feba790faadd80201554af00cf8722e5fe05c9c9f0d8d13e023904c35a42a575547af20d8d28dd90b8f8fea306c9fe760d93fc7a131f430f2f771)))))
(br 82
(br 112
(br 164
(k 7 12 0x9fe1f9c785da500a01eb17d88f3d09b0d18585d4ff0038347da1183289491af227a002d2ed0fd1225f7327e3604d3fc0727f8268f0c9e85817cf584f1d72fb071b013a307771f0fc49093789fe3f870c2ebaf248fc7a3619e24338d83bb938064f40fd3f053303466463890f1e7e60685419a161a7afe009dc5f66b8fd868e440482f0b13a3891f7)
(br 84
(br 146
(k 7 11 0x134787a320a662d9c4050483dccc5b6d06ab602460bc48c13cdfebc4c30868335e00919e85f2f01fbdaca3d0503d45e20cb293cdbe442307cde0211924de050872f14107cd94178a789fc4be57816f4bc4cbec0091812af4937817ac050015b656f1907)
(k 8 11 0x327a664ff35c1f987e66a3ea3f1e0498f79610273a3f463a01dbc178af4bca3199e828089fe27f988361f70267a1b1f35026017f10267b9a17cbc133dbd001eb3bd68ee6a3f463d80cb2d0877b500be80fd2f131f9faf002009a8d8bd094ff3bc368fb286616cbdb474610f5b75c2d9e85fb3d2f9780d19ae1fe84daf61b5f5423e0f80cf91861d70f6f41b0fcc0a7a3e3280a7afe378145f651e83d1b87e3d9cbec24a7899c3d650147b7a5e07d49e2f60fe49e63ea3e0bc4911f33dcd0bc373b9e89fe2fa9bd130d))
(br 54
(br 194
(k 7 11 0x231f98463f3873f0becee28c3f56c367b323780d48c056cf45c37838de653f30fc4f12f05d905e1fa19cbd041f9a09d27e2f870465e33832020e3f31b5f1d21f98daf8367a065bc5bc118380e229e60c9bc2d6bc1c7e6beca1b4ee3b9b41c8cbe4ce0afeb0c82998eeeb1dd6ceb1fd2302f5f3f90be4125f1fd07019f)
(br 179
(k 6 10 0x7e2f5b438a92ff3dcf82998286a67c140d1ec7e5a1aaa8d352b6466b80c9e9dc6c9f8d97f9383fd92f85ff323ee5591037ae1bc0fe83e7acfcbfc9c8721dbc34f583523c75f5507)
(k 8 12 0x3f5d4ff4fd48913d00e912302afaa91e21cbe6f4ff0d8279923da4fcaac23a4cbb5ae353b5542ea7c8c230f70aa9f230901464bfdec4881c14a1230bef5c1f98140ed21e81cbef2226496c734c836d2da39b0b3868554f867465f6264fd4655c11a8661f987dc195b0667f441af5943920fc3e56c1c9c00397f97d93cfe687b7a01e7c1d31cd57d56d4bd2a407273f0099f0161ccc27075569af)))
(br 44
(br 194
(k 6 11 0x1d8e2087e804ebc023e23509da43f76413378f43d2f90ede1fa0bcc77a33506a0cf8674101c041b1ed782ff1acf918b839c5e20e439f9af8d93e1b3d99)
(k 8 11 0x4fd4919521f893d78220f7309969f130d034354fe68bea51ede847ae0201c47b206cf81a6a2be7c0557807646131c0419a46bc026abe1fa13846071240bdbb203abe7f2d542bc9c995486de81a0093eb8012303843829988c8707cb556928dae65947323a06f343dbd06f5c04993b4d5ec3d0de2e820f437be0db993ff2c1ed4cc868922321c2302ec83611c3af87e8231b1244605d9cb5579))
(k 7 10 0x1e86c0437808345c659ecc94606c075c1b7b1bc920fd20aaec80d7f10f6f4038085f61bae0076443d78043f50d993f013870710e0f96aa0fc1a7ea0fd57a81b028fcc3f7646f1e8140e2e0fcc0fdd90061cfc3f33d991f5f5)))))
(br 108
(k 8 12 0x10e7f25f233a4988125e69401a31c40f91d1cf908275eebc0f9bd91817dd78367401a31f9f5f650870f32f908c231f98f801231f99fc87e608e7d460d2f10b5f00caf884710907af084890923491b10c1b90ee2bea8d1f01f673d900e6e0967026bc448d91a49f8460102fb1f03e432fb1f70fb0fa3e2ff38cbeddd3e0f8bfc478f97d8d8799c69d11a49ae1b47dce449328bc4f233be8f81f9f2ff2453a07b9197d80f7057f0b3d)
(br 84
(k 7 12 0x497a246c8d24de03dcbc0f7230e4de23911f99e8009cc3a35a32f23dd2099781fcd6440e2673044e61d8f1a2f232caaa73801351546594a307b8221d8f1daaa320df9c5e02665e8013565233d05)
(k 7 13 0x16d541c8c540641ebc508383aee46362a83e0d0090f5e4690c3f1e3469d0f4dc93a209d0f89a87e87606ceae8f90c06d247c5daf2f60483082c3aa93fc7a194fcc8957a487e67a36e213fd4646af03c8fbc8d284636020041ca11a94248b0805e48d541aa8caa248da78836550d53c43f4049aa8c3c44f100e3f34f11b411fc7))))
(br 86
(br 112
(br 146
(k 6 9 0x3b487e81fe03a0cf8f80e34af8008fe0847533e1e2038a974bf9da01a30f1046da0899e3c1f3438087a9cc008382d0123370b)
(br 66
(k 7 10 0x4f974049d464fd484880bfa8c1183e6e96701370b0da464888c05141853e48c230136400cfd187881f9aeec87e69f26e87e601879f5f5003460f123c07010f511ece231f980e026e163e0fcc374f90f35181501e1d9430b280e03464e0dc275f3ed0030e1fb023dabe6d907e66e1f988e1d3e574006943d43f3370b3b43)
(k 7 11 0x10fa207af2ec040fce657d5463e0dc7dcee1b1840765874309d3e10e1e33e991f1fcde871b8588a1f1df424634887a11faf00f94f8f9b2d20b330dab64602be3523053e406afa80d87880ecb482e878ec85d0f14f91f0a307af06eda46518cc51c8afb846910d010b2d)))
(br 100
(k 7 12 0x1ccaa8d0f496823d83eaa03fee23e5a2aa372d3206455d2118fccdd043cc1c477a307af022b69dced040dc6d04aaf63ba25c48961234902a0cb2d78fcf748f51a94820dc8ca3748911987f9b82aa8aa76a568ca334a557c41f4e8dc3fc553868c7634231c6bc4a919a46928d3b2a3ec2388c34637012d0b)
(k 7 10 0x370b2f89d8a30b1386e9dc7a8c7dc76344e8dc2c1b85af8801370dc3fc375f0ec68798a38d036ce233728c0767118486e10c231f98f9ba083fe1f983f31d1ffd12fc68798ab748e211d1849bc2308c0e026e5a03b1a6e1e603761a32d310b4f9)))
(k 7 12 0xe974bfc43838fb8dd8050fa83cdc4578385a4746004f42f1038487a9224881dbdcc191be44310711a58580b016440507244e202d0e09715d368614905d19187a80571016447101f7168d7d183b98416f126bc492315d9)))))
(br 149
(br 116
(br 98
(br 89
(br 76
(k 7 11 0x2733c34cbc1074c12d0b013c7887fa081ee1dcb04e9ee43d18743f40e87edc8a33504e9ee1fa2d06b220133c345d3c6d403fa0e4e20cffc3560cfff3c345d0ccb027840fd5f068b0e5946179e3a60ad46a304d584b507984e0dc1cf1745)
(br 58
(k 8 13 0xee1f3961f12708d1fb5ae5b1e5406c3c6d574c707e8f982558f8580fd8d254c128e543c4bfc106e4045193aa41a20aeeada82ffc128e542c0701f28202771f2d04e07c8f809c413805aa1f1f105d48711fb0bff0438b085fab6a07f5c47d74741dd0c9cba2e8f83e820590c1f11f6d01f3cb371fcde2fa123983ecab51780fd1f77f0d59123aa1f01697f8bf56d43eba2d40ea4184bcdc9ccf3281f1f77f06fbe73b50d17)
(br 70
(k 7 11 0xe10368b965c9143f4410dc3c40d878ae80ddacab04372fb22e5af88a2b516a47122aa43f4219172c1e207b8dc3f57474b9086456d06e58ba1f07d04432287db47f0d0fd591523b9851674457d12245d73717)
(br 64
(k 8 13 0x347dc4e09c74b28a036e7e582d1474450f8356402c7dc40b0d165a23e87baec788fc8711d2c82fbb7897efe24f1410b2fbc23788745a1e2ba164dc6aae9061b3a71cb08a5d2ac3674e27d0b31a6e1fb6a1c4742d5d0032d87c887711f11d0fd0b49d08baa27711dcb0b42c4e8fe25f57d1b82f3c1f11f04e5feb55d59a906ce6e12c88739af8b5c22f8acae86154d680dd1177573c590d96e540f9678025fe6781b3788497fb09390e1b2fbcb1b5d27317e0249068615b6d0f7142611b2ce187e85f57d0ba3)
(k 6 8 0x468e62faa481fe5f78dcb10c71b50b6a50416ae80d8e8b5743c46097b8b42c18515533a3717bb)))))
(br 84
(k 7 11 0x37f978b8c25f4a305d1d28cb6ff9472b0476ec3c47d157d27dbb0754662092c2360ee612d2f0f984aac3097aadf795cc493a57a5e13cc4f3571e9787ccc41f31683e654abbedc8004da913f916b08f991a07dea4b4bccf7de537)
(br 64
(br 180
(k 7 14 0x3870d0e3a061a3bf5f030d1b9af8e6e11d2ce181f3329cdc46100d1c38fe80f306d0e45a303e657cb21c2a820fd21c3c6d57c0ff9e817dda818a87130d4c38e86eb27f228e1c1f903c6d546be59112e23b4243b847343af8e68721c3f4874103f76bc23a07d6a5ad4ab8dc6716b52de2e6b2fa0b72a13b0d181f343ea922c3520cc3e47c05ffab463fa61b52d)
(br 108
(k 6 7 0xc31422fba38702b86146de2e6fab24a87c950fce9c4737d05f63e8f87c83e6a03e49fa3eb595a35f)
(k 8 11 0x7d70968e637591f21cfae11d04e451d0a3271de104e3a2d0f109517fd193acf685f1687887c0ffa1c1ff5a4aac9225b461f4e6151b8f90e0109dc48a0dc7fc363ec3d48e8f882d0f108a71271d06c2d9e8ff9642fb4a85a1d2787a3ed0fd0368e8fca282d1fb5aca82a370e8fa1e617cfae6872446637465f61f474248b2fa5ffca0dd646d992e3da3b6a0be36459fd0bfc5a0486d0e3bdb464e1f4dc5a0e6120dc3067730c2de26f9efab200c6145cf07fca31ba490efa5fe00ed43e42fb5a90e7d45ad1da9cb)))
(br 74
(k 7 11 0x5f0e05f45897d438bdfc7d19631093643099988d978276098c38e82f0913cc3a6098c3ab85e27ac39f47dbb1f43cc6197859d51799df795cc5dd483fe3e60d80ffd11ff4902f10fd1ff32c1fab2fa167942f10ff2b87722e583a2d0fd0f70229cd85bc437960fda92f37)
(br 79
(k 7 12 0xc28a22978990ff3842fe507987e946ffa3b8ee668616c054203ff84839e01bb8e32f6103cd82a37fd451d264ee870a106ad8ce740fd2cd18120f743be8f81998c39650d5c7703e7b7ca079d183b8ba1914c443d7beb98198f8364e3a438bc1ddbe9034018ea28870f716e857674332d802450cc060b4bd6d7477140db380d9fcaf9e8b630a294201308d9780fd0dacbb20ffe187a30f1)
(k 7 10 0x5f37491966e5e2f8f981d417d02f137411052407d5c5ac89ba083c47cccb32df4451f32b85e0bdcde30e3e61e3c38a3140341f487880f11baea087cc2d0bb9dd84cd1b14373055c5c13998ea1860e59b997460bc7d03cf1d4531))))))
(br 102
(br 64
(br 91
(k 8 13 0x519c6a57e4862b6a4ad8d451467189038f84ba10cc7f43f66938fa0fb94870f98bf36dc7f52122c34619a5fec2ba038f968912d509f55427048b09ba29d9de2b8ded46ad6bbd16a456ea98433950c28bdf461980e331f10ccee079f1f8d0907c12e844b1fd1c5f47f941aa8a6adad6d489c38f28e27638d48fc68b8a1a93456a270f8e67f244dc07ebfa586e7f5a9782e2b87ec38fbc681f1f72d0d)
(br 147
(k 6 11 0x5baec382f871505d55710bf4ed2c4b00e2a4be9034ba068fcedf84ada868ecaa4a9681690e335f51d97f97c8bd1a4e038cc072d1f37)
(k 8 12 0x1552c6e0f81a3b5487e34aafa155f4a31545a6e05e2e33f98ff282f109557d610b0e70e368252c17c7e0a4b3f903fe0a4b43c69b8004c39a5fe104bfcbdc9c4b1b947b64abf85d412ffa933c4e3273d466d95192912ff5d550fcc73050e7b7123efae21cc125e04a58b517584ed3a6889e8efc1052ea44eed00425a0b09fc80d33e547dc2db447fea468a2a54ec049793c69b8468b905840228cbac20b097d03)))
(br 84
(k 7 11 0x1cdf7340fbea78faaa07a92ce606e181f76d01fa3ee1a6f1a0fa1ea375bd4844e699a9e63f0f5334dc3fb72dc503f8dc2654736186e3f33fbe868fb89521c69d8d75d07de541f70d2d1840d4abbcbc439cf255de778e73d7e45ff521b9a2773f8fccd117e986371f7336d07cc962f3f8fcc2f05e3324f37d33091fc662e07a8dc0f917edb8e27e6388967dd17f0d1fe5)
(br 74
(k 7 10 0x12d0620cfc3f94b373e89630978398b8fa1fa3ee7f864381296024bcfa04a58190e74b940d4f502468b789b87aa5c185e871129e687179ca65a79a58496e07dcbd7cd961b87b20fe73057d146da1706a586d4b344ce3fe1cdc5f4dc0d035cc0d45c30f3)
(k 7 11 0x7bf8316e1225a640b8352cff970ce107ccbe57f8a17c8990375c99a13e87983fe0a978e2df81706a0ce171e501f1716d06879a5afa8fa1f5049f8a2dd3c6ac184e3b034103e821e69612c4b034130cfa0fa093c3cc199dc7d524fc5bf45354da5d0714b0f30cc138a0bdf847e1867e1fb7e3b9c52f947c2e9d8c3e1015bf831960fd4bc33fe52743))))
(br 90
(br 100
(k 7 12 0x639698e76e61db14d4c11382ddb38b16d43c4713e8b41fa2a584a9c5388f88e277c71f01f617f00c0abf151c2fa13d4fa769fdcb569aa1f015847c43540cefb4740faf8c10309daee23a1af970e1f5b43e1fa308045ba1369fc9da5a28924e81f1453bd108a3a060ec183e5489c3e3ae2c78d)
(k 7 11 0xf9154203e663a5a3e98613df83c40be18835fbf1f01fedfcc7d7df42f941d31990459d075c6ec0ea2988106da768a62960be1d0f37d0963e1dc7c75c42d11474c42cf420e1fa42278c897f31fccbc42df40e93b056a419c42dc71f07cd121c475f42f941daf88756a1d9fc0ed847c475142d114742cc405ee3e20b1f21dc21f3451dc509))
(br 86
(br 99
(k 8 14 0xc46f1a06e1c199b97862370e25d8c4ec3d43b075f14b8301ff1a0de372c3ea7997ec5f507f9ba0807449dd0fd2a310441e17d02d2ff46e582da91c40e76826f7251836a345169331a622a4e23ee13eb96411fccde2fa4e2d02d37270f12ff05c763ba0c9d0c893ba0ce238b08ff2a4807dbef2aa4a365968873b0eefa07f97c52f950c1d54a2889e16697c43bab80fb7d890eebe297ca3e4381fefa4b0ec73e5171ca925487f844a79a484e1ff1ee5f1cb8dc302f372d0925f370c25e2892de5182a32d310b)
(br 103
(k 7 11 0x1ae8a433b8341168871703a1fb46179870ecb3b54b94079808439d9fcc1a090e832db918a48804bea17dceee41e6822f6a42dbff8ff29fc8c2078f2891ef311d20a2fb97e2968580fb0b3dde8a4c87d521fe389828a34514ec45388f8d14527344c9711840207523a0f816ae7283e1e73ebe0b60207832d8d)
(k 7 11 0x2f38663fe20f9cbc01e37683d30e014cc2dd7c483d30e161bc1702fce3e0bc3e51f41e61dc3c6cc81da5a0841a181fa3fca2d0fe5045418aba3fca2d0fa10c8a76a92f1d0fe4550424d185e20ce3619f1491d8d1bd9)))
(k 6 9 0x2dbb1f17c5a18ef8be6a160fa177a17546165b727a468c41c47ceeec2d0b5f5761d82f1912de50b4c42c24519da3403a480f863be394205711fd9)))))
(br 112
(br 84
(br 82
(k 7 11 0xb25e08f54fa8497f786e5e849f984ff1780c243dd24618bc3dc2e9e4ec87049bec7cfcd7c448010fd2fa337c574f39f113427d4ff0db226fb280e1e5b6459c13cd041eb0e2f01556f05e979a952284be8c77bc2b80c5591bb378122447cf8c035fb2fdf0c2e27e61223e7d60f3463e61e5542fa35fb611e5dd320b5040ff5d18e8e32fdaed847d7735013d)
(k 7 11 0x21cdc3d17dcdcbc04050416b2f330a3015587014a3871125e01332d6f143527e67e0f4041bcf8fd9c1bcf93e0d3f15b9b4752518670d3f2d0f25e4f30dcb71b978770f53ddf1a41a7eaab24f8030f710eaa02ae17802fa4ff0bc7e6363a0bcfc3f31797c814012d3c80f75f7d374f))
(br 99
(br 102
(k 6 9 0xad3fc03a7fc38d627f97c80fc32b7d01feb7336c9bc432f91465187fa185cacbc790061e8621a7f856658be56e1f3232d6e822b453d)
(br 98
(k 7 11 0x35386c0f913dbb01d2211584cc0e9983b960f772fdf01981aeeae9287c308b7a3f95d54608d4f2ee060cd168cbc3dc209222f10f987883a3e87ce447757cb3d07c6a8328d840f1b875e5aee08ee6a065e02039b42f11b0927d374105e7d37453f3)
(k 7 12 0x7a0f70067b761172d7a21b64be3c97ca0806b73f843331de113e5f21553ea3184d4be4043c4be9c3f33f8aa035707e6363a9e0ccee1ee279831036b0d6ae890f737be819ab81c3dc1b01870613bbe9e40cae244ee021d15c3e7bf761dd5c1f3916f3d03c4cb79007be0d43a1e2027a0772d240e98b79783e1f71246c07871521e21f9f3f30f)))
(br 79
(br 102
(k 7 11 0x3f0681aba01c9f1fd01036174c86888ac77008fcc0e1e80d013f055f51f0bc1b4f306c7bbe4ff16e1a15d1ccbc89f518d93fe10fa093c0fcfa8c0bfe7c04fea4a32b4513fc7e19eb8073b8f868561fa343)
(k 7 12 0x284f07af8fc0a5e06d0097d3d18772f030f721cfcf640f045cb00d069c0101f0dd8667700707de16c0a3fe025e3f33d2644f99c43169e43f4bc07b978f61c3c9f27f80083cf8a8753dbc00979321f9a189fe07b818430fd4cd1cf88e85d410ba99333f1a9fc21cbc040cc0f0e5e1ef461e2618f43f31b03dc7e70e0345c07e86f641b170f105d3c43f3432f0f2b))
(k 7 12 0xd69e3d0069e1acbc35878def80f351f94e8a006367e0da443d4fbe7b760749e0fc33f300a871ac6c1f8d97ec8362f0d4621f40cbb071b27cbc3c27cbe4d65e9e6e1047fc518ea643c0789f83fb0287cf8c3fb5fb0f2f06a69229c21b1f3f244361e0ffd3dd9e8084f87e182f0327fec819abaab0c5e0ee5f4e066e1ee00187417d08346208e8568419b482e3e5a27c54ae1d4f6f))))
(br 108
(br 74
(k 8 11 0x79be9464200346421e4ff03c3a0869e7c04f92770f09027670f539b8270f5381f5642066203ce1c076703c149fe0ce4e0143cc07440171a307d571668c147d0909124b0946910900b39b819f83ebbb082b277109c030d1c47e00cf89c3e8060c1100b8868f878d93e9f8210131042623e81807a98a49f4092171271d1238e004847e6e2004860c07849060121079b717d89d8409017d03370061a158492a10959aa610257c430df97cbec0c9c10e38ac6b028befa214387c8061a03c427d030901a31b)
(br 82
(br 123
(k 7 10 0x63ee92121e2018aee42b0b310a307018a9126b328165e2fa0eef3ce07d849460d1e40ee5270c7907779030930d8e2b0015b01b3aeef2077207de7c620d1ae0746008adf41580c3403a3790b3d)
(br 137
(k 4 6 0xaf09ebcee2d62789270ce70c237334909)
(k 8 12 0x1dde47e158570e7735c1b067a06946274f10576a548564ed21e20685fe4f72138276163eb9ec56f2362b81d2203a44547a175aa30cb6faee17d93b48621602c7d4090fa8347727c320cee5b31790305ba90d1e43c819c4bfc9c5083805110e81206e21ce7d370321c1c0a02dfe61824162a5a417debbc818710096cec07388f9a807c30183a0eb487dc49c7d46ce40b618fc035c883b90e3010d0b053d0ca2bb90564eb9170ac5bbc8196e019e8aee41f594bfb7050b0d0842f97d091b59)))
(br 98
(k 6 10 0xf4618377fca03dcf437724e0b22b861b0d07e65facf29f81bb93781cd7ee5f407151e87b83dbf0363e1e6054f40dc3b959a328d726f1f98c351bfe9f47a150f731)
(br 122
(k 7 9 0x1e6270426e365c8240c45a3004e21b0127a0fae1849792298819c828c3ccf724519461e67ada1b4847d1b20c10b2b69e87b87721e80c4f301e184ac81840d270c1268d6c0a0c47fc09c3033d0f7)
(k 8 11 0xf406c301a162dd945f372068fa270683fca86df67ee736a41ff195f4123e86c83019edf87a06dc8270cbd0050d1b1e8f85f283b43016721f9ecd481605ac88a0b011f9866619f98c3bf19c2d647c048192409c327e53f0f53e1241a1ef8603dcf4453fd91bc450f70f31ec451d310553e07b81ee3a15030022a1d1bbf07f7a07b81b5f7d0f303dc0f86acf28fe1be7e4ec3a621627f80f75f15e8be4df860ec04fe09ce4de591531c0d0b0187b9e8f6151f981f0d591bb94f)))))
(br 111
(br 102
(br 99
(k 7 13 0x61e582c05bbbe84125422d54f31c6ee4f3b9255aa27e5cb354d50f57187b88c2711f4e2961c6dc2b3ac9c0777174f8564b0b0f1f3ac01f59d72289cb0bc964880df5842f5b9982125f5a44032f0565eb7890f5d1138602c3cac6af58181fd19e1844999792c2d868c71199060e6a8046ae18af6cdb830bc4fa3392c3d586443316fc62f14b109f4332f0337)
(br 84
(k 7 10 0x1521e1dc3c663ed706e331f3f061e5078fcf83f11cae8c2331f05b6e0792d6e3ea0ad2c1e5efae5484b611f9f0e23e12f2c1e1f4bd857556ec019b95238aaa587da325b2844f2db84200979b998e27e6158774bc3508ee3c819c404050149621eb830f0d)
(br 64
(k 8 12 0x2f388ae8477084ac7f532b88967d57a44561ba8c6525be81896e2c2e62e90437170615d1f45e6ea327031f4421847d2dc43732d2cac047d0be4bca9b70bdd63e8065ec21082efa0a1e00efc01039780232b8908a8fa488e2de69e632b8c14068c24f221d64ef27d01027cfeb713f94b08d178819225f2fa0cd3ccbc07005fd42f33089f13f598404fe52cde0c1b8553cc2a9785e27e0bc6b384f3152b1fc4a313a18c2ba23d49e62265bcdd942d51e4f61f777142110fdbb8869421bea984ee1b9842ff7727174bc3)
(k 8 11 0x184020be4023e1e60cd3cf0c560840415078328c1e49c04540c28d0c3cc07a1a08832ae59060fe18861e61c5a47120d423ee861f6e1a15809cbff2d6e8bca2fa90603430f1703cc8e1b0837c30dcf2c23c80819524fe78be3e551e45d348fdbb885d410f3c60f51fc8789d0f33eb282715955e49145cb83bb4b0bee2619f5045b92f0c286dd2d461a6dc69d91f7105e4bc305627372568c040c03edd2c25f585e7223ead9bc18681f70d0bc9c8361a5803c18ac21710f1f178d))))
(br 98
(br 137
(k 6 9 0x28430a5c88db18746c203e505b66e926610fb61e36d6c3361a3af1ac73610c23b422f92a2f8f9868ca94a89c7634373985803f2cbe0ff2fb6b4b71)
(br 179
(k 7 12 0x21c16ec978845d91a0b312f32cbee17196ec84740b6ee1f6d63d1085e2178c695207e987017d2091e47fe5f9fc8077977e32f0f0bb3f9213a61c076b150f42f1213a51a092f3704f51fd9eafc9e620597ca3106fc9e631a2e9e4422e952f254d18781e60798f21e7a1fdd49b8b6a31e53c173c9e98e582e0587c83ae2372aca9cb79bb4b)
(k 8 14 0x1d247a399087a0f4dc1e16038cefcbc65f1812bee1dd06fccb0fb4b1241b9e40cf437211cc730f117c2e821c6a72d2caf226fc91038a8db8903c1e1fa44187aec4f3132c6e0dc331dcbbb0075a8789a48679cb0f2bcc4247901fb4279e50cc17e5197a6ec509868f641d31bf2f36421e5878cb95196426597ec95e33431d03f49e34d7af8549c4847401efcc52c793885e21db0f178d27)))
(br 100
(br 82
(br 179
(k 6 10 0x5f81939c4711f0fa065f82afa83d17ef83e3a024bceec70bc0a726a9e2152e209ce5e60ca907de92ff17c7e5e4e061e20bd6c6e0789da69270307dc58f1a108bce3050b)
(k 8 12 0x1d242cd40883c19ae108fb885d3b0300f060615d5579031ae1fe77100b06491f40fa403c1861830f29212065e0e8075b678760c178b8d74f7769a4bfcfcb038d2718e029a8be43aee3ba8416c7045ec1c6b20cbe40b659101408ae9123eca08412ba028847cbe4449a85fe4e3ae2548e24e3b976d477175c5a4c11a6a44f1a1c40977491e8582124d5a0c0ebeb0bc819c8120b0471c6b713f3))
(br 90
(k 6 11 0x7650fcdfd43f30145e0217819b87243afc04540183b754ec0ce40f8818efda4e8aaf00b061a858623ea34f24e06020d4e47e60d4e4023f31db728d277f5711d)
(k 7 13 0x71398e272011e43bb9398922a4e01e0c108fb885d3b031c45f2488151f71650c26e5d031521f711d390037d24b99220701ce21799c40c034f3eb20c14541797c80cdc449065e661539641b9218d530f68762e8a066a984891f1d21e2412e72cbfdc4749caf308270f8eb89f98468ec0c17463e8bc3f9212e41f0f105828e806518c4b90ff59fc814547d20c83272f37013f)))
(k 8 12 0x5e1f6e095010f337cb05e178c685f7834b373118f4603f68c3732c719fa3b9007a13c97a343c9c0f63507186452c2f56a8fac2066e489c471185e40d74e407f7066e7f21b87980303cd2cdd04188843107a34dcfe40f117495a3cb0f30f90480af86a1b8f892a0e8dcd57cc3518863c2d204327379109137274510d2a0e8dc9c139ba2818138ecab8e5922070246e0607e5fe2a879a5b8848c180ce27bc200f9cc31e4fa3d030921c912d9b8fe5860f34b415dbb))))
(br 113
(br 102
(br 101
(k 6 9 0x2060047e418048794278843d56f760f0b0aaa31f744061ee27c1aa31ff1382aa35bb8dc404388a806650f83b9)
(br 86
(k 7 10 0x1721961ed917bc6ae5c40109c8d5c9d88d5c93878baec0c0f9543703bb0430f37388680f8786c68e22e81ce22e87eed547d0b819ca0fd483ee1e1b7306003ca3e0306ea3d9002667fe50d0b)
(k 8 12 0x234160094668805f42cdb0301e0c2115202834f31fc2a109f5cf25c6e41c5cc7d83b90f3a2711e44b07c681f0f0b0b6f216ab6ee917db9830d02ebc8e65d7d83b91c45a7d0ccfe6107bc85dd81c5cc830dd98d0717d5db98587d61508061ee038bae30772caaa5193ef601e7fe1a1ffc881c1ff9f4340203ddc1e7e0c05ae53c378d0773ff8339878e939878b8fa17b81e550b79bb032f)))
(k 7 13 0x13e9e01dd9763f13e9e5e6e03cc041c88a1ee274fdca7845030798aa4f0df9e0eecf45d83cbb87b9cd061e46a1ee161e1ba78180f2783ec197938172f05d3c1602067e0580f187a700f70f309e0f9c329c4042c3c013882f745002711d830350b8e9fc83b07724e9e7a1420e77106232202c7ce103c2d75c4e43847e5ff72710e69e06709728d4f832755d9))
(br 115
(br 98
(k 8 13 0x9058952eb8aa84f4b10c8a871140cfc150e297d612f54573387550f471018f52c3fe4f031c34b07ccf426ec25e593c5f21cc5542ba197c279a5849b29e07c3e1c69384f4b0a81605d19f8155b04feb4b410b9cb4698c3aa83ca7dc9145187883c2c0f0befaa630e03c2eecf4043c8a82fbd54b1f49609772e551afa095e030670eae0ae1fdd52d80a598aa833f4514a35b7fd399f419b555c0f0e03879d5031501cfa07307d8feea8181de46d1b41e8d2f0c3ed782c075e6e4a305e2f21e160607f404d5034b3d0f7)
(k 8 12 0x24af807760857c4bbbc30963e81dd9f84b0f71c40f7b90fe445391143dcc53c12f0c61034512c711f327c18711f32b92e1eecf405496721693a71bd4f12d0e0f7a3c30c24e0487e1605c69083f93f1513cc120f7104161e3544e014f33f041010f74f4b031842a13ee51a4203884f581a09ad2c2b81e34714b007cba83aa96e2724692c061d54870580b21d2dc40b9102c0ce4109fc8e29e8705dd80b030f73dd9))
(br 102
(br 64
(k 7 10 0x106710ad3a710d04a809fb892a3d2ba30013f97b15202e201c9c3ea9839f06e797b17cac0dd6c343cb286f9e0f06aa021eb013f90bcdc3d0f7031521093818a9950fcf80f95d18f225ec922075d552a4ba2710cba7f279034fa08aa38938db3893f68b471a12a46703c5643d695790dc3)
(k 7 12 0xf43d079bd85b0103c1843af03e18d60ff0bcdb6013f9005e40c21c731f3d53f0027b2760ce33e3caab29065e043965683389e8d9790f21e1a07b9aeec0c432843e8a2290cf27103fa3f46da1c67c077610e8c5b90bc8bf3a710dc34b))
(br 100
(k 8 12 0x41272781ee01c3dee4ac0083dd06714f03dc01830f03dcac2b0ac043743e183dc2f38c1939e80207b98e021e21dbc020bdb407410f7020dae1b780403e187bdc95d182786e4fb4127c30de0c20f585ee7370102b0d07d9143cad8d5040422bc87a1e5052c3cc33281ff97bca595ea87b81906915a873eb1b80f0e83271421b9edb41c79913902bb98741807830d0dc79a903e794beb410155)
(k 6 9 0x3dc0f70331082cb2732c04fc13d5041f3378e59380e1ef861ac3c6206a1cb641b9179062fa08cb32d05ad2eecaf0181e32c3e8c228187f61fd01314b0f73d)))))))))
(br 99
(br 112
(br 137
(k 7 9 0x2a68c5ba7c8f86e0be4f961891d4f2bc3e0ea8c7096a8236ba8600c0e926f452b009b686c4a442f8f492c2060bb12661758644330f813d0f598576bd0c5d2bc867606abc0d5797d93887131f070f)
(br 161
(br 101
(k 7 11 0x2a43ce6b0adc21f58aaee2ab0d183c93b0855797757591e4773e87cc3c43ce59255e3a2284917bcbbab958078afd18cbbb1da71740d4aeee9fb54f10ee1a3eb085dd11749c6b4e1e271adc279d1e68594e5380964193bd28322cb09dc9d0cd5009ac595283a03d6005746405864bc2759610a3a500d685e9961068ba99a777790f)
(k 7 11 0x29d145389ccca5d1a3061270f09c07fdaa1914ad4eba15e491d4f03dc0e8dcccbe9f7403af2c25e03cbc3d5ce3acac083a22f772be309830e880b5be866d10dc1ee5f66102f2b4513c059855a1eaa32d04622f2b79774957))
(k 8 12 0x1bc2bddccc4c0e9981143a510d3e4519593c2f0f06c561aafb4a1e86013a1914bd84cc744e24a510e6617a24442f19b08990e21c3d466088ccbd8430e8a946607ac3866112f6b00f2f114385603c3d42b2f61336f0106656c309c05f782233270721c5e3301550562221bea1c1997da1cc277494f9af022b5c881a45771102c9aaac88590d7f04e2b0d43527599143611642c93a1d79c200b35550fac8fa71979595e1a8687c3ddc2a87ea66f08bc9d6487082cb078dab94bcac911994605c89a81eacb990f61013d57)))
(br 116
(br 98
(br 76
(k 7 11 0x1a65f283b831a5780fcbdb04ada357010dc03570743d57018f30b00d37196cf460e2bc0b0d677fb5304af09d868c659b9fc47885abbd86e7f01f77b13f280233c157170fccde0193fc179399b0abc750c0fcc1703cf4b1b9fc890cf491ecfb89fe3d1fd0bdf40c7403a345)
(br 58
(k 7 12 0x743702c198bd8564771d7d2fc1f308f99eab83e819bb383d57006abdf76e44058bc7dccd9dfc0ee06ae924ff0d11f37670712ad76083395c2c347dc3edc87ec3235f72c9c33858fac8493ee599659165f6e427f924ce6e12dbc489d57d410dc7f319f55f42dec3eab8f4038cc7d9c5c07761270fbec4802175da1666ae4ff1d43)
(k 8 11 0x339c4673700fb83f3018fbc7be691e25f52f71d0b2bc062efa0663a439255ed5520fce1c3f32ba499f6c3d71049073f311a064683b39b8591f4c84b415d0dc96160743e162f42cb2415db501d2cdaab80337006163a8a57a2433677f5f507f599915cfe00c75172c0eafa8af7a1752fa1243301571f40c2c9febc021d661597d033d0617d57c8a24330fe857daacbe8183fa2d0767a3b9)))
(br 90
(k 7 10 0x1144b11527a4e22280345af77d03f30b41c39c4018fcc3f30197885bedd87a3fda84b071ed123d7f0b03d01571f98ff280d075a83d438ed5c24ab8d5874b073f8583b7b1c2760607673123f36d3f80b891841d8e53dd5b960b031d4531)
(br 102
(k 7 11 0x61cf9867c38d0cf8619f0c9c33e18f83e9fa0c67c327cb0cf1a0fa35f4bdd0caf10d5e27f87e67f7d0d1f715e0e5a045a2ae0699dfea43e8f55d12448dc897d671f98f8583d0b19c0f9a7f91ace066e096373f412a83928cbac2065ee15d541f31be682b8fcf347f942df43ea580c7a0c34637030b51a0ecf87721f989fe27fa588a8d7d03d9)
(k 8 12 0x31833f876a30e8187baf0318710e761d7d0b015701f05af9ec3ba48030e76ae5d8c59c1c4380922ce08b96962345a0ecf86039ca3bd107c19b0a1d0d5c893945a0ece0dc1cfcd248d05c9107dcb7b1857504ec1d8ea8ceb28c76c2ae4e860ec75461f4ed045f12b43fcfb522a4766ea30cb3b54d699e5197faa4763e8fbb08ec6a28190e370ec6e82355460e5a27f89fe961ba48073767e50be2762d310b3f))))
(br 111
(br 169
(k 7 10 0x5dd383f9c2f4903027390f8784b597b6386ed5031243e51d7959f981ca4827497b0193ba49381878370316e5e386b26a81e02258f21e6a8068c2f56a8310fb32cbc404dfbc01bf00177a3af2b67)
(br 161
(br 179
(k 6 11 0xcc53dd83eef984ffc613fb0ecb979eb0f1dc5ea1fd03e6267ddf14ef3d63a5381eb2078625e257467a0ffc2b190f01e5746469ce1e178ac8332f12b3767)
(k 8 12 0x9c1f9f39f427491464f321e5180f912e9d9464eb20d53087d19e95819d1ac83c3dbba70bccc2711f5dc37df564445dd39c4113b5d07d773ff039773b38853b7ebb985f444539849ccc743b9847f4d53b9ff81dc7f4bd84ce8c3ff1847e67f633374514e5e6244ffc39d8644fec665ea18411390f0a9671eb0ac830879e958b25d9ed3ae9aa5383f3ebad2f30ce33591f9b0d1861271f983ff772a4441171391d79))
(k 6 10 0x15808035e005740beec2fab2960087c1c883099d79f9879111fd8662285686222609cac03db4346d1ca28489a87a1acb38d56d822988e83d85244b910c259796d3f389)))
(br 115
(k 7 13 0x920cd255ebc964387cc4380d281f37917cc6ecf413d14b753bca58a71f81ee790836ea7a50f54bd10561f87a856519fa79ee884cc0e974adf45187730998e9383a721987b82f7707b82f771123413cf65321e4f79eb297448409e722f79771841ee6607be8aba483c914747d3caedd83e62ebe8008ebe83af376075e43dc03eb42c51eaa18ae70b2c490b0f79a52b3d03)
(k 8 12 0x2bc020e1e86e7d1276584a30df642fd18dc3dc37013303066064ff07a06b20bd5c27f978f6ec1f42cbc3c059780607a33f89fe1aa774f53d031d00f0e4957312b14b120c2ba1857444d95d83cccbc1dd76ecf40e9c4c3d0938613fc744957312b0ee24908193fc51946f2067a1e1063f30faa3010e5e40c3cf4468580221a349c0ca32b31004060384527006340cdc399586e1386e028a06fa235a4c403b480e3e01c6879fb3803dc3c847e0651ae4790f3da799)))))
(br 89
(br 164
(br 98
(br 116
(k 7 11 0x3738a481885a1d5c9fec2388f8160f915c066e710d1a25735524de7fa0051eae38a7fb087e63e3a054cede07e8fa163e658fa1fa1a0d1cf0dcb0de3e1fa1e62d574610fbd181fa5f51b9c4e50f9518fdcac88901be8c468b382fd5573717)
(k 7 10 0x5fb21e81ee06625283f03dcc7440c8701ee16067b56164f4870cd28593d913551e6ad1839aa2ca9744310c78c2f56f80434f417d98924d11c77c343dc0c5437078b2068c34797723889fe6f760fccfec011ef541dbe403d1882018fcc3f4c6fc1f9985ab2217a9840097a8035a61e32e4620f3f0c4a5cba7033d1b))
(br 122
(k 7 9 0x99121b80f3e13d031b21d123d0923fe0613029460d0fa06d20e575043c8680701a303dc0c3f777641b21c1c1870c4c30e18f7755cdd8901bba1304f446cee80f3cb1b30c4df465997be1e6bb1f546ddb93d0359)
(br 102
(br 186
(k 7 10 0x168c0182ec87a1da7c8062a006fa361c8add800c7c4ba769f228c1c062bb28227f83fd1018a883018e683d13f05032766887aaf06469467e06039b51a0a9fe1a7cf287a6880c542bc18ae3703050f)
(br 194
(k 7 10 0x1a0a4f90e2d1a3b90ee7168d187123f44153e427f8d81fa9f21a1e627f8543bc49063bb8838d8713b6c871688f88891f10fd0c2ae895d0f34f94114a0a448ee7b418eee20e361e27f94a0a5281c543f81fa1e7a203c181af627fb882e27f94a4ff7dc9112fe3f30d0b4f9e5)
(k 8 11 0x304fc1436609820a9f21720af2c1a303ef2a8cfc5e0a1b01e6c12fd016ae03cf51a7c8680186b889fe6e036468c0d9a91e033f344061a3067eae1a01a45a3460a018a8786cae4fc9568d1829725f95c0347e882a7c8033f0d4c23907b967e3600cbca31a8d82e7e0a1e27f81c83c7a940c9f818a80607a7d3fb90fa7f76be603cce4b93fcb1b03f5db90c2031f12eec82eb0bd91257390f34f9413b)))
(k 6 8 0x2b80b61031d8d00c8757413711b560771a160a0cb033b411507b0e018f42c0b050198303150fd9))))
(br 169
(br 116
(k 8 12 0x438982dd9125962f20e1c8d16859b9f86381b1a07ea1c2c00cece4877b45311318ebe2d0f63f3a5a87c8a3da356a453947dfd5c4394680a6a82606728a07c5c471c71f3bd94f30d1a0f85843c182cdc1706e1dc8cf1f0060c2093914278d0361ec87b1c9d8f6aa33832226882d3f9e891dd9ee23e1e6b2043aba4ea8deceaa1c63687671bc3e2a020c45456a29f8323755a48188a2ad96360fac8630e22f687f8cfae031ad87d5a105f7a2038d0d2b)
(br 102
(br 111
(k 7 9 0x91219791d60ae21b7ac619b9ca7f883110e273aa3888feb0cbc8187104396f3d61901150565daa8b7c316ef2161e6a3c8dded9c1dcfc1a976ee9c0c38b485c05879a9c822d5354ac2f508b569c831f0d9d)
(k 7 11 0x321c0203370470c9d438046503d90d90f5364bc9dc3a7132ece201068bc4187a91ece873f344e9107d62d8cbc888d1b901e1f3d241b45e46e4e1d6221ea16d1e22d58771550511fd6619c84791fd63e7e419780fd5c30d0566ae1dc84e1f072220160d864f7276a330c61db87b65e55427068ca4f451543f1c9d80a0d1c93dc81a190aab62739790315))
(br 98
(k 6 11 0x3103001018c83dcc407bea8a32f0100438b7c343dc0f64540102c02263ba9215270083dc0eac77ea818aec540bdd8325e93de0600defcb6701b962a023f31b)
(br 100
(k 7 10 0x13fc01978069e009fd58374f20c5e0b1c42f274f5513c55ee93cab0b39009f828355e505540c83f419832f013ad8cbca0818017903dc0f779034f01db481938069d389c8195b41809f8a824aac3b988981a78419945e0aab0e1784c221cea90e020631a1f61f878827453484e2e879da8112f18bc87e80f76513cc1ef561383f5da5db54103dda7)
(k 6 9 0x4f8dd3d0e0a07703314f130736e4ee5806621c8057cd50093a07763627c1e76e0d273aa1a47f0e020eed2f234c68198803df0ce7548d1e51a6261aace41ee0613e698731015fdd)))))
(br 174
(br 98
(k 7 13 0x825fb26a9aa1a0107f61ee06620683f4f33587e320687b818a80203dd24015f703ddbd40eac9d1241fdb54226159184a91133fbeed7dc5d8e33d313ff1de74bc0c7e60312f3ff0a81808d802305aad15f705f3ac20a956619d3e9f8f63d9f89561bb7a80f7312fad0bcef5f0b9563ac292060186d7d1b68e24345fe5db1e05f6a06ee3f877ed2f619d0d4f9)
(br 122
(k 8 13 0x23c1b2318f178f5df74055c176fa31111b8905abb8882f13610d05a88bb86a3ce6741e8c26e1b80cf86e0081fa35349c81fa1efba33ddd12373443dc4cc41c8d817e9aa7d05466880473ca178041f11a9a4e43fb0f713f1a0f76131dd5f0be1a28cd2be3502097fdabb9840dcf9fb95906798a79644f0453a825e260f53a9e0f7ab00fd3101ee1e20fd3dc902f3ab5a946c21fa1a51b3cba062c386cf7f10cf391168a76ac185e4fecfa9d6541ddd90f4b207a826a1fd861df115d1bbb03)
(br 102
(k 8 12 0x4f904f93b0cec24f22570113fc4f17d0434b685f949d09f940ec453a6a83763608f0d5dd842d87988a0cea7c9c822d1449a33a2253a3627f947129d4f91f709fed13751a2433f4584ef3a3e0b92211c32252208a470d85a233d7fded064e1a02c2e360533d8228d9fa2c10d4f9008dc8b8297227cb0827a986e53e4fc150239667dcb653e4e504ec5d8173f06dc8d8722a05c178db9053640506c6a7c938176ecfc72361c8a89f17052e45c9ca093aad1f816353e6a40c8a8d91502bb29f2820ae49b230813d1cf1f90d4f03)
(k 8 12 0x890e4d127034e8030101fbba4e0a00f943f90ca08a800c3fc4ff4e80bad02d840c7634030063880c76a47772058ce3fe1e6826e006822bb29f20729dab0a9e827ae79e8793d4ed58141da8222720507b8a818711789e93a0316c060feac48983d80f8c7b61068e4f434474f6d5890e41a2dbdce83bad1835a3a3d8ef3c0c4cc42d8f7ab121edc43e8a8d1cbcf3b030b6720d01ad667bb83bcf61039dd94f94f))))
(k 8 13 0x714f947811050455c050645659166453e59d5415016d687ab0b25c93c2c82ee4ae753e5841e584fec07bd298744791100b18e8d2b0c46be8fa9e9f3121669c9f33a260c2fb22164fc0583cc617d594f9d10511e4782ac80b591b51e569f2ce1a1c6b20b616592b374f90b51a859b8563afa5c60cbcac8a83fa0b2229f241a8ee1cff47f652e88a5d1a901fdc78f7769c3f050dc2ba34f9615701))))
(br 159
(br 84
(br 113
(br 102
(k 7 11 0xf6527cbe8010f3d13e41fa30a375998faa6bc671e87ba933011706a7a0fa663e01f2223e033e2465439bcb14737d1155bb0373f8f03c2f508aab282d04d541eca00979981ee0103efae79d11cc556b110f500238ccc4cbc9168802662a88b291a0ff63f3273e54f97d0fd5219968268f308fa22aa1f5945e1ece0081ee05e2b71f7e50780998aa0f913d0d)
(k 7 13 0x13cc938a6608bed2b29125ec38dc07154f63533d92f004068d4064404716941ee0fb83fd668d480999e8780e3b266027a0110dc53348d2a792233067b22b85a661a0201119ec86e2d29f848be9e827a83d59ce549373f01fcb8ccc01913d38c73e52443cc4df491c54f4f9))
(br 125
(k 6 9 0x913d5901ba289a50a5178982f913d0f294fc03e63fe6e7e6e81a064455644f56714314718cbec89e81a6d80856c207f2a020687ef6c21f607374f9)
(k 8 14 0x132c58713e427cd5ab859655582b9d0f7ddaf14a2f27cb767419d293e41a392117da50117d4f4f90d892945e0c45e1a00f18b0a495aa87b8279bea1c0681aaf08aa97d94a2f61490f112fa06c39253f14872c89206bea7a7cab8980f98f87b93e448a78dc1a87b879ba220bc3cb20560f135b6e87b82b914f9610d1529f202f19927cbe82f10f131f4ad6c3debc0110f4a5606ac20d578794a3f12222b2aa0227eaa718780e28f654ac81fb0d549ec6a9e17c6b613df28d63f93e8dee47b312b4f9573d)))
(br 74
(k 7 12 0x21cac4f90492b4f955ab800f19fa1c1993e1aac688ce743df76bc19d782f110bf240e1a0cd0cc9088c34f9870d8904f9870621a9e923090f5f8615e630e248bc3dcad5c551543dc0c33e629e185670e9f744c0fcdc3f8715cc81b809feeb38d91b86b0ff83ea906beac879a7c8013f022b2aa3653cd98721cc92a43e1e6fab29f2e2066b25e3f01359d955dd05)
(k 8 12 0x13e61c2aae27c859124ad3e42bab5710fb26280f86b22a07e93761faceed7817e293e4ac2bdd670027f20656774c52db759c6484f98f610d3742b2f375649f35f3a1b434c216c9c4395a7c81868f0d3e566bc5595b7428cad3e584055cf44f94394627be827a7c8385ea0f70469408a7a7c9d602678bb214a017b10e3a09decbd44793d788f0f27c64445b54bac0714ccf44f0feec4f0f7dd0f49ea0fc3d47bca6895e758099be8337d0437d4f91ee88798336557984221e87a3f3301dd08603dc34bd55e1103f52eb0133c55905)))
(br 84
(br 169
(br 82
(k 7 10 0x870e53fc0344c841ca1c5662cf322490e27560fccdc179ba483e64909262c3871470e4ff2f1319c9fe21c4c8707db3aab7e281c81a4a1c2b21c4cfcc3a44e64be5921caf1f32495b38d8b26c867556f653a4660d4ec3708aa86b47b2086011fa30132f1ef08aae29782486a3e2273a1c076467591b05)
(br 98
(k 6 9 0x4c369f98daac438c53e55c10f5a62264f907e77e27f9250f5e3643926ae8c27f97849671f98d874a49f982d0fb674f937)
(k 8 12 0x2887134f90fcd562a81ea020a1f986e398ce6e771b3201ebba37438088733aa8025ade3f3c505ade468b4dd3e4fc27cab93e4f93700ba34627c9a34627c8680d05d900a9e627f8981333028fcd3e4733444f9433767e51f0c54f951d7969ba16a2232dd87a8190f533053a58a06cd4f66eceaab2374261f98db881b099f98365949f3ce5db652414133f31f7301a061300c2756050ecb221cc44d3e4870fcc027f2014deaaf2249d30e278aae098260662862267e600601330f505374f)))
(br 98
(k 7 10 0x6e92064ff0570e87b98cc84903074bb573dab0fcc389f98e87e63d371227e603a31243f3af0c27703009e9d201d1df878d9460f4927f26e28d64a30dd7d475f40cd5cdc1f99b8b50d47de3ddf476ec1f99b848bff9a39ef6ae018f68c198fcc3099a6e92079e0063cc00c7f8fb9a8e9880f8e83e590e9ed5cf42483a7b3d571a2e2913f337e54f9)
(br 82
(k 8 13 0x1a48f4249f98d8013d0d8331fa50513fc3567244067a0cc7c6a1e8023b0f8bd18d7a30ce7fa19d28f8682ac80a1f98f82b898f4e49262072da761f98f9a8a505a307e606570140746338fcc7c36640101f9f0b7d9e924de8227eb04c15dd7112da52ab9a41b0da7b239a6a00d746f9100d18de3da0b5c1d0cc02ae6a0de3d112f44c02ae1a29402ae09c49a27e7463ee52805a56723d4aae21e3c13613f31fc5)
(k 7 12 0xea641f99ba7c81f99ba7c87e61f987a8009e9bfb49f2ae1f99be286e0fcc6c0bb20fccdd3e634ec054c87e78a0fccdd3e47c19fa2061a07de54f90d57224064ff304a12bf5434cc05d1a3091370dc3cd3e44ff017468ceca30143415edee4fd3368d18571f99ba7c87e6198287e6054f90d0f309ff8a198284c8f2dcccb50d670dcce1cdf6248f0afeb2fd843e59e66ae3f34f9e51f59))))
(br 98
(k 7 13 0x43d2e290e9f21b672bcfccab11203791b14a0d8bc9d9c0fcc7e4fc03448681b670fcc2fb3b5840cf50e4eba09d4ace479f98fe28787e627c87a020f7149c01ad3087ddd004f69c0c740ce3cfcd1221ebc870d9f989f21b67070665e60cc340f7ad770ceee179f580833dd1eb081d182f07b818f40198b0c28f9564f6641841ee92063dab07b321f6e564010a119dcd184e2fb31af874f957)
(br 122
(k 7 10 0x3a3149ca301af5280251828380eb08b2a511058907fba61cc8013f050224e331863c06c18b3ba027aae07e5751946fa0ab20ca1a07ba4cc90851c683df641f5955c33a359dd146b2a51e4bb1d518596157013d03)
(br 82
(k 8 11 0x295250620c9c02062a0141c7e62e804f2308068c0c6c4ff1e8020ba013b3f03151462723da2057ac04ec0c1564890191e00d2847829849c0206760020e031b618ae13819ebc9861849c1b3087aee0207473247806026b9b21f98d964fd74449da0e035d01c068c8f0a9121f999d18fb80e479f98f8031f985e0bb200c5407e9f82ac84ff59438172f727897b780ca1fab20a663f303201308d8c30677033d27c5)
(k 8 11 0x1d1b1467d1b0ec550764056e8156f1ef2cc8da0100c7e6ba1f98f815378336f1f9ee8f5040ab78152f70bf84f7949f144f900c01e09980ba34613e55c03017468c00d7401187468f1421d755d3e447d78046f070020ce89f818aa09d89f23d09f20e57af146a53153e79414c53f31f2243d044c20a061f980c0305730fcdba0fccfc3e1f981d139b8a34466c2074628db261f2a7c88f0ed840c155c30faebc3d0101406403d6fb5e6618ad75e6f314141c28fac327e0503152759))))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, true), (166, false), (154, false), (160, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x4000a100000000000000000000000000000000, 0x410410840410400000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, false), (127, true), (154, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x440008180000000000000000000000000000000, 0x10842410400000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, false), (118, false), (133, false), (127, true), (154, false), (160, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x10040008180000000000000000000000000000000, 0x410842410400000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed2)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3.result
