import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 2 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 4 of the center.
The branching certificates have 115773 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 164 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2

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
def choices : Nat := 0x7ec181c107a83c11043440215020ebd03c2379ba5cefe0db8ddb080f84830eb12831ece57e385f0ee19851e0f217b7df42b751b852a86abb1b21613a89a62c4c375b6d71cba05a1a18b204c356e3799ada0e091982863399c070720899ca43991cd8bf618a840c51b8f5a2b763b40e88f2e3586c2e711f97a3a3228196621f9f0aecf2193870d4331746449438f860401a11476c9692a8bcae608f1b0be2094170812a9ec944632abca84f2cac5849e5da10886f41159346b599a4e24c29af13a4228921729c2c1b4c66725a6cc0c0651e54677621696a913a949645b30a7d685f549f55ab05d25cfeab5b2149a9952a4d4ea1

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
    trail e [3, 2, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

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
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast e g h code s = true := by decide +kernel) :
    ClosedState e 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState (140 - 5) 279 (0x50004100000000000000000000000000000000, 0x1000000154000000000000000000000000000) :=
  (br 104
(br 117
(br 121
(br 155
(br 154
(k 7 10 0x12619afe98416524e26736066533fd1121126229a158c24981f27fab2671a4998410c9952ba860b2aa2d9695875335d1851238da82eccc4ba8215b2d939b0706a085f43eab820363ee1f59750e23e353f17)
(br 98
(k 6 12 0x439311899172b93417624561597eb7e96c6199215500e864ca89682d2647fb12ae168a31242112ba61b8e65441fecc9645d3dd42d0b5a42d7115e512d21bf)
(k 7 11 0x86c500bdda7b4886fc2c6248410baa7ac810c49983eb7205d1a3ea21b1352fcc92d09e3ea6a13cd52c05d65fc9e2b81f5c72bd893cd47dc350b251792d49056171f0d444aaafd6684bfa5294b484343511abf26c874e5a359317e5a4621afc075f98407432d09e27cb91cb4494d592b0929e0f8c68929a03bcd0f9dcb5c6fe9407c5782b21271c9e6a2789e9671bf1701)))
(br 159
(br 123
(k 5 6 0x351122d0f5f9081e0d43da4108786acaa60d594bd6b035b)
(k 8 14 0x344688d6842f1c7636031fd12639aa3c0400406b29e03eab29f124381bc71f5354923c6a168386a2d790cab21f8b4d53c0d0b746fd2c350b61a2d8d805fc05ca21fa2351d47f4387aca78fb8354f0b86acfbf329123aafd3c0725efcb744d6d2358923b848783b0f08916c3e0afcb633a62c8b42c87c486a143c237f1ec43d645f8c96868b6448b4b6bf0fd11f10b21665359a621cfe89de7709031ac0af05657fa21685a168905ad277d1915321))
(br 167
(k 7 11 0xc9465cb4289662459654f5e8a2891659407975658ad642065a4d4059d14d0ff05a9a4490a1a49a23453c3fc7dc59358c2bf27e880ebf014b344d1a9346843534f44336b07172ca34c6746fda4c4772686a8fbf12f7e0f883a583e4d1ac1c3516dfb480ccb968ca9e358d087de77089430f1f10ee1e6b192109)
(br 163
(k 7 12 0x2d2452c496c84492fc84690fb8de89ac6913d0e48a986d24e25fa344f048b8f883f644ac80b8f87c830e88b4fe54a0b73d12b23e2120f8ad908781f746e784f53988895f16932171643d3e45245fc783516bc9348fbf917101)
(k 7 12 0x83e011f110242db05a3569144843c168d524056c24808628d40f9597f8100f02d212e9e02920d4be4b9680b88686a3588e5a359ab488e1a85b7e076925c8e02e2358dfa7705c5a6b1f0f2109003b5c0b48014f00535242983c3ec1fe81e2407d15d213111)))))
(br 111
(br 109
(k 6 9 0x1ce3ee020fb83ee971a2591f75f013b1320b8f8be56028a1ce3ee0239da2346c5932e02221a1fcae366be9)
(br 115
(k 7 11 0x30b9c3f40ed5dce1fb4a0324366d61082b9db093617e1a506442070bb5e284289061210fc5d101dcb0c2e1057f224d6528ac2fc3ce0e73bc817b103d847507c4b2c028acd617b1e75700a0d0f7358ec450760d0fad0b31f0506e0d890ac8e71701e325a843ce0f518905c51e70010f17c701e322679c1ea207e8bab8510f21b135)
(br 103
(k 6 10 0x23ac800da83ec4d42d0b44589d1007a8d8a26d407ac944b4d435175701a1d739cf12b20fed499e73503b910112e660a0d2d79)
(k 8 12 0x43529ac6bc55f8bfb1352fc5f8080197112fc425f8d8f2076305c918c1a888155c8fbf144251921b12d002009980fc71f252282e01079dadc210973e00ac968423e3f897592d2fcd405efcd47ee412e360b8ecf82e02760b5e407565fc1b35571645a05c6cd6fcce046b2fcd45b1e0a038072d1ab182d252108f1ad09282d8f17ea25c8b9a828d8561723c965fafc29121ae24b1358108197c92d11010dcd))))
(br 101
(br 115
(br 66
(k 7 12 0xf81ce902efe2b82eca1087d4479c00958021f175505b15fb3a40a0380a0f251706fd17b101ed00d8291a1ef6a2079460dabaa43e0a2e2045c04ec07c4a3201089fe822018d0041cc107842d489e576fd1b05748bb581287c83c7907c41c14d6320aea71f1930131)
(k 7 9 0x476b02e1fa0bb5d8acc0c99f4a170fd00e07c145f3dad540c83251a506485516b55890190064cc405008e151828b9dd2926498888e17ed54146447038360705176bc5014023583e0a03c286bb53ac99be6b1b191f436749ca370aa202c9f6a55154754fc30e79300fd5fb3f1b05b11735))
(br 103
(br 66
(k 7 11 0xf1f1d1897c0148bb8fbd20936b3fd31110892d4f1f45a421ecb5cef204fa37de71706628ae9fe85c3cec1f008765cc281f1254845ac2f7015b8d02d9b0cc5aa22898419b7f85b372e7fa9e1887c6616a99083e0ad6c3e129983ea2a6018d14e2b02fb0f38528ca71588cbbfa96823cef20043f460021f2fda30043ec36a005dc334f0f878c24fe71705)
(k 6 9 0x2e8e0bab87e8d617b5308a23ca1c4844a4e36cc27bace248979432d0176b13c16d46b09e0aa213c145ec40f1220579433a40a0fccb9770ff4cc165c7985518935))
(k 8 12 0xe3e2528cf24bf438117e236e0280f2ea15bcc0794eba855993111a70a91037ec28f884a070f93f905192106b3b25816a24850cc49412a140b6143d440f2e888056e3431e9cd01ddfc2f483b0f02e8e2adfb15122d853a5ac2a56e14063444aa98b6a11e8c6115c487e88610e2419c55fd281093cef14409738ab1bfa317bb01f0d8baa807558901c320f81c5f15acb701cf24bdf8fa82a8d98686f24bdfc08b351212d0527)))
(br 96
(br 109
(k 6 11 0xac2c0c021640434447692048c4063b0a6d6d10688b48428a0184613999d9a20fd4dac816511b7)
(br 97
(k 6 9 0x2de8c05070450281e77462e39a041982dbdfdd805c55a8e93a48a2f4689570141dac050388a158f6469329c6415e4b7bf2d)
(br 103
(k 7 12 0x16b2e5a9a96aae00d0b87c0831812fd781885834d7cec2b2088031d806251d879989931113f172c48229fb2d210e3e75ac49462f83a175e02217cf12b20574e02891140f89fc94c443415ed94c115b0221ac60ac8b2e89a9052d79)
(br 124
(k 7 12 0x2948915ac80e6a08624690d00f265f87fe42ba0a5a6b05916c09582b074b0102d35c0828051d8d7931232414b484932e85a96358a5e12d6914b121d96908380341c8493052d791642be5da4be212dbf332240f6b2fd6455350bdce93f4c821050f0f2f63f232d512ed460760a1e38555af146a16eab8e001650581bf5917)
(k 7 12 0x17e66114b87403d287f25602e981658795f82af82e88d280a32790b6fda44c805141b509a26b190506a29c08282e6b1020e6ad3462597c79691080e5101c4417e3e232424a0d81e5d110d32e2119053f901142bc8220ed221532d0d)))))
(br 156
(br 76
(br 66
(k 7 12 0xb7a501d3bc1170021fc10780a0f03c5d5c4b8f713ce0f4f074198b80c69221f214911afe07ab87f05b90f7cec107f781b2343dece5173b1f70451153d265c57116e40bab93fbc7dc19828668a421a115ec2e4681ad1455baa8425a2365c6b06908ba7b0b8fbf38020d0f4d)
(k 7 10 0x1a17dd280d193d85f67ba50141a1e3fe0940a1e1ddfe41f4a23404cd0506d39fe96810f08fb84e660ff734214693b589a1a4cc470fba687e9d27b0e93fd4710a78b5d18b72ec849c4c908fb83eeb74dd103c052fb14a421a1085d07e7c693842e0cc83c0d5d4d12c4210a68421bc23a7543a5ae94050fcd0b710e8dd92e46ba51c3f49c210d3fd2d55))
(br 81
(br 82
(k 6 11 0x3c05970d205810f86b99079d87cb2c44a783e4209f360b2e1aa5f2da29200634e93b085a20a36cecdb330fa29382105325143422c791b2e474d)
(br 98
(k 5 10 0x5c1e7511c42aa074914bf41f692eab21d332ebc69e2485f1093aa876497589)
(br 90
(k 7 9 0x5c80cdfc16046c058f007d78da9461fa0a07a5e25244cf19620ec06472c1dac5d406cfec43f41e0f9f436d62e3ee03c7e36490443ee4a0cc7c41f507c60492360a2fc89226e4ffbc6699450d)
(br 66
(k 7 12 0xa3e203224cd5cd1892078fb88a059707cf0f789207cd19980f4f00d6f469a588ea0f4f03ee0d0fe103e243b03ee455fb037bc779611434761f203515d29b46f60147def0f8ed3c07dc943f844d0f80e1f3e83fbc8d228360a6606c141e77462e00c0af628d5464050389476030146d740456e340a12844343c4687dc941b051f41e1b3b176b)
(k 6 8 0x8d333a535568c13a8cce244f0b82f4607f9a273301f39bdf137603ceb6225eced47b07e8e94d3a45d3c5540d01e5db30503c1a270f9896b)))))
(br 82
(k 7 11 0x2833a50148c050f4fb6581e998500a18c17256448ad9080af28d490364a108280a21b111422ccbc8cb429aa788a43921a5b9d22466516c48d1740d99455be491d34e9085992106d357e8a3c962bbbf0527)
(k 8 13 0x2789f4a337bc666b89112b90b617e7b139d96216b1f7042e144f3a4806dca7d8670a01a4a050f7b00a1e2e739d4050687b5a787fe10e922b2bdd8845b958f38d60187a7a6ac8094340a1e108423ee3a5fcbe9aaabfb111259754fd1048d8e38852442cc9e44200836793f917ec070f8063d220b83c7e378e21b11f700100a1e362f8e211631f7f9a0c61b250d063b11fd285726fd8afc82afc4480291c31f7750029f87a2411174fc1eb16b5f103c8905daf243fa12f9b54f35))))
(br 76
(br 72
(k 6 10 0x3ee0fb8280bc082802a44ff4ac07b828b8fbab82049cac1417528cd24707bd32312b1f707056215643485911f74d07fa196b07dd4666ac8b84e1f72b8d)
(k 8 11 0x11a567fa8e235ac2d192345c1f7a5c50b5262dd28472d2341f74de707dc4ba487de34454dc12b19bce1d937045d6413a3c8d234ff51cb402a34b41e1703c5b4b8a134ac13704aed424a5c8e565a1db462e1eb25f606b0fd1702e1fa7e4680b8fb8ff83b198b97d8287e2846b58c80a268fbd2846b58c81f72697f5fcc1f726cd9585f4b875244d28cec7dc5f040bec7fa9e8d0745d248d0a36fded171f70f592fd))
(k 8 13 0x232c85c343b0d444b2324b2238e1649e0be39dc8897110d22a4817a301775b12455512560c8ac91518bdd817a905c1dac49ba83c0398a446403cee445cd46692854988899a4b1e232cac2f62471534a03e445ced647dc0320fc3035b14a2b9b0ad641f17458d12f02118ac3146a59338117cd064562d227442e4e15856b20c9a89f0f8d88fe7607aa40fcdef171f705a0b66da78e32297b5a2b201f46b235174905)))))))
(br 111
(br 132
(br 121
(br 151
(k 6 9 0x1901903c92b006b21e046b22e08d64ac1df24ac465a02134ac2b833698bae618360197108460d8ed5c74b417f273c6d1d8ac033f12301e7e22211846061900c761e1b5789d1)
(k 7 12 0x3446c1eae070ade4291ddfcd21b1a2d215c3c6cec3bc688f770779ba51f85c8cec15919280c8906588bf01c5046e3e10a54487134a07ca4218a78410a18a62694e11759023bf012d0a25a11a86242d10e24846d16dfe8899430cc84118d1523327d9236ba0881ca9648dc9ab82bbeb25640fc6962af576d176b45))
(br 109
(k 6 10 0x2d135e28362180815918e8be0ed5c77442bb108656078bf08aadd6405ef26231f192ce560208c040fc8c0644038ae063bd124c46023a2ab72d)
(k 8 11 0x1ac629c6578991d12dc0115126230c8fb182a4688d4a2b0ac540644b405cfcc891b21c2e05cfcd1eae3ec60d6fa79469280615373a236078f8a8e8f20fab83363339a20f1d05a178315e25a236760e8ac8a48011fd447f5ae48f0807abb8475ac490171b0524c2e3ad6da0fe1fa320083a320da8d29ae24071fd6e363580e01b1870a4070de481e0d80ab8760114a248e446d148361f03f8f241dbf8566b448d8564aae4f8041e29231d591f7)))
(br 147
(br 133
(br 158
(k 7 11 0x931230a24665f949587e8bf7787b91249332fee4110742e0e8ae421f22fd8cd3f2ece0e8679f97328d94ac8284fed47be7893504421c9dc8cc21889b46a7e118227f6ade09f54cd95e4808cd8225f656da07ee141fb112a5de0f310a9f2f767196f2d)
(br 165
(k 7 10 0x159bc86321ac2fd8b958cc9435c7a18f693358ac1658ad7cebf17cd6717f7206a6f8fbfed6b83295c5f9dac6c33958119ba515c675f3bc569f2114f93ea95698ccef63be9c5ee7b6f192d)
(br 159
(k 7 11 0x549a8b4558c1737d087c2a5ac0f2d572d45c7d150ae5b7e168faa91d6f1905c464f85c67421586f2f73319670a21e1f9bc5c173e98c639f4b07e2e318a83fa10aec45b7e478b40f05ed45a3ea07a7c2dbc8c2b2fc5c6f23efc2b2d2fb39d7e1af9d7e2eca35b5c52119680f7d30b07e7e63eb3e6f9442e2b0f86b519f06f9f57fd330f571b)
(k 7 11 0xf01e0796ab8c84f926f3486ce19b8e6a571b171f03c431f10c6654fb05d5c0cb028726de362489b17cd07e2e86ce221682dbf0a8797e5f968f82abf3b924152da51ceb54b1a93e0fcff42e6607b35ac1f01e792660e94e3fb51f9cf96ab86607e6b3e523e93e0f3570960f39f632d150a43f478b187972dbf1b51))))
(br 125
(br 115
(k 7 10 0x15cfcc5c6c79064cd2b118081adadc8da7c95e0ac324a4982e7e376b7607e82b118086ed4bec7f0d752ae378edf46f0d734043cad2595e0c8173f1b11da857cee62d5bc1588ca5ceb20a36203ed4ed5c2307dc9ae68b15c8382885d5c3c0f233b7f9f)
(k 8 11 0x2bc0bc18d47708cfd4610fe3b50040708ce643011506c460f3b81001430f046027fb52900f3b890a5dc118667e0403c993e3201952021e1da021e462a5a0d4356f01016a88d81e17158080f35039f2906a2d5703c35b516b783605d9c0411b7819482d790d4b203c6cb55e04cc2305c3f230ae770799682e6a1e36071500b9acff382fb9311968de258c251572d1bca217350f3bcd))
(br 113
(k 7 12 0xcb7214a3db51206c1b03dc80e578fb53500f150f8042cc70352187879964546c2b071b63cb471c481183ed454d4368647c078af0c326d152dd723c173f3025c3cc3cecfcd1e2a19c2e7e61a83f35703fc54b63c048f23cb42d2c8580ff0b8585b0f8e0441e0fc3f41e2e7e6ae3e4285cf20f8220f3381e2e7e6ae0532eb20fed4d410c2c9759a923c7e6ba0663c0f3977b2d151b49)
(k 8 12 0xb2354902e6b9a0d43c1491dab78078f9680bdc461e3e5bae0b489224d4232d0f1f4902e2b0139cdfe360786c3786a2f520292166c43b03815111fb57f1f7870051e290d4461a47c9437ae0b2be5f8d6e47f343785a1c25172df521ae6a1c350d5be3c04171de024593639aeb1cb344ff5e2c564b1358bf383805c3f7145131c5cd4fc359f99961acf85d5c3520c6a16de1e1a964176be71b1f765))))
(br 167
(br 121
(br 82
(k 8 11 0x159e4a7119064317b88c3dbc8d10afcde1e5841f0f9268574e524c88cbf2bd10ac434daeb5a28ba2b0c88c991a732044fce9c649b2b11e88563ba64640ff4c8be1f24602548428f7d075ff42fb7687e78e4606d3cc1b971a4a912c6e9c1bc78f0811b69638ee48059f9a5c6c443c541ad76945282af7a601230150fe49b5fc43d9ac7c7b9f3b82a0ac0cc8ff94f7e3201f0ac1f6ef82a3b2a42276928bddbd0c204fcc1ff1fc9190f09)
(k 7 11 0x689acf2218d5bc3087e86f4308f46bc6690daed514351f4449a8d8783eaa43d0f4454d110dac264550c3c24b9033972043e6e4434d651341f0f9290ac435d11e88de2691e361e10e5c6a8f010af2e5891881af43d1151b5620c9a8874a2183c6d099730b43236f09bf))
(br 125
(k 8 12 0x10c03f0e04526a10e258b9a1f46f01490576b2501ede3bb3808fb86b0900a68118494b4477118084311808243c572c51136da5628b582a1f71028943cd3500f118a8fb80115490573615a1856469ab3ce638840908c04a90f152341f0ce1fe0207c2cef522a922b9440103c3e01c901e3e012305236010bec592307d4ab8a81e2a43c543f31ec7c6425345d00f824fd47e2ba601230ef4e538a8c80ac1ef846323b87c5c8ef2f522a09430f6f2d)
(k 6 10 0x465b0a03cb42d233280f0b48c55347c0e016465a24de84ccd9685a469a02054b5ae149973473e68118321e8e2a5a9a120fb8ca1f4db7)))
(br 107
(br 182
(k 8 14 0x1b6b82e0d9e85a05a6a3e15d8eb92d4799b79a21d909a2351722423a19685a89356f3d1d251ae35330ae5a1d82d351f6f1d0ec7e61ecec3e4324741f2763e62843719195cb40beb8a25a6a15dfc4f343144d624449a82d1d57d115c993f90b7241d3b2ec6a5f96a3c18d9e8a82e8d06ae64482e8935471ac6b172538442bf2e43b89154301622468f87b37ea47c54770563c0f8a8e9d969e8488604724b406a2d0f91105b9236a21a86a2d23d5150d)
(k 8 11 0x1dcd00be38f8ee475c0d8ec242b169122dd135d72ca0b865ac941d9bcb4d75cb280e6f0df6a2ed68a0d80f556a281ea365a2a7a35c5ace1ecb49926fbc3d968c9ae2ece0e5c9a2353f907e835796f07eba7b0f637921ede5aade5a2a1a1ac7446b291a0d494762e06a1ea2e0f23ae07cca3ade026fcbf0eccf6f2dd11077e026fca441d7aff444b8397e361911412525b4e048362ba67a1f46c7d79048b97792d2236489a22db9284242d33012358f1767070d77))
(br 102
(br 182
(br 133
(k 7 12 0xdd896273668de47aa046c4de731bd0c2414b791e6f162a26b9a2cb851e017c30214acb7a180859af1cc5659e10d457622c90229736f250a32e023859701c901b151281b00cb88a8d880925008440130a4a010f846223f6b2128c85daf811af9701436f2d)
(k 7 11 0x2680803e5cdfca40b2c9685a9a121d87c8f6313467cfac78080b351060b3f397076171e1ff3d061685a38d91e0d51e361ea2ca380d94b7b9805b9b7a191e21085640a9dc0464865a127a108523b1b0d40b29478865a0204301972d4d91))
(br 187
(k 8 14 0x5a8500c39d2ca035b9018702e02cb9a0121f242048d8e18f5c8b48f05949722888ec4a72dd10e65fbb9148e63511824cd95140bed153cc16902b91691e7cce69e63611c6b724b968384314cb962ca471ccd4091a91c0908cb968585a11824963c04f4211642897f9ae692e1b024840b02f95939afa0e5c04a405dab14231ad8c78510ccb8a3620d99c9701c93682f8fd8082301196f2d0d)
(k 7 11 0xba58544b110d42ece218962a1a97c964a20dbc2ecf1e144332e15e48a36215b6832de5a1a0274c1086a58540d11004ec37c195fa20d835cd1b4ad7cd95141a92c94762be0cca8b1e0cb441101022c6210d2d3d06d65454880b65c04445f670d4d)))
(k 8 12 0xd64a458f1d0c726c54b4638b9ac8eb8790a8d57906b0e8f15019106b67251d490a3122b03adad6638af62890013f4c9aec45c2641c6b1db151350cb662304607a82f86443bde05f9512760eb5ac8fb8654519e1591ac81597b88c043bcf2d914d314b321b6849184adb451890fd0db122645ca36213366dbae6a1ad0c12d89ac7dc6b339e42a92006142a35b38453564022025736264454413404440167c902b9b590439e57718d546c47b0ae119b2b6d2d0d))))))
(br 121
(br 132
(br 151
(br 98
(k 7 10 0xcef8b3ca043724d592b127be2c9584b00d244b1be3994f18a83e306afe41b4e1eb80cc89440f3f13504a320cc881e995109276b2aebd114573b16c5bb90466403e795cec842641d5da50e249141822ae5f0322febd0f3c03228ec51115721106bf8f4b2d)
(k 7 11 0x2e02fae6a11dec09a72d1900e255705c2d19c908e3622564cb845a2b0d425e1e34965a3217256b23515c3fb9d90806be01c6968589317c648d3c86cfcb4019181b79289f9a886192b89db2ec07f7c5c56b235f7cc3146c4fc1904546643b0c80f9111fa8c49a8784b538eead5f8c88cb40d9f41e16afc8cfcd460ac8d42325df8b80fb8468f724d590471a4b2d2b01))
(br 155
(br 154
(k 6 9 0x2146886a91983ee1b09d0267360eba04484a908c688910a181f12b9387dc2706f26066c1e4c2b9d810bfbe838443de3952ae8d0447d5746a48f84b1a9f5938e571b17)
(k 7 12 0x5a38d3c5b32a10e3e1448b546943f4c8b9420496823030f8230f911351221f217f365a44a184d294a111700959024b6969ca4385cc236194487134a027bc6621949c2f672a9c5d64510b88c2c55c9e3ee3610a19ab280753c48b4278189e22079900ef603d3c9842bf231c69e89a101fef1a7cc8be882596d391a7e23003cdbba7a347711dfd2814afddc47ca3f1701))
(br 159
(k 7 11 0x2791a3e1fbe2248c321f83e4fdf0f3511a03f930610a376dec3f3025de9c64b410d3ee24196d80401972d2340300948420f0ff1a022d8032e529f6b2561da0e9f030d8428d0f11a46a7dac95b582b064b469893fd033122b95838528f16df912a137c3c592b4f01e9e064b453aec4bb9120ff6bc9eb2192b21d1)
(br 163
(k 7 12 0x6b210700d4a6b00c680840e4d11a501cd51c045b64312165253c079aa947dd5ca500f1c34fd14b310230113c752c431dc5c43a56903c8d23030860bbb878474a421205e94db0f03e23347a59254c3508c4d0fd1690c91f5571a23ea962249fa2d205e0c0fa9932e9fa2923605a46527f11eee965280b35171f70191)
(k 8 14 0x7f14819355b021db064d41cc40ac8c3c43303bb80e078f802ee122980405a3f0fa61580bbadc6892004b4d1224674a093c9811b6b69090842b358384d6b344d60ed22b89ad69262222941473decb40b29433b62e8adad263421cf86b73224d686d20ee325a238d09022ae3589a092049a2203f9ef408ce89ac1d5c0c8d42050c3333120e0adcefd95a401f3defa11035ef653583ab8fb850d7e89429b36a785ad121344d123bf4b3103)))))
(br 102
(br 123
(br 182
(k 7 11 0x148f928fc5eec3f8462e1dafe4632e60a4ffc2aa1fdcc09128bc1b783b12b7864d41f39835378abf821e10fede2bb921c87654f0aca4956408cb809110847dbc4b8843ede00ea40925df5901fe76ed88c04b60969c2464046113f9715512d)
(k 7 11 0x521a9b50637b98db152d2306a096500e6894251080c10dd8d4de0c96c18125265023c39fc543e41fcd487155fd1c545c23090ac16edbc87c3fed852160fac391cb80bb8321fd2842296d83e028e2e856324a018c521294ab594f1ab284d8bedb4ac07342108e33061498d0e2c864876c1ac983f9777012d5b))
(br 107
(br 182
(k 7 13 0xaab8441287be419928656024ec3325094fc5eeda2399a815128861711730188fee06bc3fa860a8978555bc3b0472e06b78885384818a7092519122762d88e2a222525c8e128604cddabe880d1126847110f93f15512d)
(k 8 13 0x4788e9f76065ccd403e51c5414f768e32125a0d4240b928269ca40623210a050ebd5415d78572bbb28815bb5795e088aeef4c038ae6209032ed5e4b4e325ba24c8c40adcc39c0a18de3262062987e462b1bc56378af4c6fa7190ad742e4a3450cd1510aaee4f1745650a44be79695a0db2c08de2d0450c2d055299707ab1d72049690852b9144b73ddd140885afb5a03d4b5721bee4512d7d4b150d))
(br 95
(br 167
(k 6 8 0x11e2b89f2b114304acd0ad0d944311e8a28fa1a8b76c16218dbcf2d8336c862b96e88a85a079ca46b21b64623c7c43dbc0fe47c43cb50c58e881ea72d1909)
(br 155
(k 6 9 0x66dcb296cd1284cc7316823b116accd852830555dafd1344125a861622d0da568a882941d7ac40f9024cc8307d31075e41f08a573b10d1777)
(k 8 13 0x1f54d4a088780f87c8462d218f8878488e11076a616c182353d106be80c96c181103a9e88b116d286bb8467d026943e0243e4145743e6e4440487c8ee23db3b01f222089f42ca3ed9d8ed43092d0f1506b620243cb40685b060b6bc2fdb1d1190342d065bfb42d1060d2c8fd85a29418350dbc242cd7ac45ba20fe1db607c138e1a2e1e3e205cfc560c974e129cb60ddc0c95ad85a345558a591687d8bbaf70832e12d830f5325)))
(br 99
(br 167
(k 6 7 0xd10c53cc16b187d4d4688b6ae3c0399a23db15294b2572647e6ef2309019af11e888f23013197)
(br 182
(k 7 10 0x6e5d1e09188763b75476a6119062dab0ec7c61c1691b18171f1344b22dab3845a46024b8477f0265d3e4970b51c7d413ed82efa3bd1c26ac6c5441bf85a510fc5c2d59350b46f091bc5d1c70bfa1e3c15808ef091b9725)
(k 7 10 0x362a0ba299a2d31894340901fa2a8f1a8b80823d4c8f1b157f008af7f16a2e882a068f880d0fa8a8d83ea251bc5b0647894361c8f0fa82e47959285a2aee45a8e2bdc2fe16d5c783b239715010a3a2478661b2920c520f547e988e8f01172558f0d174577)))
(k 7 10 0xda0c091f502e5f62b0b034432b02f0e3e392034040d7f5fb14c709bc5c3ea02ee2986f1fd09741e2b1b5b12e11864271cba060894a5a089262bc924c3c46c1fc981e20886f24ad0c25f3e44649021e32e4087d45d941f09005d4868cc13424aee01e32eca668365622177449423090345)))))
(br 107
(br 105
(k 8 12 0x2280c9c188955c85c6830a43f42890aa9ca0700907afa500c22076b01e2409881895bd0c0f144860fd044061f4a1442e4307e9f8070c88a63928bf0aa81b188891a17250f6bc5067838036083aba184601894660ebc188880c05ebe0c20c678d3c943c41e382fd01d0e048401896e462ae2b8862401f02622200f026206256f55d1012bca8c4821848c444310311b1261b782e514f250f064171fd0a21ea43895535)
(br 123
(k 7 12 0x2d030d41dc1e2328e532d5b0cc1215cb40f110aa80f12700e0f108969548714490acba110c96c18d56dac1a9982105cd4cc9426a98a8d689064d403fdbbf8607e0d841287e0c8e325a121462412b5e290641889061fbc303e11836111c2f708c18c81e20855dff4032f718a4222a25a03fda5a20f5c832d19355b0f)
(br 129
(k 6 9 0x569dcb64a1a89e5a761681610ad9a948279a80e5a8a1a084944f3b00e42ee2b89a21555bd100de4a785a9a688d45cec05b06351b4f3446a7fa0f8354f3317250f)
(k 7 12 0xb40c85c940ba1f1072d6101e36a2e8a3785d4cda89915b0824b41c0dac52a284415664d42b52968383501c991fa8968abe868615514499072d1075e5508619071ec1599512d7d1075e0ae1ea378eb0aa85138caa0f325a07a2044c41dcec5c24198482dd1344cd2d213453c6b170b461078a8745bc749406a2d7d510d06a2d831b150f))))
(br 157
(br 123
(br 82
(k 7 11 0x84446a15aa80843e546944714c84660c194384ac6528654c418c81ed810888c8073324c45145d15952af19036b0accf17d1c07880e5ca50eee033af06354901042aa02a5f6ed03830d4b2b302a1fed1feaa86a21085841f36c57b60f7c299283c41087890e2183111fb0128e23aa853a9b30442101e7abc43ed8ac18c80600d5dff4032f710f2e2111510f)
(k 7 10 0x24c1b0946246b6d03cd78a0836d2b0fd2f4da66e2b594236d9a0dbca520caca53f52849b2bc105201844849483490f590192566da83cd42c07865bc2b0deee328e2e8296f0f606d632185137a00d65125200c22b242350f2500cba006d6da56085acde350fcd55))
(k 7 11 0x344012a9a83600a49d81f70793c6c0f212507dc68d781fedb3449c3c0f5500f0ffa52d2101915aa8b57c474901150025616d280788abf8fb992158f89421e2522a94a5a428a0b35e238443c1bc674c078b78194d548426aa886428a06a9e6f0b0060e6f551f765))
(br 97
(k 7 10 0x3796a2ed69610b2a285f0d0ef6c6f0c61a238096a58a810e8e0847cb47c426342342e3e21b913b07c760fb14518907c0908e33b6025b1a06c47012d4b150f10635b6b14038a80e03c78496a58336b046de6b03cdb038c96848460f20f6cdb2d158d03)
(k 7 12 0x336b08c1e0f9345203908c84841d6907b6926ba68a8038e808150f15a660c41989061588c04553ec07418d68a418af68de590843c506008385d0560f36d68a0394415b58a59eb2831d20c558421378420c83988de832881c740715d10641e20777787b78eac81d3f911e1d0f6f8307b991907094b))))))
(br 115
(br 132
(br 66
(br 151
(k 7 11 0x1f436cee448c1e07425910fdf07d0f80eae7fb1e50b6831906cdb548f87ef80fc3876c43f91c2d345b11cfe3e5346f60043796e57083e29046763a3d802079d91c88cb7f1ec468e9b462e3f82391005ff2c7f07c85d5c33c88aecb1d04a12ed8e80323bf7203804572c72c77bc118e84a07c89446032252162aefe1ec47464f474d2b)
(br 156
(k 7 10 0x1f574910f03f6b61b0360a1ed6236c49e4d07cb69201d9522877707eaba6f97d84d7f916e054fdf3fd1ba507c1f15c574f01c3f46ff521ae1ddc0ee9e8c3255cfddacb71922fb1fea796e0e98f255c177c6c5c1b0f88e179d8f281bdfe10feca06d97bc1f293a5368c0f83f7171b056b7b)
(k 8 11 0x1b05136363e070da6f9ad887f16c0fda0a0298d182698818624a07fa18f2edd29b654cd95986f6b652320956c358a58c790bae45207fa362ed70e0a37e9426949581e0ff77c7ea03c59c7ee4dacc444118564a3a0ff43c11ab8fe534a3bd5c252364ca4ac4398c528e3190e52fe2e0a08c2329a507c44a1288ca4ac0dab8a3cb23179109e6a1b43c406cacb00a1fe88d284a338d9361f1932b573101)))
(br 90
(br 156
(k 7 10 0x5cbe36a3f8a50eaa4c85c52e62d84a3a1f8db8d0b123b8f27e192442a1e2da455277992e8b61b7186b148ee5bd802071de445b8630f18dec14fdc6c5ec41fd2d5240ec3e45cc03dcf2c358d8b933c6ae16c3ae652874f)
(k 8 12 0x310ee1f9187e2f51971b4b2736022448c0dc9ef8a80d828d71f177c88917323948080e029d80e017b60f233b00f5b1230191151af6a5561802070fe023f838021b1f05b18717005b11d2c64412c89120bd880ab8aa03f50647b561eb80147038c3e50f6ed5bdf05b1871cc4a00e7c42621127f23e21f5c0408ab9471ab68e523217eb8c0145c2b5a0b03f40b1fd472440587c7c30030e6502ed60e0fc064400c988c32358b82d889305188042a19896d))
(k 7 11 0x46020045d5c470462eaf620b852488c55c65540374eae331201b577f7087f54429ca464295189a5036a2288922eae15ec58b0e03804052b9be9965418d925b6ec1b56c0636d171b8705093c58736988884a12c680f49ab9b4c4040949257675d0f6ce07e36da0f251d0fe895b0f8575d1b4324fd741eae7fa07fa3f7576d171b05516b)))
(br 147
(br 156
(br 154
(k 5 11 0x110f86c16ddc367fa192e81b3fd0f4f108fa1f0c61e5503f0f157651b17294031f8d)
(k 8 13 0x6686dca0f85ea5fd628d9fa8c07d482bb2d8afd80ac8b0952afde29a50060ae762794c88cb29651be701b9fdf077bc65c89d878196c79d7ec1953d1a797729034a91defa5007edc88043e078def8b119507c3cfca328761d87ad4c106ca79e468c5d6427994961e0aaae887f15278651f543e39ceae738fc004373e1e4287c3f1b17dfb913c2a068755fbc08c7d42a4f07e367187abc89d81b9107f6a5f20744f1b914703c4f6585cfdcc1dcd2935))
(br 151
(k 8 13 0xfe1f20f35519078f86a55057b69236cac940ff6ca48c061c1dbf8950e04a1f2ae7f438f96c15aa8d41d8c071b6024603bf856778c928e83687009ae0fed4aa6a0edf412dc8389f295c8df0f3b1b59634b0eca55b0154fe4643e494843b05b1543e464d4154643e4b6b24ac61d8e82e2a8c8b74a26d54ac0ff03fd6c3f90faeda483207887c4ac940ec2c0f59a907e6a596307fb60f929230191)
(br 161
(br 123
(k 7 10 0x24c0bc38fc061e4f9dc12ef9a8b5079a8feaade320ab3607c66d1ca46d9d9ddfc36d5d6d26946d2c8b25f61c6db220b25eedb25cf8319aae3379d6436e0b9f8e6c43afdaa958078fced5c5214858766d148e84a498723)
(k 8 11 0x11b681e2b107b635174f1646af20b6fe07a4d289b592b1474a2b7901f12b2503c8c0788f83e276362eae0c43c42b1546a2e4a0d53c3506d55bca46f1c6df262a959de2abf87e3673954945c46da1588cef3bdbc1297b88e7c3d264fa1c36158567eb61e227c9418e3c9407cdef1757650592b0721c36e395cbf45cd71a80f4f596303a6095ac8d7341715eb2f21ce0f1d594f294b))
(k 8 12 0x251dbe87c0e0b3ce07da9552c0d6c4e108ec5679c03d884bc2aaca364683f4612b2846ac8d4943c13c3d2c12ad81e3f1b6a07c35ed251882e0fc6b5aa84a1ae0ebc8d0de4a6a51825df3503f1ad67eb6a0de461da1f2466a285644f3583250c40c3c1280d64420f83ab71a2db7aa948c835ab8d81fb58a46c8a1a09eb23606cb2560db5b6b1807318708a1a22ad85535007ce0fe53f2d646c553c9140607fa56175505297ce189ad96359bd54fc6db418992171b1f5876511))))
(br 157
(br 123
(k 7 10 0xaa018061d55470c6aa4a1284a1e12da81e23592aac38c60d61f21e03d5734930e2207d54078ab9260c03db21cc70a20dbc0788c9a89ab21e2a13a449b19c3e42c897b807b68e03db68e078aea41a878ac3c73457418d6b235490100da60f528224c87e93231aeda8cb5712596221e21ddc7b0743cba4acd556b51)
(k 8 11 0x4aae078b7aa82bd4bf996358fc696f0f11b06cce4a220da886a572a83f018d6322b0f10113c0fc2c1f5e70d63eaaada9a078b8c034d1b4010dace5ab8898859832d4d425268627f215500f1573cbf86a078ab8d86a33aba48080f3b0a44d85a509aaba2128574942cc81b0946fdcb0f573b13ca4d5445503f8309555b43f407abd28252b057e711d54a5ed64cb01e4aaba20327ea3fb52947b195535f9c26615447b190f351591))
(k 8 14 0xce1e24b0103e0af6c0cb79180c686db38f6231d3b91151956e688eca503c463faae88ac896e1661cca0d110ec4cb68681195b6c880808c05b46a077b6010f505935664454265b434ca268038fad89a80f53b268f78226d487b3b26b3acc8a8f3be86201ac7d53435a6e5b6b2988885908db40641e1fe3a34664560e96620214b444a8d5ba8803939b66da48a2463b1a2a0601a1a988c81aa2ca06a1f24a0d94a0e290353b1f57d0571b3b0f519169))))
(br 113
(br 147
(br 151
(br 90
(k 7 11 0x59185ca4718fa946e6890a29e219668f2c21948879ad70b0f093a3a5043171f8d19aea3df0f043b903c512329cd12c9e927f6a5182e0fe50c3f3554a3bf165da08727363fd10fb694079744b235100bb31ff3ca19f89308d2736b2190fa764b5103479531d986ae598342ff493f9437b2d)
(k 8 14 0x10cfd7e2d50d7f465f90c4914b5c3f4acbf28d0e944b51811432902343af2a80a65e8d545f340536a8603c6d2e5d2564cb00ff1f9b387e6a692ae0788c43aa938872dabebc68b26d1b49c578fbf0ae5209f3f9230f7cb09cae2b9499e574989197c601fea92729cdb273c495726dda070caac79360b61fe93da079de325d49d384613be8aecf0b023265d0f33f03fbcb13aa81967cf30c1a49577b9743186068320e3ea6de34b2d))
(br 156
(k 7 11 0x2fcd67c344e491477624ac8926a1256442869aefdc8154ea2e3eb216aae1a017c8dda869fa79a949461d53c28d545f35640fc3d3d9a6a76146ae1a2766835b50b5352ca4baa7b5871a38851f9879aa78763f2151a196af3e861f9a4293c0e94a1e348503c36233fbf2701bcb9f0850f354f3c8cb3fbf0d2d)
(br 161
(k 7 10 0x2195e58da29528251f2b96a9e6a16d5cda5bae10cb421969186a1e36852b226cb50cacc71d86a0ad5564a45f344728d0c18b690cac44a1d288dc312d96da1dbb693795fa196938b22d0bb2c6a03cb54a2b0d4b22eae0b5646a9607e930fcacb5e435174349)
(br 171
(k 7 10 0x1960b496dbae0472dc70f35a5b0ac2e0f72879a05a9616e5b68cb591a86a6ba3064ba5a861a1a829ab8f93db41b06a58d6173bc6a2d79434909203976583e2e0f8355c32ac81f8dda8b4d42c98baa78650d7929)
(k 7 11 0xd747a14521a4a10ed44f23ac89e6a922a8d43c896de63c8fa95cb43416ab82baf1a8565af29203e253c28ce53bb76d7dde57e5a4e1284a1a0b72c4ab61f06bae219386acb4692cb61416a183eea930e10af312518af12566b04f970b6eb129210d6c172504a4355790d5910af2225d56a8d1f279a81a06ab93c1b1576d3e750acef2176e9d0de4558d2d2919)))))
(br 123
(k 7 13 0x1685b0e4e12251450603e7e6334380b25596fbf0de462896938a835204b424c46025a9a0b5b49c24292575023db0b47c2208ced0a02123797e1ea14cbec51990b25f62ccd95974510f066590cc19440ef60c9448cb428968d4b39a2a063694442b6c0e32214590ff83038a8676b07a89681e154a4640f1505441968ceb928558532c6b6d112f4040f1505b4a0f51cd5b)
(br 151
(k 7 11 0x357d05afa5695c575b23c36e796be929a416af89725110224ab6218866d0d564b5f72c250b4d52efc08c2d355f258685916af92c9a1e0b49a1fe67007ac969a99c0055c3ff1d2407f878a50ff011f415b687f833921abe429b41592e4829724b55caa2a8a5c92d350ff295b91)
(k 7 12 0x4434aa0b53e456cea3a81bca4646b218a4445908c56da0389d0c04c40d2c033969643fc046f1131030086569f6d619652b26d4f268898ba8293322435513b066ce13d440276b72292488348902ab78c989a9d41a92c89484a1d93644bf04e060e1a8b4642d03afc9a22620386a2d110d4369))))
(br 109
(br 123
(br 157
(br 124
(k 5 7 0xf528a885a50078a2b90e57472d0f510a22d185bc3c59a5182aa2c9b4bec939b2b01)
(k 8 13 0x14652aa19c061f6b510ea2141f46aab22a0aa523216429559707c1e851653603a6c336622aaeda38a86795d9c064e1f00c3d44012ccaa320a815c5011d003552900c440309e061e855107b0385154115114d643c5415c9307e7a7e280cb80f42a88a6429861e062a1582a1ec5014721ccf0da0a8faf1a399e0ac3356af6603af525a0c3ae570af6600f1a396800c02452d57971225729006850f5108bb62a1581e20ffc701475949))
(k 8 11 0x11e161c0b9180848118091efcb25982cdf80cb8d201470321da8938e968a82d0919a1222628f6b26b2dcb5440e8cb3446021197f4a00f097b15a3ac8a2596b8016dac82301bf36c1e5c0c848130a03d4e121636c463e09290ac1e190648c051cb4540c23802566ba3064a20135e281f01346062a748040f8780455fc92b202614d601f470919291ad440380e5d0a00ca72e0240d1ca454214accb93060ed8b2a736562b520c92247c323012d75))
(k 6 11 0x2b7e28db82d4922876078525a14a19256c54ca00286760063b0f0083e7b15caca5642b9523b0ac7e44a4b440852aa0a6448e5a8657d115751d))
(k 8 13 0x5c36fc088246f4b0d150765a62b298a4b00a5b7e1ab7511ac62816ec07aa82b82878ae2b12de007552580f6f03e781eae661180eae2a0a5a3a00f8a2e04625ac03aa80f7e046aa0a038a803b2c088c4b785d071e40ea2038a85db907c5db96f15a03e7d781e5d0597112d0d4316c1695d6d240516dac028e81cc57190aaab65a01eb65aae4e2a424aba981457275b09c242b87c2a4b55c9c35490f2e40c96ab82d5727051d158d)))))))
(br 102
(br 111
(br 130
(br 96
(br 117
(br 133
(k 5 8 0xb484941c928c8408b452b9250b1b254291a78f0a168a4442c291681619815f01)
(k 8 12 0xfe73290b74450e6822560f51345a3e16108110101ea0de04448c2d0f0322858089142d344e3980bcd5929013cf4dcc3cec168781c09c8480668a28be578fab145f592ae5403c0b9808988a03cc3ff97b91381902558038581b923c3b817f138d87fb9172134f8cc092a3fb9938384e2d05ee43611818b31fd21784e600e3d641bd9968788fb916605ce8fd968c8f83f230a464059183c9d578c9691e01870c9ce85c089e548f23d021f21ffa3d032e23c7f48f40cd8bac84e81730105))
(br 153
(k 8 11 0x954d134269b85918fe2701f0f72d87006b29a0f8250f8b9d8594ea6888587803af885dc31cee1646022061ce60ee5a3e420e49439110b0f0d0772301228139c8de541bd587c2c21053761d87a9943bc3e4dc1f89ba64fcc442c8c0c00e5429007c302e6721d8e622088d804b311e5feb273030b00b06969ffaac6382ce7c202c1ea5b7706421e7a07f26b69cc07ab931a666460217e3cd14d0313)
(br 135
(k 1 1 0x1f)
(br 171
(k 7 9 0x1f0581329340463ea029a00f76d0cc080c38984d010e41e030e41f9f9858d8a8831a7265d0b7d28440ae8dcac0d14f45f43872017304977016d04a36498d73ff770780858815cd784dafc50a49ab25c87f7aee63387ed4e0f2d190d)
(k 7 12 0x5068f8eed10a84c1a13828380a0d152561cdf4ef07930eeda2e26020d8169f206c9c070770b4f925c161e367a2a01c9c1422838731b8ef825619011301967070195f770643c04372403e40c698bfe1fe0f90b01072062c9cc3c6cf41344dab6d2f89a3fb1b4e666fe3b81eeab5de985a330e02261cd0e65010501607909285f1939825770b010d23)))))
(br 68
(br 117
(k 7 10 0x2e4270102e1f9330d9481608c84a403cee044e08b26768529390908a523f8a411dfddc8a4e022612864362f81e5a2702c193929010d03c324906ee41f2100f1fb9076360f80c0bf8031fd14cc7f1b0094802009b8022e008c8021b512705)
(br 133
(k 7 11 0xe1f41fb0f9232502777070247d2325673b43277023253b432231020f3ed17510b051b032230ff04619276718c930b0c88824e58a4119687ffae295f97047564e044fc921f0948c2ddc042108c13aa0145242054362e6a0b2c65f6220a4e442121c996c607c909192857658a4e4165c8b32ebe17de08ce1e88b18222319010f)
(br 121
(k 7 11 0x6533038184bb69fc8c9e608d681c04038183c08c2d061e038444672360387f070321fe173e859a80307cd68fa7707f83e1f21646022a3e8443e8cf9b0a444ccdc7e437067361b9abb8b841889b807779b2b0bec779b93450ee1fb331dc37320d89b017717002ee1b9306c1b8586c0c8c21198778307ec8c2c171b0f09)
(k 7 12 0x14808161e0ec2ce4260182c260580ce47f56823279bf8335a261dc6ce40900c8c2c04131c82e0d8c828393806e9011390f3380c24331c8660a5585923ad3f898081905004d2260e0a6dc6d94232040b270f264372303b0b0dc089c3ce45682c8c0b022058496998780587c86c8c0ec220b090f909c6c3ce4540461f2320209e0cca13809983225071363))))
(br 80
(br 156
(k 6 9 0x7d2f4503d7d49178181306a48110d772140d7d2f0199132771b9e8768d978283684250f5141dc4d244a02028d8768d8287d0fe084eaf5fd452f17)
(br 86
(k 6 11 0x2b3d0ae565f2268832ff20c1bc3ae09836051c0b1c81506fe2689a3e0af37453d319987a051b0144d1301004352400a013f2ff932d)
(br 186
(k 6 12 0x306ac16096ccb503b8fd174c027a6307e3f23709e1835fd004bc30612761e0274cc63601ed)
(br 66
(k 6 9 0xfe238bc0b03d8dfe047f0340a5f1e028661b0b06a7a4d1780836078086a483f22cc7ee4c0d17d809250187d0410434bfc0b318fdce8062102fb11150224a1a0963b30f2d)
(k 7 11 0xed208fc81a7682d087f1781a05178587ec980b3b58c3f43fa1e1dc823f20141a5f641930342f05a10429286a58bc412060c2407c141a5e06a5821390696616125a1fc202c1a4e00abdfc3303604944526805da808d604012295e064e5e179344d1f02f450b0f40cc6660d1561a1397972088bc3dc2c0524005fd660097d80204d087e60d7f4018787e543da004bec82b32de137)))))
(br 84
(br 86
(k 7 13 0x683621c0613e106c1b5f02069480fe4bfc567b6a054bff640d88cf6741bae8e06ca45c8361ee5faaf277f0cfb903ded4016e4bf433016e4bff645c99d79388a11819e817aa8b546c021b9a00c7c050108a7a632798c6010b3318c4f304514f46c338162277010d49)
(br 156
(k 7 11 0x1f514367a0ac38341ee897ccd16c3dd803d74df4f4050145c46020440fa7982356ee1a1dfb4465d1721a65438b828d8588412822ed1b0d00e4a0945c460226c63284c8dc1f24916918ab193224ae81b15233d03)
(br 186
(k 7 9 0x3c0c39fc871fcf41a9e22f84781037361eec068146c0d02808493d4502401229e811bb8086f08587a09d1e3d7723c94241a420224a1a138171a129e81d8df688c4b076367a9e22a1e124041187c91e6607251363)
(k 7 12 0x69082f147f03d8c13998348413e885ec80f2d024160f90918097f2061c03ea5a121ec608c7cc7035dc24853c416c398c1e8241a5a42508092d0f118587df080587b812438a87d4161ea4380a17724381ee490bb52ff063493306d78292518d0e0b06a39fc5cdde6ec82ecb4558c870580f968580ce426059dc06138f0901242010de137))))
(br 64
(br 86
(k 7 13 0x24192f90296577102ca0a048561f66e4c044dfc4d126170b268f87a63332dc0a36028578f2689808051b0441fea6c45dc0435240505ff3726191f9760a834bfe64b406804ac0366cacbf4034033656179d28e68121e808e9650087ba2fa1dc7e24d3524179c9bf8eead03e4ef1e4a02260fd74253f101215992f30305601f25e65624bb8080b491f650523)
(br 156
(k 6 9 0x7f66ab8447f108065e6463b8143b808fc8c0d028fd740506cc9690e31da9a83e1fe975dc019e8a82d2f05037b87c908e48c191dc8c04170c805290b1b0dd1)
(k 8 11 0xeefe08ca42c2f211fc0d210021a17a2e109d2d0f01621a11fcc60b10878fe078581ec60790918fd8667d508ac13a034e5abb9307c76318085e6064736b231885a203f216eeed66cd99b66319a2173a6881df68fc7fc3b3f10c63e7ee1e462e29d3ba21a85703128ae0a9a8097e8060705406a4bb814066fb409815a23f66a83ff3ab30f0215f1b30be769cb4e5394060a8131fb7287b8340407c8fdb9497440360d257f1ed00f91f3bc6c94d1011fb0f2319)))
(br 60
(br 86
(k 7 12 0x3f82c2413850269a0b40c2d453dd104a1b119e934ee7208c498481622237d0b4092053ce7cc191192bb9e8cf2d0d5fc4d490ac9467abc2a813f10540f9d521ddc7ec0f92f323130103e5a0a6a89425190fa963e888d9aa0c88811491692619ab77010d)
(br 82
(k 8 12 0xbd7d0e67bf90a01c14f1004258a896121ec60b1fb0c60b931fcc600b26230fb0b1fb0025484e0805848f81206823fa1c0f804121f616631fb0f5900d3f5d1a28a05068066544004010d5f4f126c3f40021a9e337a203e015f4f10021f87014bc3f41f268f403cc7c14bf447ec17928fdc150685e02208fe08b71f0bc46023f61e12702d53b808853b978281b63344f4542f837de0e0be0b11ef011a25e4b250da719)
(k 7 11 0x284a217051004051b17290b2f903f74207ec2e4c2f9a00a3f6360bc7ec04510b89a0a404bc028d80a02163f7a64d819182f290bdfc3447c023f668f2918ce287f810bc0709704340d51b90b9512f031720bc4e040417dc86b185e18e04873fb46e4be4e523192844649ef83c01335021e0a4461eb22e7288c641183e1b170508c412e8292f5171b0d510b35)))
(k 7 9 0xc6318cda846e10b84a2319c500b3d03c340f631fb00507e8fd8011fb0f0940e01094369ecc64b400c8c1287e20601232ffd90ac461197984d06a48013d268351cbfed4410fc3f64613502020d4919e5fe0059901232f32db36d)))))))
(br 82
(br 170
(br 96
(br 50
(k 8 11 0x784b7b827053f501382c9979cd8156f74d80a024f44f065ebda09f65fd234d9c83d112447a46098303ff5f6027b77c3c1f98f80a6600a38052f5b9384d11179c9799f8631300bc9153d1341c8a9e8885d4509c14bc4db7a700a3e21c3dc04451dc88260ac8a798440cc4d8c9a134210587c8a9ee789b6e17aa4402028f86f78fb1f9066770fb3fa8021f2ff9b19a1609e7be978a911b7b84611be97a952233f0937)
(k 8 10 0x10ae816219b2ff0be0b5d2f909a725399a048a9faa6c2c3ec1365fe167f601ea7e370b0fb017997f8589a727e269bcaf080b0fb002318ec1473260421cb19fa8aae8425f3196e8121c551c973b17ce4fd3c6741382812729b0170607fc3c3d833b2541799fd859389527084090b3d393f19a5e3d17463933b0f4e45b8fa82d2a4f4e0127a4219a171e024f484fec11119fd43ba7a8dee232f32ff9537b3))
(br 156
(k 8 11 0x680d0b2ff3fbd9021153d06af881b8a9e87e089dd1c342101a4206a147702f68597f93dd82703c344d1384e1a7e5fe1bf0ca83d834283c021f40eba1f454fc34770f8becba09ea9b0fd334bcc04fc6697934c61f933a334bc153d00787f83e4cd3e5f6068361f126ddc14fc9c0d4d85e67e6ee60a84c33c4c049c5b85a68374503c54f406c9c3e0ac60570f30fe9c380f0ff0883e0ac61dc541f05210db1)
(br 176
(k 6 9 0xb300b273a7ea026cc75b104eeae61dc1477150bceeef0d04ced384673371240fb3980209bb27007ef0ff6824f4770d83)
(k 8 12 0x2c0a0d08cee7218c160207c9dc34210581f630517c1603923b15326233b9cce83d29004edcc0d02c261d42d340bd48c2436549104cbc210d7337e121cfe23c7d4fec60f97c4119ba6e3c2c0f07a81e2a0d211d4390283cff44b1a8cd0102834bcbec7f0583609a7056930fd0102ac60ad8c4c14721dd1c721b373a034bed4e2ccea7fa1c8141a5f7be00ac60499ec626049e802090db30f49ad33eba9bca85f60f4a66c2fb24d4f367637ecc779b377359))))
(br 178
(br 86
(br 180
(k 6 8 0x3e8a26c6e8a1502bc81b051f534688dd1437153d0326c3fd03cc7a13372f503e52207ca1c4fb25c79344c97052f301)
(k 7 13 0x23c4c040382b18030d8ee022a1dc040e6f8da29ea440d815e43e0146cce0e3b808681b039e839bbc880e260203836076305004366c035cd04452a5362fb05b3570af419501c128050435cc910281b0718cfa4a1a0929a17dc287e90a5fe0fb019d4b0377d3d0727a2a0390e11d2f529a02261258c1433804c17ff9d004dee8619c360e3b80cd81f2670d804bec34444db7))
(br 96
(br 50
(k 7 13 0xc9b068bcc047906e7a0624f4c9f60f31fa6c410bd4dcbcc067dc6325c8e7a0de5c00aff8160f5a90053cd1c3444038044c0d81c022a688261105e62f537230f9453d01c5f058086e7897270320700869c87d0fa291e22cb8098e9727bab5664a6e5eb7)
(k 8 12 0x1cb3c7d4069ba3f65c1c8fa8489c89f5c2c069b90d98050887f42c8f3a10842035be44d06e7cb9c8724b9b87a0d26a385ac826a3858a711136721f72e2108e3ea035a4cf08b1cb886bc1c8fa8cf03614114dd70b0167a0d21b33fb02f08aecb80d479dd10021e818fc8c0bc04bcd0407c7c413012f0f49a0d6487a0d3911c107a5f21fd1341bc2029d25e4d114f43d011e436bc3d0f40b4d1f0686f711119560b2f01b33795))
(k 8 10 0x29dd6c401e9dd4039c8041a82e60681ba268d896e0504a5e110d8f129f267409b180e4e29c54f4110d83002479d0720d6f900c17e08083ce5dcc05c78849106dd8255d07c020d2f50fb0265e0d730029a0086ca9bf091e2111e219b0fb0421a588968e173a0e4390d0721a521485e023700e7a72ff2e01f2722a01ce43485cca70342f012fb05e5f641df03e3d0bc4603660f8cf130175379559)))
(br 210
(br 176
(br 96
(k 5 9 0x3180ebe62a038043413072d1058a9e84ea38583ea380cb88e4a1a2201c4a1a5eb7)
(br 60
(k 7 12 0x17817b7e8fce0408bbcbf542f77010283b9ee78c6689ea58a81b0701e77111dd2c4bac9780802978385f4b010f3039854b0e4bc9434199287a0d7701a030aa144a77470fe691306854ef1e2068544185395ff0ee7a0d1f109)
(k 7 12 0x1a1561a049ca78d981a115b83e257094d85f18f10d9805575bbad884e0d086cc0081c9dd409b18bc1c8a9e83900a7d87e49c25fbc040e049286a0b992eb325c43a3a5d661f62bb987e80d026346ff4709c0e8706d5d88fe08aacaf2e0690d791e21b33fb0124e0842569085dc24f4111286dd8c9130049c0081cbab3153d04a2a7715e27aa47d984839250d4f183)))
(br 96
(k 7 11 0x4e360500ec62624d1405be81611c3f246c54f43e905e4343ea143cc7d034cd04850772213331b8fc8074504c064c2509c04278ceacd76761e5e06e27331f9b70f4370d01cb33d039631e8aae89a3d371f900272268f40d8ab19d82a0dc90f0c66882cf45410978160763059311)
(k 7 10 0x667db31f4361b8fca09741c848147d26c7e44d178881d1439028d80b9d02e543d0f47f1301c5f832ee60326256cc850ecd50680978020d1104a110d099d00886826ce54b37306c09c28080222029aa025e099d1fb0f59)))
(br 202
(br 156
(k 7 11 0x1f035f412868d8011101a0f3017d990f42202835f40158c346d7407cff4dc63050680372f4c1f27db19fe80918c60f4c62266077c1318988e370d11018081e929b80a318a8343cdf4136c44e3b0f318e1c63471b0f)
(br 86
(br 196
(k 7 10 0x911024f24d905147c732b92c124393444064c73016cf2ff39a09376619e1f77602c3dd5a47e7d989b5e863f202cf49a02c249a7603e49a5ea3e0487d9c02d34bd40c95166e17f91b2e17fb6f70ff8fd85feb3578138fb107a1326894bfe5433732f50123)
(k 7 12 0x8f232ff399220584ce823439347c272688a09239e8d9c8118a84e361f630526c112066c2fbd5990139b411f90661b812b8e61e84c3f24d9d4b1f424051344c464caf599cc0b9d275fec7357acc4f19d810263f65f20e71e65ea58a75b22c6548e9d9f32743d47479289e6e63f65fe46021363606cbec441b41790d))
(br 96
(br 50
(k 8 12 0x9b2080a3907a23063f20280401110e4264c0181a02bfa4608952fe600adca9090120d8f9112a4391dcec447e47fc17fbfd9180f13b0183d0911df0f0020f8480223260d3110fbafb0221f6ff603d09d3117ff19c760312bf981f01df89ffc0489a871342c443ec04c7c97fbfdb7b8780203006a3e98080cbd4131eb3427eb7b97f879180485a0e3ec67e687d8318f43ec44152ce67be87dbfdb7b8fd4269c8667d0b67ace6e3d441af1f937)
(br 80
(k 6 9 0x881613262fe9197f8720e64c460e417521e3fb3a078970d25d5a72268f21b9f1fa1373c2739068fed78c60d0040697f84d2ff37230fc8558497f8785805d4878420b2339e1)
(k 8 16 0xf71f509baf561e83486cc1351d1e3ea069080f0303d7ec024f43c1ac72f5e18c4d470f49a73561c8c62f1f903c72120d5f0421e390f41ac72f3a034846bd5b3c8f2387a85827478721ee3ea0932ff4f908e783d4ab2af843c0487ac78090f0f70b0167a0d21b311e3ea0f41ac72e0ab090f3d0690d7839ab047060f9703c499d8e57e42e743ec0690803d41bae1f61e1609bae8f1f501ea0f8f0223f20487eb8580447e40f5090b3d0690d987908c1ec72e21af3fb)))
(k 7 13 0x126231523f2239d03442e60c6020dd78101a365d00a20a28f80a364d904064c39cda0c04f2405047e4108021676398143d39068d70b398097f887473982c4306460110b1f044375c1dbf9d98733b06c3f920e4172a318853c47fe74a925b243d110427a1306042723e0242c4276461e3f618c4c1a10b98161309eeb31185a684b0f0d9537e1))))
(br 226
(k 7 11 0xd54f19d6d0253a867993021cbd780b6209816774464214040667510051b831b8c80d8aa1806ceb6ea85ea25881b1503cc36746746640bc250d9d1913a5e3d044b11b0d510423fa0685e09068fece9223d2dc5e3e0f887c26ed0c0f93a73010dc94641e8821b2a0022a1f06a0b985e0bd1e02260d9d5918c1a23c4c1a0227463b13fd1b51350f)
(k 7 11 0xe0d671b46d747710c2c0f9069095e3bceb69180484e5ebc03d4221aee1301b2e0b624fb543e024f5de746402a473ada0ec0203bb0fca180226c4435441e8343d06ddc180d97af2dc0a0db10f413d500e0f39b1347a7ea2a039440f37d0d9d199904d0681e3ab3a322dd347a006741b08d886a881a08576bc03545740937bb430f))))))
(br 178
(br 66
(br 109
(k 7 12 0x5fceaf1b6c41b1787d4512459e9978086e072abfa08236b4416fba68a08914da035f4452f05f62af13d3013c81f576c66c0a9f89b819180091c781a08c4c06742fc782bb289a280880cb86f3e680211e165e13452dc0c4ad58110102f3411b97a2858b71cca96e1607c2739fcb76daf43)
(br 124
(k 6 10 0x2608fe701136539d7200c16045200376be25cf20205e70a5ceb10b8f2f0da4bbfafd816661cc3e4a4f40702fb7725152be0af2178a41b44d7c171e0891eee2997010d)
(br 103
(k 7 11 0x9fc2f195a237721fc7c2f0125d5a399b5fc6ca4450691e0d11d1e5e02260ca8a01005e45da22050dce12d7c017f7312c0506bc805650688b6cb998850b8d81b19b2852198597a2886208dd36e6c10bec82c10261e66f0a3989b730fd1cc3f1608799b8b808c63d002261b829781f08162f003659bd100b8fe8bf66d95b4d12f9344fe0d8042c1b00b698c2f0323b1)
(k 8 12 0x21f0ae423b106c2a1f15c21879c99c411b2525c04a4328382587318680d47035cc58c3bf90c432f010fe219992e1a2f012901aee25034432c407995e9f67e26e07c979bf80918063fa2962025f1e2614b4411c7ca8568bc044c0aa380d4711258397f45b90061b250226483e48e5c040f94529730270212804063f88444d145b91fc4521290033900c8a170202c040f94529e1433d))))
(br 58
(br 86
(k 8 12 0x244263d2310e01069944b8f132b456922165e6464b01b2eafae5f212c340091a680d1300e8a010d9ec1896110027a3c80435dc2f3194652fd5fd1941a5f2363287c361f88bcc048f5d1c1304c8c08f2f323011326ce84f06fe014ca91d700601230146c9c20f4c6e8a0cc8c0426d7f432a097aa28d9e89b011ae963b8892802cd888d86b984780898024e20cccf4070d972137923c771dc465c0434390689d13014dcd)
(br 176
(k 5 8 0x2ee03444134b258304c0106bb86e172081a2206a592820c1dc8a5ae271b73)
(k 8 11 0xd2f01a01a6979918014dcd0365214a7d8520186c141a1e81b113b868081503006523604e0452025e72ee611801938f48c069f8b92fdbb5ae6c180191a689b9bce00b3414a280f9b9153d0bc150102a462f0327733704d1291402160461a52668bc469af3ce05e6e52e6026224a004f5fc46108027ae63ce6c186687eab8840d104948a06b34042c0357cafae03404a5cc068d896028d9287a8a2388d9a730183e117)))
(br 50
(br 64
(k 6 9 0x59497a9180997a9181b9b069b02f5234526c0799b918ff582022e0ae2127731900f818ca03028d80798997a8165e60292466781b3a00d342f301230270e0d83cd6d)
(br 124
(k 6 9 0x171e1381e85e165fa6e008b94b980de10045c059e879230886add0e0c47934dc4d06d78014d1e8367417d8ff46e7a052b9470112f5eae0bcc7fa0297110d836d)
(br 46
(k 7 9 0x9a26a482f5fd04d8f370f417980a6b691ca8920f4a46306a48881a0045cf40082c36da9247060f4008b8694b9806088091443b28be8701131145f31898461b1e0587b060048a7ae6520d87a2f450bc95059e818163682c8c3d068892a5e029205e606da7488e720d11401490b954d43)
(k 7 11 0x5e619934bd48c409e84500d6a49345c1281a2233061484e138a50465cc2500d1183490019fc4bcc1e8181e6025ea661b4911d348db4cf0d302333d0c64a0115a1f5830f74912a5e33db42395332705e4a178185e0e068bc95270be04238f0113122be2fc181a2f23a05cca42dc7d40d476d00c1101046bfac1046ca392f345954d43))))
(br 42
(br 86
(k 8 12 0x360d499512674830367a4d00d26557f4034022702114f4010d29022651b0043525cc295c84e4d7f0f4290d26a383ea04594fe49d20cb82241905946c9a4b84ac64b8086a4809b2abadc2dd949c653d098961a82e75e0682fb5fd26c5f61e83446d53a360352c06c5cf42fb6086889280d1665f636bfa18c6c164d06da81a4d0f41a173a9207a0d4b2500445008384b010d7710401afe97d9d2138280a1b3636e7ae00d9783af0088086cbb9814808681a014d9dcd)
(br 176
(k 6 8 0x2709bfb46be0c7f1e8824e17c4b80bfd3898923281b2e5201f040103d3807474bcd93d885741d773)
(k 8 11 0xe5ec7342906836ca1941abe0d949fd3ec3905e06148d828343d0680cbb98004349a922f950179b6200972290b052019385d8b9805e6d8892cd830bc9a008060bed2c057f5265401035739a09401cb998052d24650365ca5cf84dc66c1a549d0033a168305e0d92826e9a286c1c4904d5c3d099252c5e02bfb2a1ae360e053a67a8a15c9106a58bd2406a3994a406e08bec779bd70173e117)))
(k 6 11 0x10c49af3830940617006213d26a1ca8269181a00c8d36740d834925c2ac44f6e408dca6a184d230453d06dc9350c7f5b4118fe804595266c4d00c021b49236db1d1)))))
(br 98
(br 58
(k 7 12 0x10a588afe6a02cf408e3e420085ac9b434a4232f9fc236d4d0061785a6f3832470970302d16e4229abf9e86a018848c55dc83bdc8ecd42fd0f70b7f00c0d07b81a2fdb9098ca393c1805919e8ee0f2682fd2888c3c9c03f64602da01404644dfc09939341b0521621230d470066a084a51c290b2fb1)
(br 64
(k 8 13 0x78167703c066e03c2c370351026fe268020333496d233f100302f68fd464125443c5f200a320f2fd04f938c8280d47b47f77c9b165749d26cbf64c019b9648c231703b8141b1ea0397ecda0fb403cd8d4fd4172319e500401918231522bf8525e7a39cbc6d234d156514703c0afe0328e952fd01a8e95512f00c03510c9b48c9c008580506808c80c0311406fa015100a033301406360d6d4999)
(k 7 13 0x46da0a26d49144da46249350cfc654268ca0d2a1350c1e836e49ada178da92036ca9117a4855dca29e845a107a6a1ca8feef8464a9b9649311a1886d3108b89ac513674016e49c270633ca0fe4e004011901b2a4c180197806869a00cbc9c00d580d265443001911b006bf69a0d496d99)))
(br 90
(br 58
(br 100
(k 5 8 0x1da730f12ef8c83d489f8b90597f8b9720b2f920c0d97ea0c351c230347fe5fe0fd736d)
(br 124
(k 7 11 0x2101fbe16b52e6ed6224ee5cc1f42f0337e51ccfc401d2a4c019bd0efac8bbb903c2c2ff0840f0b3fb05ffbe3fbb8307eab8710d883b85854a5078ddcb9a884207a0dce160d802858ddcb98b80a0d00a0da13f10149301354362764c0434fc830281fe1f0386c348301176d)
(br 97
(k 7 11 0x29791d8c0d83544028850ea25f7602b683b0b02eec3fb016875106cbf6ed1c17e858327f62e4bf5b5fe0c0d3b8bcc67f002033ff258021d9143e5fc2c3f87a0c5cdf1903ff770b0168a057f03e40d770348c544b016ac057f1b5100a9e63b83834df1b6d73)
(k 7 12 0x475c84763b108406cfee04be2166d58a0c1f348ee025dc84d2ce0db2eee02058db9948690d1fcda36f3805c358cda4a7fb1047635121cfe33071e009940f563005fc01ea26d0bb192868c62ca4c04be044c1025e167f0105e166d0d01a8e213f9b6c45c858420b06c1b2ff6d473fc18830f506c221a1fe0c210d0767fe7f0b150d25e1b0581b250d29733d))))
(br 100
(k 7 11 0x5881634f158810366361ea1602d0211c187a9029241a78b1da81e07b7d3c5cc41cc80200b6b060f1b041b58325df191020d0c600c899805171b16297010d4907fe9e20d87e83ff558086b9cc847a460404250d0c68f06a4ce8029946d26c4270146c03deac773ff010d733f6d)
(br 64
(br 202
(k 7 11 0x5e1788c3cc3ffb9bb938c62f490bd0e0243cd8c4c210bdccf403ccc5e4207a4a47a0cec3c39939248f3d01631702b0e0171f0563493a49c028cd8c31c7808988f010a8bb210ca472a8a7aa200afe4e00e6837fb28f804631221ee0266748c60a36920e68aca00c9e6461b2cc25238f013d6d)
(k 8 12 0x19c670337230780101801053e80d448c190fa770d37a504c2104d8cbfc872943e1f20d01aeebb3998c04dd062fca004064600c0246da178029203e6803453d06a881a1b8453d0119c35f400e08026e0c87e8190fd066ee0ddc0bfcbcfe5d83f5cc9c0d0d8c602921080dbb6dcd051799034304045d42a50942f12808c8988f0244c333d179b8cd6d28866640ccd5280d37a10bc6349930bc1a179381b6349668b807251785e4e1986d246414030c944cd1fd0fdf))
(k 8 12 0x3f510b02d0eda0ff45e61f2090b88705a884e870450bcfb96d3f0162ebf377061730e2121402cc81e0fd0a4fe5427e1f216a24390f56036e4845283cb27f61483fb7376162e21c0b3d2ff02c870040b0d8f2ff3f6d9d05c6502e0a5e17202be0b0d3f0dc2e1b80717d87eafe81a01c1519905c0390a02a21440c1fbe0fc80d6701a9603822f321e8be004347a16521140a164e0357c4200a3615510bb93f2ff0bc1a106420b17270010d003265ebe294dca5510044b1b170b295f973))))
(br 170
(br 58
(br 68
(k 7 11 0x329062a3b8443406e59fc3f0b8de0f340d00b06f7e59fcf46518cd21a27021781ba2c081711a2816123e7a3487797010248434a49b11eb803e4ffd5d064217bf8ee0483e48c2c72919d5062e118c8feaf308c3fc06918a81a051b5127)
(k 8 12 0x343e3c52270b10832135da230f0fb7f09a1086a788234d0f9d0328fae068479b869180785a6bf88f01ab21642c066e460342d440f144b2173a9a5ecde70721a07fa0bbee501413da2e0ee3dae488427a1b86dd9185bdd9381606c2c541b07849e80091845dc351c150fec295ca7893bf804dc85b8242ee4bf6ec109e8241a2e004067f6b508fb0b1de1e3c4e1de1cb70bb9bb51cd83))
(br 46
(br 66
(k 8 11 0x1711a1817b34ec118089c08360b87c94b980bd7c910b297309a47ce2e8139b1711a197f80506855740ae4c980203232f302423009f4015ff1f4065e9223c21c0a3cbc041497a3c244c7d03e4fba63e88c0d347704869b807cb9c984906ca5ccbec0b8f83443750280cbfc029fe80a668197d815c902c99798334044f24cd002260d2f0f90c692430508f21d499819b8374316e0943ed0fdf)
(k 8 12 0x4d5fd0b01f39da37950f41a149b80232a48f465291df5c670d9b7301b9780f52fe89a0d2f50ee1bca6e471f2a2b502178357c0d210121a910b29730471e1dc2e8e7a1487a03dfcd18c1a318ba4c183e2f2a42f360296e1518a81419e8487f6817a492a9a3e09849b91e950269b817317f80302919798049eaec188f130e6952f4925534df9404c0804c1c792a1cc242e04f42f20d8c83055cc2c418fccaa484088a090f50b954d3f43bb))
(k 7 12 0x24ac8290b0ddcc8f138121728dc97e60c1260c642be690646a36214837773e85837732dc1287a61188f43739b818fe4966823cd97f8bcc6e4762b3ca04c972973336c40a835cc15054021f02a7eaed33490167aeecd26c5e61502adc6ec5440f41a2f295102a0d5183052be149342c09834303e1e8143d20c7c543d404c049c7ae6460149c6c0461f27a1583cdb1bb3f)))
(br 186
(br 58
(br 84
(k 8 13 0x7a0d064243d0249dcc01d2c227a23c040e09277f00a4e1a6ae07a5844548a1dc3e8e73093d0444b08a385f641730d1b026ca068ed7d0389801068988ab81b039f4f400bb91efa1a96034190f5d71f40f8d879e83226124a0c626d7b501669470846900bb948630f5004010d47130842f5730021b3f06c010f87c97aa39e8215f32b87a1306a385eae64f7646048df070d03bdcafd8cc340a361e878d33f1b4bd404328283f01130cc333e9dc113fb9023be3f130d79cd)
(br 68
(k 7 13 0x2f1e402330d0057f2f3281bcb3688436e458ab72c6506b6802fe04436720d32c041f027a0880404bb8d8122f1f0ce3e09f0fef879c8660967250946c05eee720885a38086949966d07e83b0fbc80bbb01371be026f9d8793817a80bb88c1fa0fd7)
(k 7 11 0x5884340b4d08734004f49a2586a380980c7937341fada066c7af8b2811b363d7c43c2c5f16684e5f1668790823cd0234519405fc048359c039a6edb6208c034853c4943c2f903d1506c34bfd1db75c178f86c2f8f005028f1300d651b1e4b70b7f03e0d0b2f4d08c4bae0680f06867088684c065c09654d01c02798fcde7)))
(br 66
(k 8 13 0x297f0357dce7358836b28634905084350c068da022624829d41f62369e7347f45fd01ccd0107c4cd0f91fc10121f450e6cdc101370932a00525cc06c121fed3b03e10869780d8f148492a187f0ef8024a57cdce11ca8014905e021f0d94b9f08422483652e75e11d8866b38387c3b8fd85f82021b0c6d33b17f4048c3f25fe0fc89ab119a7009673b0f8fa69918fc4098250ceb82021340412218f9360bc4c094d437d1f937e5)
(br 46
(br 84
(k 6 12 0x5dc0591c791e87318980546d5c221dd7f5da128e7323c22084171e05c084a183b2286c7311c2c04fc8cf42f5cd03b9e8d835b40d0b07606e3c155c1b116349)
(k 7 10 0x5e26919f9b4cdb10020f3d268166d499507a2f05ebe238597f81a6e2087f30d3f0f29730040b2947800a799fb965400c08be0b0160525cc67c08012f560ca80b81732ff134110483e09c1672e814bb82605a69f97a80852254bc956349268fc9b80b8f0435f8a01b8302e6002630b4926ca84297902124a1ea444d40849d8c6c11fdf0f43))
(br 64
(k 7 11 0x147b417a80f8ee3c4edee1e7e461255c470900a1306c010da39e9f9185eb9b060086c0d4915d9a42068bc0d179082f510b2918219e507fb1f99b118021b513f07717a8e0866649dcc07e42301990dc450fc9986e3e028d80997a91809fa48839907c12013fcd6d)
(br 52
(br 202
(k 7 12 0x352452be02f06a1949357c0681a2f5694a190e289201a05ad212701a0681a36cad21e8345e4252e6109948f010cb1e029950d2406c3e5e0a0086d949c9b2a18c2301496680a36016046f1e4d0039a08a186b680104c682349910ec0118c6c543345081433318e3c6d1b093d00411790d83)
(k 7 9 0x138a4270150e5413a19260c17ca86d651a4be1a5b8325e0a2f8438a950f431fd17c21c51244e1794b9804c04365eacb2a04d5c461e832261307ca0357cda17d244e178021a52e626813456504c042b4bc9c16540902a440908d8c4c5f0040ec6a10d8399))
(k 6 9 0x2e3c0b0ba17ca36836010b3f2f923c2b4a40d8f409fb6ce80df280d04d0a6e6408868bc127e52e600417a809187a2205849f801194110d793f5f983))))))
(k 0 0 0x0))))))))
(br 121
(br 119
(br 153
(br 82
(br 176
(k 7 9 0x589ba7c1e58a76642507c6225970343f3bbe769db0600e0c1925eb778a866f4a5995c9d4b2ccaed20a8af8b5d8f895d1c0305b47151b0d27e6086c4dc96ac930dd271e60443e2b65d3f70a42157c94f1a7)
(br 182
(k 7 9 0x5d04643663991d2e0352e54088ec463e427e086ec6390d99ccdc10bfa974088ec86cc498dd394a6e085577d641743fa435ebb30411af500d7463858761b8890d9b782cc54fd57694971092e214af0863950221ea0d21af18eab9531c86cc08aa70446768555211df07c2207dfcc7fb6f7c537bb3f43)
(k 6 10 0x7e208d94e1e20bd3aa2d48894e238548bbe111b9300cde088043602a26116d0ff69fa83431b819f918932eb7c93a759023833f0840a9fc1aea188634c7e5497aa1c987e032337a5)))
(br 130
(k 7 11 0x8c08d0ad8223b106228e0891c6c3b310422a0d1b81a52d72504e291b0767ee370343b4fd1fb23732ec0b5505216b21d84654e16bb9a18783607d9ab23709981d13b6542908858c714e29beb26e874209d0202f4c1b0ffc709ca50c3c14ac8c714b99b8522120452e61d8a43f3110b43154e617985ac455579ccba7e0227e75a1f983fd34110b3f16d2303)
(br 170
(k 6 9 0x6987e4605f4cc61f91a38520c8788ec230c8466e0662cd35c0a60cef2283e237c79508716bcfc11d8e7f2a2920c03e52b4ef8308714fe044983c03e58159e143)
(k 8 11 0x14200c033136c3e2296b92f280631991908d06162d71b9306e84b16b8ca0646da0ca064650eba19f89377a64448a36807ca3940ec48ca10788c37192c4a4940f04a1e5b190dc3223033101e237281e19df8114a1e881b0fec81f888ec8c6bc987c6dd41291684251901f2024626076077da863e3990d67877c1b87c976414aa852e63be060c814358821550c60c1b73d93f0f17))))
(br 132
(br 155
(k 6 11 0x4487263621d09ae431b919f80887c91968371116c7707971dc22570dc8c3e69410f7db34210cb48f446b924441fa901ddc0887c9182a3b03e4ef3220f3c834bd71b17)
(br 151
(k 7 12 0xf8ef220da1c947f0acb427c9072f49225033220c92af5dc253bdb016d58187f83e3b911ae561f9692918030b58e0e1fe6906c0e7606c1d1d5c056324aa60b6f4042d35c5a5624917ae2d190b40f6cd105ad753db1b4b08efe0fe8edf2cf09a8e370213cc6ca697094841b470fd6206d1f65fee42695b45244195eb8792e9f83621ae873c1192b2d11)
(k 7 10 0x1b6688b4169b8fe732195d48881961c45b633eac8e0eee3947e4a9ccac3c4d727988918087e1dc64b4230b4650607cae88b60714e32839709fa0601950a78b19d72b251b6ee35c5a961697bae11e38a40deba5bb808426901ddc2d14ab87e6b95919283605d241b2993ed92c1b0b54c8c2d5288bab36846162fae038771703c530f53f1db973b91)))
(br 167
(br 145
(k 6 9 0x2050da41df2c7781079b0524a63b2aa807ce3d689401f26fa78e65b4b2918408b50d6ad2290361b87c8788d31907c75703fc36074b)
(br 155
(k 7 12 0x863765052ad86ea59421c08b41e6c1593af413d4b2895542987e61e3520f8ac94992e8ac6d5c1b4b01ff7a688ca9aa6325943e42b1b2308c3f0a27e2aba0d8461b1515adf9b320fcea4462ead9b8179c0839365d1b2b11)
(k 7 10 0x135244425bb8397a6d80e228608a4ad80883feb76c295b0384b956bde92858887ae1096d587f877cf0a71915a186d5c1c34897db35d4d26b44903dc6d5c4f333449b101f2ab5d2d2122c0f95596ebde8881687fde9323f03d327e63604372d70f5255ae922543dc210f50927e653ad2ddb056192d074b15)))
(br 97
(k 7 12 0x5aab566ba58960e7ae9607771b6077713011ae0664555b6eeb607e4037a070375605a1ff2a16ebde94a00f9f622d2119f57af22ee0b43fc233ba986c169cddc1d2c54070983611a996c0ba98780e11a996c170fd7913b1ae2da90b7242b551af7a32aa80ec7e6c1cd765cf07317d74ba5bb877071345)
(br 160
(k 8 12 0x1b1dc5be50b608d8bbcc8c82d8b6a7421b0365d5b0988b6836a27e72832110644c1fbe418831907efec8267703cef9e078622519550888ec74400b984223bf8a41dc1f223720094b9a55641af9246020a85f625dcdaf3602ee1dc2955c902a8e29db1aef222b6da094255b095dc250a4c4be554c1538ef36e632560aa524a0364a12ee76c3c5412aab6c192e88ad8b601ddc369cc3c4ca461101023bf8ced8bd7f5325136f)
(br 174
(k 8 12 0xa50b82baf10f85b32e01cc4db1e4456c14e4817774b04dd33cad88a2a3856114b656115dc5f865408879115b6d026d6cac7e231686083452b0fd0252b1308a1679778b0970632c4517f45ea3696eedbb22fae06e1e132514d6c1d86d8c2553310221612d442ea68ade0ec3c27c94c44c0643c555b63240fa6248c9e4456eb40709f0d250f00e4a2612b6c2ede9244a07977345d1b115b0f7)
(k 6 9 0xec3c0c8ac943698c8a862507130a6dba509464648540fa602a5b4ea5378434f92b19115b)))))))
(br 105
(br 155
(br 90
(k 7 12 0x36434a78d3b2e60bd9a250067e23f529190d893c434765ca52827d90d8919b9f8837a10436327beb208dbe0227d3f14999092239b124248feaec8cdcfec411b9ecb68732108764d134a79a21a333164362a23bc0113230ee3ea2173066e5770dc4c69099f9289e10d8978108021b997706e661b3fb14917)
(br 153
(k 7 10 0xcd3719a1080c8cdc25234b1579491b690cfc218116d019189821dcd7ac487447305f2623590d221459fa18436c93cbd9a1f919bd284a2904a817369025178251fdd1d3ab08c33256d1303e465581cef1f773bca733252117)
(br 132
(k 6 10 0x374087f2407c2df5240fbe83e0e03e4bb86c22e043324c2e3e9352409246d5c55a787cd10bc086c1768a4888b13710cb137a510f440dc086d130103ea5b1371723)
(br 97
(k 6 9 0x2f030cc1795e2c0191e8d8a48668bead02663b8bc0f9991d89099e668bc84a46d0cc0f021248d27d919981c952fab13)
(k 8 12 0x6e0466613269b9f81f4087c8de941f40824a04bcd0cda1b6e4de5c43125b534ac099b81c09e92fa174a4085b0b49056da26220523e2196e07241e23e9280f129ad8375893c2df5247d13a101497a0928115b02df4d14f116590b414909ef2690564ada26664c8ccd14f72b34411f01c431187ca7c13cbec82b21294c8b689f8a19b4ccac3f0525e1991959625723c525e14924441487c8fa9a12aa48d4fb33233f1165a29e5495215929989a0f97d133703ad)))))
(br 167
(br 107
(k 6 9 0xe044fe4cc57088ae352513e356c55205cc831ce05168607c847de3bd08ae53873b3d3816f1913ec4a479fc89f9e399670608c3dd6717726e621dc3e32219b2e63994b76d94f3709)
(k 8 10 0x191b8271c08cfc2417849094825078858a407e732376f0b11490943ea2d908db1280e00ed84d5bb892310575a352505e1242520948612c0e885e4905f3e4b2e00773770901e702624222261789a9211b6835971b6333f15b6928da1f504e5e1aa482b496d970bcdb490521b867be5c94840d62c4fcfcd09f9e8b490b5b0ba771106f250f23c952f66d09b84a320c94a6f3723098d))
(br 159
(k 8 12 0x48d6e51a34754c7351305bada16a8771709107b206976c4d4a4408abd1d50fac7b131e3cd44c03777b19135215300906d55589f9ac3948d82adb44e342902f8ed78d351f4823e9dc5c6d0ccdc6088982ee3ee98b9f83c77190fcfa0cbb91848086639832aba63987eaaa60662ecc3302f422daee9852a75a0ba861913cdf440cbb81977d30d8b848398cec80b02c5c3720a0c6764795507d0f0fc9b9062e19734f1cc7319d73569)
(br 171
(k 7 12 0xcd04c0809aa014915aab409781f9ad35604c44917836988bc875a679d6061c6dbb83f231bf492efaa1784d58089800dc4ecebcbc57aea1c087c84908cb10c3e4ef408dad80787e74c191b81310261bab0f8261b0866c979083753cc8c87c8bb8305d55162647e2ee62646418e49b9323f17d9d3810969)
(k 7 11 0x212480d7b5de778fa99b6350f921770330b8fc864842402433c90b810d5246b91924355b0f1011a424909a56c0fcbb8279c0a180eeed2121b48c438711e3eaef00f56d398faed80e2f01c5e3ea87810dfa9f6db0e792236dba82f4fb679249c072f98236f7309ab770113)))))
(br 107
(br 133
(k 7 12 0x35472041e508cb7942f21325dcbd3087963e2658d5dc1c07c6843e321214c440fcb54416bed28274cb733f2d5111039a81b1115a1cf252ee5aefbaa10c5a3216d2848a87f2f0ceb4511bda28613cbc5c2f0b1549e8b05f65e4911790d094a111cc9e1783e4b5442b4bca5ae2e6a058771f210945)
(br 98
(k 7 13 0x1a8c9280c40b79a78ec804c7d69685207a8bc04988bf6484179495dbc0cec9a8b554059a8a2378ac2b37e98088f8989068f14929269c66bc0947c44611e98b85c8f89284a460a4946f31d319d90a75dad29c24a25b3a0622d0b47f4642428ceba8199d00f310b04a310b1701e129b988cec9aa780496dd902ad003d5dce2954845cc18056eeb574b65ebc2d0b4242dad9d43)
(br 91
(br 153
(k 6 12 0xc8ee0f88f8b83b21968d44f24dcce50f8c842874a1294a762fa619a4fbb173362c5b4e021d793cfc1f101f2d2dd8e7b257c5841dd9cd3cd407e46b069e2432d37)
(k 8 15 0xcc0f1b046ea1ccdcd54c970d6445e115b0751ac89d88b4d06e9b8a15f529b4e061a6034f362c09fc6aa9856534c8dc0d3444c4112b4bc1bed4813506ae75a220b6e66b225a8d4bcdd140dcfc05f5e4fbb3f06c5fb26c998b89719218a61b14ccc5cac1cc1752225502ee62d8cd3d5c5edf6a45ba82e4dd14ccd703f26e8aa75a06c0fd3d021fd90f1708ae6116d445734f373525))
(br 84
(br 196
(k 7 10 0x112ff04dd809c7c589204c7ddd7857b504847bb9dd9aa79aa09108d412c7bf88a0304e68fa3a8d54c8a1aad8b92fd094703d4a2790e5b811101e2e2b1a928168f0331d9009cbab85b0acb88d68b31902321b3a502ff0f52dd83f203cdf49fa1e9e27e121cd444bdd804878fd4aad15734f1352d)
(br 203
(k 7 12 0xe1476b843af0253c08ef9be13c21c3024f432b0258f0945d0981e12b5724907612258faf076ea2384a78bdd818dd8e5732b19075a53b1283b12ef876079895028f76122fb2478128ba963ebdb20545ca7158c811b543d78b0ed662d8535d15ad047250f8787e4079d91c5d9fd2a181df26ce9c6424b40be28e7f39ec8b77ca205503b25d87631734f1735)
(k 7 12 0x6f8ac250491e8111e762504d78129e7e2f760627623ccc33ad250ec194713f5cc245f644f094627304aed39ef8cec9a84b9992854468a81115ad59818d41dc443e425984b9fd7accfed768619092d)))
(br 77
(k 7 13 0x5ab145a0122e5f1d9146ec51b54f009b32d0125b7613eeed50c0489e7e2ed900662156f144d55427dd827a043e122fb22d1daa72181b7832513573364fe6c908b46a00c13166f008ae8115d0187d8bfeb4018569426ed665a861d76421849d6ec334872f766fb501897eaf8ecad40c40c2a0bf71c177d253ff73354f37)
(k 7 12 0x177305d4c13e5ccc2d05cd40cd3dae2d539710c892886219589ede0440cb451355b06626ad88886210d5ccec751bc63173305cd4944f152560d554e64f6f1916b528606622193c1cc653cd4730d4dc3257847ab109fd84fd3fbb432d09))))))
(br 113
(br 133
(k 6 11 0x11cd56c0702d35cb1106a1ab98b9351b169c22d6ba4bea58a82dcb2d84427d43c3fc658b46a1fa621470d45a278d45c95cb35c41a55bc6a2ded0b72c10999aeb935177d4b25)
(br 161
(k 7 11 0x18880601e5a6e4a128660708c6dd708e55340cc52c09447e39187f8ef2c2687f812d5356540b43dc243f17357d09a4606962a07c4063fa5407fbf9a8e62dd7018a918963406b06fa0912a383536c468efa0cc8fdb23093b0d5b61371dae36cecdb198f8bf919b6409992c68025351c1075a8e9f623a69f99189424a06b4d54703e2ead5cb311113)
(br 84
(br 151
(k 7 10 0x8822b6046944b08a9be89216d5a228d2596818089aa98223506a53968c84ad8921b0ef3f092303d30448d2596c3606d50471a4b2705b491103f171b4b1fc5b1a6a06ede4a0ddbc8c1b7321842190850c1ccd51e08a365c25214f1372d090f)
(k 8 10 0x2d80398a5818034b00f31017db0f2321093b01e76408885b472044416879d849b63b0661e032d88a480603d75c372d094b250643b1686e06465b1ae1b968786e0605b4e326d8d42d090f36c6aa6b64b1a01f1ad1f90188822d511bb61175093b632cc446d40f0c9aad80c8f880c8e03e0444c43781918482b190447d35530184711d3e464355301ed9b26d844ac4b91eb4b41bd6ad5bc1107f9771e6a1e2388f5a87032a60ac651d6c36f3e345aeda39b609ab8fd32513))
(k 8 13 0x114681b81889881a6630222264a9cc1f2d8d0905b6d89a38331bc332d3710cac4c442d32c0662964081f092d47c6928362d8943fc2a8b451957d0399aa55f5929f200c7efaa636960f9fc1f2323c963414c6c0c7308e548610cdcb4240dc956c1fa98d9a888a8094243cec2509eb173218788803025536db4dd4ad0f0de6e066222920196c231500db6479cc8f16ca809ab4f0f258d0b))))
(br 117
(br 95
(br 133
(k 6 10 0x1987bc08b52c350b42d1909c70d412521dc674a4988c2e0dc8c2a948b848f91613ca80485fbc3dc4e09ebdc2d92955132aadfb1a145)
(br 98
(k 7 11 0x8ea96c148114fbab258f8848986a5895e521b968486aa64a01f21205a12aa2cd8878f894cecab0a496620b46416a195623b137090310c5a10cac23106847caf4a8a13f500c8ec4dc3dcb1350232fdb12745)
(k 8 13 0x1206014ccc7f565552a04d8c781f092d251aa62037b3592196849d869929aa7608819884a3b05a16d89b81848092d026c5142c1d85507e7554c9407f4d551434c94c40f90fa28187b87f0f955628a4e6c85b3a22d15cc019be56c7663928910f9ba2d89a90255096c40f8883e761f2094cc221f4511611d881e237337030476222ec4bcc0fa287b84ee29fc88b62d8955bcc940ffc3e49c0f9684f8a813f9731f10929)))
(br 127
(k 8 12 0xdfaa4a1dc391e1453e5c0c19ab44e8a0d4c61ca42b53c3bcffe5cd52404d5a58578123fa860247f566ae3c81114fb561711544026addc7646819ff938ad4f6a895771d938d61ccf114ac9e468175323eac0bbb8ede73ed423c691aee451cc21e7a99d938772b0238d7708cedbf54d90764ee66afe024383bc7b544e0245ab07f15acea956256ad149c7f355306a4a2a8b61c2722cd404642595c4f0fee4b379549970b137452c4a47d4951663c8f43ab03d1)
(br 123
(k 6 9 0x1484a25d2427032ac06125e9244e8b2a7f010378f03011035312a412523c0ccc4901450b)
(br 103
(k 7 10 0x34c3fc2c94351d844042584f57a58fae88521606138221a4a86f4f2188637a799da85a2c53a7e523e82d3f114fad09e9713654dc0c2cad55895271aa982c28ca815d6a1d38354f0dfa115979846353f1953703d145)
(k 8 12 0x30b0d5870198ce80185836fede1ee00c2cad1553aafb57f8f00c27e38340d1b01858a61b2ec39a827ab04f5606055a1cf5689c110f71f103dc95fc330d87c778d8123f9203dccc230903f24f3713c5cd4943b8ac66090fe98a61f049b8185a283e2064351cc3dc6dfcd18707d41a0fc5c320d350dc1e230dc6424049409eae543313ce62e52558778cc945dfc34284a607abe87bd5e8a280707b91429478b42916aaa548c95abd1034b)))))
(br 161
(k 8 12 0x2289626468562583fdb6230f0491f50ada35696fa2a2376c11490116d6f689189ea81603fd1c0ad5a5be8d1ab0862dab6891e4722b6918984807d533b08bf85a1f4ec22a6165fcab43d39523130958ddb21896360a79676255fe344a96a587d9503fcfafe0b4723157512c6d8d096262543ea9636c68a9690c8dcd03f0f16d03c47d4c4cb678d7db8d0171a226b9b69736cfa2a31954b4903)
(k 7 12 0x5a5121818165d54c55fc299d847d3298ac38873b0c40c8a520880ad0c3c6f37110316c6da499a12071a00c448e0128fa608a98db75048d8923b124440f2c09537a9530485bb6071a2a057031149244ad0188824a5142c15098230372397314b0c413d5e232eae09fb72e4e8374f97314b4903086490f70298881811957d49ad45d1)))))))
(br 113
(br 96
(br 82
(br 210
(br 151
(k 6 9 0xe04c1c1325c95f0ac073ff098075f04e0e27920a0e6b43900e721abe19f766487b8293aa839b32cc068165ebc348165eeeb55c1082ce4131cd680d395f11)
(k 7 12 0x2e81a3e21c8be1a1fe0e2611c1c0e47c41cc40c5f11cbe260d250ea032b0032f2cf6d24266e0d026b325ebf3caf55270504a620d0342f8195fc9250341f3c4ccc0302f5f3113834e464a38273aed9d823c97273c25678e4bd7c4c2b07f8920675019ed0fcaa88e05619c9db13cf27050100ac6e069262008c40e2608e4aba1b5a0dcc4371751c5d390d5f11))
(br 202
(k 7 11 0xbead0b4911310a81ee0add404845d4ffc0456dd89f3ab3831335c4e0275dd40591d3415ba89888121104f2e160f71539002be08c04471175044be25c45d47d0f804474b8892e2b5a926793ab311d70045e5d87d0f7010ae782a0f755270500a2a1f02a255f010970b5f110d)
(br 178
(k 7 12 0x13054e437050440d690044c053875c0c0d3921115044141c0886819c10ccfdc6e264abb5a0542c374d936375d050bcaa7208868e1d7004662603c44323302a08e49281d74373d7c19c044c2ef3d7c549b19f5ebb3705270114931027ee79b92982022605b4911370575)
(k 7 11 0x4e721382937da0984e0a0093938427bb056f7ed15a039d89c142d824937683a789c9fa8aae8045d51d352204801baa48898811049c8a81195e9e2be471d6573c5d391306d8bfbcfa920604455742d8888b5687c89ba8477d270537))))
(br 74
(br 94
(k 7 10 0x2e8059305574bcc2e8badee0282c130a8fa23050f72f5bb370244e5f00a1e6068e40b2e04b29b8b85f2fd01a050fb17e9b9766587b89c19ddaf97f958d7050a82a0d02a16d232899983137c8921ea0a1c8a8184f32fd01b672abe27a7)
(k 7 12 0xbe232617c44641d4064c151285fcf2b8280c645a8a86694139d69c5f940289c03898ae0a110d014ae1115a79904c1a01412753900506f687b89808390b0ea0a3e2f86889f81a4bf9e620d251c80e15c649402261a4be165704c2fd17cafe78a83e1397c0e04cbf9e1ee2a0bf9e04aba5f2af4e320a04c16192f9002c2e797caf81cd3a0c1c39072fee0a176a75112b))
(br 66
(k 8 13 0xb53f80e005d413ca3fa0ffed4ac17824dc1781fe126fca1424a6e0d00213ca2e00801053117d57520b9295f08980d130132aaf394d15a0060a7ff6b1e6d0720dad5f04a05cf014bc0b88856172f950141a034453cc2b0e40a00868b97aff0a482f492b4ad2f86805ad1d41356ca269e005b3490b0272c136501215abed44e3c06f5f9e2617f800d78d78bfcbd9e0a068ef371d828763139975fa3)
(br 50
(br 186
(k 8 12 0x15ccce509005d44c00895cf09134d15695238999ecb11c95ad13052701a050f73aa4855256ac0500894070dad04b5b062608ec709394d04a050b02eb40c47e40216be03c9417af8087b9d5278404435a4128682262920bc5aabc1a48aa4e0a0be8f06269e2b8722e81ee310f3055f0142c2b407cfaf138f04e160147e405a507afb9869099980a135d04c260c05e4e1e60a18815240bc149c12720fc8ad0073cbfc3dc33071395a3)
(k 8 14 0x26847b5419385687b82811310285524022132a729a7e0a863ca9ca686202cfc04221549e10266ee504cfd3c0517ce4150b19e26058f00a150b730c60c09817b4050e426050f3059bcad1803d489425198ea035e2623cae088542ed4e604616541508c181e60f7031371175af4906701130a8149c0980826221a4235a2a08e26026596aae2a3a88d7a68be02c782c138582abee620ad41509aec180888c540c672b4600b4188a49885404526649b08988284783134f2b))
(k 0 0 0x0)))))
(br 101
(br 82
(k 8 12 0x53b1e34cb468442f08d385e11c707e89803c24b70a258d0a8591a4b91b1e0d494544e0c151bc071284a2227aa0444dd40b6ba22156f0902b1a4e7202f9d2aaf822589b93c192b750544f598fb6259373513035b10fed54641ac1b6402a1b5f7bb35085969e762098550aaaa24e0a098144d5aafa962586c4454472584b51350973a23aaaf928225d1549c04d0a15a504c2a1b3f5135050d)
(br 145
(k 7 11 0x69282045c268c4e7201a4abe01a6af2d5007244a0ae14020ece07c53c65418a365c706c0888981a0235a56ba926569b9a89a782f461a86a322a93c83d91b435ed19c3e0f323b1172705)
(k 7 13 0xa138832d84b79c91a518e5227d3b2446f093e8a83b086c49c142546a0d5f63ec414075b1058f7d01132301d91d8828351cd51a86bda259985881bb31e508ca669e044cc554f1563c3d45c0ce5c54171b76475598f2b106a3150a2190bae8e513cfc1f9d6c4dc1407a8bc1be8363cd44c948d09e2c45e54149c40aa84f2a5682205654f132f)))
(br 86
(br 151
(br 147
(k 6 11 0x1680e2615eb81563c4dae4a17d9747e5a16d743b0973a5a7e92be06d240c2d2a83f1b4b0fd7a1f8d9193806cfdfc9c920b8922399d735)
(k 7 11 0x1187a85b137fd7248926f06850963503fd6d2435c8c0e3407235fc8d2307f8d3325130132424ea888de12064240e260d7090f56f0224b6f1b0ba2235caea435cbccac5d3f232d24819c8ce05c6b8b73cac41ab8c92af9aa169f817d70fcb494c707a97c269feaa4a58192517c1fa58d8ce920b8dcba4afa094991bd503f97255d5b110d))
(br 161
(br 127
(k 7 10 0x2643d437cf1663c8cfc40dd648c193548c7ec070446e324f996f04afa23d3f5ae6a8ddf48c08c99ae2747ecb48dd49e7e12835089887e37256fb076fa124cc130a19ed0fc751f9f988d0287b938dc8c5c01c9cef0336c0711d5a900aaa02ed844c433250942fe9be8151a59232b)
(k 7 10 0x2049a35c0cc41705cfc346a888224b0304d0d52df444340d5f4ee4524db0886f230560e4b31030092d0bebba9c84e0fc8c065bd78d08c2e4f1587e2b1945c7c23c5cfc0635490ac259f8fc83fd89ae5807bcf83676fe0e4dcc43549172705))
(k 8 13 0xc9fc3f5d0ddf4944c0987e195f0b52c943411a4b6449992844632c9c5d491b3f0364e4ca48b82881d726881d726819d75b8d006960d82e160cad81b6506f0b41f79b81a49885aa90648c159d60c15ad9c837158c95a9eca4a35e0c3f0b7a6326bb3803cc8dfbc0d94c44c4f24c46170592c9e07e4fc2e3e2f80caf5c019887c158fd43d41f91f18ed8353ab39756c1d45cfcc5636920a1682e19aea482f958d5256c35548c407f93d9c324a2604f5c5a158cebe3549050d11)))
(br 81
(br 151
(br 133
(k 7 9 0xd51a8010ff03845fc333381e6677d05b1f9cbb388a4867110cefa19df43fc048c4b3546a22162926a0a366b8ce260892ccc0f0965a07f958fa0f96f19d512e95a31bd3c8b37ebaf839ac43d446e3b6c40f3831b962730f173525)
(k 8 11 0x12417f645bae6bb3c64b1cccb706921e0389423022b633999291e0701cf2b51e073f8015f10c9185b53032b72e558192d698f0392c1898be0382d7d230b65afe03e5f40e4a6a6ca2c5a030e7b211c5af9da23162fe731735d700b8f8d71f970fd294530798bc1d687d5d07f80f31103cdf42d2941f621fe6ab6478ad5303264ba6b81e7622e6a36920a0b4240e4d00d2e214906c1d87a83702398dc73592d0901c4c49044954b1b036f39))
(br 156
(k 8 11 0x2f5fb66e1aa7853339b85a9eb614c378e0dae8afcb769b667177d3f30762d97033b664a9f68a35fb06ceca301fa6b63da2e3e19d940bc19fc518b4dc0719c17d38f8309f5ad51a4d595f49419509db4a124fcc16ba9b84a1ac1a7be8282f11e38ea34ccf1e1ead527be8763a88bf808981fe132b692568466a26220921f1a57d284443e248d82809ec8730fdf350eda11b0cb78af4903de3c659aa7897ad1ccd4b4fc58f684c4b3317250d)
(k 7 12 0x3d655341aa4187f87a49dc886a471c8664a1a0947cbb459aeaf2787f8834f3507c7e6cb03490517c8e089472a473900e6a8f1fd1c47731465fa1d6c56654170cebe7817350d5cca39512a76c58b8e676c58ceb87e8812781cea2e22c5a8e16c791e1735198301763a48959c22c649faa0905c17c083d6acd4ea22056513)))
(br 151
(br 66
(br 103
(k 6 8 0x4b0960b5a028330d028886696be23c360a060ab7d07d886fa94dc3cb4340b82ff8be524c1e17dfb106e0fdf2d0535)
(br 82
(k 7 9 0x2e822090fa98d1c8723304446060c9661e1bbb4474a120286e013b41694d44c0ba4a322b0466f4abe1049436110de94d4341304a334e23496062584446be094239e07ea6341ccdc9434d411e784a1f8d104ba176f6cc1fb2339090f6f)
(k 7 10 0x9c79340f58d187d06d1b98350d1b066be28c3dbe28c3c5cd423c248f330f1c85f330d6f08c8147999028f0905c323e8343cd44c94259989e67c7896236f5f01dc687b791e1d844e4334780898489d00b8d0f816f0190de94d90f1373a3357f)))
(br 103
(k 6 9 0x2589a0d724cc23c6a6f06fa5b9106cbe679380b5f52cfcc1723d746eb46bac45c198f05693cec43cc5c6c195b3505)
(br 82
(k 7 11 0x352581203c4cd497060782226208962084552121ede13c444187993c24966e3991e0e73f5ea43737c2015f4051b06f1e418e75c07f8786a82de4a0786f4a46320073583130b61b270551)
(k 7 12 0x662717b8e7d6f6b89102e193f3090f06f1a061bbe81f271f98287a809d71386a0d5cc9c146c0cc3c0219039a86b1e03c7f4017d6f06a07fb78c8662fae4a0abb241c5c780245c3f642d9ca0e2f5c3e9192c1313ce608dccdc0586e041e62e1e12de3780d81ec4149c02cbf5ce8c05d7357f))))
(br 147
(k 8 12 0x52ad8ed0a169f98751ad8abd461b6fa5ba52d37037db2517a0d3c41c581b3e8ebb7626a2da7876edbe8dba50d59d6cdc096fa6e0dae8fbb74a09ea34b7d0d8b87d0da79a9f983f2307f83227cb7e976c0dd09d407f8fec4d45c7d240d88ec419c7c8c5e25ae41e6362e2a92b72131da3623b1a513c0dd19fdcc03f5fc0fd24bef680f37d2307f43f0fd658dd89a80f9183e2037d1746cfc852e85d3f31f8dc1f1ed7da52d27)
(k 7 12 0x325d2f00f7f0fd74cc169bd1e07a8fef1e479b9ac19aacafa022ca920c808bf9f4d43c4f1fae92835651c8225f852f5b0b41149214bc11118bd3cc32918bf1c238bcad11d34838f234fb3b41dc791ed892ce13c758f37257d1f44a8536cec35117f0113)))))))
(br 117
(br 96
(br 130
(br 153
(k 7 11 0x40889081dbfa988121111cc0337164ef822adf481119307d4be7f230113029c280c3c03230101e1603dd7e8c3f4981a1e5a2a86f8a05f38a5f37590594803230167f264e965741b967df3fa06e48e69d3f70762db30b1666e5d590f811139)
(br 147
(br 97
(k 5 7 0x950072b5e17c0c5f19550c5035f43800e08bcadd9020060556be22b14e43fb7f73)
(br 83
(k 7 11 0xba76661107f0733088663e8a08c569fa15e080f52315e9808778887342b60f83e1fe0fd83e34e664a3f8e74653c08389e33011903703c3ebde6222204a74f310f8c86215d3b14408a51e57de022a54e12e7e3df365662918641e2afbc3f1db5d3303)
(br 69
(k 7 11 0x34c0798882e3e8a012e45205a48d89385530c8d3332042787b8a47d46c5c87987d144f531326993e4dd6c331b928cd09725327419ce8da88220889e2d4f942b24656c533b5d23c19958669c538dc67141f19a28a614cf8cadb335d03)
(k 7 13 0x32074f85208c0a987f294097e83e2698d82159398c9ff82d90c09fc4c1fd90376d214e32b2fe9e039d19885b48841fb91b6661f8f017460087c660ff79ffa489fab1ff94807c988c8338a07c642227cac1e03de0467d760416dc83ff338f0174601e1e66e5d3ff0162d3ff1949037973108c04a71981b303))))
(br 127
(k 7 11 0x2f8cad807f4c57c64a64a344cc221fca472d1a14506409f657a666538caf8cf530c87f2ed7ddc6d95a2b993808d1ab2544f806af447d4290ab0f70f513ab8017381390b45281210575b14ebb28dcce5a262322aca5a26605f268d787f69c6427dd4b6c3c27d8969cefa92b0b23fac523015f03)
(br 133
(k 7 11 0x707e026280f929b9c0ab41887c657da44417c656c0e01002be22720e4434203c46021fc02310c4030a1fe33195f2500f8442d24420942c4282661c9390a0f8b9741193004ad7c4f13c5205a49a6be213314c490b11a145)
(k 7 11 0x7f484cc94761da98149a473423481fd0ff395f25190206143fc7ebe92176e1c10caf9c808a71b946462087b485203fd7c521e230103e26e2cc5949a7164dcac1e17da42b1ba491888370b108e40f8e29480feabeb5029212e7381ef628934e72be2e5023e24082d723e16a4881736294e5b6614ee7466782d8aa7815f691903)))))
(br 82
(br 97
(k 6 9 0x19e558abcfbb8f040aaf3eed7c0380aab77bb5780a2f90057f5a7bb578c9ccb840bc94e060a5d8071fdab3995)
(br 83
(br 50
(k 8 11 0x3f034640b148340981892133f0134401805269c663c4050083e1125ccc0292048044c190086e481f9990fc8ca75d09fa66608087e488c69c7c43cec0feab3331f906201af598cd38d33ccd8129b01575bdc5da71460a29062092ff0b2f5a509406068f8040129c0e7c1881826029fa06a6c310697abc95816010a4022602ecc0f90497fe68221a7e6e4b8241265c0c04094f207a73125c3427e8934e6206091939)
(k 7 12 0x1faae86790d99b8322ff17c80d25ce4642101c6576bc7740b341c8c86ce80200e7862720030a321b674e57a7410d780f090a4723f33a3e20fcb3c720db33f28c01c297fb3c1243fa0602720d9504f7372117c94e04e9cec19399d8b02b00257920045756261c868fece8031080113ab1fdafd1))
(k 7 14 0x1ad201ad29fa92399703ea2285a484c0d693308a8f0cc533f3974900ba749149884c57d384f53057de021f0a32ba70788b56dd9b856371131492bc9d12e31c9bb0f09756b3eecb21f66f9a084e42b9c8b92bd7d5e88987b82600a49a40521084e434add34106ecdc039a1766061c872210d2ac4c5d07807bacf24e4211337a500226691080b11393f09)))
(br 98
(k 7 9 0x314c5ab0f718b56be26314b2425217d640a61ee3fb4203954902622451a48a39ad0fe264a9c84824caccb94952b034d0fec0597d947f5760ac3dc0faa4d6976beb22f805a49fdd695a5f1fd9d4f)
(br 74
(br 94
(k 7 12 0x5d24c09cbd5cb76ba5e60732ee5591740509f280c9c848011980233270f7050252a265eb766e1980604c0c04228149cccbcc034a84a03228165cdcac1397eecb5003365d0a426004660a1c8487b97add9b8b80b2f86574370dc725604cac043206040cbd9aecbb5987b8284c049c02808f28a0325cec2e87b80b49ad256d54c5f2733a7)
(k 7 10 0x2707d8bf45f9d09c65b91fd1263308944fc149c8290313808ccac5d008a6674e016660308b4932720254c114502413026ef567e0211902292b0365372f904f0213803310487b9487901806049d291940981138a4035615ac80365b95f2ff))
(br 66
(br 178
(k 7 12 0x250524a4504aba1fd0e214fb370dcba2e0a1fc018f130021ba285a4816536a66298720dccc15e42909892133345a11039a007bc37330dc226292328e44c1c82c448a9a0c69cba4507bad4a40c291885239190ca8a0333003de093de02620080551924dc0cce5c06e066601cd0668a1a008987c852310085231098cc286999a280422814cc50d39420a393179175f)
(br 186
(k 7 12 0xe1d8364da9828370545294f20f5f0a601694dc248a54c3f86d4cc42898dc128987f43c2401f2c10f545370c13b0e442132492f087d0ef8760389476ba1c8952f808984f280b0502c2485da99881059c8492e06f5f6a17fcd8523b5dbb5fa3)
(k 7 12 0x9e0900c32be0e41f14966f68291242ccc45031722601a4d9a6c4fd018060519a13702484c048c124525fef3edaaccdc0f978440c3839097f01f76a0c40c122499d9858336cc29afb58f0721d808cc32199bd9cb81e0f825669b166674e47da6d67ca6e5dbb5fa3)))
(br 50
(br 186
(br 97
(k 6 8 0x623b81733161ca362956aa0623b395bd1b9af8638bd4e5cc04d15942fbc9d2a6c105af95)
(br 83
(k 7 11 0x48040d8f024020f91402190d003020089d79493a1c8065481732d43f01af492041c804a4128ecc41217a80c0aae68a11daa81a730ee76053c1bd782925f3ebed4068e65dcc3995a3)
(k 7 13 0x21d5f4eaa708421f53fc54a90e189020ad29e02d3408bbe2f5370b491493c29c6f9f2a07f7ced1fb8796e1d81e6a6934e2dd24dc2e8c8f27d0da8c54a87b82269134268a24866349f9a1c27020a1e6190459549148d24aa4d185d68421489a1f12a781b02d22040406c0908981366c088195a33909)))
(br 178
(k 7 12 0x58621894af826127246e62290e4169a0640852aab54a93e84095c1771312a268a05270495f39137de0a2f89818081c839757c052be0b2f5399b801130e40ee531a70321c735f271901032e4d4f2f39b3f006ba0176a5f4f9b13c6405a780bb519095754d421e406be9527a7051e7cbaf8a324cb96e9a164093d46e6953733)
(k 8 12 0x12a2b5026605a6e291e1c8a57d2a1153492176a6e0ecee025d0037727809b8be4f2d413c233ca0a57c4d14858baaa002bf022fa541cafa54330bb54920439950721207ada85a6f084a97ed524050057c95392705395394d18ab50f717d6aee535e098ffc008ccfeabf024d4f3f04f0e0b0dc5fa1b976bd7c0671d2ebe1b8a71b99e68bf42ed4078dc2c375f7305fab304c27198282733e92f53795a3)))
(k 0 0 0x0)))))))
(br 101
(br 97
(k 7 11 0xb1370a3bb950393b0260e0aa60761fb24233eed461e51c43b29e2aa008760e4260e0aa621b1171d23c86c852794aeea60aaa748f20f9425d0bc2a982e1ca98d82d8a883568a8c1b2d5503516c2c686a2d2df45dc2d05b2e47d11762e7288e1f52fdd13505b119)
(br 124
(k 8 12 0x2561fb173b233c3b0bd95aa7ac4dc1a8987fb9408a7d504969c8125210226ca2dee5021618949991a24de5aa35130159033550bb37a11766e669f4a03f54b4e90d9aa88b203b310bd91e5653c53c09b25b862d3769e29550042513e84c6b4079330f8c73eed3c14a7883b129880f3169bb555f02c25290169e2a94c6859e7077721dc08a554e42409b283b4f3a6e42c13293517)
(br 127
(k 8 11 0x1ab8a09402be18804a7ab3a35716c4128a603aaaa1dc566635a305666003273a955f0dc3793352c52a01c19257734445bcc1e404333b27aa5a008ca01ad2f8017729802e481c2ea60ec0465d37933cf019115b01ca6528ec0e1649dd31779330507611d502e0a3b330193810679e05f3ccfb533c2508b79ea80512b799aa9817931495a350d74d94172ec2b5933cf790c456ac8d5945dbc95f3c1a97c7c4afa2378de6619d693abe6994c9d933505194f)
(k 8 12 0x34c0a674a498042fb1580a0f911e4432666b20b46aaab11913c25c72c49334859624203e5a60af233c154ccc07d56140b33c84ec8534c3e21e4a0ec7ce4245c08864e40b5454c330a0f8827dca9c2827a9c287c4a42045cec0fdc83e5a27754a407c3e4e0444e4248107e4330a408408b87909d8409d849c9881099ca86b62032b63b14e143d40f0c8f96821595a8576242ce948321f105d515329c0e5119854f0ec0f8d88551530640fa15454ed684015f81056f))))
(br 91
(br 176
(br 60
(k 7 12 0x1174e04c4a12d529c0f4794350050db1014069fa332e13442c83f785ccac0ff47c14531fcbe022609754343529c0c34d4ea9883edf528d54f10d54f193068f8d38496853819527291ea8085f3f8f8ad84a1a1280c5f0b89fa2020a0084a66124811f1a703316f)
(br 68
(k 7 10 0x60041226fe0485c18ea959c809132f9a594138245c13e3834ac9b6ab84a7af5928e2c18af8243fb272d2104c2d07c372fda3c7350ae6a8fc8470a0242a356c250d0720207f9281fe0f888f140cc450ad8298fda9ccc940203fcc58aef03056f)
(k 8 15 0x1bdfcbb5f592bcbe2bb2d00606eab78122e22c050c40f445b1eb360b5a78b689aade22c84d40142703a78b378d409c146207a337da3f52fd002260b83e6f05fa424fa20a0420a25d10d5103103990d4e509170664a013940daade476215827897cb85bdfe4171582f929884a1a1da664a010182b78785f278be4ac2fd795e3297ead68e2c5f59062270274fb1f109212d05f2f94f116c0b3497cdab7d384e2c8b403049642b69805a1995baf211a8310335417caff8ed5305a15b6fd155)))
(br 156
(br 133
(k 7 11 0xa10084c10a981753a50c9a1531f02c6c140847c684509fb4c16364a1b61f217771de2e66094cc6c17a9189e1beca2c5c173502f53f232089f23f117331f3440fc3e4c1172ff1bf45541fb24de1f207cef822ee63f934699b8bb453e8514010051c0f8a6684660581752ba8a0d515943489a1692395311)
(k 7 12 0x277721530a63e22f9d740c1285c1f23cbfa284f2e81ad8fe17324f2d517c0e14044c0f8d81733016084fd08d8fe0b83e514cde41fe85793bf8f885f653f87c9980f90ba28f9089e0250b06f0afedf6a6627b344f6fa110a1621349a83651c7c5fc424ea6298463e22cff34236f0cc3e8a14d3c0f506d3dbc4f275d0305))
(br 161
(br 66
(k 8 14 0x7e2728b8f23b8f03c46de1e47d413ab0583280a450f79b7311a4789cde98131922e0b36f2be025792995c787f7304aaa9d0b6fb53303711198b8398bda82337260fe3e2a61e0dc3e940dee6ab13d31dd4c8c240f1024f6697d8de9427dc7a9dde560603e9c8d2140626de608e65f64e8065f7be04f466caf54ab23d165281e93df1e45e74bb4f007a7eb05be4dcd7ca36c81ae60181e42c9ef8056f179d0b35)
(br 186
(k 7 11 0x6af21ab993a731aa58252aaf813128484e3504e0d58be357906f7f0913807fda825bccabe45a44d5cddc1bdfd4cf21bdfcbee69e274bd437929f86f17eaf88d274942b056fb5332144a121041e10614ddcc050fdca4b3a66834cd9d1df9a0d731224a814f2fd350b)
(k 7 12 0x173a730030b3b91b784f3baf80d3f0905f7de074a01959a2156ac138050f1187bbfb982dbc0b3982fb9bb812d50b6fe11fb0d12fdb104a48c29ab9916b503f3366891d883f1a9ca124611cc87e4231bc254a37a947e66dcddc458d5cd2c2d1bd763503ea0bd9d12fd4f37)))
(br 66
(k 8 14 0x6c7d40194cde12727f00662092105daa7393e840acdf42d5732fb1fc1621006561080dbf9c1f887ec25cc8ca36c8031f53f82c02514a72643624f0fe390fa8ffb28e6c90b9cd9727f188469308a530847c64f7c2307c3c7ec02dbe9c5c2676b4018730917012720b1cdfe8c790195a3806025cce40781236aa9d0b6fb5006de22c0d9427e80cc4857c0487c06be068deaa9d0b04daf8d8a764c178b2135)
(br 186
(k 7 10 0x19434142f2ca3613e8427b49aa98285f4f1421aa65083e2c13f0cc147d1413cd442a6621b8fc1ee34a788b561c86c8ae60d9142c991b826393f07f3742428dca7609f92a981f203e48cdc3e772109)
(br 196
(k 7 11 0x180491b9d28b411e28076a2987709188fc8a65f60191b9b786f230236fb56ca2c0cd92103e453528485a6f1f9067a60307c80d1887b92c3577532fb0134a01b791b9a789a222c84d45f048f2450195a2c5377834093ca29a80f92987b8a6ee2980c8a00c8c242dbdccd11cdbc73354f2fd)
(k 7 11 0x17988d261f99d00cac1fa7862ee01958299f8486d280945354961cbb83f930b530ac0dbc1097cb12787be88420b14f544f023c52104612176268aa862d508c25cc3ddbc21016aa50b54d518aa61247ce07e57c77a1077939b0348c2453d5736fe11fb)))))))
(br 81
(br 156
(br 133
(k 6 9 0x7209ae4a10ffe9af9280739110661f2107c492360a04c4e139f91877d497ec4436ba0f885c4d099b8165c8798be9fde27ccd084a2542d2406f4a1e6a179130b40f327213345)
(k 8 13 0x9a1d9380f3b1b04fa2676e23c7f4717d2e0704e5f7d3fa39143f43e9d8668b9e023a406459a888279bbe8cf37279999a4f350cc9d15946a89c04e44c1914e845d3b13ccc2043e68446116e45c7c3309e2e27b79626b439a14c0c010d94f1c0b8f89936dde6f2ed113c3f11f17334502cd14f5d490217f0dd4a09e7ef3428a662627829caf69d25f06ce45da38e36ccc171f452705))
(br 127
(k 7 12 0x32f84617c1ccc7ec7912e1a89d15cc117904d8f9472f818799b89e5893cd445270ec8a0ac7f4f05d333171e417d32f829bf828a68a14cec26a29951fa75625de57ccc3e94cec931588ea8374728c9ebe06b21a3aa2213828d14f5f19)
(k 7 11 0x4f0b3b0069e220581fe4a3547d4471cc407faf84d5f110d1cc330b4500c87f86a6b5406273909ebe2fa05bc05c93594f5fcd00c4f0e62e19350ac0ff1903ef0b103fd3ccc7d71c0b9a9a25793c5ccd1524d11b8be2543dce45c07baf8b16539192705)))
(br 127
(k 6 11 0x8f3f89df514050afd95e1e6f28afe660a11e662723cd51422c3d55fce479a81b283213839c8fe8f2049e8f036a8199373d3d1ebe07ffde5fb49458bf1e6a2157c0a559fcfaee452701)
(k 8 13 0xb8f8ca66026a7ec781b28e424bb80c056c3300d344fd214232b606c071e660c88c33066e45c7c0f86cd40600c7e840f0071e7e2508ca0d80e3dbe403973f036038f6f0047f1b1733cd0366a01cb81b336506c0bd087fa173345018f877b2914cc0524018088a031f2549bb11686a4f39a56e46cb55d8cf21b1084be62f86c3dd5410bfb98370306f1c3717d8ff43f1174595332705))))))
(br 119
(br 156
(br 130
(k 7 11 0x2fa1c4e0a3e1944e260e1324e0a05f234d030db1fb23d52142e190648c9c4c0466ce8336250b99424d10c9f2401cc86542aa2ea8402bf84e8633b60ef4cb2c08a49b4221ae88ad80380f3229277703c41950aa850948ced9425d115b0d)
(br 170
(k 7 12 0x2d8b62dd08ca079a0082208bf85911655b490b652a10a57c345b0115d5bad16d7cb77500e2a069a0af6200f36ef9455034b603436af7245a68b7bb4594d792a2dca445578b06eeec4fc432543f42291b3462f6a1ddd18217f16e5783cdd927)
(k 8 11 0x8bfad81b2da4b2822918f86c9c5c8a44429a10d04542230b72f35311974b7411b4d13427142869bbe50810aabf9386d7f21a68655b04435266401a68069200c8dbe0292447324f626aa843abfa68b77f27d9d100e1a0f802070f86af81dee41f29250da101b155ba6ba87e01e641f3fbb10c952ddcccf2badd0eee8c0c87e46023b838870fc3d4147c651bb101c1a0292c42b77f01c3f9a1bd92717)))
(br 151
(br 153
(br 130
(k 8 13 0x1b5b00b6d02d0c8c0c7f1cc9c3f82d54e6520fdc1646016aa460d87ee0b237329084be207fb24461ee4b08c21b30b2de1083292507fb58302dcc8cdc1f88fdc8c0d6b81a524a1b1703e1d91bf8fe1b91d1885298d803755cc7ec8ca41fc7ee74aa4aa0821059cc7ec8c21b32d590770e1d80cfdc732f48f3fa10f02279521cb4fec87c904eaa09cfdccfdc3dc2ccb61c1dc08a5fc09c08b4537ab2138a423e98ec221ead71ae223bb30b430f)
(br 82
(k 7 10 0xb119064032399032861e0784a33be037260d8aab34eef87ac82cd595dae3636c3e2b625d5c4dae4a334e109cc0786f083f2209d64c1749dd48db40d81623263a9180d0f702206afdddacc2c3d0cfcd7085c26e02c425529e766d641faae8fc59059b83f55d02cfc3d0c2319a5)
(k 8 12 0xdc98d735e8c94642303726236d219f84606948fe4e21823b1474dd104347a36b8461b00bb117746868e9a2188746d9d7750a62211894644c3f76083fda137840ff686c4bb212ebef802d2a869bc20dec9f8df1fb8dc940fa387ef76861fb91d1878b80de8c7e1e139340c8c0374d03a31f91a38190f90a752115b1b22e0868d643dfc2ca996c079a09b5e7e01e03316ed1d3785ae05fe0fb475905c1e05a5c4d4737bba343a5)))
(br 97
(br 96
(k 7 9 0xae2f7609b67562bddc58b4070162c2d8280c82d395e114aeef3c1cb65c0560f9e5a2f53cc051565f20f9f17ae0453f0f707f808972f4971cfb76c3dc0414cf12a553989958ed0519076f)
(br 86
(k 7 11 0x6a8ff6c0d0bec1d2cacdb05f65693076f04b2bd700705db35d2c05736f1b2440e0ef3c2b914680f71b05db01c071b4b7f02deddc959bc1f8af6ec5249758967ae572552c1915aa968346f6c4bd2d0965b2a15eb80a770cb78083e3b9123)
(k 7 11 0x21d120c7f5506e5407736f0842b88dbdcc125be0c5291ca8dee65fa6e0080e790154c6c0297e8052fd236780eaa6ba5bf92ab14901c9125948deaee62e36492364a5ce440e0291a05772482da5239702c467f07f74e5a2b81dcdbc73047167329d719)))
(br 132
(k 7 10 0x14676c5d06ef256191103e2b35c676c21c58b406f4010b41e1c14cef6cb60b916432bd7910030cab83f103231f0043e07f81ed803e4ac5a02471a548324f903ea4463e1fc7f57471b11022571b14c2bd38c81fe112b43074d)
(br 167
(k 6 11 0xf0ced99a166e40f2ecbd48894a52cb92e9221eb808433696432461648c04d11681ba759db04755a90b76c471a15c3f531b11053ab470adb408de853ab4743056861b57074d)
(br 160
(k 7 11 0x2514c440207006f7d64bd19db0115db61dbb6324a1a10f924a23910f16423064199bdbb136d24378ac1e1cdb6bc8bb819550381f8ee5f6da561fc942474cad24676c5d6686c0cd39761c66c38377b3e2380f32b790490f3a7197f115b)
(k 7 13 0x99341c0584c942b8983869af2210c1c1b0c94f2419550676c10cf9522fde99ae1e6197f115b05a296b87f8112d2e822feb606d2ed488ad81d3425cbab6222e825acb5c3cbb0a15c3cc64940e06403cbaf5dc3fc0434529494a5a6d96d241f95281c4b82c5fa4f3430ffd7915f))))))
(br 161
(br 86
(br 178
(k 7 12 0x44265e8287b92cbd24435dc3041cbe4525d2c4c8d36d2ddc05f6c146d8bbb813971cf5d2cfc2581a45071303dc2d5525dcc0f7b106c324b2a53e0fae0a195cc2d55588599cc3f72cb139a799939faeef364e1364f83e4bec3dc322207fac10f1310fc8c4c2fb2466ddf54cd00e4e0a19faeca09223520891a6898b609e6c07893e09041c0f14d3103)
(br 186
(k 6 11 0x124bd7712c0d773f08a0e4b08c2798798d92c0e4f93732320a4d84b279ebaecfc39cd906734f32c73c97b23990673cf2d4e64617faab7bb9380dc10884a3223090ff022703f47fd9d775)
(k 8 12 0x17cabd3a323b9d48cb44ec99629d19df09a3bd8919f88118984846192713a63ab33a21dc06460264c05355dc8c399549c1189ea8c8fd8230c9384612268bcc2756337a2371903996f136063b89a3e1b19c365a820d8967711d504eee3f20480ff9b136ee75db1f12c77db048d83fe1b259dcea2326189240c4dd3f48a65272683ba7e80c3d49a2f51d40527268fdeb8269bca8ee759709a0bd47f49e543a83cc3f47537974fd007e8fdca93a2807ac89664e4d1fbd72d00c268187b90ebd776f233f)))
(br 96
(br 167
(k 6 13 0xe63b5c18d684ff28c862564dcc83822b70208b6cb692ca1dfda937a0385f650398823bd03df6c0e0a1181c32124e2384407311a21e1f92a6f4a23094d)
(k 8 12 0x1cae620a72d9d4c8c8de7924465dc3413cf8517ae36c221ee5e8221aef82034b5e4fc0f72f4caee07883fc6419c73459b13070aa25f6f3ddc1b06c5c55de91815cbbc94f6c3dc528736f4b95cd8391626dcdbc2acb968c829380d13b78b3821d8524d06aca986413b781f82134446591d35640ea6528c89848972d04ea60dd1c65342689d4c8e40859458b895bb459ccae8d944c256ccb42b18356a72f98bd775))
(br 81
(k 8 14 0x6683acb968759729355240620aca2e4e0af8493078ad64093a8624e2f82e60380f10881c4f544d1d8234d03898490e1183b23134d13baa982bd500717270502e2b0ac8c4dd5e40ff0c75412868484708894240d1c1ef07c9888c3c423aa2634418a79b99949c14118944dd4642709c2449138929a26118ac6e146560e078ac469b4d590b1a78b6885a07c9581f20ff6f73193103)
(k 8 13 0x648923aa032357a4eee5e834121cf5c9c069622dfc5a732387f17d77517aee03e9c0d6f077732fb11891779b2bd500d0f7329849d404a681ac81a025e4bbb9ac66c9c24de8c40c912580d4b0f10c427b6068888f540461eb1722ea13835563945d4a461232668b403856b20fc5736efaa1d834242716baa9829d6cee56b22720c17b108e2f462d7579155062aa74b41220c5a26ea169548d1fc5a0a09b1271987))))
(br 171
(br 101
(k 7 12 0x4cad9ab6069060aa1ee56dab616e64762de684be6ad89c08473fad948b69b42334264b91c356f54195fc5a255b16d35d4d50f854a68f84a430dc320583dd0cb4343c1b10c370fa3a685207864b434a5cd5b09)
(br 96
(br 133
(k 6 8 0x975b07cee0703c975d5b5f04c13492685b9716dbca495137c2409fdb98ee538fd6e2f5e84230b80ea6192d814b78b56432135ae296f0233fb3f2d0b0f09)
(br 109
(k 7 12 0x5b8329b832032ba966ad837aead94a7e215de161e0533fa50cba840e8cc818c10ce4803ef3f70b22db31de2e1ea161e7e645946b23a94a2d0b95095a52cf08b252ba9683fe9d2d7a38035900c2dbcdc3274c0ba7c85878f94a5b08b0f73f03cd09)
(k 7 11 0x14e563f8bd77f0a5ae07faeb61185a8bd712b464f969b807a9816689de84866848980ba0f5b09ef6f13eba450061f2b61f99179a122702052baa87bcba1ee27e89ada48024b703660243d43e0182605cdbc0f70243d40901cb6092f9818bd765)))
(br 86
(k 7 11 0x3548a37ae9687933cba482bd705aea920ade42b19137f0cd290fcb44c1f2d9de3f327c2d3f3ad5e96c4dfc245b16c4c0243d47c2606e4cde3f8be4e656b7ae00cee3617c0dd080c5fb5d0f72b5b496519a1202f31b99118dd9a1206024b4920ff546c2bcd5b4d1aa4a1284897057aefeba0da5c3e26c5f656ffaa1481b2bd725d268412b60a42bd7a1770d)
(k 7 9 0x25ef40ac66b5fd6cd50f8265b7f05b190183e168e9acd0907f4b8cad81fe4badaf81e23a5ddc8a238ef2eb7421fc164bac88e97195bd50328e29e68370f0dc6494299f8a6190f23090d))))
(br 176
(br 96
(br 153
(k 5 7 0x1342777c34b4296b83ac183eee8c5ca3147dae5830b3462eb7cc92f52d37a5)
(k 8 13 0x4c9432e785aaab607c0fe85928ae0e6235ca92d1495c943406838aa488376d6d757c005555b99d170b5c0ef4fcd98c08284931069290214ed818bb4160452aab6df420fc803df14e6fee0e7ae261fcf2a95c141c8b0af970501554b4db2a85d969aee79e55056f5b270138955c4c1c32946d725ca644d705db5b75099158389a0293aa8e5a5265cade46709174609eed665a1694eded1af573103))
(br 91
(k 8 11 0x25912a43e5d07e8436c3fb21faa1a01f21a4a36ddc6f0ff3c938db673c8ee4b42027b62b87c81f1771ba703c4db252bd5072d3878ab92c0cc425e4524d5310639613c689749354c644bf43543494278d3547f2791555b3645a11d89aa1f0d89406ec8b67563be5881bd5019ae1bb568c962c1b81837aa07c43494b69c31129ae7507c43c7c5c0352e06ce96d481f032313e370331a509)
(k 6 9 0xc4de3695468ea9d468a384d8a680d0fa94268c014c764aa00b2efe3b814c6c49c5b14eaa06c194f3baa752ed620daa9380fcea689c11d6dbcc1f690d092d)))
(k 7 14 0x70ec073100531071307c4a4eadcaa62520386c629a0ecc43b08377310f86c524a098387be6d09d41f0ee0a6202bc9225b9360a6276188863105072719bb2a307dd4250967c76e98961414908f807ca1c080b314d0de8c43273b0f09))))))
(br 109
(br 123
(br 91
(k 6 9 0x561cfea6025fc640480858e91f0fea61202347157f017510b0e0124ad83e2389d6d2d2312e2a08848bec76280e680b5b4903)
(k 8 12 0x453340d940cad82367088999a23030101206488242c0b0dc0d9a2540d24952d03fd2efe1d5e416118c832068e020932e067f001cbafe6813db04bf8082cd4c2401757f003db0149294079a16b22a0562a061189222ca66812046660917158121187b9ae967e1fa260c83f13f2333446560602da23809857f16c1f9a5b88509230a5155bcd0b0138a4a91c912d1bc8e0a96e291859a739cdb8f9a02326298450b9e260243f433cf157f0187))
(k 7 11 0x10ca21e2881b9888944a40edc01a18f30e0f0fe86ca048da961b406224382b0fd6d4b97024be0aafabe09056061f8487eb6a3802566ac5587b806b287ceca02260250c22450d236afbe8d50f21cd23cafbea38a807528a8a5510a8866d11450da220497c096d4701130d))
(k 7 14 0x255c3c9881e1e0c112f51e125220c175500903c093eec098b433320c17551481704dd807b9f84c5a18894594bd00d0c1285c3db85082a88242b54dbc176503ef253971dc24442599b54b61aa96fa2a299e444a509871144219bc81f03998df42aa285e48cad02e0ea61b86e2e8b16bc8882e12861a08fa60b090b6caa22d81a96ad898115b1062e2d09cd878d)))))))
(br 100
(br 111
(br 82
(br 126
(br 147
(k 7 10 0xa81e4bc681ea02ddd1a9f2064e67c1c9c0cc69e40643e347c270323e720f0e081876d2bb381b1f9150fa3f215d9c948426482ce0821e732363f2538c83817d95b681043cd7dc6c3f6727790d)
(br 132
(k 5 8 0x21c03cc4e36255ec7c2301394d03e4679006460d836f6f20d80b2f90e43cc0cc1012b153d)
(br 167
(k 7 9 0x2dc15838770103c68a939522a5ec7c0e0583cc6c1507e61ef607a64995f31b090466d0257c5635341b07a89c54878f80eee0f982568a03e9c0e4fcc361ef604f91b2b43e504be4c11529a1b410f32b153d)
(k 8 10 0x8d1f04db30b3b0551a023fe0ed351a00436162a1f6076208f87df18763d8fd99083b108560e0be025622bd8ac882a6726c47923cb6868ab67268010b1503b3387df18760eded9ecc842119c35e49df4077198f43c68480e0ac1c2b794507c0e1eeacb30af642c41791b153d007bd9db38f6411ab326777079119c04ef6ce8209d9ddc1c7b0f7739201cf467090440e1bb94707e4677927150d69))))
(br 96
(br 130
(k 7 11 0x7c1405ef562a27586470202270e1ca04b71f0044d341ad143d402c4c041b08c0ce410aac090bb32578c6905e1878a9e85b8c9ca54da07a87f79e160044c0a09ab0732a0e4be41f62aeb439028047d52e5fedbc60240c0240ce40a5b878f826050719e2603864e008fa3ecb8320ed20790e67d989786348878c6427c6d041fb2379050d)
(br 151
(br 170
(k 7 11 0x26136ac3d5f34a1c4887b6b5a950b04c03c9974158f2476878932eb1829d8d21fd9676a4ae18279dad687d8585587d879c60ff05632700207953260fd41d758c147697b88c0797b808ee5d070670f57b00f5e363ed090339)
(br 210
(k 7 11 0x818cbe466d4930796e6319c37f100401018781398c1c036600e18c8ff8912101c3601045bfcb3ad5b8584f3b501c8582e7e181f66005970f30fe3630fb036c6348192e82b18380c034704b630f3b01b6305019cce832411c85f013d014277d0d79)
(k 7 15 0x930c93a1e0184a320f018c0c029f21b4b1e4021e8191add04bcc012fe83c0f01979864bdc17b8087900a5844341f03b8c960f889ce082fa389c0400ba814271e98c0ce66cac61c38130fb1fd85a14790d09c7a0901c2ff18fba8460c88c7c9718c641c991184819c805be83fc467607e612723d030f7b)))
(k 8 12 0x43a440902b189106af87207c65bcd570e098141ac647a1c1adb3a056022603f9e1583f93c6c60a0045d0370444ac17b808140318c14e6978439044721a0303e0d630521c1615b190e636d139d07025220228a09893d02c3d03028f86d050d211d21e74ba80441f2a7212b7030163695816ab27011300885808986a681f3bd48270113e4ec60a064da21c3cc3f6727050d79)))
(br 176
(br 60
(br 86
(k 6 8 0x18cb70aa682f71fa9ec54f4568e4027aea0f82ac60adbe822f70d0521d0a0521c34268fd902de1dd53362a7248f9b412b0113)
(br 119
(k 6 9 0x1a03e0741153d0ce1a870914e362301dec19ee47c4cbd8a8481811a9c041184744f455d421c0454871f05)
(k 8 12 0x10e1b110280509c38d21ace0c74e261eda4341c1fb26c012f72b07b5a098158e9c03b480dec5401f441601150147b156307b07690d015ab016070e1c7485713014d00798d828ab18ee04cbe022a7a3b8f426131ff9218c8f69095b8f431848c65585808983ddca1d9c42a083853f79edf467091501501ab130d4700e7a2b4027a060462a43c0808983b8085ee3f0e0a0bdd7d0e04b4f94107690d6f)))
(br 132
(k 6 10 0x734e53e18004bdcae0ab7b30020382aba341c804f40187150fd7f1014151b02af63e0aef62a13828387a4d2ba9477a7011ff0c359d38085680d38a83bc389c042b630579)
(br 84
(br 32
(k 7 11 0x14d25582c04435a65c5404c38f40530cad079bbed4558c4bb18135730d562b0e1fb92048f4338a8680c0d0080ec6268e1e8246307c2a120618c543e0a7202f7051ec541357664bf18a715b50ab0b439a469675700e0a098d2dcce6315c327)
(k 7 14 0x573fbc3057ab10a7883f4870849c870849efccfec015ab8709c2d84fec035a6ac3ea07a90a78d984e1e98f1c0525c4c130a83724150184d1c33c380ed22fc8593ab81f04c381215638dc304c0a1e83403835a4160fc398c54630d22a7b1ff922347c7a1e8a834063189a386307c2a120605395f11ff01a011305f9c3270579))
(br 48
(k 8 11 0x1d20101504d5b38682177006343c0367a722a03e34721233885410704446355ec245435a41f3b87e6079ec7cef1a134fcc0fcc7fdec7ce4318080ff0b23c4debe06c3cc3cf4538d8c6097b1ec8ce4556e061281c4d03315630f090c60e15e1c7b63150d294253bd383fe1e089dc232f74db7808980b1a4161b072715c4e264546677011be822f71f8710a4e132374ea51526c5ee528ff8fb180f3270ce4e631508c8463438855c670857f31fb5397c8cf022b4ae9e63497c4372870f36f0d05)
(k 7 11 0x295f47b03c50dec2098143ef8c00b86003db861ede6a688de1fc6460682464e180fb5e18ff9e41e98f0dbcd46b2f880fd40d35ac077bc329de4e9069d103606727a1cb18a8141ec1da4df109a40f31b050d6fe341)))))
(br 86
(br 60
(k 7 9 0xd7220ce1fb561a319d2154d1be7b158a9e8187b15318f40a8064c3b0091b5645d41f07c06c1b2f541df15631e43f1f90d0500bd14d1e98c55858571e0aea41f8fd91a68082a4ac06ac3440a5c040d204044412868ab9701578713)
(k 8 13 0x31a7e7b9300b2606814ac7b1582b01004344c0d8398c2b0d052fb0e402568069ba205230342b04c0a0d6fc31ec012b0fb0fd8052bdf410039c8c70b86f66b75e301226355d6441f07c0e488abd81e958f61f231504819c8914683f2046a4ef2623133f04e87268995809aa1100ece26cac044c341f0021b9311938345715c3f0e0fb183f21a7e0ae0f0e3c86958289a18c065f60ac0c63059b0fb0047fc056f6bb3))
(br 76
(br 60
(k 8 12 0x1ecbe88548aa68f57c06af80a0d8779015031c805341a0cf721ad20ae9a079ec353c426a38fee88070d804548e03c55bc730f562ac7f4279cb81b5648835bfd3c41ffb3aac3d48835bfc3ec844f31327b3b1fd09b7ea1a48aaf5ee1fa17e43fb32b715ee1fa41aad7e41ff17d81e61cd2cd8fed4e181a33ce6a532b7b50ba4a7b24c5f75201e2273be488144980898fd8ba02c98ac0a9dcec7739a59b0fb0b)
(br 84
(k 7 11 0x15f442706b48ae6f0acba0f528a8126aa9455ee1c2ad5f440a9eb481804c04770d2fb0d4c32f7ed877917e47f62aea43ece107035e42f894a7f7da07a947fc76d2f08ed0f2e81e037b1741e3f61f62a2e82a270f6f0b0068271587abb315c0d43d58124f397d94f10f69ea67aaf843ec911e834d9273fb1da3e3d2447a2a0d5f121)
(br 48
(k 8 12 0xb0fba90fc11bc048787ec3ed75fcc0680f34f51f0087821058fd402c077c3c43f5403c7c1202838f890e210588854790580c98ff806c149c1c06ce454f42940c5427050544e2602004422b85bac8827008981b27050d001ab0042c4c770a818497d83d489c94a1a05804609586f0b10ae94af61afa5280b9352808980787035cc528a9bc2c0d210509a0f8acf5ac159e824e4a501039b)
(k 7 11 0x49a946a1365c39730587e9ceab10f1809098164c05a510e210fb0f24d4a0487c7a86b1e435a46f0b3507a2f808d21af206c024e0786d58878cbec09e2be2432609c3900a6d5884011cbcf184b95a689a150b0fd75))))
(br 56
(br 206
(k 7 12 0x26303522122bba66abd838151b034ce318a8fc85bb78fc88c7c2447e74cf606b183a083d48e982ac61ed2068f242a0dec1c41022779d93078134ee74fcde4602261e44e0e0222379871e49c045707b244e11a0dbcf21a0387c461b6305002268546c2bbd83d588507046029a160384602c602a3682237975)
(br 216
(k 8 13 0xd2390d21a4d2a40223b3c381ae7a624c7e4ba161180512be8fc8051f91288d9d8c3e9d80d6902a72ea3e1581ace0ef604c3915631bc0e17a72462a7a07f3c119c8aa6818fa1f03872e6099bc2a09a6857b200cc8585ee230f4d1058e534ac0c098681a110a82b187989a7b0142c09a68184d039921c049c818093906bdb3803a1c044c0581c542606c7020384d0b1c8a83d839560b15b3054d7640390f9227ab3980c0d0a9342c03ba89a3b83819cd481a3967a5)
(br 132
(k 5 7 0x2a3619bdea80127a50f600bc97d8027b412b2942f7010544d4e8598c6c077b93)
(br 84
(k 6 9 0x31bc8412b01130ce3f2a526456f20a02a164e0aea5327a01441151f96a88256c6066a90e488242c03631510f1a43922090f858aa391a1527012160fc382513636f0f)
(k 8 11 0x3c0515256065f60d9ec1f907b181e06820164cd50f17d802029bc7e43980cc62a11a3e15031ff07e40b318f8c606de1e826a00e0a0f0d9ee4c01dec34020a92b15049c818571b052fb0047b2b06cde3f20fc8636f250083d6f27a82a1f1ff030f41b30208a828d807156a81f90183c54058141a903e2a0a87952631318c0d1c06863250f8c6061e82098164dbc0d87c147b2a504159903399d)))))
(k 8 11 0x2c46d2ba89a529e8182309b03267e18c9b92560ec8cef4a260f62a3db3a381f9528ab48056ac051c4c343d4880fa68f62b630ad4a7a2a0548c240c4d2f880ff3bd9234b3aea720436607e42c433b0e3786824c543f9206e4cee958c141104d3975028d80fc88f243c23051f0c60a24c44462602244e50a0d0d591857501c4dec3d01c344181646022601193118087e1c0ae368223790d056f1fb)))))))
(br 132
(br 98
(k 7 14 0xb87d14f52209c6581aac367760c2cab573d1502a4415244151945727457bab057153d26818070ac18c822ab9e9940515a722a4edbc63632801158726836084daee0e004f60e268d86d0c839378f241d8dab84d064da2a0247228e0451b153d488e901b0a6a48070e40591809560b1b153d0326d150cd3e2105942da03e43c1f5f19579125)
(br 58
(k 7 14 0x374190f6c219c5006792b0145f74419ac19397b066241eb482f2bba1ac3d13854e42ba2b2bd8ae2706b1f713a28064415c3cc9c5765050f4545db78c6c36c78030e36b741c36be82e3e00f91f0feb68b80918790f3ba2a5607e440b03e393d6d15171b00f15610540e323546cb71f038d591156d7b4700b1c9ea440a9ea45b5ec9101b0b3ddd2b25)
(k 7 11 0x362538cc20587a07ba1281d4e9b1989021610c89121431fd043364310c8c0dcd8643f62694010671a1ef1443890f726da0e09d3078dec7c36da2e7a03c2e3e218380b3698f1c6d571b0506cc20878d0c042860f920dabc483e0700857171b6d916b)))
(br 92
(br 90
(k 8 12 0x21c150d3c82e4c7fc0d00cd85d0363ff2766598be4011ff3ca0802052311e0b911ac930e24c041ae5d259c361b3ada4e87ef20fcf2367b9300abdd98ffa743c03007ca00ec53a06b9cc808899106bd8016706a34fc8f741cc24021e3984e05ce81601151c60200ee9af1df460b982c3e4430404128dec83ea12ab84b8201dadecf2cefa1cc1cf2d21a1950e362484ee6020dacf3a1a7560b1b573c86828253c8689225011317)
(br 98
(k 5 8 0x1f8c0d85ce984b101d561581f181605c882fbe83eac010b0d9ddd)
(br 58
(k 7 11 0x6cdbd8f6c201f220d12c460a3cf18d83ee1532a441a4a2f8a0246b57b304c7b0d489221585c34be6742bab4961ae62088c1fa0041b36009189b0d2500d9b051b2b08aca0d86bd81a1b6be36d)
(k 7 11 0x2ecec482ece90774068b80c0d2441a4a429e38a05ecc24a7c5d5f91044340a039d6d12203807046086a45cc065608d3fe19b37420bd8bb5e287b0070de32b9b3080045409c55ec1d04919d2bdd8902e822e9ee7426f1825c111c0d739bb300d1383b981a17e34104c9a2f86c021a919d2b6d0fd))))
(br 62
(br 127
(k 7 10 0x832508d0600802ee369287e958922303d0e9411b681e8610f969401469e4fc00c540d074303c977c03c8a1612039e434409d81c154092b181e639f808b9a8637d0380f11818491e059364e17da6e3dcc065379e268895a491e4a36841b18bafe8ed190f23016f)
(br 147
(br 113
(k 6 9 0x499d5f2960c648604a1b0fd2b09436d6da02e364e0fc5c340682e3607b903d486162a02e3e4b1a05e3c17b901c0711094b90f3528b86807efdc8a89243899d35)
(k 7 10 0x1c846de2f4161b1b48dcc861c8de37a08d90c1c9c1a9290c1a8a86a6f4921808320f0641e2e0f51b524863f0e1cd7c3521c81976b6d2e52e69132410b1b070da4a06c94ac0d99c7e4d54a2a0823623d905d4225cfdb4231f932509fa181b5089cfc5d7dcd5e411bc93e4a0d42cc203cc2c5c322e5053e116d1b6f0d))
(br 107
(k 8 14 0xf41a9e84816079101c11790d0120af7514f4228b86e8be083c88378fc882f22a4d82e820e1ae61585c0902e77220d35035bc8c0640d79dd07e2a0c8301c3f4ac910685694d62dc0de38f6f0f4150b0558c153cee8b76f191062a07a83e441a2e6a3606b8f8d0911e6ac603f74832b359bcdd0c83fdd358b83cd4f40c9a85f016beee0fdd0170202f1c3d4d45e449403b582905912ce079101cf489058a80e790d3543)
(k 7 11 0x240d91a6f3f30f53b8560057c490ba5153d02ce6009181a0f28e1a2a361ad0d7dc0d398630cb5a1cf831a181236d6dd0f502fb6d0cb98022fb3743d48c08223396f1ba82562a3616e9ad686060c9cc3799c24208f8a8d81cdbc04762e460fe8631535430f27))))
(br 182
(br 90
(k 8 12 0x673dd2181bab01801eeb3ab807c651c24031a00cbe0db488e17ba3d8c90c547fc0684315630510e0221b18983b9106922098d043090d10d8c55a67405b080d9d6180b5f9734302a27028d9d243b4873c143828f811f68bdc4c0465bc55c383b1b00858731563043ab870042cc60a09d0d632518c430b01130c61998e37227614a638feca390c3f73090cc07c84bb833631511e0b55b181722871f256917)
(br 98
(k 7 12 0x2f416260b9181a0689ab80bba007ba2a0900c141300b0fd7fd570480bba4a20d8a32dd230f52c406b484e74419387d8272684e2bba170121f2b8a9bc643f51c0341401139d490411b030d21bd3108fd8d220c3ec9f743486c035612908b810e587d89d0848f2ec46913e282e158319e3)
(k 7 10 0x2a06366082a5f64a06cec0203ee6d24a2e084768a85a18212788fd86486d60fd80ff8abd8cec8161fb0141ff29cac54643f62402c4e2a860240b1b03ec8c34d5884164a2e0483fe32128bbdec8171b0642e4a1a494691be30251ff190ec4a2ef6436bc5)))
(br 192
(br 42
(br 127
(k 5 9 0x19064ac1c0199c3f6170701ce602ee0936d2b014907ec350adb45c891b4ac636f1925)
(k 8 11 0x2a0640c87058011773771142a1ba562a06364e0ac1c4693af404194ac05240687c7ec170c6324d80958a928dd195b4acde0d42c2f56d18c6d39939da3f8cc858798166d810dec73565171b0501735328b90f9438357c7c13c287c328fa280fafb3868350f50f57c541c0d0181a3e034d47b1fb0d45c489aee83865330686a0ee6ee1bc7ec2bdd04dc495839bc642058c0170c3d42cd43fc507e6ae62e361e8d63f6358acde320d6138a0f5bcd63f35172569))
(br 32
(br 98
(k 7 11 0x4d5c23cb19007cb2bbd8423f604c250d81da55c0103e58cf182689ce81bc147d49c27c6da0022631c6c2147270320d8b95b4f1c1846035a40113470d2122325033be893781a256be3c5)
(k 7 11 0x3741dec9c048cb772c04838850c0d067690701bd80919250164e33b4a1e2803a182b69061941a0a4389a18273a01cb91acbdc0c0d1b2708ec627c6043070d6901fe36504a3221bc816361a0a10c1c12278ade1c64e61804929c60ef632ddcb89006b48fd865ec2e6b6ee282a6e834e64e02b1b27e305006014712c0de325136dd9))
(k 6 8 0x1904e86d71201a03cb1bc4c0327e3d110e43e3817730b0510ce64e016e6860144a0e01191335)))
(br 202
(br 42
(k 7 11 0x177302b0b25375cc6100657bace3487ec3d39b082b03dd8d890de0143ec5c2c1bda5ec170b1340d1c02e85bc0db48570509858b928610bb7b9e284739b38031a02835261f96f02e8db785b0869d549ee81b69318692501ad2051b0b01ad2609fcc6332cd82b98b9a807e59c6c339590e0d1725002438d8ba4828057d04867250d0ee252b01136d)
(k 7 12 0x4ecd90c375a5ec86d60866c861bad2f610a1b592600918008fd91a0f844dd0b081b118284c5c4389c118f8342c14d2048044d0dbf14050012dc0f0ce64e0463eca0070ce64e0d868290e6502843bbc9886562187ec8c044dbdb408e6d3b96002273ada006f6d78a0243ed27300a2e5d1b00dc12b2447a05172501a0a0323ddd9))
(k 7 11 0x1510e0b0db362fb73772705c090541c0c07c5c1a8382e167afa4a1e8190be282e6b220d66f2fd2fe290e05f62f220e0d35470de166e87a6a0e0386b9bbb4837de80836cd93838340c85c7c6f498ee561b61c162e0292508d606b78c801152b0ac3565054020d4647e1cc60d172505))))))))
(br 113
(br 132
(br 86
(k 8 13 0x468310312d064a7a07dc1c238f83eb6258d1904c049d846a1253d00b26128c68405231103f6460316088e4790508c04397b2d015160529ef3a4189a440ace1ec4c0a0e04af632488148e340089815e4d48511ce4232143ee36f2098c43121828383902a0cfc051f9ab64ec00a2f5238b3f00a36312440a47b2022e0c4ce028d888728d0108d032343ee0e7aba1d80f9ca183e36123258222620881f7111b05176b)
(br 96
(br 74
(br 127
(k 6 9 0x3d38227e021fd08270ae0f134e320149c05328a53c017253e72a9d360ebb134a1b66617b853b632b60389bdb050100a471480d49b60508823a66208982022f54c9b0719252b)
(k 7 11 0x8e940c4a044fc2179464234a1d98e3e2717390727607a832524b220442e1181a5812073290a6b0fc42e60958388b48012350864330880417bb381c64ac94c43116c42d3b9696244f8396c9c3e3240c4a2bb0431a74d838dba75b2b19e520f517a07b939ccf893118acbe4234985e94a515adaf872ca020c41cb6216e4635a1ca142c5b0fde42b1fcf87e6b170f51105))
(k 8 12 0x45a4c42626c44153c079287722011e80fd82c988b58279fdc4810522056b2f94fb50647f203dcdf2890ec3d41426ae03ea4769259884b22174440fe8fa8b82802004148e1e269f866a0231209a8e229204534c34f4b3148808838229a12720456c122153c94a50abdb1908958384703d280e472b011308c4df0b8cac93a5084ae429387c61d39873656323ca243e3c95cac5d4f11052d))
(br 121
(k 7 10 0x48cd28ae1fb6b02e1b0908c561fb224dbd510657132b192529c1117096f42501a598c58bd0e41e94012b1062604a58d6018dc30258d011c8138389812258d83192d12613070063408c991a1fbe0041c472d804479a77c9634643b00e493b310fe4701131735)
(br 101
(k 6 9 0x57418118301f258d0044d5f0c1c816f4055704d1a058319014258d00e6225130ae263c8285a03f6b1e91258d19234262389e6249051735)
(k 8 12 0x2508c1f7258d03e30c2c7dcd41f16c3d4251f78b168282391894d40f5768564b1615647a912bb4649311cac2b2511e1968985707e9ca0fda5190623f6118463f6022440a020ed0b22052311d0601594054b5e80988b80a0291841c2f28bd19c884cb6564a539b6a7728835eb397b95805011731198b08c311100a62488148e2f40b1662022e488140984814b68e16c15240a6dbe5b5df2517bca8b31193529)))))
(br 96
(br 82
(br 147
(br 151
(k 7 12 0x7e4410f0ba5e60196e6cac0d81e65ae483c99520ff2a49c03e41e4dde1b01c369ea03e4070ff9301fbcfd5766c1ac48bfc201d2c132f83f3ed41fac988c1e26c3ed778fb694034b607e3c905b03e4f180e9603896115312c227613e1e617ca58d81e63f507c9ad5d007c9ad00f9e113901ee367683a5818720faaaeb42d86c0f3075f716c365581e6bee0f939e618c907e34b27a7)
(k 7 12 0x2b075d0629e18958ad03d5f247c0c61a79a8a742879853c28851f5c34b027862587df1a7823fd7df0d2c0b71ff93865397c8fef3c01e3ff247f7c7164e5293c76d287f8414d959db4a062b99c13a5bc8ad3525a79f8081f93c86879027869e7e6a0c53c1a3b19d6c2b075d07e0f310311))
(k 6 9 0xd20c3c540cc26a3888798838c55041c35a44f8044741888cc199381fe560e6206c3b4bce3dc1ce4540c3b03b693331c395f155b91))
(br 62
(br 147
(k 8 12 0x5d768a8784f1908b5801f28ac16f24ac27e5a71904297ed1e780e518da580f7039c8e32f9272b1512c5c08a24ac24cbf68c0d0225f25b1599032038897c822195b2ba7c108c0f54b03e4339e68431039703cc5c44fe2c1902519df294fd405ef8781ea5891503f110d2162403cfc664079f8c481fbe2b3a1f9ad120fe24bf41f97ee187e5f31601fbe0b9f9fd80552ee57dc290fa82d3dc6f879be823fad2f94f35)
(k 6 9 0x6a2a03c54038a86662064e2141e01c440733033101c34079ad240903cce14358f96c05dac5316664b22d213))
(k 7 15 0x9e02b5c486508b482482c46b41400d68244c03d52c149e2c6d016240c43e010ad682abe0a89227d7456b4155f0b05014050ad6b4806171f8ac4c1503dc4b67e186bc9e305b2b009326492cac553e4e30552e7c07130fb05278b0158b050058b4b271cc0081c162c4cd5041fd00ba51fd89112ae1a43f06902a7b9ffafc9fd891690987ee0a3fae6c34f03fa02c7f674735f90515350f)))
(br 82
(br 86
(k 5 7 0x143581816cc0484606028f1a02815059d4b)
(k 8 14 0x155c0089814bed50b67a3902856a5019b8d00a2a3d4b0351308c0c052dc3807d9ab82b05efaa1fbf061da04e123e03410fdf351502301132d966830fd8797a83033d8d0061a828a812a083da42b048540cf52f0c050258fc91cc18250103e1207c956c0fa9a824062a27833d013060044cb60a829ac3809b335854d991c4c47030101201131ab4e7b1aadc18153505570821382f196b0600c155c078a81e128560da41500f1541e34e8071583033d4b19))
(br 62
(k 8 12 0x2a22c940b929ab4813c5c12a78c9a9483517870a55d8304a526a2a0a052124188f5202260a828d211c044c1b4fc04148c0641f067a00af4190156f0f0f4027e2f0603f7ca16d03c0fdf190150f0f300e03022e6a2605b832919008540b6523ee0a77c7c642a6a0a4b1a008f420df4538cb7c2e82361bd048c54038681a12c19eb48838b05cd40a8314fde9164fdb0d8c94a2e6a5200e150fd2b358159d356d054b)
(br 42
(k 8 11 0x15c13178307ec02ab8018284d5d946624130bd25328989ca413106d2967b161e85400898140048c4e34fc0a80a8b0ac6938151ae34f5a416c7fdbc7b41131915c2a4693803e47e44a4250aa34f5a4070082a4a116021f92abb2898b9a815910231607116ca2e1a8a82a8d25e3828188182a0a964e215ec23129584a07dc976c0a07ec8c04fc171586701088031a8b3f65136d)
(k 7 12 0x3d8b12c09b2d98276f09e2e0db40cc49b425b6b78d28d328028fb93a5ec8961a40146c549d2ccbc604eb4130b94e32be2593c1c58260289c8b096344c64d5046cc1a241a44f1a0044a65136f1902ad22717350f))))))
(br 115
(br 126
(br 90
(br 132
(k 8 11 0x1145e8a8080e09dec5443828b87e05791b02c1e4140f9e85872503674d8b2a1c348a8da8a7a922acd206f0c2c9c028380407864147e1c02c6c54f51c498f864b7028d85c24c640449b68647e343d8d81e7d0d8096c5405c827a5b150367e5b05791261913e3e22e0a15077f064cb058d8160624c1e169e5e8aeda5eafa1d9c930c833f28cbd8380b3b10ece0e1020a01f043c6ac03e395db40f10b011731)
(br 92
(k 7 10 0xd8b80ef7360f7ca008b8f20d9e4143f07ec2f6b63ff27660fc3c0b438cb0b9124524673c81cc403ad8f61fa3cd8bfc9ce83101c061eaf65f10f2be312019e6d479734100a02314880101f28fea41cd8af6fa0300c037b89114067ece018060f019923)
(br 62
(k 7 9 0x1e230f20323891040323e501a916903ccdf60a245a4196082f28b8822f719c67414991a327ea304145dac410021b05930b8150b0f462061fbe658169e0096e34050ce020287c46d05e448b488705808876fd278d8ed1b7905173f)
(k 8 11 0x63f90b7321c01af9ff2c156901f8280f653c18e4922773a161ff6427b11227f6902e625f10b9d1227fcb05c2c06877222ed2e6bf21e0fc4c1171fbfa1c25038541ff645c9f0798673175705c7e1f87ce8285848b386206be0d832155b7f00c2a17960c5d2da55862db0e3a406ae150b03f1b0507c41d1a3d83c55fc9c15eac3f730cc881287c817ab99f8dc88345c2a1ec7fc6117398ff3a0f78673174107690fd))))
(br 98
(k 7 11 0x26c9c2b03b11240ac201807973a06507ea3e1b6408cf72cd3c60636907b20051b0fb6d06c069fc64e8207ad2c2184157469d509ad219cc72c0c2330b1438c3ec54430620f0db201f1a793879c605ce89cc238cac469d03e7)
(br 154
(k 7 12 0x621b03da8289d5d09afa07692daf801193d80e017f00e0a360c80f167010f820b6b38841cc49c158fc3f40c625ec398589c2f9382cc43fc49694109c7a03988412e98a6da80d98aef38180606c15c6db45cf5140b8d8280788595807932e8d90b26db45c6c03c44a1ee8c1e1cbf5607c363295c1c5c7b936d112c50721670ce1fe1b01c424d2b033175)
(br 58
(br 178
(br 132
(k 6 10 0xe00918836943996830f25f6df01c2f368e163632c2c83872502a020ae2a0207d3004361601f94642d8280297d8d8abcbf89a072b85701c1394645703047034d03c45c03070b31)
(k 7 11 0x73676f75bd50185f65b99b426ce8183085828f26aabb498223270032fb4db988f2c3ecfc0d8c40c2b93c15cfc78db43ec9d045b6a82fb208d80587f86f2cc40c4e1e369fc6d3f8281601c14b6797f00ed25b5f36a380a2da24f2052fb17f4bf482018fc8f2c032d83c3c9380c7923410b71a4f0345fd31793f83b5))
(k 7 11 0x1a03cec0f25910c43f0f303c7ec20a0d81e2a0380a87983c5fc0437db4f2823c9f83c6c140fa082fb3ebc9f8761e624e0791f03bf8ed791b1501602059b46c07d1c061c1403c4641c0b0fa86d05a38179e1e2cb013175))
(k 7 10 0x1ce1fc87e7471fc03e757015bd0fb0b750bd750b0becbd9b036100a5f69b12704014bef2d7a062380f9cd50a915bd0373b526c1fadaf80e4e17a03820b0cba83dcb062165f5719d1a076502c071887f86c3985b9c56f40e240013f5f6acead814070c40415028d85c9c050380e3609d04546a97d5c7a4d9d036d)))))
(br 132
(br 86
(br 154
(k 6 9 0x4c8d81fb1b11234620222c352bc38281f038ca4b2b8d9ea281b910103c43de78384401cd9059b111b182220f1013117)
(br 90
(k 6 9 0xe7908cf2222448dbe24615ec54488fc8c042d81e643de181601522b607999ddf19031873382a051b07036ca9101cf5140df61ea1fca387f3c65fe0fdd90117)
(k 7 12 0x32285b8d15c1c645b5987a8e2b8390a399106cf221cafc22b8ff8cc18a817d88828ec7f0146c1c1e8d906657f4510633b2839886241f6b8c32807cbd43f4fdd5c14cb2bc887e22f5472301170468a2595cca36036b6ca08d14f4622219c8c0407dfd140e07fb20a151b0674b2b833a5c89187a906fe3b41917a91c8a3808051b07eec1110700f1cf0fd02d2cae830131178b)))
(br 121
(k 8 13 0x26c3203c5b6bfa9300e06219b011073119a53580f6103fe1e32058841098b086d83988cd29af1407308542e1ac1cbe060085de415062061880af801418ac38158303c44a15017f190f2151e403c7d1cbd23bf8a87c88f9786128fe2a79613656a2e166a08e942ff195815f181e18463c8d8fd8f2a7498634a0040679007057f40192cd95b083c8d8a8026b45016761b00988b812caf4e362a20ce42da7c9b7ab4e4a0ad4e0e1731198b)
(br 101
(k 7 11 0xc8077b016022e19b1015bd2b8586584d63d864046021f4705026ae622fb215d843202801028c98d29af140b01b150bdf02a1679610f22a058ed1b790500f107ab03c42cc45c0940ef7b2063be7b1ff0040fca9d5f100fbe17b501faaec900afe0398939be9903e0a31e547c31935)
(br 151
(k 7 11 0x7f2f41757b12f4490b3fb085719890164a26d8432fe122c38af63f8bec9260bf4ae025b15c6c2bc8928c89a01e1801250db097a1055e9c2bc8928c958bd0101c69ab9e43202fe5e95c6c5e2c1902e037a0d87b617f27032be0cbf823010b9135)
(k 8 12 0x166219c421ca56a7038b310f7b23517a574d8625ee5646d3c5ad8c8913f82f6446de82cd4650ca910f5db1fd6c48a591c2c2b6186232188bdec580b98b59861939c5f640b1fc6458b0ccb09ecbf85489e1858b9a84a01918463f601662262e1280719c5cc44a263316ae05a944d2b91a05ab9585f64271e417ba798cbf8911b268fe03c40a2e62169604dfc4a0c9262b0b8598ab84a05c2cc6f62c174981fda2c5cc42c1703b05098b859e40bdf0f7c1397a8e0a1317197f356101)))))
(br 92
(k 7 12 0x2c51a6a30802c146c4e858198a34350d48c0d9e42fb258b8cd4d766cada2245807ab9a8b8019582bc101de94b8a5285cd435b39b6101fa2e04f173648ceacc4580a9623c6cd87e95922d60f27f26230d7822e6ada0200a0e01ad84a6a80c8c06340709c052c6ab6966c32202e7b9b610020b916d3515)
(br 62
(br 90
(k 6 11 0x3d0ffbe2a16005014885948d27a871703c8598806c5e2c9ed3225202d1ab6693d001130043e0b1b0e321e806c171c041b15275b802028ac883f87c030e0a1380219875b8d6d)
(k 7 11 0x3f828a80b15274058b192906c528aad8228ec6b0792e28bb49e815050140c8043f72cac016b6d9104e023d0020afe0044c3f8387c020b0e0050e0a21c14072d84603964389cb64389cffb306560289dadb63400b0b9fc193c59222715032620189c04a47a09e0c2788bb84050f49a061fa56032623d036b6d4b))
(br 182
(k 7 9 0x3083312529ac34d697cc20843ece64e2f8a015273d91001f1a79eb2e888d16c553ac2278fe13c3c680d8ff9077c912dbd8a8c8d28709c04013db7990e008990e4e69ab02a4e0767b22d2e6364fec05730ae1e63fc30b1735)
(br 192
(br 176
(k 6 10 0x1ec2b250570fb7b5b2f916d1a11ada28b0d14594de9948d3d0fd0322db26cd98d6d939e282b6d448316bc54587e9383d43e49bf422ccfee64e07d0a43d19adec99170fd35)
(k 7 11 0x4eda28436b61c716ca8d039b046b6a2da342b63f60cada06006467e20271a7eda6a22c0335c300a461b00cce62358d62b0fd4b056471ada4e021597c36a58188bc3093d97b15b6938d4541f912c1d4209af98a6d22dcc310de4916ae0d80b8b06c310d87eb680a593827ab059cc04acad27a098161c13010fd3517))
(br 202
(k 7 11 0x1b2c20b98714273088332b489cf62c8724422d9444142c00496919d046cf672c32888044c2356cf48301276d2350e6110f1a09e2c7ec0b48a3584047a062260500618b389b2a344402c5823054b2453409a5a459c09c98ac13238d016d027018b0d2e60146c3062c142602166a008ca870230b3512d1a4e020a0fc8963501136d170fd)
(k 7 11 0x150080ce6a622eca0320e7b22d25099c2b011ab228d195b1262b0121c8a0ac9c045c1705e8415db6cc9c00ff997f2642c050e2e6a320a22caca13d8010acd95b09427b09a8d03cda2c2a56da152079b2b1903))))))))
(br 119
(br 107
(br 126
(br 82
(k 7 13 0x9c24ad2d83d58f2203f0e1214c1f0987006618cc193adc6801c6938967a076bfbadab4161f0647091502d60c9e340ab6f208e01d4c6ad84103e82cf56a1d980f2a504338cbd8f80307d58aa384a68fe3d1ab060512cd5ab15270825ba701f9a153e56c65ec245d6a902271f19107)
(k 7 12 0x12203891e74765da820adc68545f1d4828e0f121381b91048b82ebbc88240d84e3838120cadc681f2186f1535ac4d174820e104ea0e1e56c752083bb8155b153820e4a0ea8e83208a8820e1f905e46cac09c2a8275070128e831f0ea0eee0387c124a0191f09410243c65b08121583751b17d90094d6101c3d158301526a3af8b8f1401cf49aeae79dd1))
(br 96
(k 7 13 0xea26856d41343ef15120bdab5841c56f0c2ad0488902054243dc15ad0545b81c12df20f96c2b07cf628c93a083c8ba58074b048a80d269f88da80e137941f170901e4404a6888122a1e5141709022072b153d758b00e96268f4075d0185b050393824640d01cf412222b4568393a595a0b09152d)
(br 121
(k 7 10 0xb8882454158678c220907658761b0f8048d97e0e2c1df3c13960b8660c1e44062be8307891bc45048be28173af1862be1d45e0e2d940a8c63c1a02a79d9c5032174108a2e15758b0122a5a360322643f45e2d041df05842fa08bda8562720936ee02a3e2c219032d074b)
(k 7 11 0xb6cf221bd941e4b56e34070fba996653460c09f3c3381fc70f310991c5171a3063443f142d8831f098d2d01f090241f45d4661c3f848115b00f0c832077b2d610197b52a38a6418c96c384c68362d01c340d1fc832d61094b15))))
(br 105
(br 126
(k 6 10 0xbe629a35534f26c85ad8d103e710c03818f2ee25764e7d136b39893816950b71a078900fbdc6d89c6da00e3625ada216c4d46b1c7dfc073c81f09171bd975)
(br 121
(k 7 10 0xc70f5112326d311b4f23bb78f23bb7e5ad8067722d149c08b15bc50a1c58121dc948b423783316068237878138be2819838b07f16da1fa2605e544a8d90cf3126d02e8a0f2e31fb1dc5d146c450da5307774703203088480b1f2f624cf2745438b75)
(br 96
(k 7 11 0x4c58de22315bd1622c64038e0a0038ade00c1201418b130995f00e5ba716c0ade6b0fb8b1bc835e8140300cfc4b228143ed062c049c39694072dd380e38c5fac39b17bad9589a5b102163e22098265e87aa05bfc1f3bb3cbf8e19c248a0527018b75)
(k 7 11 0x16c260284c3f4231ac032eb7d9f38230dc5ba86b047667e4e0629a0ad0423419fc59387e8d94111804e5ff173657c635846df67ce0467e38e044e0147c4e1333ddc3d45e2dd404088256c0704685aa26012048fec8bb448d6d7587))))
(br 103
(br 132
(k 7 11 0x2f4475e91a1505871f0151a218882b790d50fc396c6ee85494f76f4830972995eede9681183d1155b022b6152112d79452f4bd896884722de83696112d153d0d15b190b832d11b41f532d1591)
(k 7 11 0xdb54b09680da8e5a031a9a0222b7a2b40ffbd154b3d1897a0ac89ba8b1b4112f41983156109d59c3eaee96c6ad88b6d9e8c40d0113011436ead80a9688d0a96a2c0ef40419f5216874307c366700c842b79dd312d4320103e43ba294337aad03f2a522c5b5aa65b5d159105))
(br 132
(br 96
(k 6 12 0x5a8496ad66e8b70bdc672387dec270c641f848088e04c087c47039e4ac44158380fe1a38480e222a5a5b854f2d2848f42ac9c240407c3fef42b071502b154f70a92b1547118b)
(k 7 11 0x5e8bd2d23d486c16a38238b16de8a82a2d0325b8a2381e45767862216e09b3c3192dcb87003fd1e2c5587f968ade9e81f158792b21c7decb41ec1cb4007561fe3db38071a5b7a0c1e195a30a3a92bd90362207d103f1a110f72630784ac1cb51c5407dac1100c543ec7d147055a9d4816360fbdc9842d9d38671f7b192d09dd))
(br 126
(k 8 12 0xb6f4621665ee0b0c968497a0906b0f5c50398821b58481fb587898e581f03e32f607902475ff07e61e7e5e91c7ea42403d6b2c070560e028e6213dc251a071525617cf40ef77a0412ba911af882c4b9583a38a968182b0aa381890c0daa57960640e3643c72cc4864e0642405f3477b19091f03643032b17a54a387817d906a51cac0fbd81f470f09152f4bd03b38ec1510b26cf0ad4c69397a47d52d5b)
(k 5 12 0x804bd9b4b4540c09c04078ad84da0328fc60a60e2fdc9f3b6328e12f62a5ab71a43))))))
(br 109
(br 126
(br 82
(br 123
(k 8 11 0x88a07d0425a432d4ccf56039e4022aea07da4691a6a42408e5f61f521048c0f9fc89b60a3879d4958074759853ab4bd6812be104ac46da08c3f411a3d9cabd8a81829ea80d1c0fba967ab0e23b682b7908f0a320ade42719692142b69532f46ac286417da6d822a568e020fa8608a95b690a0ff0aaf80fd5354fc24a395b481d480a849864ed20f89e1c19eac5993bc83af856cf11c3e6193b489b20958df410f15037b5b)
(k 7 11 0x25a78be1103c52cac120613c4b086f4ac0d147d0381f0f0917c12b608c0447258dba827baf5661f4e2f48cbd0f7b12c212fde81cac0c5425ea841795f167aa058087822b3015ad09d2d041c1383832088784a3b486821151156c09ded6c10af9a286ad582df45309d7cc7b330f3b6991))
(k 7 10 0xd9311a2920548b23968d5b0688087843222a3fc693811dff65a2c21ac7e1f607f22230f50036b7b470fdc5001a4e591c865621b5dab480ad2cc40c7623846658d8fe01c6d1caf6434abaf744545b358299e4792b157fd98d75))
(br 121
(k 7 12 0x35a3465310ab68021500443008aa596801150030fb599e025b1ab6244865a0b64486d6d16905b8a16b143691a38080b48d7c052c1b524860615a2b289802084246b2498888d6d1009d8349ad16860f968481aa2ba9d157691ac029662060b40cd16a9a256b602cb4478b7685a460226087160ed0cae5a1606c471611d66321195968085f0229ee076957d11575)
(k 7 15 0xb6628192d2398b9f0a3ab5c388e750c3960f6b7c63480c251cb4168180c819687e78a8ae1d55f0c3202b260f26cac32b6078644c07866cc0cc1054ac32eac200e740195866cdb4168ea2b9b6a51c4dfc03f584b42600fda92b6d03490da061bc3f6d064b6cc1fb6a38980551c5f6448abc58061fb00c3f786192d752301)))
(br 121
(br 107
(br 132
(br 151
(k 7 10 0x264d4640d83c62cac05c330656859a8782981d5e2403b2c1b03a380e29a3b084a1b832bd915aa6072b40c23d68582ef26bba078906cb07d56ae36106a75a923d8361e01d5d063207a82c07570641e2bad5325d1)
(k 8 11 0xd82c358381ea0f17531163568a981c0af44d6a610a343c15b574c1e33224a06494175286c0beca2c1f6e83cd4651c44b5801d6839a8036500dae2d0c2414f5444761583c9445a18191641e8908d1079d8b8d3a534c6465358ac2be89970406456afa265a903073101c01f0cd4a50fd90e243ca1c5b286a2d5b2890fcfecd5e7741ecce342503e24e1f7b0706c7b1f176b45))
(br 126
(br 82
(k 7 10 0x1a3b8343e1200c0f1f0903c41418ac0c252991c5481938cadc681fa0a2926410788228eb6f20ad140f8ad15047b15bb8f2128cad87bad07a9dc4e2b030707e4530707e41e1e6089f47b1b0ac1d743dd587e4ad06eac3e1e122b6341256d98259fc8dab4b706070315)
(k 8 11 0xf6890e62e23d900712d11965601b9b1765040ec0f84928bec80185f6454d43c1242c4173451843f352508e12064079601864d56e342522473357f035734501a083803b2c8e01a0c495b441711cc2736c879a8a87e82a01c0f1f4777114cb418a8d87e83065dc150f250075f470a62b961e44107104551c0714c54070aa3c1ec9588325094060e8d6b11407c2e44940bb9864060e08e4a120cadc681e498031ff0fdf14c5c54410b845413f7935b5))
(br 105
(k 7 10 0x1a928c8353b928b8861bd0c2f8a01226252b40d0e2c0364b8a2286a4b162e1fa7e344278b4507c358b84928c56f35818352506b8606128fd82b250d63412e281f25356f191141f0483e6a4a2e1fa8201894628d4963400c0f81ad83e4a326ade0ee1f110901f733525170f)
(br 123
(k 7 10 0xe3b84835870380653ad250ad8b1aa494a1aad4651d6ca5024b6325a06a664a1ccd45a120c2208cd9968326ab68902e1244bbe326a07c06c207c245313ad8c96c1878b600c241fb0cadbd820ad8c869848f878661903256b)
(k 7 11 0x11e00cc5320e378de361885c2af646c560c3c330d8246207c51419a2a0856060ed63041c05fbc1c79084f2528f883bba28ab1565aba0e090376a0396be809473543c43c62b645a5d0483a08a86814aee1a3e20e01e20e826b1705a1a42078d60e1f873352b9b29e1e2e7606ba26b070fc091aa08b8435a8326a9e5a80b4f35170f2591)))))
(k 8 13 0xf51285f4b3103cb0410f101a2938770df5a22621aba7b2d131d1a6a4a234bf6da368fa804d5bb8de2216060836f6d20e2c170acab0aeb48db40ba382f07161fa7e3446a9e8d37879a20ac0c770913c5825c746916ee6a82020270b438b0861715c5b446a821585c368b9f87ea28980ab170388989a207d45db516689b6678241e2eaddc044c218489662061492c2f8bedfe0befcf1b28b470d8fa886064a9b48b4714a178b431301f6d17494575))
(br 101
(br 176
(k 7 11 0x28c3aa38de6b0fbc511c1ea0956c25248f8780e2498ad9471f7516c238ff8f98e2d87d1d042151c240e0544bb23eeb866a01e3ea5379af142b04e8fb306238b60977c7c3c2491e0e15ba2d87c14d66b6a0544e0a0a6660a3e00f5313d59a86a87dc1ab84a472989f756c2da39ac771387f740fe181f0f2a56eac1f29ddca75b0fb83092d)
(k 8 12 0x2a7f850919d6c090ffa1e2a04c28f81c1707c541aada4885091061207157f37404c2815bbb26f04409850ae660a21456d55bdd2d0fb5304287dec3c24049282d0904e09dd5b7b6702a3e03e14238f88947c23878a848251107c120f87eeade98048121ef62a214240d43c240e2afe0d56d24171042b0f0393cebb230b741f173525020e184c282a118300e2a0a01d6f74b54eac830253305070440f90a66d52ddd5b79))
(br 126
(k 8 11 0x82d63fa3f643a43d50407ad481ea83666a03d4857f0357f16a985a062a4e0e043723e0f820bd8f8c80cfcc0f9681507c47d0442854fe60dfccc07f2ab61bd969390a1514dddfc1c5abb819770477377128bec88500ea62afe618336a8e02a3e82e66a6a8a91f0f047250fbb8c96c784815530a64a3229894d9476516a6a167cec3357b00fb85190650a1f33bc90601cab61a09980e61a08abd819aba9032d275b)
(k 6 11 0x25818148303cd4aeb603c5a898500cbaad50a0f8f4703dfc6100f1ff53b087b0f57192d8309)))))))))
(br 98
(br 111
(br 82
(br 130
(br 96
(br 182
(k 6 7 0x243e07cbc3a0671aec030082f4f11f9daf501206ba03464c1af09b9ead3fb05f82ed0061f3f537bb61)
(k 8 13 0x80c03036112f019e8540a3d8680e036b5d0740442d14f45bc38023a0a074ec4d4099c1c058883a870f7011301c3e09008422678c1f9d176bc2d14be4c01018361f04d6d0589808fd876028f8151b9fa81bd9180e5b8f8bc070f828af03eeec747a060f40c3d1f4bc941e8a8fa1a0e0980d387a5b8f8af0d2f15e89011301c4b0d102ee02438bc7c147ec0e8067a2a0d9919))
(br 60
(k 8 12 0x75d6a8fd8bb360bc7ec070f9f66dec0f6a8ba3d91cd818069901536ba2e83a0127c47c7045f61ec24c81a2f0287ea06ba00e0608c0c74541a0d87c15ed44991aa3a0548cf5ec0ac3823151d068280481d740895ea40104bbc980f921ddc048c7ec00a69dc231599136d015031299815a77d094340285eee3f699011347a128ae2a3a3380ed21b1f20143d15014369c3d17802260081c2f51f051fb2f90f41a035387a038ee02263f61e209801770825e3e0a2b4367a2b8e8a899050d0f319)
(k 7 10 0x32236d05d3f51d1ed325e01aba7ea0aa228ca8034fd575443d81599033f59b144832b86119445d0c81fabb17d80605517b61c501d1303a6f766abd80492c2307ab9b8e81e18264557415c5574740c0d835741544993d83a0b3d89814372e8183e008f63a265b8249c049e84b371d030f6183)))
(br 60
(br 109
(k 8 13 0x3da8876e903732df538009feb0774ac08ab91c723203953aaf62aea0f63e2b450afa41842c0423808886978071d8e99c110a8ad14232b81e54ccea854433688e321a0c846da5602260323a1212eb572258db56165f0467b1d57af09b144179e4af9d7a8fdc8cb7197b1f3a7541b4f5141fb72b0ba9b1f4bcc1b0bcea77e64410dd2f3a9990fd5769ca92a474208799e958191f0481c11b76a4071b6a55c19091d0468aab25856235f3d7b1503)
(br 133
(k 8 12 0x1caf74a21603945ec1315c1404da41c2a6797190bc0f51182569919dec1fba3383e33cb828bc66c4098087d1b26482020044c641c0cb4b383552c22fa079ec25a4118ac04025dc04644c551c039583c03b4ee81ea20f81dec0aa181f9008aee8f6010362a1ea2160280a12ee40f3ad69072b4962a25da59c640f8290e48048c8380e038c979c85592c06642512cae02560443ede64f700ef61106c2b3db3f1cb956ad57056d)
(br 121
(k 7 12 0xec3b36a28760307c251306c3e2b03459f033771587d143d8f8d2ee12422e8643dc98641ea064e4136d893f30647c1f949bb819649b43c4ac1c1dbd87e439192ac16360440f262308c041d859b46c00b680e7232ea0387e4230100e3a1dc7404644c1900d81cfd5bdc3f30386e9c6447322b41b03cc8c88dec2083b825f20f32b0315)
(k 7 10 0xd50f85979221aa4aea19818eb39222a46c3e0f60fdda9031d1504a326a8ac042b9f04a3b0323f60f033926d2b011d670011907ec321e0cef80919a719202563a2a003265d21859322b0304b0cd52ae563a25c3b68079d38aea423ab9284a3f52f190713))))
(br 109
(br 96
(k 7 10 0x11c744c197525c5ca5c540f509470333c034f319e3fa02d575b1fb2a0ea03114f1016ea0df2be75a071fb2e1d8760887cdcbc07f3d7cc0c86bc10ba84c3b0f015975f30301f03210fb0ce065d406232e0540c842307ca8fff1804adc0d7cc1a0081fe900c54bcc1f93a42675190781f0f0122b32079bdd4e6e06be60e804112f0d1ffbb)
(k 7 11 0x9701a452f019b2eb2a02c3c048d8048a5e4a8957b1d03007320d80e9c0082d84ac1f0380dedd43f40980e6c3d9d21e5e079ec0d440c9ec3c19130191833915ec1502b323fe072fce1ecc13d87a881e033d918ea6d03ceaa27fa018ea1181ee9b47b004061ea23ff2bc6145ec0cb748ca21ee7032eaa7034a21e0ea2f04dd81f5f306d5a3857bb01cb87567217b61c5))
(br 95
(k 7 12 0x1841f4bd442fc5b1067910783015838e9281f2f4f8411f3fd07c93771bf4ee1e20e8a1d9063e0ed2220f647c3e42c0ddf40ef43a1d43c41c54e303d33061b86ed20343093d02fb1c500a0f510d50f0fcee946578c6702397676902c182fbb097392faf0fea3f267e3430d)
(br 81
(k 7 10 0x11f8c03c0d7b0fb47275100a67972389f7400c3c0fb7b5124c09cb8746413dd84e167faea1eeef15840c9a4056aeec0c050d00a67191853cc192acdeec4c7445076150f690121b1503014340dc0f0c7b611a41d0099f2406b39b8c89cb80d81c17224e2ac1c01812322a3a260d4783)
(br 151
(br 32
(k 7 11 0xad024341521e23bb033d314c5092f4167fcf0678c4c74035ed45cec304f4e13bd80d7be761f183a56b8c340b2aeb4d27a67b8c4d0e240f6fa09690d2c58601ee80f1ed479f8c5b8c80b55d881a87c301a070dd3837230f9bb0340e0be37b832747)
(k 7 13 0x1180323091d130d20e19c1113979f07e4070e898484602064f6360133be868439520e5c2540f75c60265e0c74f404e13bda8d89378602ec587c61e8350e2404899c671d88090fd6101c13064e01fdd0887cd6802030b064060e3490469091b3d036f620f748641b08584a6719c4434c18480583e3190d9700be32186814482f61fbbae327955f7))
(k 6 9 0x4313871f41180898e87d10c044c3b8c8379723b55eda4c91c686da0a1a0bc1b3b81848da418c8bd05a1e250c4c4a87e91c19c5145cfc66493cc028ccb8168f061a51cda39430d07)))))))
(br 132
(br 109
(k 8 13 0x5e2dc2dfc2317af84619358465bbd95ab85b948583b02861796efe10a1e28431ed9c0b1b1507fa40ad0c2c04dd0bd4416e3e6e235f3395325e686072a0bc2c2317af8058aa3ab8111d85bf859ab02f59570313a3605675440f501eabe32e17ceac85f38570300c8c07fa1fbe0abdacb745bbda883a4ff45f65ea160abd8b8d9d2012dc0cbe57640ed5cbc2f1dc8857070faae0601fe1119577f0450c1d01a482ba39c8ae3a362a0187f1655f546c031fb761)
(br 121
(br 151
(k 7 11 0x4372834e80fdf00647ca00c3772018995ca8265046c1ea7f9720cff3a018942bdc82f51712f7d046e57640ae3a1e275fc5f641284a07b9098cf280e21156ee3a094361efde560880c0e2b8ae3a3732c22180103a1827c91bcf0ec92251147636ae07c81c36220086c060c9b4560f804067e33a0fc43ec03e5432389)
(k 7 10 0x5e0701069193e8e86d1d1b4f877b9178561584c0c131957070071d61052321d8921251dc4e00ebe040be65ed842e81c48d97724d846d899d04f0613ca817d94e8472b5e4981f0d8586b1f7b17612841f0d8373e16026ff3ada5088c0e255c08e56e4525085f32c204a1b9187a9323b2f7d08c7fa6624cbc936ff4a87f2f9907892145))
(k 7 12 0x9403151d05f8e015a1b66048c745425224930bb097ab80865430740c92ab8455712603565ec20e3a47c0d6fa1adf71c94759c44984bc1b338ee455c01801d4dc8d8a9b901f939e15b948c830ac1ec3ba3e3a2a920580386d5d1e0c17e38ab471780a36af2a06c5f2b1210adc488d88a212f95af11c42dd5b836ae2ad5c3b212f6127)))
(br 92
(br 167
(k 7 11 0x2180e9ffa1b0803d494020e118a8e82b012f1f70d6330411b92e3808e80f1f15490260e038a9380be66740be678ec415c6c5f3bb2a22088c11846ca9d0b4ad884aa0a74bc47b2b207e9458450cea058a4c8bd5432a25c975f3af61434d)
(br 77
(k 7 12 0x4a3ae909c250d1b0341592898081b27571bb62c716202116c674bc328d804144e3090c612180898380d88c04364ed330e917d1f701afa921ee0dc6229983601991ecec0a0086c3c9c10cac044c540df183b1b022361a086f61d91a28ebe807450229223218089825c443408cb8c23ee2602e90519d2f513ab36207a87dc3da8ce82b2ece94282b3b261452f4d)
(br 59
(k 8 12 0x1fc5e3ee4902bb39286824639861c5e30ab80898158089830958092a8afa9a13e0d25274863e1e10e0d1f4901d0c0d06a570d13256702b2505179242f272683759c2a4d7d4909a225e1a05712b2612250c4c07044f8cc1a4a268547c069280a3e0684c1d9c179347c3ea85fc61272684d9709cfe44c1d1414936442a3e8d5150f0d10e7f328fb87735a89626b0727051b7b)
(k 6 11 0x1b209f655c9a1d8721d1f1505213250fb223e8e9d81527069347c4d0983b3807faa2170f3b91048342a2047dc6b6e8d6a24e29051b))))
(br 182
(br 130
(br 96
(k 7 11 0x1869d0b91d1303a272b5e65a5405f197f8d21080f2c352e8597e902068043ff55a04272c3ec01a22093dcb01ad20e8284e06be240021fab0fec2c1f7820043f820fb199d1a40be08dc1f65f76024091d13af61)
(k 8 12 0xb80741a3ff965fa1fe7b47ee463205e00a849cbf4dc2f2a1785d860b80113014bc66c41b05fb20fd1ff1565e0e87e97db09a8131782c7ec4f928043ed30bdec06979fec7f20fb879858b8fe69004e08bec74944c5d0039f11f127c47ea03820cc941b090097d97b08128a474250d0504a3a3f8944602261ddde7f20f31282253b0494343513e013f9079b082978cce806d949281171fd8414128e83b1d0763a12f60c2763a3080858309b8e818980a0f908121b812c23ef6012163337032783))
(br 76
(br 117
(k 7 10 0x10cbf21aa740043fdb7686d61ac5c098a47fc0f8ff8becff4bf4a209ceab80d5928829bb4303e1201fe2285010d74cea68090f97e89a860f877ab0f9e87dc2510c7c363d41f13843093d3a4121f4d0fb21)
(k 7 11 0x1fc922490c4921858680a88494578aa19eb481fa035ec3d8a8da881f6571097e847571da991903ee7af62a21832701a128e8ff87fa0180437251ff57006ae4d2fb054972383b7f364ce4a3aaf060341201ab018df37be0a9c6409b520292770662e9f256fb04d014901ace15253f59d0041d67002059fc2624091d15004091d4d4313))
(br 64
(br 95
(k 6 10 0x34140d025fc0243fc69a0f906919383e049e837c3e67e440a0521f24a1a3ee2c9d2090fcea68512fd272f)
(k 7 11 0x1a2601a920a0686e4a262888c9c2f1286c250d435ab0597b7d84a068124e360087ca29d2fdf0020d4912835051b01f1f79d2f6b17c70cf52490a91d1b3d08d0e0d8e9241a0a004121d25075fc0d0e81a0189231303203004063fe5fa3d8f636a2124091b190183e0f84bdc187b891ee648c9c5423099e3232700406037d3c6a22c918010687f647480d4433322b9d2f4d))
(br 52
(k 7 11 0x921380b492ac9d5c42156a223274de30ad0f50d123967f1f700c808689a48fe9b3a0147dc3d01702a121eb024a3a260744d2406f54540042d2436ae025fc849e0c0b10812d2490892122455a4f406803091d151300601954d43)
(k 7 11 0x91cb3f8bc04c5ede772719fc5e166a3ee084065e9a2c84e17a6f19c6139a8b8f63d8ff8f66fb170fd4eca8002b9051dc71f7002238ec08987f238327b0f8d8a80b47571093c186e13a89640d01d9787d9e9087a058987a0ea044c3ec550ccb0ecbc014765eae35922779692139d89)))))
(br 192
(br 52
(br 96
(k 7 10 0x14849e85ca5868281f0d1486f10e2815230499624f5a40322a2400ca803956f4908a0d212931401748520645954d2f19c4d0a89a123f20e8bc286e41d816f2052a9a12060181782f1c2b4d951fd017952b2f5010d225256ac977205a68013d3283a960fe5a48a7709810713)
(k 8 12 0x1187a8bf1400406454d2f0375606c148a166d109be28b7819382e27c6248148c849e8295cb7c239f1f706c52490d0534819f8c6d4b2b80a483a0b864249400b68648c4c49269bc2e4c801a7aaec4a882503c48c8063585c25195d592f9d0f4096e47411dc8b91b0d32828fb81d0acde46284df02124a7f13065332b2e77d3228b78051b0f5012de0390bf93801228025ba28580c9c198516f1b65068280601134983))
(br 70
(k 7 10 0x54f40a2f00b010740c540e260e9020a0291405a29e806525e039020626de860285e92114bc81693d00c036f0059ccb033925084c083898190320f720cb59785e9206c0615dad14bc57693d06d2b0115c0c158094e2b2519139d0fb)
(k 7 12 0x278e1144c0b72c52fcf1843e3b697e70c01aed0c810065f722893f1815819b8262e510fd950464e05827720f40f1c0fc972062a368d93f1c180944db71d72124520a6900c32261fb3a02e1ea0b979a85eb204e049a1093f184e09a38264a1fa0183ec13178fb8fe3f500deca49b3a18e0a3ee0124b0226378362e0a2df72137b1bc6395c6c3d4217f5f92783d9)))
(br 52
(br 212
(br 96
(k 7 10 0x93d044dcbe8111501c240cf5a4008ec745ca5868281fe241c3b213d2482f80a4b7815ca81a6978ce3b024151d1f919c3081302323a0e0381bb7d08481889378ca4c06584746199378b83a02c5e541d2681d178b9bc4b4d952f52b0113)
(br 60
(k 7 12 0x741dee4527ad20682825c96570d0e80a4801039e82b8b80868308c83f37d174b0642e123a4a26499645d04403262b6124c57ba1f664baa20358fcf8b08fc809d58521613426161e65ea2f804c1c292b9f12f90b0ee1113ab610117184030fb9249a018044dbec4d04c9abe09ab97c8ae2c47dc924d09af83ee6f00d347f13610f302bc90b87fdbed3e2b200ec3326b3f5192f)
(k 7 11 0x300a132b0149014264a1be843080958de109340e6f61192f0fe2f5900847e4025ec3260878c131bcbcbd4c232264446f0bc260e3e21bec46684bf47fc030741a0a09a1e90aff1984139bc034de3952f51)))
(br 127
(k 7 12 0x179fd8464134bb571961508ff97e88c2e8fc8376fa10540e12ab8c81d00ab9bc8e0c2842c7ec5d49b08ba931343a01236d03fd2501cbcfec936b080eba1281e846674068463a2a17c1d0b610cb8e02474fe6041c6d08a019311caa6876070080123036f43)
(br 147
(k 7 9 0x2844f9d918e8360706cfe0067c8c74044333afe5e3ee06c66de2f491754207c0f3f6320c93f424cae8df3f61be853232bd9f98d8432924b386899511182321146578c038c80eba37d09326f238327)
(k 8 11 0x1b45195e306f421d91574517b119d2671983011438910d844e0073d8143418379ea1b0bbb48128fb82a923a118ba230deba861212486ba2a7a1846f048550cf5a408e578c49832703037f1a88425fb960bade21e304642b2be2683bcb248a6250c11818bd41d8cc6f77450484a1abb3a08c0c5ea134dea2025bd0e8654108295700d34049490ac97e8fe114767a424c92619e54d37a187d3fd2e9923b3d80e3b0890c98060fd0a49b9239199d612f))))
(k 7 12 0x1440197ec84905064bc051342b032fd99d0491d15124fe03270defe06a48281f903cc0664094042b0fe0b333a3ee1c9383828cc8ac0d3401b3a022e5100a1e632de5f62055fc061727a4ad2035bc0393bf81a920a0066413cc802032b5700c03270fe0a15a64747dc1c4c8ac0d34158080a32064560a09036f2f61)))))))
(br 115
(br 92
(br 167
(k 7 11 0x594d312f184042a04a7b611d5b89a174f636deca175545d3dacb8c166c47d4533e072689926584520ade5ea203a922f9904a9d1d1323a314f17a3a2a1e1888b3f11d1463a2a4609c9d1d274c41cbd151549daf308e3ab21883a319be34f2bdd)
(br 77
(k 7 12 0x74129ff64d4556415a58025e07e9a8229788856022f5fc5555841502a763ae907c4d4cbe8046a5747d996107ca4bd141bcd43cc30c887fb543a025b96e6f3d50be2f60b82af7b26a27174028524a5ef6c236a2155840f3502a0209e3ea0a151b2700e1dbea2827aab0807050a938dae80a839583c12586647d4c96f4c2bc1011ddd)
(br 59
(k 7 10 0x1c5ec201597e0aab08083559122aac22a0d644ca2f1bc4880bf8ca4b4917c6a612503d425f821782a8fa938fa6737c6d8645ed44028546c670101c022a939320f3502b3fd55610ff12276158597ba3075ddd)
(k 7 10 0xbcec0e3647463ec9a98494075643c1b4b151f42d80f53b7d9167122157d0524a5e13644379297ad84f6fb05e9f1232b78de50a7ef8bad60a36a21d9362aae899b1350aa9e02838549c154a425a91547c53c13dfc1454746c068c43fc1dbeae81e658356c617d1d67dd))))
(br 72
(br 117
(br 126
(k 7 12 0x75d0ac0c2701e19251d87f80e14928ed76442104a1e190ff0428a1492ae84f1910ea8682443c847c42b0c808bd2781c3fd16066204a9e7f23b0421e0387642bac2264320e22cbe4d93f90ff621e62e4f1b27f23b2135007191f101c849c5e8393c3121030503b5d3d80732177d0b907031b04a0b01a784a279d90878420a53c0ca301f1e507b125191d)
(br 121
(k 7 10 0x1631cb1080bcb109d829439fc7c414858d804164d45e87b08f890928be1585c6f0953e85ec37d0d59920eedf424a160f89c113eae8fa5b03e4991f10d03e2c2bf601c3e1a07d043df4e84851428b78d21b071429e15a841f119073103)
(br 156
(k 8 13 0xa1674bd8e999358ca785faf03dc9bb2244d4748c80d7ec4270685080cfd6647c43e35ac4ad0f7054f1f5114062467c1f11f2128419508683d8daea84060a0d914213b27c0c753c064756dbca44c9bc748057edbe9917c1011df0f3fd13e1e170a49aba078640732df610899193fd01f16da7c1e650ad828cb781f0d9bc420a2fda1bddc3e24f8c942030040e03199927c7fa1e128372206c943574fd4032281e4a22c8806018f8294f1b057b61)
(br 101
(k 7 11 0x1f0504c0418ae8d931a107c74940e9a65c89c6c145c250980842dc90a25b1050d4be26320e02cf6c2590ad050b3d8b85b038980e4a0e828253f5b13a43a0e82e480e052700f1299a1194f)
(k 7 10 0xc11f900cac030f03a161284f045c1d028056fb105c018283988069a0b93217a703adf520709c144c644503e8a16189089f3103005350e8056f612c8586f0ff45818080272a9c0c010c40c4a7ea2f80ff034d1fc3a9e4880662069fc7c8564268d8221b0f8eaa844f98819923fb789fa1211d5b1929)))))
(br 126
(br 147
(k 8 12 0xe80c93874045c270083827018f81dec913090e91350184fcb0a5961ea132320291471d01c3da08a89fc607c1e6031507d40f70b05b1fda72ed5a7a3938d8b92101b2910aec884f35870fbdeb11d833723a4a00e3b46138363a03c3cc0a8d8e84abac3720e94819350f603f6d19381e191db17f182060f6073e28c9ca31d03f9771d25170d44e0e320085d0b3d87fa32034f03a7603210f31)
(k 8 11 0x5c9284fbd8c80f14f4f8a90f1670f311d0cb03153a42a0a81a3802488f6fa2a070150fb126d1bf867d503c467d5084ec3c2f536a45f306794c10c9759c3c42b0703312701c173d8f82a7b244077bab01c7d150f8580e320f4549a06361e853220780bec87dc8e92b48060199f541507f80f898e0818670557fc3e383aa5603c4c41d48ce831019ed9c25699ecff53c0198875340e8d8f63dd1bf9da1d25150f0f6a70303c4363387c49499304ac07a731d50314f2687881c31251d195b))
(br 99
(k 7 12 0x188623a00cc4311103a4a038444f038c98c38543b88f544d0305c2083c4946417231d011306f1b510a816020ba6415d927c390e0a8190ec5c6e1f64369950e3605e1cc6b43f86c341b9100e1b1131615d062220de361aa20c45c188d83c3d084f88804c40c188d864250533e36a20ca7c0e6c8c3322917011d05)
(br 105
(k 7 9 0x300c6c15bc9a2d8036f0506a1181898066f2782888312704627aa03016d0253505032625b0326a261a82e382609bf8056d015626d508c98a7c38062d80c6c032501c368653d6c4f03313d)
(k 7 12 0x10e0423f20a0d9925d5087c81494648ce4aba37e7c993db7d9e856c1d0641404128841b0c83b483203e24a3242075b3d084760ee27e878d9d8ce4a4c904ee0ed21742f9aebdb380efe0f6766b4f268d814b3ce8d6294f0a484956c0c8d636c9473f88415447f0f6761e0048c017f0026a1d250505d19255b1591)))))
(br 182
(br 76
(k 8 12 0xa25e84a0fa3b496e4e07b1b1d1503af6074630616034f00662420bba00801c7311f48708988191d04d0f11d0301134b00c0080d6464019fa8ff942050ffb785b0f49418928ffac8310f8ef7414843b0c44425019e82125084ec07ba1642c06025f601825d5018b61fa32094762f0e00cc42105dd10a310ff0e85f60a07f8de17821fea3c40ffe0a9dbc64c117d8180ce8290764a3a07636037b054f034b642749d203ab4d512f)
(br 88
(k 8 13 0x9ce3cb0841f5270f5a411f653a52166a00cc402cc4d61d9418c3831030ee583187134b0161f5d94485c32c32c45f17b511425fa5101f18291901652028faa8ce80746d45eca16a874642f9e908a206b25e04baa11c3c44a3a161d818ec859a8023b1d05016213508754109d84219251d2f08331af067640bcec878c9c5c928cb49238a8251d04e361f4f978294e058be74270376f3c90b8300b925f607d4b346df29c2fef991ff3103dd)
(br 60
(k 7 11 0x5b91354065e4881de5c8ac8a8cb1a4d6440e8986a1d0b4b051b12103202de5e522581a82b797c3862990079600d34bec42f074079600c238c40c772c354fc476425eb23482e0c03108760fd0b35d9dd)
(k 8 12 0xca35023b79a8c9422e10ac97996019a819356f0f4019e979097e8420032f3d210a9b8ba35170525e0bac82a014bdbcd464276a8050fa3f199bd1503dd233746ee382891c5084d411c0c7b1b15dd270031d488a8872c37cd46ce901a6801cf9f49f5b59212f5103a310bee8d213138d95780763bb8e17413eeead883a27a30fb1505b913d04a3b1d09cc774840ba5fa170e3d6f83))))
(br 192
(k 8 13 0xf78c4b0590fb0f7dda30266a033749c0be39bc3f764098c88c6f00cb67a156eaea86bc17818d2cb17d687a2f448e8034b07a326a258f61fc145cd7643f408f2e440e8284d2c0c948067a5f5f3a0bd65ba352dc07406b20a134b1a8b2d9dd002fa1b508a2dd032740fef9ad6464bcfd41e8d6a3065b81d0509a58a23d2f591442f593505eb2afdd7b096da0086c2f030992f03b93d01b05178e8151b00a16024e1342a1b2b03dde34f)
(br 52
(br 212
(k 7 11 0x50ac978ddcb0067add2f026e28c94203a032959191ff2f612fd1bb96284bab25e0424d592f6151050af8776cd501806191dddcb0191d310634203064023a0a0043a4a02db4c44d2c00b08022e0e82e0203dd0fd49900cf401ae948293f9618f10a724de320b806d5190144a035d512f9d)
(k 7 10 0xba5e4f51369423084d2d9609e5232232844f5d512f59046061197a8028065ea2ba9e28b0ee8a22e8c8060740d77741d074194997584141885402188cb089a58062f500329196e86f4f54ca8ae801109ee4c4ce48cb097ce86b190ff4188183103371f901d134b5b8cb086f3d16ca2118ac883d0e81a580e074ec4efa0947427e5988184f6f701cfc41775743da183))
(br 60
(k 7 11 0x3dd018e3b687f0c4a42d852c0026216c37a3fa1c6f0b350503161356907f488f88060a188a477640ac741d03ddb1cb017356a8a2073200f74ac03a2e021603d91443d354a465bc0b8fc89915858080799015bc6402cc8bd692b03612f)
(k 7 11 0x269bd165e1325e3201f7415ee8182bdd05284dd2b0045c8b378c97cdc7a80632917ba4e01e581d192685f190746a02158640e2cbcbf4338de32b637828de15030069a6f2f51024be8f62b03dd270018ea392775a400caf74258aa2cde5fa6e97d8dea20a0ac04a1158188b2b37a64641580916065f633e8cfe0ac04321581c0e2c9a01465bcbf40363934036f512f61)))))))
(br 117
(br 109
(br 121
(br 155
(k 7 9 0x10dbe8410cdd744393610a1610ad7c4c2b046a1d31f21264ba07e6cac4606aa1844c28af82b1f612101c9951032d02c0cead7c4c0594eb4be920aadfb5e0f8480e2c8faf9086f3307d44219682ba1af370341)
(k 7 15 0x1e61200a48d214e5c0131490eaa609213b0115903808994225c4427d09b83f35d078ac9f3e9b86e5e65ea9d5837a15e91a583ba913c15ebd849e6f420c83b482230d48754f13c2baf37a108cba0f00fa87fbaa786e21e0d795aca481435e6f561b91a589e1f69090427650aa4212b88d592c308641d7a5083c462b595f1303))
(br 126
(k 7 12 0x38148c8f84811c647c25a40a732ebaa2a43c7c1a311103c1d4854c4901310be93227608ebfe320f03c7c01fe5211afac81c08d7cf3c290ff473906e9911056c207fc3d3d646103d3d1d241903fcac0b674494fa70ff8795e2d234b3103174460b8ad545f0480cb4084cc075a19a1406be094145)
(br 96
(br 76
(br 52
(k 7 9 0x76e92840e8a2e8187203098088a530ac0c2eb04ad645d14d83260e698844f5530626e0601e0d0889422283575442916da426e912c0f503b48196e74cb8564209add5c391f0ad921705c6e991ff491119)
(k 8 11 0xf50aeac84ab971821e5d3b5820b558b834cbabaac3e3224c32ea03d64f9e2cbe40f707c845573958924b05aacbe43fbaae3cab0f9087dac8ba15e080329c44ac3ec15e0869570f8caac0081cacfec108faac7f5544c8ac3ec5f21a472210d4f101e1a3d8f9829b2b1fd2d9d076030a40369190893c556bfe0996ed2069cab82b0cba86215aca843d240191524452105c851907b481909391fbb))
(br 132
(k 6 9 0x224581876618187a9b87c210bff8d76560ec531e2ddfcb757551ac5b8cf2e28e52326544572a018dc4b15bf8800d3dcdc647fcb6bce901ea6213b2dc0ce95100892135b8594921114f)
(k 8 12 0x16c440b6266611af4500411311553cc52b8a4072dd04cc020acc4b207049a727cdcc68444a35e061d8112d390c11153008984f11030343e4f0994100a28962900818172ea641c2accd088d787b81087aaa8aa9e1193d419c100c8a835e098e403114cc22425a3fa1211434551fd042248843ed142c8187896018ec3e42aa9e1d2a629909980cc11d23da29980d047f4e9048a2065ea1d80c4f2c94445743b045140934e37113103a1af114061ca7b8e933913a4ba03512dad)))
(k 8 12 0x4fb275a6a49f0ad3f43fcc40c3aa9abdaa1f0a672450d01dba90a984fd994f9529f2b27c6953370331111140611c0c1a45390220e2f876eab22f89c111dbaa3898193902309414501e232a41fe3262065202b03e74b0b5222280d6524025640e75530c8560f04819c8478785f9c1147a569cab2157ea4930455c93e7071245505d26eb568e26c2020a6927610a282100e1b3341450d0360199914a1079d93e53116100cd5139d8534f1157e951))))
(br 101
(br 130
(k 7 11 0x385087924c444493b08e323b284c411093901c112982232b60c9fc0ea98669c306addcbe0e02261422e1f3b10a39b91483e3549138d816020e89c5694876970a139c80e0e8083a76260115d89104115d9dad1aa4a9850ad87d849d41066020ce756c3c30ab50c1301cb6ba1d9d2d1905)
(br 88
(br 176
(k 7 11 0x594e818a48a4943543ab2025b03feb24150928990a0d44c4e7fa29ccc2513c9050f013530491fdadc99d2d04494929e87f71fcaec149c2f8476c4a1497dfc128ea58960081c1d25cf0fe4537f43051355)
(k 7 11 0x2196826aa28cdd42ea0294285250a39250813d91d173b00f49911281987a4828d8762a9d46c0f8286e02a445ca276289be2e1d644a2a137250fbb7b12cd215ab22203e44ec27be380f59311a453224a1a81e2dad054900e0adb33c864a1d99e0afe142aa3a02817d3250660a76de69626a62a84a7a218a205a675a0b3a92130b))
(k 8 12 0x1f0f6103e4a270901f4911284eca3142eea3552843c94c43a856b241011289872a9b0924612ad18c2254e5549c146901955c739094f401bc75539052702e11c10eefa2f9582c044b0b4c35603f6eed51596ce8778ea6224943e2518b43e2308d45b12220bedfb122b13828c898396e6a9c811611585588b0ea8432d18eaac312260a3aa3543ee26742e8becd551016743c1f12845d47517614912a5dd1861bbad186ac14610e576aa01ce54c55ab3b2757)))
(br 103
(br 130
(br 96
(k 8 12 0x450c94dbf4cc9407928191d0104f0fecea243c0c3b228a72e989140ea40ee3a32568a4cc94198f80d15053dc045130f70ec3345ad894ad7d08330fa08034145104baa10d5112b5e0b42b95e303233418b0322c082660601afe35f0324a87f19a83e07d140f332819993a0ccbabf3121e44f384497ff191ff3abb2d07ea22a0998561903182419527d0866511d86233035dafad05)
(k 6 9 0x22d491c19059d2c4199d2901f4222a08826a0188a833a7a05a01a09ea28012507d420da0a286803331946c33010cc063e0d54c0252022ba039d570551))
(br 186
(br 132
(k 6 10 0x14c7d1406ea32b5e2286c09c3fdaa2a609c3ea6ae189f45153216113a15d478c2c31175f4840f534f3b)
(k 8 13 0x144069a82b0f82e380d88312b1d94477518ac058411075424a2850cec1f5103fc131d01af0b20080227c62c84a0e80f187da79ba56a550c0cc528a3e21929c643012f50564aba0950e86bd045958886c2374869e13dd0d3ac23fa71964289ad88869d1da37df03fc7fd6585ac14565868c3c1b02666c10107443610b03a5243035aeb04be50d854c71a883b2289dad050bdd4fe7))
(br 95
(br 214
(k 6 8 0x1648212ba8165d494310281d7a18b200d6522ea0b23e8a03413d1843ea2806620ec06a61f05afdd)
(br 200
(k 6 9 0x14c08ad8911f129928c92209476a63aa2ac9e8611692ee81e36ca60794ccc9464331dc66a6220cc5a4a3b7d13a5a411f51)
(br 96
(k 7 9 0xad593a807b87daca2c1442dd78d3c0303bad4f0af5a55b087d8781107928ec06eb123aaec2456eae7407f6757c911d245d78cb41f31c7f44f018163a16a540b4f7525cb2bfc607f4ba5a48b0d581f3f120876650a466be114fadaf)
(k 7 9 0x15a9eba6216d4c5b91041af590b6747c643b02b5953251640cf4af01ec2b13515f8c4f13d5f323a83e246aab96ce80cb087b534f7518412a9a453c3c2e9ee8ebd65442d1d46a1d6b4bf402878b6743ad183c56b2c20a4947607c140f31034fdd))))
(br 88
(br 207
(br 167
(k 7 9 0x86291d49d6100564a103759ad0f4301f4e5d03d640ff87a3ee9880f948c8974b458820c81e674e194cd76b50c3be64044107a987d4420959de32298c5742cb8d1c2d9d03fb4e18ae962e3ef970fdd05)
(k 7 11 0x74be86208ac0403e276051b517b0510512b4ba4410743c054c610028780abb5b3a0b41eeafc6a2128020bba002be1d8e8e95175e30052fde34e8be3b088665d05afad430b28c5b00cc8149296dec8b431af8d0407fea482260e8d75a29250a7331b29c04143c0e8f4afc6015bcc7a292bce8be1d432d19))
(k 6 9 0x88add28bd8c2014044145dd03c3e22be8ba36a21618404593d0752b0792917744cba9043b0887a8a989d2d0d525510f0744e354119))
(k 6 9 0x592bd4428865d46a8c8ead551af144ba016a222ea3a54754b6740ac3f7045a07d01592fd4e866a21e1471cfa457561)))))
(br 105
(br 121
(k 7 11 0xc53c420ae871203775895f74f03e9e121bee462284c53d2c0c00e62b95527b4928c72591e27ab0109e9606262789e9603eb120e225d44eae3aa784f56260269e820a312be0f93aa89589142078f74f752145)
(k 7 11 0x9f3927050af1d11cb2eb4602938ea08814273aa2f19fd3c4c2287d434e90420d80dbd541421450361f01828668aae4ea22293c691080aa0e8e0672634600e62ee4fba0035e2657002031322403af056f00f03c0cc5a4032e5a42b40ebd7c312105172d2228ad3305210d31c160442c8410bac580f7116780533008471dfc1d4b134f43))
(br 121
(br 167
(k 6 11 0x288dc1f0903c19fc6ea6f42621d837a13106e820875e6f4212422646ea2288b9432f9ba084d87e677195507719552183e2c21e079bd098b785b250b49e1f14b34c7709ab07)
(k 8 12 0xb60e049de0f9603ccfe4070921284210914c03c483dc7c42d44836534fcb913b04fa103f7875a11f107c54c0db3fbc2c1681f0f75509112aa6a0ee243b4f7507c0ea10ab435e15684551f916121450b42b53e5041e7281dd6246ad79042883114d38cc4ba8b67437948b451569bc35070d4190921895504487c883282a109027b94e9aa8621e6a188a5d53c0798944d92781e2e16d543baa87b7d081c2aa7819755719fde67bb942532921916125))
(br 130
(k 7 10 0x14c531846e06620a6b60a00c35259d0ee332501942b6aa6232128ae293b0575c8a6a40d6c2d8ae669e5c91eae3045d847c140fce8aa9e2d1482d5d1a85b1955610d5103ff0f70824b72b6096761ea25dc82825a0838a6220cc3dd723e1a015421e62198070198836640682d680184575440886814051d195b2d16d525581b5aa61d85db08d46494ab067560aa103312943)
(k 7 11 0xf87baa81e6a9e4285c0b8f9083242ae83b0807c464fe4a6390707c1987c84142d00e66820f850144bc90388a7a18c211c1c434611c7d4198502484b774450893c648f8331f0521290d)))))))
(br 109
(br 126
(br 132
(k 8 14 0xdb383fc14c6c3e8e221fc86549ed1d4c298bf75603471b070851905a320601feb09568c3c328e3ef60b60f1503c5fb99d5055a37b1f471b0901901a186ce40dab8366d81a584b5312c6e3c2baf6acbe0d83623034b95044bd531244606422a7a11c3c41f01ea8e360d83ef6ce1201f34d4a382d7b10da464240c7607b0f1f0185b01a38a347691b091fc3634a183d95a98f6061b4707151d11c3394c3c42ba3af42f98973d15e9e6526e3a1e2069615c8e761853dcb247034931)
(br 107
(k 7 11 0x10c4300c9201a1e080d472bd0c3d84910e885910060aec8d8ea38124c88219e51d03c5d2b6143550060e0f97c41f0a7562a0e0f8c8495a568a824f4bd024840883e121e8e1a048428a02df41e77220543c496056157b9d264f6aa0a97656860e0155b570f101e3e190181e0b1509102b615818ba994993a562a0e8e049a733dedf49d0f3b911d2d)
(k 8 11 0x54de8560e0651c0ca3d482b87d1c65ec242b2fab4575e823954b15049e8234e8852c11ea44719090ac1ce4c4071521d87881ce55c5118a58620783e321215471d0420d8051c219103b9101a38e8a82a87b86424090ae1e22b8398819c9384897c0483c40e5a07aaa38e8a8ca1d11cb524bd32820a380e6206d508e0ad58f63e1e239ec642400752120f10f11cce728788c8eaa815a183808e191656f414c547400c2abe21e1909472d395b)))
(br 121
(br 132
(br 151
(k 7 10 0x1c49109d84f75688425a40b02d5dad971088a180196afde87611069bd839c8c8113901da54c0453dca20e592f60ed2362f80ed22a65c440d5c1da9804531b1f4a6132a6a2864aa646c4649034b)
(k 7 12 0x190d8480e0113001430d8480e15c6ca69262221180889a19256c07c646c0afe56116bd8ca186e461213d941157009a95085630cc83abb483730de85d110c8461ed852a3a6e1e24ca7c32125840f33d93f415d7e48af3e9e6f42966206023031084a450c310e46c3909a981206ae0d922a62101d119b87893f4251034b3b))
(k 7 12 0xe1588c44a2299b8111bde8421e20c8ac1cc41b918482321124512395150dc0e511d0a155450af491122b2ad82aa1908ec109d91416908a9040d8a87827f18d81907289695a150dc250c2acc93210ebcde84990731034b690044303006124324888490575e863a8a1b64606077a686118e83a0e83af6863bc542d372303090742f878a482d0f123014b13))
(br 125
(br 99
(k 7 12 0x288a201ea8617cefa0161e202ea76053330ce1a32860e3b274c2394af2b0f133a18ce17ecac3c48c044c27d04ac1435f32396bcdd0c169435eae14f32169bbe83c43d40dcb43c4a4c4642927ccc4fbd83f34fae8daba881e0789581e292729ca7e22b2303c2b14eea2d370f1310103)
(k 7 12 0x9816b24aa8e2a0e00c07a3898090216604c53fb08b4e44713190a4d2cf01dfdc3b1035240878b4a7b8996116a38a848011d83f30fcdec640ce411c0c24071f51c044c1de8e4606019a46c01d48be0ca3bd811f0e65b2d2360e2aae2880f81431a4ea92450159683caa86b607c0e3b4375159100c2390247430113026da511020113434565))
(k 8 13 0xb60244427018aada43011365024a201011c3fdec1d542ddb1185a0bf6f6c28e122a650456e006460254888481fe0068e36220323e648d846068e120030ff0efd919d3477b1fdde691d92a22360e2aae0251c150543e8b192f916e565baacbe40f013ca325b9587dac811155b9327b07c5c24b7048555eec090380e04a38888e090103fc22238497615d1c64560e2a5a15c056e24cba991100e4232120235a08e785619570715af4375))))
(br 119
(br 103
(k 8 14 0x2ba1c0b4ee3ad2188740c2523ad8572e80cc44e0bba16819d855a1daeee854b41407cb77516576900f3b0856e0c9e4415ebd0c114f40557832700ed7c19e8b61d43130896f436ef3b28009bc74b400988281a13ac2526380cf4c418f0606878b38e8089a585b09474919d6702d871f0171b453d03e4a05d4cee455c0f4947491db0f43ddb043af65115b2115c0dab92cf46ec1819832d03d06763a02d2bdd251fc456c1f05723533b911575)
(br 105
(br 97
(k 6 8 0xb1dd114f4091451405c82a2ae0a1dc033d4500b320155c4c048c3d4050aeaada01ddc0367dd31)
(br 121
(k 7 11 0x1b0917cc4890e863c48c404c4a19084a5f3b81e22deaab60c457891bee555a44f928db23e7c9411070305b6f0392ea82203188bd892501107af2f41107894309004378ee0f5e22c4a18a67703b8caab78ee0f124a3a260219589450af723616c840444c5d6b810711411211dc224507894375)
(k 7 10 0x43050c5a40441d195b4355001af4314487cf1e02812b66e82473ee8198d18750716c0e3a8b65783c0a18c812226d9b6ce12cf886190708f541215c8c4a00b5e27c1e232aade863a15dfc19d5e04078943750113)))
(br 96
(k 6 12 0x70a9683a04a2a071d57131d44b05b06122a064ba9313abe57c115d54ad2b88b2eeac200e5c19158e9681204d3dd5acb04d5dd6241cf40d1883b18c08a41281c64b4742d3d6f)
(k 8 13 0x4e84f0e5110644aa8b41cae7b22034311314c62df0e048a8310dcea0d1e0078898eab81f1e4a3b86c063b8398b083a6f0a83a0305606c22085606320e5a7a961281c120a85751112ae2a364e08aae6595c1c44ab8a8d81d530ec6c2986d5d062a65876ae0e4a7aea1478a832ba3c6c150ae9755033768f4bc1839688f15d0772292501104c18a8039949864832b072d3ddd))))
(br 107
(br 96
(br 130
(k 7 10 0x1f425d5b1101e6a0075381131041f723a4a10226b91d1881e203c6bd5c40aa9a8456c0c06ddc533d85abafa0f3b2b407b0a045a3a4a0645a0ca0cc82a1305a5fb1319c1070ba410f50eb0416838766415ad034b)
(br 151
(k 7 11 0x41dc8565507b081d5700fbb83ad2d042122641c0d2c10dcb150603f7c5625f0c030d81f8c2881d7556653c2b064073fb156ae0881eb6ee65840ec375209cb2b83e1b03c552769ee5c8465d079dd680cabd395a572b078975)
(br 165
(k 8 13 0x1740884e068404e042b5761022138189c12a401f6a26645d00732321753d13427ea728ac15aea860405f7c7f5ca00e0664032b6106456a189c15515d8a2dc182155143be6bc5812e42601cca7856e495c121f62b502064089aac4a08a9811568157064578240cc881bbad6114c0600eac0381994f0accb0fe606a4ab0fe606642522d6c4ba8063d8642b033f91d84b615684a4b1d532d)
(k 7 12 0xf85a28910f3b06c660baeb13423a958121d19035c35da261c16065bfd523a1e4a1582c12509888125cc8a4740c4507c243b0f87c84a07c4a1e126603e12063b14c5cd78b513824a3a0d0b64a3b03e121d2d81f29081d04aa88a5db8cedd43b8a1ab7d4b078bb451237676eac20d616309d485140b085855a0aee474941b878ebca6b3baf17))))
(br 132
(k 8 13 0xa8ae4f0481707a8580d1420f66e4173b0330661a7cc8204befde0eae03c6652c3d4546c06cfaae2a920baa20997ec57a7198915d02296c829210efb9098c819b7faea8abc4aa819d98301dd58e94c3c2b3bc3cef224ce9c6e48a98c83a332110629898c80e898ec567fa1e2a29a8456098c83b0802cdf643d7208353572b071d49b8cd5d061e261994a7928197d08942913b03f63fd1429fa6e9e3090861a15314c2921192506e83c90304a3210337320ad5d84a119030731)
(br 129
(k 6 9 0x4fe30b1b0091f1841c84b4168386a9e1553c16e7b2c1ddcb6031c90b9aa7879d81907a7866422255c891683d68ae2b8b642aac2112420ca7aa8314f0f3525)
(br 99
(k 8 11 0x56ac05e683322a132fa07150f5031b15a1a8664302aa831b212350830f1b232aa263a9e06506264b8d4420644c755447945f41307c10af2e8f13cde3a210f612503b018eaa877550aade1e0ee3f3191bb781d08190189e210fd983032060e62018840481a08372500d145680df4362aa203b211d08587660cad2b4cc068f62a7709b0ae8ee12069042603d775dc741913b82560647c45e61d9903072d)
(br 105
(k 7 12 0x78065723a4a1e0171bea76f158c8e8992a0f189e0170f1dd92502f8e4f044075e63061028a3783d40c6c06c5c508b9bc0e322210336de13277a103b78c819881d212b8090e8b8ae1d07d9075bc10807d9573bc66de3b7203a4232c746ade09838c8416f518907414e263a325fa514f2555)
(k 7 10 0x6580f161571b185241063b722955057b914aaa0ebc395742e2b55056ae419087b09281d2509483092107d5765a88270eab82107e3c7f71d0f091f45d11ad83151039ead10227cf2bc039d0aeeeb60c56a05ec104ac0f7c1d5557072d))))))
(br 127
(br 155
(k 6 9 0x2e5580769d0c0a18771d25550ab071a9125582baf814f1d4309e66039a836c4838569e3a4a820b84f114928417112aca181074375)
(k 8 13 0x850a188c241e206438a1530b2833720c642efa3a4a13c040dea6078114219552090659166543d3c7494478767c082554f41928eb783a3109f77c08ea18381a58120701806012df024ba78816f0b20fc8678d048321878d3a117eda657d38caaa7d58e9280ec0a19244f4b20c821d4db0487d384a829e6f074120f5602ee1569ec731128840942c0e12d513c0eea02189422b25174235510d061ede1325dab31070311))
(k 6 12 0x16c3a9882a838a14f75314b0300e62258e82e475541d020a983d64774f1c2242b64a1381ea812782ddc93c03aec4a1908424f497545))))))))
(br 96
(br 111
(br 82
(br 130
(br 182
(br 167
(k 7 11 0x2165442135ba68160597c5f1da5ee167e60442ca9971b15132290b09b82ed134de5424f42f808549b9739a27330088242d48f82821290ab408f8e0bb46f2a125e0f454e1dc82b2ed23e8b90ae699c7c0a4e4dc24845c85403de1f128242c17b8082f7012047c481a9090242a821c2c371d4e699a152ffed0bc962cdbecbdc2f70937951d)
(k 7 13 0x3f51b848699f487a9370bd04140897848f825908681bbeaa464351f1d0d25fbb06c3b562f8c98613ceec37952ff184fec1f642a559b661603e823ff0d2141f06ca8a42484bc940907ee2204ef85e0911bddd8cd0f9987a7d048a87a1f04888585e09213b04c5e0a413ab5fb02726029bd990b8216069521102c383fb6159858ad130680dbbcb5f1901))
(br 127
(k 7 13 0x701c115d016220f884e0a0f268a04f856e4750e270507190bc5f059e87d371d02c1b859184818850f33059cc10f717b8872f70ee5ee03e0d5803d7b8490e22092a9569ff91e1dcf2f52f76d02a43ccbd5a70222172605ef570e17987ec2c114c8dfe0e9359d5a3f6da461dc2cbe1b902ab7706f5a670f70bc947ec0b2f8c3870587bcc8870e8aa0419c753d41dc1372f71901)
(br 147
(k 8 12 0x4633c960e4e08c7e1c7d06cfa27c6cfa82f21d82a0f26005dccf1a8a8c83b7d17c043b9f231d0cc49409022fb999020f735202c6c0d80e3d032e0197c408d99a0617733e0e50e0e24e550e364e0464c0b43918523bd3a6464047b0163f67b9310f5a323e5e07b515d0f6250b231b1020f308a88258ef79321e64cb3838fa4a5ca1c339ff8cf5a3f63e320994f902e7c6d047b0fd90e360fd889181def2643cc1fb6719790d)
(br 167
(k 7 10 0x12b72701646b74d042465e1b86e1bbccc8520d8cdad740dcc9741bd6a64642f82cfcc5f0f90d918a8420b2f8993d8586e421baf91849e86e012e8a91507c1f0bde7c549f3741790fc049c8043f37bb0121602454e409370f52300199538029f2f715191d)
(k 7 11 0x1f0b45748ce0659c04343e88a391f1d01b39151e47d38d0236168a7a1ec6c111ec1f2677d79032fa3c867e3258ca08386b480597c7d5a320f8fa851f50af3325d1f40b1f17c4217f8361fc30443e1f6167b268a00e5f450080dca8588c988c240641c5f018506c0fc042c42460a42c4200af8c928f22f852990b19110d2f)))))
(br 109
(br 133
(k 5 8 0x100401150dc97276708be8722103797011c889783a10a96110b0e8110b470113)
(br 198
(k 8 12 0xe902a3e13998371d0903428134503a2ae90444e47030f3a47d5b895a50903012260bc7c12067d45370b1d2ea2f16e3e0dc74240ca409a2ba4045b4f4109e84adc0dac369e8474f907c8827c83d1cda063a4a83a270259e8e164e95256078a1422676b6d1301004017502111092f001bd19c1e11cf150173a1190a1f2a33d8e1499c3d4dc846b1b8161eadf08c440b0f47090339)
(br 211
(k 7 11 0x3a43a3e908270a0982700d1c54b7244fa2a761e0228afa074542f4500edc7c4500d1c08dec0c7424dc2c74ba88a5e5b84a9b8e848194803090bd14548fdbb585bba8231503178f885204ab0b1d03d40f50b47030939)
(k 8 13 0x2103a2a061e74b580fcb819d20e96f2e072a4889e62f1f212901e364887fa42d5766e1f43d4ecbc0713450b01e2a0f889c82f4f90799c33e548e1e264846c947d31b405c29b8168e2224ae59ece2604c1907b232652a1e3fe6e07a6098e44411c0ce59c24022d6293d1c818725e359b408808242c4d142934c8a160442cf4338a40c090f1d0da8711eac042280858980108ba85ff05e61f52461100b0f4709033915af7))))
(br 158
(br 133
(k 7 10 0xd81133d4bb8f641071ec4d95b686a4b0fc451c338cebee2a4efa056030a1c888560457dc7e416307fe1f242052568200bb9c92978819717c2f83876a6e41ee152c85ad6306411b1a7d530a4b889b9c64b0fc45b40d87d1ee158d0e1e625d0ac687675f72705)
(br 121
(k 6 11 0xc5403cd7dccc27ec9f352662b1f4501b198ae9c0bc7c0b3307cafb9b89d14a40701de3088f86c1107750cf0888ea51423ea46c540ce41580c54772701)
(k 7 12 0xc0a846720108c966e061d978e82a592679e3ea587d4fbd918e80dcca4c462a1bc28ed8c498a903089b998c6378509f3ff7b3b2f050178f9b86e4a07c0c54023a03a2aea052664a2f9d97c883b013bcfa25d1e2a36c60a9212df4411b08236729111e021b0e4691c9dc88855ff19c960565c23850f31b008cecf258d41c4fa146c9743998c954c99ec9f0f3072f055f727)))
(br 151
(br 97
(br 32
(k 6 9 0x630724bcf0b01ad2872acdfead0b470f6098708e121600ebe756c60987e06bd9186e3f3d84b4c4807e3036630f3d00fc603e78d212720087e4ce1b2eb7)
(k 8 11 0x25c010d8f60f5600986f6da0380407d380e56a50f30fc885b300c0f5ef6164a90a7d1181e24c397630021b0bdd267b07ab00e72016d06b1200a1e7872ec600f565f25592a175e36876850fc85aaecc44d98c60bafb510a016d004990f300c0ef61f90b224059763c38fd7f10a91b0f01e3f20385ee021b93a70630f19c8c0431b38fc8230f90312c07b1bfe8d9f8632ff83e4367603132320ef602cc61fdb50fec02b1bfaf18feb764382f0c43ddaac34daaad8c6918c140f93b0bb3a51ff))
(br 127
(k 8 12 0xb00ed21a059e83f207870ab36956173f7200c7616073d0643481878030fa5091d06d8f5f1572a55af8e32b6d1d0769e606ba66f561936c380907d8e81a094702f360f195b68ec2c0403806b4110081eac8f6380203528ff90e0b15b6aab2ac2c751e1f623c091d030fc83a7b27c813534bc26e17d1fc647c191e872f9ff8011f9ec8eb4110440f090f312859d802c78252b0be32f43a02c7822167fe00c0e01cfad6d63)
(br 133
(k 6 8 0x858840669c8e36104acf61ed04641c31878c65487d382221319f8fcb48428fc8960ec60649467088fc9b8634b0971f93f116d05)
(br 121
(k 7 12 0x46110b1b39016560200bcd3e4bdcadb476022f812163b0f00f97d04858be07c8581902c8cfcf1c05be85ee12423fe024842304844095f317b8587d9b91e5f0be560e8797b82ba917f240f90397be780e960d83e48f03c2c975fa9230887b190227e7b230843a1e1272060e89e63603b57729756c18221f4ec63090f2a41087cbe8b3c709022fa090fb370b0471b2f87aab4090b3969)
(k 7 12 0x1bd012d30e05ae43e090039e3511828371f9118b98307c2c02119c8122317b9bd281f2f70f031d01fc90f05ee6e17b878460248dec17fc8c7c2ecb8481e94e40c0f01b931f92e81bc90fa701f230b0443cc1b4b3f04b7d0304b3f33b1b08c7c0ef60ac64880f0460fb37078f8ce02063a148ad47be91e38e5c2c7c8f0c90f3e3971b056349)))))
(br 95
(k 7 9 0x2f47c0ec63e81e0713df247cbc1d828e8178f833039f03ecd6b1c83a2801b583c7cee18d3e1f603c299f031ff37093d00ce48285c9bb486e0ace3e428e43f267250fa3e2330ad9c0519070d)
(br 165
(br 60
(k 7 10 0x932f0ec7493159ec141d8e5a426c12d6da1f99dce40cf47b064258ca38e50463064e4bc6d7d2e4c60c6ba5625bdb68286887190242cab036b58c0d0e82cc68e3b0ce1a17985eb361dd539e4bc10101f11f92f70fd812635d6b6d13)
(k 7 11 0x178f88012f0458c1439072d21ece40c24f431b580657ce258c1463239b4044c9725d8c08865a51c12dc6c60a38d8c4db40c979c8683b1c804747b0506d2b0114aea15819c836a2ba8954bc09321206d67a071b3f05b404ad4a0050eda17b8187a097b0f7124ca9734c92b636b1319c772097b8056317baea64f63382fc1012b0de1))
(k 7 12 0x10e634890e23c158f340326337215b61c044c008d25f0043e0987373ddd8d23207e4dc02c607e49711056d0d21c1f1d80c6d051d0bd478f82b19221d018c60a920147436c782b6d1d096db0e02260fc8048e390c615808983f211056d0d9d)))))))
(br 130
(br 52
(br 86
(k 6 9 0x67b9268e8010d7487ab703272049212e3c74110d006161b008340e4e0a1e806120240c8a0e0380937031d05eb260af8c1242d9e565ee09c10113)
(br 70
(k 7 13 0x740181c0242b58cc2c3b1d0361f118442c34144502809953f9981e03bd86406d64e0e9020f9181fdc9ae044434450761e0d2303c8a0d113d690063b5d102363b3f01a05ef12641953f99832d69f21d81fa999ac932e9d83603b98f064d6499758277020b3e024dc46932e893950372c09813f112f03a1e690320e011827feab284030f81090b02423017f13)
(br 78
(k 7 11 0x3a6506b480d32dc8ec1402834370184d08250d028c97801170064c09a113034027f3a48a160242c0c1ad14f4b76506b491e1d016363cb38692a0b358fe0b332705004359ea28340b8f8811f13ae4fcc14119c804d6125e7e0741ae041c35a432c08331d06c78690d27050212f928689a6b450194f97c7e3c4e00e7ee414bc08c121695031341)
(k 7 12 0x2f82c24f40dd342474b70471e3a2e59c4201c746b1b0b0d050668a0303305790080c8c799300d748f10972fe11eb9052e516a403cd0b094f25ca28b9050481afa085c82bf8454d116e4e61ddd858a13b5fc12f0f4078184801864cf1f0217d680802197f07a0601004118250401048781d48a1450240c2f7398ee0f6101c10b13))))
(br 182
(br 70
(k 8 12 0x34121a41082cdc1fb19056b1f07ad20e89829730cc6e16210a464bc947f6080a29027042c110cc145232020261c3a3d013a60fdc247c4023342c423f65e760bc840e82a3702d213829372f950f43a2e4520a5e1ff9530229090b03074876581a2308adc2c14048080c9c02c8c04250edfc244c08848263042f1c3711250fe2107c70424ec2a4a91f0085c78a92a47c3b098085c081f19929520ff017f052f0fb)
(br 66
(br 117
(k 8 12 0x478e70201a5216006010fd6af8019ffd485c797f873811ce3c7f404d3d49404d3d4047ec4f55d00b14a7add9b8292501f680f8849d8124a1d8f8ee0d3bcac3b1f01c1610ff720ec021600c16a43b00c021f05ad8f1cc163f81ae7416a42c7f60421034ed1b82d687f05a9072098592839170f89d8fe1d8142c0705843ec0fca81601caa4803a9b909412008c95295038100c4a10902061201295f9)
(k 7 10 0x210fcce5342414848e8ca10868039635902b9438f80425204ec7411928685828309f4947412a6e0a9350352160612185fc3504af82f7c102423521618464478fe985fc2f72041161a90b0fb0be32148061d810b5f90113))
(k 6 8 0x4787f5cced182e6b34f10ff960e8347ad20dc442cfed8405c0817c62543a0601a1d3fb810b9d0a47f27735f9)))
(br 192
(br 22
(k 8 12 0x5c09722700702b90be300c00e06542e7417c149185849e8523a0be0b0d4901b0b0d8104225bc869482801ca97c0507d142d2422d4dc8f207c140e040c816364a1e8461206525e0c81c038242c0c4d640584874e9338168a14852be6064e0e8b91985b28420d858682804949281f0307f291b4f9066f20a79464811481cf828d6b91fca514bc06e134216670c8160e01c81090b031389)
(br 70
(k 6 9 0x19c356e032702d9e036161a46b7050943335a2866058f8fe9f20064b1e0d80e067c14bc0687a9944e659e86bbb0340ecb02d20c8320e0481216690313)
(k 7 13 0x1d24501d697f9723fb865c9726b03e3272044e0340d80c9d978ee4140242c09b9030ced61382838983a358480d0b0161b1e35c083a06c2c36e4143fc781a3f82c0822dce08b945a900a0617cee517342cbc190ca320e08b52090b031359032d60189817b580e27023282669c3b92f903c86c0b480a0d2f08f0b0313e1c5)))
(k 7 12 0x3a47c0205ff5ac75ce19cc0c9c2742e3c6543b2e0473359386523089cee414026e40c08c98acad3387ec8c044c5bf08ca0dc70651d07c221b02d2008d611828f846064e0451408c242c0c230113c5074b7019383a229e835a406a7cadc0cd947c1a0123102ca871e43444140910e0b23011389))))
(br 90
(br 92
(k 7 12 0x6b23c54427182705afcd98b5e50b97ce38425917c81087e6805afb83cec9c2119868ab27638980bc710b5d981e138b84e13990bf27f51ff6be36101a06e38062a21cd21c1a0ea46742a06bca49c61acf63dcc9fc8380f3b150e3990d792709c6543e39027f9d1389)
(br 62
(k 7 12 0x21c1b8e179882d60e0a41e264cb7c1d319f828a80bc700b3d1123c059f88a878638f6582c4e7409cbf71c0389ced584e09cebf8cb63138cb3d138384e0f023325d034164603414d20193a08c6336cc272fd0b0f3f104e06e5b184eda0bf5679a270b3f150d27a27795f789)
(k 8 13 0x10205e3817c08a405273f910800c2e06cc2f1ac9eef1e5463ca831afbca83f95f71ff85948060d80c0217033a3f9cc09dcc542c3d2189005c0e3ca80be3caddb8c810587f431ca831afb8ffc2ca40b815f99d1a4160b3170b04e1eef1c2f069967a420bf342105868bb87059fc4e748710e732cce60f44f6776162f8e1cc5d8ff83ff3a167e2a178342f3d215f9611cc09dfdcc0ff9f9cc2c543d21890f)))
(br 66
(br 132
(k 8 13 0x23178b80808c74ac045463194670af2404c79e11004bc1c63488633b170ca663712a440af207094918f8ea445524790462f13039e40479252247b35f0817e144bc8149b9ae2485140f118022e3052bde08c044cac54f40338a66d3e41f9e112b155b814858084208858a83f6f5e0385c549766dbe00f2805d49d804de940f9b81c059b8160f1baf98189505cf98095816916be14d)
(br 92
(br 109
(k 8 11 0x1ac0e540fb31ecc2c0b11e02264a83a450b7d0ac0cbfc0bf28de60e5147d4012cd142cac010044c453388af65d7d0786e5d036baf037a51f45f94044048afa032b00d7d930010fb0f085f4066ed6c21943d4521719452f64b885ac035f4848f0acd72e06c20e45356790340d7d2102a562dc126ed6072a1d82e2b453a48a82008ec3c056564424958ec74110d7d0128a528ac044c1bf282af62eb5829152b030be1)
(k 7 10 0x528a8d6790d0741701074890b091134afe26014cfc202812ced63c8cc05df71daf34048a9a508d5256022a17845e3650486d170cf9e2f2b0107138f03a06009780102bc868120b8562a0226521946c0d01195220d0ffd060d036bc11899d67007c229244ec541dc881b050d7949))
(br 127
(br 52
(k 7 11 0x74121e760a9090b4d0230b0931874540c19f7d05829319cc6320e03ace4a074540c630e8a911c78745454859b534043380c6731bd8ce63194100c32059b407041cac00868060580a680b31a083b58408edd9fc0263c6b4d45182560218202563ada6081e092561e782021d80415e0838e85892290db660382560958cc250901b58f6317)
(br 62
(k 6 9 0x713404ac068b837c152f28671f91ba4c321b8161a1ed6c2009df37a509a6e5633a945c0fc804dc030fe60b9f89b8095e0800d34ddac00a69583b18c243725df170fe1)
(k 8 11 0xfe5f02f761615860bf98fc4045e547f204e6be0080300958e8581b81804ac2f2bc24a83182c04ac54950583c4804b947e4022e0385e3f1012b0123f2031340417076b0030e7f1420e1f906e566b030ac042f8401002562a395ac31979583c487d8048377c7f400a6b58c60685602ce00e54548085a686337024091ddf03a06074bdc04ac57840071d8c7f0581104858c6257f0fb15890f)))
(br 117
(k 8 13 0x78ac1097d056a0f17e118dac5abc884a42fa541c2bca515e41ac1a1ec207c480b3fd794909e8b5950ac0ccdcaed5120292bb50b0292bb55faf79490361f12805047f058d6b947da805f78ce051e02c16e48947b5a08381495e0ad5e7341cf2832d60040b4502c0caf040ad3f1e160b80101e095cada9d21f4661f6b254b70b254010bcd1fc5b87daec2ebcad1504217483401ca81ab70b034091f21e10f4d)
(k 7 11 0x2bd34394253474159121e2a07a944107b5849e83182fbf842bd8ccfc64bb901c67cf25b58631125948105e46c871aed59c3425811150f0b12ed51207c1b3b15252562a7923c5ebd8d242e52c2a160684b9500ed61f6c78e119ac039581a1d17c1054b71741af00d792bb5cd05)))))
(br 50
(br 70
(br 154
(k 6 8 0x16e0907e221a498ba3f5b50f45d13750340113034122e85e097b3f92741070820f2f0bc3407b481e5e753d21)
(br 170
(k 7 11 0x9131387b826ed5f30b151080587b9384c0a93812790dc54f426d27e48824349e89c260e07fe9c69046c64e43812160481646c6267e348833b0e6166329270c60b3f08f944cfd45400a47ca93769fa83d110ec5f7292f3f79b5002999bbc8f20dde4ec9c3c842768a7a1375)
(k 7 12 0x3a838c102e6dd454f402bc854005e40e0a0081c549c3cba9e80e1b3203f2f015d5e524071d5e4f4008a81c228166c7ef24e660024e2a204bc1117d780d6918c14ad2fb57929004319283a062a72446022a1021f2e3c90881e6812f0713)))
(br 86
(k 7 11 0x99584ed61349c267eb50833585ed524c723ed44c00c08f4418ba4baf0807cf0481a115b828790d87d24cf27750cf2775992dd9e195240127750c6925b93829f863999349c67c781a9267938284099cc117010ca018107cf132b04c138f00b9e048340e04adc5f1c9c134d6baf)
(br 154
(k 6 10 0x4cb7049381e7b0c868610f5a82f5f2ac273d8fb480a3f0baf170138f13a08277b75070ea7a0bebf348405d7816262bc2c1fd7909792a91754d)
(k 7 12 0x9adf750796fca178f24e1305e729a7e0980e8a899343c009e8023916e3e169aebc204c038244ebf0403898452f4d0bf8504cd0f6764e04898122f13a68049eb481226108421f65fc21e0989a26826be8fc85e02268f9bd7e08010f8284c130902705af2f41e50260fbe104c130909edc215a97b080b0d0090d1e94b481a0dc84a4749142c429a5e09a12b70b27af3f17))))
(br 154
(br 70
(k 7 10 0x5b82434848c6221a0c61a0a06f380218c44344e74082f722052739c04b3a08682f00da504ea7a0c6eae75d3d867c9016065e0941130700ec6b71741f0f2f0245e1a009410fb693a8450fb2f3d21)
(br 86
(k 7 10 0x23ed40b8fed44c43a3c9b8e4bc0f39d78409c08ea338960e271e4b84f3974fe3938269b5e23c1fbc7086e41c7720e27c2824789c04e82cf9b8e4db500525a0801a0cfe39349c0ba682e0e156029a00812060e82275e08a2e7a270810713e1751fd)
(k 7 10 0x19426012075e4e0d1c21f6e75a81b7b0c8028d87a827951fd0baf170cd8f12b5e4e167384eeaf623c8e263d2bc9c0c1c02c3c9503af25cbc45558af010b2540c4c9548ba8952543d7855ed30248af64b80f5e19503e74d07573d9b085e03c343ecea19b8e9bcfc239d344d1fdaf21)))
(k 7 11 0x589842073059f8a89937843c1312a0be14d751a43996e162a4e012162a2604efe04c7fc7ee11827b42c54421e1387a130710bac488f130e53402a489c261384c1c0518c9c090244602261e8048ff9bbb44c7f0580c2363270f1589b5)))))))
(br 113
(br 82
(br 151
(br 147
(br 97
(br 99
(k 5 6 0x5a805afb8d81f0c13dcfabee36209eca5ed0795)
(br 90
(k 6 10 0x32f8c2ff17cd68659fdd6a7836a907876be9b976942ffaa46ced7d0f85d93077b02cbb61a79f8ad2edc72e92690f35f7)
(k 8 11 0xafad07deda53d836ab01ce4348389e3fa5d07d436b7278c2ff1b2c17dc5f32e9e074f701c0f703a5da59613e5d26b7742ef680ea90d81e1903fd3e9f2648da7d93e990f3a701ee1e607e6ad12104fee5d3cfcab658365b03afb83fb974f7b5501eece3b54e7b14c1b92320d9f41a1e60983c4807ff6836530fe48c8ed7b0ba73920e1c85c783dbe83e1fe0fe48c8b60d3e8fa361e62081e7327b0797cf)))
(br 90
(k 7 12 0x64619fa9047e4a907f953dec30443f21a1e03dde07984df4dc1faceaed28322303fc3c1f0380e27dec332c962983f3ad0321c7f2ad0f34909be90a1a30d3d3abaf62a49ee7fe124be24aeced689dcd0f7334139d0b13dc07f72e740d4f73ff12e1fc83624aa7f63faddb0d7dc2487d4feeb53c4ee68531f90d4b3f)
(k 8 14 0x1961f90d0f67ea0e06811530da4cb8c9078f2f40e649b56c11bdbb40f81ce4773642e489103e4b769e3c64c28683e08ad8340f72b65d1e3ea47d49f83b7d07e4341de9f32e22b6075d5f154222306d2c03fb536aa03a584d87c8967e6fa2c8d91bd81f3f307c973f3ad4794e5d0af1f66478fa5d97ad1b49030c9a72e8d99c412bb243c1dbd9185303e78a7195507d556568a7574e1d894ab6483ae829d4c94accf86ae0fd8602462632c6c778e3c97b19104539b2b070d1d)))
(k 7 12 0x5f7d01215a7a4a3b06bd1041da43ff0481c09039c82f9a43c24659d95abe65b4be81c4f72b60d7a07113d0317a07930443ef6c19057a1e0953dd06bd0395ad8270f003ca9386be8360700f951b29ca515979839e81a5849371c817b87fa4d5b1ca514a3a35371c949ba0d5f91))
(br 147
(br 158
(k 8 14 0x2b214044fcd4c361f9ed81836ea00f6c1908adf78088d818115b0446dd71c11278f61fa880499113f326c02112b7d490f60614eef2b011dcd132362b4290a4287981f127cad8eb0bb632077b647b8da599c06fb43f21ee3e23386e96060f67e63f6706cce4f916c7c407b796678aabee2fbb2e243b038665ce476bd8960cedd3c2e1829c7fb6be7964942be9387b159447b158f8837db158c80cd39ec3ce149c7b15944db1283ebde7786e4a56323a196a23604b9b9935113f0d)
(br 165
(k 8 12 0x158561a428fe4df2ea647e40fdb58391b0f8d39ee4c564e09e9413e17f78e8989e6cac0493013ecc42792ef9b5395ae88877d38f638c769d3c32574fdc07fa7d83bde3a9776e9cef36dde7797af1952efcb3bd5217e4a7dcd95898be4f8ae0faa5b8fbc0987c59332efa7026ae563a1a15a15da9f00c3e2be607f9ec3e207f6bd66215ef0e8d3e17898ff85d2b0beee3c37b264555f317cab0a7189d3a7897214271fe5f3a78b2719)
(br 179
(k 7 12 0x3cd63e1b8ac940f2e81d0f36d74dc0c0d01a7ead63f201f033f56b152060685b3f75d1b92958b6069ba1406428fbd85b0fbd8b609be9bd28c93209e7c7e61f7b1ec11e380f3137da5372ea88312646e92ea032e803312d8625313036ad1f90dcbab692092be351f90d3f11104ef9b0261e09ca407899be58820753cdcfaef1f93f01)
(br 193
(k 7 10 0xe81dcb0d0198975064d415808e898751fb03336560064c561f92ed384606d4422ba17c447e4fe2c1100c0311cd04a3f2510c86908850d4ec3c079f8ac04030fd74440f0fc8643401156ad3511130ab4f72fb948022607d4d41ee962580601dbcb274f)
(k 7 10 0x29857b608ad87c111303e5b11cd2143e1a4981f2481958061e0fc3c2f317a85ea8217acd95808031d87eea7850f07e360353e43625855d510ad1f2daf8db5f706e143e4e0f85fa7250d004350e92898c8619f9a899310324dd41a2ac9624d69896cad0d5d114f)))))
(br 127
(br 117
(k 7 12 0x16c09111d85f4592835111d84a52bee0ec2d135a9e13ec1feb60301f929332501393cecc9ef16be27b90a033a8d44ebee52021d654b35ec48d4291c97a6242220434e1ff4f72c84f0f513b9f0e4ab138068f88c9caf8ec1f50acbb121095c190ad7625be444bae38ea09ab1107)
(k 7 10 0x115b04855a3d2a78fa110ec221208cec224988cfa1147014d0ec020b7966222004ac967c5e8456c2a4fcc5495ede58087b3707400e5a153f4330eae9592b385380c9827a7193bd267b0441189358e5769453a6c5fdb19182ce02112b07))
(br 133
(k 6 9 0x7009780c87f974660ed30a2d80ed2222f81e54419a0839aa5827e49e4d4a4079bc986974f108421fbc9b8f207395f2f25)
(br 145
(br 167
(k 8 13 0x7a59ba190903c499908c1e6e220052c4b03d9a2e9b892568e221985e1751d34448414978560f2509a02d06bb5a9222419060f490331f50f1d4b4fc905d29250741da70cc333f0e89abfe82973e008240fccd74940fd7776a44d16c4f9a3aa53524459c19853daabcdc021fe960524b33a72f79012cccbdd75ac992e85f394493c4b2719a70d6bb4a004e4d204466bfe794b2b07)
(k 7 12 0x4d11074ce21830cc0719c2a0b482549024e56c1d8453c07e663f223078ba564b3e0fc2b0cd39287e76f2002be7219e689c1cbc4d1269e29a68a537676b0ce7ea711813f72f6cdc022e89a6e234a760c852492b2575))
(k 8 11 0x1c03909d82cb1cdc85921ad2c1c0c0f25052ba96c9d9c18e7e6ef033d19c7652c59383811078671f475b03e8e0603d42242088060ff889b94a670c8fa3baa69c808e3fe6e969a5b0bc21093b07601c0d2c03ee83da4f4dd4184b71a0c3d3c330ccdc56ce17dd4ef0307c56faf2924a3a2548e0fa3bba33693b03e2f84bb49987a78ea6ebebc82b5b672507e75790ea9a793703c7579891d47c333a8bab66ebe85f4b8e33369c90f4f3b4991))))))
(br 90
(br 88
(br 132
(k 8 12 0xc33e81f0de187c47d44b8503cba01d530a2f98de1e58284b0304b14e487929e805267330f2517444e48785cee4444a7b8ba0f0bac9128e620224d8b8feb995b6a224478c152407f70c5c0142c52d61b97626944497c9cc733282d127f60d6ba5f36a4981fd01170ce020311c4402947242e761f875a0940e660ba373101c6f534a0f1105c17498054fd37a51123f370f01037852f9002250f265ca2d894dd9f0d46ac459cd945d045ac731fd0b448044dcbe5ac0b1fdc3e313)
(br 62
(br 147
(k 7 12 0x1307df3e8ccc8d6a5932e9fa87e23f70fc43f56b03e110ddf370fd408cc9f8ae879ca28cc9322e0640d862886ef8490f32e8df728c81b5a083fad585f0fab2c34ffeec3fb826befde32c9c3b490cb5f7296b4dc4df4148d87ee1e08bc869fd8ba0757dd5b3fe01a5d5f7290f92f93f)
(k 7 12 0xa4f40ea5988035f454039881a59396c0794150866790703310f2820b878fc352c1482e5d38c2e1e772214a24c41f8b852170f0a4f217110d492f142073100e2203a586829251d83645a449112df3960a21e4a1be72eb4ec07001c90397c8583586be009424a8b2913))
(br 72
(k 7 9 0x1e1a828b448be41bb367e0f731fd052133f264821faebfc806a0ef891156523b055d3f0fbb01402cd9d89605b91a41777829881e3f09504890942a7e9ea02f7948029f8fc8250fc14fdc3c3419133fb)
(br 182
(k 8 12 0x4c52a10fcec7d455898583eab20bcc0ddf01ef96133f3fb02e034bc0b06b484f7cdc1302812869784c0ac79829b97980a3103dc34fdc7f5cc17987fc0eeb44f7c07fe0a1b962399647ad133f3fbc30131f5df01a290a6843f3b1f505ce83b1ff0ecfd4029b9fc4809ce8587d6ec029dae40531017c602a7b898d22f05e920a13ef0144902c7bae43f1137d04b14929789c15690fdc2e0627fe3fae33f10a4fc147f70a27e2dfe3130d735f9)
(k 6 9 0x148c40f2c4e01a96069492978277d01b151f90d036e41b8b988e68b290515ae6bb0a513161cc14df5fe313)))))
(br 94
(br 62
(k 7 13 0x310d22e1a1046e7e2138dc5c141fa83b3f5e5187264101fe41548ff87ef8c32307fc3cfc41e4dd041bef8fdc3c5c1454270352c0d690c41a5c81a5fa0af212c1eeb90165fa520a2a7f22244c2484d9766099720a87be581ee2e5fa0aae01427660dc2e6b412fd8b)
(k 7 11 0x131fc8ab980b2b9242e57dc572c14bf66196e6951504d5eec09867b7c97f828b87e2028b97ec592a1a435cc4a9961d8667e2fe217735f95f701395b30262f76ae1e05e2c398a8fe5165fa0149c0cf28b22e26258b20af2349fc8463484c37c97f93c44f51fd05178bc355))
(br 70
(k 8 13 0x48c59484e0aa48a41913050053389ab8d2cb2107ee3f50ff8fc7e20a2a1e0bc2a52044bd240ee44f21549138075f70fc44f5a40ab2c9c0233a2fd3f8b29064034fc45acf21549050fd4a65ab4feae08c1e5d0c82ce94b16276a0a5e43d01ee0a4e6914b962602a44a45469098a6743d2155061afbbc8c34fe5c5828039d819e525213d0056ff0fbca9ee420ee444cb8df415e524c33fb8c731fd8ddca4200eba37a58b1375)
(k 6 10 0x144e2c80b3a094bc0b1652138478fa82c9502ca57e416743c13a8b053f35948df172290a43e454fcd60a5f36a03fb2ff158f04b4f112c427f65fe4e8fedc93a8b17c84b9d0b25e058b2ff2955))))
(br 74
(br 132
(br 88
(k 7 12 0x109dd28752206f4a173b0373d030dc45a4c4a112c5d3132ca4ac94310c455c91f502fbb0a36c041bddcb0502e2b010561711470093702d280a02009261701d74451c2c508ad3cc0918908171147830029e6179084a8e520194452856ba6222338140f51fc9491c498de945611cbdca62f5602ca17f4115d2b05fa7e1539207115d17a05db08824bd2f37a58913)
(k 7 12 0x9425929581fb38851b808b87a87c250c32eb7cad82f953291c044a2656520c5a4420ce110445d1c3d4e4269a0c8b537a516c023392958074f86da7ca7f2c04191e4fc072eb5ee8281b6560a320e00ace56a5011327009213b1c8044769eecb37211ac6ed22925024010ac967c6d8c81fe56a507133d89))
(br 72
(k 8 12 0x1bad213e101405a717c82887b9782b1f9743dc14bfc1302a941507e5421a7e0140d6a00cb742be57c2520a44c07b8081e62e0a4e064018ccc8019885426052b4f504c290500c1b150324e0b320a86206098a49427052b410ec0d149281a48948a84e0a87b94a1f92e9d82fd1fdcd9042f95d290508e520664a3f2ca267f4e9e029251c9784c04e0a66c543df0c74145c0509815028187b89c034ae1958028543dc0c03dc16549c028b86615411f4170542682663f2a51da7a3)
(br 62
(br 202
(k 7 12 0x293c857118a88e0985f2be1ee0211050269a4aa0d2404d1c134f32f911e0c0a84d3cc05950165c13472fd29e10265f212854d2134f30d24a04819ba2a00f74140d12414465d3c1280f741dbc9784609c52ce79dd051a4248a7741454250280ace348460a2a1ea09c7b96179ba0a533e348925e0cf962ecba48288942a51389)
(br 192
(k 7 9 0xe82959ac4d1a40a521792a5f0549e105c2597c940a56258a4d224854492587a8533e0b2e9e0285e561284e0a15a705435a48287a80a17814a67e2402e5e624a390a92a03719a72fd8905a3)
(k 7 12 0x1d817292509ce40b9d8a14882e3a92075247ad24a157d0a719044a90ccbddad74370dcbcacc40c0e4be94a31ba84110ac9806250a8cd384a15094225e56b60ac052a9d448980082be84408c9a84148884c66240883a03261b8cd19462e02805490bdc052fd29370a4220a40c291d0882e681484c053cd2e014bf6568c17a7c2252130920a029480e2f132fd892bc1)))
(br 192
(br 22
(k 7 11 0x294f03cb1384e049484b064a4c40c0e57d240929252f0a40102c721380af84a138740407f8967c0ca4bc4c2f85e3a9e1882b1d130bcbe008e94e68be3e85456098b8ed18321780a84153e8153f3c75082abb5a00817b62bad81b9896c3e32012f5f492541ee0c4532e9e33eee8ca727c2665958fc04037374e3fcf15892705)
(k 8 13 0x5181e5803492f02a9a07625259a0a8ca3a9e0a9ba3b46d217815030edc8004c42a1ee061da307e4d65182f010f708f1a70fcdf664013104f9e5196bad0349050029201dc803490563b73c2a300102d68663f0b8e8bc12ca9e002070cc96b4647e02465ac0c8bc94ae244c146629606448c4e469258a84cbb07b8be401a153e3c8053e664625491dac2f134f32cb30f74bd183201c64026e8ad3879dd3f1745b196b890527))
(k 6 11 0xcb0ad11892683a9149668651d4f690163a0235a0fc8e86a78760a8d84465d682a1606920a44822094f13046064b1ba9e24c3b23dd890527)))))
(br 66
(br 132
(br 88
(k 7 11 0x244ca050940bb61d978ba3726cac1367e23f567376b0b867372e8362e0a22920223f602208268ff889b8784a0701bd80f31038ec33f2808b806199281e220524497cd9f8809582208828fe5208ee75a7f156ad943fa8112f0fb3789a513)
(k 8 14 0x5072b8f131480bca9c82b95134d0648bcd6c670500af3be6e02b6c5fcb4a08811372104535ac0443d4111f051704491178456c790b8f21711051295a484fb778087605210643902d28ac1c0ee3c84f41945e0205173c8d62d8144a5673212902ee5106b614823064a56420ee443eed84415e52408a480108a39c801cb046771e269b5e0641c1bd2864224215a62220bd6c4a1d894cc1798889080af29204472d2848112b25213d89))
(br 127
(br 62
(k 5 8 0xec0231d571e0e0ea794a1822fc20ba7d0823150dd3c0bdb78202565183f70f4f171d05)
(k 8 13 0x304e38a4290841d4f5f2f07e4178b81493e6c04ac75420a0bc13c2a335806561f6013be2e024849a6e0945cd61a269585415a3106178243ec842b120181f52f978e8d61709004efc7abd83b0bc9413be2f429e1e11c2427828fe52471d2b4e31d084bd7c0bc0406560271c474f0158f278e82878fe8358d61f63ea738f02e1f6160ec7412fe6d27442bf675e05dc28927d0803c48c8ed89a528c3fa2e127093d7c13d9407051902b464f394f6ed89a509e3fae102a0a3ba3171d55))
(br 147
(br 103
(k 7 10 0x18173101f19036bad09fc64b1e41f172f5f0bc278b854175f5d5085697a799c2a061e178620b9d8ce2d8a85d7d74670ade4ad1503af23c358c8465c08959ad9cf22e8ac54a117b5)
(k 7 11 0x15cb1d1540ff384d6bb5ebe02afe4b1d2917d5e508782a8e8250f2ad0ef8abca2e6b4f10a974b16b9e2f16bc24f975f0ac30482560e3225cac440c158560d1979017314b4f0a8ed180a8e85ebe520a87d82e158e856065daf0462a2b50823150153b29171d3848fc727afaa829041ef311481829c1112bb5cd))
(k 7 11 0x134f407268a84fad0d8229a0731134523a01e9e09cb2aad87903a069e962f9c80ba414f03314b1ce68e151af84427a59464f5f13c51a08849ebe01fe56f36a524a1a0be4a82036b4be1e14da84a2fa2406d6a7878395faf2102d57d3c9504a30be4a3b4f0f1703a17c34cc06820ec7400cac9e57d1d39884a110db579492f))))
(br 50
(br 94
(br 62
(k 7 11 0x9839783126fbc6e06658e8462a0c40c441401a0974017253cce4d0f6b007391129e088acba0e265e1de2b2600e762aba2b99c08d38a8782d2801f2292760bf22922925024e400abb1c0e265e0026f821b878c7cf254bc9c03e795c0f975d0265e571d0517)
(k 7 11 0x593046932f513d769404c1c74075d29c130a8381607050304c372541e64e6e95c74ba0a2f821281cf204c0a3a02374c426150bd5ba15050302466098140c4f5d6b0bc04c1b480e04808981f039757c4a9792bba4e01f7474145d0448814aece4d0c9895d15022ba9e268ba2a015753e9426d9975ac04c0b2a3fa09c05c795b30fdc4f502b4e6f73f7835d170f))
(br 70
(br 154
(k 6 9 0x7b5a2701405a52e87d9f813030149d043309d3c27098167c05670f0260533ab8229e209741ed4050443b910282d9b888371105674901cf40703c04152def4a0f37111375)
(br 170
(k 7 11 0x4d3c3d2104e0a2a028220a82899f8155d00bad07ba48f44e7f5e1c8542ad753c4c26cfc549d549100e5e72690a85d071301c27a48885503dc8c9c5416d4024ecf4089d84d88a799cc5244f808ed8166c7eaa7075d06595d6c1392426702209ab4f371375)
(k 7 10 0x3a82a1892b49e8cb150ce03a7d8a8c4149c1787f19905b505b778882ba806250287b8028440c840513622eace17815e4c524270150527ab2d60ca43385494670a8182a4d9053c047b14eeaba4104e3bc14ceea0211c10713)))
(k 8 13 0x250f00e4e0a02f28052901d0f25179d40a93c23a81424baabc5c250181575ac0a80e6b05270f2629212866b62e8283f92bc181949220880d1d340356c0a032904b061d4951d223a9742e0a93c25613c4c2a89abcafcd248679fd79387e9e0a24893c20284d3dd409ce44884763afba0d06bd256c260044c1def36a160f749007cfaf270aa7fee34f052b04c0a0289cfc050989ebc09e2e7e0b6a2489c134f756b6d)))
(br 154
(br 62
(k 8 15 0x4e948271e4daf0924d47014271fc21795c08e395c142b89817cf2b82c7d180a130220ace5184411691744c1e2469478b67501814a4574900e4e1c80d36bc49029ba80d265d1e0a9e0153c0531ecc12845a4720300c16bc2cae15c0e260182c780b2b46098290f9658284abd488220a9e0684c0c977740dd25d444159c02272053f5932080a135d07898fd0ec260523d9c8f070ec220309a68138f4f0146904414078889a785d1307891fd)
(k 8 12 0x619cc1e47826279512f069e35e1380284d1c09a7b98fe9f8262709c27053faf09c49e10b956f189a7bab6806293384e0a0248405670f04c2501b48392709b3807271242719030509c26050bc0a4202cf99c3c028182612273f0fb026055d01c0a13030f426120141c9ebc038280a01444846388831cdd6c44159d24089081cf415838339b904ac1e0201f25b673711137589))
(k 7 10 0x2633c962a0a27855cc0a85a3c1500ce4272a0542c6782c782a0a82ca87da8061309c14150980672054f51a472051747ee2a1eaa0a80a9e06e26054f04e0a2a1e02226054f002260e046260a1da460a1e2b6a0e42b9a0ba233b32fb4549c9b01fb40101c7683828ca7a82a4da79f89aa8051e8e55d13070142f33248e5093d210114931028115d0445e0937134f7589)))))))
(br 109
(br 82
(br 132
(br 119
(k 7 13 0xf108e37a50903db3c984ee8675b0ba0ff9b8030f90a0e67e103f863fef68e12325b807fcde94ba8e122211a3c8e06f4a8e120381f15878a38e80897670043fc1b0ec8c238f80dec24538c8ac1c071e4ba1e4035da92b471115)
(k 7 11 0xe9973a4520575626032a02b950113146dc2c850a464e9018a67666358890814cac4c050e14d1e47130b04422d66ba6e761d85606d629213d01581909881581908aee8014b01c0587892cce022600842016700fba8e244ac059e6447c06522a2e8a2520101e28fba06e4e9c01a53b1d))
(br 117
(br 167
(k 7 11 0x6b6eb48840d94c44a4690b26e4203c441188a6e232a08909c8483ea0b02e3c4b0b3530380d59568b2a06e221242263740202ea4ec1be6a42c45244f808ece40b164e442522542c42962f40e321488b498866c367869a90bb7)
(k 8 12 0x3a4135b8588ab76904c0583524268a05f48393b022de8abb5a0381a221c884ec109e81aa23788a28e9ab0fa9d203a285822a7eb240f2ed27480e8a3b2133156160c9c83f248d2864dc450395892211c8f8722104f3ccf08402720784c2ecc0890dee6802450d0ff610070b1332c010589a290ad2016233a2ac16232a7203e3233851d9ba1499a285201e653370f9cde81c4484240c87d4e41d9ccb872e90526601459527))
(br 167
(k 7 12 0x254db03858092a69109e81219858666da89481e6da8852cd11cde94072b02c2b95a7011d082bd3328db8079712e54150fc2484bd11c47045532e3dbd05d2f5ee5cac1c54a92b8972395839893212b521e7e0dc3c57108cbd849c803c3c5a55c091d9968a4b4f71a4967b114cf692595838450f1258548a952b6560e1b8690ba90dc39197b09471ddd)
(br 127
(k 5 9 0x8419c9ca6663a08434162a0e8484709138fa6712a47a713cc8e561e23a02b7)
(k 8 11 0x851ba8a15791b0668a0eadc7e2a091f92dc23bd848f81d0d1c8150551eb44e090562a3bba0e18974b7330078eec89d8e83a0c8442a8e120d2408ec89d8911d15024e56e4e1e055bad20beec20fad69d89e4437485142a093d33cdd6924884011e7751475f4450a801dec1f2a1ed9c1f0f07c651c24e4153e9960f845012b0ca387882a0c88a56720e3a042ba8a01e2cb450102b078f8670797bd2948a8e88a1b8ac2ec7ef3261b879d8f6798569dd915b)))))
(br 74
(br 132
(br 94
(k 7 11 0x312f7035d054515d00ea6192765b151b08e260e8a80c98261519a713c1b00b06ac1cadc6c13010b02a6e7482a72a26b5301f090a9c8c9e45c2ad2a0226e90690b148a8e85b1105e260201ff2e47bd15392b)
(br 46
(k 8 13 0x896e1307ce6a41d8e66d74392d804bdc13024e4dc39288a9619c8c826119c8080c849c8122380899bf2806424e47c691c838160c4fabe642533b0c1ab390ae47ab11c2c4c045c0a908266e0f83ad31b9d844a433adba5941087457745b0121ea813b01302225b94a123e0a77a3e1b07947a928888a9c902151448e2601e28ebd533c9c809f8d2189084c08c08041bc98a64fd170dd7424e5ac008985413749780113004522a3a2d847130101b47a95e8bac10715392b)
(k 7 11 0x26f4a03a39099bd280e299d82a130117e50dcbd930021308c9d984f724ecd7a73767e00c7213370e4262e936b054b72f0522a3a0a96f3e0540207cf2eef53e4b711392b0d21956c520198909e96e1d80633cec5211538f73c90978374529f27e760ad52022606cfc292b151d4f)))
(br 92
(br 124
(k 6 9 0x76416bb70ec4c0188b2a7213010e43914a99e4421c9ac0c44bc089c85931ecc0403111365)
(k 8 12 0x13cc1ee15975427f601ab92f11b3013931180814cbcfe4cba20473666e220042708a5e6e0626a25f2018cf14a9a844500807b8886a054c1d8454c8a42121f9323f529799ac012b0961488988950f51337032f0a414a2b2801130560206963bc21c84c0d03f6d6a7930274e0185f29f29f6b5d114066e018b300cbe5ad7403229ba888a0302ffab95130112a21391488ab7109672e160d112f61))
(br 72
(br 117
(k 7 15 0x296b0322a0872210843d450a280ca49e7e0180756236088a6f03206d6822844cd2089c86611213f1fd044411fa28222e88c37c8a4bfcac6b4153ac8196f044e41c291c8539e409fc93d440c4a8a4bfe843dc9514a8c9f6a6592a1ea4894826512de468c29044523b5090a7d69d2149c83f4c9c8a40ac4672a602334527)
(k 7 10 0x769628f743907dac0fa28577505a4a30753c6b6eb48330a8047472dd27030a12ea2854f46e9f82a992ea869d4a3a022121d8113b74e56c00cf4027e13e84741da906547da00e8a01a898e294751c8107b93eac040304806093f1165cd13))
(br 62
(k 7 10 0x2dc4fcb032d96e5e2dc0c9112c748eb7690e439950d6676e5e1ea13d9a1596e7ed2065b0191bb09580a4c40caf04248e53dc03298e6f439a13f2f110b6031d0490fb599865c148e4bf654be8c72e18dc2e0c80fba50cd1d385e560acba19036b1474f820087201530e40c470b3f13)
(br 192
(k 8 12 0x721c87514075769ea303cb2dc724e2dc3fc9651806336b004acde8a5e1c9adba1c9adba1ae04bfd3e4ad2dc9cdd1d0f50e40ad3eed1b480ad39ac7e41c8c82aa667228741c2b1ca322b36cff0c2f51f88fc566e76d3872d48cb5818060480dac033f0251c1f9538ac74044ccb3340722896570300d68244b1d1300c009f85d140fa2a8418948187b9d24b148a2010162932a99bccd16b4bc1ce382600e583e010a9ca28011d4b1449e0a2de3f032f90a25fecdbb29275f9)
(k 6 9 0x2a5b8e4dd009bb3e6e8e4472c0c045242d961144eca11395b16e6ebe87a81a396ea7c861dd11690cca501a881e202ed022cb521448e0211cd13))))))
(br 66
(br 132
(br 119
(br 94
(k 5 9 0x2d42dc12f75f765bb2d8a1f63ea089e40aa38ec221f6fe0251c110fb056b6b7bb0b)
(k 8 12 0x3e2e0531ff37a516e951f171fddf012320c96e54849bd28020a838ceab058f8bf280f4981e2e12d601ca911155b95832011531ff370be629190abdef82a5101c643da896e338a42464034bca0168e21096b14eb719008543f1112baf14409038a8a92ecd81ea6e065ec2a42444df7c010c8090137e5a500985c7052120f8c29537534f314c5fe1eca63e0137e51707b930781e2e5d096b02a5b00a7d82a0e0a8bab64a91d7a02be61ce0b1bc79cd83215df39c166be5532be1))
(k 7 10 0x2b0acdc440c76044764203016951102d2a760226072a98b859df4806058a81715f09fd0e0ec22023281858982a3c8526b533b0561665056b6d62903213d015b3b28246599656ce02260072cce00a38058fc883777818a37b1f09291500414f95461629173b1d))
(br 117
(br 167
(k 8 14 0x1024f0fb0198443ee07849e03eeac52c21e27852c2aa0cd146b11024a6bc842b0a504384bfc3dc3faaa1b872292bb5950a4a32599a8a1f62547f4810dc5622288dceecc15d587d843c4a8fe9855456a292c14d6986ed875e1b86fc20cf284997a316e6e1f10735ac0a4951149315b8493d452bb50b03d42287ab08164b14916bcb7330520f6f158080587a9b80987aabcddbcd62b11e7)
(br 153
(k 6 8 0x8822420dc775608858089829851d902c11756c17102420b6f0f113905c428be08011310be81f174145)
(k 8 12 0xc8390dc2e94336a1ee4c0087dac64fd419c114b262b076399301e705ba70e4175222010f3a48a2bc7a167613c8416225581d87d98e90f490b044aa0c4443c84450421ea7611e7615d0e90f3a4b745410b3a41f453a43c4f20d79080089b78175fce1ac840f90aa8e90b3a4843c14d596e130b07c1a43cec23c9d32a2ac4dfc2289adc2ed4cc2d88872760dc2099bd9824117df02c130bcd04cce70130b1087ce0889580b136f45a1)))
(k 8 12 0x3d42d2c420334b490b451d02931288f4023ab7032998052c7477889cf3818453d00f150b02aaa52651d0aa3a08849cad8015b8114565330ce115b04516844a8561602b72dc960f092175e57f38dae70f73341e11c2cdb5e088239bcf66ca064a817010b108450b15e8a420167a1e2006bd1c8a1139053e7111a62e039aca12048560201ede2b0103066b64080b3819aab9e9403efa8c5c568a19ccc079e84805f28b86d4a82d3e441cd2b014b1d13)))
(br 130
(br 78
(k 7 12 0x2734801930048d42260bce43106b4833288189a08225b8e49c0d5bb4942411308a4204435a411391420601132faf0720606adda4115b08c4c2300c641904e1c83584fee9c4112d5a3487bf0e1d097aa85b84c07bd6b1c410187a9cd997c96e1d1c8211421272225e3295223112884602275e1c84c0d2810f5639b81d987213175ac131440c13a1370f71426ec21de1e7)
(k 6 9 0xab02c3ef85763f82ebc00226289c97d7ca867bfa78807238583b2bc2099a40c939c8770d541559c22b6194744739030960604403867ee707456275509c011daf136d))
(br 50
(br 94
(br 132
(k 7 11 0x573900422162dc2cb7396100211c100c027937950e41f1be3e1e0082a774e29d527601370b0249d8eadc2c4996f8200824decc0fb4de9cb089208edf2b36780898760ed4c3601ab00e2a094701c3e01c73995171a426001c3f8fda2f2ac509396b)
(k 7 11 0x4f6109ec34a018072a0185e7f2c2138745f040a8048a4e0541c023a17818672283212721304c0dac690244c4aa2978ba0859abc2c0245ecc1daf69c504f8eaf9501669dd0a216952f610f1a47205239a50a4722f2a0440c0748d2849975bb583b22a7b8720e91170b2fb5))
(br 86
(k 5 7 0x5b80f1ddcb2ddac0c491c8493d1cb5ad81548ecb5e566b13)
(br 78
(br 154
(k 7 12 0x3f003d4fc2cd3c2618f50f04e3fa0f83f39348481f9b2e8feb7849e3487e42c2aa0110b9fb4b0da84e0e49e545b8196eba09aded4b73f0b05f561f1f909224887c7e12475bb4d781ee4c370fe13904495011375)
(br 186
(k 6 9 0x104bc2843b5f8241130c21d69042761c938760913076bfe1d0fb48fe8782609da82782098dd076941e51a4261088a7494222bf6aab51a4a121af2f3f)
(k 8 11 0x13c1ea6e1e0873c5ba7858e5d40dc4c372f3b46ed21e152733605b248e2d8323e725ee10826b70b16c0209393775e10392f372a816c64e5ec27826b7e10b00911e13937750dc284bc110e6a5d4df843f7c190e55794550840207a85902008443d4e5d426c04ade3d4095b87d9bba9cb080589ba87414b497a78b70b06e5e42024210588ba8bce400c2ab7370b074a4b73969af3f)))
(k 6 10 0x725e1cba81ed20eda7940342d24570351da417396b0ea720555da400c2c8b9623a483a752548e06722b91da6bc39348d37a00cc15b6949612b))))
(br 154
(br 86
(k 6 10 0xba2b5a8fc4dce16e598ff2ebd6a5baa818493d1cad827d5aa81209756b3af03410a206113f131fd)
(br 78
(br 34
(k 7 12 0xab0d35766750859e1f555aa8162dc26fe5b85c7875391fc16268e3742f1f0bc089bbad5f08ea1f374febc178fc1f8e750069eb5e61b3210fb007818989ebceb2a1782f3901c4e3c3909a381e1795b5)
(k 7 13 0x7d85f2e1551a409a08489c41030420bad1382dc2cd21ef5786ba1a6b469030390b0e40e549cfebc10f0800c3d4fcbb5a1492d2a4f5fce488e4af2af0c429513750d32e027560a4964e750985882072a3484d1ebed41fcb8c2e83fe1ea6030cda8ea10f3d9b08690f1fc69970fc85545999ade64297e70e4421f75e14f1))
(k 6 9 0x8a2441a8ed23a96ce4951c8952e9c9881802273675e3af0ca82dece3c24d9cb858031139b52bc3ff0aa8b77f0eaa60339b54f1a3)))
(k 8 11 0x4d6f5e16390bdc0ef2d3851e50725ee5d7f90b63b4e9eaaa0581639555a8d20e685225f5e7e0e44cd22ddfcd295532540c0bc3ef84c21a57eebc8408ebf60f50fbe15a8b6b74ad785878371305b9b87b4a54439e10847a92d89add2a161b8420b0de5784010dc44e519af397512a470b1c80b066472a5e1d01d0b4ae1818169516c0672328e4753d5541d1855ec323c8f6a9553186d2950311d5e956192a47b50b0fa3)))))))
(br 107
(br 121
(br 82
(br 165
(k 7 10 0xf2823cbd8ac191508868ba090338215a083aee5681a59c8a6031ecba22a0812079a22844260481cc8a61581adb581949d39ec812b04f9e559fa872253f9056820381a90543315855042b03ad0ee120d0f6568a159ec542b0a8d612073214c27de09040cac0300e9c037b195bdd)
(k 8 13 0xcd0b0683b91292d43b0607d14761987494310311c0f8348849086b078180f0311407536651062d60d4b6f0304aea48fba4a3104a66291c8660bd52062599a08836603c4751f751403e665e8a110d0e4761f45f068f86d144a3e9d9f825cfcf7ba766722f232c3c403c77c1eae0443b535b66026645aa5c3d6c7d17446b60c0f86c943d8d848125d114708ecd1b0a63f2790d4b15))
(br 74
(br 132
(k 8 11 0xd665115ba0481ce4d7020cc13020b8f8aca40ec4b4e5224c2e76498ac74e5ba0654bca0f2a50bbb3f054acdc228bb5b0876130793b3f2fd418099fa2b281248812ca663299e425e048e94a7806529d8033700d9412a994a2b0329094972f0ac521643920ccdc2e4dd3e4371d25037a1a70ed651bd09f83337a5457900c1f101f689450865274e2bc102fa10ca4e9c93a515d4838118f8ba220f3bb52367e09b769c132b1589)
(br 72
(k 6 11 0x6535b340366426311fd3585fe2f80daf3423b58cd1e56d3cc3dcbe6e8ef0c085f20dea2a16548f094807e4744d9400d949d6a1d294f)
(br 62
(k 7 11 0x3735839070a87a84c171f8886b250aa24173587d8c83935838186b070a83d4891120c4eac290472fddd4193c9761170a8594e208534e372b0fc420ee9425f4e104fc457a70f508c489e0346e5f126eb08488941e3125fa2bb087a89e615f13cc289113f79)
(k 7 11 0x3606d84e506088684a5682cec1ea0ed2c129f3221e6247961244610f10f50f31249b088ee80de16689c00ecc3bc30200c0d0ebce782506115e55e241e51409024dc0c4a3a274f6504a033700dac790e4acde00c1dacbfcdd00dac3d40e9283a06071300c9e7903307036b04a81e1278b8408a61bb91d256f6541))))
(br 90
(k 8 12 0xc38114aa81fc5be7f6bf22e6f03fa079fdb98911e6b47f26edd35ddba83f9bb3741e7f6aac23792e3f91ec2a0bfc2dbf0c2101b4214a0852f6f25083dbcfed541d80f94dd0247e1e2a0e732d60e1fdbcba8d635d685407c6682991b9f89ba17e87a87f2aa113f79b5890265db8cec039975062ea5565068a925056644b489d84a81258993217152065492b798879de378fc9401f767e4b2209eeab76c381294f)
(br 70
(br 130
(k 6 9 0xb6ad1119f520f10890203e606ccc40c01e2b63303ad01381cf03c135c8caa826ae3a4a408c4762517207bae43453428a358509bd7942aa0de04520fc43eecd04a90f31032f)
(k 7 13 0x180327a285214a792e48540b65231a1063520f103c12a41e2114985336189b9f9d5e45b26d544ccd8f34eea1884d961884e07041c03ba83c045e5943cd0974452d824f2153faf091793fb5078ab4f03337457929c1dd6ee94049988a092f068ea0c848b607ca175336a4c8b6baaa198245b0ce640d045314c56abb2c3181039975076b))
(br 78
(k 8 12 0xcc0e827847c94a104f4f937608fe9d87b946119452834f08acb5e0269e29251d879f80ad7852c20a605069e7e13c2c0739328fed28184fc6c9476078fc4422a083c7c57b2ab87b7500d04415b668383260424ebc20b7022909af01e9e211caf5e024fe6aeed8485ac1723a4a2781b28d61723a4a5c8c470d5b0d6c0d9504043425e17d041c221a0456c5c86c323a4a05ea1941310365af183420c2ed1870684fee9c1908343c3866b556f)
(k 4 7 0x1f2507cec3dca184cc52561155c8e076b))))))
(br 124
(br 82
(br 151
(k 6 9 0x1e5f479022073353970baaa23088fa074bb9048680fb90820f2edcaa88c03ed769e3607571d)
(br 156
(k 5 9 0x3e3eae4b61f031726f3c82999780e1fbc8681e0d0677b079980f331b0467d7b3b051d)
(k 8 13 0x87012a6790d02eb781828120e5e06806620ec180f0b29807dc97818285e028e9081d8304b2a43c0c74159c1889e4b2143dd4c143e84a164f09cfa960a3a0dc460a1af26984c3a2045db9530ac7414791e7244e1741482a61a0e00682bd31007d9a081c0c4289b533b0f51480f3bd740cc4079292e060f88465d030f7b9052f03c03c98ef0584e9606461525e13a58187828e84d896460af2070d6f33)))
(br 74
(br 92
(k 7 12 0x741b80e376b2f508c827e21ac5c0f4e328052f32a9d585cb797972ca060ca7f75a2942fc2e31d38d84b930d99080500b360e1af26605f2528906e1f77216c0f561790aed6824149acbcca061e5572e179085ebd896111)
(br 72
(k 7 11 0x1519403528ec0865ad2f82451528e9483f26caccc9c652f802818bfcfc743f4c80389b281ee0a664e0142c6f0304e1dab05803bd0282ea2bf27e5204e0a1ee1bccca23841ee162ecb47860bca4194cca6b414858330d18bcaf8a52ff14865334f518e836a500a4fb0fc81d4cf2664f4e3297cbb2f4414f3e1174825f25220956ba9e05fb48233276b)
(k 7 10 0x8c3d4b74f9035a9b0868882826118e80c810940b720d0129e26660244c1a22ca2dc264e0f84c742a138dc1b6f06d3f4420fcbd41f039f883f207a75307e26e6b03334100e661f8883a2a178185e0a8ed582fb9781ccc2a16044112f3f79b5)))
(br 130
(k 8 12 0x76031d3089bc3550c432814cc9c0f8b844cb726160972138beed0411e1aa85db31e4be40d0e83b7217874a4c3c2014790d330344401dcb2d7f3e280f94c444f3f99978f285089882294fb5544d8fc7fed053307ea6221a07c22148ba0fb9330fc1e1f83cccc4bc0c0ed74442a1ac165e0aa1441c502a85050b0d33ad0ed3318978ed550d2e85e1ec20783b03c98822acd82555eda104b921040c41252f0f330ef1d8b633ed55a1511d89)
(k 8 13 0x11c0a9c89ecaaa278543c2ebb554153f0543e2406b381ce72109c55885553c5ce2e00e5e064c83c442087dad407904bab32f069099c2e868399c4b58074cc94763087f47c3dca03e525f206b080e89c6c3e529e1383e1ee3c988791b0880a0f1f29af3f0c24f0459c3c00e9eabaaa3b5844e1e2ed63294e3f5b502bda5d5504c623307cb613510a9f82a1e1040d4f3381ccc13cbc0d45ae240aad4150fa509c3a612083f74f0f17a3bb))))
(br 117
(br 130
(br 147
(br 181
(k 7 12 0x1f0f70d006820f310aa968b99214b903a9094fe30a2c1f5353ff5b00c995500752128a719855b4104fc32a5cd7e42513e156c3e8c01c03cc3d5bf40cc4850d9910b720dad01e6ba208c87fe9e2e614dd6cb422d7c574b9ad48e78b15e24890687cb6b5246503ddfc42928411901b7c883126e5d83316892b1fc347f4f29)
(k 8 13 0x3cec29d085d50a9c282e29ae80f372aec296c850d1b05335171f5105c1e3c9261705c3cd4fc1f24d323679079328553a1007d49b897ef2a53ee64c40c0d2d90a3b530a9ef03315d1106131a314c52b906829252641c9903310f942a93da643e2b6aa1320e548dc5607ccc8198817ff95de62070a03fdac81310c70403a91f1df42628e8df26a855b4102931250524c87986e51f7d498818063e4087542b61e14e14070d006252901c370399310a71f1778e9756c5b1f2d19))
(br 145
(k 8 14 0x1e414d043c942fbd486b990713c0fa91729f73213f3ca35f5cad89f6528206660b60f0a2097aa10b57c07c48e9126b82508756c41104cc771bd094928a71de84990755168c11df134eeda90f28ce58914ee54f22d12925381e60f9e5816fd03ea4a31be1ffb32d9932c45a257dc4ba2e7fcffd3c53b7ecc0f377afb968c335815b3944a5393f45a9f65282063216cb4a11acfd4c09586f44f308c313421e13ee6481329021f52290311)
(k 7 13 0x9f60529f60a5029f68207650e465815c8a6a46433e049ecaa2061d87c7d0f972b632332507c7229450a1510641e1450bc86429cc96c1c4414d746c3e27d08a9a10175236072a47ccc2b429393f5311450d)))
(br 103
(br 186
(k 6 9 0x94761dbb2d427b8142c1d07c76eae661bba30068143dcc0dc7d4ffed53c02ee97652c26a04a3a824b8f227b85a780f525c442d84971ad1da83b0f85f21ea1161e78b)
(k 8 13 0x1d6ec89351686b021a94a02ccdaeee8c910596a9ee28ccc0b11978b0623301a96ec7d0f84f748a7c89e1e66116b00a0d6113dc222b93c3e24d40f95a6611e78b03ea22054c3e0a0f8ce44b4bb184d4538be5210a1af15d976a7507f6a75a5890747ee728c06419412fda7044fe26d62c0a4fed54613cfc407b87a844fdce7589350251dbd2884a279dc88062288a53ad33052d79))
(br 133
(k 7 10 0x1e6ec6a142f28a10828462c350d56b160b866116b459026a0e1abcd180581518039982889c9116b0fe2c109983e0f81ccc1403e64ce140b29932f24c85cbaaa102a7921e226a9e2888105110143e420227e6a07cdc0542a999bc81ecfe6147c4221cd48093f90454c73320c8e419535b072d)
(k 7 12 0x3f2a50181ac0828885d031990a049c8c838169c8e80a0bdd3d614cde45a8a6194f16b13c3fab513f0cd42f6d41f734097c6b07b0b171c129e485534107a7dd8eabb0bf6d41c8c882a6d60746aaa41c38b17))))
(br 130
(k 8 11 0x310763a310c596045209b9c0c97c83201465ac7f55412d04c4275e4e28446a2308882597c8bfc9d040ec081497fa881ee2f90a4bfc649d54ad0e809a897c9387f0f761e78b16c0e0443de8418b281862c21d94455191d00cb607288362a4f1212c9d1689006e61e0698aca0292d6e258393876bc0d87cb60b66731098c83938761fc83ece60296c4a2da641f0c6475568c0d87c140e068881a00e161fe5f019880dab96c3731051d03e5b0516d324b0727192d)
(br 82
(k 7 12 0x3b2dc889c0d1116c1a09c14c412323d8ad2e01f6f7262b1d088260d089c35d95c7fc0f8295c3ed164e320e24448ee8ea483402ee93bc81a1d0482a41f37a564b0716c2b8daa4740dcc92614cf7365d2ba907052715)
(br 74
(k 7 11 0x3b2984520642e0cbcc8a49babb0556a03bacb8f2077220d7903a88072b0620f4e03ba8c83b051589271742a110b8222b0745f0402c3dc9c3aaa0642a0e2d81dac560ca0e4e0541c3e121d17410240a899ac173b2775a3)
(k 8 11 0xa938152709c480e1505554150fa3024398138b46ca09f143ab9ad404c38353c68c5c048c6255c14c3e2518927224273ab98110bb50757b1708a78d183b59221d0b6566b2700eca611487e1f8b9ac130c854d75e4f8a0560e260c55c11790aa483b188255c0982656320e13662320c46695e42a4f12488245b9383eea0ec3e1e0a47d04245c0895a9420c9dd45c1c411222eeaf2014744e0915a3bb)))))))
(br 117
(br 103
(br 130
(br 147
(br 161
(k 6 9 0x992d2543c16c997a8db311d81e6169176e64256d99866159661e07df2e08c07dd3a6464b4333bc0c3fb43517)
(br 167
(k 7 12 0x821f9ae87c991de3f30b73ae90a82a63bcef0be729fb5262058f8c899267bc4ba7dbbd74c4446d879160b2b57d2a82079045f2d166af0b12b672f461f84fb079b2a0c580b4a878fed3845b2af81e2b0b01edfacd03c82a92b97ef2a45612f46f2828a10865ad5f153dedb0b14e823f8b5d33)
(k 7 11 0x1f0ef191f39044079d08932e8798899866171f45254858905185e78b144104848b0a6603b4f5e71f88aed69ce226b61c4087f5648120616cc2de32135214451f2753255128b073a987e616a2ba4b82c5487c2d14654583e5a3ea675a0f3ce3ea25cffc89ad873500fa87992ccde4a351271b)))
(br 155
(k 7 10 0x51044376089d0c48099bd0806ba0597f0566bc9d0067fe3e8560226b2008661ea07b888fa270089c5865d089c4f3822bd06efa035100611515d36c1fa915202fa11932d06c3e03e16291d016362b4841605af8f86999169507d7c0fb03ed641f2d00c4a1f8b0b3d41)
(br 145
(k 7 12 0x3a1e01e64fd41509c85f4103fc3c7464111c8754c940e8c11f1a10f3b076113f10a5a0883fe241d595e823521e021ad7432658443c0cafa084494aa53f416a25169f6ba2bd665a07f8462407f958645d118ba74f722c03cdc462684739021ebe208821f2a01e6e221586682198110f32b0fa70cc0f1b88be866115dad1be42b4f32248b4f5d295903)
(k 7 12 0xf9f4ef07d5a5a320ab890f950a6162fb2841890fcd33007998b69ddc04052ca667d030754c8b168d3ad077c12b0c8e814f78781ac83ea0b2f83a4281d38bfde56bed48c17d4285c1fa7e80c8c4c9dcb46544044c12e7ebe222f8e44103e846a360641e515f01250d))))
(br 158
(br 82
(k 8 13 0x760093ccfa4a0738e5f06ca6299994929261b99872ea438e4be7e1fbe9dc8817cad047e4a3e8fcecdd17cdcfa1589ef322f9b8293341a7033104e6607ea4522a53dd7bba7a8a2288b5a044fcd44e085c90fcdc94041f13a288501089caf8680227e633ad974a8181931198057ce338d5a6d8368519879afbcb9383ea5f004a6678e2994453110a308879cb8ad975317c9ccd142709c6c21530d05)
(br 90
(k 5 8 0x41731323b149fda80dc2e520d2fdb5a311408c3da81a45e789)
(br 74
(k 7 12 0x3a4a0181b01d1998a61b06ccf1c142f89cf41f2985689a10149ccc1985c563a1f68a820110b89ad13f38053f0fc052f9a72785f14a2839019143d4232e14caf08068030b1cd387dcba568c047040302f29581d7d06914fc4152db29189590a1199c1115069c4507a8a145113f89b5)
(k 8 12 0x17c0b3957f84ac7500287988a3a2e176a1220517b53acad18ea1f99885b52900c010c829880799b8fd4229b9fda8489b9dbad2c480b2fd08285140b1266170061d290011d2501988370300c14a145332b4104d81a7e267135a1141bc2bfce05f7c04a2e163b4620854948c704019880a3f13341a70141d290828a05330140629c940a035f31372bb50772205f8512a3457559))))
(br 186
(br 74
(k 8 14 0x140fc45ea6e668a3f21ad147c1f90d87232538dcd6a64a0397769bf88bd5cc228e8590a1f531321fe320214616a65d01f937250e514744e1f6820293b1d0a4e5bcc320a58495a3ab00454b04dd14295b87b8114f0b222c20ffcdf26b1b87dd1cb85d3f0574f833a176a014be40fa28527622814043b0097f80214df42997c9f9d8d635be8ab2f91fd9fa281f450085fea60a1ea2d4fcd62209d146b5302c044d840465c972161076fa1f4021f0b451de1e7)
(br 66
(k 7 12 0x5358715ede6ab5a8760f3198cafa228f9820376be14d6f6a14eb40cd06b4eacab7bb0b00fefb0878ab01e163fac36a0fe88bc2eb2a07d87581bb0ea5187dd814a2805041ee6be9e0e9cf421dba80fb0f05276ea9e076a6429881a051fdf06fbe1ff6b06227a99dba80d7d0acc40f228ff3b08c20b2f83a7fe810a6299987f7dca2badaf21)
(k 7 12 0x9e114af0557bb0d76a2fad427bcbb081e138282f501413aca822858e50f2e00a172f6a09ed4eb2aae16f6a1dba85a7ddd1875c70420a75611d5cfc6084bf26b03e3b213f0f73ce89102908bf46114dc1e754f730912fd5f4a95c734fb535)))
(br 95
(br 214
(k 6 9 0xd4a73984e70300dd5ac01866241fdc4bab9cd43b07d31370314bb61f3ea883a5f16c52060fb094ba2d8c40ebc188a495d465642986205034103e7d51e78b)
(br 82
(k 6 13 0x6b6036556e290894bd5a04cc033d08d3ac81dd4c64940c928f80d040198877110b64a66a6298347c141f907e4330f259104a037d0144a0308a983a031f51)
(k 8 13 0x208c83c9405031d43fb4a0661f6ba73b080c91756b16c3b1f7080f250a47c063b890b6ea16c33df370b62def9bba83e0bcccc33df370fe139c3b04d6dd62694278088ceb43ed843c5f448bac3ce1894ab6ead61987c220c8456c0f1ac52324a044c40cad64c74e8b27371a78058f72ecb38e288157e4eae76107c0663879d5cf126a066158c92853c71f01a0803e1142fa1fdaec492e130a65d311161e78b)))
(k 7 12 0x18ec52112b21f60280a336a44ddc382bc452036a321167ea515809ec055396c6514929ac6b2d45b4e02337610415a086a590f4fd08ba7410ac3c6405cc1f1952e6606be1d624adb500a1fdb56b0ebc61842bb505a3bb16fc6216745f2bc165c053fb07dd6968372ea893dc30afb93dcfc5a0f8360a4cd4c94050303a260501418b0b)))))
(br 101
(br 130
(br 147
(k 7 11 0xb90983b02b240c4807604bf863279a305b1d81206240ec08264f8a0983b03461f60026e14c4c429e0ec7605641d8044c0181890763a0ec4ccc3b5d0bb764083b3997206ec3ed868c3c2c87a8bb1227053138981e704200899a80fe3908a603808999836098263b9c98702b6323a2ef1425c64e4598cc0e19385311102a67640a641c111edb641195b5d2d)
(k 6 10 0x289681ed0c4812b21e42007b58ba5b0222079d8481f03805dc7662720456c02313421e760bf520ec75643c810580f61abe70be160881eac77192d0113))
(br 127
(br 165
(k 7 10 0x5d76c486dc4a7ada9d4896b0eb4a6b18eea05e56d68c0c958ba028ed569626ec531026189a11947701294322b051d02e2b1114dddd564a344aac53112589629d5dc97c3ded8d6a6766a358a601e7739253138c8289f191382b53cfa98080519392d)
(k 8 13 0x22416a2761a8720b2d285965db0c4889120d45b86891901592e3d18596581bb01e2b5092858c353061828eac9866a4ea25865a324489dad2d07601ad350b31c0ac971e8c65008cf1d0581bbc94f0d43aad6ee8c1d5952ab230cc2020f500734d71c028023b14c14756400a175b866a31e8c0283b011d5981bb4f1700559168fc82d1f9358880a0e74c399f115b18405279a8536127ac85150cf94cad7d891f4519f2d3b21))
(k 8 13 0x2e4a850a62e070b4bef24482f76ba0b5e476056e01c20aca792a581272164c4421d85305de5642d213125076c7090615917313902262204cceedf3416e589625849087904ac8d45a0249e1ac3d85641da79a86a091dc487f23b049690929e98ee9028d5eec5c530700e5af272760d440d195c9f762e2ec07d8c96c08bba31ae245a720e408d425eec97c517df0e0497392d790527)))
(br 130
(br 147
(k 8 13 0x3e11034be2f94998138387c642fc0889c814bc894cc40840cf85898c838e902035d35781284a413337f0744e7204c6422069990a068c8460411429490a983ea11259e71f529052fe1a85c086b81478d64e72360f8ba99037022941851327240c285fef1f13f02478a99f813910952be623be7ca4641021fc662225c88421291c71e2703e4a57ccc0c3167d3231270b73e4fcc83bde318139ca439dbe4d4064e5573e4e05281ef2b10216323a26139020194ac866c5af5f01)
(k 7 12 0xb2220cc81115f19b72810b310229e2f84604172810b2f98818752c0306803739048c1e2980e8424a49400f02221217ddc40af818275f01313901d19250e4440913ec4a09ab066161e8ce2d2c0490b9ca48107c81fc607eaba13d0242e71035a990b37a10911031ce5201302161164e09c101c2e0999ab39ca5dc278a5020609110113))
(br 74
(br 132
(k 7 11 0x4490a29e9d20cee4d62945270009145c3d4a40e4440f4a010ac0e042b01856020c8ac1c228384e3b87f44e7f2022f46006525088cf84200d582b5d11285141e2428888e9218f708624451d4f13)
(br 92
(k 4 8 0xf78917c805e944c063bc25222814298927)
(br 72
(k 6 11 0x3a26002be739a0243a17cbfe8784a4451322b011985c7f6ab052701d8100a161ee26028243a7200c3a267f212c3f905c327a307950816b4be270014b14898ed387e20974e519056b4f)
(k 7 13 0xc7604198902e2b010e4644b0a67c0e8c22804075a06484d42580652023a9e2609e96290317c8921453d07216210a54c4f4097c452903cd0e5d22f8a514e90e4148aa619115e4408292c45291729ebe064e0cf3439a3006260d864e49c0919b02a327818324ed66683aa14f0e68c4527170fb41))))
(br 66
(k 8 11 0xe4049d4042b45130175a352f828cd8128c050e9723f903cd4b1c808b9c0b9c81950061d9f334242c4c1c385cf9aa34b1c84a032a801aff0f39d4a5e40701807053313e0f90bbaa242dd081f2177505c26bc440311624f473954fec5f0783a7f55739d78456e28750eb9c097ebca48429052e6094745c4c5687dabc09b7f8eb763ab983b5e0e87dc081d132ecfe52aa422fc857afc856feb0376735f4f)
(br 90
(k 6 9 0x4c5daa8ab460a1484473738285d5c17d56049673b1c4c1cf259b8caa022267f6154feca47b124230e042addaf976730310987a82629ad026054f7813fb55214f)
(k 8 13 0x86047aaf0853c1d47e26331e90c480a03bc2720e4f0149e1f4607539077300308724cc3f110a621332f89c5c1409c3ec5f1080d3c505ce0f8a00c149e022ea091149ce41c1e8a40cea0921896b031cfc145c3faaa00a425f81084a7849e0840ed65081405e500abad60a44e0a7e2f5e3c80e8241c4c2c044320e26029e4ae4e720cc15cf81c122226334cc229e40ab4a40481914f4862463c7809c7810e40e9d53c3acf8241c4c2c31d041daf007cf13751795a3bb)))))))
(br 119
(br 103
(br 132
(k 7 11 0x65146441dc88b87a91572441dc96454c1cb4bb6b2245645a320cba677c93d08ad9085bef16e64488b9d8113d09474115b16c7722b248922115b01b0f1089ea296bc8913b244913b59094250880611db11d2a367a228f8532e8649422b60f85bc779912d15)
(br 147
(k 8 13 0xb36a2d3bc152d0301438c70f70221ee3622c456c02ca63822c3d51f6a2ddb2daf916190bd081d8b85564e78b0a62a5abb223c80c07c06de162da1f1c01b7d78067921d9cb4647907f80c0407858ad1b43e38c3ce438025621f1c7ed45cc4438362e44ad55dac35e3802f20378f462e15bb112299763d2e2a5a01944321f808b63100bc8451f0d946022e4b8ac5836228f916a708c32621306db61ee2d016f27)
(k 7 12 0x339bc14e44b454150cbce28ca30ff151292cb47405928ad2b8ac6e5a0093a58cee765310300eb2c58918b270c7dd912d6709cb21fad411e78b02bdd912d7922c525e85d2b0ba5ef4a42eec8968aad803ade1cd1682ce324a22c16671903310740d478178b1d67011146700b6f338c8198811675b045db8b022db47b7818476f1d016513)))
(br 97
(br 74
(k 7 10 0x2d805dc1b0c8369f01050beb60082cc88a07e1e241090307c3619050040522c4bab58014cf460bdcae4b036f411919c1b06cfc14cf2f81f21e206026222824450313e0a450707f20a0482b07cf450113)
(k 8 11 0x3f5182712004320e792b01375a317bb08b121040f14008020f5e02f772a00b9d18a2010041e271c19f16bc2299ebc4ab3ddd198e4502c4abb580c82f0d540f0aa02ee07f55415cc316399c3b42cae32768082c48ab5500aa35e0059c31034f319e820143dc620641c0226aa08c32620c80c02275f8644b9c038c946bd75b405015ac031dc0a1fd83ea1f61b40ebd0464c40113c56f))
(br 127
(br 94
(k 6 9 0x8ad8220e0440f3e15dfdecc042d8aa0e321567c2ab7a38556f812bd5c0474070de3a07011bc0e221201f9c3e38b856178b010ee565119c5c32110775)
(k 7 12 0x31d155c5b044248415a28441c12d0844c7030160611096f1bc6d0716c1907a10a5510c84b2b010711232259e805bc0c33d64458907758f033d48198867a1018036f115b22c9f4584f8c829dccede3a03a1e2de06021bf3cae008bdc455700c46bc1666c2342088189f05005dc75540ce4845d41c5280f96f0c81e9801074501c3f36f110981))
(k 8 12 0x1f551907d46842f8081828220a9e11d191323a02115503e46b7088bf8e0e83dd3208b58c6bc03822b61ee0304402be18a1eee1191d550581008aac0ad8223107c031e0b9a045bc1ac1e2c3857c3c4ee116f55024f208b786b0702484096f558917c0f109c700244517ef0448ad6b20240f9fa2f78062e83e2e8ad71703c20483fa54505d9f1741d15ae25d4f406f9196f551d0deaac70901601310df2323a0a75a3))))
(br 127
(br 95
(k 6 10 0x44de66258381863b274e8406115b34cee1113d1203e604ab4f31e245912dbebcdc0711030904f44be845d46a0184466120135f024f0d4a509890745)
(k 8 12 0x8b02e9e6f0de1213aa9d41db44481775ab0715e2e2255e8e0e0b8d65504ed75e0f56da8a2241c0ad653c3b9145c560e2a81c02036f6d0044a0319e9e8a07e5cc2b0a5bc0c6f0fb4102b770101942a50ba2ba81f94f558b1d045a7a39280fe2c6a9e0e825bddc1aa79bc440413c46ad8e16c9404d5bb81e0f90c73f3a109116f0301342a50098b4f1922508c5c082225c79f0ad5e1a8ea50844fe2d3c5d142c25315120e00b78ee165d44435254f87))
(k 7 14 0x1fa6138e1aa288a92116f28a0240c3a45215500e960c92a81c594a2938108252c0c07604334f8b05f7959224890f105b199421f2f2dfe27810a16ff89038b291b444acbca48b6330382ea577052b35e2c80e19d2bba786a6b00eba37a589214575))))))))
(br 94
(br 109
(br 126
(br 82
(br 80
(k 7 12 0x30db29623472077a02ac0dec5634019d4757b1539bd16c1522819d51c2f3a82b310a81a587e80ea3d81d58ac680380dec548a737a114020081c681200e381ea8a723a91a06a71d470c681bd8aa3d982f2100c3a273a9c8752b078827b038d55)
(br 72
(k 7 12 0x46b2c1dbd8a80f03f0a324522cda1f55b8d1d4e4690d83a693abd8ac780648875a42f00ef77a732e4586aad80ce40fa8181232d21f600cd55b0a9c83a00c1c541a01e9e2078647f69cf612d356159668d0e81b6a381d48bd84703310ec09452f21)
(k 7 13 0x72aecb02b5b8d1d4e40f0d88db37b1edd4563c248e6f43a9ce2cb82b2883d865fdd7c3987054ae1766b603ec2c048c47fd7d160609e2320180793157b1ff45baa38210fb0841f60e8869c02b1eaeb260f7bbb00ccbbb072490197b8af32126f4ac34e280349bd2bbdcb83db497eecda8e1fa0f6ea421087dac85b0497cda8e00e035f3088037b154721b361)))
(br 132
(br 145
(k 7 11 0x2b6127ac8564f4aa581821173b01636211d83ea0390b382fe982e427b6705cf63603b54d529cf60f623215b4c2b1174f623225b2ca9470b010f13143f93581e26595c8e1fe1b2b0b1621febe8b031f7)
(k 7 12 0x3d87882b0f13947195241907d40c01af978158185a4c68033fc686b0b85da543d40cbb4a8fbda38361f08bf9c8020651d2a060588b0308a38224295392f09126360d88c5c11e3404a61c87524239c8d80611c04072a465601d5c8e1fc8e1f6c201d1d552a2388ec295bb03a9203825cac1ca9093902e340d1c1b7f597b15))
(br 117
(k 7 10 0xbe6207849c812d204908020d1881e122224cf67ea3ee0812488b879d821198427d5d04aa821332f82505145f0ae5429ab8a6223345042f608555ac242f8c9ac2097d2a1fe568b3103)
(k 8 12 0x2302403ea7e6157b091d471163a925783c822395c0788fb8eaa9881ad9cc47dc2a238d62b92c07886c1feaa3ee566206023850a8080f1313b1715879381e0e81d033da387d03aac3e2a07c1e8e12feaad2265ac412b02b07b087e88a151c8823b5e018270ea78b580646aa42a0fb8c8eacaabd80f090a4191f72280e2a3afe3088a470560f6158e58ea489e65995aa65959c8cb670042a95ea8563a1e2078821b704360ff552b031f7315b))))
(br 117
(br 91
(k 7 10 0x1aa1f09244411c848086a98825652217e4544ec12404c434e58bd9502d1ce453210911174660b84a288e8f0a23ebe1194c020f8c8497a0788c4fb2b59264592b111d415a9d66c4bd55193103)
(br 156
(k 8 13 0x131c875131c9d85311e90e41f5ec4d6e66073cef606cfabe61be497c2d75140443ee67a34bf862fbe808983efd21ca2818de078067ead622bd8135bdda540c80d7d1ccf212d05c190e57410aed16bb835e17c484b40b108781eecd76ac09cb858f60ff8792eba0652806f60f1f485915d21e7592acab61bf8b71bf0e5c2c2d2789083dd79b781e22bd9756422bd87ef3aa8e91701e76036b7561)
(k 7 12 0x1172c92229c8073312e472b03824ea47dd648e76ea262f80ff3903fc7dcc423c3ef53664ba3c5f1f75917c1c8e26062c8921fe9112433130ac0ff590469c5904dd6a41307c1ab2349212e5d2a23bf898120ff11dd4e54c3aaf83aafa39c8c81324cb82609827663ef524683ee260e2147de442c598c92a47cf06f19310ff032b2b38b0361)))
(br 132
(br 156
(k 6 9 0x2e8d90a5a5b803da4902cb7391b17245ac5b8d80fa95d1c0c0e1f8d01c05d1c547cb71b397b)
(br 151
(br 82
(k 6 9 0x19488e950b008ae01314c52aa38048187dec572b59291d019554725c5d47570ab2e95bd39)
(k 8 13 0x646c15c3f5844680ac85e8af52075e47d035fd610fd2ca483a5e9c8d847b12a87201590fa06469f48e46bf809b919583e0e47de407d1e34041cbca483a0494eae723603cec7d79013ed7ec1f28f1afe02462e239540f9f51d2a6e0752403abbf8073947610ae47b108e2f2a0128e72c376018723603bf8019b858065206424e51f643fc6855471fc8e3ee23c6858473f8f80ca423838fe611fd56f400c0e1f55478d39597b))
(k 7 11 0x900cc40788e85b1a074071a22d1ce4244704453d8818fb988c8078d0b61e2004bda3adc6c28c80e2e01c5c5b1895862d6230e0e43e8b91a385702395d488ac89bf80ad5c4c4709390aa23474ac69680b65825858b9de2b03b634e321e20220f18b2b031f73101)))
(br 72
(k 8 14 0x2a5bb4878911f70abe96e0600215917d03a09170f064022963454b72dc2b4a6f510323074368089826961a54402159100b03f0b0eb63203c4a66707d40d6d440643e724382cdb0ab61c9b204ac858183e2c81878a82601f4a2a0103238d4703aca04727048089c6bf8031900c441b62c0c7201c0b0f10e98c0d2c04c4054764400c04752c5100802151d1aaa21c801bdd98770c563c6a89c06a20ba0fa9b5ed6c6d03391522cda028e138025b0825623036d09c290351958d2d)
(br 66
(k 7 10 0x47248026200b308aa38a31f1a5a0e8920ae3a2a5b220b3150122b531e2f82cc28e5b1ab6118098d32bf95e5a8359e654f23585241ec57671a0ab0968981d0c43a06134b0261d0128b280456c030165498de7)
(br 48
(k 7 12 0x34849124555d6e4400d5c5b870161fa0f1511a38238089bf8010308ec2575b490a2e7571ac47010d62ba90162af6b62b91c0db4472641e00d5c756e9533d1ea412ab79ea2238abdb096c681e1244c1351950c4a3ce003134758d786249e76d65)
(k 7 10 0x1855ea2146bdfc05d5e4e1395410f66e1909c3fa5d170d501a3bd88d44bb1ed45843c4103cb7035105cb751230822e62145940787e8038a945ef6635ff9c9b1186423c317c16a207784a3ce25f841fac32deec8d2fb01e7bbb51612d)))))))
(br 107
(br 126
(br 123
(k 7 12 0x87090d606b6070f88ce71d4072db0ddbda3823dc9ac7c77214142a0efe09e366d92b4092dbfbddc182100e0a032dd587da2d540fb01c3e41d5ab6ed8420d6c740643ed563c03d847fcd70cb41853dc8aa60064f0615356ad0309ee8e8325531d03ab0a297803c720d52ad25046068a3a3e5e854b0a3a0c7403239063b7245977062986a470361275b49)
(br 151
(k 6 10 0xbd25803cbde96938b606c764e128f8e8fb801a08b72d7a01ef65a6a6c8d41a80a385041eb43402a79ab474b60c05399fc4a0e8567b052d5563)
(br 95
(k 6 9 0x2440a01c14340703b7d0f928e80e1a0521f24a0a4947c2507911f70615319806331f0501c0705012331f450d2f)
(k 8 12 0x244a3a1a8b6440d925ac5a1a048123f20ea64993be82f68a214bc247c0e8fa3e8eb58fb9280f913b17034ee1b034ee252f708cfc408979d40fbf8191f7318d83a4a0d414bd54024beaf9c552cf9c820647dd5cc5e2c12f0625c3ed55165a7211d6c63250822e5f30c85535358d7c28b1f191085238d9398c39b5b85fc147dc3f9ce8e3df081d770746dac7dc0d47d41435852d03e211810825519852f0d07))))
(br 101
(br 123
(br 176
(k 5 7 0x4a38c32d3a9ab088e4909cc3092d8306b1aed51cc32d2755)
(k 8 13 0x8ec5e72a812110b41f95520c3c128b54d04cc298440fb33559bc318bce62c19061785904419bc6aa62d9066609ab3342c3c0d42e0cb70cdc070d47c8905f66de1e5d47b3c9680a0fd4879a9982f6f1325d850b4dcd60f8243cd4458423d9954475dc18275b0387dac5b6f03e5b2705b06768bed54ce95440a80f1d3b530943b2f0ee44cc153b885050abf8bc4acd07011a99ec3c5403ceb76f6199d54c147c14e151c41cd0917))
(br 117
(k 7 10 0x1d5845e98aa9ce1c81584311994405988b80a851955071d40723a2e62aaf202203c33670ac2626282b53145741e598cb082b786cf39d71405ba85baf885da9a81e0141e2fb202cc4d4176b554f)
(k 7 11 0x258b8e9d71475168eb7a03d43197c54b610ca9119024ca2e0c45c32988b4641c1d3abc8555431168171d3abc88e09258ac185501c63065d82eaa0c6ed3c05cc6ed84d5d413d54d455d520c075575651f7031049c8048aa38681d172d5865a024dc2fb3069614404c9474122f0628809928e841d909175565cd)))
(br 91
(k 7 13 0x736f1d5e42a9ab195a09cd65003316f1846f55bd0d435213c8aade0a5e0428b095bd540d82834623eeca0960caa418d4558b16c847dc0271e0caa73221696a41351e516ea3ab08058b10a621a82bc89102a99081869ee07026201806ca0a02adb7aa978c80db7873356303735941f79112206b99a853210cc1adeaa5ea215)
(br 151
(k 6 10 0x1f048e81a007c328969a82d3505634b106c600799b96c1c78742634b700f31565aa65c90e686a586a1bd546a275b11c477f0900f4716aa80f2d351d8d61)
(k 7 11 0xdb7b28fb98c3344a0e1aadb28983e319956e3400f9a675a271a863074b0d0b60d13cecd43a8d96c0e728d2941b6b0ceb6071ac0f3b1b351f79100cb7aa82d55275b0a621cd0d0b74a6b4582d2123c680e62e76ea6a3ef2208e1a3583ff472d211ae3407c145d0d2d0470d5de76fb30ccd62d2641f068660a32deaa079ac4f033195516b7828212d0d352f61)))))
(br 113
(br 126
(br 97
(br 147
(k 7 11 0x196350188fa9a8bc585f2a0d41fb2a249766306820311783bb6c80f58358b0c2195350f0d70645a481f54f65817d95dc1988031092e54bebc0798a8e485117db6203cc56e5fc8522ce48507b8ec84bc2b0420e3b173155106553908ccb7b0d4c3974aafb83ec545532d1e35c32165634552101955a78b2d)
(k 6 9 0x12c3ee6705a1225884096712c1cc40c1785c0e0962f061e627615506032d01c2ac2a097986116aa35852540cbd6e343e918358d7f248bd0387f8ecbe4b0567b118192ac30f8d2d15))
(k 8 13 0x3ace01eb2929e213102103a59896804aa988b4390c40f25018fba35945715cb40f0185baa289cc9e6a0a8ee5a4ad81098d683155169a81d1ab995a1593c27d681ebc0c13d7cc0c023a353100fa83868e82a6a5a960b421bb832bd064187faf80b456b4fcc67db01d8fb85b2f5a2a360639873152d3549050215106a3e20e96050e40703b590f20a7a5813d643c94762e828ba06426222c5a00d079441177306a03414f492f))
(br 101
(br 117
(k 7 10 0x28cab78ad952d005490421ebf625aa796204d2f6a9e662784ac85fb515c3c13468a40a5a2342649b54f16a2e02a8ca8528d03c571393e4c4f0cd4064420f8ec5c24e51a0849c14111d81433cf1355)
(k 8 12 0xd55494850d4544a0a8b5831ac28b983270158f832d1441b63e14cc85214cc555736356c088226662008078b8898894d40d454cc2d60c8f0aaa998ba6b9a0963c41954cc59619a8a96c68988d0a84f1f50ada91a210aaa87a827be9621a2e920f83449034fac37b152d138ca5aa783109d689c6b1da1e2f6a2d83021328b988b44eaa169540aaaf282a0f5189253c0c70c3c2518926d4315517355d05))
(br 151
(k 7 11 0x1961485214ac969a81056ed48528964b4d41400f7857b552d03e0a03238d1f42165459619a92a725a0605aab5a09207bbd9f9be81c1ee5d646c0c2d2700e7fe0f500e1b550f72d6e402ee7736a1daaac836521447d4b2c32d35054b)
(br 156
(k 7 12 0x2ab780c4e2580de366a524a5e1a01b1dab99c3b339aa4adc88aa094cc06292f0ae4a03c2267253319c0f1115c069994929a866b3c2892b627c672e4a06ca260355c0fa26ca4193d26b5740d8fb81b1f765036ca2f490305c961685a363ea4e3f8b42d3f92d4ab16007aaa8b43ce1434843da0876910f4f0ba0d8b109496a65573505)
(br 161
(k 7 12 0x1a9cd64bc22c0c0302aa87b85913028e8412f30d16260b386de61c5aa9ab281d1aa083a06164aac7458e82a580a0d4164419a3ee3a0a962d80ab162ece3a090671a49178189827cbc8b0fb169317cd131d0565571061bf34fe2d558d0128ab9a0addeb2622e3a0a96468209881e581459d783a094113006562356c0fb8ac94627f136f55656d)
(k 7 13 0x37b298855655b012ca260b82b31030506f4b312d820cb21e08d6554d5944c30caa6ab25e25d2cbe05d74d41415e42be1d2f00a06028eb296ae65a8b4e6c33503524da8284c5b060816f31030063a0a1166f048de6a4ab60e8244cc903aa720ad8c5bc0c1d0565551929))))))
(br 115
(br 101
(br 132
(br 154
(k 6 10 0x1f0941103c4220717316705d07285a97bdd03e162feb682f9abd4bd8b8280e110ed1f10507fba6221db6255c71ed3c3c45cc46c11278dace0724e342c74cbc69b04446d0f1311701)
(br 90
(k 7 10 0xc6ec239657c4008c45ed4098c5ec3117bb8303dba5105464193dc280700da8baa87f23c87e81e07cfa2af62d89462098c5ec657c40b98ddb081e213c801930043e1e3f8b62503f68cef8a2790ddba0d9f544c50df94071ff195f100a4e0d87c196e83e397401c7fc6415517dbb7b1820219015e400d58840d82bca788ba0c41dec1f038627d01edbb17b1)
(br 178
(k 7 11 0x8e3c87e9645d2af04424d8dde53c4460c8575b1fc7c0e2af61fd6c0abf8f82a0bd669c157f012901c0d8ab745db09ec656e647d033060215405fc5b03877cf498097898470065c070087cee8640f0c81602c219c3e20f10dfa0a0f15de981e21619011731)
(k 7 14 0x1f43e0f9b906da0f85eed1b5102a0701c143725570c47d475511c62238aa34055f51d5e0c640daa837060546c2f0ae2a36855b0fe2a3e0a838361f0258d195b005195b07edb10258d0a8f9480e260380e3262b213236157900e7b6c46c14028c9883839473f8390fa38552becbff68a4231515c0b1f40f385cf032b3265e262f71c03bbe781e23630857c1b193310117))))
(br 92
(k 6 10 0xc52c1d8b8163d9d8a544bd641541c6d1558b36031a042a2aac52f0ae1fbba4e05e3bb36f11ab6748c4bd6754010ec4a3e80a58bc05c6c2bbeb3b581b109580f91b7b59dd1d)
(br 72
(k 8 13 0x1e225191d3290a150d6324acd8d004627f02e0881d7ecc47f189aae8744c210760b98ac86b1b0762e216783b171b31ad11c7fe653f82e626aba0e51c1d8b9888d198f1fc540c838541dbd864da2e363a0a16c213bad6a80081c644c051d908e83e21d98ba5bcc0b988012bd5cf02c195d6a84a3a365e00efe0f8ec0e03e2e0a7d05c1f3c05038d98ee82dd5a38039a04c55fe34e95582632212f27)
(br 62
(k 6 9 0x2019355b8d2712c7f669a89818b0a5805c6d2c74070d8c5760c1e43cc195d8335050794f19e29288c82d85641e4328e2880a25190babd88bb61ab8515f10b4f352f)
(k 8 12 0x1760c8e978052bee8927f1256e341fe351d8a572f2709c010c97b081306bc506d64bc746ee293826bb354f03a2601cc435adc693c1a08ddd5062160c50616c218862162c6ec6187a858799a8027d0d8e8281731094023a188c317289a86306ba260b23a2cea8d53c511bf54084bf47fc460da89ad880657ecfd5dab26a8ff81b170097d817d8d9aa8b097835c30d584b70bb76c38d83270f)))))
(br 105
(br 126
(k 7 11 0xd4338e554ad6f541cad82d8d8043c41f56731749382349ed6aada082d6354f03a342c03b5f380caab9e9c5d39e6482d716060081f1711a2ba43380d5c7f00406169e0561e2026701838030cd3c580e182fe0b0f101173175)
(br 156
(k 8 13 0x3541305ec5d406d76bc3a6c4bc0bd88dba82487bacd960600dec6b1b755f1354e93343c49c5d1301e18581b0bc362e4e19dec171b7505e1b9703e705eea3abf948339bd6f546f65b9c0c3985954d41bebc6ae61bdcd540fde727124aa248f2177fb103f417596cf381b03b2dec228f81c6b1b1773751f50264e09a644cd9f384699550300c7501ccb581b276a836cb0308a3e019141c2bf69ac6dd5ec0d9380e7784dda2a91c2f51af05cddc046b1b75176d)
(k 8 11 0x312e067f35459d783787bc192f67ce0d8c5540c1ac6c0ff5ac6cc41b4517756d1101645338130b0f10920a2a898ce0f1316d270670da561e2b663aa046deda0967c7f21a82c78c559f38a42b047cf6611846312b556d8b030feef05022fe2602c06b201bbcfe3230444ce2e621ccf2b23c9cc5c2bd89551645b9bf948119ce2377913bc1407f2b36247aabf898608887eeed60878bf926edef31176d7501)))
(br 99
(br 161
(br 92
(k 7 10 0x35422d84bc0c0b8586b1b910610bc59497ba8dd0aa563e8bb6862c21fa0c55c0bc1b6ec9391add3080fd2cb08588b0a5672c2b610309711905650656da22c3f5b214ac9d4c23386e410a66f4c3ac596705cc3e918fa7fa0eaee257dc16d171d)
(br 77
(k 7 11 0x2a9842618829a8922506af20c43c47303f37bc5c0a45d562c1422c167c8b0f103c4ee0e263a13f161346978ae79039882b8b468322b4c83882f23a0622c1b150535830abdb2ae070f1311cc57cd13270d4618b10656398bec856171165e31610c5cf048d45916c21a83f92fd8b732975)
(k 7 10 0x27c64f22a93836ea0e89c29751d45c135935b98248bcbf4e782075cd045e818a59b1cc5c75540caa8622f610171ddd02e3a52e6eb1616a57ad4aa2e3a0a1cd06551d130e6aa0c554ac18aab5938aa47af5bae641ec831176b756d)))
(k 8 11 0x390f51b050a88a5e1495c2b94422161290be8682501f10fa8d83938018d829cc5f3e00e1ea0a06dad148b15fbc070bb5928ae3ac58ea19e2f9c5cedf774740171de7079dee8148d828750781e722b858d9d810b08d4bc0b8dbaa2a880b1d5cc3a9ded816fa4649159106c061d5b4750b10801e65adb40c440ea324a3b1d74803c4ec75d59c0703c9c27e708b058b9dba8d8422ca7a2c4f8e86f2c2b6103dd31))
(br 126
(k 8 12 0x17c160bc582e6a96c02032b610bc31032ce2c2f17af05eb236b2c01dd8580a8586243764f0600f8ba2978e88d2f0bd966206e682011fb45cbf5842783bb1cc2db0874658e8c40ded64610ae5e7fb10bdccd43c106fa1f1ad1b524a0ac7c762a3a0c8d47f0aeb1309ceee64ac8d6b5b05b5715cd6dace046b4ae0197908731b1d8b98ba810c1b5803478b2441a46806425e32d9c18818ec3c676b042476111c5b1f4fb02a6701cb2b1d59e7)
(k 7 13 0xea0d467575b0d41415c2d7a0a1a95d6e3448d882c05c683a3517612f010340b0030dbd8fa7517591ab097815c6dd5ac108296c051ad6d75aa16ce4ce0ae762e36eab21cdfc426b22a22d922ea36c7405910db03270e8b235915b07c351d15c17ac2577b0fd136f6b25618664d56dd6c40283a3575913b15)))))
(br 117
(br 101
(br 129
(k 7 10 0x1d20f9e4143913eeca6793b3a442bc828214843c9477ba0147c0e053a70a0843ca63e4a0470f559e709e125d0f3b17024ee0505521052f842524a32621d5852a128c20a3b5716abb3517cbb0503ced653c1f14cfa14998d3593e83353c71f252112a5f149284f593b39c4f35057949)
(br 173
(k 7 12 0x2e05d64ed249437849cba4792e84f79350321d9dc0b85515d03e3534eb524cc2dc08eb782a879bc80b83cde4335e205d56af243caa8f8817bb09f76327949172dec71e5549557392705)
(br 184
(br 132
(k 6 10 0x11b67ba62f09682fb2468171121590841f10a32b60980c690a3905c32260f6205cd62204e340400898e41d8401def6421594f)
(br 192
(k 5 8 0x4751a0d427cd85ddc044c014680200c684c283e009380e3a1daa60e793305)
(br 92
(k 7 13 0x37a3831391844c1f141bc424fad01f052161331ed4faa1c84846aa40b5a661c84c7daccd8a53645f14056a825648c610c336563d8df6403de36b4ae211848d03eea39680e7911e34048894e6642b23140405370143909596fb3)
(k 7 12 0xf2179b04f361f60ac2e1f6c20b876546f1849eb20ba55864f35b5009028c8b609111ff0de021bccc3361048897d8788ddd0ad07b87dcd8f646b295039970de79cd0f759234f209b79ae180fb8d108598d0ab53131c8385b59212fb610b21ee3c839ab108de1b90af8ac865bb62236f48ec36eca88e11ce41c02d592a171a0c43e27052161b32d))))
(br 63
(br 132
(k 5 8 0x387c8d039e615640712a15ac1f2d8f24a46808260e5609579256144c04130717)
(k 8 11 0x164065becc0b885856437d89869e3781f592161b0c7a878bb274a984950ec2e28c68263b02b7b08787e8310983dc8e05cbb0aced409cc21fa0bece28c2028c31a5628ec84282a882600c68ba0ac2df6612e214d89e6f10a8b09983bb328ea8109d9ca3425679c1d8992c0a0326272050cc4c1c1953cbf666091568e4f1a468320ad510a2604e272e0a66f200a3202999889c8403c289e213b096054f638cb1a01c0a62426610904213b1c876858d0904f05971571a8e21271755))
(br 217
(k 8 14 0x4fad3082a48614b1300aae0145d84e41843ed867230898c81ce3a35848214808d6898e71c6f4725451618d0f02639c72351dd6ec049c84dd21600e3b3109c1411093903b8a194cc4e1d57234a535839bd844eac30acacc8205f6408cec7412b3ce75032175f1017c54f16b0121fc938bec89eb2aa4207987c03dba1551cb22e624276428192887b208fe9c2adc680651e16343b3104401d1c661424e40701c4446c280f333b02161428f890a4fbd3115b130ed1a21e96f3)
(k 7 12 0xcb09cbb8440f31454e1634469d61422260384c5f3ac28ec0f6a82eea226203c84858d0ec2083d640cad9041e8f0a72121dc6434cee3a751dcb465ecd6062ee079d8723e3a2e4ae9))))))
(br 103
(br 126
(k 8 13 0x2f91448b982c05d3103970ac74035f59e745a79ce7539d841d3a8d49ee61a9855e0748f9c0d466020a45418b170b60147168c20f846063b1602b755311c0d6c02166241f01a3a28451f22cb2063bce0ca8a66044661f98cc0d154c33010b8d1645dd68044c5d6ec5a8e0b57c43102a46ecd4299f463822d0c5d40507fcc43d65840fa28343315a669ee228f828ea410c83c066203c9645cc128ec8a1181c5829251d8332b450145d310359e721)
(br 91
(k 8 11 0x184e6d64a9680082a4401515f0ea3245a8908bb21610f26f5f24485cc611144101170ea2d5f15a8790ba287ea8ca9a8313f90e8de7901062ea0edd85828af89685753488c5d4841d57c59160287553570ba226291216103a1a86915e418816036ade0ec692231779141a42e60186c5c9ca988e16188ea6153210a703791aa03536f0ea615321510751a01a142ede7901e759)
(k 7 13 0x3065c6b164f14e3a3522c160554816950762e9ece340f81636ea8b06f31ec072fceb2354f08a3e05a98063467a2c5b66489a822333e87c7d2d87c6722b242a205fab3b12cd857cb30b01fa2f2a02dd887e9643a8b9853c516de6be2c8b36a8b0b0b47d750b409d78b47d754f145b090859afcad4750fd35955157)))
(br 126
(k 5 7 0x84212532c09104cc851401daaee0ac1d16066272064e44245886148b038d)
(k 8 12 0x2dc684f939c8ff020a0df207751109c8d2081ccd14059a756661a7273e3a0a260f96c19a2938104cc851434051281c023e94a668a2e8d4ea2208a4fce22cb8189a88751d79c4c0a144d4ea03313171fcd69d79d1407f31602260322845898080c147405024942c99819472c848746ca2c73591175137f07509470c4af22f9caa12b2051d4757319e8b59239160aaa32028ea8a39e2c058503512129))))
(br 105
(k 8 13 0xb6060902ed6ea0c4cd1d0502419e2f34744c4900c8aecc143e4c40cea0e72b131d1ce23c8d55bce70c554ac0c6b02e0a628333c1ea33d560f78b7355270d6731fc4c5dd5b40404cb3e716d55bc1357031adce8307e8de3587aaa99a35b98eecd1bdcd547d41f572701b0facbd80e1b0147c5c0d8291a17bb38456dadd5440ceaa11095b0944c11758706b15f3989168d6a8ce121d5b1dc9201ddc1ec1c0d9cc49c1ce738d5b4975dd)
(br 132
(k 7 11 0x2e9702f8e8e238a8056a61f8ddd2500b8fc6a385ced8d807c6341fe9e6bf63f7a2a3a07c2e0db5a887605d3cd8e3e2b2204f7548fc6eea1d22042c8a798a91bba570637634238a6a96dcb958dd972d15bd5b)
(k 7 13 0x210b4560d6c2ec18b516b0ab8288301083151d0304aab93808283abd04f9e11835b8d00432610b861472d0c5bc3106875652c41dd9065a02ac8e2ccb87f968ade859e708edf25e91c154f7612d8d1d03062c20315d064e0a05b1a3a1689ef4053a7b968084f72d1f8d1d475bdd))))))))
(br 92
(br 126
(br 115
(br 90
(br 70
(k 7 11 0x213f50fa01490d8c41b07ca141c2f1890cc867990be574011d8c41501d4807320ee441a1098b3919f89325d0b6362484262ce2dbcc98763154802039924462ce467e0d83a310305e46498546c2732818763e86c0662f2dfe0c5e56c13afad63a3e9943413a1ead27722328cf7d8731677b)
(k 7 12 0xda118188a07e1fa2f566d0ce461148c0103ba8bb98313f7908c0d947f03c7c7b3c8d836232f500f1d033ce58d6608b6f7330a3383e8a1fa4d36359fe8d8dac1013c8ba48171b0c41ace428020f17ab08c4f1176d3cc38009fe8785c0b7bf6727ca1d45c00ba8761d87a846ce4c289fd83f43cfc4945800ded457e6cc28ef80f1ff7b3fb00f1ff7b0fd9961))
(br 74
(k 7 11 0x148dc483a858d875138580c981f1e46c2d9e46c3d4016508c98014b3489c251d805d43387a862220c59d940c8cfce51a6c1010624e757907d4b348e8ce1b174ce464e767e0047407304049e645c1b008ce3a19cc5d4010d8ce1b1d0ce62ea2e05efa761b1941c095f4ce3a3106cce0765035d6b)
(br 66
(br 178
(k 8 13 0xcc4cabe418065b491d0ced629710b6314932ba8671f0546cef010bc36088ce9662060847401358a5c42d8c5240518c3995d53ec11c1462ea01b29c43e4339ac2f297101b058732bac2f086503001805078d24963a044c43f82956630e19c02033165754f03a061896dd400f261281e6dedd61c19c0662eaca36b043383e47c0ef63281b8d885d018030f500d7e6c5b19cc5d524294b61)
(k 7 10 0xeb262d87c1d309d8b630988187ef8439dbe8c2360c41c77261d86c0e9d9d59c3132819183ef0b886265033abcf283a05e76fa035f439941199cec1f3294b8c48ce0080a0ee20653f56731750677d3b1ec6c5f1d5941c0d8e8c41b65035d6b))
(br 154
(k 7 13 0x472a8eb383a95b3875c117730c4571d0caba0e0615f065571865b1570eb0f3ace38e649d2b21ccaf60e1d6c45db40c40c3167892115ce62e818655d033a587a8e9225732885c42127af1d44e9f8a328e203089941c0fa1ea3af6138baca06ce0c40c316721898fd0e30e2c59c3e8087c362eae0033f10bdaf08410ff401c1752b89070fd)
(k 7 12 0x9e366c1e46382ea0c5e66c5f00e962b924969fa01da705cc0bf042f8f37503452e2f25e85ed20e8c52c0f84730197a8779b1b521c0c705d454f0a08654fb9b0708e3a491c49c541c6640465038d16cbd1d597bc65311c47565297989)))))
(br 103
(br 117
(br 158
(k 7 13 0x233aa3f08069f8918624502cdc480ec9c5cfe2c00cebca3897c039b897b1c4315f0be820be7e22ff291f093ed427d69c4be039b3a95ac8453f00c06d68623ba923006827e0ef2d0af7126a02806460fc0d04052292f0a3b0ea57bebee3e8233e98818563abdc2af8752b112d)
(k 8 12 0x251d84a363e83404410147e468a3a80c03b508a162885d4c071603c6c4a45045ad531101197ad02f8c0e97dbcc173a03c92d03c1d8d915ec450ea984b56959c6ad0f03594f0198c54eb4942d0ba0aa67605c7d140522cc40c840f8041a9c6279d69687818282b530183095ac8d4970e5cc11ab041974fd3bc7fc0cb43d6c4c9985a044fe243e4600647122d022b641592b458d))
(br 111
(k 7 12 0x4e0d1b00d89a876488d89703d474edf4870e8f8169adf4340a021981805cedf4063a05c04342d05c3f30ebd9dc8ceb383a0e80f818e95ac81d3b0996d3dbe8f61e2a43c0ec4d400c88021a03e1e063a5a2a114063e05a1e32958180c682d1dc88112d0972d1b050d79)
(k 7 13 0x3e3a03b72970074e4e5a04e5a1e6ab608748f0daa3994915e9942a16d96362432a759c0fc490b58610f18794750181f0c42a061fbfc21940e24d61d7841d195d6c43281988b6328c40d3ec758500c039b3ab095ac827051943ab6088ba2365038b004b6489d41f052da7c801475f08eb62224462420756e3442c88034fb244ba8ebd1d150f2d39)))
(br 97
(br 111
(k 8 13 0x579468362b121b6c4068146c5f5e0340a0e21896b0997b510f27e0380e64761786c067b6bb30467f63d8f6f20380e64765f3120d83601ab3684607626a00436160306c06f60083c060195836037b0fb00e1b93158061ea005b38f6d0580e7c1dbd80c3d5c070061e1203c2c2302c3c0c063407c3f3d8a0f81e0c01d3e41782c7c3f3c0199c7c0e1ea01d5d9801ff67097b0f1f01807abdb383f19084d99cacf60a91014857b056df5f7670d792d)
(k 7 10 0x3bb8c62d60eed63608c0cc62c459c88b39850d48d8b030072d109d8852d8d0d440a99e4425a0b0e5e23624896b1fcd40b80c17791b11c5809150897b9315839e4079d82b07ad8187c2b2adc6214c3569f25f7b078d2d69))
(k 7 11 0x17d3c09294501eb1622c7c22520a6560e07d142285792d69025676b0ce3e358d9483e9a4ac1c3e8388c25d041c070f8295b382b7d01002ce008a8251f210f03f674107fa9b00705f4374d829221f692b792d71))))
(br 111
(br 66
(br 167
(k 6 8 0x113792f02402070045474010e81cf21b8cc0719a3f4c4795cdc6b28118a80923377b529ac4123e6c9b0883e7d37452b4d)
(br 177
(k 7 13 0x36809377b195de1b4044c762e83ae911e1a0382d62e07dc744502f826d01130683801131827b0d8bb58131732d89851e0987b670d2d5705c0d7b1508a0b936561973d27a602260578297010d002d60d6d0540ac046e3a8a169a014ca26cac9b17011324c460b897012b9b0d79)
(k 8 12 0x2b8e92285802829a790763a0d114ae22b28384d450908c2e2b29456118474a4d9585846170ff4adb53f4231053672918b8474a4695c32a3f249b414d2bd31669b045ac5c41093e19704534933682c5e6caf0411d293659a6f7c5c13ecfc5ca4607c53e2e47e4cd95bc808980b8d8e83405c755cfe0e07dcac291701005244699c7c0bab8d91e0e15c8f9b2b01036460386c8f339b796505)))
(br 90
(k 7 14 0x2c4849b26505cc1d04fb2204af66d915c3f6c6ac2ad5c3b09e3ec8580f4141b98072721bf91738c468587e82e054434a0187c02370f0041a0983c2c0283a1e7643263ff66c20d6febc601c9d0e35f1841119fe91e03982024e2fb25fe02e5fe82830fd001d9358b80117232f96d)
(br 82
(k 7 13 0x1f04c18bad6048e4d50d11c1fb66008349a008421bc65736178f20f90868fa9508a566b974d0f6fea00736f71f78a0261c0b3c884342b87c94a123b062683dd2a1782a79874727c0d03535f41d0699e9a3e43666fc207d0f8043c0840115773ed280103002067b4f50f37004f20f81c842947cdc2e4c7fc53c98ac1302835e66ecd84026029a00918010d412b6d)
(k 8 12 0xb97f8cf27af00e076bc5d760db45d00f81f1cc2429e22f8a09ae10b174482709c9ac204d35042365c9dc24bd7c195b687e801c9c14052320813270353405230021a82560bb584be3884742252e02270e02e4204c5e5d3c401c027fa560065c422e5fe4f06da1843c00491819ba6f081f72726b685e1e4366d85ec0365c3b0261004f236885ac0f5079d80e15c2cf202264e20810b3804f21afa03f4044c010f4d17c5d9))))
(br 101
(k 8 13 0x1a4b80833e5c044c2afab200e01c7309a84fd0707405640b81555613506a1d170a80565f47dcd2960369a898083541888056c7dc12ebab6b29a11d065a89698d0846fe11a8011359651b2c208fc211c42720b612db308d0daaacd84d43b0f891a6a8744c17392340746898e5bcd4c128e4c400ab898031b563780e3b12c686a708cf9755611704c042c0ee4c4c428e4c68431d579592f)
(br 151
(k 6 12 0x6a0e8e5241d049162e2581d2dbde1035c6b301edeaac2d201e573081e2e6dd904c07166296815615ed4ab65281acc680380e2f8bb22d14a020b835f4a503594b4d)
(br 161
(br 105
(k 7 10 0x45b980e427669b17c20287db3130e43ee0501cd9b313c50263ee6a2e017e16fc505c175500e0e2ca47d2d8660a1186f4a0e8d45c268e80f14d07cea95898412f9784c12d50e8464db1c1def2b032959)
(k 8 12 0xbc513270e83a05c760c1d1f49c3f4acd6da0ac0c01d28c2563e84c5c75640262f8e3abd234c71727309a8bd8d0175959b097a48368ebe82b590e81807c530897076d0166195056da3a27c1c159fe8dc82fb2eb22601705d989ab837e2d9b086fc51bd55b4a51592e261581acc68229c80e26ae2a81e0274f162d93b361126c2330af5412082568ad505d844c2b03592f4d))
(k 6 9 0x1a412f144b59034d00a838b0d62e00dbcd7c38a596528447386866c0fdb785c8cc50ded3128b55037a2a9a4831034d0794501d697d9564bc1c88c2b0465fede6b554d6d))))))
(br 111
(br 82
(k 7 11 0xc72a73639bc6f9d1bc7b0082b4a270eb213a2a1fdb7858165701b83eccfec2dbc9c0a92602260abd9060dab00226170e07d3fbcf6b00c1f9053707ea2fb0ff527be66069b8543c858406c158d8e0fa0b2ade0582ac6079d81d3181b7ce8360380d3e878a89c38056f2700506dd81ebe206a78d887a1d0687f83d0e8180d7d0f82e780d0f01e7a06e5eece0f1d03152151)
(br 62
(k 7 12 0x771c02c04343b3a172163647b1c0e0532f3e7d6f1d0362a4edcb1828d65137978008e8344c6d0d8a20359c3f1b5706c558c1402b18069503c8503c94358dbcbd248905806d28a81c51306aca5428591ec649b68089c391a0183f20f736f00f90d85ab80b056f5111a07992877c0101413015700634fcb16b0232ff836f6d27)
(br 42
(br 97
(k 7 11 0x1ad141a05014004fcd6dace02c15d22f8e02f6261bb185620bb799cc22a8d5ca8e65db0859b28339b6ab80085b080a016d01c121f84c1e022f1a00405519524c1e17001c10551730051b06c06010f0b616f)
(k 7 11 0xce8b8dec2004771c92498162e18e6f7171b5165050c27fa071421b516f0739301093110121c6cfc5107c021ff07f86e743c5cbc6b1b80301d9cfc54417a808b80609402ae8d0a9b86343ce84a01570ccfa2aa20ec02d62e1e01834c643808060905c071c2522867cf05e4c055c24e1c06340101b4a0187153f13))
(k 8 12 0xde6b3987e26b0072ade6e39801c280ecee7ca0bc01133f19d00503956f511940114858210d0e836cb8e148d73a06ca5ccbc07254044cbb06c032a008cc520fcccb9938b81097887318986b1d06e58bc210b519d0212f1731c42a362002260340227770e0b07a932f2161021b103402c23fe39b781fe1f8d8011313b385e0693908262aa20686c0d076423b8e149842c0847fec41ff27a87f87ee4f51b2f03a4e82b62c64a3b18c044c748f8366fb0cc36d6761cc2cc6c10127175f90f))))
(br 105
(br 156
(k 7 11 0x184cbf6228032f0509c585236114f43ee22978a102e7e36ae0a58e2c14114fd5d16261fa0212f250d002338044b0e9e338ce022557130c61f50455ec51e32c3f717571b050f1141a0d8841b6f09f03990b98e2c6f1081b1731c594829420061d3c428b130212f453d55)
(k 7 12 0x3322c358c4c592f08b052f04c0aae00b1f70fd0507e1fa2604a825e1547f166305116c626522e04c5c1b05e2d55640412978015518e4f01370948f0117138703f4111280c3c1f887e2066e06c948a46ad89e8b10446de06aab20021b252f173d))
(br 113
(k 7 12 0x5083c419bae8074fd05d744c3d16c0a016d270221a02e0a05c14250d0149290520a0044c0a036524a13cfc1e2215c6c1435254416e4e3400c989c3978510519d6b1489c5288d64a25a7a164b4540c06c94350e14674aa0a24a1a9e8d292f01a0da794804291081a7d28476291b4f5116a594f5c8299b4fc6ca4592d15054b)
(br 117
(k 7 11 0x360aa23d026e6235842c041f2984a948b86fb55903d84042c97c428a7a01fa2e22b780b87e9f8173f0f1b9514c0601807821fa37aac076b1600e2c854524109d8523e285022b6079d8991bd21d2fa0b94c45ac3714d442f0a1b876a20f8ec5c3c7fc11a5a00ce85ac8020fd170013f0b00e165a4e8023fe1ec326289ac5214ddaacb70b1b87)
(k 6 11 0x501e5d01e2038eb60fe031a270e1e8024e01c18edacf0e22620e9fc8d0741c2cc705855c76d8701130fa1b1d05517730542c01b3109e39f80fd3f55176d01054b))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 5) 279 (0x100040004110000000000000000000000000000000, 0x11000000000000000000000000000000000000) :=
  (br 154
(br 112
(br 86
(br 108
(k 7 10 0x177320df1fde109a21611ff110bd03388fe8a97b87e2f4245d97cb8e0809de848fae24c8182a110251d7a07f70dc4fcbcc1f198bdc1030b71c84cbe6f4241fd0bd4be586e22f70c090251ce2bd2f93f4f517)
(k 7 11 0x41336f338010fc4d2f3330faa8bde82c9bc42155112f7002111ff045d6de23780527eb55990123f0107ecde74a799a085917a8fc02938fcbf47fc3f4117c5baf8261c00a1e63fabe612117c42028fb96e050367e3ee7f2748143cc9d545cbc4c87e01964bd45c7fcde205f8c03b7d3ec527af4171))
(br 78
(k 7 14 0x310e8ff8783a572780fc0786623fe9a5ee17a3fec2410101ff4d2f47c46f0cf7d05642f7612f4954d107046f0b1fb7107cc41bd01c3e6038ff80331048b2c65ee414b1503fbd32aa809471f304c0f99947f4bd04d04fca4bd0cc7e96c202066034d318247cd7a0197a413f305852c54c316e2f0fc00ca7867e5e65de0849489c7cc820b7209fcc0c04b4a9a78aeef40b27b37117)
(k 7 11 0x18475aa8aa9e05d9fb8baaa5b0b7a8eb4b006962e328df7a08f0c454cf7d2ed504151cc9ea1ff1718c53870aa0a7ac80ce645eee20442a5ee10ccded98e20cd2cb37141590e30e619852c71309084b730f4bdd50e8bd3fb6121551c403a3fe1f607c7fcfec2f0ef0b890d98e663438f4e2258a8e2b341591fb2d)))
(br 108
(br 162
(k 8 13 0x4f8f86c1412e21a8081d8b074d4350f13ec622d8c45e18599ae8a8fd80751e62bda1e0710d35458883a8b1a8a97b8122299836d52421a03f63f8945de8eb38a71f8697a3a1fa9da4cc5575840f06a2a5ee0489f4533314331fb86240d8b155d430fc3059dc41f898088b711f888681301438e527f044f53fc505e67f16e2123080f9f9798923f4f58b30419aea7a85327aa3982531993d5c4ff141d05e6661f0b351517)
(br 182
(br 90
(k 6 9 0x3a74938223b042173fe92f054069360ee209b77211d156101a420ab1b4c33869360e3ea4dcea18c66701d068ffcf9093e0d155105)
(k 8 10 0x1fb36510a4260fd8059f9b27e19504fc205474150dd907103c38989b3327bb61054378e20e1a06874c62ad226f844382cc6e28610f763fe5e87eb089803b8b1826d0d8c7d5490b88683e82b3ec2423a0b120fd0c2918fc2875a108e8c7e1711a4151a6adfc0344c5f7642c20745400d3d45d36a270a189e276a6eed8554039c66c3f170b171210fca43f275107fd19cd8151ffbb21610fdc5))
(br 72
(k 8 11 0x144da03a2705518b18404f0a9eaa2438b00782db321b4557403ec2074457ccbd074467c4c6d30be8a207823b8542eb38980c054741226149b40d7ccde9ea2e4d9da9b610bd1302c480a1fd8b4308f1fd8b6d00fee2bf8d38621f3e8221b3ed38438b36de807525e617a5e8997cb6a7a8b809826034f517c505f29eada0540a3a0cc3a0d211a42605bd8f09f1f55e90c0d340283633031f5278b513f)
(br 202
(br 42
(k 8 14 0x2119804084363a0a13150179acc8ff88afea6d84110611ff112f0442e8ade802298ab88981a8d86a6208868a82b682a05e08b4b8e2b780a0980818445a4108ce111d6113bd15024131503a5e86b381a9f7d05718b37029439786d2f0c26d1113a74f71b49ea6f5bd09c30e2b49164f84714bc18ca44f8a8b3689b88b83a2701a15c50342b16d23a62cbc0ca2710e28b8f80622853e898da0a9a83ea07454ffc1b812f5849f278b0551)
(k 7 12 0x108a8030987d3386829b89ea2ee206874fe0741ad20f9f44c0d0e82909d20fa8293a889a5b938620d6904ec63886828c76309d5d0210b089a1c58a271144bb711c40c9c044342ac20221b169d430c62aa20a6a0453423dc58c0d99dc4341451568240d144029a00835240d2143b09769d71136d))
(k 7 11 0x8b0bcd445841788b683382cf85e05855102a00c280a03116101d0767d9d0a0a0c20b166d09f05673503519905e691117ad20a82af9838c59782f0eb384419e9c7e316e23887454167c53b3861a77d6f37314c24f978d238b78c2be69f7d1bc0772d7ccdece17cc8b9f71090317)))))
(br 96
(br 162
(br 147
(k 6 10 0x2ee213e36e2ca0842153710d21492110849f0305e67ea62e5e00d4541e7e6c3c0383c4ce1f81e14a62a8227fac0fc67c1c55740fdc7d243f7275160daccdcf81b8b0bccaf3f7c53f1763)
(br 133
(k 6 9 0x1dc4047202e020bcc5c1dc43c4330417163016701f890838a682668a02d632f734c5dc47e220fcba19a0a98be169ab1833210d26654b3b185ee3f2e8663f41537115)
(k 8 11 0x788b916824e4d9a62e07898da653417101c71010cc1e2164cfac14dc4b471330e26653419f14c820427e2a7335d073d451a42717001e38b8f82e208788a6cf3e00b5917033d393ac020069a02c7ee078ee200ca6477100d962c9b1fbac8b898480129a6863070fd12471f0fcba0f8fd054dc403fc2c7c2153e164f96b883824e43194cb4172e8698916878b502e2c5a5ee5d1a4a90b4153713d15)))
(br 182
(br 82
(k 8 10 0x1890b381c870542c155305442988f41c0c3d05e3fec242d20050b0d0700b530d0bd5303819e8a80f829780e7a1d87d3729828690b88130bdc4047202d846671d309c15715333d661f2a4a27e74b89087a310cedc0d3438863878b8838ec340708988038188fc91371151524263838031f47d1ff3f9f512144401e6c2c0681f1c0301d763f24768fd43ec0ff8fd5367fe8fbb35150563)
(br 90
(k 6 9 0x319d606b898c9c01d94e413838c7210d7100b0fbe30069ffe587dc481f62083cd360b854fc2e758c1411042e2760020e726210f482fcce8b9441f9274c4400c7d6d4b99deb052f)
(k 7 11 0xa084340d038980507277116e0600e54fe019c42c61579089a6806050b7330b10a691e21712f1340e150c4ccbd5a81a31328cb6a3fa1340e069e38e2e462424f161690a51e5de381fa3c140527bbaf630c60a0441d6e2998c540082a0763c907ea663111308f076780e22c60c621e3c9136c6221a0ae21e8c90441da4c43102d1ecf6d89222c60ab70389)))
(br 192
(br 167
(k 7 11 0x854fbeb1865ef2f5b83f3497adccc1ca3f1850e56fcf9aa982b18a85ff098cc854f86a3e0ac65ba68850507066538f24a140ba9cf9781ea132f97a3942e169a09c7af9815673f0170b130549a26e39ccf84b8805e2cbda44d03a58fa17cdc49669170927c1f89983a282f8fe4b4077185153d)
(br 117
(k 7 11 0x45004a74a0054c05171f0c47107f8044dd2457d22d1e5aa2cfd3e08434922bdb5167e2e5104c090981ae33e18ec6727117c4cfc9202ce1d27ea2368c66d1c54cfc06144506d0b49e933)
(k 8 11 0x1d2e21680f6a7207f7622cfb8b6845049ca998c13efa853f10abe07e1ace853515632153e11f9235631f13ec60e12c35215308f2d12f1d8c1f4fd3f8e42ce1ae20a025942704a698c7d19c8a151f016a633b1838ce33a148fe3c925808076311efe0b53097113024070b90a2a1605a7ae242214090fb5901413160a82abe038996b183d27054cc050347a2ae209854153f095369)))
(br 202
(br 147
(k 7 11 0x1b6315215441b05aa79f2f30c41a8db19a6310d94cbc530d58c347fc4427c454c31989a62d2f044359c035c59c639f75be9b863eb03431f58dd484231f5beae8aa318c74797b8d782f31d8ebf141ff1a5562c653182f92f01a1b1f565553517)
(br 117
(k 7 11 0x2ec08a6de8bb513509a5f22f5347f5b4bd3a5462c10b88a225d34424b8858e2eeb20675c5b6bc0cd9c2262088cd14269c92449b3a9022014ea2d9c1b859b535d6e274a8da8334500890a6d9d48b7012dccc18e759c974d3a48446f4e9510a6011ba2c6d29ceb389d6d072539d2ceec2d34e921712d)
(k 7 13 0x22ba422eedd6e2da22a998cbd5789a53b501a0971009e52f30a6223fe371c5d6bafb12044676e18addf62c51025c46701ae242fa5ad2031a9968a824f46214536dc036227a2a138543f30b54d347d0b9e84addc40c45916aa26baed400a696a3af41f3ea8814c45342a3e0d02e4b7d0db0e0b8683729e9a688808eb26be82e5311097113)))
(br 222
(br 196
(k 7 10 0x660145ece09ae2be63d7d11e5e67a609814090a99f4c09e519a983d150925e0789ef58fa531989571478f493525b8f43c5340c4d04d03090ce1afae2013a6630240d9cfdc0843eda48b0a829828690b88590fb2ceed35841989a0786198130197b82605d367e505463670fb8f1f415033d2d)
(k 8 11 0x2f0f62c22978c2261781e2533d030711f2f3ac4c1f1fb81e2533d03af5907afa3e8584528892225e135303ece3283e9abe64903c415533d03b50fae218c9abe60603421110ab48be200d44221f69a07ddc108f8be94dc584030a8217d3bb8c780322be9e9682655458d4098e20ba619a981213188bc0cd17ac2a7a076a0246729b889853710503111199fb89a635f30129a2985e6220e153d032d99))
(k 7 10 0xa199081302b2934d2ed00a4da92f3030066a09f8b6fb039b01426c589a69c5033f71719d4e00ae2fbca0159cfdc014bfebe3ca02812261f71e3d2148f428985e2989b7f91b8fb8bb885710248a7afa5ee178e233210158c0f885e08b1829fbbb4112f3037f12d))))))
(br 90
(br 117
(br 101
(k 5 8 0x1d9c40a58ece3e3b3901f8b87ed9c610ff39310cd0a19ab8217d49e9)
(br 103
(k 7 11 0x1f83ea43eb9a080a523d22d3ae21b84f8897b82205175f50a6663d0e4a64f09ebe22c58e5cc050564396107ec33df37dcc410dee205b10fcdf419db56d02fc78a7166f87dce803e56f8058b5f9734117ce61f47ec843c27af87eda8bb551)
(br 105
(k 6 9 0x1f82948f455008f5640da3c0d8b9fa141080ca40de38facf82a8839070a97733952aa7262084f51419cc41f51f0a4ee367e01837ca0d80c7d67c110a45381a98505eb)
(k 8 13 0x14c3f65b3a14c1e61fb45a8d883b333e87c3d0ff4581abeac20520aa202f580b8fc059f0fc3f68f0f5136d88fe8b3680d5f50fc3f4a26f1029bbcf82ba41b6642c2e24e3ad1c03bd0670885c2675c4a20113907e2e07d607ec3f179d71093acc4298cc0e7a8b1ee063d6aa1c6e45a8f0c4a6740fc0cc4e2c35623c3b61711d13ea2016373e53108175306e7e75c405eece3188989f8beb3e85eb054b))))
(br 147
(br 111
(k 7 11 0x11e05d7d429f5944fc6c33c781503fac2c7ceb2e85ceb4e99c8f139f99f8b46d8c8f3ad94611847c417d66e7c822e4e0e1f43b53c747816905471c4588546c42082a8f0f511045e767c63a5876054ffc2d2fadccf90b08e81d2f9b42d630fa67c721b101b45cfa8ca80886cce7eda10a891e1b23c2c670d842a78e2f3a058fa1f1f43e9f13837772d6721610d)
(k 7 11 0x1941716b18c6da07f610d0eb7a86d0b5652d8c544fb7a82916ce82ff07d96a7b18c60062e671f05c6c7d40d27c7436aecaa20363ea15310365f300c05ce8fe0b551b3f311f74683606cfd8e0d98826d557d67c5a8d9f939c8428fc7d4723603c47c0e2657cd0a05c2cfc6c0c7dd942913a146b8589c3c215940acea58581bd9273f63eb))
(br 162
(k 7 11 0x30b88e81382dc5842997b977acf405cf5c40ca1e27ab2170a46727eb391dcce330eb07209c49c5e342465010b093b3845c434070670e1605ac6b2eb4b0219b61020b3cf8e8345d0843c1c0bd99054f2ceb00eae99806d30f9b610b7115)
(k 8 12 0x248038ab1874091b6a241038a9ea580d8a9e84f8aa48eb881b85dd67a121640e7a62ca054c231a8a581d6101e17ba99e87545c4b4012aa73d608ade7a03f535539eb4b1b41f787b70a241951b6c4170e922cd87e9f81602cfedbcb7069096b0b880e46848df4aac5b41b85c7e1fa02c3f4425ac2e25102f7073d037b52a9c82f1a120fd2cc7ac0c01e6c3d1ff170dc3fc3f600bb3010761b36e2c20fbf5876b7510f27))))
(br 100
(br 60
(k 6 11 0x824c89a2f9e97bb8b680bdc7e22156d75a6815410b9ee596a2d46afa9d605e2cda2d0339f97b905b46d170d7105)
(k 8 13 0x170da6f6a0019fab79bb89682ebea469c4eb050f05c1a43f42f8848357d45dc4db8a4585c09c7dc05634b00d9f2701c1a0ae2da27c9e231c68a8348e424690d17d4145dc402b8b6e2a0831b4c688d27063698d15570dea0903139a4ca7a01e5f5024bea8223c05c75f54f1c517027039b1b8beb123e8155d5f5015025bcfd40cdc67395740fd340dca6e0f066067d01abeaba0f40ce90b0ce110d630f6f9b2dc3710e232828123dcb89ebb3))
(br 110
(br 76
(k 7 13 0x21c2108ebea9d00e26ab0f1a076accb494380d2992a060148aae17660039b175f501c0203a881b361fc64e0bea8a7a15c1427c7ecf66bea1a42e200a8681cbf47fc1d510f2fa8a25a2fa83713cd83aa21fc627c7e5f51713e27ee03a760e8354e7c704310685a8f361f3a03c4a20754704ebed01c1d06a389e6c3c3f09c8f360141e3b2014740f11306dd9fb8b83f1700ca62aeb5d554b)
(br 78
(k 6 10 0x17d4a4e207e5fa527137063034b09c5f515570beb3617b63369d209f94810af44ebeb6220d7b88b85a171c401fb29679f1d054100cb7270e8bd9d710f51)
(k 7 13 0x27208294b03f5c6747109b170e226833a554b5e86f87ed040167c3c3d014670d9f41b37127e10655e81c6887710d93f9d07e2eaa9627d626c3d6e27007c134d3f361e096d309f679b637101411300f27c3e82e2c60bdc100e6c3c67419f1d055117d4829d10f1a2880bd6caaa9e0e266820553a963253f3ae21e388fd8dc00c3a018743e752c42a7c05419d71512d)))
(k 7 10 0x2b2afaad40166c18cca07365ee17aeafaac8ca4380fb8cf240d9407f47f62fd6503278d00662130297aa85e2701254cbe76652c452f44c0280cbe4039908f2f5902aea5aa805014bdc418978bd31048985e31054b11439018bd0918978310497c8981b2f054b553f6d)))))))
(br 130
(br 102
(br 86
(br 117
(k 7 9 0x214224ca14760200998fa3788f86e9915e827f0a0fe1402174fc834e37333d0456f11cc05c42529053332904e2933018d04403b88447c930b82c967672120047d4420a4452c9d025775f013931)
(k 8 11 0x820cf0c8e1c024a51402c02ee03098d00623d29a0cd86135dc043fbb9486619ce86762161208f330926978807a4199f455b9bb80823011505214e679e169f21489dd70b9f1f406228a7ae21182a310ff08cfc0047ec8f54088f8ec6202c0e2e05918a84904371fba4269e90e3d045347c08c7ecf42e7612317d08c4e169033a0ad8c396e9a389340e35cd40771153d02d0e5f1398bb8094d0fc2325988463b19e163e1202dc4ad4b153d0339))
(br 156
(k 7 12 0x2497fcdc0217d2594760dc33554d178059b998e82aa98ccfc01667ca0166b3a553f854105a16c281667860bc2266e66e0eee6e21981d2ca1078b7b8de2a10dccc0fd4946bff0a5e11993d45014819c8e816b8c28589abb80b3503393d15)
(br 186
(br 151
(k 7 11 0x1242c743d08f51aced8e82a9cef4c339ab8e94b48398e998a41e03dfcbe19846ee0f0b0171002ca70f14215532cbe17abf8ae422a94b98e9788274a477141a9e972a315ca475cca306c121651812523a8701673a33d9f70148ee1e280ebbcdb99b8113d0d4060e2fa80c260400b09bdef5f5075dc071e8e5291d035939)
(k 7 12 0x3380cddc47f35d7d0e059e9c84d71e90870a64a171a12135c42685c3f49985e390243a520b78f92dd642d340b0a5ccbc14e296401731d7113a6a17a7c38721c42c05be80ce424f4ec09dcc76725b8e407484371f818fa88948721c9a85e694f87084058e82f0b3281b4812aa9cc74120edf40db9bb9a90206d9429090b03393d31))
(br 196
(br 151
(k 6 10 0x3a33b301bf983adb19844052e6e23a3d0330c3d730f9b11a123131477731d1f3072121d1965f1d00b098702474b6cdae4f41)
(k 8 11 0x742103a061bc4bc3ae6d262748e4c32785fa4684a5f86161c8624dbb97b9948081342ccfa42deccb405cd9bc70c9e630e168296baf88bf714b204e29e1c500c74d59d2161f9b37896e182709e6572d71bc4b47ce93284e122f0a474cdcdc427b489e6b8b437897c28119b337302c5a6989f712d1f0173667868a0bd732d390e438a299858481a40cb70c9e09b357d01824e47f044742f036973313d))
(br 206
(br 95
(k 5 6 0x1d4381d73710aa731d150750e0eb880f1ccbc4745407b985239553de1)
(br 77
(k 7 12 0x59e91a60fe9712dc0c5c31f38f72498646531a5cb1435731329373e124d64c51691ed7d317ae1b88086904a093fb395503dcc002e20a4fece4d674450a49472aa04b9ac839091dc1e0e8e5a6464a21493333ea7c8093917d5c67caa8b867a1887441104bc41d0f10a0f710f303e07841988ddc1e0781e5a7ea1e8743cf0c6a87a1d5f51aa7a128e825dc8c49ce8121d55415915)
(k 7 12 0x2fb880ce9680721326033a074127a0155590242f1fc25c4391511a2f7f01024457f349e8721e8ac3e986218978723a1c27f292f1640ebb9641d17954b3825272022f4e43a2a1989cca06a77265e008bc4593b948eb881cce8fb37260f3d73)))
(br 216
(br 56
(k 7 12 0x8d5b876312983909006d26252220ee5212078f8ec2fa681252221261612a70bebeaca6f10799b896e0ee53260ed5c52a6721d277d30eceea6460f0764dc4040300ce41f542ee720fc0f8f68fc3da40cc419ae814b98de2d32d711cc9a29e8720be0b010b42d59395f59334c1e8274c2c34c2c040584874e57d40e9c819183d0eb481d2d710f15)
(k 7 13 0x1573931f883d5539d0801e90e4391a444a50e1c80cf4c40e8f554389eb98a878ca1887f771539126220e22f092933046413b9c8a877230395f59d9301ab0390c4bf4d7eec17949944e94b482a72060042a46a15d81dc042ff824e5a62bca461c4043915939d08a1481876727a15550b01880854e41880978457d1169c455f53d937359))
(k 4 7 0x22335d0cd041bc4f4331bc4f4721231e593)))))))
(br 112
(br 108
(k 7 10 0x5b8561c2f2903d26e212e1c2f290cd26148ab88712701ae296388bca70cded41f70e93733710dc541b8e83a0ec3c35c48404436843b19879d25baf4c4de1c07dc041a4dccdc49c04db8c45e536ac2034c62a0681a749993b8809e90227e3302cc68ea13129c5)
(br 111
(br 78
(k 6 11 0x3a405d7d45f096703f61f25f51f8b33f0fdbb8886856f4134af8f5f3f82c99c781523c30b4a848d25f30c2c352c1042e0e36846ee021a0ee174d1f02c236d33e927)
(k 7 12 0x14af45c19c38338f4b134677a0e824a505643717c16265841dc25e4163f60f8ccfa413789bc380b1f1f43e1e20cc1d1f069ff8798157f3209b81f9907cfa06b789bb090d980bbd17c19a088c2c41954b0410d10456ac0a60f97a8aaf8a081f646170eb25a05c7fc092305ab9870bd24e9229389900dcfdf3327af413a42f04435241703b19ea8fd9189a334187596d))
(k 8 14 0xc4048c7ac199dcc61c0cdb50e1f2037a07564ebc565031eb550155598b1818f5809390680633631541955906ec25bac8372c86888c200bad18d7d6abe2068bec72a82b21aa1a091058c7ecc2aa2a5a009019c988f204858681ee10566b4595f63152dc1980c7e2e539b88c2be3c0c2f8a87e06c68263d78a960c7143159085b41d9c8c61c3b8250e1df14da4e7236a4808bd1f1d801ac8230cd0494373946e3f1703c54b06f8a6d3931eb2f)))
(br 108
(br 162
(k 7 10 0x10a42dc4cc243a009262eb0821139a416663f61be1193c517710d1ae08933710b29630610b358706a1e3a3164c550780b8b5d1fb02c2263cfb43d841d186d20b71084c60b35170d15)
(br 117
(k 7 11 0x214660100b610ccd61c01199484837228ed440f7103ee663b011d0760926aee3ea0ec841099b4b0a888a0c67ea24a0feee0bb5079d948931a8b8423089c43160a59c226a7e308780b291adab88683085d8aaab52931)
(k 7 13 0x5107103878e8a90e06b888571033a4e9010f27132a21703771035462c3101ae206a8c580d71035471451a30fd3f07e62ef82c2903c303a2a06b89b8310e83a06df990c41a7e1882a110d376102951bb86a8da809c520b8fd85dc3545540e8521ac20442a1b120c21a5ab0c53611d15a30f69)))
(br 90
(br 117
(br 133
(k 7 12 0x3b514b003e544cca58c42ca084c6662a47e5f51b504f41f904cd451459033b53f510444a521f93fdb4052419b18da07b88f671294b98520887bca8bea0fb101039bb808c20ece4e3183b510b36831948b5641b519502d852c588b4c2663b2171)
(k 7 10 0x9c4761e8292113b88da36808e4104ccf4a525144b01fb3b3913b88520447c54dc8b4ece61c290a565d6ca12082520bf1e47aaf59cb284119ccb23bbb79a4c03d876430b1faecc3fce61c309c82aa758ca4447a016824a0a43fc698dc66171e06038ce823739eb4b31))
(br 152
(k 7 10 0x189481b0e03733251d86a8b18031a18872020fbc3945940fd8166e3e037650dc9c7c2634009bc41e763a02e4e0b8826e122671c0f1b9380b38a20fda646e0ff8780c28378508420afa86c2ccc9428cc8698587a97c5c170f3b0d71)
(k 8 13 0x3a759e8039e9880e2ac6961e875c417c167a62ca06e1b8aac9458c429bc447999b824059b83c54f427c54966e0f1d712d08a7a18f59956e4f825d23386b882a8e4c7ac02c24dc9f8571030c6023d0748fd97eb981ac2e2eb0f27001b3a5a5559633d008cb435658c55d60558e340d6501e164503f6173900b8093c6998480b5900599cd879bc584342921cc6210d184b4eb0ed9b0f610b15715f5)))
(br 94
(br 117
(k 8 15 0x30b0cfc02eb05c31013265a0cc5d3ff0c372fd07ea66175107eb8646062ca0d4f415901f8415195454904c83c7f5207861f83d842099837104cc2e1401d6b78a2833450ccec35a4f410ac2d239318703f209c87e0f10abe1f8de2820f03a90880b410799b498f5d98216502e991f98b49323f6d0252965010410836661a9228180f6100682b266018345da4f410a2169330d5155)
(k 8 13 0x10e0410bdbcb2c81076c2c0c8aaa7ad31a0e8f4578465ab200f867a511040e2aaac6270661d1f7076a21470d646185cf4a2aac69fe185862aeb18c0bbe9442a1a214826620f58822a620035d61390b4ee1ba7f815371181e18667d0660e9fe410d3d5901a2a01dab5a98be8de28a146644d8387e182a3b19869eaab4a5805989e87a4e1887dc3139145865902133250c4e554f53fc0d041590821759033d316965))
(br 100
(k 8 13 0x3e6cb58cd27aeb03497f0cf4b40545a7a824ff6d9d0106d4c5a7af152c270f5a63475c5b15940a9c80761563c30f2d0d1b45a461681ada8205f53320ca9381b9601a4f8aef878bea4d878fd8179918fd82fac99c8ee3f2e869d21d82bbe3f0d0f9bc30060a8343e6c0d41372db300d698b04985d7c353fdb4150687ec034983c6327f8fd80eda4343e6f0c4c9c81a9feda5b3a17d44ff2fa905a434011c8174ff2fa8689fe6fc20353fdb45f5ebc571)
(k 6 10 0xb27a082556931655b82cc28a51405903b5694112c079981e06d2aa625e2dd34313893833d06152c1bda8fc33414912c240293341251bc46e06394b312f6d)))))))
(br 162
(br 151
(br 202
(br 96
(br 119
(k 7 10 0x134815f9bb0fead40e3765f25f8fe9488f1fd17ca6e28712935009025c42ca4025c42d341d0489c48090158d2cb314f0c090254d3e1f604a7f942ccbcd4c1f93797102405a94ffc74bd3dbf2d)
(br 133
(k 7 12 0x420b4154da4428353f1670ce3a168ce526aa60ac6024014ffee502491d0234ec316350b9052131805230b891f334c021a60216217718c440096c282d79108262d636711616074021663c911634c4858f99988b33949344b349995211a6d3e4339f6f968162d5aa2516260bde2c2d873185a3369115371)
(k 7 12 0xb63c0f74794c8c290a62d120a42cd438a9968f8051f14c4d34ed8489a21eac9f198580fcc8c661612a6e20a71216a263dc58c044c27c164597bb8a985a292697a08976247cf6c2f42c7ccc614c4c199dfb53e16e20213e42260be24317720bb72a6d202d04e2d76e45e82c4e7d4dc433cf88902f16e45207996a9b1828e8a62980805b8a6871532d853d)))
(br 102
(k 6 10 0x1343a0e66f0c1484c72120086f5b953052ce123a089e8d30121cb13d31474bc43cc1c8486603022e1a8331cde8085329006528bc402a71e26529c848a6b136c1235ef3deb)
(k 8 12 0x184344109c5023bd0a61a0a7864612978ae25e20cd84874702af44eb0a58c200874170dc5716f5124008cc2e1c61017ad2c0ce530d00cdb0802b9148cfadc4d4bd0c6ce330336306c994e288b231fb0710d8b1a80d6181a292f171c51702994af44c2443898080ee27177a1601314bc42e4857ace0a3a08434c599845754a1a4cc2611152660089afec982634d3d4cc5311170d611f3)))
(br 226
(br 184
(k 8 14 0x314275c62964252c03566540125320c3886ccb4b3c52f1002f096cdb148907a1e0787f0cb6cf5dc412d8c16b9b8ac9a8048a70f146a3e605a0ac61a434cc2981ce42407881cd20bc5034d20383cc12330b892e42d6911f8a14c48a65ac60a3a7083194c34148f1d1fd0163fa6a02cc63482d4c340b395903403824e4630cd4c35a4a94f83cd3609034cc2c1098ca61a4f8e82c481d0754c3c01e73ea63a0a27c1cd317b8d30ba9648f8d31f09392d7143)
(br 182
(k 7 15 0x539f0d3b47cc03e98c73f1a03303e2eb92c0b41c150d8c7a06218e84781692349e87f3189b2c9b0829b3f1648e49b531fd0b9f43891128617a6b83cfb18343b8e3ac03b18c60a0b431fd8f0343a5e38a1afc36618c1a00aa67fe3b3e1093e7203c42d4cf50cb5c4711c5b22e318f7ac084a6e21a0b5c474052489b44828b67d8c2d3d4335)
(k 8 12 0x4f8e81d079802b896cdcf8e20b5c4147d4c06b8874051f0f101406a3fe9b0a7365b3ee21a348e4242d1788d43e6431d6701a8865b3ee201407478e9b88fa98069a90c5e2e21e20240104bb87c014742d0d430b3126a2f19f7167234921c54db635dc4041b3e62829caaca597899a082f10cd3c02b88c611ee2631fd9bc30f43e332f3435910d86083677a4b2f1c5066028f8598e3d0e2163e332f33517)))
(br 214
(br 186
(k 7 15 0x13b317c83a3194c370dc62c710932f54db88330055f92f54d89c7b1e183def034ccbcd650c1870c34131a4246909b88ce2c7cc4b000834ccbd52f14bc438808f41e808bc43d34e4d3e72120a5c40a4f9c87f55367142f5592f11dbf07bde3314c16632ff0393def0d3930b332f335)
(br 180
(k 7 12 0x9f5309390d39f309a7d4c06fc3bb89ae0edf8d4042f11c9a6ee122fd250a12f645a25ac978998fd8713d06338cf828e829cf9c8487202b189a2d27c81fed35f0983be499336a73ee2021980b1f3091a6120132cd2078859dea4a622c5a29cde190e04c52b2c62114da617133ee21a8613ee238a34cc045fc68bf2ff4c4c04bf2f1134539f3909eb)
(k 7 11 0x343c409016b8a18d66c359c2690c1c1b0a4f8cc1ccf97e3513e4f97a80b8c290a5f978998fd80243a733ece3300c670a864290a6297899f5a080673e1a60838d30d0902619d48681a12bfa3e6c21c4cc33350127233bf9b05333849c8853d00971291d8f907a03cdc43617b4a90e82405b88241c9682eee7cd340900802ce260a69629b48681a0113334393)))
(br 184
(br 96
(br 82
(k 7 9 0xf028e829858994e3a9a0027a008ea390e0b02cf4a7078ea9b884da9c7ea0b923054e079fa8130107cdb887ea174fd41f360aa6c60c60eba0bd54f7e3a016c6a60107eb3617af68bdc7c76de98c2f59f07711da5ea3f50939)
(k 7 12 0x390bb50e22f79b1c4bd418c4e5463172f359136264f15f8120591c17aa6c2e55c5640141ad26494c2c9b17b89b8c58b20e83ad2630539635c3452d2074125206eb858c60d14cc217b94ca4744dc62c1d14dc4737e3faff2053210d7103d8c078af4fd41da70bd39069fa8674e1dfb5a61ee216035c453b887a94e220f6902129b886874ed3b66c1da70a6ba353f5630589))
(k 7 12 0x425ae26f51a8ff826c4e09b201c3e27b4ed224fd40fbfc97bafe8f9b082961185c4295e92ce3c2008b2e25a03369898d388390796862b18980ad31a44b141c97a83d7f90f2d71e1d7224712d351a6130109f711c44c040aa6a73645a1e39b0c6196a9d64e6fe6c2cdf81d06a12737e1f3d917))
(br 208
(br 96
(k 7 11 0x93893e3a460f03a09165c48c0edf878febfc87e21a4cd743182976069523487c9e87a806859f8cf93e4f8089b89181d0746ac60a01cd20fe85f0a6c0f10cf25535fae21f120e8f40f4d00123428213d0f477110a0a47a17258c08f05b897acf827dc70cbd4f48d0a0e80e069b0f392d)
(k 7 10 0x891f3331123e61e0f9afe816b886904168e3c3ae3500239c3bf2302d71e137a8d4388f81dd90716df87cd86308dc4d4231f3041718505e38a6ca2c7cc3642555177e00439090edfac91bfc872209c6350bc5648dc40048c1e7a61ac4746185e2c3592339bf2d1fb))
(k 7 12 0x35c237122d0c1e8883f60eac9187a1d0fbf274aa0722e86b2078048767ce45efc04b383a09770123f64606343710ee29377e1e6b8b20e8ef393d55bf072120783a1aebfcf080483c40a4617d7023ebd73acd52c048fd872ba27e6c3c0e97881d9f0f9c8bdfec89bd71a81ab19a61984e7dc43c2a434120e427bc0d02c4e7c058699b880e094167c6933635d4389))))))
(br 169
(br 147
(br 161
(k 7 11 0x4d92821c85e273eef0650b130f32711bda10e7d042e0bc987f833b1a18a7d604cbf394304fac8d261c8725f899397e5e631de139f3bc26bfeca2e7e27fb406bbe2d9b9f0f1d7be82171a6ce14e6c16cd97a81f35729efcf85e4c29f582f679317e3f65fa181613eb231de9fa5ea7cb041e61b173f71)
(k 8 14 0x27f1cb286254bdb1c735df083ae1318a4641218bdc36ca7e02f319a8786538e280db2af9806539f350416535d917df06c0bdca40cbc14e2867b9149ab180603cef482a61a8136be28d43cd8cdf04fd29938526b3629a0aff8e2031b17bb28b9ff5849630425e0bb181a29884bceb21b19a9f82e1682d630d45a43be5ee03ce7c35c5a1e6c6532f70bd6710efe9c985eb385c35eb2f73f7111))
(br 153
(k 7 12 0x3bc5f9f8f4520631c356b9e820df9ff5b2887473ac2cef8fd95041cd94fefca47c6346305e27fd62618fbe6a0d45c1a8bef8ca6b9a8523f705df9ff582d01df9e9c81fb3d483f67330e4de21ca3c7a82178907b4138e4bd41c969fa8de2218d45a73bf263ad7e5e22090d9467393f1f117e435906a723386ef86b88c838a3505e78a8b43653f1771)
(k 8 11 0x77079a0c683c420c691a49b28789997e4985f3e863a4683e63fe22d0c432f04fd71a82699a65e3ac9cbf1a11bf3f04d96cf8785c4dcf93e2e6ba0ef8862187888c5fac90d07b40f8f68fcc4d90cbd4d7dfd39313e174fb1dc33d3c9089fb8822104cc0a7bf7a348b50cbdc446b80b34e2a18d77c5c1fc58222e35c0b437734c45341734e4c20e397a3e6d71a78e6bbe648869a10d7a9f78e6b87cc53438b3f6701710d)))
(br 175
(br 147
(k 6 9 0x651f8c7da360c6823183c274143ed070fc447286a09c161f135293f630a7ca06a3fe41533f2feb)
(br 133
(k 6 11 0x2202697a0a19f8081fa5b083ca2904070fed4984bca09504fd0ccc19ccc84f208266860e209846ba68fd84107047d30b4d430171)
(k 8 11 0x35dc467436333093d3087a64f9187682d0cb504bd5c469c9843ed01e24692d67af9504cc5fa098462b8affac22cbd045fbf09a1f32986793a629cfb8a19f808eb1a7265f8a667433f208831a665e104cc6510d7e5e7e0829ba620cfb89d71a02468bc86bf1d7ca6a0fd93e86e20307ec350d6ffac29bc97e268b5c67d0cfc4317fca3f1caf23f64621c985f9653f47ec861177e35e5eb41333d45)))
(br 181
(k 8 12 0x1788ff240bc45d26f2498d27ea612104bc41097902d23c93c9838771059c6933a18380e01d9cbc0f102c1d2cd31244a90d34fddc1fb8ff240ecee2022605ac6e214e4da444329483a9607ece82177102925808744b0a4291fc5b8a7e8b8584b148b8431d104e2cacec61c5ca86218bbc85eb08f98f41f3430430f9b08f42c5a2f171212500e4f87880f193614b0bc3e6520b29e35650d52cf44ff687eeba1277d041e4a9495329c7cf7e4c413f4345)
(k 7 11 0x10c352f4507969b8b38c13cb3838d71ab3828b8338481ce50777c3c52c1f31a90ce41643f616f54b04e3f611f3385ca339fa1899a6038869aee0f98d5ae3bcd487821f9b18139b0ff7d4c299791e5313d3677101017d30101d8ca64f86a43072f518c4fdea9b4e6c1a9483e6434d07cc86263a35c9f360a716ff21fac4a1ae80086a9b53610d30553436704701d3173f11)))))
(br 170
(br 113
(br 127
(k 8 11 0xca2f100441dfa32cc8d38855048b1f33701e650f9ec96516009652f15905e641df1fbaad18b85083e67e030a0e3923f011f1463e62aa222554412ce275c41024fcb34603c1fa8b2cd1979c7ac550ba1e5502caa7e3b43c0587d9f8fec482f53704f37650441571893f0cb4653b1c9e2f9519faac58aa0577d05640e888123f011440887ece623ba7039980e324041e05ee3a7fe14c2f1c0fb8f3715712d43)
(k 7 11 0x3b188781a428c40b5c75d4643154110c5107cc5486eba310cb43da475988a105425652c3e65e200eacd18bc4ec2442a883f23cb4d5c434250882ad18bc38a3552083c8b3f0cc225a8628e14760d40fa35d25eb312f))
(br 185
(br 127
(br 116
(k 6 9 0x5e2b25197b097a259177e024e05e30e2a1665516435f843890462cfc05c43fdf86e7606efe892fc8c3e45187c5126e8210dc57a22dfc018fbf3f1509)
(k 8 10 0x24c7e2207fcfc821c4b41f3610822f17159930101f33f208485ae22a17883c820568c150ec06fc27a8a978f28b81c6ccbc4a73edfbf98712f1013caa7bf6f128c1e539f8718bbf1f302f258e824045f848a82d45eb82f0496dfb8a09b8371d4282e120427e2f0dc7ed222625397e2ded0e27f45dff280941012b22d45df9b8c908cf8c7bb3fa2efcfc042d049a4094d14e7e3e61930e7f010fc1e34c127f6a01ee57a092d0b711543))
(br 151
(k 7 10 0x2375f28a238f59f83d388223adee1da5ea3f135413701b9e96b883f1371d1d672289e8433d710e9f8780e1f3198743d35c5a1ae20dc740a68dd66e120a45a866fbaf5dc504034b5c416df80b2d431d0f69082b21f30b4b30f93ac1f28e3d0292084844dc76fc0826e3b7e2d712f1)
(k 7 10 0x3dbf370b82e1d02e3a5e120525e726903c0f4b0f4bcec01c3cd405884d4bc07b087cc17d7690b4bc5c43407a583a212f0740b0740487290762e2e948bc484bc94129e83f433383f43c90b88bada45f8081e2f15f8b86a0fcd4bc0d9a86e3f09bfeb3931)))
(br 95
(br 151
(k 6 11 0x1e81f3371d0c4589a9e9461b8e4b4743c5e81c1e620d034cc458b435c42fd533ea0f90f1d6903e6bf5f0e85ae20f9b09788620e40f1f3610700e722f107c9f1103c3c40f071f31d13)
(br 145
(k 7 10 0x260e97afc1f3178bc493330d45abf371468251878bc435bf1787061352f0d4458e9ca6a2f7e7a1562c411f9a81cc397837330eb49681c8e96dfa183f309783f21979a82a89998aa7e35bfeb)
(k 7 12 0xed07c8fcbd45143ac69a34fcccbc1f978685e03f1a92f3f331342f113f4b5c49605896677e0a3ca5a4d13a50e79f8e5cf37332f7d3d45853a4549786eee7a1e8e80b87b8869d82f17117e1b979e8356546882209b97e7e5fd605eb7e6e410bf271ab29925e7ea20bdc0d7b45aa2820bd0cfc773e89fa826e7ae28ab71f)))
(br 203
(br 127
(br 77
(k 7 10 0x24208fb88122e510e23e0f83c424540d3247cbd3105c1b8bc4431b9fb88726d39275942867e12660dcb43b08e4c24370b82e1789be499a84930b4bd412a141284c23707cd444b22dc7ac1c43ee244db507cce2a3bb36c83162d433f01)
(br 50
(k 7 14 0x90fa6609951c40fd0cbcca2b8af6a6483c6b52c4b0910dc65405d206825d219424e2023ea049c8e218824540d1889a1997a281a310f6f30346217825153f45fb890c3cc510c4122a1f21167e3e61789a2f38c7df8411fafcbd0c057c0f999434515f80ff9fc2d08c90ba5a4c2a1fa18be7dbf3305abf8f2fc729b96a1b8808c91b8fccce23e07cdd6ba1788877abf333187)
(k 8 13 0x3e601266e2208829e8d0107cce22bbe5f97e04a080804de8f990454d722c7cc2fbf71370bf010c93f011f2f06a88227d02a115d310bc2f0ab88f84b7d24cbf772f0153f38735cbf1f8b50d345e22f5c35c4104de1684040ff5862220681e29a06bf8a84d150109024ca18825a43ea2cfe87d454fd0fa7e0c4bc9a21b28962f32c7e4808fa1f4052c2222978a7509f84862189942f25c780e4bf87d23c3f23cca6f6b9202318733ab)))
(br 117
(k 7 13 0x8a2299826be8377d284fccd15d20b472bedf9b942822850c8d0bcc771ff20dfa88bf7ff2fc524d4137759f80c2812499be8220b24dcbf2887c451c93f451f0014fdf86f1372d710de847105c341f090f9034b7330f3b17c168710c21c5afcddd67e1b85c6910e6a73d6ba06e29872505fb29b92845a43551afc1f9a83e347d6721221fa44305dd746bf693331)
(br 112
(k 6 10 0x2eeb0f4411998882a11986aca586227a1c35940159541599b96b8817a31f316e2dcb5c438a28540a9f415410b093d37062723debbf)
(k 7 11 0x5197aa8f68dee1887cbd4dc059e974b71e998023d71e5063d6328f54418a09b9f802cd4967b0a5b83d370dcfce4c5f41e8a8eb3f310f024093102a3e6710d054120382466620385435fc38bb81215411b0e4761e87c122a0a868074b12ccc37208498c38620a8137e7a0f980ee2150d73235d603f7ee2024c7acdca21d8b9d25b8c5dcb70f3316e661eb883e3709150b69))))
(br 77
(br 221
(br 127
(k 7 11 0x2aba0ff0eccc1f18af81f321b8944024dc1e8630a8c863e62a3ae907c7142a883e2a1c4fccd14ed4984fd1a7a8b3a32f11700f1ef01e2e33e1e60867ee93a77699878378bb8cf2471219683e664b897883cdc0f124c0dd0cb4bd5c417d182d93431d24c25042891b6c42f587189458094d2d43413f01)
(k 8 13 0xe9189d30a188781e9c4dd146274c280dcd5c5141b8fc0634620cd34e3d2129c437151d7701f30a42d719f51c57c54743efc2d05dd6aa518f9837771f83b460a8f5d7b2208e3665b7e02a1a961e82a3b7e1040aafd04dcb5c564bc407eee0fd7e7c0433e93102910d357fd1451e911441012fcb4453318d983d19a2808a66fb7e6e0f28504a35f8458b433f0149850040e9fbb945c00a48e23a6e0f1c42538ab89f711d0f93b2f))
(br 187
(k 7 11 0xdc2e5f8a867d21980da9038aa2864a7a8b8ebed410151dbf1ff415a94137235d63536ceb2197c5afcfc0400e62a96906efc546f1330ccdd741f288621f17175da3f1b9987a31038a8c93707f8648dcb44c411b86b881fe09a3724fc053e4094f43beb311c42f3d4512ce21c4751b7e1c434625e135951a4f9781f38b16b8898080d6fc06340d4b07e021a86b88711f31d150f3)
(k 7 11 0x1f32196428919746e074bc45ce905e22e370133a300296710543733432d07c6d8c53e6e07fea404a30a74914cc1448c7db600c2815bd38944cc4cfc0a1019f253103fc010f1228f89f373ac71130b2430ff68dc759f88dcfcbc061451a590c0050cb5c40f10241a219c8d81f71856905aa359364b22dbf2f11541)))
(k 8 15 0x1e9c41e00fe4c371f99ab80852611d4b14595bd40a57a2ac2078fd447cc5909d841d13969163e601a826faee226034529606a490a3165082592a948be453da303c313f1f32f001139301e7eee5173b4153f5104c1b64e2602dea65195c47a1d2027603fce51f8bd64c057cbc4518877713b0a8e9bdf8a11f9887417874aa9e248ca19a589ab82f0e826ae6f7e0225afcf42d074ff7ee21552c07504defc611f3152f1))))))
(br 186
(br 151
(br 112
(br 66
(k 7 11 0x519cb2a8266047cb2a18f97147291d1819852cc10487406009decb849c8067a598fdc768c39a08019dc770c8c1e8190e390918b7a8f658e839310e4257ecf96fc0961fd419509282dbbe00323053334b412f595e571)
(br 58
(k 7 10 0x1ef461058c061980cbd40182504fcc38a9637c7eda3180c120391cae3b463e606d5f13870bf8a20812b73f4f024b7049fb6a699665849e89ec50fdc55e50a622551fc423e67e1e61fb98bca1e2371dbf)
(k 7 12 0xc60063eb460cd0447ca5ea610477a0598c0db18faa09fe2a5814c3d654049f847ca978ae24789a6329002e25e8a42404a39c57a7eda148c78a18eb5b68c7cc1e8523ae606e523b8a075ccaa2680497a948ee2f283d17c523ae65e83ea5f4d0a47714134875f9ff2f327aaa84d09a1e662be1c8f4474d090f4b14d716d3fbf)))
(br 102
(br 202
(br 196
(k 7 10 0xba3ace3307a33188da9bb20cdc4c34d0f9c58fe83a2f50e262484c747cc7a0243abf60e898e6410f990cc4e4398e814c58e8980a62f0ce63a66e203b166dc33150c6db10740b094f4dbb)
(k 8 14 0x3e60dab8bfe1b531d1c43a4d0109d8f0271f765239090a43e614b65a4292f853162feca6809290ae0bd9a3393103c351ce8ce4f414ae5627258b890e274a474213d024b92c63c05c427c397c0f0b4d0310e824a40e948d6e4ffc9239d18167a73777f634c1d46975a6161e608e213d3010e23a0a1e6022727a09eba61e050d4e4c4a702f303bb1a9c848d35f0d33313091a8b1399b6ec138b710181))
(br 190
(k 5 8 0xfdc0e67e4bcc05a71fd0e21766268fe62f30f10143cc6e1c4040b67160040ae21e80702373935)
(k 8 12 0x74145e9c89a278e9b8180a39014727ee0243a72075dc069a019e81edf66fb2074dc188283a3bc740c1e17a09591d290623a0a7ee0061612186531604ac8e9bb486a590d4551d40812619ccaa3a00f75c8ef7de81ac9fb87a01849860a6edccc30250d6474dce68c390243a3908f71d31c54c044c498483a72126b2e2c1046e3a602199bbb827d4c8c741418874a41ba7c74141ea046f763be8c9a311e8a30b1d593903e5)))
(br 147
(k 8 13 0x1989aa58fb80621bdc87d81fcd198aa9f855a3591d4369006133103f53350d46b7a9ae1568c590314662be960558f0f73f09e7f8a2f43dc16ad2bd7c088fa82c768c372a8370fb28d54fe2c55097ca778777d05650c9f6f8862ccbe20fb430ba3036964303696430b3f00e294b2750c274fd0c2c3c430529627a19fb644c8fd0e3c2f883f45227aaca590e8d54d58c04e2cfdae18ebcda8b096df41594335dbe31e7fe64c70f00fd02d4ca4740d99d8c0b530d3f3571)
(br 127
(k 7 12 0x519fb8034b0d2638d25d19ca8b6ca8c7cd3d425d18e272aca18991f30768d5704458e2002960971e55943002c6035a52e8d04c56c8c61f307cf668c3c108c60586948f982f4e25f225a1d7ac21fa3e6da3141d0581fa0bbd611f3a3005a58a5847cca3035851ce2dea10f471a4b01a42a307c1aa23e7b22185e9b998bd371f008bd691c59cbd110d1f38b3f)
(k 6 10 0x3f1b84d0918874a41f3074d43c5187e8d707ce8c3f40c1a746669ea1e8a45ed19c81aa9460f98dc520483e6e21b167e0520bdf45a1802c24e41a9746822341adea0ce34961f3a30f69)))))
(br 145
(br 58
(br 116
(br 102
(k 7 11 0x722f10f93b8670d938283c1799c814552f1078186a0e42c24104bd4be5e2660bcce40a2f97881f2847d881aaf99c8f6ce6cdc04e3ea33554e9fb81f1018280a264e9c8ff8051cce8028799947c135b99aa97987ff2136aff405328ddbec6f72fe96e0d9c85e1b052f3bb01e6533af99b2dc479be85e63b97a8f8bfa2f31b39413f)
(k 7 10 0x34c1c0b363714635070bc018fb93a556335053f709c4262b281658554fdc6e965e21798b225e2978817899a58350f178978663146abe6179cf81b2ef812048192c62a79785e6a6e8219cd25e329461c9a97a3839178a58722f12f04bc51a81b2a081101d68fa161b0bf8a0e5bcc058fb81672366aca1068c4b352f053f))
(br 101
(k 8 11 0x1f3130d46faad19782f470d46f427e328650fd26726a5e82328104bf7d568c1fb8fcbcd43ca30e4d419b947eaa1c9a978723e69fe2587eb3a30a11ff209788e3e6da31c5fa317db4414f2f09e66a130a5ac97887739154bc41e0da5e201698986a7326059947f518d4e404875dc4b34d7cccbc794329a83e979dd88fbb4f1039659b1e4b70b2f3c3550b70f32f16d3f0b71ce1b696e414f37bf)
(br 121
(k 7 11 0x690d2720be0395592f14b02169110d37769251545097882f39f34fbd077c2f1e51f966278d504dc0d9469837d325818ec841b8124a030b07725090dc0d95a40372835773f0da35033739bf)
(k 7 13 0x5fbf2f05037211f3136fcbc4b70fb8394b4ff0823f6f534d943f1f31307edea0d436d33f65050161f3a32f026ca314fcc11f8de852cbc403e57c96664f9b8721393072e669859a65b8e4269fa05b4fbeecfefc3047e3ee3e627f83e67e0ff9543e65e296c20e9029788cc3ee74a0939787cc0164d040bd7bc27269fe1793a0a7e9627cbc72098e64c3917c96e92f3fbf6d01))))
(br 66
(br 214
(k 7 13 0x260501d1b0421cbe8c3d018cc35937ff02999898168e9c12cbc0a6a3f98fe6bf2866e820278eaaa5806cb469fe0cc7d41c848fa6b0e0284c72be04ca40a13ea3873f8e824e54ca30e4f5cc1e95c46125b998763a1628fac391b9e81df877230182925e49dc062dd7c2529348ae968266006cb4647b2c875fbfb32f1)
(k 7 13 0x219820bc40cfdc27c2d0cdefc27a9069c3090c3ff04348e6fe6c0e4cad23b80c03bd1dd86a72512cd2665e1a87415540980d940a619cc06737e00d540301406465ea5e27ef4600351e1cd80f9698ca69c3a353a7a946a7c1550d4a70078e6e860981407468213c3355006cb87469fe13cbc01dbde8034f6504f41332568455614b0665e01b2825a09997a80365b3a32f1df))
(br 90
(br 102
(k 7 12 0x79f83e63a074879e38e9c73f016d1961c194fc7f48f9deb13a1f5051293cc210fc971ca4bc3ad02d735ca4fcffc06cfdb4b18775e3a8ce40dc84ec3ef286b94cf8872910e99f9283b7d04a1b3f519033ab107e36e6ee0e82ce51b03393d)
(br 117
(k 8 12 0xa868f6555023269fe1ea3c02b2a18784fa4d7e50794931e83e6c207a3f70fd4f501c650327c14bcd540543a7f89ea3700cbcd06647327f8e6431ccfdc3c0f9b087e87a1c98d0c438755a30e45fe12e3e5a65e6371cd94e91940c5d670396701a58ce2181b2a0a7b9d22190827aa6c967f1e8475a587cc291cc3a38e90fd04b0e160d10e4a537a146aa8603f43380cbe557ad2c31804a455430032f955eb65053f)
(k 7 11 0x3281b03b29e8653ace7941f71c9f839eb030435510cfde8cb71847dcfc3c9c01c960243b28fb8ca32c39ca7f8c60fe0b61368fb98c043194b2851a083ca355634309c1fce858030d9faa806ca1540b3f4b0ab8e6280b1b553f6539052aa3f01e8627a363eb05)))
(br 74
(br 202
(k 7 11 0xd3465e003552900cf68dd6ca061bd139781123d189c4c047cc3481d2f1f537a948e92f1b44c0400c15d25e3680c4fac1b8180329253dbf052652f02805630fdc3fe0fdcce9c6ed21f628cfdcc10ce5e7ee0d266bfa834e3a4520a6f444bc518f988eca261947f413de91cbe5a46928d8c14bcd540f674a44e9782808979485e0b4e28cbc0b69c304cd26e17c14d21365bf43)
(k 7 10 0x7cc860169c0541026050ff10c3e63b82029692f04c2197981b2aa85201b2df9fbd18330cca6fcbf432ffac13fc6e06ca01df9ef28ca014bcc0541430269fe3e6194a45197a184e03eb1e9d63db3bf99))
(br 94
(k 7 11 0x178bc420a599404016bd04209f978f588765b303909a7f8c209ab9f808f980bec60b5e7e0284382d2facc6264c8c7014065e72a7e5e823180581b289ec7be319fb87a185f4302cc32907ebe39430843940c2c425e39ebc5074393d73bf)
(br 102
(k 8 12 0x7f127ae08fdc110281e6060280e7e458e382f11302cfcd997989ea21d3c0f36d1fd1cecc1ea7ad0d38399305e660985e20a3a521ca182f178a7832cf8bc44c9f1789caac380323c5e226395562f5872258a40cf79431d5c435f1d687c70e4f6040b07cc72be1097d9502521945e232e1c385f2f432dc2f113eb8f550e439290e4f5cc2f82c6f5112902c9a3943021032f098e7af142f10f45e13292c502721c8a47f4178898f43900d347d43dc4b1e84c03409cd689a392bcbc57c47978e4b72f1276d3f)
(k 7 12 0x13fcfca40965ebca07ccca3182d2f1c9a7e525e200547af4fd2cbc7ac0f7289a0863c318798260565c717c721f32697c9855431d1e27630500310b298c14bebcfd0c2dc0a4e17894bac17c4c0089d081d06ce82a5b09fb7a8c1552093fc4100f31fd552f0f9978802a0a189fe3e609eac23e65e3320213a49d54bc4bc554b0bc9a5b8e40a4e8631d1e290a442c25e2e8980f3bd2f11f33f6d)))))))
(br 163
(br 214
(br 102
(k 7 12 0x352b924bc3a3d332dc3d218ebe83a00cf43a12520f4a31d0bfe43370a5463a13760f46c120ea1cbfc6e6a0d4bc7a019b2a31ecb8494600cf4247564e40bc7b56147365ee65b85c58b73304dc409c98167a124f8eac8fa6a0246a9b0b2df4ca627f97a8fb8376020d81a809184e711a8d9793e15ce4042ccf8599fb9711d05)
(k 6 9 0x86262f010bc431d0501e9abe979802a5b7a87cc0697814d53d55407cd85bd41f3a30515507aaa5f461f3d90045e59b5dc43e716049c4614b01aa203dc3aaa512fa3594ff))
(br 190
(k 7 10 0x543c117893fc4327f8bc68c087673f2af9c10016dc10254227a9987c8a12f0e8293fe9efc2f327a843091c4344305c10c1179808f9a7f802050260205a71b80a1c474047b677f161e8a24fb8978c60fcc453ee20a3045e65e13d546c60aaa13d4053f70e40205c10fd1bdf8712f34ff35)
(br 226
(k 8 13 0x5561086aa134c62f13a1878048f994978e289fe06ee23e65e2da178acc4ff1f321d1800e8f05541365eab461f34ff0376150b7a81f3b34dd1878c52a9780550aaa5942369b8f9978ec817868150c0e80c348bc77068c0bf1c9b8286aa0241a778e83a5f469fe14216ebf6aa670e5e710c25fa0198542aa965e2b20365e65e28cbcc145b938bcd31ff06e3f703e5549f3c318283d1fba7e3e46e5e178c60b46861e1b86e120d828a3631787cc93710d4ff35)
(br 94
(k 7 12 0x69848166c05e0a3e1fe028ee081283a66b25e030746a0a2183e178147406ab821bed5463430a24e2f0c6860a6a1e16554bc401894b7332f1e8061200c4a7a01a18edf9fb966068747cc3f108621a7ccfc88601a7cc799becbcd361e0f997885ea2f4ff0fdc7e20f80c0327f9997a81f870f45e1d7fd0f42f50846adf65fa613fcee5ea45816b2df6a7339bbf37)
(k 7 11 0x1b89e6080a7ee125fc524f37bf1826e86b21788bf03c47cc053fc04db5a60336152120d52dbec0704029a86b821440a6a1e009ebc54b2f11867205033232f52f107df9fb81e24cd53fc5e25b824b7872dd343f7178a4cbc871d0d2127b7e0a26a9fe2847ccbc41f300319a7c97aa896eeb1e83d7fd699c8fa02059bbf6fb37d9)))))
(br 169
(br 202
(br 90
(k 7 11 0xe20672b71c431e1c412939388497801b2c686e1e8a40ce5d37e06ce4e20d8fb83ee5f9c80b271bb8de834297781aef4900fd990f3712f052492f218494309dc43cc104a57fc512f737631c5d605e73229f7c58737100d463c873e07d50c4a9cee420c5ebac5c407c94c84060fa83eaaac652bfe162ae721ae9fa72031f500ca40fd3389f6c941711b6505)
(br 74
(k 7 10 0x2dcfe4711c452266e03e203bf8d0032f3bf712fc865f90dc44d940467c328bd9c22bfe26021c44c341f706827eb0dd0d8c43084215f01df978c99977843491084c9c2f17fc36778a4bfac0d94179cc8c6531308c83ae5f90d94298a6bfe2f713377105)
(br 58
(k 6 10 0x3488707dc9c044c0a10eab465e13a1c8747288f980980d0424eb056506d3974a69d22dc2739eb0da730e12bf607fc3cccbde0280443978814021e643b28984de933bf)
(k 8 12 0xacaaa0f9b08329484c4edea0e2265238938f996e2f0af632905184134be4bcd544d0c2dc27d63a535c6f45bde8e23e60c6bfe1b0565292f1c50bc3881b7a3e613cbcc6e862604d0c14090280902add56f4e21c425d23e65e2da5b83e65e208272125e3aef465c518d0c14653084a94b2e28a23e618f2abf20fb4313a305ff0db2801aff86c7d4bc139c84c5f2fbd050e29bd22dc133887997883dbd5190cc539949c82f81c684c1ede90d4672ca74807bb1c533febf6722f8ee0ff6d133709bf))))
(br 190
(k 7 10 0x3041f32f10bc68c0dc5e3667f10e65e35f3820f554059f904c5f0302d9979df8654f500c262182e0865388bc040310dc4150400dfc40313b7a0adf65e61fbd7c800cbcdc5940209face20b677f163895482104e4710d2f1949303ce7dc4aa07e2bfa2f30f324d3e0fd714105194e2019cadc0bc3cc063ea03ccbca3ebbd05bf35)
(br 226
(k 7 11 0x1462ca181825ea6e8604d1ac8390697814d421d1886b20bc0b8a02a180965d928c0182a1ac979d7a0828c24bcd05b21824139092f2dc720e4f5940c9f2c83e7b2438dea6902595668c4c0ef35019b27086c61a81b6caf9a7fad940c1554098150cdea0f980a0f998c4d0e8c015943e6dea16e66aa1f3a3d9071cf47882a34305350f)
(br 94
(br 196
(k 7 12 0x5b8140f9b094b5c430860b361e026cb661f32f13a48b1300c6a00a9f2773f100dbee6c5b87412ee050197a8fa8138b2dc090e9488f32f34d8065ebde07d7151627760480c43290065ea9bef3aca24321ecc4d66f4e933bf0bc1a0bd4bc6505216c614979a8282611b1f27e22f5030941)
(k 7 12 0x1303e4e4240b360044c0a0021e626052f34107452d70741fe27820e8240a03024060500c0a3ea1a9547dc0901afd9480bae0186a0a0e5dc0600ef416fc5e20187f785e245df90c870062d540f36097e182223aca3ea04deac8981a2f018026513026cb7e2c954bc4430f333f7))
(k 7 12 0xaa218019c814fdc6f7eb2027042f103cd4390ccbc4018fa82df9fb839bf11a134e49f277bf099fd05e219906fcbd43c42f116e677e17afc0535413f13700b7e0044f046d0141e6a09806722f1078271f505bf3f70bc41e819ff4e933bf376fbd9)))))
(br 181
(k 7 11 0x35079a41fa192629824fcd4bc6d2f10ee209166d7167070a45e369263f8b711dcda5314f4d2c044c1c4fda4263481cbc4441f31bd5460868f9428b19fa581b710852c2c10cdae20210cdae2654fd3c8291f3218a36714b2b1898be096292fa1b2b18ce425e1092c4b1b2f125)
(k 7 11 0x6082f354167710da17899c169a7f801eef7db4bc5c59c243506b824e3697886a5e1a89c1ab39787725e283e6da5e27207881c09078b4d2c672f04e43c510d64d721c58d3676d71130106d091306a5e0cba612267e1f86dc118acba6125e222025d7b6a2cb2860670f39d219feb867ef6f8366799357105))))))
(br 90
(br 202
(br 151
(br 147
(br 113
(k 7 10 0x89431d0630a69896a6221a12db42f728d043cc6c3aee49d294b052a26d1f328c9d290fee2411aa6743c14cc4e239890fb430b00be4a54facda9603fb72293ff05ff0b292f932e3c0c52c525f25f1a343550a62986d2d4427dda740d87b82ecc27dd817669d0f01e64f3fb8901f7761049f8abe2b337432d)
(k 7 10 0xdb7e72096da463ee11b880b1f302efc1b3faf46d8d8580602db46d2c7dcc429b087cc368859c27bcfaa46ca92e4289ff9690a9b886801dc8a2ae43085960b611f313ece0b108430bdee67c0c0b66d840b416bd3ff9f55116a0bb94353711d))
(k 7 10 0xc602dc4f40f388e85163072373d0634fa1878dc75c4b4711883a3ddb0da18859ec28e26d0ff1bd6020c7ac589e8c5b4e41c9883a666e188741b6d9b6370b022a2eb2b57ada727a060e8198c43fda7366e510c4553deb0fbf))
(br 145
(br 116
(k 7 12 0x47bb81b0341259c8413774855bb830ae5dece1ea49d10a5e6aa339dcb91df1e1ecd04e4bc066165f6e06d05b22fb1c0b0ff8dc1b978ee1683b3660a47f5b2aa02ca487058ee7f372819d39bf00c0b1b0fb5a13f552fa161947c46ce401a142c059499496aac62e4be062ab64841097f65160be21c71fd6caa8533b7e2180422960868c9d0855d2f95529632f05)
(k 7 11 0x28495165e18d0c230161f32f02c7dc72ae020a0a5265e0bdb4447a01a1f31553a52bf26121cb4bd0c840350cbc1947dd3fc0dc865ee4b292f04265259785516a1b182888111ca7f8961f70da439f392f04a6525b4cbc14a2d0d8c14059c14978292f1c8f4dc0283fa525e27eb5c7358a747ea37094524b9f3d396dbf))
(br 169
(br 147
(k 8 11 0x17bb3b5dbe178c6523704f949097b085eda0a410a796b193e5e86221c8c6178dcdb7f920bcc6923903c8223719f0db7a13c9c5ac61c92429712f670e25fa0e49d8438de8bcbd0f76d8d0100d94cfe4210f31b9785e4f63c9042e21f70e221d33bc360602dc442a65e0421fb320a6be2428b2794b1cfa8872710e49c1cdc8a4290161e63729dcb8978710b01ef668b6c81ee295527630c73e02ce74c5301f527a91b818aac7162e453319497a18059c9c6e463291b65eb)
(k 7 10 0x7485c48d23402c0face4256e4e1c4340ddc424031a9fe05a2967711d6ca390c73906b3b8848430722141eb28b28cee28a5e0dceb658d0826e72145d6721f53f439105946f3e7a8ab7bf))
(br 175
(k 7 12 0x12c05b433eb2f025cfbe938bfe330b4210599bedf8a202c52bff7e12ca7ac0c23ff42410102cce34bcf4198bf0b368097f484b00944e29fe1253c0b405c59c3399866a245212f0d144eb025aa9481ee2a9493f58db18c603dc9c6329eb0b46329510dc220f883dc4eb194f5811388c6539218ca7ac41588e25a3194cfa8a997810cb58d444318c6ece0a6a2432d21710d05)
(k 7 12 0x14072520200b8978c62a4c653111bb882b380f99c4953fc3184b1b04f72965639f116da636713e3e20f90a10f54ba1b3909286d4910a29799839090bc3397928684a7a0e4241a220359d1a4ff19d1a5e2ddb6fc04276fc392f09ebd5)))))
(br 226
(br 152
(k 7 13 0xca620cec621250d0140cf3e6d056324cbc610dd26da3ee62221783fe12814b2825081a1e265094bc1c9887c155e7c39072625e18d2c5090524bc359c1c98838081781e3b3e0032f7672f1f0507cd3e070d51049b08f868371f124378f498281e931b86b38051f1851e30c98683b883e126123e220e20a3e03c664a9933b018d)
(br 147
(br 151
(k 7 9 0x7cc74dcaa0dc86c61b88726e25a05ace35d4c0d8c0b67c6c630343b3ece0592d631f18ca66d1b9371410c410b88688f2d01c0c0d28ca30ffcb50c1c3cd8c288f98e22782c072d63431d0f)
(k 7 11 0x16a3e20e1b6d59dc40886e644faad08712d9301c50d467c741a46bac043cec1f700c43212f0b4da24cb50d8c1f707203f7c99798c0406c0d0428d8c3cc0598c5e86061fd6623186d0f30118c019785ac73e00c425e16b1b3a888218d0c3fac4edca244681dd7336a308dc4363987ac3c53078bd9d2f71c47ceb1b38860e0350c3761212d711f))
(br 117
(k 8 11 0x1d6036f19919c4f75c789e866e3381e4c3b97b84f56f10cc43032f399551dc6f1990a903a19799bc64c934f81ace1981acfca21a79b9688a0cf3e4927c84942124a2998eb651c8cee205acee21a01c07333d0849210b8c9a28f839eb0ce3c410c94ce7c109980cf41bc59cce4cc5045b9d8109bcca903c9c3b08ce33a093f421c83a19525481dbcc01a5c780628c0d040e87d66207686c603ee276429f06677250883863010496312484cd0c23dcce4435f01d8c612171670d0f)
(k 7 12 0x1d826367710d010f8e2b73b00e021cf5988651e9886e6da08db039e8299f1d0f15264469e87c1231370caeb99550dc62821887938511e8fb8623d0dc1e2ac607a86421b821cf8e807433d0f15712d03))))
(br 190
(br 152
(k 5 7 0x2342c043893f4c2023f63706318e142f671f050ec1f313d8d0e71850d51)
(br 102
(k 7 11 0xf0711eb9a09b8188240e2a722f27562e24eac4aa7ada00a2a3a3981d05b1711250a7227c1424c59d8032982c2978424122d0a1f030a9ea882985d983d31ce98f710b07a749785d1b5ed42dc2a1e3faaa0478fe878ac38c48f084a70a5e3d9deb)
(br 117
(k 7 10 0x51d82905858b5100233eb13f82a2339bda8430110ccc02c290a3302979f58a1199d87c331140c1f50fb82c2a8aa89f011e84375809446e3e0699833430cb52011d2452f333eb01a66a20159d1a016cfacde1504008fd8dc5b8ecc43b4282f58433b00e1a0585510f)
(k 7 11 0x370ed45d6218e2208a9b82a194f56e4ea2060f81e37368e22ab1a18081f324878dc38a0b680f7128c9f42859c69d0f0412f90f55634315007b8cf83e62a3a0a6e30a1a328aac64fad43f8cfa0b88fa88711d85404620aa8c278502785e34e8782a855563eb05))))
(br 214
(k 7 11 0x8c18be99c8d85370512f054148d542f066861e9b8370a5d2665e19e7c17acc414c0d0ecf918e2636705150f4622cd6a8616e6606a2eb270314363288d70d717582802293acc4212c9446329f584b2f3430c4dcccbe15040620a77eb230b733eb0a866038a42f33510843153eb85411ffc316f105e39314137bf)
(br 94
(k 7 10 0x21502a1ec20cc3c0153c05070fed432fc821c85fa62fccc2a421c8142aa602b187f58821785e0ace02c68737e20a34851ddf9e80d469391abd5491a825e1edf9997e2f10ac60bd62083a10a1682c60a0243a723dbf1537)
(k 8 11 0x47d6ba288854107f58ebbf15ed0a2ce05eda02511edf8412f5f817ac758281d6d904e6fc54dced2fc8cbf2fcf42a02f5ae815612897e05eb0f1442a4f7582f054287d079e9d87a8d330f5d66203ce456fcddbec189e8821e98c3c54288789f430e207b1a18a8654151086c61047d0acbd7da2340402e2c7dc442b2f581d31a08a9b8288d2c98442c69b8080d65514ff89))))))
(br 82
(br 202
(br 96
(br 111
(br 151
(k 8 13 0xa381f6da1187a22720353cc9d4b04a988703c2c7c1202b18122a43c7c13014704c05b182b682f70f03c167a0d0c65225808ce4b0d130341d06cfd844960aa64382c7a048f5a429a7c74bd4782d8c144f8e98c7a29a24240ce67dc0224b3ff530d0c7231301034721214da4049c819ec08121d0158c0106a38260682b680a0152c121aa61e60740b0977022a61f0483a630699b482986a58284f97b8e8f453090307c010fe792c298e98c441f091337)
(k 8 13 0x2988894c90ce46c90105eece29cf9e4870e83724440513e70c9f649798cec90fa914da64fd034134d5fe48094ea2cffd8e04ba6259c0d793f519211130693e53037244e0a14c7fc268ffe4878798771324f240d0481a5eece068142f14d3cc4e7c3e8499c5de3e4a7efc2f068ce770979371f011cf0bd7de4210597e7c1374cbfe298226f3e022606c3cc6e0dc7c9f31a9978283c884dcbc3244c2fceb1cbd9c2f25845340405b199c111bbc8cf3721050d85))
(br 117
(br 175
(k 7 11 0x3308af234a688a42198334d2f341b30442522998053dc0a0a4d239ad0c4663680af82fd7b0e5c9efc1e70d7c17982a986305c93a40a45275113c5fc7d89ebf6f75382fec7da7a0dd8057ff08b4e057fb0bf5f2f505f9f2f5af509f4f2f50cf95fec050cd3cd3bf5fd415f1014a20f2ffebf7f8608b2a4a85a69e57e02cc41a0521b337)
(k 7 11 0x2106e064f8263969b38086e29cc84261b68c367373f7021bf29042c60b92225395d166983cbb2f8ace9c06d99b909e4348586e537e66621c8ce87004429a00df898699bdf99c1cdfbca2810cf99d8c21bf051f))
(br 107
(k 7 12 0x22c2a384a09bf14c8e0147c37003c3373f731673c8051f05d1d05310c60a1b92221e8343ea203c0598e484a09530b70bb30c56e09c337bf330c47a02c0bc3db17a72223a02f156605e184809024351d2d6e2b58c63298687f71100cc630cffd4d543ff571d0515)
(k 7 11 0x13808f40e826ec270e8270c21b3371f0127a62188f4bd2f4bda3094227fe3d9f719f7608e19b8e811e185848a8150308c53c90973e79850081bcf9fb80dad0ee48881607c86c3dc4b05d691e118581b92be118226e1082d4c29c91d1505630a228db81800a3af4822a2de15444c6d2dc2c049e844091539bf4d))))
(br 102
(br 156
(k 6 9 0xe238826ca4dde4bd141194d3e5e0a0143707b88e81e9a079e8a8b74d0e28a7a34c0430d7d7fd141c57fd4c1427e92f85)
(br 86
(k 7 13 0x2c4c4589561c4c150be9609015ba68120c52dd2025e82c4d5ebb92c4b0915392dc232a9d20956872295f9d110e909ea89c7361abd7e5c5f4708d5e1397f0c5f558f1d3aa2792eb463a153c5b2bf3a025e0394b03310133e4fc2a283909153d05f47c339837c39b07a2f73412bc1fac7e80a57ec2879e191815390299e023d0f4052f859d71)
(k 8 15 0x55ce6c1ea1ecdae0123a2a22855a69f049eb9a083d2f075c47203c7fc711c8142a055345e3d388e53f48c2c43937249d3923e99e4028f273261c84dc909a2a38808f51c1539d3002051c455fec3d0e4e22b3faa614c7c691e9887153150f062093901472f21c8f4e23881e3a2aa7273ee268bc931d438047a7f33605e0e8894a1c393d13f53e09825e5c41c844a40b3cc3869033d31074530584812088e9c83a6991ea6129a198443da971159b37c3)))
(k 7 15 0x5e889453428b48c2c3084c37955870c26d550f22187b32f12f105866118d443c8566c5e26136831bcc28c62aa2aa11cf4134051c0ada02b7acea58c32f16b815c348584370f215004120d0aef8ff8f24d0ab08de1c4c87ec7c1a425e20034d9bc3d7b301a1e068463f606a066c028f8663d478680a0d856dd79d71)))
(br 96
(br 111
(k 8 12 0x4a961103d847a07a666e5d034611ba4c044c1b06e4c14028747a9f372dc3a05937d02f0b4d07a177e0741a3d0f3210f3b0f2fa2583c0783b481f1672683e20e0f886f6642792f0d0340e07c4220ec61921e73225a080b8b5f9b808982f82c4296110d06e960388b18219f11fe1e6591bb1863108f29f0b37532f058518c7a0e8167a635f8780461c161a0ffc44754c0f49808664988b18989f02d4c3449e7844740f10a96160d837268f12c0e1b85c9630515)
(br 117
(k 7 11 0xeb38089f3700a3a0edffc9827c8414766444c461ace4c7a0464c7d370ff0447d3727c3cbf0e44223263a087253e3d5d3b12c8a0500401370ff11422bb0a078a34f89cc8e933a083c29cfb4f264c20b38bff7e794f9b8161bbe89f1e9b87c83cec1d85884e918c1621b32f303c5313f4dd057fc53318847c4f30a1082185630f32e21690d33)
(k 7 11 0x10a3d2709f1e889d8220f151d16e4e7d09c3a0eadc05ab8752ccc4d3412c4bc9150042a10a1a2ababe1321e70a012709f113113e227624c441615e8d1f922a3a0ac60c91d01d932602b24dc44c41d0341f64f2474447a76028c6311e87f97614212998c0f03c990dc468c5718c464c14745453318ae63c90ddf4851e884c60352d4d04530f3369)))
(br 102
(br 196
(k 7 9 0x1500a2a22126e23d3b7d1f4cc0b25e22abe24287a1a4cc24178998e8ab9a08010504805b10f5cc43978e47b8662de2098e4b72dc3a7602f0cc61c93178a15c40898812767a198240e82cd866094115b3)
(k 8 12 0x3cbcc3fe17614660787885802091e83c74c057999062096f1930f42a6a878a67d0543c153882c9cd86602cecf42a0043f70a15410f4021c84c24b3618133a16188bc7ae605e0913ab0157c405c30627271178f5ce6e4d640a9c90a5e3d2090a048c4442a178998f4049c84ffc34ea68414e8095e9d0971062228513a1f241332f07f4f47ee643882904096ace86230d3a0226059b936d))
(br 111
(k 7 11 0x85840355c4e0690b08218b37b321406878871393619d214939d09d4b3b5724c5d051559037005937f107cde1d980f1310ac60a0050a264283415b6775c64c983c3f66d2c8bb6115c7d4d596f12080f208dc541d8cc0f208aef8f23f60a9e4de1c1507a65263721b32f1)
(k 7 12 0x820f400a689815b674c3308426d55318a208584a2aa1441cf2208aacb4d180027ee1e0540b0113939d6103b3aa224c04a215c00c9ce89999260515596f530c084f78c0f665e55584413552637110ccf44115592f14b0b23c9e842a2d200b131c8858402c7dd5f0ecc4283884854cbcaac381fb55086cc6a83d32aa24f7c79108fd8decc4410514cc45093d2f12f)))))
(br 202
(br 102
(br 196
(k 7 12 0x3b9a622098a4db1f50227a6497e987ff04c7b36f2664fa0a291a208ee162094b880343082ee52261217b3ed313050bc0ffe4133a32f3d0282890443a3451297822699dcbc044e146184d340184534f43314ac419ca6129a51c3186712926a1826331f31d150210eb49345e349ea18da3e61d627b61e848864f32f4131)
(br 175
(k 7 11 0x16e759a4c4711d2221523405b4b74304d6ea29a11a1b4bfc8f1fce1b8a2918337f408fe444f4749980aa602facc45f10c52166d01016be13b683100a3949fc85f0bf871ea22ec174600f0c171fd609cbf468623dc48f5f11a5f33156bc9db43cc089454ceb36f48862f80facc604bc02b88f48f022527a0a4bc1463d61a4c47f134308213919e80226055165)
(br 105
(k 6 10 0x23c31fb711ebac2421a084475c6886261224c7d4130e2467ba6699e4cceb08d4526828a08803eb0063ead32f23dc48c147c3d0f50c03eb31)
(k 8 12 0x14431eb1e851a18e853079b49e8866d4d150bc268a8482f430bfacc4268f45e630214c4469188069a1d151d23e04facc41d0091d034d159f716e3e04facc4fe76c150d844179899d39493e21a9843045c43e7721e601e646a23e0e851a18e8a8111197f598828388bc2ca4d302b26179aae2461649cde1826a20980b312f38a182fab11a660c6dc2a461605634e2025044d4fac8d012048443dc0977134d0271e1993877134d7108f5f312f1c51a153d6d01))))
(br 96
(br 62
(br 167
(k 6 10 0x4d348576c0ccfc51462ca18828271497869a94d01596143d1c534310284d962419b28240a029880a2a1e8a23114414be14bcc09b28bc120501614388e8a882053137)
(k 8 11 0x2625e028e208898f80a2a3a04d940089a68bf4c035240d712f0cb4e0a474157f71130745e17875c414651c434068a8280d155100a0d15371940b56d2a6035a425066a28a06b8978388a8e837852f05792dce2288f26618f580d71208ab49d24542852490a5c404a22f9a422a49c54ccc18c29b9780185094a264b899898389945f0aa20104e3e31eb1c4691d15050b))
(br 72
(k 7 12 0x665e0287f49d4628c522609a8c07bc28c49ca310a4e5f2520ac60be14150502a0a1a068980a2f913818a1ee0b051d15a33101d05531394b480d17c4e62d20343e1ee2917c4e620a04fad0ecf88829bd2893ea7413313650ffc1316f0a42852675a1d0b785c327515f92dc0d11e143cc088cc4d947f4695696e4e47027852f3512f94d)
(br 32
(k 8 12 0x6326c296e06b893865988e823088a8cb15030e89d8c0d057b40e8adc81baee20a338513723888ae1105082661121466a29a76866ba0170d1e66f717b94e338a8cdfecdc7cc1dd9229cf99cdc7c05b1834014d850231214ee4c28132d020b371d1571132247185028c22a7723a2a3105023150511cf2538ba7ea408ffa9888680a028f8ce790d09cc594050147c051e4443433889881a05153769)
(k 7 9 0x3897c93833650039e02c7c25c44c0eb89b6138c7c90b1f0bfd6620e846162ac60a1980113228a60a3e0188a3882a98632f927850270109d4614674e198ce13c0ba3650be656144c6331372f))))
(br 108
(br 156
(k 6 10 0xd05e65238d1c5de3888e64273e0a3e01ae202bf9b5242f0683dc2f3318c3ea6113a303484330260ae206c15d23ea4f0a0633708434cc4c8f0d8421a00fdb123bd1d0515)
(k 8 10 0x1a0bd84be0a4684c1302c9c620a0168c1f72353dc298f829384e07dc3f4bc177ac20c37a5e2491c4c0ada020981409d7a260a6e02602ce1106967bd108f86734de89c42661a0dc212f05016dad7138843615c41bd4af4e2062c2163886b483199d38846103fdb6160886de898716301b1f761310a6d221085c43404e8f0c5e8c444bd673701b1f7cb19c842e462132f70fdbd611d0515))
(k 7 11 0xe220accdc4eb8b0802b18553d698d037693d014268515cccaaa25e008f46e0991a05030f417948289e149f0be34690d15c4ccd45968c2695ee2da0133486cd809044344db5c6775c32eb86517a0d782f495e83105d79d1940284f6b1a198c43306616d36a5f4766063a36913c681302de89dc40c5a68cbc056bb287e86f5bd1380da78a43e0a316555eb))))
(br 190
(br 152
(k 5 7 0xdc7a2146e179aae2db7e09d7ac26d1f30100e0d8551)
(br 147
(k 7 10 0xa2a60befc041c6fc046c21afc7444ecbf0ce3a3e60be5e63670df58bf432e88988208db881568da4c686017468671bf144865ead5847cc745417df81f50d5118c632f0ff2e807c1208532fbf7185)
(br 127
(k 8 13 0x3ac8675944eb2894666aa9ea298a26a80b3802531941c44512a8c23e6001d30bb543333f505409038880f3d3298080137368625580f58a3679943dd0ccefceb0cd0c11428cd3d409f6be63f7478ae8881fed567146a2667ea3544421d199831eb38804793385bf0f90e22a1448638b68798860e0203e602e30a2881f3096ab68bd0fa8ea188e081d154281e60e25b93affc2a8c2f494fd2982bdb6fc6517a1a7e94c7f443b33341)
(k 6 9 0x338ba22767590c308f99d6aa9ea10cfdc7a7ea0f4eefccc19a7ab047587f9747597987c4f2677f0a2dccc19f5988a2eb218a8ce2fc4e490138863271d292da5333852f41))))
(br 94
(k 7 13 0x35582044ec0fdc3e4bceb05e65b5431333014cecccbd0c0ccbe15abd77eba1b47cc0763e6c20ab5056fe6c17dfa1c981f31d005808547cc4c0547cc741407cc1d43c13b428f23f5332fb50022299978f4026491482c750cbc7a760e8adf9b809fa6ebfe36c69997817fd14bccc167b4bc044c0a0d2668619f59880750d8c1404c6b480969bf1541)
(br 70
(k 6 10 0x3e649a184333027c77050ed4dc4c0747cc1db5370c2b51f31c50e4c143882dc3d4543eda438c289a1a08931f34ff)
(k 8 12 0x13fc1ec28549feba0f983111054090e98b38051297c28253b18bedf885bf4ff3701882b08f990c14888541488808e2229ebe80f98e8a83a298ecbdc416fc1f1001711f31fb1ba7fc9867370243a1c4146c542fc4e025e5d0045ee0860226052f7185410219986679299ba4cfd6d4aa076d37d3302a7d02cdc98530f90c50a0a7581d3b710430b3b3d7d37bf0dca29fe0cd0c17afccfac02a186f7e2a2ffac055b8ba332f438541e5))))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, false), (112, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x50004100000000000000000000000000000000, 0x1000000154000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x100040004110000000000000000000000000000000, 0x11000000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2.result
