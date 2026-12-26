import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 3 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 5 of the center.
The branching certificates have 142864 leaves before up to 9 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 184 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3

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
def choices : Nat := 0x64100c843fc29010e8441d02083cc250a0dbe5fc1f80061f01678079eaf777885f4ee12bc5ca2373b8c40fc1307034ed138cc562d7b0a4502275b745e2a1a8c5c2df6d89060f2163a47ae0753d0b0d566a05cce8468fd1cc61c0f0d836762808a881d92120871a361c4d11b939b4e43b191bc434a2a1a4441912484d96b1f85cc76ba19966f6e30112bf29a79a68f1d340a0461caf598be329cd9e686a10154795db395a702a968f03e30ad0ba605c95c82c362268a86e262bd824d651716aa63932096b25728c9e692f20978623b91d6c9d62a616e956496d745654aacd6b12ca4ccec2251d560663697ca29b291c4f4b841a89429f5298cfeb3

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
theorem closed0 : ClosedState (140 - 6) 279 (0x40002110000000000000000000000000000000, 0x121286001822008000000000000000000000000000) :=
  (br 166
(br 91
(br 155
(br 109
(br 122
(br 129
(k 6 10 0x21043e74f32ac8d09c76f046a3f78b643cd04a79c082d536ac86094f35f08411e3425464d7b0f709bc6851086c21c3c634a3cd2149aca134243a85471fda9)
(k 8 13 0x478d48f23c6d0cc72f84801bbb9106ee445ad0c091aaf97d9720be6be1398da1879b72ae0c4f38f3191f0a2a40411abe7529e8ea31b351ac358d86523b59e6ddcc2ddee0cf26e12420e76e1b046a1dbdd96ef62b221b9761ac88aaf83dc0f6bfeb64db5122bb5b26d589e67b5da1c7828be27c38396b108abbb5f3709ac71ad5c792866b58763dc4290b346bae0fc4441cc8ef61ee6b8d2fb3424215480266c399b36de135ec421ee0be6f2ee7b5d81b88a3a6afd590e4708ed6b61799346b5ffb54359))
(br 162
(k 8 13 0xff59b560ff6ac122d51a4da7736ac439ff9be01e12359ae6871ede084bf40104c680221a388887471ccc3879dcd81086225a8d4474311d7ec057304bd646a1c38e2430e9fe97e859234ff6ac591fe852e6869a2388f1a121ee11c439d8d024d34311204870ec7b8b59d164a50c108e6ab3a139ad60b2bf686149576b9a166ac59431fea68109a8763dce1436b0ff471639e41ee13c50471a721730953)
(k 8 13 0x7f63d8e1b586441f9182e2c73fd2fd14c8d5a87bd198e12274bf60fccde688f1ad6008a382346536f31b4304a16a417cdd0e1ba1f347e41dc1fee23fa1ffdce3fb9a63aa484ff4cc3fd084be0dcb242de1ba1f34ac4790a781d3fd13f3ad3084475f6537091343fd1ba1dc41347f5dc5e6c7479c81ee3b564a1ede4721c80fc97eaf886d7ce4203fa861ef461fe87fa3590da8a60fc96ab2d6864e128cd6b1f9029436b215545)))
(br 197
(br 102
(br 104
(k 6 10 0xabe3591fe8435904e3a218fd4ccff44f05234a6650913c1649dcb6a670b3e07f12d57cd3e0e141ac1ae46c41999fe8143f5418741facf8ab5be3335913)
(k 8 14 0x124a439045b0489ac85e0286a369e33012e21d179281d251ce131fd333fd1bd4efa70e4e24f0949fa6299961c27f3d3b0866aa2c80a596b234ca122722be06aab5b0e8136b095906e519fe8e85f3fd0925c7044526483facebe13c147fa0e9297e84fe70949c396704e13b78f3236a468597b6f1647d4044fbc0ff474b56f6f537cca3db7898a65346105644a2182b5c781a5f114e1b22036343eced290ff41d2527086b2d609594863f1a87f6f507596d43d898f63b1b4600a26f61ec4c1b4e28fa43afe20c4c07d868ec681d7353090f7))
(k 8 13 0x851522647826be06365f610c7105fab83134f30e999fe83891fce86ce79228798f07b8ab52260a1784d558f03a5e17eacdc5584d3cc3a7fa6616eee17c79f83a1c645557cbec940d0ff44c4304c24012d6f65f13651b1055204b1c4c438654d135f07f4f621814f69a098487b80fea689d48788430fac781fa9fe90c4ea41351aa413090f70fdac9c04234348a1ee14d9a1ace9e60fd5ac2554cf86610c04b62f998ed63de425228f61a1ee17cc9cb93cad8865f0bed12fa79db131d59))
(br 87
(k 7 11 0x228b21a23c559c478a87fa66a91307fa592733807fc69fe90722b91309c7747b3889176be5f7222636ca0a9148f67245522611e2a269e623d9c0f703dd5226b24ee61999aa60662fb91135f0bec660bee4455ad5201b225f6678f550cc55098b2d7221997980571728ff404b9c19643dc5913d4d462ca8c4cb51f9647fa675217fce420e444ea4834f8f21)
(br 76
(br 230
(k 7 11 0x4c1984dfc5487b9e40d675304a265ab3e684a2b84cbec73bc8664e13591dab0e4fa2705e4f3253045e06ce19cb23fa8917d866597b13652759a111ce2c93b39e54c5917da285f60767c1b0f64e6af2b206338911b2fb01f51166bc81b1110c121e33eb226e619827c399809912fb2555)
(br 252
(k 7 14 0xdc218eac8ff403b6bc287eb1fe83fa17dd3af80eda83fd29ed0117c7facade4a045ec16405fc9f6506b597311eb0beccebe060596f432fbf8be218b2a93fd06d7eac444c21948811480888693a39cdace3589b28336709466269e604d6457251d0cd57341b8ff41bc095928f20a04d7cd627987bac8865f2fb45)
(br 117
(k 7 11 0x22cd5b8b36a17d95c112f85f59b515d86ac747f6686aa6aa1587f4e15f848a1fe9367f866101aa61fef6916d4a4113f8982fd2b870115c2cb5b387e8722b840985ecf9a45db156e205615f0fd0ec63fd3340e4ac71090040d9c4f3132af08562fb45b765)
(k 7 10 0x12919c4411fb73acf9a3c827593881394a6c7b3a98078bcac81a5f68a2dc5f1b6708a365f63fd01202328cb6a3ab70864e1d8f0fecd7307eab7f01001ab9f650f1591305f478db387914c246cbec7b17cd6361f96a3f290d61c5f130117c6eab17cd76a3ab2061b8355a80d295484cfc043707eafee7bb51d5901166cd9944c2c898081fd571d3fd33))))
(k 8 12 0xfc8ff439c4e06ce130b38ea90da27673cc7b98d83f2199fe8337909ac87257251d0265f62f82b6a04b58812b870ac9e7e4aaa018240d17c24bec1b8f63dafc3998fc83a0040cd43989848450f71ecbe2756b22a44ca9333fd0e69eab0d6221a0319a6e358670ebe3f227cf66e5483ddcc24815a8f6279f21d0266afaa4ccff42aed43dc03e30121a9e65584ec687b84cfac9080609026125f60ab2f3871b998fc84f84b993e098d8ae3a4f3ab5915226333fd3fb83)))))
(br 143
(br 177
(k 6 10 0x33066ca6e044871dab19d1e1322b99543cf385f3d899bb2bb81ee2acab655f082cad76223d9fbe1429195bcd30cca5ac1099872572fb015e57c6686b3765210f73b)
(k 8 12 0x67ef2185597f9dec1ee087c355f38fb38738fe87bb1c84dc77c387fb36334caee33af8b71f2ddec3dcdc1b8f8ef9b4383ba7149b90e29fbd84ab22be77c78da28c52653b0f9b87b90cf89b0cc5f61a9ac86142fb109dd890c1d19a42bee4f93ee61ae6c07be69ae1eae0cc905eacd2b7316e563365772ac2ad3c84563262ccd3f403dd3e734cdc95199a538617d8be2f509c3dc8594ecdc4c0223ed6ba2f83b5f439b45))
(br 159
(br 179
(br 122
(br 197
(k 7 11 0x3a7fb0254acb28478b7d3810aca7c9d8dabb07fa590ff028fe82a5f6ca5ea0bed643ea0ff34e1f53ff1ec3eb9e1ee07e2b2ca3ff6b0ce6d1f517d97a87fa538ac088857988ff4ffc13f78456040d90842a91ec3dcff4742e47cdc3522ec7cc431fef097a93a0fb5f07f5767b0f7598d)
(k 7 11 0x2cb983a32aff904c417d8d82277b29895e7fa00c1a2277b28430680c9d4d65dcef0c65ea1a208d87b7f10371c82b22afbc3dd7869fe8820212f563b7af3100b02ab17c32f080ae65ea622a3e0185406b59fe8cab501ab283c25585ea530d0746c1503474ff4152fb0795587d97a956a6b27e1df521bfe9c9f213b8c3ec3de34222fb2841578b23fa2fb0fb2f5313b))
(k 8 13 0x5788e2ace0a6ee2f56759054b21062a1ee1ca347b652f567310a783730539df4874feac0ec74bd7842069c444e97a83de351c0d9640b861df78a61a17dfc2254b28b20e9fec6a3cf8591f0ecdf52069fd1a1ee29c8efebe218340d1f13a1ee8e3b2f531210b38e1ff1c83fd471d0be6204d590e8fe8ab22be8e2a4a0a83615810421b3f39821af03dd04c42b2e073165f603dcc4860c0f71087617a8f6270f747155903))
(br 149
(k 7 12 0x188a86205ea62262a2444c3b8db38840d94164fc764fb98359d9f93ee6421a1225f6e621035304fac898854c2c8544c071a02fde3aff83f1554d590bec555915130363e1508d550f3334a786b21a036b0bd41ee07fa3a59c36b3147)
(k 7 11 0xb20f9b811a907b90cf80c0f7310313b210623b21128ee484a14cca29dc97d8981cf344ca931d718c3a83d3214f09402a143dc0625cd0d33b0f7311509442128ff41d218d04d8ecd4684a2e909dd96040ee359a651323486a41fcfc3a423f81f657b7c6b98cf8d085fd9a761ee0a82a0654874840e964fc7b07b8a8ff40f773135347)))
(br 163
(br 152
(k 7 12 0x368606d0cbecc905f621814f18c47a3908e928f657109fe90a368541ee0ab5d58b5c9438050c15cf29aa61087b823afc9f8dabee0548ecd5f31e5ec0d2390d588e86d63ab23c88e2cdaa1d4c7910c782a1fe87fa2bae578362b0264c395e156145565ac1f02ab29e6210f705)
(br 179
(k 7 12 0xff0f8a828a6d3016a40fdd97e47e9a0aac5ad648709ab23fdb19f10e0a07f5617c150c4d644f1acbe3a4a8e015a61ee5f1640b52621080e97e9483fd43abca43f4d0941d59d311076a700a593b0fbd38d0f703a22d65a8fc3fd4d0b21dab6b530d)
(k 8 13 0xef341101310c088886a7be668b559128425fb05113b3343f1103aa681b565470275ed95acbe2a9f164551d8216d1f5a92ac3dc9d5f310940a5a9927e13552bf21f535813655fab59470df6b1517e7c2c8b20a2602854b21d254716a2c9f8ff5341fed58a5ac354c591541fa8eb69284ab5b116ab23fd01fe9e65507f47494544f02aaafe20da2aaa1fe55b25641410b5829d5ac94ad437366c0d41)))
(k 6 9 0x5359588ed32b59b8544c00888ce6390a98682051484c423813c586a9909aa7801210ae36212fb08f2fb01b521410cecf848b2874bec430217e82f52fb8b013103)))))
(br 101
(br 143
(k 7 9 0x1482b58bb1e1de6ccc3be6c84779ac86447799bb8293520c7cf80fc7dad740e87fb86d60a105ec723590d88e6198360b36868a2671c457708abe0063df434ddc15ad0c47aa91ecf620a5ac6610bc88f2167ef31)
(br 159
(br 179
(k 8 12 0x18c62ceda1ac1407f4fd41ab21adbd502a905791c8391f0efce0acf3203dd8c0d87b90dde1779c0f7a34703faf22f50a68de70f70d1d1521b47398c414848b1082a21630ff4c6561751d4a17a89e67b3ba98680fe97cddd65b4109ed647fbde1ed64313fd151d11a8e2051c5407ba351c7c435a3b981ee72d4988289902408d8971b731886f17b0980ff8b392fb1d40f706dbd47381971a6367318c19083d97cddc7fc29d5d121ee368987885b0f774883a706dbd47fc5b13215903)
(k 7 10 0x3a2a35892131504c4206ca098540f7108688321035300c130188b340189a981f19e06644f31303e0a2074c0c871c175645f617734144c0521a900c6d2798980ec7f43b1bd303026c60a06db431051d210f7a3))
(br 163
(br 99
(k 8 12 0x2d43ec86cd0df430becf702221082686350f6276aa6cd4703d89acd58d7a93100e966d51ca9ab130d7561aa60c41aee156c40e98a3d4826b107c4628e0d81cd9b053b56b1b4421ee02a3a87b5034ff5bd499122f626430ab0d53b518aa8312113ccb62752021087c0ff6f54081b990a93ec7b5955036f20d8657b1d07faf2dead6075e604aaee00eb5bdbc885fecaa188aa23908f88216f713c4761e071ce33683aae4f30c50e1d210f745)
(k 7 13 0x2c8267fa2ca1803dc430b6f0e55853ab3fd086166c14decff40d7ceb64dab21ac808690a03f5535577596d0da418d90a781dc723fa86360ef7eb9131cc286d85001310d0050c6c840842752024504c00cca1a6813c704c3dc54da10ddc08aee26f6216b0843dc3564741d1c8f6391b173462043b46364207b83a6b0843de8c13358421ee03dc1d6bab83015903))
(k 7 12 0xaab3361b49ab20200958e501a6d630f7214f02171e04868c77017ea18ebb898e442102ef723b9c8811d01ef0306431604d0c55a381b1377156f306be01b43773dbc97a83fa71ab81e3120d9087bac80818530d11e2a0d67031914c4867c4f94c84d53c04cbd502022113e63c090c28c7218b0341))))
(br 81
(br 155
(br 109
(br 181
(br 192
(k 7 13 0x112791ca988f8920421093909b2809c72fe3e740a9c50c1113a9fb6a810aa52228992272870a0054f313450e721c75484322aa244844a72560a91e21070e4943981031c47e57ec2148806726ba044c15224e54c2ab7a85463928bb670339204390916d0c4e740fce1a04850287e75c8538a19497981487c4e47e402cc83e2df5b439b)
(k 7 13 0x2f8815a90b291c23d9c016ecbec4e74216503e31e4eafb789f204805bb439d0d0be1243478d10c0bec0c86521a22218941ab381c412d4a4840c018385a94b4c0c1242699fdcaa861aa60832b21b5005bb0fc444ac2fb030713b6a17d948212953014560f89cc290f95b114345))
(br 174
(k 8 12 0x14f4c713347ccb34f2204e3aa46719d3f45533ce8b24fd0a404210280aaa21b3cecf839210e6142ab882a3cc91239d3cd1273ddb398e27979096a013f8531fd63cf88f54a7a388ec719c7f4c1e7cd392500feb38bec3fd228f3944804a39c87216a1fe725fa6292103002f39c839bf0e79c858514429580a66cd8560327da8059f13ced534429596aab0490c16ee742a7b6d536022ee142457e4f3434d6382a38b263da93c0616c16ac59434513)
(br 104
(k 5 8 0x3979c1fe1ff09cab0a10956644a0274d598513)
(br 97
(k 7 12 0x6ae6b50d51c4f9b1041f91081c7fa722789808e69b2ac0400a3801b7a80b99a8e6864d9bf49b390868e9b13b56f087360390dc436b39e4711390948e21a90d1c4f9b3920a9807e49e03736f56fd13e6c8e0fc80dc483020fc80226cdd581f937acf89f37020ff5349f6a26a149e2058402060e1325b134d0e6dea3fe71431f1)
(k 7 10 0x1644287f8ac335bd4267c147fa2d4acb5030b5a323c68037301092104c0a7380c710d8919a5d5fb3814b093a2943cd556d0ac1fec2828254f9585db9851cc6e06438f0202fb0d671c958141c45e6ce0601c86e22f32a86c484a016fc5e6c7671cb68ab9b5a80383350d56a5a9580c7309c72153)))))
(br 197
(br 99
(k 8 13 0x23c4fa96f5649ac1addd1e2121b385b8f790d0425f60ee3ac2f28a0bed942fb2c9ae44e5c707fa0e90f293cea41fe8cd7d35a1a693e3c3c87fa9b1ea95b130bebf62357c7c4a9099fe86709c7aa43384d954e7f46af8130eaf8271e17c4c9155a9e5e13242909c7826bea9b110c55a919caabe08814e698e231faaa088c23e2ca08b7ac0ae83284724212b8ec0824398130ffdf11436b99)
(k 8 14 0x4af97d83fd65a92505f20e3b384c025fdc5f8ea921590390e71c84941318d062f770269b1eb2061bc42674a94848d1fd026ee16c7f43fc5707f32ffcf8fe9ce963f8416aee923fa3b8996a21adc7be9fe84209ea48a0310a6400d590c7f123dc5fabe5b58f790425fa909d4b1e084bf522fbb8558fadac7ed85f2a47c4be6643dc785f34da95b135905509af97d866a3f6c4ea41caacc813abe384f5213a963c8494743944c1faeb955ea42e44ea4bec550983fc52c184eaff1da916a431d8f214f))
(br 87
(br 181
(k 8 13 0x5311e99099097d940484fd0710dab28cb1a10a9cf8429d0159f90d3e5540bec3e75ca444698b92fb290719c432fb5510a986886990ac9403af984d64420276a5ee01c5f5ab289dd83f2193a8c1a2eefcee15dc898897da295204d641338e74166499179aec571d2c8a8e3390bfbb17cb2898bb1c95aa9282f5dafd8bb2b0b22b1f54c8260a2bae4e57ef1c5d8bd640aee1cc791e5ca0d7656052f367cd)
(br 174
(k 6 12 0x5903571085d0720e229481ab8524f21bf006ae21e3003530732be89d9913b333e4955006c10854ca41fd71ae471219d029dc2a60e561fe8f39671f466be81db5039d60842034513)
(k 8 13 0xb5014ce251f5667c0ecc803731f8c20740c441c1122a197d82b67074718f89cc1664555880ca35d15c7811327fa0eda8299f0724f89ce8a6d4084741081b7adab7aff83a10ac8fade08476066c211fea09321f5cc4c9917daf983a1302227ae1c806268a09d1838ff448ba734e909c768c847c63c295644c5523486269a08554bc37b35c62f913037aef87c67cdf1acd21a3a90291ca2b6a4aba28cfc0e97d8541c0c03928bece4250861a5f6aa175648202b883fd250197982caee6e3a3d9c00f1d1ece4f2153)))
(br 76
(br 127
(k 7 12 0xd3e738874955d3206b5ff89004d6da26b200107278f17c17cd6522f902d6ca1145071d01d0727572fb00ff83c78a6451d2fb0bc0d09fac5f038bf6adfa09888eacbc831ba42f9a8ff97ac863c717dc4c738ab86a5f2f2b00f46c117fc3fec7018f67)
(k 8 12 0x17d95856671fc2fb17eb289c789917d8981fd3fd23d322289acbc8e8527f06914140987f4749e4ca3c22bccf8285ac78273e3ab227b1d524a0f23fe0a02a781fd7917da641304e7d647787942644355c7bcac8aa2ae6879530d16af28a0a27861571d255d10c02cd19d4c0febc838a9b395a482b672505659651646d8e97dbf82b2ca193abf9a26fa1f90c01d944e7c99044592281d5b179c7e689958556b81d559dcd0559dcd1e54c3438bca28287131c4c836dab95822531157c45071522657cd1d256b))
(br 65
(k 7 12 0x214c8e889130269e6ce0e8bc84019785367a5392b084b21080081b09f4e40bed94e49e689132b0aeb210a6c5f656d7221580642128b22cab81806719282f7f3212b6b0ae2b8e97d96412a7982712572b3fb2f306b21250a9641c8e36b5725264036300c12aa8e5af34248fe873325a9ac4d7d9c12b58120642578e098ae4a0beca048380494ac2e86a5707254fa9)
(br 230
(k 8 12 0x4cbec741e55d6413c487903572b2f31323a59094260fc818062b92b595e3813128ed48bf5707e8947fa09c736a274fe869f09c72a6fa114bec2986b3895acac67c104e138997d85aa6914bede42d58d35821ab980bf4447c5341d9c0e3c0d68a0a2a04591552a44c166407c58e91392b95aa494912a68c47a4432b5a6c4801a6c7b689a1da913590079a1280d4c052b81a0e5af34af1c01889940799ca989e601b68c11f139cd8f672f9)
(k 6 10 0x2cc809cc828acb322124062a063b5102ca6e09cd2b25c70264a1ac9d32a6806da26b22a835dd8289cc8ca0e5363e29ea4e87fa023ea53678f0a3cd13a9)))))))
(br 143
(k 7 14 0x294379f1d01fd74899d8283be7cd4ba9b18c298e10403625d8f294da208a4c46d1b6944c3dced3c560bd46b770071c4c850625e618e389828011c414c63d9c3b8288431dacac9b1d828980b1ef236827dad5fbcac14d8817f9e9da7de76424a03fe410f76d03dcdc1af78717f327c7fdb4945f358ba016d1c5360a43451f)
(br 119
(br 149
(k 5 10 0xc8925c0716260757411c7c5760403dd167cc404fb0b9c181a991c246507e748e533521)
(br 163
(k 6 10 0x11f320548e02a3a90ae8aa94c828034c9155cbec0157ed1c01474298147cd0354c1f8c45482a38e8630602418055306263a394c08ea2805018a505471da321)
(k 8 11 0xcd27c94c1429869a81ee4fd6b8355fb0d784e6a73e2073410a98051310d4883210f79fa33240beec4bd41efa615c422fbb107b86f504c7c4140e0420c3dc847707b82cfa288f549d806131f00c548f806ee265f60681ee7f2a54c0f765133b81ee47aa41ee26760a03dcdc0617a91ea9b11a61a1ee2940a3a06765480317a9caa60c39631f210100c1ee006a65f65d8289803c70743dcb9a92102a031326406298ec0f74713052a40fe3c58970ea3af81c940f739474a9318f9520ff31e041f11a261eec607b8ea381eeef03dc34390383210109)))
(br 127
(br 149
(k 7 10 0x7d4d1a6b0927cc48f23c5dc5e38fc08568f0ac248318e3e8f818b0112e1d3f23c011d7b11e1d8104b181d076041d07605fd404098e44f02c7165f618cbc63f1808020ec2da81569ff8e8f020757f440e3c58098800c195881c71f0921)
(br 179
(k 8 13 0x20c1ff0430f110cbd4ab34cd57d1c2f9a81ffd3437749590250645821830f88fc26071c31cad9c5f607f81d2f1215d7c03b697a80f189024135e44e3fa76ae1eeb22a17d1643772ad020fe532fb773f9a1c7e9022f8bd50d1c3f0c47efea0268fb87bbd97d6443561c2bf6a310505fabe5187ba1ae8210f70f61ee3d8dfa1ff2fb1305ea812fb02bcbb85710bfa82977050fc47e028f885dbb97dc0809ac97c80f75917dddd5bf9c7e817d8e12fb4553c0bf983f5917d85f6863fe4c8f23d87f55d648f2944e1ee42fea03ddbd4a71f1053b071d)
(k 6 9 0x10204c142a0e03b2fb81358b207b82a38e838d5dad645574590770bf41f1cd0f70507264f22fb03dc762d54ccd0f747215d1d0570f75915cdace2fb15a3)))
(br 159
(br 179
(k 8 12 0x3fd2c898371c07cce7289131acc73b251527c13399651c1f11651cc403dc3fcc423bccc881e101eac624713150500f70d210840f71503dc3494991281aef137700f7ab0d04d3262026dfa8607b8681ee2a931fa07f561a1ac3e26dc3778367c130bd4ba0f7214c98842038ff81ee2a1fe86929d82fac8ff5e4da17cf942f52fb1fc33e8efc1b1a1ee42990ba423fd252348db532a64990ff2346b659f1ac1ee468f2052f5e5c30beb26303fa212f5055b13471d)
(k 6 8 0x31c212944c14055d04c4a74a94cd3b210f70bb8e08414215da904c4a36a9446d2829087ba398e1771c250f71d03dd3208ef61ee260a2a068214cb5842ba8e27c9f6b0d2b41))
(br 163
(br 95
(k 8 12 0x4c84347084da0fd561aa621454b523cd7561b9b3611c842aafce693e23a49f91ea91b42a07b86e6866a3842a61ad75682549b4369891c07ebc86c7a64069d8e57900ffab0fd0f74721011564353214551ec47210dab11d0dad15646b238d792108568c06854bc8111eae7dc6d2294cabcdb59b015ab3b0fcbe8e024a1525f60f72115e643cbb80e3c886d54c210871c38bcbbb58da210f74505)
(k 7 11 0x3b83dc1c0f75910231d3239a6d6188225b16615af5c03ff5dac4f30f743154508f924c9dc2ca1a397803fd1de6642187ba28a8082a1e6648103fead156c03dd222ab30a01c5523d5e6956056ad4c3403dead648f07454d9b))
(k 5 8 0x14c341e6c15077132f0a8682a7d49010216b3712454358084431cfd9cc721530d41)))))))
(br 86
(br 152
(br 99
(k 7 13 0xe83f823c829c7f58ebe8f13b10c21857e3dd3ec3fd47a68f82fb0cab56fd0883e47ca40a894744207e486dfa9b1f61054564f34796a6f5128dc7c4c1ba3c5fbdb68faab58c86d64a981de4bcc78428f2799620ff5947fc7c65610bec188ff47fcda3e520fa80ab68eb28f29f27603fa7b6d1f556b5d)
(k 7 10 0xac7839282b0076b2b852fb07c1f1d3fd07c4ca7983e8f071d11e3fa07f63ec43e23c1cc7211558fc6d6564a3202b6a3a0d632560d632c92f31d07001071d0043b93c0a0c58e30138d74e30e8be3e320272fb7747948478e809d8392818001c73bb10c909285f005ac643b0763fa029917dd8958024d800b6c7938216b55b1218be3347c4525f6b191f1f9))
(br 143
(k 8 12 0xd4c7478083553b1056022114c7c64213588f010bd48794479dc05f48f015ac4300bf8d600d897a85d3587981200815af0d4eac4c1b8d4ac53210ac3f2203e324a9977053da159341b43ec04fc6a008d725fc648d4d6423bc3c49ace368fa9c7cf81fe7488331e1b7940523c859c4782bc898bab101f16b1f192506487c718e192b0e8ba191f6b1746135835bdf3948cc7cce680204392be8f7f0dc6b05cd05380c7b38018f99ef31)
(br 155
(br 117
(br 188
(k 6 9 0x13402c79580a2b4fb1341fe8fc287d8f2b1fd074891af3554e31fe8f83e6b21c70c9850eae83ad6ae15b95626b0f9a8631f112678f0723d3e072103)
(k 8 12 0x4008483e9b8e1a83fa023080e029b1e03a032fd307d34b59d06e3e214714ec202be04c1d0fd38bd3f4558d7138f3a0d63d526b012a4ae64a143b8e8e368da654c9498410e38daee8f67031100fec780cf81d5f470bd7ec1bc863cbf403c780a0711f563e1f47f4757d340bedefa0353da11eaa1f850e95c2103074772b1963c1d2b842065e9fa17cd63e09b4d1f3fb0c24fb1f13ec869eac8f55184d6308679f17d5f65471123e210e8421fa15875ac0f8d6aa0a3b8ab1e5617df4747f419ddd1e3e21031063e35aa81d5f5ff07fa8f1f4dc79dcd))
(k 8 13 0xda3e42c780fea9818fd4638992414ddc1c0d8c5501fd2ff8381a9aec1a87f97c29582b490be56260081d135f0acd65f1107c3a1869c1d4c0cbec0ea3c0c2b830f8832b06391371f090bcd1e47a78c6566a0f8570627f2833affda8d63c01da81fe6a5f0a4207f47c09bc87c74ff417a3f241f6b0540bb15d71fcd2f311c7f1563e0109a3e8eca3fa355f0542d51cdc2a269fe8fe38d64d19cde47358f1305))
(br 179
(br 127
(k 7 11 0x20f1cacc7210540e7ea1a80fd4c5ea827ea356701c0749a265ea1fe0744c1d270371d1303ee40b789fd4749c3eddcbee2cc7478740432e83c75f703b16ee924b85410cb843078e121847522159324c97d8ebb82fd2b1081fd831505fa423b1e0e4a1785e1b5dc316fd071d05)
(k 7 11 0x8f6d0a9280a899fe83fd470a928481f07494c711d6c47188f898a91e0e90e8e4a0571d1e260770cc574140bc1eac4a310dd24430c7bc18c16dc638f989246b2515092b02b630370ff2f50ddde2c4c1b8380f5647824498b1b58ed45f611c7c1fe07352123c424789828ba2e8ba07150fb1cc9731249770c1f3e8beba8e2f8358f548bd41ec42f537254f))
(k 7 10 0x65ef2f9f070426a0285e533506a5e0bd1e6aa73e0e9e14c940a928e9ae9f074c41d470355fb3589a98256b074265aa3e4e682ae8150906e15352b04c04853e33591214f23c8b5314c1ad946353091fd1f0756e29b18a629b1c597d8099123f34094097a8129f53210341)))))
(br 155
(br 122
(br 200
(k 8 13 0xcc10928cc031502521e521c661503005f5bf1cc903e2ba038d04e7d355fb09e61aad49d8c013fd03a691b9b1e6383fd274d0e5852d939987d9791a90fa3a158399a4d0be6ed233a0184f3b54d1dea4b537ab0c03589f9cf939a6604bca26c78914d54acafb9dc04050fe965625d074b2067d475f2eda601e2bf17cdd8eac923522158e1d2fd549087b81993f5edbc5f1fa385921038b6128bccef7e2f91d066ee2127983e2b51d5d014fabe0fc8bb2b255507e4aa489085e605078fcd6b)
(br 192
(k 7 10 0x4d8f0a8cc8f0ab986dbbac8d6e62d97c8e9525f07299dab7a949526b4f918fb636df8252ce3f18e5331671e46748464a9ce329331371e6bd710b522161c0542c7b5a7c838562ecac948f025c78747958ee4f33943f205c7373355)
(br 180
(k 7 11 0x29d3a1fe894b28f8e1ae743347b70d73a47b951ed4591988ea98f0279d07df28c7e5db0ff407ba6acad8e8330ae389b1e0f74f3ab02b0fb47b585b1d0b21d47609087bb9833e51921f61d6ec25c72dd3c784f313c783dd34075643dc240ba4ee3595b0844f9197a901)
(k 8 13 0x2104b8e02de158c7e5332908ede294eafd816a3ea52b13793c783dc294eafa6827292c73c0114ac40751c05bd3e6a46d03ea9a58d49525d839b63a4f31087b8553f10fc868ed69f20081c8107d6ac075ac1c363c4a42a89d34be03a12421ee1f90dae7469c080e15aaaf86d5da92a4db1d10b22421ef4e2201cab1e0f703dc07bdd839557f4094b2421ee4eafe984f32a8564f1e0393ccaabe0f74d7f))))
(br 102
(br 194
(k 7 10 0x1ee19897b417c95fc3f31c5e6aa7a61285af39994cbcd1e07e4b52f333174971f34678693e1fad494252d60c354c0fc8f837eda9799985e711bd4752f30ee392e6b584a5c96c3e0946aab2704a35a7e3e533a9)
(br 74
(k 6 8 0x1a9d40c711a8f82503c700c3e5fb0b56fd1a81f7c7820c28f82986c39983a8f07465c787256b03e1ff4df6c26fe533a9)
(br 50
(k 7 11 0x19aa707d4c0fb78976387b87d9407bf583edf4e27b83e9f2a6c20adc43292e38c7873304aca12a9aa99a66d394c36bec6f136de6bcd1840fb98de61478d03444308f883fd335fcda723c47e38cd9c639c6446691d3e47f4388fbdb0b283a6703b2e711acea8323e392952665487fae23ea6be21accc3e638192e30b88836f006c96147c72503e6b530d0fb)
(k 7 10 0x2e5ad4ca9e314d54066d71acd07d4c340bcdaccc6d388f866c731dc43a4aaa07c0631a163ccbce304bc71e78e4138d72e2cf3a1ac3ec8211b3e1bf4bd8e41030fb12f6eb513c1297b7e87d83ee242d4b7f190a14daccc2515e3866dfa27a084a09710d91))))
(br 130
(k 7 11 0x47807710567041855319e3c7c3435aa67c35888876b530d1523e203f2dea3e07eb59fd80dc147cfef9c1d9d07e447f388f6d0fd0529cd3302b53e731ca74e2f8befe3fa0d54db41fd8885607074567ea61a0f8874268f9acfec1fd6387f7b971b881fb91d9d0b95f075ad3ed8e5231e1c6e8fe7cd25)
(br 114
(br 109
(k 7 11 0xd64783fb3a2900a3fd772d50e6f521dacbcc1f98fe7cd1b4bb36c3977ce39f34da01ef0e9f643b59347f5c494711785d9a8a97985ddbc386571370946a5eee0d58e3c0c148890f9a10e1c219a8aa982911277345dc3809d7cee614bd06a6ee0f70e74d638f0d)
(k 7 12 0xc65e6568f03021c2a4b56a61bd1a4aca3fa1c4e7c71c58e63f3b2928cf340519a67561a9e653a74c71ae3c9c820ff4cc6b2509e69a2fd1ac9e3ca40d018a808be110a99a0f71c40cfec00f3530d712b028ca35a98ee3fbcd33e723c0334c69c2b586a9938ef0311e06da198064a05cd1ac198671f86220d4d6b611ed69f2cfb5530d2907))
(k 7 10 0x979406070060fcec209734030666bcd1359a060e3ee52018038f548fe952490d642f2f58a9016f2510a0e1954f026beb3781c89380eac8183a0e838db7e018da3a43805fca6fa0390a3fc64a0391a3e0754c1d8d590d0f7)))))
(br 143
(k 6 10 0x2ac7c4214aab59b80e9b87b86bef1c5ca6e673e478198fb38861c7d0f91e0f8c3b5f792866c73be3c1094b583dcc48f0cd0c1ad94c4861fee18280132be8c31ddcaca66d60f73713)
(br 149
(k 7 10 0x840f72986821595d01ad60d626da07d4c340d098a9a9580d0dc1b22478c61ee354720d726d53214f19c4231e0407cfe058cc40bf1c842fb01004c4638bc3dcc705e421f63670744e5f70316158d63e150903)
(br 179
(br 159
(k 6 8 0xac4a595480a5913083c72120ea4269e0158e4a158992ec7031506d0687b928b23fd72909ca298eeda2d828ee2491d6d3564e515131d)
(br 163
(k 8 12 0x23c8f2a71c941644d3409a689a2abe0374c0b71a26b29aa60682756d612807ee487f8fd4b609a6acd49982f639286b3307ead65e0a803dc3c4fc0efee269ab2061b4268fb87b88463f2829bfbb6bb86b0fb8197e2f92f9a6ad89ac81dd769f7a61ee04e9f6db5200cbc0306ac855ac94745d874941d030ce663a874941d031fd488a9556d00753670da3a1ee1a0749a0ae3a79976b72ed95220ab271d53ca318b29b1e4783a4d595b1305)
(k 7 11 0x3b86b11056d6a61a2983453b135ba998423103dc347723ec41ee269e479770e1323c3bc5c3845bba3eec4ccc5da6a5c547283c43dc740c18c3dd3c639dc9433042dfa2f290998f0e3b8ec581d131357c4d0f7590349)))
(k 7 12 0x6699a53b100a23d0ccd3e0e9e1980d4f1c2a6660e6a1281c098a952da660a84ada3a155b40397f244c14156e5924a0549421368da26b23a0c9ab5916b924a8e5ad88d61a660ab1ee9a26875ac9d0996a8f920b9a23c342a2a5b467098a8b5cd0d3301a0bceadb5647407655c9cd2519c34551ec59c91d1305535d)))))))))
(br 171
(br 96
(br 188
(br 155
(br 162
(k 7 10 0xbd13dcca400b78b507bd152f504731cc736c838a86cc7aaa0b08cf7301ee5fb69b9949865fb2af4e1c55043c23e823981c010387b84f37303ca8a88815c7a08562a378de570e054ac2563c550e220e0beca4038700d0a2ae610a8f2b41556b)
(br 157
(k 6 11 0x3dd6427b9873419581eeb22c99f39481790a782fe113c56853f25392f41ee1709e4e216f0025a2120c1d84ab522ca090a0b93cd944f37300852278acb503610715)
(br 147
(k 7 12 0x7b16706642aabe43954279814a5cdd4d61088f390040e3f91ac3ce1c4f3038ab386c83879817ec3cf641db46b619094839250d70e66199080b70685e187336d552ac00f0b58e165b5004fc70b2aac030ede22128665e3583657c43fc0aab6a6cb841e3c54839cee30390ac95203dc14b252e639956731df4e397bcef170f3d9071561)
(k 7 10 0xea1557c5921610aa3580f081c88f096a2a89ede1fac2b0567227d4f0875118721002227ede2c8e639a380e3f11c671097b9b7e94885319785e1713f58225207c0f9271088b7c386f0c65ece222383e5e0f8863ce64783b09c822730da227e398c3de0e0e62e30f783d38d64ff1f8922114f36f1503))))
(br 162
(k 8 12 0x564f0b28f33e71761cb11313cba2e93c245a0ad84d9ef07159b0acb21dd64cc0184d780e0fc1c44925213c443780c03ccdf1ef8e56d65b0e02f075f73ac6c80e7c47d5dc444c2d0fc158faec8b11f5134d61e7560e0ac1c2c654acb60c0adac1d7dc07b838f80761359d8a80811590a8c7155356c11152d10663f198f3e0f58db4853c1087ec1f0107daa0fb69c207d64fd3554440ff0b564152cec8156315564fd844787fa1c2116c18262131cda4d2d596b2b41)
(br 157
(k 6 8 0x152b279b2130b6ab5215339b03dc0620d3c6601d85062a2c81c7e808b227b6b543183d4ac4f32d1541)
(k 8 13 0x1ee208f84f3123b544fef21136da47779281087b888144c0605cf44e1f0be9e601250024198d3cc444c39876b202062a162224390e66359df4e2a0602abef62364cc3b15ef2d01017826368f8f902a78c2673e09a23625e9d763de5b3604ccc134f00c5615b580601b5889d4552c1c2d33c2d13c2933e30670659cfc30332d11b16d03fd0e4a84d64c96c838870c4a5b45913550501f61078e181da7981d2d5c130b4134f3650f84b4d07111560816226aa9a30cea762a5a82d55d))))
(br 174
(br 155
(br 122
(k 7 11 0x35b2805bd6201c2b7d6500e521069a6e6b65330b215490ad9262a6b4cdc5503ccbeeded73a0102aa6829b80a360150c05c58f18a66c700b8a9ab28efe2a80720d3cd94cc34d3ceac4f3650577615a69c60fd33559d11)
(k 8 12 0xab3a8d328b5672a88e2acede98afe194550e3fa38227f32a4c89fc862b3de8bb01833c549678d2744462bf98bde1c818aabd4698afe3eb2a48fe8659513b7a62c6844cacf221e600cc53367022cebe262f1830e29682861111b2c258b3f78526149073de330307a703e0a80818c559338ca9d008a9698a651958a8e0e47caac59d0092835f1e280265670a407eb8dff1554cdbc719c98e1f1260c048f54b1d1c1adfca462bf8440fb7f7f1806ce5e20cabde01f2ded67f291fc11e0d9fbf14e3a93321))
(br 179
(k 7 10 0x7f550a8419ffbfb3f781525bf859130ab2be8152509873af0a8184812cac54a7037f1b233d882a074fde0e0c26fa7ef328a7148f98295f7054039513c06528edf1a2cb5433ef03153f764cd651c09ac8185615be80c2b018ffc2b0183afb8035947157f49)
(k 8 13 0x10e3084c55aa2a87ccc28f1a13c0acea0e96666ed50ea5a136a8263b9d4ccdf240ea5a13150508b3ff1257ec492aacec8055dab34c098a83f47d403fd64615d5fb057533477f02a5619c54b4494f29c7608ec2437e4388f06ce2f4fe3fa6f25aa99f7e2808eb29a4a13050d5494d2b13e425891dde4a01c444c929e01415ef2f00e0a2b0051b03956a58ab22c81c5534b425aa823b5f7e2825e1ac63422ba6a8d9c5ef36454ef21aca480ad392c26222f67c67a7ef07339b)))
(br 181
(br 182
(k 7 10 0xa8b717bc015823e78619b0554de085073fb42798844c4160aa81981554b442ba042562d410b404341580c041c441b5f5558ab70391fc1628821316609082c80982aafa1640411d650e0a678a5a0ac150301077f)
(br 158
(k 7 12 0x24940d026b21553494ef3f8a849e87f091fc25193b4ffd7c61224d591d4544dec0e0a064940cbf899da1a5631c5ece2507f013ab65341c68e01c72687b80226b6b2364644d33a08197f012b2d0ed7a1d4b42396ecc6bb4474f8751923ad447d9164239ffec962192b012d7f33)
(br 155
(k 8 14 0x65148bee7592a387307d5974c21238aa730f31cdbca4b5fc65182e65219584731301fc37329471cd3a0b4ddb2ca10c5aca006bee8ec173296f8d004421578c7e548e4849405e786b53355014057b0550c42ca26ddc044c03656aba6399bc3799abf40e734f9871bc0461983c2de0e5541b1825633832c89f5b28028d89805137321c2602083134395928cd5674039cf0cbd75b288603b040ae61e6525a2209b4c0040e7e29f30e36486bd073990e7301290d)
(k 6 13 0x3b4222b130554d592d044350404a381547ccde8e12ed0889a7c066cbdafa5a7686cd85a00c5afec20181c4407e51c4c9d379d69d37a396f6820854589d89a7c82d8f29110d01))))
(br 118
(br 184
(k 7 11 0x17934120705278bb26854b504034fec212480c399486af897826ac854b4070d01c4f5c130f85e433a320fe082a8f0bd5e065782d018ab3986441901908248334fcebe24ace80516ca85a05bf296d07c05911222a3997e503cebe226859c70a96807214f21d1e657bb8ec0ca43411e9a9e62d98c842f0a82f2681865643c57dc0bc9a06b2ee0634e12073b1301)
(k 8 14 0x5919008022a41037b2f38b82d016d1094b081925001647add6c44c165846401535845ae38520aea2a5b8a11c2582059150327a4808c2186469c0543e21376f309fd82453cdbc56741b908de49011307c2390b088eea31c5e42925232047d900968a83a8a9682829473089e92338b1a09a151096a098e2f0f8c80696adeea491931c02ba8a82c949042aea9a5b8a0b47ccde0579c399694b0803128c89a135671c6f152d7d01ed))
(br 195
(br 165
(k 7 9 0x25052f0440a08aec8f012b045aa01031500206357167c00f7841c78088868a9114b4f04b04434bcfc14808ff8a6e3f85213174061a230e05ee52d8088d48011543bbcef3081a1319118f33)
(br 201
(k 6 10 0x4919004955e152b03e5e0c8a81806008680631574c46100444378c419f003da1fb7d4f075376ce2829c55d3b462a4c689e6223266045b5de19c1)
(br 210
(k 7 13 0x4cae0c2ecdb6e838718a780a03af13c87032f18a62089da115d87330040680b14c411c1bdafa0c88bbe1c728287a0f513d742e258229fa00b984db82e0fd9de1704e2c1f19ca3bf145d8c571c4100a6d7d475886419110658bdf52067149b1fe1db25894982820691c476101ed072211954a2c4411ef8f)
(k 8 11 0x1b2d8f53c75330649f1e21c629e33c701a03af04ced3fe2998131500431014df14cf1c3305e3231402c66677e0b3c78030480b04068f93d062c0060cac4a0058a6220f14dccc06988826e9e3047c37330c4c71e9ba7d489e0883297b08443fc65831e42ff20a9aa17099984104c64bec032484c541933630379b5defa8f824162c59820c5744fe29ba78c5310461c19629b99832c10647c194f8f0bcb6177071cc11f0048fc14f172556d77864753733a9210f9))))
(br 202
(br 104
(k 7 11 0xb6758a760082e05d6a9f3c78a0083e2119a76102d7d62dea59b213c5c0401090e6011fd82e30909497f84929b9198d00ac19b1aeefe1012488f2d13c5e21c3fccc847299aa812f2afb8087c6444330437d9b02aacbea39ae6e025a23d1c0137c10238da7964b710c7898424a0a8ee753304402008a9c82e7d8f0178fe7552d19ed)
(br 97
(k 8 13 0x57b5f411067da39439062afa02009de660ea2e0a2b8a278ccd9c505459331593c0524efc118a020b57ecc173291cc0089b14529a1fd8aa0113628a433008a8b8c21362ca3b289be827abea183eac2520aabeef632a1872436abf7da2745c39a489804731cd840b97dd3cd24a63462801b9b869c0587bc2153ce6c6504e6f846503e09deb2da8152d09cdafd826898553ccfc2d2fd8013f004b4425fa085bd55601ef871119)
(br 83
(k 8 13 0x7783b3337c102bde4388822121ae6e1f883e4c47e0a9dbf8252903f259471308e9a2bdafa00f583214f20c6e661f44d646313d1c4f15c18aa48087f158a4d9ed3301bc1908545ced0f54f00de0c853c0bf79d456acc900958485887e31d9ef3301ea3a8bbfbbc54b7144910f065a16828fab216a4f120f9cb4dc7e0554d1100405658d37130fc6f8a469debd1187330436a470058a005569a752d109b8c51f405342eef3f234bd1187250d92fbce8a63422248b4114f365275cc05a2efec38a048250725fa5a560983011519)
(k 7 11 0x4d0325b06178280fc8da198ebc30614004fdfdd6e075e5f60bfe3226b2608b23209a5632c13f0ad06c108d08898e465343b014b61ca68097969281a179f836b70bd6e1b430058cbec20c052432569e318013f0900542c8a7982b01afb808c8fa2798c8833d1067a9a21cf40c0f4ed7d91832b012d15))))
(br 104
(br 216
(k 7 13 0x1253e521ba58f98e60105a029f6514be8016d610c513258327f6e8b06486c42492ca41bce92ef4002660a96a386524169492cdc7cc0653e5b58419b18d12a4adc802aada1b6545401259bac4612543699aa9684f4380f1e1fe41842b22d3d1319110195511001177d3b042c9168c84f9211240f4f3612b4e5a02c20427661270013b2d5c8b8b13355c5ef)
(k 7 12 0x198be2a9cec16bea580ca484b27cbdcfc40997b83e1f25216a54aa0145c4d94dc7cc009b8640097b813190f92910d3e490e6431b8096b2be87519b1ed1deb1550dddeb13b0c35d1b968ba961bcf82a2b0c8ef1baa99a48f9c684206484213be30f4da064cc849c6d172da4b25950963e0fc64cd5419028370c8176c7cc1b8649d5419b11311))
(br 148
(k 6 8 0x138ce5a22320d01c951905b2a63011502d016105a3222722482a5a3f87f2d610ab070db101c5)
(k 8 14 0x49010c8b1010b464e4038b84917011505ada82c20171900b082a672a8661517b12d24e280535c1f14588541c92022382a5a8b411042afa962082a921058464248c85b6258a798172d05c58d1820688439969245c64a410a3ac40a4024a5a327202394aa885d4fa322380898057065afa022a0b465624708e0d7d010f8850423bf80b626ca4e2f695617ee6cec01490e4261502762030c2132c4072a9a2a020e0b4a41341c54820380f1626021a01e9c01038724292488ce1caab6884b487254a43403afe801b713ccaac6074d131911)))))))))
(br 86
(br 117
(br 155
(br 184
(k 7 11 0xa60e2680753086551e075601cadca0a60e012b0f507e2103a981a48254aa4fd8f1b82a68c75314cd6ca1ac83d9530714c43c1b580958016b0429e61363c1d4c0cb40851e06194025fa569e62141f4d9b084bc2a2a87c026e00c3828a61f87f3adea4e94eac0fa987c8871f01e36f)
(k 7 11 0x1d51dac23b580100595af8465304840f02c2359bc32414dd1cd36087d6562a3804d3b080f08a7018104c3e61bb7802fb3abe108c28700968423e984b6a430a39260400f08012d109b8fdbfb4067bd07495f0aa018ac1c546f1947f45f601f4ecc03994423fa2fb7f0012b2a9690a2b491f5e16153))
(br 143
(k 6 9 0x3d5f48f3787fb4148087d9d1aca5cc0f96e3cecbd4379ccbd43780f91edea5ccbd536c4ed0e6a65880a6c8f0ec3b011b472f56d)
(br 173
(k 6 11 0x1587d4f8c1ef19081db53c419682bb3025caaa46c538f2bb1074d0bcc9a04447889cecc1cbc143e8153c56279af81213cc254f8c135fc401832b2d056962d0715)
(k 8 13 0x8e5a0ea872f5032f01cbe2f36380e2696c7bb4168386347038b414bd4541bc08ab3a2f9c6072f54d00e01f197a97a780e1ed5815634181f64083c71f72f5475b048e302d9ac4873705ea7d2d0d6220e1b85ea7fe870fbc70617a9f58c358883afb817ac3968224b073b152b01c38d6c3d4572201d6c7a0395ca808a683c78bc0c41b991c6341a485ea110bd45311b311ec22554c448706f84bd40c8702b1f1b14e3f86c42f537074f01))))
(br 99
(br 155
(k 7 11 0x1ac5402de47a38376fed09b1e1b8ca2a21e3c245ed545447a45ec7e74478f80b7888fa172a46c3ba54bc05e6bfe4d113b54d563d9c6f0434ec20d67ea5e4783fa212f5f7f0c23ea275cc02dfda06c42c2a6f214cac531dfb20f13f52ed5200af80f361532b2f91ae07acee2ba88fbb85152d)
(k 8 13 0x7f75439680de4bc03af05e429e2a423bfaf8c907a173f50ed6a291f7d75ff2f52d15c5006e61aedc8e2a3e8062200c44d30a9d97a9882a8f0541acac563d2c1b030710f1e0fbdf1e1b7903b2f5371dd8c1c2ee1fe570e3b8bfa0ff3f9822ee3b2b072f2d47fe630383d633641d340ecbd4dc1d97a9ffa1cc617a8768f3f51521ea220e562a5a021782f214b10e2226279880bd604544c21310914c2225477888997cf9666102d8faafdc788a58380bbc8d807798f0ef790ff3bc1cbc5d8be9a011775dfc50e5884d0f511193625d5307152d9b))
(br 102
(br 119
(k 7 14 0xbc31238d88e371aaa6621208804530366f11299781817b08da38c9aa374785f0654f846e5e920bd42f547065bc4c0c88811195f17a818c2011754daa6201bc18088bb5bc148097a936015f10bca83106325ea693c6314a7222f6acf896778c241a48ca99160dd2c06361faa0e3c05aa136be539f032015f29a486e965e0e13e47375f12fbc195306e8f472f5c1)
(k 8 14 0x1c2983622bfef2c1019838f4c87784464fd5e4bc370dc3c40060de7bc9900236f2060c7bcba4797ae0d788f8305f08bb4a6cf07222143f58306de63d7fc0dc1879839547a080210b061b1967065e71c25f78640a4dcb4bd70471a946c030cbbc0365a3306d7221e7bcc1032f500367830fd5e63c07f9246403d287f664ef06c0c070185ea6e00587bc53b08cd2bcca97958378311e22851906419c72b04717843d99634ece61ef5f0e7065ff008365e2218cbc0d87f8c20f06a6320603c4bd53e4bc11f))
(br 108
(k 8 12 0x271164e071707ee153c1b1bb542f2a46c64ac17958561e22553c07f81fe07954d0c958d8c18b05ea6e192b1f990be2f54f1582f5885ea6e9e0dc1c82569a0fd0ac6400e5e61ea954f1e8a8980e17a9ae0c82c1017a839b80a6982319526bb70114c1c2a4d76e0229c446153072f0bc5497c28916b1f6a60c6c6403c28a968152f8b40b6560c1fe36418fc42f57d06f5e1ff1617c5eb160e020057c011100fbb8fb81f67911100e5603b980e2ac2a632c103)
(br 114
(br 97
(k 7 11 0x1f9b307e7b41f92fd304c5008c8c12f30d83f25fb3fabe14d24190d9580c1c0bc29979c18c8186382f68b1369a6085e4d00ed67d8301ef18e837f10beaa5830fbde32844a6d6bff0a0a6bfe4d550226b3f013f51909d5f0044403c1a98cb040c4d179819013f510a0f2a01d4c414d0ac7d3f50183152d)
(k 8 13 0xa632062a07e5b47c6309b06bc178c803c8d28a8013705e03de0057dda0da98c8be48d28a8fe80160934c576d29b85f9b00800a4af98f17bc003debe363332182366e4d05ea03de2f8c80c8dafb8c0e124058c544c002be58a98017f101e15ac58b64d6a6e63227465821f65403c8b58bd404de0c0ff1fa80ff855f50bf8a41affc837f301ef10602194d2f01c5ea05fafe2038e07f4040f2a2a5a00e362f0101b015f05f0a6300e7b951b1100f0a03b18be36a632c1032b))
(k 5 8 0x1909a3de44f308e5eaab320bd47ee311e5eaf68b991f1f9))))))
(br 101
(br 135
(k 5 7 0x292f5730a63c219f0fc418f4b03ea7d4a38a909ef31)
(br 159
(br 105
(k 8 11 0x1b49909bd82f535cc8f627d6008ce8e07889af8256143c4342a57ffbc07f4ee541b89fe8e7601770f113354ae1b85ea17f87f54aa61a1e208fc63b9b0de6b4701ef213d0be1087bd187909af8768d0f7c50fe0eddd4c731cc457c2f8defee6089d87bd187328dfc3df174c2f50e6be3f8d73a17d88ca83dd7dc3f9cd7cd62f54701362b5a7e8220f704cbd4c4ec1cc7e3fe3c87f2a1e34e1cc3c74d8a04495730f113770103)
(br 99
(k 7 11 0x631ac4c1a2e9d51c2380de40126c031f36e4d8060423d1ba88e23e28058dccbb239b802c500400f181e3160f455ef5dfc462bd87647210773618b3f316027fe0bf3a6137b0062c6984cec875c3fc34d4e8d8aea0bd75d3a3628153d016331)
(k 7 11 0xee36260346c5c4589958f41b6a82e951585003c74e562c0772a37a6bf461f86c138b01032fb0dc2a6283177010d18a7ea8331882016286883318fb144cf59c850d98c1b2e5070a63e32152a1bc18a30f7639f0a61ad51b87f80d03604c606c1b98dc01a1e2efb70ff03dc0f7b701ee76dfac606803df06627a01ef8a8e01e21ddba144187887fc6e568f4c83010321)))
(br 163
(br 99
(k 7 11 0x473b1328e2a0d77f3b0fda3f0d184caf8065ea8e1d51c5417dd64068ec9370297561166148e638a188a91b1887f804ea4ed8a29aaf18ab6b7b02756beb336018526251a98bd48501b598c0aa1ff6e9e0a6622986f1c280d7dc62bb876155b58aef6e6307ec76c5e3eb21899b57280631e78db97f485312187)
(k 7 13 0x77171f2ac280fe068c0c6c05eada4dc563670558f93ff03ff2b021bc1862372387f80f735b4cc905f1b9787fe9c0e2870e485be1d381a30305eea5b6320daa319c7736e036e4835ccf83557f56e2f2a36dca0f8d3c1fd185e83c52e61c0e14844d5181a37c50844714e1cec0792f1bbfe984f35b132f25e37475f042f21306e7629e32f5c50359))
(br 157
(br 127
(k 7 11 0x2606e1feef2b16025f63143dc010ff0e50ff4f95315a6018300f7d301efa7d34607be2c281be48bf7a6010ff0060c6c8417d3cc0f72f90d1852648dc521ee0718789796dbf48d0ff475fc504f320c3c5fc1ee3f8e706bebee0fd5fc1ee0988652612f512afe0ff8a9fae1835f470bd42f8ff8d93cc2fb07b8bd4a65f0f1770159)
(k 7 11 0x20097d8ea4217c298a0dc3fc062c17dbd4843f616e6d5417d1c1ea0f77505ea6f938a02f50ff37c92180ac8104032afe002c74a0fdbebb97d8205fdf404ef2ee97159cac4a87ecbec0bc18b61b8b87f97247baa0e140f74f814e297a841e5950dc3df8c310ff63214f))
(k 5 9 0x22c3fd06d60f984136b4fa997d85553670d09f53214f)))))
(br 76
(br 105
(br 155
(k 7 11 0x4d10fd63f07c9e6bede298eba7005bc447780b157c0c6b1ac017d5f071f58fa97eac3283e47c7b1be4fe1f21f8fa80b788898de610850194a1dcc43b7809854c298f80bef4dbfd4dcc0fab9a1c7e17db58088868114f3013115ba904437bd392acac22547d4024e1cc3df1534790fa8016f113157c6f30a9f789d111b252a617d3cd9417e5c2220602c56b2d)
(k 7 12 0x24e55629680a65ea1a044de63de471301389f7959deb6238346e9a5a038e00c23a6e48565b09d366c3384c3c44e3159c2f513ef09a2752314b7132b19c2606d6025a5e155f421fbd6c1f97a9f44e9a021ad1c1a4397c0209fa1fe8fb3df8a03459b6a9aa86e1b49a8e5eb8aba6612a61530d06107c80476a61a123590c15b5b68dc29805ac34c502fb0d53554d2d41))
(br 117
(k 6 12 0x4f048041f826066c3313d761c3685f876f23c4c1797d8db2826ca426226b3f02fda6e15c38090e8f5504c23af9b84f35f871f19)
(k 8 15 0xf9ca8b3d998fc8358023684d3cc44663c0374101067160cc52f2d0365e060db1422e1e0c5e0c8db28362f07f60c5379db06c0cb9c1ca8995814d0c6434478638f1119131f0131965304323e01bce179b6c3aa8833f521e2c0441835de358c96e299b3854994640cc18f25e025a0345e191b0653c1ba78647c4c198f3049e061b8792d010fd9aa0d1f46554ccbec0f23610d363dcc11870172fbbb06de43cc7a6968c91e9e0b4c5636708738ea40487c52d792f05)))
(br 186
(br 160
(k 7 11 0x1e61cbc1e4bd64a90b88e9a0a2a0f2430e77ac99968d33111c633846d09e1ac988a821c3998d7438564d63150518c2b87250ac7789978ef0ff3bd6ccc4a958a81e255056ef272ab58dd3564b4043723837332dc1)
(br 163
(k 7 9 0xce0423bf9943dc3123a98414304b070c0d6b25a8201484b1139b1116403c53564b4078ac9983359319289541a796e832a564cc0a42ae31c66156b2f8835204e54a5210821a1eef44f8c15175355)
(k 7 11 0x84ac5f1643dc871b2ae8e23bfb581521cbe03fd1f64cc130159ef2d10e1503dc0fd33c100f7592d417f0b38e8f548011595ef7d095085854cac3580833214af7820ac8df0ed620b0a9968684718aca6c1fc117d520fc842c60fc98c6c0314c860dcc0091dbca662374f01a62068446d15435ad65046318c14779544c358081ac813cf1f8c4f35f59251509)))
(br 196
(br 158
(k 7 12 0x27c844a04d64572506400564fd0fde37216f014f25d0de422def8f004099b8c859150942179190aeef5933475f11c0300d1d841042ac25a9f0e30f525029651d5c3dc190124a0deb23206064b4cd5c43968172504d6471ac88ef24233de4fb546b8c97990e3c84c8321192d2b08e2399968472519556b)
(br 155
(k 8 13 0x4aaa8ac2837210861c7c1b4c7210f907b8cf9c30b79ac4f32a8857fa51c23ac8b22fb279b2837bc83dd641705de4bedcc1acbeb28e0217956f2850ce0c831cfa51e199e5bf51c840c212f881112fd58420d666430600a9e6ca0144554597310e2202b590c287b59176bfe07fd5b7b911526829de08b58e746423ede001ef8d6f0e71ad61b80f8db5aaafa38983090b29ccaa106269e623cbed553407b8295caa2e438329b806340aca90e4222de532ff785f64f3022264211cbf20ae6010948733556b2d)
(k 6 10 0x8719d2a2b063582abe8e11e66aa1fc107c16b59582a33b6aaa080200e0c0147d30c411d640c4a022fa58a85359410930482609070c489b49e621650fd84b09ed83dc7c441fb575d)))
(br 206
(br 66
(br 130
(k 7 10 0x21ef0a919a39097a8d601509476bc526d0eba098c50e1b44c4f19d4a397ac682ec384c4882974542145ab2d6821a03e596d132cea4bd54c0c929525a0d65b0e2cf485416acd4b690e410c9082a1be6c24b32f503e3f4389505156f191311)
(br 148
(k 6 9 0x128f8192f303e038eb2da0f854088c898bf8ace06832010f89bc80d87298534f2f50de5ebe2985319ab3a46fc55f06f069e11c641b0f8e42002095913a9)
(k 8 12 0x6bed29952609097a81eaa903dc1280b7c89b40fe14644f30cb98040cd58ab090cb78f89802411bd5632425481f6f9113cca92798f8989b5d209563b5bd556de3242df6220894d0e06414b2a973628a97d37a34016297aa3952592a456140697a8ba374f8c12f5731825eade3688219210243226221e6438c51a532a4130f73788e1b547c3c42a5bfb44ab7c6862c6bb47cc8746bb5bdac6d108018d2ac0366260c7590da0c8402de322227c44c1a1b486e40fb69e52a018348774b690b797a81644db55295ed7d2b)))
(br 46
(br 109
(k 6 9 0x17d885552c2085424c48b3bc851e77b5962ef5317a868a92b1562202aaae873594d89f214f2085f62a123bc22425f1913)
(br 65
(k 7 10 0x15ca85f6678f254ce399f4aa26be15226790025655955905c950b8d832aa5f63bc046d5562b39698217da78aac50099c59827319c0313cc644c446714c4c322c5ac34ac43b383227de13d4c1911034321fe2e8267c6dc15521)
(k 8 13 0x10e2b0890e59ef1050e1084c4421054fa19132b77b29df8a7782a62608a6325a0c86b9886ef0fa2a62609046717d8c969de154b082a61aaa0867c5a0431aed6b089f4ac59549e4c56719c2643de298a60c88968233e13e1c2a410d5509e87211dad6b1089f4ac33e281a43de0961c6263ac85eb1e0bd4c44a8f15555f704ce62105f6267362884ac54b9b140d21ef23c20aca3e7cc120864b46213e6c821a024c4530d1555bd7f31825ea04c1a6087897ab981982405825eaaa0872ab597d9ccc092f8bd5642f50bd5460de90bd44c8421a9ef47)))
(br 56
(k 8 13 0x684c3f4ed304bd484065460cb7909384e07fc64859c07e8f81fa9e60f9388223e143e39c18c9722711f0a0cad47c3f5bec844c442102fb00c86e44cb9670431f24e37a34a600982425ea2e1e60c8541723d9c03218309ca91701432423f86d50f1026165bc9c2ef208d1962c78bb3f7848ac8ef59028fed48478887e8150d066155d8d0cd5215048644644bec3dc88ef8f17670a95d53041b76aaec69aa0901f4189b78b46444052f52155)
(br 130
(k 7 11 0x2f8445ebd22687f41088f4ca89fe09a6843d20cd825eada1fa05995134d0c12f521331645930484bd5b6e406444a68f548bd5b44a9284d8884b14fa2f559130ce2ccaa98693821a915233470a97a820855ac2415056f562ba02b04bd634054837aba6097aa986d0287b05155d153de1281454241edbc4c132d191191)
(br 148
(k 6 8 0x261fa27790835cc8bdb39d248ae59c2f5036c4c12a5e5bc9c1062232de4191e336220d0e4fc7b91321)
(br 103
(k 6 11 0x3fadf202f0f963063fa42260216b597b679105f631dacc12f5211318e42cf720f6d62f55933819c717a9093806c19080d7310de8bfea92444e4f3158595)
(k 8 13 0x16bed2992a2704c7cc1212f5172ce0051f01485ee4426832b23e1fa03306437226488b9134f3064865447b38da1359165069f2127172ce07e93cc0fd5c9089821859504f35954c28da3e21276fb110a91fd6f9065676d023d21bd9cb1025bc4d95ee442f503ef2fa05eab3862c82f5594d65130fd01ee4f336ac8265f604c254643723381ee531e4bd404b185ff5584bd9525adeb2088bd4849c196098e47965351d0a0844d2d5983950f1)))))))
(br 216
(br 66
(br 158
(k 6 9 0x556b17a8476b6f023808670e5a5ea52042dfdebe2a8d6ef019925a0ccbd4d68e3e608e5a5ea531a1925a6481c68bd40306864c92def61)
(br 188
(k 7 10 0x3089455888982ad508418e19847c3c46a90ab9aaaaba0ab292a5544455055cd84b4643584259731909e851187098b2556383dc2542bbc1fb0095956545403d4616d55590ac554f21410d)
(k 8 13 0x254adf40413550d73620aa46b17a8980b78043de02df4ebe0a91f2a487bc3f7360b42def17aa7c82defa70161136c2065cc02df1a0840c2ab7aac4c5582aaa9f21a0a909854fe14642d41c90c2da067ac19612103356de06484d70c8f8fec4e6c0cc843f6378347e9c2ac67ac2ae143e32de0f884353e42d35434fee1c59438540319cb4278690c1819130bd43413084369c7c0444009cc308fb7f68025ea570616f8d0432aa9ed004bd4ac012adaaba005bc13ab2acb464359cc642141043061f010d1129)))
(br 56
(k 8 14 0x279868193c87e93cc4c069068f134f36705ab206c5938821660c3e2cc28c908795917d8c68b13cd659c03210bed522185004f0cc2becf762722c5cc1211f0f107ed8a21164038b168849c79108b8423c85a2159c567570275203426b2f2305cc318b8f82609e62b065a022f86447d8984b7159fbc33054bec336712964a912964c10c97ddb8c18f630324a259984d7c20ac9de428c99969aa2f513c3411192155)
(br 109
(k 6 9 0x36b3894b207e4becb36e478821903dd1e9a26c619c94bb07e89af813016081fa06c7a0c58416706582aa0c898195b27d3cc72b0d21)
(br 65
(k 7 12 0x164bd52a2cc78674a81859953389af85b0aa7ea1fac7b6b382e2a87996cbecef003de0600dc74104c64416280b59580d550a9271fd2a42b2a0219cae3fb8a9ab25a60802661fb05a82b3166089eba044a467308c211292d0444c644100c56ce15bc8ba5505e6b70e664f0d21)
(k 8 14 0x6aacc11481aa6e6298a632c15501a2c969785bae2c99e28168cb987ec629680d5c954598c03032e626361fb6287496b083484ac533044ee61fb187141e584641a43de0552c20a9a1c34196096aa80d5314d82aa0a5925a324b53f47796ebe2982437a108041fb18c1347f59d67144f6090ab83f612964cf8a212b043362c82a872c968081359c5ef304c18703504310143455557ddfcc17a9f5958a01305cc17a9482f50d66d59c5916757183621f32e85f62c44ea5f4c12f55504a8b330348458808b658ece28021204ec4675f1959ef47)))))
(br 66
(br 236
(br 184
(k 7 11 0x5187c908320d550da1925054b2261fb0945a02278648242fe600c5a16b3808262c99aa87ec20804ab19590ab5916e1c64cc31064533786c3a790c189e3302609908cd582ac93061c05434654d543f70a26c82879f004c4410f6dea5187c90f563226165b41943831c741210d1f)
(k 7 12 0x162b7802c5034aad68104202c5a76102dc51fd09f9b43e290af44a818942388ec232434ebfde438036600b15bc11e9c058ac26288e02525ea2388e0208e02c36640801439581aaad67e20043dc5ea0bd4855c60804bd4aca7b4001872b08256aa1ad6188640fd954542aac89e42821ac207ef3c3090ab86d61082421aaaba2cd5582012f553))
(br 184
(k 7 11 0x55008554d1ff48aa2a3228ccca32090cf80120c84640c07bb983fb875505306025a2ad3cc00bf98670a0ca8e0c8403dc66ac05404242d5bd402425187c8cb78f8ed6f2ccfed544c4f9438d62f54a881210bd47b0f71fa70121cde6ba30d)
(k 8 11 0x4f31304d524366de6128c128851d477a254420600b14b69d7fbc00d38876fc50042396e2b098a013144256525ea0342603426aa7f6005af14fc407b9681ef3e521cd3e52c927c556b9b0292d830f80b7f68471ac4cfc4ab184ae8e43b79fd823f7b7d1832410c28e2b1f398069c35974846f084bd4ac0851d84ba0097a878948d65ef780c1cd7d8419c397a852d65a59cf8332f5066aad60aebe0f72d6147c58d)))
(k 8 11 0x7ec3d83f4090ca79898f8028703504279c187c338519212a417150bec8b00d65e4334785eab2ce00d641f93321830943d8883209c3130640a08e1985aa423e1e204b1b8a1fb2a58e54c293ec183215702eae03426b205f142a1f05793049e61f0b41a1353808be2cd7cb7159fbc4b0874dd8b59bfb42589652bb1a06484214085e8c96b5819908cb78982a0a84a590e1be0c043444148baa4c1212f555))))))))))
(br 181
(br 96
(br 155
(br 162
(br 188
(k 7 11 0x3a0b6a17d848272fb2d07410948fd646390e560aa1c757dc9431c0c5424478e6bee5215a085f70317dc47b8fac195c39680859290e8060ac28b91687b8bec75cc2e6141ee951503ce1c5ea7c81ee1e652220aaecd38302d97b8453e5d706420e91e2b2a560e1cf65a6870cc4a3a23c5f65a1f4155)
(br 184
(k 7 9 0x2907ccff14479088f1323da6873fb5504a593f0de3f12f7b5c5750fc4d72f707ed936413c2819f8a7cc3807bc783e2d75d0f32f5ae21cbcd1e6786520e0eab20e929f84e0f984aaa267e20078f0f73f10fd74a4619f885a16c7b0c2d4fd1f50fc25199b31e0e2d0f3c501)
(k 8 11 0x23c5ac7a1c7dd423c7a1c1f69d7319e520e05ae73a2903b86755d0418e928b6761c15098759b16ce8de531e1080fb20bd1ece132d254743ec044109819968c7251d010fb06125472d4ccfec024047cc048f96a660996a951d252f70e21d1f1c4c71d250747587334f59d5531c85332147c9d1d3788510c7ba8b1309587eb507d41fc7a7cd8bae283e22903ed3f42fb2140b1fae1b2b25a0947738d)))
(br 192
(br 165
(k 7 12 0xe7ac390fb0ab6a952915427894994ef1f1331de1f6654fd09e2520b467de1f602be00c39094fd2a43a0917ba7c82a39d70acae6600c54951d0943e72020ac942b198a82f70fa87d8e67dcb56c9fda982a92a683a2a9980dbf41c95954bdc478e4ac4f91dd2b1e38627c89f23e7de19aadd94b08555f12144c2af58670e7f6218fc43f1c335c15c182f25854f9952911)
(k 8 11 0x730fb0ab3a2212b3a0ac9584e4ab360a84c32a383a153f8aa1d7d9d03bc21f10a8092af811673e81f47c970d94098ea3b6a050fc8227507e66c0ab08b8ea13ee54c2ee3a4a020292f43829988717c290e2f1d25555d1f41f9053724ace1985a8fc998fb7a807d3f5bd7c678725eef619be8210fb4f961651865216872239492b0808048721314a68280256638b99d5f13e5847494d936438afbe49727707cee5e63a4a052c3b20a1f9335537))
(br 147
(br 165
(k 7 10 0x1499b08210594d2b135f0cc75c788080081929b2661e6c2fe3159c004acc5330f35521cca199fdf581fc7d47cc33028017f2b0f3c51300faeca7cb9af4a444079f58d90f3290b5eb0b87315f58feaf88fe5f42a8fa8d91f5759080334db2b2731f55f12f5a6154739f91f5d90f36153)
(k 8 14 0xdf6a2207dc6e284a0987f328f8928d8211d09ac817bb7bf821309bc94677e234cc0aceafede4bc60fede66aa08b38fe0b6ea07c49475056f7f23dc9105115913c55f0df1a04c3f559d04acbd62cb78885f6a60cebe3ea099bc3a929f8882e6109c6e2cd8ca0cc4e928cd55fc1995b2af85f9330a53a56012d437dec08527eca2211ccc07cc4c44132b094d93306786d9476f658d37))
(k 8 13 0x166d71405ef6a0b8abe054b21336029641f933371100117d9444dc0c13b6a238a0ea227f36056238a0ca010fc0ad44484c53f3703eca0ff763288ce84871aa8fa875e31120c12718577f92757fc55f2502417c860a07e202c53f21ac888c50506f5f09598d13235d60de34847501d2f1117eb3a29015d08f7111d373f1d47d6480e048d315fd7dc11469fc7f65095f25470149983b0855250424a331f55f0550f30b54892e2b785ae2b7954846f2a89afbf81f5214aa389d706562a99be83a980f99bd94dc471bc7c13c55f8d9f))))
(br 163
(br 184
(br 162
(k 7 10 0x1ae0e0a2a2f99dcd305b1e28e1ee3a238593f16e999e2812590b655a687564b5045885ee42eb668ea198e86e067eb2074a40a818757dc0a81874fc940540c3a7e120fd566635d86521989f63f5253f1d0701)
(br 122
(k 8 13 0x664885a4eb36218e1d472509a7a008eac841ad928b2005656ec486661fa18e1da907484942579401771d596d0b38e3d02de5591d1343bac8bcc74ccdc41a7984b8a0b356020ff4b35685c5331062f3251d1505582074075dead3464d5adac87e4040c5505a760fcd58ab2f307e4b3caaa17e5bca3b360b2f63fdab13b363b394773447a6957ca0e0234cc4e337d63223959c661d76c56ecaa0ab9474e517fca6eb159ab01fabf1f34b0625a3a89f64d5fb5f47c505)
(k 8 11 0x749466aa62b38d5eb00cc50f367911827e1c6760214859013b47030678a621998ace5ada18b56661d0ccc42383b364a368dc2dae5b714ccb40e809040c84551d80200b38ec2519aace8479b6081f9030c741e19d85b0170efd2a3a4a02539a0b40e3ea6281d5c19874948401838061501dcd0741c04947ce54039480aaf8caabae5622c4db760081e540394a1c05c50143342838adf8f9b382500e9a666e1ca5ec738928cc141987efc33b96d554b)))
(br 130
(k 7 11 0x179898c54386838f2e096b382872a084de5050b4ee3a0482f30fd005b474008feadd34f44d64173527a4210b5e71050daa6cd1798e868f805e61ea77750b24b0ffc9052f0071c00a5eb3363294c43a7d8db079a02d51d2506f56034bc6e4a01a5e63e2372d02f38d2d324378109f26f579a0a0527ea19a9b5226898ee3b56b203817a94396a3b9a0a020156a5a5fc533)
(br 175
(k 8 11 0x164fca4040087d813eb53ed01b3a0694c680fbab758ec13e6ad040ad58081653f4ef0ca7352c16a08ab4125a98620981f51f1c5ab8d156822c956662ad647455a58280e6d8834f14c4d30a66c36344718a989b0094d7c4010fb304590940a021a5210e0a02c19dcddf00711ea4fd2d3b4bcd01c76a604d4d3607c714c40fbcd03e38a1b1b7a0b5041f826be8e3ae741f79a0227403624703f99d19d891cb71401c5c03b353e67cc4c033b006055f70c40e3ea520b51e77133381d07950fb4b7f)
(br 94
(k 8 11 0xd508e0fb5312d9421cde104b65ed0a58b1a198031b4101406039a3e60854cd51040e359a0aa5de85216e28820c32206021e6cd067ce710cf148402b38596d93cc14cc4aa798660e2a96fe18b1a5f11723401530f3164c72500ccc84039947ccc2085854d2c0301c331640cec07370c29f583ec0fb14c688e37fb28a45311c5a9f2be20f3082379a6a90b08660199cc11b80c942a363382b2a9e62a4661fa03214bcf)
(br 211
(k 8 13 0x10423be87cc4d94409947cc1d20e7a58290d6086603dc741716340f8283a824384c050147e45c8707e41f9cf293b0cc182fe68e361566e8e870aa7d8da1583251d01cd10420d5815ab7d6fa7990ac71990804330aa1d2a1f90560c1990ac9d8c10316414663e128425e60b49654004373c130b5b5f43dc754c01f71e220af8b281f2653080f9e97da759d7be6101d2d18b682c8eb689be82d830033f01590b2f62d1d0d1642c8e96a5a981f4b07c3a8209806951644cec33028263f22e198b20da3a1c6d83251d01cd77)
(k 7 11 0x19a02c8e8094e68684114e6882fec201b2c818cccd251d010b507b41051db49539d2a171d050ce8206d50a4591d164521301c253f1720eb23a020f85ab2821aa60054c0747c5cce164744f342c8cc74b40299806371d074b))))))
(br 159
(br 179
(k 8 12 0x28773c0511471308ecd4d19a8e3a0e8f4549462ac875de5a04b9b86d57782b2506c0c541c00c4713591fe80a25018a8883f14d6389a0a12c18ff463aa8554d135907425c7028aa5ba82101bf8062554859051304c7d02928e8de750180e750acea3a4a2b9abe0a83f1590a80fc44d671d545f6225798eb20b5650410ac82d595ff0b4bec74030dfaf562aa6154b38eaf07c2d5941026b20e53b87d89acaff89d250ee4a03eddc4d6554740e87d8b705ab15cd0d)
(k 8 12 0xef0286e9ad52500a1ee1f0aa6e7504d7c951c17d1c16bc0c4d5255f71f1354392fa38e84a19d1c26be0d3d00ea3af9284c1a0a2b8a04d2f044b2382cd5e38b21cd857fc5f67a3996a9815030ac638aa9a8eb25aea821c42fb1d0a868b257c8becbe2a261026ee22f8a8be2697cff4749417db887425736ac54710b70ff1b151ec744c15056dc55cd0b29a268eaf928280292b88750520c1b2fb07fe3673252b0ab52c5594d394e55ff1ca1fa055f2a80a2cd58059d5f0f702b1b08ebe55598f50e4ff4940144c440d532fb1d2d9b))
(br 165
(k 8 12 0x4abfaa683bc3bfa8153ed6403ddfd40a761fdcbec09acbfa815dc6c23cfd40e644b7952b47bfaa68158174d3b957f31b1501052ed08988349603ec539a5887e22a87e31e2386961481f64fdcd13f44434151dd643f58f03013300a02e49787f14b67bcb10c7bf24046afbc55b64443461e4b64161ccc3a8349436535dcea0a035dc132fb1d43dc0356c445675251d1d411159d6c415d585561d9371841d2a8ad4c221a2b98a0eb08fe859d905022c50f303ed7613e5ff1586ac870a5dcc58f0def33012d)
(br 162
(br 147
(br 179
(br 184
(k 7 11 0x10e4a4789f30eb23147c437e2c397b807cf1d550e3ea43ef8873301887c72bb7075c58f37c0fae28f98df2f737c7d4a61d6d3f4410bc9a26158bed1e520bec947654c5208566299c098a2a89ac8066395c386dbb8983dc25951d0f3)
(k 7 10 0x8f291845221c3fcb38a1d33102613981d1f55508e3b9e9607d8752519e2b7f68752c867cf1e410b35613565544c2c80cb65e2c84a578e338710e4a21c3dc2689f70e4a27d89caac8c2663b9a23c2b833ff10463959544d640f3558672f0971c0c831984a59c72b870873312b9e0f32fb770df0e0f88fc59abcf3b0cc87255f71d53))
(k 7 11 0x11593b4339788c3815765651ced1bf860f33a88c39985f60e8a6ce5615534b61d15aca0817adac8ea3a978ea9a0a0ab7647ca9b88ce9a566694c5387334a6aa0f705366a58f884d7719b1ea5e6b217c39289d46956a72a5f63a23ced8a11b860eb09b87c6ac2af34dc10e1d3f2f3c31f155339b))
(k 4 5 0x86054f58f0a438713d2fb8b))
(br 158
(k 8 14 0x46ad8c75b1943a87fad8e9285f0ff4b7da4a0b222b62cecc6998b6075d4942dad5d4cc0b28f561996727b4208255b1f1ed4683e36aea9b620aa8f1a30c7d45ad8bf82907da3c6ba82b2c898c33367ed6d00cc4c74331ffa1c2d89ac826ad898ea38883a2a83a5b13597f5f06786b500276b57f0aa13478d750878f916f0e1fe660bc945baa9987a833178750116d1d344d642d8986f01171ded0507417c3ba81d2f05e659554d9b1345e004ae0d9c3b234a402e1888054fd02e0b86ea0943face03eb72de4b555f33ef2d)
(k 8 12 0x1dc563a21c15544d1346c10dbd341cb7866260aaa04c14b10cd963dc2387e8651337829b57f4766c1d410b2bee6383f29a1d198265b04c74da379553564013bfe51d590547012d025bfbb4087c3ef171f1ca14979dfaae699e082b1bc75941d03b3a5682258cd4b551d872df814979dfaa99b2e08309dbf81d250c23ab20e998ca3b0e584af340261e6caaa4e994ac474083a13656fed012d37)))))))
(br 159
(br 179
(k 8 12 0x261ff869fe83aa7e8a828750ff7814150541664d50283fd3b3a80b6e2a8a0a8144c2c82a1f0842e766284ddcff4f4314260ee6c7eac875b715050dab07499098b21d9086e383fd3bd644c151fe8047144ddd6434f40e8d9cc2a18bc68a3d95ccf327187af626b20a8e0e814be14cffcb24599a363f0ec9909bbac822bbe79fe8e86cf802baa0dcc41869063f3ff0c70286b9c08d8ea1b150e66108b34340d8ff8f4540886808bcbb81fd7f0f73bc50f4b61b135903)
(br 99
(k 8 13 0x1db8c86308ec1dbaa9bd885593a8f88596f510a4083dddd84745f13c901a3b1beba04ea03b4f3e31509ac82fdb7af8d75d0870cc455ca8bf1113069b8ea3a283ae3bd88abe2c87745370268abf922341d11310211d113723422ea04299113b3383ea8d1ec444d7d1f140228eba6382054750fcb9db81acd258fe20ff0ec7a85b7f10fc8423a05c2621370ffab0b6fe21f916c746f4c87fa38d9323d89872bd89932de68e279db8e34f333a541b1385599b)
(br 91
(k 8 14 0x429fe89e6851daca2b0427ddd4c9f5d0da3a30c7635d7ddcd4c34c504166acdc26779b4c41585c901d02cbb8e9b8f9ca9bc760beddc10ca89a5f622260d450340d213382608bc6213f50fe9da341ab38a8e086dc315ae53156f2589517d9645514150ffdae7fa590d8515dde044de62b09b8b20ea14772a2a8a1654c6bdb9b8953fd2c8a8592fba9f78987fa2cf787fa59770dab02a760b23ac5770d01fe830e9fe9644c571643fd0ff56ebf6595f7ef21479b)
(k 7 11 0x2a8b0a075058214d047fe7c850823621315640c4c84cbec11cf6ee2609cc92b0ab223a541ee11165d4ae99211d5d0b2c907b1359035aa420347c504aacb54751c03fcbfa8e3a4aac8aa2807fa21451d4b01ee211d530d0ea420682c1c7))))
(br 163
(br 99
(br 129
(k 7 11 0x1e514660fc9643ca28cddf0c21164cd5c0f74a81ef0a210450697ebb8845957331347b2cad8988827985cee661a04c1b360684c134d01ab18ba863d296cc76287cbf1b777931d5c4d2456c210db143fc2d9347c3fba8ef0b8b761f91799)
(br 102
(k 6 9 0xb50ff2f16d6e0e80d3c61cb53703fc996381799a907b8e87e46c63b5cea6287f822b8afe94a36e51d471321f647c131)
(br 66
(k 7 10 0xfcdb86e01c3a7880543fd175c218680c790aa2c087e46c2aa28eb8a3a80da8d71483f20fd954291bd747450114769bae2989360101ee769e62ac440f7751155f1463cc8cc7ea4d21c47c5855559)
(k 8 12 0x3baa862ea03dddc1fd570313cc4c672a95e642c932368e1c8ec2c9486e3846d1c75dd150c03439ae3718a1dfc413ce5444628bcc886aa1fe18a8ed33175132623f22b92a9e62553426cc8866685775559b70340e9d8e5142c899d4aa990ff01a133aa65e419a2a655f1c46aa8aa2c89888f2265fc41fe59559d02eea0bcc9cea30babbf83e732215de4188e8aca8172fb05c01628692a0e87f3c31b17457900dc579331859a39d85e406c76fc0ffe51799777b))))
(br 135
(k 4 7 0xf63fd9901fe429913e1b3f47885393fd1f6d)
(br 129
(k 6 9 0x279c284f313ab218594d370851fa8fb38e391216d04f32da144c11c5ab28d0cc521802c53f515736c585750d)
(k 8 11 0xdc443fd0c7fe2dc08844c877791ca55150c0ed050c84745502e3bdc8f9542a97c397bb502a8a41431d2fb1042f2d6dc991d0d0b571dc99b68638fba83e2263cc8190c28369088ec9c53f501a7eb58501ea2d90898110d0f69a6f8b564315c951ddec4c2baf988631e3feadee6409af99edb4114dc412640436ad3e312104332209b41aef0a3a2798955f3255ec741b0dc74860ef4ed68c0e8f880d1f101a3e37a373f044d30f89782f51dcc876226f578a0e86c0dbfa8fd4dc1d09a76774bb50b7ce1501ee573bc50980847d6fcae997f51dab010359))))
(k 6 10 0x204c4840750c344097a9321a430a0343dc0d17a97dc5807db40f9c8741517b4051de6717d9083fd0599154426696016643e33452f5c1))))
(br 163
(br 129
(k 7 15 0xf71bd58271a0aca842950a6ee4d8043c43dc343f20b90c4d1fa9b91eda0f2eea61097a86999322b8078a2a9bcbb826213266431533250e3781c734c1d45718c5e64a427563718808964298c397a8078b8c5de6a438c445975131a7469b1b48675010d0f70269e61c43dc8426bc84d9b0f70f19505)
(br 105
(br 118
(k 6 10 0x4a8e30d07a95c0d4f33309e60de544ac18dc05df34150568c57c51fd0300d11770852f94abb8e91201816543c44c528685fea52d82fc51fd0321)
(k 8 12 0xabc60a2621052af98e8668789578c144c528e90afc871828987b7189812438e0cde455137703c43b89826f6211d11438f95544c1457075dc870fc043c40e554c0ef7ef22b82cc811cde7c742abd81e32a0a262acdc1333556ae0a662d72409bb8fe3b88caa388f8a254c472ca8ae3fcabba58081af8771ddb42ab6f189818f6c4c0eccdf807c6ee19a65ede499134cd5c096ee1e2060061e23b8e80898863f08e8603c5e4fc251654035e47425794b60206748023fa04c077c0dd333212f5))
(br 99
(br 177
(k 7 13 0xffe31d484108881e75c3fc3a039abf20766c05dfc4110ffe31098c043dc0dbceeeaa15c427bc706ddde47506d77d7550ff1b401431ae1f26ba1f19ec3887f53c71078afe82ab6a7f290ca8ee3bbd83663f2908e80f16fd1545457c707b8661b36bbb1a9835c451d146999e7fe1fe871b532173948474870e8258c04bd49b6082157619541d99015f)
(k 8 14 0x13c40ff0fc982c76a00f76fd1d05c22bbbca641ee1fe860468e053631851bbbd97ca9211db51b0d52288b1faff3020636db7810be3a07fe031fa865198e8b02ff217c74a907ba18aa9922c08da3800d583a8e2617a8a6bee1a4aa2da8a85597aa1802c627c2147218d93c4a3146be8f6a3a0679b366691e8e04dc2f50daa62f5b700d452f54f10b60f103238e1430190a03afdb7324860311466471840d7f53c6044b19b84061ba384b63c281ee06bee00702c745ebb587))
(k 8 13 0x47a64743d97c045fbb8e42e07fddc0f1179543031b15272319fd462e749356e632fca8036568cfc3e9f8fa0ba553e6de1d0cd531850950ba99882e3944c1b0306e1654fc135f062851d1323a3c88b2a0636f60dc3c41bbb81e32a3ac6125f608f79011d0528ff8fd41067e043c6550c01368dc01368dc554cd2a18e91e0ffca8744187404c40c6c2568c827e06c3820c6c094c5ea07fa55525f87bb680ed417a8681ee2f56d0198c282f50d0180395318990d1d1b0630f76d14c344180819885f11e068cdc24842a4843e996d1f9))))
(br 159
(br 118
(k 7 11 0xc60a254c63d18c7ada51c29fe815368082346c5050d022ee0e6ea2f56d0f11d277953d06eee4a9eac8a300ba92a0c4078c44144cc504c47c501a1fdc52252a2602b206003069c6e917e8288e2a38ea9b53062da9718c62cb9e822754f8e868143103fa26b206023f837188343105cd750745fe2fd00b3e0de911a321)
(br 90
(br 127
(k 6 10 0xabaa2811130a8298ff8aef42c878a05fc2fb3357c474e8c1b1e41ff1ce1e20865c7fc6cbecfc07886cd3832fb310110f10ffe983a9f87889ac897088367e3d591501)
(k 8 14 0x3a18828bec9e778dcf43728e7c7cc60cb828f4cc4146e9f7a421853e1e2710020a2e028e95287886ee27a17a8b8f99f425c84e27a3188614bec1705c1456389e8a83d0518c0f11eb881e22e5f628c7cc28dcedd3ebd28c7cc5c5b8789e90a7868051eb94051f30154f7a420e8620a084590f1613d0b2e511035847cde47286b54210788362f2e5f61cd7c621e84f9bc300a3d9b6f76103d47a2202ba8aa2806e1e25eaef6f9bcf43703c47a7fa0c5d46e77cd828bb7b875450549f22b088de8ef40fedc3d4707897aa6c3991e068c2387c4cd81a3371f313))
(br 104
(k 7 11 0x2e2b826de78c145e64a312e4bbc989df3e1b86f3e3e67a3bf05477a36bbc7c0c43e6f21b86f029b990503faa50503fabfea59917dcb800cbcc9369fde2e4228c3e3d370423e6f71466e05bddb002a383e33f466e3e60283e0fe9e9082ffac9e8178dbc051713)
(br 83
(k 6 10 0x1de7a420f50847c570b8110f5029644c54390c60de2cbf4a3e305170342e1f306f40103219906e0a0f500571a2af8c21a109b8f99f4e30fe802373f50021fe360c46e8e01050379)
(k 8 11 0x3fa990140c30a29c802cd91c0622260451c77de802066208e23466e420790d9b7d00f1790d6100a3e164140dd4992b869ac9a6010503790015903135f01ac20f21ac23600c171b2fb3f3540b97d8688a0a5181b9847993fd00dc509d19bc0bb8960d0340617d806438662c10057187a0513475f015d435d92dee7a05c4c14c5140845f67e1a0fc363d4069fd583e212e365f61b44d64fc0c211bc4c3d09f22e21d303a3d1f3130d4713272028b8171081a080d6f70da213d3ff01a7a7d164420787a61e80a3bdbcf5bdc59031331012f5)))))
(k 6 10 0xbd51484350c21884041080817a9f80a18680f181371d61402f577950443dc043407ba1872ca9dcbee04de2c0c07c3f0cef4171f4b752f5c1))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 6) 279 (0x40002100001000000000000000000000000000, 0x101286001030000000000000000000000000000000) :=
  (br 160
(br 179
(br 176
(br 162
(br 159
(br 177
(k 6 8 0x29bece9970c5f99e2e6733df6bcffc46da91a1f099def8264dba65efbe239be0f33fcf1be06e16511)
(br 201
(k 7 11 0x2f707cef83d4f1cf1becf113e822d609e25ee0f9df1af3d1c56878743620ac84f1ad2fe16f308eda36b94743d0fa36b61faf13f2d60eab784bc3c4533a8471d13f565ac6b1678444b41465c6c4596436a21e3aa5cb21465c1117bacd9f02375e1d4e52e3d1503)
(k 8 12 0x876a0221e702ad2b41fed14f13c4863a8e0e822088a5a4e40788285e61baddd04b5a128f906ad170f0a40b9489e28e1e6610845aca16984876a7a5e03b408bc58781ec840ed48f5e0b5751f3af0783ff536b2f07fea68100c5b6a471b1f103e255accffd4c006f6ff2933ff0ffda643e12900c038b19ea72601a1da867168f98df0f9e138467c7eb877d0d1d6403642062db507b03b36b2cc70e99499524089d74c40888af1f3754f14715)))
(br 149
(br 111
(k 7 11 0x1ecc63c2e43cc6a220cace47c3bbc82b034c9c91e99511b1441b7910672566d1cdb2379c090e53ab1cd0c736c8f269c3318f270c63e146fc368fdc8a34bbe408fdac843dc1906a2398fc9d75b7cc47c3119ea66fa19f8b30f30c47f3a1f9485251df731b3ac87708fd6d866187980f33ff0ff0d0c811fb093a188ff7c314987c31470f3732717)
(k 7 10 0x558c41f3f1162fba188fcf4af0fc7a1085ebe2c30d95b2813107502433f1b030ac2b8f127c236407c31702018379aaf0ac9f91e0ea1c0d0c086ca078601888ca4307dec988783f0fc4415874fdaebc2b03a8e2a11e942e77793d08fd9154464c01bb9542f2b670f2d))
(br 147
(k 8 11 0x4ec39cc730f30e73af2250cf93eb2984733ddfad3f4227e07d8fe45ee578733d2f03a7e735bcf290f41e60798737d9d328ea0f3b3791cc8f1a0b9b26b4fd047843d73290a4296b05d1c46ef8ab665983cc461c3c140b97857ba1f85414df85c4d2a81e6292fd772f3d06bab5b0a5d40d6ee1e70e359d4fcaebc179588b8717ad8492af08ca0f9d985efbf0e0bf444fcf407cde6ccca29170f67)
(br 165
(k 8 11 0x1f018031f107c328a63f45f853c1f1b21ff09783ed35a030a41108f71be129694f39017691fd68176733dd21c0f50b8a87c366e494d2188ba7e88368beb7845b02b580a59dde2c677b03036da18b862cce1487cdc25e1589dcf59c09d62af0a9877e16514828b830f5a987fedf709f877513697b9560377277cf8120595a470b285136dca7e9485e1a595b43287c83e22fcf51171f0f)
(k 7 11 0x3c1105ca3be7a07852c66a02f075e3d1075e3d431a817109e9b21e6316172438c69544f4eb5989e252724a3988dd931d10a24a0b8a27a6237cc46af6078c403b50a61e6b3358b06ca8c6ef81e6a6578e6e13d294367)))))
(br 147
(br 131
(br 122
(k 6 9 0x36b60b8b27ace0b2b7770d9e87aaf17a9047bf03f554f47322e1d6cb7062abca1b1705364771dc4f4a56074ab4a2c876fc04b19b63aee7a03cc9c3d42b0143fc5fa0f5172f)
(k 8 12 0x288c2f22b8f59c3bb38a204fc366c2ae0c764d646b9aaaf88fe86da455d844e0227af6178f5dcaece1e65c99c09fac529fa138798360df28367a59edb0ab91e47ed9acafe52a4ae7a1ad5c940bf47e73295b67556d0aa660a4bdc9c6115cabd607cecca7840f983e7c3662b8af0f991289b27f27eb1ccd7156040fc2531e213dcab3a328a3bec20ca4e1f3d60cab9cf3f39949fc803a48a9ae2b956040295d845b2f07e10cfe9eb58989ae81735f11ae2bc0f585724f08fca46bf08fd0e2bc0b086bf0a0584d729730f317))
(br 101
(br 82
(k 7 10 0x15954970f11843720784a40919cae3f60c2789483f21483ce05ac3f3478584eb1483cc298f109bfbb87d0ff7c3e51a24bda883f26880f84870fcb7e81fadc39980f1cf19e64ab02024f40614afccba38ab238fc67beeb0fca40f8a987f21f34f19d75)
(k 7 12 0xf5dd9c309f5e4675f11fd011093e8a6fca2026fd9c5c9499d55b41e5843714bc20481cb8f46317c794df9548441bd8f62f390f672c2179ad540517a880bf4a4bc13cacf3206eee521d4fc33cfc4564247915b383d093c8280ddc87aee575212efa4bf28f6fc4bad8ae941ea0634bef92efa7e4b94ad87d2fd2b772f13))
(br 111
(k 7 11 0x1f5dde4720e6faf24e09ee57e2da8b68aa6105bbf2916d54c28e1ec09271cb0ba8b6a2420e584aa51990dc83730dfa7296e1d44ea2a44fca8e156a60ccc14b980a279307b52052a65d1c02b0ba8a92e2956e0c5125ca4bf4971ce046c079be8ca249cc3cca43feb3ace1b361274117)
(br 91
(k 8 14 0x2e109f4079b08bbc81e6ce0ca2a121085de40bf59db473708545ca63c4179299c12978cc5c06d6c74db5b96e1e60799b6531e25e26ee07d2a97b97928fc3e87984822b30741d15cf290f3beeb14a182187994b98e12ac3cc94df023c3663ce79f9be20786cc39b850f3ca5851c7d0995257171e470ac848faf6a901f7610f3084a55c742115df40feba485540fd0de36e079edbb8985beb87fa0c050bf4df27ff2b024942b3f97172f93007dc23ae1fe3bafd8c09972f051e4cc1dc3eea51d2f2551)
(k 7 13 0x6e56150991b1381ea7d0b92ad8147d20c5887987fc7e959789109a648f25c6c0907f9d4544c87fa5c6b752f17051e4513a8b9982e1345e0c133e8e9325283d44c0f3017e879bfa93437071fa26ba8138fc3cedc13af98270f32fd1393172f2bdd)))))
(br 157
(br 131
(br 165
(k 6 9 0xb10fe8aa0db94eb3fd8abb6821c0dde2c362f133ad669f703e2c215e9999be29f5ac43e413e0c2998a1dbf62c588a6b5a23604829614f2fe117)
(k 8 13 0x130f95f689a356156d94d3ff15a9e211e9e2c6250d9ff8a9b22b6c53c427883ec1e60b952261f3627fe1607d41e762e619c7cc6715ac6079c5ab87d9660187d41e6b38b02f53a2c202ec601c5b384f630bcd162d8dd6abf5f09a8114f105c1d22c6c5e263e20991c0fb30e49fcd129e1090dbbe6f82fc89ea2c3cd9c3685f7d544f04fbe3b85cb1270f98b09fbf265f130f6a61fd2c43cc572a99db43d4997ca900c1ea4f16261f61b21f792b115c0f3677f0dace1309fafe3ff1753eb31))
(br 111
(k 7 9 0x264e44f13a9080dcc9c88584033684f129185d4849caa018a92fd0fb9e87b4a0f6e413b1d2b685b728dac69f32a209c67be1f32a82197ba3c59409b3610629fd610dcc6e0d80f9c6a7890d1c1b51e12917)
(br 159
(k 7 11 0x6eb4561487a81f1af1f30263e602e13b33fc98171f347150cadee627a0a86c3383ecc42a7a18964375e0603ec656109e31e213c1c7d4a4e461dd0111f3473281f3079bfe981f37f431fc3ec6561084215f0b25e1543293de1)
(br 127
(k 6 10 0x1aa884f135293ac790f45d0c438b41043690ee2618b84662f5e21d06427b160a422724a9e0ad16722c9dc1b510f217351b4790ac7f43cc1b1743833d67)
(k 8 12 0x1fe832f00f9bb978987c8671f358888672c4eb17dd1af067a0a43f4d714a6bb9a998139477414aba64e6c428cc87a886038dfb17ba0398c2f8b3901f38343052ae2a053c2865e362e1886e49f091a29c935025e12fab0c62f6d0545e178d8ba19ed681701e62e4f162500f317054212f11290c40ed22c41ea227283d403acd8467eb148bf0929c8da210a45c758b82f62622881ea2618b84662f175e0860c170a484132898b1829171441783218b04c2e2e44c2f2631874a5212dc18a98a5bf4ca1be5e87e1b52fd51253d4f)))))
(br 177
(br 159
(k 7 12 0xb50337b8cbc203ed4c7087d81e8987cefb3cec00cae170f93b652d47d539dc300fb436503ed4cd11e8576502e1f3861e04c2e569d4bd79d9ff800c7a267d1de79f81d8181e6fb9e8e079a987fe098ec0dc2ca221453dc0f37d0671f990fb7f)
(br 161
(br 103
(k 8 12 0x13d3cf7f2fac42c42e9e21f26c823a63ea0ca434f7d9cf3b1b22e04e1e4f54e189954c37d9d1fdb20aa2717c44e2e5efb2ca37ba3ec7ff5e3f8fe838f10a6be213931b4262b54c862e1f87d6018fe571624f522e2e47f17030f84f62ce0140cb91f102a76226588278f513f24fa6fefa1e65895caa2797c4c6d07a87c39032700c99d904c0fdca943cd3362ce03cec43b95c81270f37f7d0fb)
(k 8 13 0x1021e7c2758266d0fbd903692ecd683f879f0879fa8251a50eb43ff0ac4758fe1e7c2861dbac679d823d69e24315417bb6ab87dec87a68c36cc580f197390c6974f13d099b13fafcb0c4c95c3ef646c570b87a262fcf42e3180fb0f31b576d0f348fe04c2e990f9b18d4f03d51234ec8434a89f5b45199069eba92c447db2a67653dc0f37d17d119c1b06c4c6d1eb3878098dbebc85136be8ee9767250fe3688a88fe263280ba6ced233c7fd61dd2fd6ce1861f33a12f9e7fd63f879be8679decac4830146d1bad1a3061e44e36ee51977f4f71703))
(k 8 11 0x162c94f03ec0c32a78db7417b9d8a2da1d7538621b28b8393b13d466744018fe8618e8d81f01bbc58981b72ab8a7620307f0fbdb15d947db41c3d6feb14fd0761f22c53c63ec1da78f0b283b58a789beeb43c3170f0860bc981f618d542fd62ab64eb17930ae1f66cb87ad9db43c2fcec853201f3867630cfcd92b34f58be883e9c99cac0846f7de422c3786a23bb3878eb67692744580ad1514f707fd12b1fbeef99e278ef9d84be89f9861e69eb170341)))
(br 197
(k 8 13 0x1a31a689484c736892e0820c36522fa223c140a3cb021f164090c6c13c4a49c995101f023f612cc7e43a193214b49d53c45f440d04551f8569c979643b148df083e60ec525fc21e21d454b213c6c1320b021ffb189e23bc25e079a67ab21e22607c41e8e85302ade14f125014a789ff28daaf4b8ce7a2a1395e86b20ec7e5f59408ffc204478441d6e1a788223ff0fa290f3e1431b0309)
(br 122
(k 7 10 0x102b5e12f2c81f21ff81e7863e89ee239ea67e123853c0f80c741783e236d29e7205ccf7417385865ff0f89860e8140c569fa361d4171dc3d4aedc0f11585d94bc3c1c9713c662b00f32b811b13cd9618ffcad8cd44f01e9fa564b8bccc1c03e9fa9a2faa56c3c548f980f3539f94f2509fa2e4987983b8fb079bc82701c58a7edb8b95878865f8d1fc4f75369050b)
(k 8 12 0xee917b1f43cc7b0d80d959e6fcec09610cc691b27210f42c8b37e1edace3446d0f7b00a09af9712e0a25049e83388522d372278741e79bf1e43faee418744f25991b510840e9329aa24f1b5f43d67250ce1e6339f4bdc0bd319dac1f4fc670f30b4d2b0171e207c83ec2f71f32f8a886107111046e5217c5dc136dcae659da41f8d96424e41f8481c9447c46c660179420db40bc2759847c46c3c1c57b461c05fa272f94f1d18f0da09a66e07cf447e25c14368614e7e49fa0e03cd843ff0f9b3ceecc079bb87f2e4395be87e41a18560507670b17)))))))
(br 126
(br 147
(br 113
(k 7 11 0x1f4765c13cb8a5053edd81ef63e99ca53edf94a4e5f1e07ac44ba51789f55c68c795c344fd4074dd93443c4272fe836e6991afa2c90f10ff03ea9613ceba828b922130f673bf1ed252e57172a4176707f522174ff2a4ce1fe5f85c14fa5fa3c83c0c75c7fefe2319f40a0ffd1c0f6f793f50fcc1e1fe8654817443c4bf0fb7ef6571d3d)
(br 99
(k 7 12 0x1ac741ed7dbc384e1d05ebc57876741d57bf8128dc997310744681e3a23b2e04c2f1b5e6e04fa26b871e50407d8349c3e3c54cb874239880ea3c69ba08588b87a2b133106878d807d81ea179d138d01e23d03c3ff5d0e2643fc74d61a13c4dcc6873516b3a5abfabc170f2d724096b750ac6a4c9622e096b648b1170f072f)
(br 103
(k 7 11 0xfc04c1e629b62298ce57bebf90e6a8615cfa3a3ed7817cbb8994a4e0784c5cbe4c0ee7e3a29bd8a64efa4790e078e5ae0d9c439a8721706c4c9e2b76b04496651f44c3603db9f978683ec5938ce173ed787dd300e9a971620e75b7395486b278705cee4686c3d43f971624e0f512ddc6fd258bc989978272c5ec3407a8d6ee5e267d1d37)
(k 7 13 0x3087c40d5487f81aa97905c7d0bc0bb3aa5e4239fbe8789e80b97a7f92e025ac753f0d9f53e88f3f13c4753f370f1102973f1b8dad84786bdaa4fa3b5e0c6c4860fd9c1e85cfcbc34794688bd910f6eb7a61fa183d791f8e9b9981f6453c85c03a7e1a36124982e6e266345308b58791b3f0d415480d797dd1))))
(br 107
(br 165
(k 7 10 0x478cf2e4b91e2e0a1bac4bc6158a48573b5884c67990766e758ed0c0287d88b9887701e0ab1176702a0a878baba5851138963b09ec45c1407d9daba28b127088220bb2bd81ea0a8b876b1329b828539b7d2c40be7a980f1765670d)
(k 7 12 0x3706e1535630c44f16d1054b21ee79521fe79430bc445bd9ceae2e10cc5f43e85f440bc0ba829a210cbd2e688b8297e868a2c0ade6b016c76c68d9ac421a28c4145c2c66c5662fa4e1601f566315c57270e9f80f675495c572715c750d64310744b1f9c690e648ea2a1828074c5e5f5524383b560e88d3b973105d15d))
(br 111
(br 97
(k 7 11 0x1a50c741c05eec4e2a0a0b8fcc3f0541c35f41705ca50d510621a4e1ec3417ed7aec5c450c50ca50d5111440b798d90f310d270ff02f760d28dbb0d2293829f43b81ff0da51b02e62378ed149d3783b17650d277941)
(k 8 12 0xf6a21b9748b028747c9c174c46e0b0a82df81b87e8e9442a6be5ca36e7e6014541c9447c39c6c1e2a2f607726a24e588ec1ba8ef9d66f21c16776603c545ec3796676821d879382a28a205637a60a0fd780a1e09c3283878828a8621e40a8e07fa5cc46cb7097cf318b0ca6207ddbd1a37b70527410d05415092bca2145ecafa51b13a0a48b82b3907c738fbdd7807663ce1af63a05d04208bd78771b1d0599))
(br 131
(br 122
(k 7 10 0x258c8bb10b28207e3ec6121a45964594104c983e07d65741f0361ff1e82188623e01bcf3101fb9e25996943c4f564250c179585618a183fb7074392b650d1f070eb1e47d58c41f43036b7ab0b7020ac5d86871e2182e5662160c50c17930901b310f50ea2bab16256c331170705)
(k 7 10 0x621882a08153d01e2c75e18828482f2b0c4141c034c4f40481d8407b10342aca0482a0e962e922989c03ab9d83e1a2e8620b1f077260f86848b1194347c1c3c420a18ae8b3115e153b091623e8b1595c1c310c42c31090c41c145d141a8c64c1a2e9247c4499890c3fc3121aa5e421a58861a269889a09c5d14056874a57174b0b058f))
(br 115
(k 8 11 0xfc1ce4bc310bc2504328c4243adb83c41454288bd2c05424bf4f42f0ad887225916725e41036ae2a2e9259834a206c745f7e01d455c01cec1ad60e8a2ae3e1e20480a4d01cbf4c050142c8b02979c9161882a087b092b8620f105151745104069787424150e81a5e0e178540a8382c3c4348adb829f983622d6e2e2c41f4c588341ce4825e0914ff245ec5c140286c5d5c540702813ce6100a1b7b01c0ff7b390d1d99)
(br 103
(k 7 11 0xdd625e260264386e0b6e0f1ab4797868c601cbeac7e64998858724d5787217139279e791626e0e5e920258b9789c986984cbdcc2c8f27d1d2f3f0d1655e2182f265e921bd0c1a25c368693af04e7b0d1d3109)
(br 99
(k 8 12 0x2a09c563c0bc999e3fa7c81e2d71bc3cd4d0c0e2613a1af60fcdbc1a871a4781c0ecc83a27560e98cd88743036436f3410b2820b89a680f1bf098b34317af01c3b4315023bbac8c43c475140a8b83d0bb18984f112607170f44c4303ccf09780e0383d931941f844d65bcc0f44d643f31262e26992f0f125c3a37c990fb8f114cca7f4f703ec7f0f31339e76f6861d83ec15c30702f31713933109)
(k 7 10 0x20c09b19785e31af07303c51c7e1a2689665a5434989ac8260998836922a1e63c8f311141c991e532450f10ae27453cc7ac8573b1f98631f2fcf4de601fabfa771f31130546301fe72f61b320c47c0fd068771393590f1091d))))))))
(br 136
(br 154
(k 8 11 0x3efa407df4bc81f62f75f08ecf79007950b87cce9d80ea542f7392501d3b361f3620ec3b790ef5d379e9607d95a170b44307d83bcc7d80e01c0c86f20740c071525d709f2960bdcb46a070fb3f04bf9a21f8584ad11a22a12819f817bb7b7de50d740185463ae0a9f968d331095313ff56eb034d1af04ac6d1c33f0729ff3f75a7a80ff0fad754c0fc3a1bc35d7f16a431b4fd746e351dd722dc5b1e62fd391cc3f3713c46c4f2fd170dcf29)
(br 90
(k 7 12 0xf612025ed3ca9250a2e77b062373ba9d105f091b09112f521e286369e0a9b10b04af8661d2103a5e5a4a3e206c5e12006be129e228253a4683544199d834de228243ef9c0c675ed539e23412e6208135262375f1d10ff03a5ea9077520e65c1ab12fad07753a20e06f4a3e60fb2a5bc0ea97d141a52b8d197a93b79)
(br 98
(k 7 11 0xdad82e1b3b828218485e0e5e603c47d8c2f0e82d680ff6311a297b00bcbd4a7fa18d87b9731852631b0e82a782dc1e3be1fa2dd3c0a1b174ff03627faddc9dc4f06c145ca40fd03f40a2f520f38632b49e9068f5b00b5e016bc3c45e94174784d0f51050ec621e345306b617e42c614b3b1a2983af7bd1)
(br 82
(br 194
(k 7 12 0x3f0909e22a5a0aaa47b0346ebc2f90d8bf5b7441515a3752106971ba920e88af68b982a2f3f344dc2f2fd05a2a36e88de7a7f82a438dce61b966e6be2104540d731d27aaf0bf5b4df3f443fc02a5b6f525717952578be94840480cfca9d11682bf3e7902de27f431b790178daef083adaae8b4542d7310c431cecc154f12d3705)
(k 7 11 0x9e0521decca1040e9ea7f07e345b53fc4505c30e50c054e8e105392f8d9a9810c2c14a9074f52a45fb9e97d6128a997d107f9a22b8aaa42b9887e78d1a92bbc875344c4862a0a1a29f20fc3c6753fc310bc0a570f54b2848f23c8289dcf06c14f3a28215c0a2f0f00c570f03c497a9d115073b))
(k 7 10 0x9e210ff0945a0a87f82a4ff570f7a20ff21cf02d15392bcda15210500a17816cce4aef2115ec25ea5dde48f1e81e2771d0f63aa9970fd06e3a1d23aba2a25c6c31094f572bcad2f054144b1d0a484f203e205094f0140e2a7957bf3b1ec7b1ec3fc0a523da443487e12761f61fa13cb710b7c9ec2d3d87f82a370529390d)))))
(br 166
(br 127
(br 114
(k 8 10 0x139bfc346d04eacd31f86a7be780a8dc0817368784eaf7c0de98da02dd8989cab1f9c87980f1711772263bbc88b772722c378a19ed16ee0161f2568bb9396f0141522c2705411b0f6f27a0151662014c42c2cbd83e2318b090eb0f9b6d584f18b0d070f014da1f8680a16062810ff8b00db77705410053687d583e61a0e72ca01db51602a6179493d3040e0281db4c1039fc843038ff3c34e4431f92402c0a08cf0d071b29)
(br 82
(br 194
(k 7 10 0x2bc3642f220cf44327eb6872439e2a1223ec4f1cf810aa1c8b0289e267c0e8f084b8de79fa080293c6f847e22c0a1f0e478a838ab278b280a071f513c502932ac9e3a24313c41cbdc0167feada6437f03f68a0abd3c4af43cf37)
(k 8 13 0x54279e7f1fe74b1274346561031b19d01cc11f03c14054165eb2c40c40e1f3627f9d02a411b0540541d1534f72700a9053df3c1e60142c82dea6309c200f07863cf087c9d87cc288f981f9113947ad3d5941054c340f7584101c3d9441530d4f500a416f4f79d7b0070f93b1056a344f6de0d8d041ed07cb7bfce80761083220f28303a2de288681a5aa04622886a7a9fe941fd6062c0e2d47e8141048810f071b024eb06a0e8938238481c54070f7b650241448705ab0f071c3a281678d187054153df))
(br 74
(k 8 11 0x751e478291e6d03c974105d100e3a8f074824701cf21e0a1e56d446c108740e8d82ad8d16d07dc165c5b87f8b2078daf9907a2567236a2c97015b744830e92e1d1323de46e940078b0f131b06cda0541c87446f33d9831606867af9948981ba256458520ff03e8b69cdc82914cca1f68a00a83a21a00ade2de3ac527f28a02869c81d02b78120445247b2e8a086bc83a2087c410eca1f69e0ec18b1377)
(br 98
(br 84
(k 6 8 0x2cad9cabc83d1083061d47a5c6c72a3d6d5e23eed07a34a00e410fb45082372907c81f220e7a981237650d77)
(k 8 13 0x176d10d8b625db46efc3d6889e37724b8d153b922da3325f22983e445916b75e209ec0807139d04e5c1fa763407ad50e9eaca1b4a0ecbdc1f25885cd5d887c9331a1f63f83e47f207c87dce803dc80e369e0e437020e4360ec1e11f0179225cc47fcbf0fb8d82b2af9765de881fa911b09e0e720d9ca0a0e43c43a2100ebe641b68daddf89e099141a3e6f97702d9eabc86741d0783db71365a5111a2420d8e11b095b0360e9e5d8af6886c8f02608360fc20db91b41b4a0341ddc7c77708393b83c385b72df95f4a77370529))
(br 122
(k 7 12 0x12e029e97236005935ca7f8434a22ebcbe56c24c3e6220394df8db69162e47c6c7b7667842078f14cae403a7842930501e644403ccaf9c8578da2d048b22c3fc0dc583a783a8b0e48b1d071f77)
(k 8 13 0x16ec7a01eec6ca400f721f5e12901c44e4007b97fb7b9d1d2bb01ee5feca420d293a2901e12ca777b790cf1f3adbe407991100e1f241837071d7703fc0f7200e7f2b9531063e2c8eae73dfec3799482070f96f97b390d08348bdce8976d00ab674bdd78f40907f8141d071b2905f089845236820ca1fa773b378a415e4229d9bc651d8073ac1594344401e0d9422b2abec22764e841964273c0a07530b206f3e0c2405ad650d7b08436884256c0ac361a0e9e0bfe1a0547b06439ef64381a0697b9024f1cf37052939bf))))))
(br 152
(br 82
(k 7 10 0xb1eb14d629ee1e54c209d81a1f201b023e606f5a7ab2bd81f53b1e5bd5c3043e4ec03e191cd13706b280ea7be5a8fc0e06f5982619a26e68a78838fa807df530473f34435046e1a3c3a668a788d1e14307cf29)
(k 8 15 0xad27b441442e041414853560a0e07726075702d3c2889cd314594520e0ba3c20be2a3d61380e523ea04dab0704d071f50ff5106b28a2279395cbdc430281d725753b101cd683c1cbc1f90a3328fd14103b328a41fe1e2722b4784e0dc3c545dc088a54664140a41c3c0394edabb580c4e1ab5f1d702237e28ab8280c43fd453cae920437fa2827a07e43606514a7a83e4be6ec1fba2a2609c814838684c67a18360a6881c346ea2ee10c2c130704c1b074f60dc8430b3041f29b0ec45446d0145f36dad27571f))
(br 162
(br 165
(k 7 11 0xb87cbc6702f17cf29ad03e433dc253723e1c39e522e9e09fa5f9132f1565e150ed689d38556cb621c88bb952898f8ca29174f1b0a4ca0c474373305c54141bf0eca32948ba785216e1d3c6d1d1fd1063623873ca42ac7c0a45d6f873c290fb0ff2ab70adcea98062beeabb10362f6de14f015621f36717102dad105eac7fe146941d13da2db723443c4d15b17e11f650f)
(br 159
(k 7 12 0x2713df3b11e7407b162168f08883f5ab383f1ff8f80f1ea7886ff6d61e111cf384173859dcc1f3110f93856a0b88213a57301fc2b50f4e11f737b07cc453d5942083c6c2a02ace12a7ab99e87e731f00e899f878895ad4c13c77c1f6ca7097b8250f85dbdc39a7ace83ff61898943ed4c11c5c54578789f8d1811f84f73fd330d6a860785e153d4f1e1cf29)
(k 7 11 0x149587b5a20556cba207b383292b44f41b8c432a8a7f9e8522f9e128f887a0f594c41cd68116514eb9a957a21fe9e4583117051e91e38416046f4e856ca621e07d45323cc787a14b59082980f4f5659d7b156a63ad3d5949cdf6b89eabf21be7b847eab2917d141)))
(br 157
(br 190
(k 7 11 0x4583c0bd68db4433b7826ca26544261f61a34a9951116314f1333870b783cd4c07c9aad5945d7c43fc2505c6c314f192ab250ae1f6621e3e202e5f5a29a786c54a8e885133b684c53170f07)
(br 91
(k 8 12 0xce29d48a44f68a3827f0a9c99a204b446c0968aa8a81365149b821a892627be6f1459448aa882a95113d52261f606a0a45425b55427b45b544510a6e44c28b28431510cdca45f3d3fc37a199448aa9443fd2aa44c3ec470122a9fa310a440b2b7b9b830a38266eca04ea43ec092194f0e78915533827d29094adaa20793c57a1a4c2a122632870e7a1948baf887f804bb898861b99e86521bb28ca1b90ca46c5c17849522e012bfe8329a52179)
(k 7 10 0x368a9161d570f0432fa20815ae7a38dd941b83807151be794807f9ca782a1a8240eda4980edaae1e10a674787940f6881e649b85bf0c4f71a3c2de8601c3c096881db4092a7451c03a783e7a26eca34454f20a8380553c7473d1c0737068c789b815d1e1cf432917)))
(br 177
(k 8 13 0x260b863711c6e3e6482fa237848fe4648781741d1278e6138637e100f4f10504c1ec41bdd62e1e154247c762bcada2153440f909050260a144153d4f405f45040e378ec27870c0be88251c1d839b80287ca7881ec59401d5c3c8b4f6880f9653f832abb6a64ec2434545b4274a368ca198fe9b54402c880a84bdaa5b5542f84aa44cf40fd0127a1edb43e446d4ca886dadc65070f68b6938430f27832f0849e8ee5dc88cb72392dc9cac4c7c0ac3c7c45109828a21307b10fb)
(br 197
(k 5 8 0x145f442903f3843c47c408a8cbc27b9e2602f3d1de101e6b1f1344bfc21f6732509)
(k 8 14 0x1fc7f93007d37f37045536208207e14382ac41f92a4840e6eca01b6b1e908281e6113853dc09df93057e7a7b83cdbfc28600f0f96527b83d8a993fedf1bf3fe58a7bbf8070501e4d621e9bfcc13f4981cdd3d4a4039481200e9f2e078163e97847a01e4c059ffb84146e3e24d4c10e9eaca0abed654d887d81e9487aaf7e1bac59c372b872ce108dba209a905582522e04860b6814f0c582e180fcf0c59b90d262e02b7224c2b73c2127a10d3c1502848f8c1b9b1136f)))))))
(br 131
(br 76
(br 99
(k 8 12 0x2dc62062120b0a41c5d14556882e3c05d9c1ccc0dac8c3533f84ede620df6e22834276f4f18713ade08165276f7f6198a08ce6f0b8581a72b243fe6f8da8916ce0a64b148ff99f9465618d8b838184e138346c7286c0c2ec652787e511c6c5c878fd106cae17adce44e05ea722aa11f3ca07f97a78882474381fe752fb71793006caaf21edc0345d57940b97e98c071aedc3fcbc2759672d)
(br 165
(k 7 11 0x384a46219dfd2c4c8a2591425b08b84f8b0fe9fa5e2726255642da884e2c8b074a26f896fe2588ca8da788b09716ca2622c36ca0dada88f81981ffdf14c529ab2262c8cd2e5414f08c47f4b8b670314c30a9826ca2200c7e9fa520ce04962192c6f97b8019c97b8f988b282b610ab3f6b0fb53056032f729670d)
(br 110
(k 7 11 0x15201296258f9882fe260f996a184e159531e2e0367a258ed489c995e5902e4ab7bd8d91e1d15e1d3f01f6fe13b78de226236820268992c3c564372a164b4911b3d67030a60bb2bd83a4e478b3a505dec6c2923cbdc299d27412bc3f3d009db3d59024f60ba1803093f1b670d)
(br 55
(k 7 9 0x1bd103ebe261fc4c54ac8bcce5a860c45c1e8bc5d241d179681b2c9e85a2c848e86a2c848b4bc4e4c090bcb25a0b25ace2c849a82c968c5041f11884ce868110ce5eede6257812b20ce963ea08ce8676f06d5e2efe639e1682759091f103)
(k 8 12 0xfe884c27094912d062ae96aa0c6bc31a90489c98ab04a389e2ab6b0b43e16b4504111484f093a62688593d2d05626820a44c24fc342703ab745899447c1d0592a8b56874fc134a98a0809169ea543f2b5066316ce060e80c1d56a192618a18ce06b20bc94062b46d0c2c130680c018d9882f0ec992a48139306809d9e2f94363fac818483a2f0990c13931645967030b2ce1a5a03ebe260b30925391380497928965aaa16c3b5209139302434166544196c5b395e3f8670d538b09039f51f1)))))
(br 86
(br 165
(br 82
(k 7 10 0xce07162d89cceda16d48a90f1c30a48a3ad4c535661aa4ce294b0a435d433a58a6c254d885e04eb6daa91529492dca933c196e052f0be64e0683fd9d523656588cf0faa5b08cf313b1945a58a4962c34beb0b415492957)
(k 7 13 0x28066dad124d617f46c0a06560e89219cbdcc4d612b62611b16f161b67032b01a4a75034c20a4960613b683445369c23f0d11650f1062da0d83c46218db868204bdc35840cac7ee40281830888a40d2c13f58a5141f24cbc08dbba5860a261ea0c2960d6967ea5b152504a768a076294f907ded83bca07662ca611f6d57))
(br 99
(k 6 9 0xbb440ba38482d140b8497e05d5b7982e0bb7130121ea570963b1bddbc242b0b1731164158da085e6160600cac7a04e5e1b130f52b8ce17938aea91b172d)
(br 110
(k 5 6 0x6b609c0d04138184c3d407f64c955c57548ae24c7f6a46c0d9582b0d8b2717)
(br 55
(k 7 10 0x671703d444a96f310b28e03026177300c441387db406de62822c9141a068788523b06c1f59131bc221a8e1b41a2224c4c138b87db5bcc4088d97eb2061205e040bd9834733faf84811588fa8273387dbf9885e06ac42b56b9895ade11b35490171bd12c95206c5cbc54672b2d)
(k 7 11 0xf8ac066245928033198ae8018da2c56624592a486b5707a8ad5b030903d4930aab9686de505e612a7889ecf43b13ca40fc256c9e22271bc1af606106ce68a0c3ab60601acea92fd05b521e27a1a24eda68862d15d062bfa0f1090d14c3f29031fb90b40fe92c98610912876622d6d57cf)))))
(br 186
(br 165
(k 7 12 0x158077f2a0ac9c662e07ebb62a25570030f50bba82e5610ccd5dfe43692a9a618d8b3930296fdb36ddb57e10172b928ae662a4a87d90c950a45c0ce10a9c20aa902a66af8696158562e15806e117050da0f8ba954562e3e1a678fe9fa0b886b157650862e1b6941ea22551596243579503d415828b81733369a6654557c331)
(br 161
(k 6 10 0x45b78984ab7a19062bb1d898836e8a2c5c8b12aba2893251880c09a189517034ffcf086624980c947c425c986f3109a180de44b20514791d45c0c37c39b2c6018ae1763653105)
(br 163
(k 7 10 0x188b8622201a4b0e02a2e0aaba2828b19647c34fc4198c5c0f102554f44f18c4d59c306cb286ae35ccb2a2549dbcaa1fe631ee04809474fd0b21268a08860d84a3f08170305cde4713026121e87c63174ff0d3f2fc1f5520cc65487f8b82a4998d1c86ae639e10e3c0606e3c2517a903c42625059471bcfc6c0c3d03c45cc42416c3a1b93255779)
(k 8 11 0x4a1b5640ce10f8869c20f8af83e20f564431be10d471862c82f9e796f30f43e36e787c4f21e21a2b4b23e20dbc819f80bb78183d89dbc22067fe06b7b80fb33d0e540fb65e103e40985c3e5bdc07c8ae1f7caade11e4270f51e6b422d3fe0d5a2e078662154ea26102367e8700b028775030ac3e170056d550ba3817bf01557843f033446182a1c7868de028f81713b7836220604e1adedee0680f840d01805c3e594353c4552b87d84f104f3e54278bcb3d950f642c8980617cf01ea26030b8281b6bc785c1b0379c33141))))
(br 196
(br 46
(br 122
(k 7 13 0x279ea2d8c4d590eb7e8b617951649d10f7c1f6622d0ff18c63310c62c315d0c5245a3e20199de4178b83a6d1f071c35600eacc401a04c3436f558de6216176aa7a0d87a831553a8b96855dd86c3d475170705)
(k 8 10 0x55807e1b3290aa1f61c29fe5a384b41412786ac1ca5b40fb19cb492154c4671b52217552d0503ec169245ca5e43cc03ec1d5c2bbc8018f9ad8330fb57079504307291703ec0543ed5c576d0709f22e0aaa9619cb41b59c3ecc40b51e740545cb4a53fc0184817150196827ae8270c670fb311f10ce620945aae2a930f66717037903d6d47886c317310180f52703f45be11eaa843949a88fda31172d056f))
(br 36
(k 7 10 0x4a84896aa829e46700e52ae01ca41e6aada01d5c5795036aece2ba55552c2903e1fa953387f85d01988065a07a80c247c41f478cc2daa8f41ea5a03050255d5707abcb781395d888f2723c3f449168360f2bbe00a1fa0293c78050fd3dbf0da3e0f43f43dbb0555123761786c4d95270f513)
(k 8 14 0xde7489806e552c21b2898f9803cab68922d07c1c4f7e944b378051d00a620703d51c3d07aa18d89df81f6249481f6290f31b491951b4922d276f0668612a0e1f61f296ae07c4c49125bc03aba58a87b2607b265a0f6ec4c142d87f87e2d0394c672b87df284a31038f80a7adaaa0c58c5a250b492311b0365a139887f82197988e431bad0b46d1b179c189d10e046e5411c6db486156305a70a18d84e621ff9e048365a3e207cc576f1b79036064b1c227b70d969d62b87c4ede7583cd54c41410d4fad3a09237c25207d49ee0f94d086ca0f91b4b0717)))
(br 206
(br 46
(br 130
(k 7 9 0x11c4c5346989265a36a54f63da986812036545f24c463dcc429c99687f85a46848f882d06978222d87d4db41c4785cc48d0d0c431090389807e899e8e654a2e1d6c1cecca4b353172d05)
(k 8 12 0x683e601b6803d280f7e00c3e51aea111f34b054da0247c4f206de01efc36540903962e65597c965323ecdd41f81d3e2b14f501c5b662203659093c85f09053d0163efc498b43fc1f1f103dc82793117765b09d7e360611e5f22683fd1f7e91bb234eabf27050f5130241386988520e769da9ee2ccb4a5cc5991d565217e6cc3496ea0152602d887c9da048fc5a52498b6a418afe81fe3182df8c61f10b4621fe790f17b536f17))
(k 7 11 0x68da4b00309b91e6fdbcb10074f0f1b91ec3e207bf0d9501fa95df03f52b620be6ec2f0da549c3d40fd0da0697a7a93df83d0d81d3c1eb181c7ee44c0f64c5c9fc968050f301e786da622223e54da960d0935cb68897b85c9489836cc2a5b42d7b911b4f772955355))
(k 0 0 0x0))))))
(br 111
(br 86
(br 82
(br 154
(k 7 10 0x7f30e7476076da18a6d886f4f269b8619da582fd3b6f15250526e14d8968621fe5cb13fdbabe3ec1dac4533fce98e18762903e760b4bcf0ec049d82c3e41f8587dfdbc0c272884f6e0a5d6d63f2be747c3f20804a99069f2decf1f3b0d)
(br 104
(k 6 10 0x9db4de3b310540fb8d83c42cf2076092853eb2cc6ade0aacd841bd783ee2a525a3789a152902ac20a949a8c2790b49)
(k 8 12 0x14bf43fd6028160ec20ac83972fd08a0a1e20c4ac6320dbecdb323e76045150f1050340e051f03fd607c1c0ac2229d97cd9842796081a7903ad88e0d1bb0449074f02f32117e95e1e26e151d26e268fb8d82806a78af370a8287880d4f07dc1484068ff9260383306dc7dbe40504d579b854143c424a7814bf4731140799371f2f92900faaf8b2b080d530fe821fec126c8a0bd6378de5a490ecca17cd6c1e627ab3db674343b45b300c2b076086315090353ce75f9b7d25f97e81b2b4b8fb82a7c8631500e929e248340d9587f9e504018b4fe6e0ac12927)))
(br 112
(k 6 9 0x1a086e04aea784de501bd81bf3b18de05b0c181b723e115047b11dcc3b31090ff01f2937c106d0f1144520d8305f2a20d14a68f84d250482537294f07)
(br 117
(k 7 11 0x3dbf3c81c543d608ba0f5074f0110d3083b047c611b6e6a40f52d87c767707d860aad8fb81ea5b17c87c76074dddc03d4bccb77e1fcddde3cd2c05ad8b902d6cbf57dc1bd6efcec0acde5fb723eda2d87c0de3ee2ab61f3b0d7d)
(br 102
(k 7 10 0x74828352a0768a2bb10870ac082b06158fb97bb08c141958fef2159e4bdc418fb814150ff096f2701ea03792782a18afe82825c14ed145b0a4760af24195e9856006b6f2820ec52f2451582b580d7311dca7e01f21d97b8897dbcc407f8e98c0a9706f79035b1509bf)
(k 7 11 0xac3587a160a1b81a7602858f83d06c2ad60b7e8a01c7c2737892c1afa25c36820a0de8262150910615271f52c050b64e1eade2139dc34271f77907c1bdf8286e3f410f61ea2a0380ead698285a2818188f8481e8a8484e0b4064f061ec0c623e57721e8be40540d6d2e3d03462fa1201fe0927971e84e1d87f81c0ab68a0b77d27832bbf6d)))))
(br 76
(br 82
(k 8 13 0xfe0a4e0faa65ee194c4b30b3b0dea607e9ee1b879bea5bff382285a992c0b02cc4ec079988377d4b7f1ffd31943e4f066f21da2828fe02dbd4df61c510fe0a015340d63af16e9a831f47fd447c1241b675e07febc1ff517b0960daf7d1b092c29d10cecfe4e821b80b1e01d94fa0b61c2acbf30eca6e0a660f90e1ff9dd26e0b5e1261c06c1fa43b01dff9cdd3cbb0f8a5af1b10c924e13bfa09484a0da5d06af2d12c5203e66e526a0b49a9)
(k 8 11 0xa990a63e6c120e928660e84845331cec732254f23d040304a6e034b05ee539d33ca435f6540d4d82999090349430b7c4403530ec111f30223e79e64780deecc208889f3c149b83b92439d8611ff439042c1515440ebe87d8f014cc4abe9ec47a09a6664e061ecfa3a3eede0cc3a1d97efe520a41067a6410cd1e3afaa94b0cc3fe870147406cec9c3593c7a0a2833d31482547be8836e088f9b5887050483afa1a76e368f413b0d79))
(br 186
(br 46
(br 82
(k 8 13 0x457b11a0730cc3af09310c48a17a6578fada229386f7d798701401c0c8e314ff0c3bf2aa5d3e566ca12275b44bc32a87e6b8fc2c12defa2a1fdbe4e228343f2cd165f0c7b3e8fa7baf368f6f202a3c8f45afe8db2e4ede22baa086d6f13ada32a748d97c32a88623675b5bcc40243e51ade975230cea30ecc1d143710c0f9a19bbfa5986015746f328e328cb8623575d407990d29)
(k 7 12 0x8d0d4c8016fcaa521fa18ca4e7457b029051b2fcaab65f874aaf7d24206a340a81932152ba7d976d310904b7d1503687d97b8da537e269b6953c36cbd492814dfa78be23683bd89d165423c2ffad90836965420c780c20c7869149c3307fc27410f52e0f115037b79))
(br 26
(br 82
(k 8 13 0x37a4c337c683e8d8844f8613b787c84f9155481a539e2a4539e27cc68faa90f96fb0c63fe0d817a44e3d80a4e13e1df80a8f7515ef61482cc82a23ce8cc150d550161998e989f0e28a080a0f8151c330d2954b7db7b8161f8335d37295487e0185861998683c38054511c340682748bf44e01d2c418bf5f44edf7e0692dd43ea5aa8aad867994c4240d67b040d25be9f88703d9a283fe8354854cb8a9046c32b7883864ef20370c0d3729431064eb7a6420d2852f6a9971b0bcc413f526a0c7c1587f98c20b281ffd220dbcb8e945af1276d)
(k 7 12 0x2fc146cb7d23c80d1f703b33ce1141c7387ade6c6e905bf217b00fbbcc7868417923efd143cb7806050c60af65b006b72f7e424e1156cea11444debfa9711e1b4a11e0a414504e5fa6fb115ec86fc7b28cc87e8f60824e1fe25d3c1c3d44786d284d4f1cbcef7332a0f72b322d98c2503463be12b0cad28b61b25c972721bf6d))
(br 82
(k 7 14 0x4ede061070cc4cf0d0541525189528d0149902a9ff8662199b436bef9c4c9fa882a0a86897e912e2b86624e548271520818666193988821af29f228b7c51b30620bd34386ddf59a093a282a19f4a829f203c4aa2afa07c8151bad90cdb9f5296132c35d03a286e30d3e43eafe2189e26f9e96066ba37994707f36630d049961aea7c81f5dcf0d29)
(k 8 12 0x1480d8f7a79ca554a58aa16cf7d26dbf29234521065c970f5452721264310903f49436dfa6515447b138970fd034068fb9bc5bc9c3d41ce9f3be612108fcf410da502282e191eb61fa11e828a4f7ef22d85fae909fe1a20a29387a8c65bf48db2e069d2daf60a879872081a4b01d14560c1520a689fe7d01cfa52dab77e083cef2290c5b420c69e47d290d0829f2208833e37e55094f2297d4ba503ae74f9995))))
(br 196
(k 8 11 0x4a5202cc89c749ed540fdd9cee97b182f63688fd20b7e1241c9ca4842381f6621229053329fe149b42794cc8294f4b07052da154be52df6547d05b3e87ea540f527bf6f791d20a7b00b760142a52f62367447095bc0599290fd23c8f6f27550121f61329fe5a520962a120e0078329094be52df6545da54fa964a9ec3ec780c9dbde4792a832bcbd820c5a3de48d05276f1e53a1f904311f8aa5be892139b48f8f35f706ede1b81d2c5b060287f861f81f3edab372ac056fb37500c7c20a7f84ef2c11776e0a8ddfe5161b05472917db)
(br 206
(br 46
(k 8 11 0x752381202b58687b0d0349de41f265ed5214a341a02cc87e91e4e07e80b760488fd2f642aa23c976d13e64be43cd289c6d3185b7d2500da55b79830c454878a5a64be57dc0692c1c0d79752648d084da121fe12e080f99083695e51e543e81a319bb11f4619cdf53d52c588fe4c36d7d002b698d49f5bc0f93dc9ea4e7b17ddf4354c3ad4952aa0d06d47a96f8d166752d1d4991f0d1da6a1bc68ea73b3472917)
(k 7 11 0x20cea470a49c1a0b7d2420b61eade4e0d01e2f64793bebc83e4cbd80d8f2700599290fd005290fd016ec297b215515256791e4069395b591e0064f72da27cc97c97e1f52c1b4a0064f721f43c52d325f218a1c790b0acf20ac35f5ae0d7dc034974af206952960eea2e5661204c7b84b82794795))
(k 7 11 0x46ca85c37ac4b1651722938173b49dbcb3617909c054948a9e2293ca83e93b7bc87d8006f34a832a172541f8a8bbea58c3074083e7e3aa28b4750229981472f71d49945155328f661f9cc3f1bcddd7242d248f205473529))))))
(br 161
(br 86
(k 7 13 0x926e03e4afada03b0f107450454331a68fd422df5b4acc43505de52426c99e42fba047e9615b7be83f4b228392d68fa070fa622c4c41e6c6d03c64d2e07b7257152962f279e063ae176345be9625898962960e4a9e1f4ad791b07cf24515838f20ad9c1c070074d97569fbe92818ad15856426206f53258bcd86256264b9e40c1d988408b8788c6b469cbab46507034505)
(br 76
(k 7 10 0x92298980e21c94dc86661e5244303a2893a925ad09425a922c4c1b90c4c131b92be813931150c1d3c1598831ad19a1c828a0a11457e984c4ba1a0bc8d845870cc458f23c952f30d958983803abe1c82f20a0a20e79872503)
(br 81
(k 7 11 0x13c11031f0451509d88fa97262e44c0189c982780dbc5c63018984b9285c062727b73a056b4469262e269e2542656253c851970c40f3a49ed8b81bf83785c4cac54928431545ad0b3174502e0bcb92d484bca95c63038b928ae3641c5d145495528634ba690c8d5317134f0f71a468977d039f8b8ad0500a260e8a0a831114179033b)
(k 7 10 0x2e266a5602e2a629e8b08b63990baa414250955446988264a7600cd41d959883f4b07e741f7f0df0e1bc5c54ec95f40300c85e40f89826317f07f6c0184cac318d07909b7f0a041131453b053d))))
(br 101
(br 186
(k 8 12 0x5c11791e4c5160ee36f20ac104b8b8114179030f23a4f311b00d643f23baa40da18b8361bd0cc75c18bd862431a0dc4c1358c4317994719fc2962186948872acc6fc210a58cf62e8a0aba034fc2ac4c1d0d3f0f10213d30664fc0557514210b8681b7713aff04c3e23f0f14716a2ca38a859130a8f88754b9fa92e2a5902e1a1f13e81ff7b791b3f0303409a642e0a05dbcd3df0d6f707c791d33d3c992652e421302ac62e0aba7d1652e07fc6cb205d3023ae82088367fe5913033109)
(br 171
(br 76
(k 6 10 0x5a990b2120616d480900cfdbc119d0061aa6dea0acb437bc85c0c2888cc8221ba6034536f798727566113f81279531304c060dc3fcf2920342ef24c85c14137d2d29)
(br 86
(k 6 12 0x5a2a1593c3418848181ea028929e2e078cca8808426fcf41eb260149084df9e8261ea036b6055fd5f84f0ff4900c3c40312605362786948b806c1006121ff328e0067e07f8140d6331091f)
(k 8 12 0xaaf88936f79234f21f637ac4ca0496227c8f987e343ec4c2d0f866378fe051ca42fd6652425504cab262e44c7c2a84d7c5501665665205e644c85c144e340984c9899170c6e6263fb73a12ba656108422a1210bc87b07ecc819a3df909484c01a642fa6292957e171304c1895853322e3e00a7b7e1bdec522e421e867a60fc68265605452c60517557fb03ec3e81bc8070e12406122a3c898da170f986430e61e73a334729db7f)))
(k 8 11 0x500c45116d415740291e6429451f901a7e1f82c89c9a580a8a275cc1d3f0d0f101f948680a275fe0677713590e8b20a1e28e1d4362a01af636b20612338a4aa1112c52ea04cac3a89848bf75792643f75db9d0dcf20924cea7e0fdd4a5fc1702444018145dd40f141806ea560eb0664e41d03481372b17c0db345048060e9b8967583cc01ac8773d4c34fc0bdc34fcfa0b835e4170de644f10d0529772d)))
(br 86
(k 8 13 0x4a050c492562c926b412c984a1a03c44c14078869262d8392817790a41c1fe935a016ac1a068b779039ba4958098d89d6c035e4fa498341d6c9407f8b80f1293d050b2860380389afbdb9b8072cbba0c341703fc07987f37d70ff5f713052b2d2f0795b4902f2fd3d269689212924f40a121643d7b090b212fa07cb652250701ea365b1ebc818a8110d01fe8e031b11c543fa3b98c35303ecec0fb7f3105c4e0a48e218b0844990e79787fa48992f1580c03e6f9e52110cf29372b0d0540b928a4bd241d3c592c494128f9651c2b2dc1)
(k 7 11 0x940d0184ae61d843d2a90998a7849b789d7347130e6523989869781fb78440c275bc1f6fe05dec11633b31150122a1309e26290ff0541529790122a084a73c15797f2a42f2909e2fd305ea44f178986e521fe164cc36f2ee921651d06129e5dc2689826fe0a5f40a54bc86b87f829644f6c8705fa3ee0d03fc5ca47d13772f04194be8144d79db152d))))))))))
(br 137
(k 0 0 0x0)
(br 161
(br 165
(br 131
(k 7 11 0x433a8b8a6b11322867309f890ceb810fc49d753acfe27c9f8962ca86da3acfe862612a3e21db2a1a282bc313c13d72fc918c30f9b107e2d61f0c2729503754b11162263f30fe623f30b3d33b4500602e1bfa5ba8d6b11860fb0aec44cc435b0c8c2a4f53fa58fcc2bc985795150bc4130f50545815f)
(k 8 12 0x58cd932220fc56336fa620fa2834888239bd9311dd153c0167403d7ac760a8a07eb4660f999c2661054b110960ef4d14141fa580a1545ad0966981f7928a0a258a99af8a66c9887f0f88a5817811d84c0be88aa2a7ba8fa589f42358af958ea9b17d62569e3f3350954f05d2a6367689989e3e93d0c279c85726b43388ddc088ff93ce47d1a48a228625808a5b8bc87f3155845a409af826228b920a03ba9b3ec9f4875fab3503))
(br 130
(br 177
(k 7 11 0x3391ec9f43e105dc67330699f89c4447f45d46c82b231f110573a3b344d92b237d3510a8e15218be7d331f7457436bf836f5b29181b06eb47ada3d88fd91b1a43d359d3b2470b520a916436d1f11012d7d5c764541ff6496af263fa197a5ea181f8b19cf4ae85d9235f085938f216b406f664c23432b410f)
(br 182
(k 6 10 0x5f930440f9d9230f0beee3317d427756ae83f2308846be1e4a11856172e83ea4fba23e8be762f9f5fc0f208febd1957a1ebe7d234315a820f59c3f7d231f9)
(k 8 13 0x7c6e1348df408cd5f4cc2185e46be1e0bcdc7a3f21f4d43f207cfafe2f4560f0ba7c9da187d6d1f4548707dd4d15d37256f116ce4586eb43f2388e205d3f63710fd0d5347f443516c85430b7168517af9043e1e1f9130e35a339982d9eb883d3ead99b44d417c7d775b3368ae82dc5b699c0a291d9852dab863d93a9787d7c3c951c25086be469b9ab4443ad0b64641205b2235f0f49)))
(br 109
(br 171
(k 8 13 0x99233ea7805119b97cb17d2b02eee34c2f91a6c690e4b321358c09c6ce60cac2f317cfdd40c579583c1b95b89f42456c3d4179b8a3d8c140fb14ce41ce88fada3ea6d8826653461cdc945c8941ebea07ed9762709bb8c25c87989a7e07a8143c673e929c9667d17036f01baf4f00ac65b0f0eefa2fc685102af8781805f44dc0991afc69a337323445b08d8d3c3b2c48d34dc3aa68e646be2c43ccc2fa4a8e3f305607cccd88ec617d1f4b103cc8c4c46e99d87e1b43c54bf60ef5ec4eb23651131)
(br 183
(k 8 12 0x22e98e2bb0623fe420a428c408c6e0cc71ea2152c7e63483c48b63470acca63029e06d5efe20a221e10475c6e0c0a9c61441959c87141e882236a2c6208af7f1872bdd40ff8b81b1ff38e9b182818371bdf40c5e8d1c44718dbc6bb79b828ca3a8f886505d711455d19c11028983117044318143dc803271b262031733c188a3f30440d8d9408876da622f872228a06d4472159a41d93ba8b81b08783b8d2362e0d87818fcc1c5442eb60ba6c572708b28275f0727757116145ad)
(br 163
(k 7 10 0xab9b01b9f45cfc0c0f0fb3702960239e1b84e5111713f45d103c079d9dc3d499ce78d16d1b83f5103710033f6f00c9e8eab7d250ed625889458b887af80302b390a38814e44c6100d4403676500f5fbd32396271678634505d73b110eeaf034d92603257d31)
(k 8 12 0x633f03d117c63ab26c4608ad80311613f2518c0a0144c2e1f20b14fd0f96f04c7623b60635727089db08da05014510377116634d571a306563088b29887e668988ce014ac4c3cc0b89e0be8b6988fcc0be892b28260b83f4116d255b810f05f11442c63680c3f441c67d4270b83dfc6ec5e60b561b411610f1c4045c5174c030fd13f1328e05f441707e9b40a150f4b8103c10a081ebe0a0b8140599016bc3e405c2ac21e2bd3dc0f09f4d7cd311053b3175))))
(br 102
(br 119
(k 8 11 0x8b0d89381390e42f348be967b82349166e0630aba1798cd456846945aa454a58b8ae6f308d2a21a472c62eca09da4721c8baa6ac170acae1c8bc99d2270b87a83d2fd4595e271c8bb19d8281ed5e0956ea17d66113d04e1ea632cc5c140f51fc22d9599e85ccd0c598b87a5993dc5d447607a8d27a27021d953b22e54476135f076613ff15217ab0942e0be8aa51c7ceccd914594e631113523)
(br 149
(k 7 11 0x228462fa208c5c1718e980447687a3a6061f96301d9bc3e41dd2cb8762286f2c13d04e1ea1fd5c43fe2e558750bfe2f2e6392759bc79650ea6f08bc9da1818263f20a25de4229d85e223914ed0c3a97897a9af04c76de7560a0116f9d04ede113b2a54a96f213844c212e1775b3086b3bf113b45d15d)
(br 169
(k 7 11 0x284cc3f2329a33af60fcb46a40191866d117c0be8bd8d12dced4d582205f45ecd1a9651f3510ac3f21ed488e2749c3fa76fd7c3c919a69469a9ab05130c95f589621f2723abf8a9393fa595668aae340174d16be0bd487cce85f9d00ce4d20189c2efecade119522607c4fcc9bd6b97a54c6ce995bc0360a381727c8283f2055f0f466aea94b3b)
(k 7 12 0x9579d1006a2731a63897b9e4d22eb4e34c423b2417eb89af5da6ba8a760a24cac2a09434a1895d46b426607b4ba22853ec178cb9299d49262182a6a661f92f114de1cb088d34916fc69995107e4db1be5b6726d9a694b1378bcc392fd0fe691ccf9badaefeac4c69df8132bbd00da40f5453b055f))))
(br 186
(br 74
(br 152
(k 7 10 0x4358e98b10f50f10c4313005d93101ea171f1430f4f01ea0a0313c712c74eb40f5054300a1ea218155c3d7c2ee8859b5ba9745d35a1828d90f2e80c032ea197982ceaefdd50231075d90f1840cba869ee0c2065dd13f41)
(br 177
(k 7 13 0x116390d82e179a2cac63570f344b12b1b4ae1e2c634d215db43d3cd9698dac236b282888061bc15e4436900ba869f25eeae5885d4f9438f01b784c3d7cad086661363c0a06f210e238fb352b7d00300d85d4155a019ac478891eae2180caf640fb750f41)
(k 7 10 0x3c9e1f907e56c3558ca817b31a5042b19814dc0f589a57eac431b86a16d8c43b7458287a9664107e9f26e2ede1b87ef20c286221e69082564f1f403d3dd042b7d17d11e42b0f0dd621041fa25e61f91705ab00af2028f3a21ea06b2a561f7440af2ee0434f761413e832e8b6886d10537176f03)))
(br 81
(br 171
(k 6 9 0x13cc6598dcbe261f6c566370f2be3c888f2fa0610c44be26de0071a25373e8130f5f470ae1e13a57b21b674471f6fa0ad3da66b952570fd91131)
(k 8 13 0x8c0988a2f2e0a1a44c02afa2c08690bcc81e4737e0a220aef37e38caafa2d68059713c0b5a02e5fa820ba7879113182f2e0a1bde4970458d0457cb82e983cb88293eb50c0c6112a172fc2f3a565712b4a688da9e3182df8da4557113117c1e95db495030987aad07a95d14450c110de4a1300b7e57455f810f01b905e41e07d586e7fa20dc974108bca1818052188a28fa2585e4f475f3442a6e4a07805795f13c47698f221b1eb828884f257d315d))
(br 154
(k 5 7 0x8666f22b310b7a2af254ac1bd6f44af0579030e42e0d5bc972a6125)
(k 8 11 0x610bee336f55ba826454304c2502cc96212ae87905036f1b4698fe5d439349e50c1407a19753cc43107c50c69ba8d35d31408131c819c2d73d4305451108a7210d2c8aae2648a72128f4453957bf0623fa4b006ea0f4150c03c9450068a69995100c034b4c83d4301a2ca805af03f25e12a7bb89e0599135f00cc5dc745ec2ce1c5c14198fc9260a262a4d44f68ae80abd8b8f672062f802a1aa45d3e44dbc05098573d9a9a41f93f9904f68b2ae92a38057509ed1255d0be263f21f85733bd434b37))))
(br 193
(br 74
(k 7 13 0x364be0a1e1f90d2dd0507a182ed913c0a2b3713a1eabe15be9a83187987885029db169e6a1f94703b8bc2a78372f9f44f63352b0589aa34462ec60acd64c7f3488d0cdb06e941b1c87aaf82d5811af8176537ad05f11ece887831ec8dcac234198d3c3888d7c236c43ecdeb4d52417c3c14052780539ad4345)
(k 7 11 0x3f322e1cb87e6458108a221b88a3f35f08ca86e2e24b3d68116312745563f2b50c9b1182533cd88f6423d52d0c46822c413234b1102a1f622a899c15a197e0a26bf021e0269d13e6d7c227fe08e9f160893cffd8c1256f64028781ba7ed59274cada20a623ab131f9a7c085f9b364376f251f98c93749ad35))
(br 183
(k 7 13 0x15c3cc4061f99140f27f90a032a41e620a3acc48f653c5d00c3c0b9187c8065d970759bf64c43e05043f317b5a92033708a0f19cac3e53634c3e536c6228ce03cbf3bb7eca89dbc3e4178b7cdd6845c334c0cba1f98ac394500de6b65c231248aae3f31745e2df02be01e796f032c407a8a7b8dbd617bb08032b3c8061ede620dc5f5a92308a23e601ab40a72dd4511)
(k 7 12 0x34c0b2e18816b42f82e670f90de670f90de1f2bf623083797ba78af8de1f20170c47d6226230c178e1af8be67d94b04b23e108f6446043c1f9af87e01806f2be4a185044b3708896995fd10b1d14f007d6144174444d10193c0abe62ba00cb1119899f6449370924dcc9bec46fc95f00f3d9eb185241583c1437490dd624a036f1135))))))))
(br 149
(br 130
(br 131
(br 122
(k 7 11 0x3123c7abe0c4ecd2da10a62561d60442d498c7c993611b3bb2621a17c3e74218bf91e171e9da181ad7c3f45f2708e1204cd82e5db24f4c41717eedd76e745dd583e11eecf50c8f0b88776ea138d7762b0f85c433d317f05c5e60128e1fa30d8d920ba1989e9d80f57d1c24368522f2628aed7eac471164e1717eee74bb65316905)
(br 147
(k 7 10 0x1760bba976620afe1d43d5d9882bb81d722a75e2e0b9c4596d05d235e7a05fada5bb6c7f4f4af172f2311e179d12c2efe05d4c96ee4e9fcc40db5eb62a5263f943f6b0bc0a16d263c5c8e4c096d60a3fa1af84eb792ef4d6ea42b842150cfc7549bd0bf30a1f97b585987e868510fb1fd022960d913d23a1)
(k 7 12 0x10c4ebd902d92f30477f34886467a10cf5763e18cf43d134fc8c8f5a3942e7f26da621d64c08d44235393310754711978c923a10949011c2b5a6e04ad0e93bb262349164607e628e2fad508763688c98481750853176723430d)))
(br 121
(k 8 12 0x5483455ce8432f3b13055d09105204f48c0b6bf0a0a260f5c423850d023a52f3241a433248cf52424bb075056b64978378d0480a2f759d0bdbb07a5e8e8601795d415be9bbf8260ea8e435f17c96218dc4ca47e5e0141ac24eaf84bb83d54abc4b4d28c68ae3d2b144243bab88f270d09c3d1f87a9e2650fb318fe8653f848fc2fa5836f6441d56f94e903f4a25fa7a318b75291a5212f232d)
(k 7 11 0x489097d1c654c88ebe620a0be0a17c55241a4e8051ec575c09e1ceb298608b5a39884817868922a120e22f369f8688ec949ad0ac172f5b63fa48bb9787097e482fde497b58c491288a262590c691b50bf68ee1c92f09ad2d233d03bd582f0b899d82ae877028f4bc02ccc69261ba4dfcac2d978ac244bddcda0fe44522ece0565ed6338c16fd291799232daf)))
(br 109
(br 131
(br 177
(k 8 12 0xae409166dd303005179d0d0398ba9c0b648c6ca294d0c0987e9b41f505c536f7f05c8b139d195a40cdd05c656f7f431a436ec6991c2411c5846c7b20227623653996e19d1d65ad0cf437b9ad1c4eb4868ee0cf76cad20611e06c601c582e0306e8ec817099851dd467b282e477f43ed0562b425b2ee1a1e8742e6cb691902111583ab7075955eee064587403631b203811b18edc1359433f)
(k 7 11 0x6a6cd81aba75ab5907eba47bae881a4181806ea21c348f3a81e885bab003bb8f6b1771eea0b021f8461f86b798e60c2ee110d3f7104c596f31d4260dbb164f47e8e030900ade1f868ea8a3982b8db19fb881f8d826b2ca0ac6ebc733adbd5822571cedc1311bb59419ddc35851c0bbb47a9608c44344576aef440ff0289c78379d62e1c0adfc451631b3f0343))
(br 163
(k 6 10 0x3a7e1240aac143f228141276115648538848869b048768a0bba4d91422a78c380645115dc3f8bcc9b8de0e4441345df41771770d0377177450a21771993fd1)
(br 115
(k 6 10 0xc7443f21f80d11035a5ac0ab53238bb486b982a6b10bba2f13f1c507a205c54d705cca8f067a62122282fbad175)
(k 8 13 0xfc1fb8bfc82a1fe120342f76288031b093f086e243a20fc8398fd0c1a3117d1075af4f0627e2f10d81862093a97610a881e8b1c0818a29d88c3f206dc407f98c56142334a39060a87f9c4633460c5918c86d1834ff38876690ffd331093d0bbaf2bcdc06dbceedada41701bdd8bbf8ec47a22f143117041dc2e964518d783907f37398c6ec5edc1b7763fe4d178fd17505fab238d886471bcdad646b42899694715344fe35dad9407f8da387f4b1186fd755a99563590f5d95bdc9334abc49ee9a644150bc4d29a5dd787f8990ffd1d3310905))))
(br 102
(br 136
(k 6 9 0xb9440ea522e5a2a02814baa896d083ae95c45c2e65dd4753b1e6557fc950b8e73b39ca5ed14a529883175c8ea8da52951d1)
(br 121
(br 147
(k 7 10 0xd108a2f6b5b1ec2d9b856541b92eeab6262d86ce8b6024f430bd97c52ba186cc455f1fc46583296bbf1142744d2abe5e30bd9a24e1ea722f4d65e5c87a6bbf2935d0e5e85fbe865e9236a1217b58680923affa441aefd94bd841e90a5ba5af5123)
(k 7 12 0xa2463b3d02287ab1e881ea2ed2c8ba20aea1573a10cbc57453b050a2960d04e1ea0e4a43b7b13dfa2e8ae80ed2c920da50ab7506ce84b753b04fc30d230f5630770aba2d58d2e1799d45f9d92c2f0d6301eac606cbb79d580f58f94bc28288a4ba0c5e1a228e1bf5c8443b6f93869435c445244f628d286c285123493d09))
(br 111
(br 176
(k 7 11 0x408b694290065a4f720ebd6b9c30c604b92d1703f188487a886188482831093d034035303d48f4bd28127a634781003b95f9488311ee5ac34c25abfe05d2c5b82063bf5b5c81a9431df8c74a7a528927a14b6f7e0a39a646307de0d6e04711ed4b5e832d1751)
(k 8 13 0x1852a3a8de4e5fae54b2a172a55f08ca97222df948f21ad63da545d948b8376e740bfade61270f517471184143d4179db9edf813f39489b3a94d98b80d3087a8e2052d879833d06d06577e5485e641b7c89ca45dace4068b81a289e40c298a5d5822ec60c425827a288513d01b5ff472881df8620da508b7a06a891c4575188b82b4825bab197410c5d8c18849e836a5efd1575c45288e2ea209efc2e8af22949c431710e062f994c57fc0c53c437db1db8ba8823dd5ac1547aedf92e6904f6eea2e8a0ac13b))
(br 101
(k 7 11 0x31302772048f25ac102df8062d608261705db9d02d5b992a45ce40bb19827a245440489d28077e3d8ab2951548b82b481e8485e5a1a0bcb42d14c2434c129bf0063dbf4c89f4aa20c6814f51608b918050308a094f3d1a45d8f304065d972fc3ca185e121a30c24c4f6941b9d462218c5bf414a591604630d4f173b)
(k 7 11 0x5460b7ea7948bb1801806dfa52a9170512e6211e4e6203b926e11d94c416042040d8c3586902064e98897bd3580d1c14246c69868158202882e8ebfe0b0209790300a12c14f0c217470c74aa2068c4430766212bfec1024c617514f233d)))))
(br 95
(br 186
(k 8 14 0x1e5f433a8861e697457407868a6df9c81eaeda620237e620ac3d0c56c283d4ff14a3d316571092fcee4f1a27e8e0fd1c4574348f0d24e1751c86220f51c3d435f0a2f63493a988675b37710e03d43c7a63a22181b710901ea3d7147e8c7bb040912e4e8fd1793941ea0b7e17e4c0f3a977742fa4dada55d141ef9d5c25f451c3f45d17c244523a181fba37e218de54fcc2fc3e540c4377e1ea200b7e1e49844be7b07e5dda4e407a8e8636057903)
(br 200
(k 7 13 0x3c5e2ae264da9f210c062d11d706e0a8a7206d314f0f3c85a8507af6570b43dd1bf6d0b4bb3210c44991a42f30fbf81033917e992ddd610813903114061ed10376f45dd271a469770077e01bb83d0900cb48c3da2c0c310884b49c80f5ddc532121b96ee8685f81aef1e0eed68b33a223c341cdfb68860f6737e06bb98818780fb5f2f195)
(br 214
(k 7 12 0x355e1381fd3d516923c0608eae4e168ee06a23fa6d24c5fc09dd451423efc52c0b49dd44343c26c4934add2a8843ed46a6cbf2a5e20692a7e64bc29b406a88513f306d281a45278f00aa333a209c4bb08fe968a623575bc03fb26055308dfa8a28fcc3b83d614b905b5a02e8dfb885b1e1a0b79c2d0d99dd)
(br 207
(k 7 12 0x305132358684d69c86b3c86a56bc086360a9e17d697881f84d693228a28965314c443574370353c48fb50d8fcb7741143d45d99710b52e18d68bb33061326e5a4c8fd746c3cae9bac71fa22b55cf208d5cda2fa288a52168ea5f4501b793807de3e46d5ce203344363452c625e71e16ada88ad6d0de62072a34831ad47df8230e54c4411888f9886314f17704ea5d1b90d0f)
(k 7 12 0x15e47e88178b88481302c60fc8da1247e89e86b45024fcc6184988a3320a689a2621e81bba2f111c0d83d109ad023af8490d1405219f99024984a4849a2b895b0a4ab682388c9f463cc43c288780f43ecc4394eb5847957f090791ef3a217e5cfa514a9788ae1e5d3a21ea3d17e8a2da653fe3c447a8834c29e209f442715b9dd2d)))))
(br 81
(br 200
(br 147
(k 8 12 0x813f6b0860d7703cd672dd610c923aed0803430f17884e01ca97e1b6b20b4226d6be6cb4cd3ab34cfcdd1107a17dd178a188a0fb08a3f5b0184d592b1305f0252d66e018ac4b8acf24595274fe2fa2028f44be88f40a2fba2f111c3bb644d0c0475d021fe832ede4205fc2b9da50ac9c4c0c3cc411ce4f2c22f75c1200f5c3d47430d1a3b224685ac064e344494ca5c551c21f58861a29d71723)
(br 131
(k 8 13 0x9b1eb35603416066c2300d3fab24cd813050267a8e035f0918c23e8c080ffc92b81fe31e18b8aef45e219eb869e119165f05c91bdc59c3093d13c8f630da9e2b23d362c2ee940ff278f0c69a2fa3b209f24220ff345b2d7830a61a2713a07ce1a98da1311d76307abfe5f9a4a53d04ddeee040cc425815c44ef645289dd9882edd1d86a7c87e60ba033f611186801dde198eb81302f861b36018630304cf43d6b98d022f8662a61883d03098882e50846227a1a1dc0cbf3028e0bc43f035f05e386d9314543)
(br 163
(k 6 9 0x952045c790fc5cec0c21a79788054513c3684092643f9712e745c3fa5836ec9b531e51c3f5587711370f72a171ece43f276145d1)
(br 159
(k 7 12 0x2fa262490189e03095971245db7470c1561b440702c6018346218b1a2c239192e170d73fbba2f13143099136b17880d7c0318d2e63a20a0183987ceb9888a03248be8e15fa864a85f440be8b1eb98e188a08abe22e8afd80dd73f8501868a847ec3ae9211a3c0869490bb488aa19a417036ec3b45d131d33d)
(k 7 10 0x2f145170462e2f16302e5e20a069ae6247029172f1453d0973105069bc87f98cbb22cb8288a171dc2ef22f11e48e467a86047431705ceed6f219dbcc6b1ba286d970c60c5c914b86306f27a0467a1f134cfd0cd13708ed311f6de6830f6673d5ffd76931638103)))))
(br 186
(br 163
(k 6 9 0x344869653052be8e7e61a2e268c69489ea61fa38688e6fa983fb30fda21b1a8a1e4d1374f705fa8b189b2fa27e03d6fc3c9b74445af971503)
(br 131
(k 6 12 0xab23afb9805cfc0c170d230fcc5f87a8f514159f81afa186ba1959ae06730f43dd70f58c0f51eace18265f01fe4f92dee18d3da20634f3d4791fa37e27ab893452b4f105c172b13d931)
(k 7 12 0x7e6170f4ac2f11ea2897310289fe8e1828e882f5e9ee0a25c5c561c57d14d7698bdc8e11793d4301f1455f05c8c696b0c9057907a9ec66f020601ba30a23817d102fa38662344fc0f515036322c2380c8c31e198a180631d103d4816b1f984c06be0a2280dd12fc28d33f0300184c3e70d7d1c06b64defa66b8536ba183e408eb98d2fa29fe130a2130f95fc3313d09)))
(br 147
(k 8 12 0x974707fa145c5e202475d0c8dbcc0ffc93d0914379048c64c87fa7f8626488d0edc4325cc44c17744304686192bf6d70ff3105158785d8289d3d5e8aaf83fa3f68fec95f35c6fb5cf51c8d0c5b047ae566e0481245c92145706816ba1063a6c90466e31d70966e08eff2e620b91a7f80ba59b8994b85d1c4a85e952c0f0ba9988f217238f104d0d6b2741f64ba3988966e288a25fd1723b90e57613a5674271c5332a8e515fd1)
(k 7 11 0x4097888e463450227849034c45cdba386c6238c9d14934436e8e1989e956471871e24f103516d13187c90cc48142932359a44eac6f73123af828484602756eac4c16066c01ea260abe120261f25f0508e27aafd87fe484b08c988f64930467a9e0a786238f08c5f4604c44b0bc57c61c091d926223430f))))
(br 186
(br 152
(k 7 10 0xdad75a0311e8d5d1d6b7740adc402b597614268420c4f11fb8aec381ea85a108613c6fdd414379a78aec780f5713685c057505d860b82a198e88311724c86ae3480aea49ab979862478f8a840a10e14194c5c7443a87a82cfd8a1092182b02e9994d1d9314f7bf2fcaea13f0f)
(k 7 11 0xb420b8785da107b785d150fca3916050fc8e1f91db4693c8ea37176fd10fc3c0c1e40c61819bdcfe4317053c31705c155adba215c9d172f304cda146fc0d3dcad2c8acfc3cc43281705dd15ae235c2d08da188620a9fe1b42b030b98b2e884843a10a71ba2ba158562e10c8c35a7e9495a594710c173165bf0f0d))
(br 131
(k 7 11 0x86478b10c8f5bd591c141d5ac1402af8490d1408e3f45240fac390c4711d953ad610c3d4179570e0ad6be2cc7d4fec91fca4054709ea0b3aea23f641ea22c5ebf23f6b0a4ce2e465a08e142b147440ae22b724436502fda8e2491c5863134c60a2632a748e23d18f31)
(k 8 13 0xdad6b06d4f15b190a6345d69160a2e034622e3fa8fa1bcd869f6119d53423c9171d5ac14b4068488d0348e948317b591a2699c1a462e5b5bba08505451c46b850d09274bb0a817828eb0a2a3fa5bd0ea115d534120a1c58cac3d4079918232b377d2dc05bb0bc15c18be157e47ed65b420fa118bb182f5ada490536b6ea746b2345da42434391f41eade3588c347f0fa5646da298a4d69d6e9763a8c535fcc1269824d5fd23172dd1))))))))
(br 143
(k 7 13 0x46120b9b936376f228562d1d856420a6c45b83c49b4d29164951c7cd43722807e2ed646ce5a0483fb7459b8c6691d23c146ac1246352f0ac460beada4dc841648ea45e08f36460aaa267a06d0fc5c8cb59c4f0a446ce478fccd7812cdb98963897414471a8fc79361fdec0a1f29017050f948635f0bf71052921029bf0b8299a5817230d62317292d37d1)
(br 173
(br 159
(br 176
(br 197
(br 130
(k 7 10 0x2b87e098d8e8df59c983e7eda3950616c5d3236a24c8ee880f5f90ff3c5987cf0b7c19c347f7adfb53845f0f9df84a9a19ef4fc21b386b7d942fac99edf035be1f2626fb3cdf0f93fc33d)
(k 7 12 0x78263a86ad8b90b87aee57cf04c443cc3a86822275e34c3c481631644d488d82cc8d12d4227ba61d4343f130f2641a016bc1e3d131d1320a2641744b50ff0cf4877c0f026227a1d43d5a7e0266e313d1f4d6bd6f8fb9e149f70cfc7405d3cbf0b82d78372906827e1df9244cf486ac9917dbe5f113124ce130a5bf3d2cd44847ccdf03dcf43670d65))
(br 157
(k 7 10 0x427a0f474259eaaa688fd70af898c6a0863fbd65ad037a62abb8ab267a5e0f77c3519366292977cf4840f5a3bf922182fa27e2344ffcc652aa2180f1164f28293f06d0cf4e10f9d9986c90885f10f9e982e1bd2e1a587cb2a88c36304f7c68dc8526a186acdfc33d2153)
(br 177
(k 6 10 0xaa07ebc142137d54f43d3e8df650d07e232a59eaaa68b5bd19cc35f034fecd912f0d3dd944c87c9f896a113243e51bbea20ab262a90da83e51b3a1ffaf47d10e18deec3df53)
(br 162
(k 7 10 0x28741f9eaa83d0f59d942a9eefc88051eaa9325527e8f855671ff86bb25af0b297821bd07e1490b7aaaecc14dc85cc2ca2b47b6a0f959821b58ddf510a43f0d486d41f2b3103a22e4a450a7da8b9cf1ec7ce048636741ea86e411ea7eef9e1ff958f8c30f9f87aa121ab53)
(k 7 12 0x1eda8a1050b69fa1e0e9ee4ef81fa0559a34a544350fc5107eaf82255933d022be286d493c9df142be22847ade69fa520a5e17e3457909480a3db500e9ee5f14f980e3fcf119d09ee113ece8bf2bd079b0ca43d01c3f7d4cbd10aacbd550ce4f7650260e2bca484bc7d9dcf0aa32a044cbc7d9d0071f3815e8c31f36cce8fc408a7b822671f365510f94b)))))
(br 136
(k 5 7 0xfa37d4423bd8217b9d0d8d10d4c4317c863a10c34ae511f0bc0da12129)
(br 126
(k 8 13 0x28982b05c154c3445069320d1860a26c60787a63133f0340db9d101a110af8696c609984ad1ecf434fc0ce3e7869605f0dbc1a864c8c22e05d4c4e1c70c143745946c631f8ae1f3514c82713b72f71a0fa7ede1fe184e07aa7fae5cd4c1edf8f6ee99650d07adf430540ac61bc9609efcef3a223ba9c9898e8c20147e4e514503f156301e38b19fa18df015bd4e4c4c33a589f2472d676341a8fcacbd1f674050f37307ee2dea61a3e03a05e74152c4c134507)
(br 86
(br 131
(k 6 8 0x7d4dbcc201c55264a055940db6a4c2ae69207c0eda2590cbe0b838289d0b83c9898f61ecf421b445c6d943f14dbc389fba8713f771f0d)
(k 8 11 0xde248be62e607184370a8c5bd941ed1574213d05c142041dc365055cd2c370a9851414acdcc3745ac22d990c1a0280a8a0fac73a1a2f4dc45b315a7e1a36e60144c8a0e0b306ceb185e7a37984143d4b31941f337d9af81e816ccbca6537e4342124548e14f4434136cd24474e94c4c5ca98689224e1893662fa38521ed4e74346dcc29895bc6229a38814f91480adce79cc4f96f530d1f0bf3d930a8de31050f6a633ed41753290d2135))
(br 76
(k 7 12 0x1e9320a15a0529992591439b886e1b1d1cca43414cc83874c6d9517274409c98338f84d4c14d9e7e3e29b994869a82609825249b86249430d4e21aca362284c1c1ea482f3d2509aad08559324807d7d1c3f41d931301947cd9d2d1d3a3d8743f1f530d0f)
(k 8 13 0x1245f0f89802898f8263b5e0384e844c847296d950544923948be885c8f8985cb88144c1a42054941a418544d54211f57e0f5085351fb913af0a4de4b154c48a17252d61ba20daaa4a2a868b95f80fd05553d130f084152506811dcdf4bc02aa8a8984208414053513af031176d0347902a381a6242083955b4b8f4543a4ba202b2a550a434840a9e86303978289d0811550daaa01c565494172a869264981db405d564c310705130fdb9d))))))
(br 163
(br 136
(k 3 5 0xbe1f57c744207)
(br 126
(k 6 10 0x52283429be9882605034c6fa08952574b37ab009834fa7eb23a1343b560a2648a227dd11f012ead3414661db501d07676c4a61afa258c905451107)
(br 86
(k 7 11 0x2140a4fa1054994d028be9e6a0687899549b8140bc0a7e88ab6b078e803fd953cd4289b817654fd121008d59b80d32aadc4ff44344fc9404745c4c43c310a4341fa38c41f9486b88623786be8870d134c414d47c0950a5ed113556c90516a1a9f4208f5b3b119d4cd12794869a8275b444c4534b0751f290d0f07)
(k 8 12 0x131f0210535af02917053ee88294a80a260e04c149e434200a22420287d5413c843e5535af1f40d2103a6e03a7ca80d7d0f8144b3755d10076d5504d3c0d1b44c7c3c279087c05550550f8293cd6bc4f015bc520d07c17055512c1afba2094bc75330cf443a9082895214fa1154260341d3c038981a03b6aa8f87edce82a8281a098347c1306aa9e9a8056f0683e028d8661d376b06e8b93a2279661986838260bd1c1a2f829a26e66ab420fc1fa8838a629670d0f77))))
(br 165
(br 131
(k 7 10 0x14d621a0560a2e06c5d3c531f0cd2cb10ea0a2e06c5cac385a6c475055a45d3c2b3a85b32a8902ab70a9b48f869481ea0280aedee54db47c58e19885fbab1fa58883e2c44cc4963f35f)
(k 8 13 0x188330f5a1230a48a28414665eb84a43462d206645c3dd1788d90d230a61a1114b4d6812c44cf745e20133199a143d53e84478fe8ba836119b27d052f014cc158da853c7e60730a9a2b09a722b23d4bf617edcd3744a42f162bf229053774c9ceca68cc1563e9a7256ce708e6526ce8810de94d08ce39ec870d8add99b267b9949ca78159c9a202e1f3a2e627d082fdd03e4e4ae76c40ffd865eecf39297d0d35))
(k 7 11 0x374dc691d017296905ebe46aa08cc46896e7aa1690cc28989e9190a785533278553727e8ba8144764c95a211ea4238264753b2be07a6d255567278781e2f6c826e6210ac3688d6db2aace1786cc287b4423ec8db98153321039f08d147bd5b0f7648d557cad05e72c60c4b73ff2fd87f829690e76e721e86272e2398c48c0f4bf5a6abb7a163214f35))))
(br 176
(br 147
(br 95
(k 8 12 0x130262147babdac6e84cae1e0a220995402aa87a0513470261e6616c3d441ac4c3cbd7c11de45e1e61e94855cfbb0e1c8e7e15faf6a5a83d3b89efbc98be85e571384c18b9be840ac47e1f666af1f1152261e998bc5a96cf5461c33179474c178995439bc895f4991cc2f71ecae9f6b3ab3d132c679af294737011134d1f55ed3344573dd7150f43f3e84d4c5e30a64189e87da8e486b570923f130f50fc627a1e1ac3426553e81b9ed580d1f365133a22d9eaac7b87ac600f5751ebd96c345e86e3e66506e23beb6267daf4709)
(br 130
(br 131
(k 8 11 0x364d935afc81b2dec9f8f435938aede636df9227a0a05ec887cd48bc1370e855d2c851e8b6289e8283d6b2f135f0ef0a488cd5c0fe8283fa7119ec9e81ea69ca0bb22e1e82e19ad9484199ad887e541964f765b46d8f47f4db2b829bf3d6d1b2960d77194522e5ece45814313d22c6b051ece805e50f44ad11b05ff48d49eaca38d1e50f44ad11b2c83ee91a1510f4239eac8c9490b2d67a4a18cfc1ea7e87b060ff6ba12f09)
(k 8 12 0x35e143e8fb7b56b60fdacfa562452c1243fd2eb62607f414bd5b21c936486d712ece136b4b25e89fa521fed6037c3ae045ac8ebf623cb82225a451eb4e12451d642724f4214295b5eab8c9073a97f284183fc3f4bdac17afcbe82fa205ea4ce1062ecf6a0b26a8e12c3ad886c900fd3b87fe4b5979e998ce8d1582b2da146ed1a910a5b3f0ff45f4259f86652ce2e05d9c435f070e9948fd6c566e41965ac08b586e2fd17752faf))
(br 165
(k 8 12 0x15b742f56eadaf420885362d90120bba16d442743921b814852f17a2b89ac9170905dd0ea5e07a84d081217d1150bddb2f0fc2fdbd1701fba8b82fd17bd67b50882b0fb02fd1767bd370c37a11028ad8bf4eac3587de4af9ae6f421be8998b92b22c5eee5702a662f17026d600d440f51305116ee3ba14f62f2b2455d9c44670c3bf4b5101ea0a2fdb61ea5e26be2882f1329522a3420987a836edb38a40ac09ad855c06d47440a2f20452611517090f)
(br 102
(k 7 10 0xac2b649e82d899b97c6125ca4bfa0c2125f0ff91c9a101404b18130b420257ff44542145655de8a229435f0277a6f421be899831d285d44027a756b60b74a26be5e25e9429bf0a45c1425cbc4c2f521785ec20bf4c8e1a5c8982f9ad9eefd724bd2a88475ff1794a7b511709af)
(k 8 12 0xbd4817d700c7b175102e268e1201417a9d7014138684a38a86214422620a022a26206a384878265103fc7aee138c93d1589d286b5f1b9924737bb8447d93584df89256848dc5cbc116b8133d5956817a91f42eae15de463170510d0a5e2a098915101ea0a2fcd4bc4d7c3c02ece7d2bdd2c684296e85b13a1c915c5e15c0ff17dd01fe5f420a17817a51482a682e15cbf742fa18505f44545101ea0a2601ea5e26be670f2773)))))
(br 159
(br 197
(br 131
(k 7 12 0x5703e45c171f310c4c05f3c22861a0fc313d0d0fdbe188865f65086d263df3d131d05136818959c385a4f47e77144db723482aea2e1a164627a37c3db91115fbeea7e263e04cda22573b092be22ba5834e1034fc4b12834556c15c545f3d2504e3a2f2cdbeda1a09b7a7a0dad89a7e8361eac85725150220d3d31c310c922f928be3f0f50c4c5e98817cf430d6555)
(br 95
(k 7 12 0x579095e7e26744311bd7e982615249dc57adb7e933a26883c4af5b133a2eb020ae37cadd578210f5d1c363133a2098af322a1321fe36af1323631d1210501f3fd10da99d18f71540d8a81fcf3f0d69ad1b44a06863111306c133749d30260a434293289b4f0c086e086a421573d988aa0c5ec3417c6d6d5226d21084ebc210fc621a1363c33d)
(br 101
(k 7 10 0x4c99c05318983425c5cfa0a05c140c3d3e82f9393c85c0c3c4ec188fc0a0ab18627734844f74c993a9a831898c62e2a1e98cfe047c0f52ea218cf44e943189dc87a2052e7607f1f2b6053d9481df876291721)
(k 7 12 0x1e90828935a04c87f9a979084c87f908d83e37c766243a261813371f01b063718cbc840d302436a0bf3026e09837859413344c406b28ef870c6cf53c06fc887f90aa8284ca197d56b406b2815c3e46f0cece4132c63e0bba03d42e760357fc840555d11222634844341305e5cc3bf2b9d8ae3e0347f42606852d26709a9fec62e31a4cd3436d022c608b7d0c135f91553d15))))
(br 131
(br 177
(k 8 13 0x61809ef889f8c33bd905c85dc43e70cfc435a18c34f73b1b43d0d1b48b7713116503f11670987e20e2f7244bd9550229fa08d783d13c33b9104c7f08aa8170f9369b2c38d3b9d15c1b17074f4038ec7c4e507a85c7f491f8767ae26f844769fb1f20fb844110d13ddfc03023721a046e4319ed287a8b08bb898bd61a7b8b87cb283d1faf510277adf04c443384c7c3cc3b01a13111faf04cdf3bc353)
(k 8 11 0x1641c511d5b45136ac86cfc592f83a2f618d6ca0e08b24a67e2602a2f9792aa833a889da9088987c9f800d943e54408b28172b8a9287e1503d717c233a0e960447caa04407ae53431c41d0f8beac06ea0547e0a8fd3f47c3f4e811e92cd84bd55ac343675c44aa07450a6c59448b1f97aaba88b11742a256a2cbd5409978ee4801eb8885e5b2ad854c2d8a94c42d0a887e2d826173f54fd2fc90749))
(br 119
(k 8 12 0xaf06063c327313b0631ee9988f892310c4141c5a8996a960d2d41de18f896a071de998ce842070f6d410e4843a633886d413074b143ae5f9043420875cf7843456e495ea11ee98293505e6427bae925e0c93d0f1370bf213db515e3d37030c93d374b010cf5bd46f843e2a10d0f4578ba841786f07a67a4207490ec3f13fcc9576a1421f35605f46940221f307ae3860f4cf5945f8d87c6321af3151142618f88681f1698d47a4207490776a1a82608af5bea3a75e05d1e2133bc33153)
(br 113
(k 8 13 0x7a9fa0d05e93c5c237935a3d4905cfa55068170556988111301834072a8ec0f8283e7b2263a73a04c42074930cdf61e481f03afc9bdc6f9de1e998a9867912b403c2828aa7abf200d8c0a5f20380e557f04c57550f911044ea0eae22ac2889a81b50828f44a1e818211b05ebd423d85b50d105044f555ac34b5698d41bad0263a1aaa9ea49a20ee18d4170f81f1161a982e0b82e1fe26994d24c1f05e4c421fe508173b1b2647d8c35d083c88281f0767e32a18dc8d68bd91044ae761d0f808c998d346391553d31d7)
(k 8 11 0xfc440789f8181d99dd43e56a0fc43560f819ba584200d3f4fc341445e7a421d492f4130f6477c6707a3e2691110263e3b9d0223e09ef8dfc33b531b45f828d94a7b210bf23d111f51310c402989246c0c4154484179988f43f0fc26920998a987a0f43ed2c0d9ea495a3d5a8423dc34c98a88e8265bdc1c0f521050a2be03f5564c1d213d00e579082ab4108883c4f52c0d926b2353d12e111f312ef455e1ad492fc9)))))
(br 157
(br 171
(k 8 11 0x21d7370ff06e5eaf883d68575e1b9ae64b981cbc061be88a86e0a4ddbd405cf59d54d10dc37a1d319c14de8261f66f920e6601ab60e116b6abb26b9b2e60a62886906daceb62f0711154d919c2b132f735f0f00f50b9481ea17bd2f0632917d10be29470f022a63307a4aa20ffc3fc509ffc19423d632f0cc752f0a21fe75b915fae1bd587adea73830a6dea472875d8ca484288372905ef418ca4ddc3ae5e7201b7a5f4202e61b314a99440882e52e6e12f0f074f)
(k 7 12 0x511999c2503a7803a8ebeb602f522b6a06d1c221eb383d1546d1d7cbeb40bc2829d72874d8d5a5081ccc21c5163b718e84638317909ea7a1803744853da613c1c3b5a344840bb3a85a2aa01f6c66e0def6844fd107337513c553a87f924a09e3a5513d9764c40cc172f672900c440985e2e294f19c961311c9070f))
(br 131
(k 8 11 0x7db5446d670408d8f88fca45c0b8287c0f81ea172bb72f06d1105c3162be5894972771165130b117b87db244c29b684c3adac061f6d1beca2686226227fc15cfd71989d0f8e19fd92be1875c1dc0cbe2a23309ef9e2899c3e75e059222962890f723a8b8511b6fd72459445eee298bb38a6651a4ea9fa3e520fc56a9c090dcbc22d9020ad6116eece16cbf057751030ab2de053f49c36ed8db2236dca98d230bb8365bb9511f110d)
(k 7 11 0x198508694833b5188511f0b86b4a78067af429e1a2783f1d71f8cf7a660cf5c443309e67a25296ea648544d4f037a8c63e2a3029ec91b031438299e881866438a14c9489a7811148a8bdb3088e6a1294f0d35)))))
(br 152
(br 159
(br 131
(br 165
(k 7 11 0x32409b2a74446f8992a1f6a630ccaa215c3ec3e72a960065359edce8d64b29801dd8fdaecddc097863ef9e35d99c9483e0885c3e574d15c3eda1acbf2ca5b2870c140b95d3f45f5b02e570f9c39307eea0603d6fc18ba8b8da1b57153b)
(k 8 12 0x33f435f00a260fb07d5840ba18fd3a1a623d95c2765454510982af8c24eaf93b99c21c5d4fc3f13b26055f731dc773d9e8261ea10d26c2ae623a02a05735f0a415470bf3ae60a73c689c9ddc4fdd4028983eac237d1c08bb9f8eb3a1a623e325661bc22868e014271f15750b58ae11c142a1f2e6be5087c4508157e42ae6508da3fcb4ecc1f2e27eea0f6542e07a85c141edf85c3a1427b869532878bd8930987a916051727054ea111f12227df10e3c40142b861f2be1f00a150f96557313b))
(br 113
(k 7 12 0x42073907b0d219d184d1039483db90f6fc68aeab41f3ddb9d01a32b087a050394eb8110d14a39cb587a0116531d723ae82e0a03d40397e455c6c0f52b81ea0a43421c82397ead9ee540c58c0a3dd701ea3d31d316c0a8f7e06207c3bf4b9d45f44ec1883b1a038743e22260f63f35dfa64743d02b4c7c342cc74e4f6028f432889c83d1b0ebddf87503828b86207573bdd)
(br 119
(k 6 10 0x6998817db02e0eee6e0266eee9da1047618e92a171d586866dd33100a3d73174c6bc1080f521d3098280990da8c43684ec28c697c1c50cdcea5f2917c97313b2f1)
(k 8 13 0x15a098283ee807051864c2fa880a1cd69483d5f1337a10340a1f06eee4e0446dc31b77cc4ec0d80a62d60fdd809889b8ae627a33c446f868ecc433d32710d09889b9fee829751b80abe5e21b8130147a766208626226fba238fc6118676f6076e21ea4e621c4a40a0cae2ee0f52737d1c91d07a131d0f8b60516c0a4204c52ba3e0144cdf3d87c0a1a3ad62f8a4bc43d1cc1462045be0aba761e83af60e6be15702426e5224d7c1137135b0130ff4b90837bf1d05c9af))))
(br 169
(k 8 13 0x10e0e3441f2407726b469b48bc53c2c727745e234cfc41c82a2e0307c5a6d14fcf2969074305e2420880fbc94b284a41dd405ce4ee0a0111d472c423a61a0391c07d3290223e66f10d56278394e4e889e13f4484649993c1e8425828ae661f13257b11c4a200a1e271470d09888ae963bba1a242525e2ba3b84211af6421a1d4bc4c4f3a5788e4c9ddec3b868140d02a3d78eb58589982e57150706b1f8890651b10ae9846bd86b99050d09a3858ce962d61a13871ddd2d)
(br 165
(k 8 12 0x3aee8bbae2a1baba6e96b5c3942349784cd8eeb44772457072261ea1e03aba2a36c155b054069faea01a7e626881b56036b0fdd40a476d6ca86221e3e05e2d10774267a616414660bc414bf25d4324bc2b425a0ee4c14ba8a81328c9803d76dd65454bc3e2b803392b8a6fcb12b938ae77510721ea260a1ebe03e27334f84a50c699883887aca82975348b8ae88150f5166293b5da105c2993018963ea22dd4035c83d40a87aed9de542aca5d45e7400e054c8664af88622d200d6c01ad8ae54018222b2a1ea2cf4c86bf2545562ae173b0f4f)
(k 8 11 0x364c45e1e17887343694f065dd1beb1139d31074ead61cc0e8298878284a477130fd2f0c230b29cce4ee0ad6be5a0e5ac3115f7f740da2a63a6c9036af0e98a39d84e878bc4c4311d108a1b501fb23474c44c4ed3c21c5c317121c16bc07eea520988d7b5843828e843828e8262a23ba0ecc4d100dd1753f21949a24315d9e13406b23e268b89f8069cb74fd3a3b31110f1f5d))))
(br 159
(br 165
(k 8 12 0x130f93905f7403d42f861f27615405171f17f124550ec951f5571ace62e2a255542d83d454877e12454862e9f25e00cca0dfb4a3e23b9247ee3861f21255c039500d9436df8ca2e554f97f5102bba179bfc031f5054dfe088fa9c82fba61b8502779e1d806b601b28060505cae2b861f200d7e47e1564c069205caa5f2293392a4d1547722ae4a9544455ff5c089f87eee0a84f74102ca2ece4a87dbf97e1953e5522e573b530550c45f0c14172d8aa17c39301eb2a552a45c54c30ec4abaa7bd297c5111039d)
(k 8 13 0x112ab59cc359cefcaa2aaf8978036b1f926e6a20ec15556b04c1555739d00a154267ab20ed7e4923e2028e43ea9d1db98aa2a1f20f92a3a3b01555fd1d7c498f89cc7e01a47e5179f9cc74730c2e27e3e1f92436db42efe1f9da7c8fe731fd242f0a9feb80517afc85415731fce93a02bfa3aaba8d7238fa88efe04c2f520b82ce9a23f0fa8476f7f08ede0d9d65051a5549e86551571d047177f0473d130545e74044e40cda06b89f8f85700f36d11477f0da15a99d552557e39b0c5c172557e0f8bd2a7c826550bd48392887caf9266d573b31))
(br 165
(k 7 11 0x547dc3ea723b27a8cae13853e44f1fab875c77337f0ab3a0573b334e8a8c3c9030f917e433151445755930ce95288f881bfaf83f53324339f89943e47cc194fd4cc907e23fd70f91f3390b1130f900ddc7d42d978650d77034267219abee8b16d89956745503d45d5795498774aed8185d57c37f11)
(k 7 10 0x3fec81faaba81d05365cc055531110a265050bc860304c14742b86b5f90f43e5dc15557c81188bee6554903e5f470bee5211054a102a1f2bf68ebe4a2787f441b338ca3b239482557edbceca17f5f430bf0b95f3cecce2a87f630e7447c443b0ec3efe13c0ab7ec9d89e1f7f475f315d)))))))))))
(br 111
(br 154
(br 176
(br 82
(br 130
(k 6 11 0x2d0052424a8892e2156082f372f398d2e1bc1892378f933c307fe6a09068e21a8053524012d5b0349239ddd4a3f8284b875b2daf)
(br 109
(k 7 11 0x60adc134ac2d84c105a580fe1641018f90f326c0141c3579883480a08695b0fc7fe2b1fdcd855e160614e6c021a881691cca481187d618e7a99f80a0902771bdcd641cfa04ac4f81b48861fd9a8318ff97f06b6af81730b0d)
(br 179
(br 74
(k 7 12 0xa6d23ee0d36f1e29c5d2834f5a7604e629cf13aeb537f01a49cf07a82682db57cdfe4c310685a0d0c41b877e3f8179e1e22098218a0e181ab61073d627f0f36906ffaba7163579e10c62a61f23f879a4a88612b1873c3706e19d8921fc2c3cc2040d0441c31029d539fc2c3cedc20868b41f5496177)
(k 8 14 0x1b6fc560fb83eb4b2e7380b1ff03d5357cc34ce8a4495f11f79305ac3bf0fe9fe0c5057cc831f7692bd254457958172e761460c52c187fc0ff40a5c1bcf5eee1440d3b069eb810c4a46d930af310f917ce9d44313bbf7cf0d2534e95e521f201834ec0b37e8c30641d7a8d2802db57ce4c05a981f205879af9a8bf84d4187989a83b70cce7836100d05e731a0ebddc3c416a080b4921f2a7e777af36805e78181ffb757bb9c841030ee1e6c357988b60c01e63ee622d24e78d2490c493860f30b43ff49af0f900c4f49a7512fd))
(k 7 11 0x40a082c0c1ffa042cd40dc0d04b40b0055b879e0988319fd9a8690218d066a160625c61639f016c66a926083741032d2714e161b8a7610b9f1886a4d84841dfad99ea7610b0d0626a18a7c2401958062b4b9e8034fd7bb858d84f9853c31af0907ff4a1ffe786a538183e33ec2af0b0f13b))))
(br 162
(br 147
(k 6 9 0x14b69b1ef360a71ef364e13682e63a07e8874d9993aa86b3989e04b903d49e4c272d87381044fd4d441f12061ce611eb75e1d3f7701)
(br 159
(k 7 12 0x13ea67e1b4fc3b314f07e6ad31503f6521a6366d3ff3b286041ff9da9cd81a88a7cfd021fb2a867b0b887203d55a63716f71ff0e21ea138e47dcb3bf0e2f34a289e5dc6c5f9c8e203272b295b4ec2c3b0d617020ecaf31d31ff87728a99fa040c33c7dd4abe6528a372d7536d01)
(k 8 12 0x6653431a8522ad454c0418d44a6860c6a23e6a205122b393c83b93bcc781c8fba957cca6da028207c25d36ad3e7c5e9f8ad69b19e4561f26c9cc551d9ce073ca6861cc9c1e6d50633f110ef648331b9ad80f13bbc87fc1cb18eef2362fce418c44fc637318f649cacfec2f47eb7b22f57e47e2215d384a79364d3732bb381352fd725c8adbe403cdcdd61f240a74779e102a24a69a75f319e6b9d75912796f704aa235bc8d87256ee3ac5ee4a1c9d6cfb9890ee7251692941b777953010b)))
(br 182
(k 7 12 0x199d87e83aeef202409d74d608bf0789d89f56818f859c8161d16c1ea013861e34a6186e9bcfbf2bcb6ee761b47dc090179e2fd0455e0fc270c3e43c6e404819b6fc0481895dc7c3f6a2128130a5786602dbabe7f5aaee0b4dc5ea184b029f0b1442db88b6ee115e8b79f126a28816b6d509b955)
(br 92
(k 7 11 0x48216b9cb96c9c34c7892b605f306623ea20087c630789e80480869733fb1d93cb85a495b390fec7607895a4ea34a56906b6188f844906567f6e6148d20953010249709cacc4ec0b00183af311f39bf0a2a616d44043a0880c5b8bf6a40953311fb9)
(br 212
(k 8 12 0xf23c8f2666203f44e3b9ccf928aa014904d2707db9804198049d54b400a480b03090062d270b400a4b480612a29f60240292036301d4983aa2029206a4ee613a4c272da892e8f77012d790b61fa47a2c00968e938008ddc8e60127002921b16836008e9be181f20c05dc1f3d13c02376e0d476ee008246b72168246a4ec2a20f84b8dd483a01270fe18123507c49202c2d505fa7a0f55b39251f7)
(k 6 8 0xeaa5ab7207edeceef2248b5aa0b416e6478039793075dc05e49c6900c7c030d524074dc3e4b5cc24ad81d0749c946c8f17c0dec8f07b6e4a03770151))))))
(br 188
(br 182
(br 82
(k 7 11 0x2c5a01834240485e878d7a1858bb3676208409cc34249f031035e86163e0155d9d1dcdaa8430867661bf98ae83f3ff07edee1f9ff8189bcf43086819bb10b0679c858fdbfc3f33cdb3f90b9d0555b3f907fe1641cf3b0d010a93301a729e025e82486811fe7c770fe618fb679c8dbb1a9010b0bf17e83c56ce5125093d4febddb1507)
(br 110
(k 6 8 0xaadaec250183d45b3880a063ee726d83b710ea8803db36e741d23c55fc15018165d8f3b95a502c4d8789d872a90103fe6654858381a051d77)
(br 86
(k 7 11 0x30c266dcc9b073090d02fd89b96d10d3e06163e0942cba034c4245d9b3b03eeda25015090312e5b1f76d2f901f58f31d81a2236bfdf83d41341e23eda2d818fbc4809720ac2c0c1b41e32e9f2a225fc0fc0c042d84002061216008024a2d9b5b07)
(k 8 13 0x580706dece81b12aa046742577178855a5025364d8267f5dc2f1b99f302531bffd2806b880c24036335495dc018fa936079d178dcde81db95283b3a52bf89b85369d97c8d502afcd5e7772a4d51d20882177312a236c077f1dd283a01c0c1a3feee1b73a6dbf80e9b3ba507405818347fddef40b456941501ed9aaee03ce81607158aa4a0fd84bf85d9b00c9715093b2f901eab93ba7882b6a98995))))
(br 149
(k 8 12 0x218d67f1ba03861bc042db40adb4e42e5d2d0da3a016862e3f9a4a2da029200216ed8902cac041d5adb6a880b48020de1dcb9f80ae820cb77701277fed03f93f122cbba73f4086d83ab01691703174fcc4d968ba76174ec6c690b624744d9a4318d9fae8f825d5a7e72d215a24d31e1584f1247ae4ab3928b4b68d2770ffd86cf459d944311cc6252690c4bb031b6dcfc7c1f9a47dc0da3e6c524b9fb7a8763f34c0830e7b68d2395b832717010d)
(br 127
(br 161
(br 82
(k 7 10 0x961012c20ad845d0274c6c04b0878989d95ea320d5e6239b08f8860ffa5473619f070d35a3b9a41ccf0edbdd5a1fc76127fe1a6b41d9dc24ffc7ff4cad4b81bad1ff5783ff0901da60ce41fe5cec54273ac4198b78963ec3f9881e7c5f717e5c35637a78b49d6a71a4fe41f6f3f8701)
(k 7 11 0x1a4d31898456e99730e021a048e3120030eb6d2da08676071dc2a021af2034241ff2b3c80e0a82a7e0a8480ad86da501ff010d77279508347980b78831a45e72edf601c3f3e0934888d20047dbeee5b4ad69984d304a7cc41fb4d5a096fb03edf77219ed3a61ff84bb808687a055b88910fa653d6b494e1202b6004fd3e0e61e211a709611f739))
(k 6 9 0x7c66038ad18348b82e312905c761062eb6d30e0e43834694910e7eba29cc2e60354e367e3109af1240eca4c41f9cb9fae8953b1a506449d8b838078301c6f7973b091501))
(br 193
(k 7 13 0x248156ecd9680925005245ade18802922d170040b9f003e6766f0c24c401491864b9ace4099d6ecd96b68fcc1a67fe03ecbef66deec20c4fc3ff3b07f7ba9d1f84a3fc8789d93a369fd98e182f4e67e4fec0b1b674774f033612029acb40c4316d3f090fcb41ff9f81267cfba1da60484f73969a7810b010d)
(br 204
(k 5 9 0x35b75be8c30cf9241a1602e7c554901caa5a275ba0e5bcda76ba11ea7fe76122d0d9b)
(br 215
(k 6 9 0x6202121b42a0d014908721b542ada3494472a3ccddc9513e415cf893b0d0107069010d02a69014901de1b698924005bca10ac49d868481ac300e0115c92d9b)
(br 50
(k 7 12 0x170542431c102a49054153f33f043297f1f8de3f03a836d09c3315d094956d23ccc3b150707e0260c55ac3f0a41c31093b0d010047e1f8243f2d6b0430a80a4807050096e485d3117a6f090d3b9b049171505888883396f20cac047662496d030938c2d30f13b090762e0f8ac4a09e0c078e783e3b6f1ff17391bc6f7705eeda23a615010d0b)
(k 7 10 0x5a4903b043f025a657948661385db6a46d1d310249207e67e315d0c42492dee2a0200e2e9db69886d1d0aa480161b68142a5a13e0e3fe558b41255a7db20ee22ad743b010ee7ec2d2ad757ec5402b882a666d1d0d9b))))))))
(br 196
(br 182
(br 82
(br 130
(k 5 6 0x1510c2a0e0663fe1501370dc3357c3926199bb88bb5b150b)
(br 109
(k 7 14 0xbf373b80fa80e1abce417e1597c9fca683f63cc9fe6d0e24dc357f3807897cafe3cc3ee31af99c80de7f544736eaf770f90bf0b00ad983863bd79d86a0dd04058210c6ee600d3f483af6f2ec03832b0bdb)
(k 8 13 0x7387fc9e0bcd07122a13e5c05731763fe56162541f247ded8581f52939c5f27220e24543786e51d3e70a857e9f3bb8ee721f241837d31798179c199b926163fe3b9c8da41c48aed80861838521537010e52a1dccebc2cec3c43528a8cdb205cc771746a9f0d75c3e41aa7e9c2bc227cba04ec2c391ceee1f20debc37f85e78430b1bb78ba6b81c3e70cec124836f6d4d06b8ab79da4cee16368fcc41834ffdb011b)))
(br 110
(k 7 12 0x16518e801ad858384b87d8a88fbf529dc6c3a0e6fc95a50e5ceee1e202058741c8fb8830fd1cdf92b4a1c88236028ebb80802950390a9a8582a02b60e1f20e52a0df4c376b00c25dc04394a9dc390b07db0cc2ddf80ce423cbfefc5b1f70fd16c438f09a16060581c738789b99bb81d5101e2072b4a761fb)
(k 8 14 0x44aec851c43a5f223c742f90f1631c496946a9297e6a80c6fcf12ee4481da503b123ee0d875dd443f4154bfc3d42b128588666e128a80adb54a45d9b76c555f52f903c4415b89bf09471208e233d35b6abb8da0a874be48f02901db6d6303f75e560a82a1d0125a5950972d9297c9ceee1f703ea0225c743e5f20296c0e4b8e87e26fc07c94be418c7c0c07c2c0c6e4aee448fb8122d0b61b8f86e520f874be40496fc3e44b8090b77030de2ee1b4be43789bf253b089bf6d0be512061d87cee2d87e241b8e854be58216e2437770b25db39)))
(br 142
(k 6 10 0x2885d048e81fa3e0a83d187b510b77ea501ec4862081ca8a204d187e8410a8d85201c38ba07150f11701)
(br 82
(br 170
(k 6 9 0x2a09c0dbc041f6183f5f3e00abd8662578041cc0c6f3e317106e021f004c24f0e067ce1b138096eaf1f6f77)
(br 179
(k 8 12 0x4e5a490150f10162a4e0dc9437df3816be60672de7607980f3416f104879f1049ea3f9054821e6620549415439040c15438270341316f699d016071b8373b6f2517e4661070c3937ed06a73209b86b62398d48386d2620dd44c2921ce970b1ce161e21f3b0ef060fdd977da5db9c071ff79076161f39db0569fac3768391f561102821536c8b15bffc1b49381d384f924af31690b7b57e4b1124071ab5cccdcd71512f5e1275c890715031f50e66a4980cfc1bd7988af03430fc3f90799886e41d70bf93f3f9015db3f90f33ffed6f29)
(k 6 10 0x351baa87c16f69a4761b0fa081063e073fb034310e0703310a7037314e060ec21a662de0d40c2fb9fc8bee861f10067f3a6627f61626a62198d5ce51107c297390d42b612703a73b0b)))
(br 92
(k 7 11 0x690127076418f8584b93af98970f9883e4ade02720082769510768c4d65203b72b4a2b5243d568823e620ef0434b79243b310b12e5f70c60c761f5f301f8909cacc40d70c7c95bc04e41d85a8c078cb8ac255b0195bf)
(br 202
(k 8 12 0x3f6438a554079cea9c872901350025ee00bc9d8821c8724a7901ed0e44ed22543e44f460073a821ce08065f348582bed1ab2a0fd139aa5f87e9aa4e77798f0e7639516d2e4e1481eaf2690fd0d5958934886377977331132a12a66af0f123c164b92f2a664ef206020743f40ebc938030195a38f3039c04cdede40cc04a41d790fd08b47bc858693c998376a8e928d56312886d5798f01270025a0766e160125391f7)
(k 8 11 0x6e023aeef21a5ec3701bba88514112441a881858694105524493325c364a105440c25cdcbef25a024e0df0469248b5042b06a4e07a9c928585635526f31e0dde4cc950551595294ee3a4e0e83d4ee724a0205a6f8200351277941072c609c4193b0a8861e73986e6a0339250b1e42889da41d9bbc99822cbe4ec2f25a11e4ef2061443f40d8e835931e4dc07164e00c7c3f600c7fcec154ba2c731d273925011f7a7))))))
(br 184
(br 182
(br 86
(k 6 9 0x2dcc0d4349f1a81858f86d350d40bf2b67e6a9f030b0703407cefb61a4a15a161f22fd112b63ee05bb8181a35058be489226e40f9bf1f6d01)
(k 8 14 0x31894d5bb18c1ff2be79500612255101c23cd69c05e406aa806caed81aab4e356e46f0fd354060d950f9003260d4013f0389f075fb0b036a8bd953c86bb8f98d5b903ee6183606f21f21fa0f21f37e1e56c1ea01d2b78ca80d40f1ef3760fd1536215002b6072bb635654035124c070379771f52543f6166eef22c40415019b41e576c2976c5ff2a0ab56e5567417cb9ddc0d4adc86d511b654bf4aa356e41fa0b60e516adcb681fa1a82ee4353d415402ba076b09f07036a8036216356e4036aca952150387c3f4054043f72da6a1f312162026a072f1))
(br 162
(br 179
(k 8 13 0x4e390352f7392507fe7e26f09076a20de3fb616c7dcece43797b8d76b1fa7a93c486f2752bca7c8376acd4d6376e4726e939fa7c83b8ee4ed7121b6e47727dd0f303f4395f1033dd7727eb186abb11be1c2ad057e4ffcbdc3f1f887fa60d5cc03cc9cd47662bf235c0e2a699f9cdaf3c438ffc43d5a7ab48ec73439a86ade038b4122547403ad8a92b587c9483b251cda487039f873149a82c2fbbadcc527587fe87297703cd45a476bf2759ae763f6f0d282348f3ba07984b987e79072164169d381a7)
(k 7 12 0x31063511b0f9a834a88fb561c048551de99aa7c8358703b31308480f9cb7d81f39254483f6f23c8c64e0fdb3cbf0f9392b35d33fb038c0b986d3ff0e6e302760816ff731d9c9292a6e9380e17ac6833fb34e05cc813b392b35a70b))
(br 142
(k 5 7 0x3502a0f460eef2820fc268c413530c79150701)
(br 92
(k 8 12 0x5216da5443f40596d1e02c66019b97dd23c3fb972db49384bcda6b54970c4ec13cb806b706188f808620c53d6744b9280e9c2ce40034e63ba5100b030521f2a7313b95a50313b09cb7124e85b0f92930c0103a76951053858193a2094989dca85a00c625220cad2e188fcda6b545b4b817bb7989d87c29da40c5a05eede7663060200676de18ce83e07c0c024a69a70b39bf17439011a802161740f0e8f2cc2e7c2766dcc0e58809680e4980a48821f0d29d9b730382701e7874e29dd3482b27d9cc6a9ea959d0131b9)
(br 52
(k 8 12 0x67361980948a99d224a555ab723bbc800a4a1a4c208081a889b0592e332c63c04c441058181a85b98289a9480a484eb9cd8b12f700e7404b49c26c026a4e3904e399b3fb26c00879b54d4a427004e4271c9fd835c13b413ee9dc726a025210574250b0b44980929acea7a8550b0a4632706a4eaa09534e66c3cc78163c9a99926b125012f76f0017919988164980a484e00a8802125a05ae6289acd92606c2da69c9ad880816cd4e6c42daa4a1443d28bc80825510b03a7)
(k 7 13 0x6ac39a806251885806094ffd0e6a5d00607998a1cd4439a87c948065d04bae129ff84b0e6a5ee022a8660a930b46652023f6cd49d720fd554f59d087aeb10ffca4066c24f7401caaa4251d7701a31365a072164a0e4c5a44903e3b01004766a62004d4b66ec4248b4ddbb0b6766c161e63c4a0326d5a7))))))
(br 168
(br 179
(br 212
(k 7 10 0x1be49cd844a89c72562501a722e01872278301b72138b8f8060d77693f10da562527472df60ef023be4ce81bba2e003413f814f8018bbb8fcf25e4479b45c1bc0c182e6fb1f00c810d77696f073205bcd4368fba95a60c0d018f9bb260b64c2d129b8411703017416906f76ff3f6f0d7729)
(k 7 10 0x1cd3e41f987d87e62249c722e9f27e20725a410fb1123ee3f33740d0f9c8ba7cb7801bb803778f30b44a3eede6e8fe4771f517069481a05cb409e745cc405d05ac347e67e21689447d786f2a3a07ddb44a4996d483c85f24b4543911ef21f61e63c06499dc3e27179d416fcf07e67e9d0772d18a7c5c1c9dc138ba0b5868fccfc41a53d47dc186830e3ff0d77292f7))
(k 6 10 0x188a4690f25ae62481a8634b7c351f399894a08e60e8770d1fbb6a83e05cb557061c73368e6073f301c5e22f461250c51852aa926a1bf7c6ba6a75cc5b0706b3377552d9b))
(k 2 3 0xdc6a1fb))))))
(br 130
(br 182
(br 104
(k 8 13 0xf48406109237100591c287add2a88396bc534e3129117f807908895b3311db0845b4b857b63ea0110f74afa8b60fdb219d1dd2ca897330f52e420d8432e3ea047a41212e42220369721a58d1f30127a950265c7d4bfc144b46c093d0265c8c3306622e20e54d335b4b8fbc4dc81e73c48338b1e80f8b32c67123ef720262c7a04c2c8bb8bddb041f38835d2c525373c0406ff0fb80a6e7c69bc481379e24dc432cdbc7f2a6ee0b522af372317)
(k 8 13 0x1182c1ea211826a481a7fca1e022474a16e207a87f00f22224b2a1fd7d4a1188908a81203dc4660257c2b0488ddc891231a25740f48dc4421dc7664254437174710a848ee3bd293fcdecc03eafe0e6e3885424a45c142ec28522e1d07aee44dc807a6b04a45dc40de34228917c2685824448ee4997704611a7f948b812859e8462f4aa23ba24a60ff8741d9d0dd4e9d07ee4a091f52ff01b73122209ae216ff763e0a92a23dd46eee66108e20a809285805409adc4075dee4a24a118dbbb7f2109d5))
(br 176
(br 162
(k 6 10 0x2941715a34612d27056079693888b9488890b27111f0c3360b0e8d635cd8742bbe0d68e0b710ed981591110368e35cd83f11122ecc2c2a1951c023a4e124482b110b077b36b09d5)
(br 82
(k 6 8 0x5abc69051a4970cd4526a40418a88012918262d20a169962d1f12d8335149a9370b4920b0c45b490f126a4491acc46b24cd93e16e207a8e01491509)
(br 102
(k 6 10 0x34824c62482ce509851256c510059ed2b88630b0da88f87a11c249f72f5372099710e8484fb5169050167aaf02c0f1b511f0fd1aa0fd1d35614d509209a5a93de9)
(k 8 13 0xa2d50b1163d474f8492b2c459390a3da9490493da9067520e2125a25a5510443f47703cd21285b0a13ca0dc599284c59aa3484c2d29aa128487a9381f890cea41d3a5ce2273af87e8091116d7c29424b442d2a4d4a881f251691a02091242d094fb01f0b0492861092d24eb8cb0b249a5cc9c7dc3542c8b054f41b13a8849280fa903c24b4512f89c85004127b5293234e02d4406ee32e1fa0a075dc1fa012ef161b511f99))))
(br 161
(br 171
(k 6 11 0x329857dc47c5f994716222620e2223ea96acf85fa94907ec3fb354d33fb3b3542f71981eab9712789110d)
(br 193
(k 6 10 0x6e3e4bd4b54095686e1c4dc7e7e64d501eb8d684a38371f6acf92b2c14634041e80d4a48a73a465bd85d163ff5e0b8a808a71104a1ea129e8a94e2947a1f62962e9e343fb1171090d)
(br 204
(k 7 13 0x17a96a812c58231ede2172706a87e7c9596025533e427487e644454953631a6593e427487e64476e742f90a64274c8f63df481ec103a7eec842fb6fe32c44de170711f54cf908511f9903f6ea07e9abd2170101ebd207d8fedc42434ec6aca81e4e6f10ba640d63fe33250781f3e02090d77)
(br 215
(k 7 13 0x29f3f8150f156c6bd9b8408f5c434243f66a95a0f4ca3b2c3d1c41e3f3e03d7191138483d01d50d110fdd523882a2543c40dad2353ec6e2f61245ea4dc0ac6848389d868fd8d5256582a1c4a23ea9a56a90a6444ea8688bfe87b7f357b418decdc310684c687b0d32dfc3887e81a0258c1f0f214cbd9d8270d8911e7)
(k 7 12 0x497f000a7e45ecdcbea96af681a2f8f80d09054ddec47042288b80d8d4c69aa6aa651d960079d07fc1f2376511f086a5ab3e081d309916a86888c21dc9c1f1f70378da91735417270d8906ef6a90fd8a24487e80965024fec2b04d3bd889d899138486e2653fa6223ed57f0420bd4b57b45f13e126593e426ef6a98d0c63e354373b214ccfb2c7b0d111f3e7)))))
(br 179
(br 162
(k 7 11 0xbde1d4e0e85a0a1eee01e0a4ed58934f681ecbdcecbb3db4c883a0f06f4ed24ed51101f67607ad22a1239dec3a3e077ce0cd3ee743f426ce8b8f722349382c6803d455ee443dce8b88934bb938350f05c1a87b9deebc3a3ed553)
(k 8 13 0x65a99fd84cb1b8890f6101f3ed602af60ccdc9e9c0f9b94bff699607c940f2d65d382acb210665332220749411c44b7941d3103a089e928a849060449f6766225cdc626603e0ea1c167ece640c41fb379f1d07ade4b8b6779e0715255d0d4fe1a9fd7c0a875fc150903d4be797f82f13531a9205425320161ce68f03a4222c3a3e0ebdcc8ccde7c05c0a66235741509210148b8ff874143f329f64c81705c17307d520535310741e8a8482e39827171553a94969))
(br 173
(br 166
(k 5 9 0x7e7e9ca4dc2500aba421443a3e047717b910e3221fa51059911)
(k 8 12 0x1bc53da0345164d3848491f7124840999298d27c371447107c882968881a354beba4906a98926b0dcd65ee1bb547cfb5dc769382694b54a2b607c443f47dc2a449294d09768b853d50d89028969b81ba3928d6372d098d254cb1220a5b4e0152f52cb214c8a902c885a9f62a42d5f5214cd99aa16829aae80f0503c542da386ade4a0a75f5711f71081f225a122202ad63da0cea1f239bc694c36740360a1f9f1101bb88747c9437995d07403f4155b114725051990873a5107d1c8444c4241c675221207a5d71951fb0d3b))
(k 5 8 0x76cc9577561c18ae81dcc9480e83a53323e316937c1))))))
(br 166
(br 149
(br 74
(br 82
(br 162
(k 7 10 0xc46e0a5bfda3686c8c6f93d61c1b115bdcc5943c23a04e71a235cd4c24539dbb487650da76ab5314e35742aca54cd48109eb02ca106b66d81cf0ee5201f02ca0794a7af689ea40e7c687323989ac4f7079a947f27767c091902a53b86d3b288fb94a2aedd6ccf6d835301)
(br 127
(k 8 15 0x23298875d0c429b7831b729ab750a4fe28918526153811f0d7d60485322a7ac0b088a52ca15a627540d3800a7f79281eb11dbc52620a5bc23989fda0585fc293aa048c0940a9b980f8bad3847312e94eea817f07f5d4f7359d54cec810fc079fcc0b287e81cf13d4ca6113d4a42069cfe436c0e7b7f684198f584e9fc9b53dc8b029b8db06de27b8fc4f205817f2044f11f877579e156761f9489e23f43b79fc9f89020aa60fe3f8b7c303d69ee2ac62bf25317e5c2cf81292301)
(k 7 11 0x1bc527f28d055fc6f14800e7d3c68014f70053d4473fb11ca5fca511c02fecada20403d6292308c3511d7594e61b862e12301490df561b077031e204fe4c413d44f57fd650054cfe465298a73db4011d4026f64802360a0073db51c33ca40510647cf6d6f013745)))
(br 64
(k 7 12 0x11b0c078411f24ea1e1d9aded39b435c7805bb1b60c85631f07602bd97210d4021ade80130842522a30a3aea48a70c6b6daa206cc6da0798d070a0dc780a41a05a609019721031b43588816ca19445bf1b1e1b8180d829ccc369988850b0dc0888480f94994444198c854cd48711c451a1bcc854d74049765c1f6d22c0c8b29906d622f84d603818f010d)
(k 8 12 0x4665cf0c3810f1a80445b47c1508408a3b684721155d490d43523c05ac6d1cc621200f3ab5311351b4047c8700a340120594440d53d42fdb3dbfc46ad4d74340e6a21e28c080fa94a9c7dc290a6073c048c2ec86f440b98a2023eea60601d1f4782a288f1f06c076ad02371eba1a16e11c180c58144badc360a2ea04834b80c7bc8838b106368bb72040d731d90283015b510377)))
(br 82
(br 109
(k 8 14 0xa26d16e0b7600c18c365205841b73d4f02de004dc8e520df029d478d06d837b00322514eef88e52fe148240246621d94c310eca6da471ba7f84d6324cdb06f6439b46d470064c6e528a044b89b5767f6ffe9d2255e419069fea56d5dc88876fd134c71229c0a8ef972ad0a2e2c61fa8af9128c0c1bd86243ae8830dedeac62ea08ee5761bd69c30602368516313fee5c4b7bb004012321dc2a70702520608d1b3a2885dc0c6ced2871ad035af9128b181f89ffebe746d1746a01af9108402a306f60091401232e50641a7f97283a553290d)
(br 102
(k 7 11 0x4c90646dd868caf229a885351a502b061180d4f56522bc85383517b07147794b8651198c1d481062a9fe7f20eb0231bd0fd0043514409143a8280a7af689fe0043e5be4146943e4238c4073d7cc8c5c869ec2ec8183033f9119721a9fe2bd3fc06c1a880db9bba55329)
(br 81
(br 104
(k 5 6 0x12e0f3d602533f30461e2992e81616519497530149)
(k 8 11 0xf06b5b0c4140e0406c688c653109234533b5d25d229d08a0af229a88081aa99d81a358c51594248c48c0d1b43fcf2249321a46b62acdc620a02289b422834ec5100706da02b67498d2e0a9fe5227534a603424475d1953a4729c0c886300c630600ebc051581910623fe830630322f20219534a625d06bf211c08daa602534a4b86203811031a122987c42991d753dc45293b1746a18514619181031c881c081a3109034d53d4358c514a5940de7221ff797f1001d7c887fde43fc4529a058c3d369365c278a040c3d3183017b))
(k 5 7 0x6d0cb4af21194d477c0fd170c8e3854e408c73d14dc312329))))
(br 98
(br 109
(k 7 11 0x50200888232ec2363a5212ec3088dcb682332620c424113514c04fcc292b5062218828778908a38dd147b06eee3ac8453c0efdc88871174029f616e043c2eb8a3d8c445bb696ee28f53a50d0fc63419895a38b1a0dccea0451d0e21dc4fd7456b8a0c1b0f021d383389771f2c7022b5342d87f87e85bdcadc0843d593c4622281830103)
(k 7 13 0x1b6963c29446ee641e817ee54d1a115b030900cec4183fe6463172b67b0ff8f0f47b0dc443fd0602c081808d80d0fcc1b4a618f0143897cd2cc8e802a7da96640470a710f00cbbdf63a58f01fab92f10a623490131a530da500dc087dc902c6008a5638183035b04ff4fb16c9fec7720e3069f6025c47f141adbc8b771012e2dfa08dbe46fbbf8363a53d21))
(br 162
(k 8 12 0xd3473d090083f015d000902caf72248c783d0347b78d2bc8f67207a624cb584932020012f3b9293c8997b395d1d122e21c6fdec3d2e6bc3a1fa48afeec775c831c88456f11bc1bb842b78a9996e441a14e2ef7ef60f6b76d0a601656f1b90537b6dbf11391f0f61de95d8468087d91b3a1940a8fba9bfdbd8d61eb7c88811475d846022adfed4ca6e415eaf707220e88d9d14a7f8f6f21021185b9056f2f722bb6f9a521)
(k 7 14 0x1b4a43688c8811102bb0c60c469644e95c86d01dc8a74b76524200ee408b2cc9c88f0fc887e6455d87403017900c8a723c8e484210f242063294cfcc6501fb4e9eedf1e472be0f34e1fa6d11453b07e6f207d14e4230ba228e1b436e7a7f8620a52bc888060c73e948c058202da7fb6c18db7206a6452129bf)))))
(br 159
(br 179
(br 127
(k 8 13 0x4b814817b1b2041b538a43e7b837325c971b3f20cc4408380a0b89e2c511fc5cbe1e45e948141bd8fe4e363e257a2c2dc0ab41713c18db995e45c18fe278b28384e1061e24f175a621e20c27172b45f94fc1a88ff8277f08827751ffd30ee4e13bf844e45105c360bf296c143c08b089741bd9ae221a107ae22a2461625c842725c86e40f60c6c4203ff075e2109fe7f1833d7b0b6da89271715)
(k 8 12 0x267949f238b918fc088685817251503d0b0d0358885868788118f88d83d17154903446650898eb906264751c24878a5251d12423568751f947c40ea388e1d1b3f0a26d1f0656d7f1720c548bcbd78423a621ae624ba48b8aa7d823c6852fe11310278b1a48c45c54d43f33692e050a9093e4961042fe4f91c468c128f9382952b681b1f3f30a40ea388cca881ffa069c441bc742aca178d3c68251f530d02a0ab2813829e4369e34275ec4ede11c3c2b461888e436f11c7d4a5fc9f24852150d531773))
(br 161
(k 8 11 0x5d3208e952e433e3d810c0b2888681b4ec44c41107a6b113b0dd7017718d088ad409b81eb8d6a39284ea905ca7a521046667c5f73594e7b2f49e3407cf4d9407e05c69c4435cc3f94c844f838a77f299d8b81b0840eb6448fa8af8650ca1e2de3b170717f103c443063eea21d8d39f650d7b00739d6a7c3ab9e9a98a227bd283b1cd853dc5dfc610ecdebeca4e034e406a8e948429b69dc9c1eb883c3d830421fa54cb1ab49f07511103)
(br 170
(br 113
(k 6 8 0x312100643722a51c060f5ec40b2d4a48f6a91fccb4a620cafeda4e0469ff7a138de314ff7f11a9231a52117)
(br 131
(k 5 9 0x9223818053f302e29016945111138d81b98211f09c0c0184ede217f1731)
(k 8 13 0x211f9a649909dd299df10211d727db286f4cc694dcd1c1bcf8e6920420b2e620dcfcc03084066e00d2e118d739f0211f9d02ea90f110cb98e98a9651522ea521196042a46c5c548b90cb83a018d8215f9409b87f6d3731147af022e2a90e81d3f309247119951044da0f67c634a52cc90807235ce7c32b998847732984cb9a3bf9be11ef5cc314fbf93ea60c43f9f3765d3710929f23a988e1a8c33b739f18bf9484bdeb984b879b9a98da83498372ecb520867c923123174f)))
(k 7 10 0xd32a380753132211706c34ca8e063a63e27c7c48e9e07cc43c214c8ea8a7d84c949881e288e822296503a4847b908ed63a650dd7014312390862471f02e03852caa2621e11c5c0e14c8f7217211503))))
(br 169
(br 127
(k 7 11 0xa45ccc1d4601781073323079e522e0ded5e1501056b4d0c6c7fc3f887886ebc0eafe3b27a8b93b881ff0287110c7fdb40a4e2e10c44bea21062efe4f52f88622723e1a6421a2707c38a0de41b63775108d3fb7ce800ce89dbe9c4603f18301a702a8701654f5177b0b)
(br 171
(k 5 8 0x1f8707c625207dbc1a30835ed523094e1a220c4278cfda488bb40f8dee1f171f57f2901)
(br 193
(k 6 11 0x1e8c2118c7c871f81e218d7cc4e3ff022e161242d0c2a44f4e09c5c9f1f7f1185ba817a712a7caf07a2e2a1e8e817a705e36a46b98a7a48083e31c1)
(br 61
(k 8 15 0x236351144740ba283cf84fa78cca446eac103d0fd1fc7707e948da1d11085edbc68c791ac84344e9e43f3109b68c442129085eefc10ac65c3e4e03c47d447f4ea9c311253c3e46109fdc1511a7f851232f901e2331ff07f8711a7ff48541457c3862463fbe3f83eadee118f8331ff37e854148b1627f1f537b68331ff0a82a7b821b7835af0e154f52709eaf418623ff4e2bc7ce1c312491855ec03a28528fa9de9c07c7d5bdcb6434f5ed062491f5230fc8627e87f5e6d71f57f2908d9749a91701)
(br 215
(br 39
(k 5 9 0xb8ffaac0e1d81dd41fc1016c5c543c6acaf4181e7c418b99833578543d1d7b4901)
(br 104
(k 3 5 0x33005249ca217)
(br 84
(k 7 11 0x5897ba9fb51a231840e1021e7460d65092c2a302aca03cc3e7034e1a023b112fc4e1147d4457b1a0c1fe7e1c0122d38ff9464571092022a2481f897bd198918bef932519881d0a80a4808c3854043437f68831565170721d0f107ccae2991634e6517454f5)
(k 7 11 0x42118b821bf1227752829323f3228fa88421b042c61b4ff0716d2887897c84587115c42a23050623fe08e646245711f17df29c1c80b083546084770f10d8ff83621710e83a9e4c8fcc8a3ea2221147c7f37baf4451f09f871ff1fc5c42a0a0c34e8a234f71c466310e2c6920d0e40571454f51727))))
(k 7 12 0x89dc3f3a50fcdbe68c08842797b010d0e9a53d90df87e6005dd15442301c45050f8029fe006349f23a5df1141fa04843f408089f45074f1147ca407046a72103bab0420c867c663288d2425db42da89b60dbf445a0e7c663fe25d074a2f1e92e52e83150f1017b17))))))
(br 179
(br 104
(k 6 10 0x7d4a331094a4a2ea94ee924e1080a7e6a2468470a928fcc8d2c594c53ec11cf8c42c08d3ecc41c28c683543146c45193530c229d70c5cc431f3234917)
(br 109
(k 8 13 0xc49f02c3827d87ea0e1c314387818930cac3316d83074316d06d0f310fd01b6d0f26874941d07e81d314d00ee18f898b6c1a7d870a984434d4172a3ca1bf6ec6c7c428f2c383798e45e2c14df89c3d89c53c287194c45db60c0c1c45c10868a0450c4662046f611d283fe129c8886b9807938b82ead3901ff176d2881ff568d9c9287228af8511ff110fd04e0db1ff07a7b81e9ea4e2eda05c363fea20ac9c2b113983030b)
(br 99
(k 8 13 0x11b98b9881d152bd0e2b4c4578cc5e1fa4311d0316317154fb03b8ba78c38171083f61ebc0d7401aff88b368f23c1442717e50f031f102e36e503c3a9f637e8171b728781988315fd0cc27f5ccc7ff951e7280a45c7ff943c0e1c3f31a88a14cca1a31d71a8b8a8390e970382e8a29e0405e5c1779ab7b088682e176f6b127a9aeac342bc5dfc436079f0e4da21146641141a4e9ea22862469ee2effbae0a5088231eae10f147c086b98f23901e1ffe50da880daec3c3feee4e07fc4b8fb93a7a92e792be940f274f717030b)
(k 8 13 0x221a722697c6d0d949745e20e5341fbca4587695452e1474a4221d2416a27a078a2c493d0bf5b44bc58154fb0fe92e6da1250c36b7d88b74bc383c341258db4553d49ce92884bb7e8ab68849725db49c11858a231b6838d8af368d88431a5db49d3dc4ba0e9c6d499270697870360e1e1880e9749154f57b00e2a2481e1c188a8361507d70fc1f90d74434903c38973f09c86922a9f60466292e7be039827e870fd824903a7d843497303fd8207352917))))
(br 174
(k 7 13 0x22bc806723c8e439611158252421241f02d834a42e60854d826a00d914def2ee0a16064e125cc0603772ad278a5231f250e7724f490360374f723e1607220fb81f7230fd018472188c7c0a03a52100b1f30503e162d8381a28722e87e88c9b00c2c7c00d14460e0b059951)
(br 184
(br 109
(k 7 12 0x27d3c20db4d66c02983bf6d211c81a03229393e310fcc1a17881f297e06dc8da88790e01a39140fdb47cc6b36ba08db48b8210242519f046264ed0e7f5c1190c1b3ee631b4c1ead07e3b515d0e4a5519f030b)
(k 7 11 0x1a8da355d2705bb949011b297980eb6923ee211f9a88513126c4708a3736760d66d0e424c93ec75740311d3e036945199d703cad4be9819d81a2b50c0dcc2c0fcc42361e4dae8999b3501f11b0875b51e50f03c738f5649aec99f0b03070500e05b99326a720354651aedc816a303449a3b93d03b47324201c437206a5d05dc90874f4391084639071746c5d1d99514f))
(k 7 11 0x2c594fc76ba01575451d53fae2e0e10c299d994fd745594286429214b32a210d144dd0a1e7c5c1d3ec1ecf81e9f0760b98075301e8d826a27c6a9e4f8d66c3698883188ba8c0c1a21c0c4381bba28788e618fe6c1703c87bd00d17af0ebba7d80ba78c3803c38b8781a2ae85290847333e45c11f)))))))
(br 142
(br 149
(br 163
(k 7 10 0x2992c52da0fc8329171511eb61779071951c45d4c4bd79b47983010a4717b4520c7141c6a89092e10dc60c4b96861651db89b8179dfcb8a879a500245e728979c78e8a23091a525f85c950bcba9908958d079478161650453d2045efc45770fc453ca3cb9d8ab151b879973f011b)
(k 7 10 0xb8743e033a817290a52c3f1148898404023ae6e5a3511e5f1bca944746d1e48a53950b944841b02e5211469b97c05241880862762394ec231144e342ea08e9f24532f3859bd9488a0fd5c87b3b30cbf39080231508019708e2297e711c0381911b955f09))
(br 179
(br 159
(k 7 12 0x11c075e3681a46d187e8e8ad0788ecb83a8b82a5c078cb8e81d4ba3897af0e86897af033fe50f40a01c44921e358d76627e9751c742488daf3471e6cc74490f184a6b3a91f109f3de95488e28818792e4b81d793e089751c74fc4700c8e1e2380a075e3092abe46d183a1a9fa2557c032351e8c290d83731b20d2e25c3f41f83af0e7465308d480daf29146e6110f31)
(k 8 12 0x2e1ff257a43c412e53ce2e4266029e7172102fd2375e07891ac626637a46151a28e806c45440fd1d071f00d8e968686e1b8972931af1d4541512e660f1371d5d011310f051453c87c46c9f371d01e22e2a0e0a4b91a1a094550e0f094768c1d5106e9e24b9f84597e759ca966369496629970532e362ce1c43a9cb8788b81b998345c95971b46d1703e54bf428efa8c75253c59afa8c5f0ec7cc510ba58174b531e44bb08bd9ae8150ad875c4bf39442243c52e2a2e961d9029761b31e4b3611b68ca2951107a9))
(br 170
(k 8 13 0x3c1c350541e0e2202a220f5201b110f071f0149da38d82a8704bce4fb3f1d24a785fbd05ca4251cd24cb45038881fa17ee21d77790545c3e0384b0f112e5d76a40eaea7b285a01fa9e7b1d5d8d370fc2e9d9cc6c050c4633fd31f12fa654952ca1fd78ba54739440dcf75ea594618145c4f8145ca44094c5ea5cc6c578f552318f5c43f47d3c730e6620e1f1240d0440cfc620450c062fc5c15cc6c3c27da38923e227d3c7b1fe951dca7e1488f1a1dc470f13d2fe5c95996507bae226e1720fd6f31fcc96991c46fd3dc7e49731d09)
(k 7 11 0x3ea25f07658599dae81c310753f189d87d3c03f28be360ec221da3a7d8113be7310f0055f471f8e8487b951bef64b08a88117b1ce0f88bda899610f392c5ca412a9e12cacb613745))))
(br 112
(br 109
(br 82
(br 194
(k 6 9 0xdd27e74dc1377476239b09037e809b88d3c1c35a288c0e2ec01836b410d305ba20c3420c36bf74768a2bf76344b28e746d3f57f5d)
(br 204
(k 7 14 0xa2830b658fe9e1d896a37faf0a3068c203a6163fe00a069f0bcd16037636db60d960589f3f5d004cb0367c7fcdebc9f0380e3fcf85a7c38dd9b00aee16e2177daee037b705bb0de975fba3097696fe82308345f27220c040d01b7a16ea4f805023b519b8512fd3b851a501672512f91f56123)
(k 7 11 0x1d804af993fcecbb617f1ce6d3b8d01473fb03ceeefe1840412368076fd51372300dafdd3fa7cd280e26dc48218918484551e983b9b711161c825193607512337df023836d003ba51bf8c68320cc6030e18c248c11dc8bb06835e00b221ea02c24e73763717b)))
(br 98
(k 8 13 0xb06e1d013057430d98018db8af859281b0120861bb31858481a8041c1dd8400b0dcd997c2c940063ea0b61b93686c6fdc8c227f8db1874dc248c0fd0a5b93f86fbe124608d7c1b5d07424bfe34184dfa2fcd8fadd9dc2fd88bec2722eb7d662926d7ced14751b41c3936ae835074fb06c39209360b71bb0e48b3886c8ee4371d091dc721c858da2e82ce4ed140ffdda2c059187fc6c01e21ff831b0b39175821b60c352edc85b88723a4a278744db887574370dc74711b0903b9197eb971d32e4b97109390b6311)
(br 86
(br 162
(k 7 10 0x114166d68ade52002c24620c041ae7d60d741e207417cec68af601b0963128ac045c83d49407fcd403720dc19584d1f75c8832be75fb1858698490eba3a39c74048204d0ffba8f9cf90663010b4511)
(k 8 12 0x11823097f09a0e228066d010048c24444da2856175147426cd914071b8085616c622175628a04b040926a0cc616fe0c6125d9b01d31090741c049b039751472934be41597c8025d4583071d30326b18588df9d88a2294acc9b0061202159bc7f6a70b02d144403808d41d09016fe149183a8a3ee04c08da0491cd84601cbdc042697ca0cc6164511412268e8120b2b17cc457b17cb6b2815afac198c8446fc05918a4812f90ba8a114dc9b0b637b1b41205a280e41859583a268386e1203fd3032b0b6311e761))
(k 8 12 0x442c26fc3d61402c3d6fc05e77b1460d850b90902d8e143f4b9068637120df840849745d0086dc8020913e698fc34442d8f9deebc005c682c8b0f391e05bf1bd72088827baf0c6e20a8fbf0dbb01a17c9bdd8229b82831f3c6837050479d1435eca328d341ec053ec23def9d8c36e4747380b23b98520c08e8c13cec6f61ce461ce16c61fb0a0a31157d4143d50663bf28c2fc2d8c8f9dedc4e717f9cf460dbb21))))
(br 119
(br 102
(br 99
(k 6 8 0x17fd2511b146fe2fce5e763037a48c0d8e946396fce5e709633b7b05376258a5fce9115c4ec52a889fee2e92317)
(k 8 12 0x3913fc5c1702e63719505ce428f95ec31bf88c5c05cee54173971174632544794779cdc51024a54628a563428a8c4674e93b18c12177f28c958d6d8a2a39d03b2a517f2542e766e39d46f6016096385511445c8e943901272761cfcb5e2ea96168c1cec683af7b172e41fe37c44b95fe55285d443f41fd8e21d14ac72b462202c44e4469b852b35d9d2cc73bd8174b1a1881cba0b0a43a049c809cebfa3113b13ef6291ec721c8bb7c84709046041b9f3fb230d))
(br 82
(k 8 12 0x6e453b06d28a4ef91857815d4239f0b1141625c2dd424971481687b35d0390b7f119b8b11187223610b053ce14a581637c3d9ae8fe3f8ec7f29db015dc4617c9c9b8087886e02e7ecc520a76c59aeac4ed1405f27766294b05297b6fe0a129334906ea23ab6878918380ff5f8dabe6917b122ee0382c8e940e43c65c0f18336cdb7b08e94234ff633700af6a51141c390107366293b5d1b)
(k 8 15 0x49b43c46d04a63110d5f8d85d069ca12023a1d8078cbbf8764bbf97c848017b6da3997419c41c36048eb1897078808ba36175b403c4e42ec403c42ce4343183c404dc1c6d1061b01a51d252c41d37728ba360b01de50916622b107058710ef383b66ba768b2a1cbce22230ba7207362167284885e71cae9d87883b3f8b6dfa52871c84a36b191838055f1b811838243fc0284f2889723920ae8d81fe54be4c7ca0d1caee0a18d7f463830fe2309e5a51d51)))
(br 149
(br 102
(k 7 12 0x25c1d288d8480586c2696340545074c295288fa9da035ac5d86a54a217372ec6871952888ce82b17997e2b74ad889c80077dac221a52a88288d8221612c23d87252a8b7c8832d3fb1723)
(k 8 12 0x12a12eda4bd7ee88c5c0b91a883085ca2120a64a6c5123052d6230d0a31a1c9444424b4069680ae0efd6cb90ac3fcb90d20efdece4068dc066b2d2eca829ed2588c0b4bb075e2460db5ec41b69220bafa5176500a8e5f8bf45159c8572a2e84611a7f9b8bc18114513fc5d44046c195ec0b4ba018d7bb90d08a5e622b08ba088088af61a720dcbe406b5a7d8094fba5950240545511d))
(br 99
(br 82
(k 8 12 0x6c27f8db88375e0edc4463887fc0e0ff90ba83621610b06ce612e676616658c34a308edec3ff4e30b74df599da34188482dff4c30b74df599da2a361c038fe626604862bb5ecb29144296113e16ea46020ff9355e3d998259dee8e77b17cbbb884ea35edbcc20917b0b8d3ba728dba8d12c01a37fd301ff38bb819edc69d87883baf3890b2e1c00b2cdfed77097335780ee8ec25c0e6602c165bf948a2af388c69a51bd8c366df02fd3307292337)
(k 8 11 0x1ed465d8246d5d888636d296ecf602c20dcccf62c43c5b438b7c9be8c0885862021c4441c361a1fa1ca71071c46dec7703617cf288dd871370ee02229b8246dec76fc08f3874df83109e7637b03b08c4ff3b63bf28c0923e77b7105d47bf01b094fb2fdcec60df4bd8e8122ff1fdcf4602c453a1b764208c3a4fb9b03c43a00574110b1b630161497c7d6ec7608bba295e711c4bf631b1ca1b771cad67fbb1d0951))
(br 159
(k 8 12 0xf10be722fa88d842e2018d41c88c3c4041c908a2363fe4a95a0e21710b10a394b908111ff0474c510ec5ca42fe7d41fe22722894a2e46375e25495391b07fc2546c7fdb4951cac64200cec6c0d034488d83c4465534e42c4a8d8464205d2a1e203c4c72a3b8ec5c6ce74b94ac64216e225c2363170e575b913ee5c3082d46fe52805de98f39d8e5e7236321af114461c8fb80d4551946477a1186f309ca283b21a3370e4de21cdf8a54fb951b1d7b)
(k 8 14 0x6c0d5f8e98245056e70b3b0cb032b06581b297ba2b0816038751434e406fe9af0ebfd86a8ca37f03b464618ebca31d3b18400e0effa45606b19c908388788e2421c42c6c3ac60ff9969a561985f210dfb8874330eed9067136c75dce53979ccb0339459509a830f104608c2ced344885c18db2c4192e836d07fe543c596660ca3b0b1b65885c43b1192e08dfce0c91630fe7063fe36cbaf17))))))
(br 100
(br 184
(br 162
(br 176
(k 7 13 0x3513e04020e0b042161202cd4250134c3f3501677020180848d86a0f91d66aa66ac486a01e6a66a9e4a02c7c35409080426e4085be5e40fbb0835412e4c216e24e10b2c65af987dd2210b2dbe41fb6f1016de24ec207ec3e160165dc8299a81b418180a083bcf0141f3f04d3acc2d977e725610a24890501b3f01092d)
(br 186
(k 8 11 0x12108a2d5bf1477ca48d1751c1884818d79c6ae86283a68a0dfa65ee07e3e39eb313e3e206b22018d49cbdf4dbcfec3084833019b83fb6f61431bd6634c7c40dd407cef6041582b79ad38586f0f901520bc80903209cb783e6488f2de2dfaa5ee1440920caef948610f98f880e271494403c8d8872791f35f90dc621f109cd7390503f4727b2dc3e6de25f889ef1e25bb7f93bcb7d3808913a654956f91f31a63fbb300a23849fd8a73efc46b7a8fec0fd2909f7309d3dfa3)
(br 126
(k 5 9 0x1208d802b8a3d047441012821c85c2807f5fa6121f21863612820b711f)
(br 86
(k 8 12 0x3e9603456581237ae8b50425056251fb103f10f94b1f30a4415300a1f032097bb780b5818d4c843f6820cf3f0943cd4c0f300c3e4a54edfe07c88109a71f308403a79297b809a881a736c4e566f00700a9a9cac0913e1f23ecb01f03535380b7d7b81fbcf2582565c0d38cb3fb32c034ede0fc4042187ce992c210fb2c3f67f61c412f6388fd8e2cb0518d06b94880ade21a916fc7e9cac7cc379fd84bbd0f912c7f79e049d603de9a81f81e791f7d602a61a9143a8d5c40e7e1a87ce60109a76ff0b)
(k 7 13 0x208d80729c076de412dad04429ed3f4c227ca8597e95a32103aa36583f0e23c7405ac3787fc04d40fda881fb13d983f6dfd20f86a3f6e2160d47ec6f05a3c05040fdca841db075be5e47cc29138e24195012d600904d54408202b76f270356f0120edbcb7fbb8de0d6144e004bddbe6e4911dccb32c16ecb7b632ca70bfcbdc05bc9de474a447ec00c78cc410df25f5b90b71279589)))))
(br 98
(k 8 12 0xd51b9980f41048dd24092d09307ee484e1d374f0f92876070024a030904e821fb704e920f89c0d6c01bda94018f97e876096fecf2464ec200c7c030102d07a0b98f62701490069b730360602121e63ee01eee0124606f62093abeb2a4e06e120b031f910743947872063e0e81181f0d6e4a04818f87c8254f08c4a18c1e72063e5fa1fb4b0820e9b923629a0f818d5611d6061b80f7c37616ff00b1f036a8f9bb9624b03f6e2820fd8163e067220ac4b10fd6a8411f86d740e17e36821f0b033b45)
(br 90
(br 102
(k 7 13 0x1aa97332442fd1bd3fc9c2e674ff7062dc88a30928c16318489f63e2079d275f504908b3a5f14ff07f8960eb723b60124e362fe8258cbfc549d09e2b2205fd09154bce93827dbd93c546f91fd4c64f2e5fee205f5270e25fa915b15090552ea138a0801c94bf4e22a9ed539)
(k 7 12 0x243f433376a83a49c3f42703010fdb784f010541376c942fd334f0701f3e944838fda5804875092515094e56c6d80c0f49153d86e154f070248a80c7d4a500546beafec20941e89156f02a4a1462a1241033b2700c7ee442797e88203270911f3151383e6f60552d3c1c07058fd80e0a80f1b058540c24711aae21629e3dc1b715d413b45))
(br 74
(br 102
(br 86
(k 7 10 0x2bb70b6a8fb8ec22e181f71157d6ddd3d63a5fec3f9e1d7a8bfe8f95bafa94df9aa0b22874d385914ec4529b106b5d0c42a12022083ee5fde900fbaf8bc80ad85b78970fb88b7e1602c8a5fe08c2daa3ee0382c8abeabfacb07dc01a9afaacc2f57d54c8c245b8097fc8a02a5f5715fd4b8ffaaf95b0b2fd61)
(k 8 13 0x12e3eb7e3d96dbe401004245b0b6f1ac9f228580f6b22838b1106e5beba0903948f6df11d3f73461283c5b0b003865b096f012354bdc2dbc0497bb080eb7848de37b097bd1851b08386f0109297f5f500a5e66315e386611d0140aa088a0a3a3658a8c7631b7815093c8df276c2f601da30505424049da0e18710920b0cb97f8160c212363a3541c0330858b617d54d84265c0fee7f4df25fe0ac0f309535f57b23))
(br 152
(k 7 10 0x1ddc4149f6016093b71030030b0b6deba76820752f73789b82dbc0beb1dea83b8c37e0ae21b87ec30dbc3e4ed044386d740d87b2c1c7730996de6e2c404761c69c5b0f90053d5bc3b610b0339)
(k 8 12 0x2c7acb12932c058064c958400c0bb602059db54cb01f0b02406cc013525012022fe802b6160672de00ce4920013525019c94846025cc06ca612060272c232c0705819c8cb019c9484acb01803396adf8030bb13b00276a50248ccb02c0c134d495960041c16058481919cb0d382501094ed96d50014d004d4959672de3ee659051224b2e2c65b780365bf80b033b32c37079a9c0c8d85ec89d591)))
(br 58
(br 102
(k 7 11 0x17f80e94eda4427c187fc27fe18ebfd87e819914a4379815c68cbfc3b7fb24418d3fc74a76c3322a8c7191617b1aaa50285fa094f63354e21501e3b056a8e8d9ab0bd2136239102404a7016ddd216454fd244090122e187b0263e4040289bc30fd1184aff83741456a9485fa092787131d7a8f82fd06c258c5f52cebd5c409229798284882c258c8af6d56139)
(k 7 11 0x9100a2fd614bdd01fa1b17e8974b1e0ed4a3606d501c3a83a583a660d81b2c07e9da282bc99600b2dbccb018fb81f034b006ba07c9b85303074502f30365b78802c0c7cfe514058181d9722114141c49a063ee02cfe5147cbf43f6c200616de016074e3ee01c18e9c7c2c0d9722036ba070611f02d38581830dbc24ba3f90f941453b39))
(k 7 12 0x32c8a1e4294bfeedd2423e632c3f6f21ecbfc85bc078244f2321b905d82c8ee81227dd180153ec56f6e322016098523e90010584bfdd9081e009289e926a84a03658080305530705fa158f81b2c0f96c0c0bf5c4add20a42160bcc9171210064c0da08046f0041f8fa83a5858184837f908ec140580b2c7606d54539616f1))))))
(br 178
(br 144
(k 6 10 0x4f9084696112de06ba1043fa25bc540c24122765ef364b0bdc10257365ee72139dd9815c0f59227e24f8ef3d66461a082721c84e82ee5ee0fc97030ed05747d42086ea2ee39cf45)
(br 149
(br 102
(k 7 10 0xe93caec248161b1a0a5ed14452f976df2258961649a50a40b8d1254c9745271f52ff01e25d9b5801b317193d62fde8a4204147d4051418e8454062282c16d984828354ce406c88270306a98be02c149c910bfc9dbe1a8a760249c049380801490a64e1abfe910024e1e5be44927b30b23)
(br 179
(k 7 11 0x11c59396e1ba3853a294c464e1a166464e5a13835662cc9c8d245c1e41f527ed05a287f0ff04efef2234903b27450464ef21b1e035444e02c1aa62047e4e8a723b724816b1d845511fc9c37069ce787f81b97986ce4140dc163ea4eed0de0fb0269c9dfde413c885fa29938b8391f0123f53270d2303)
(k 7 10 0x6809c5ddc3402d3dc7e7206228461bbe3e01e86139f8182a04e3eaa6176a64efe06120f34a5a0f14474ad08c3c299e5fc465a4e92169bb1a025124ea604f665a43230d731d453062a6122cc5c6f05e9c9c2c0c1aa048c0e522bf1f7b0ba9ee4ea61a2f80643270a77b17c80b03273f90903c8dbd94e4e7f2ba10d3dc37a3415de9bd4d3dc43a7270d453b)))
(br 159
(br 176
(k 6 10 0x91245e47b391244903166f61aa20ec6c0082c0c1a3e2e07601250edc4340f0540524538382a025a12e022a5385819380b48bd84f8a9d99a8497b1ee9449274f21)
(br 152
(k 6 8 0x30b390a4724210ef81a0303c7c42a0a80cfc33d4cde679f881858081d0abd8e24e538f989b06bd81a9327d705f2270b033b)
(k 8 11 0x10843660d3768c59834ec5381835cc2c5104e434625d2c37598156f2725051a7070e47c97210e74e4e0616054940d8aa4827152d02c0b8d87f5970d938a8180bf82e21136624d9c4b41409ce4941f0167205b8938bc987b138b82e7b1396817ead9c876731a83b3ab7809392827b31ec4b814b8731aafa93bf8ec845409302361e12e024e2a4b83a9ccd69cde4e16060ec3b0b00339cf7017b0ec3f0ec540453b98713bb30b270d53)))
(br 119
(k 8 12 0x1c4b30b171f0011725068d40081b6611676ea6a45b992802009a8230d1dd2e4b662988c634b92b98b85808cfc423b31a928fe2303ea4766119a8b808029f3881fe9707d4fe1b91b18bb9a493817ce423510dc9c969c13467b72a962cd4c3408cbe5341a0bb2f94b7f0a54f6c0d015b91b91a4938b8381c80a8ecc9602e1ea611d18238312c55d427dec2e0b420e1c82773a30a10527170b17c4ea501ee205c041eb613a8c271763154921)
(br 109
(k 7 11 0x4514e3aa98ea8a72061603906d440c3c1c9b00e6f3a8187ae9486a115770c1c818d44d915c575bc0ff8b8450b659c872e2128eba85d251d515dc8132dd438859a959b81a2132c1b030460d772506e0d7745511ec2f914dd823bf3ba8996017b48a230f27170841fc4dfa06afe83a69281b0704a3f733a89a561606cb3901)
(k 8 14 0x523e602c85ba0d42cee340102e159381b2c2b03ede4842dfc910be6062d1249d962e2390918cb108f9a288a229c8229c8590822818593866075977e08c7dc0365c88348a4ef2019159672003233307658b815911feec7f119986a0ff88d6f51fd6accdd42c3a8fa8e51484dc1eefccc0fba448b7e196fe231f705afe23910ea77230d075149de4cb390e4390adedbc4036b7d36332cbcce6fc0b06c115ff43fce6fc5613ec765c9c840732d66df25d85facb392f913522f6299fc4697006165619b2ccb377727170105))))))
(br 202
(br 74
(br 168
(k 7 11 0x7303aee0f03aeeba75010522e02d9766731a9c8f85980ae85187b9a4a78cb452cd121f535ce73b3627dbd59621a749fa7730b09e27d3f489e1ff37e9fca475150e9961fc414e63529ecc5ce404dc011cc022e10852124bf43eea62e720069c10a49486b1b80a28fa886cf469d429d5b7c078180ae88b23efb5ce81703003ad73497f41)
(br 180
(k 7 13 0xd01a02415d1b81bbe0b62e160db33b1040920bfe812417f0cded2a05b80cbae9253c0b0929c9d871fca4dc3759835045f6c1c53e542dcddc42a29178904a12229b845370fb0cecc1d8490434b72de5c84054e2bfb221c420afe8258c54419721952ff)
(k 8 12 0x5ba8166f4e761a0a45aba4900c920ffc0d74040300e9c0dc95cc79034f906e4935208f2065ee162e93e490fd3e015d3709f21124070c019509a37f0240ece736121a810b185cd57410958723b176b4108220cbdce4761a948829ead649010d531ac659b806c4a64e8cb370489ea2ff011f5a30dc160042cd64905fee26e82be0042c0109142123569c066aa085ba80203c040c538bcdd48f01415d3b45)))
(br 162
(br 144
(k 4 5 0x59b5a8c53875a791953b)
(br 84
(k 7 13 0x213910c02cf9d084211961f9b058046b41db9d0fec02cdc02414f79d3b08201170417fbb928efc7420d7874bf711fdd8d01d9dcbbb60a0b8e47c041d9ce6c163c84252019c8084835009c8bf390853ec0d9c959222ed65fa54075073aff642488b810bfdb19caea0a9876245dc14a6a476c5d2a0040c6b413945)
(k 7 10 0x90677b4a31361243a8cdc0f9b9d4043b0ed74bb6b419d8d005460760a417951a7fd9821085ba109c979a09762ff4482fba20b2ce4149e5da24212ff07f743917fa28024f208723fdadf202e0a0e9da42821f9d074171fdd4ff29)))
(br 82
(k 7 11 0x5dd1c81c80a08d841ed21658893fb7634cb2ec7fb465829463f66df2108762a374763621410541df49989a711b0ede9db2165828518373b4bb3214f1b6b7bb0ed2989711da7694c4d78fa7f8ba3fd18792cdfed22762687f742e87fc829bb71a03e9a91dbed7b)
(k 7 11 0x2287e83f722108bb2103efe1fa521fc85ec3f6de21bb466f9b300c0a32fb4e43f87eba47242520e8360a07d14e41cbf90af8ed0631d1c94ed90bd947ab7e228e4e21222a42120a9352e269d32e6638ba4c6249c454853c22b8b2c14322c62a09f62a972ff711c90bd89f2285803225c52c24455d1fb95))))
(br 190
(br 162
(k 6 10 0x8d2986a5d115d48d0e54c047c9d1ba3b0b447759d9b0219d7b138582fcbace827a73b018d0039d27095db9d1cbda29b86e09d66010b8d4f)
(br 82
(k 7 9 0x16157507235742bdd42c3b3aae84b03dd574a47c4b00acc14a5829db450705296114ee357408ca48423070524614c680a4a7849230be4f63e60f74e16233b00fc4a2c681f1f5599fc0f98db751f5454f5ed0011f549232937)
(k 7 13 0x6ad3846422ea284b229c86ab883bb69fee93a4bfc4f1147daa72425208daa0f31f74881d819ca2827c926a0581af9c801ba839248c49125da4b892febe5fe0d54c8aed39119488a2f8588aba749b9d9093805c6908428a01c072524c892c3b451c5d26322a9422ba924457115214f0768a3f72a489140701c943906abe46921da2a78079928fb91a239100c4a96451f51)))
(br 82
(k 7 12 0x230333b4b51b75b7669fe0051b83f5667696a31f2f912c9227fa086f93a4e29fe42cb05278515dba8acee4181c755d2f916ee2af4ff1f29032d34a76fb4492fd961faf2351bd85380892822491f583a97407b4079849248ca476a327)
(k 8 13 0xf9af8a6777e04692a21e60a49c0484a6e49512307cd7c0b3ba7072020b05fef6e9124c16a9a9c948463b046be012be020491948eefc1d8088f7c9c0e466df29092beed1f30109e761257c7cc2e540249f7c4aafa8f6e94a97fdfd19081fb05482268cc429fb72a0fda881fb1f303ea50f90fda881f0f910d182137085d402af8dc1c1207d4a9f2b32fae9d8d5210843e4aa7838361f10ae8214f4929bf4b))))))
(br 82
(br 149
(br 109
(k 7 11 0xabb1e3107f755d1bc3f37df87f271c44f12ea388141b418787e025616060ac9c1882dd6243a858da055d3b01e0aee8a07dd4ac64184608d8c7dc1d88d8d079e4e11d2df8389ab18004e47dc9d4b0656145774a1745706ad27770d)
(br 102
(k 5 10 0x9f2512991412e9ea5e7ce6f917a8a4ea902ca7667203eea5495117a9eeb30b23)
(br 81
(k 8 14 0x1ae29c0968246ea9886461a0483c2c490682d5d2486a1a1025a409aa4846299a86eb86a5d11a93022e8d4351e442d03f2d395d1ae5a5d1aa48461a9a18924d32ecb86f7431dcd4342c14d3dc811683d3d49c9700ae3ce2777456508eba4b8584f90b31102975d0054f75d2745114a60b0812ea7bbfeb28791dc9f24f791657b02ca74a1a760684193818b4920d47ea61bae0240c5a494d8772752869ff8ee3b3f827771db7b87ea72e294347f498101)
(k 7 12 0x56e88cb36f905a49532f9092474a0681605a99c80b4f553a3449069dd4e240247e0616fe10d242d0d2300bcf4501a3eea61173e2447a5c370545770245a10d02ca92fe25c56770d0d5248c045332829b6a7b8582f54c977f4f71becc2c0c652e886218d4fec08f2201cf4f781230ba014f7530d2f44306bb81bbe23c0aba1fcaf42c1bddde9c37bbbb28de2bbd0d4f7453b27))))
(br 159
(br 179
(k 8 11 0x2a65ebe7caf2d0181a9f134940f0fc44db3234904e1e063e225c940616834061680dfdce0c270fc97b32cc764f9f8680d4c2d2484eaf037f0b406e1124063e24636228530d0f108c1186d9cf80d4bd9867d9cf919299e448e54c25d069f24e4b53bf83ff2b1fdd413a7bacf3c8c0c2c4185fada955b1e87a1fba969023aa5dec4bb6a249c0c06b9e7213c4a98c9cf2306c89277f4915)
(br 161
(k 8 14 0x27d7f5342b710eee35a364942b0308e7e0c59a99fca71fcfba84625bf9080618cd846b30ac0f844b09c0e5c3bbd8ef4a1a2a6240680a3637cf770436b80d3dc9d52de0729a69b8b1a0cac7c54acce485945992912529ec3c8fc40a9f2a7277f0304eb3530d7314c030deeee3f90d54d38062986863521fd8c7fe22eb81ae6298ca294be61e34efe064e9ee35c6a6245244d90f8b4f9d4a1a938681e2a517c81f169a99a673842be6de078d3bf9381a7c853938194e4f9189f1a5530db33b0e61e03c0cc43fd2aa52cb39f07)
(k 8 12 0x811d8d8840f1318f9f91811cb90e482724bf8768a14c3492469e0149c079105a0ea61248e8c8a2a113ae9a06d9442a25291352a6a303ea3b6793a28491f10060e1f03406491b3f01cea4915230f03fba14434ec2d2483bcf9112c77b351231cc6eb98460f720b4460f121692692310724e1a068bac33130cb4139ca2524559403e0c94731bee386623ea6072156b64b2926498347c4da153b459b)))
(br 169
(br 196
(k 7 11 0x32ccb1f01f03eda58010f16582b3a8584a023e9f25f210b2c214f02d464b118fd280099b2c1c00524840e9e1f2928c658391292020d402de00a4b2c890d4ac3ab882818593812595e45202a300411bc8564e06cb0b7b)
(k 7 13 0x7ecaba25ab413d5bd975cd42c8903ee4e6f599c81ce78aa1c2da9650774f5066ee89cfa94b224a53b8fad38a40437476bb36a3374353b0b8d09c1f32c3e5232c0c9ce41f8907c5f20075c9c1979cbdc738869eacaa71f37b77450b49ecb0b4066633cb59602558963ea65808d42c052660eea0104e29012f42175a91f54923))
(br 119
(k 8 11 0xfe96450e484754390f063e3b09fb38712e3e24fd99f8093e319a8722321046e611c38fe13918a80a492e73083257308dd47ca952908310f4f94211ba9a9cc9c0d09d144b7f0d54c738843527492301144722892c72021b26c1a3e20ea54a420c6da00cbb78461a08c05241ca98ee1f9ff91cf93d985966009f836d9cf85803ef63521696149a8a53b125decd4c1441501294b7f204332906a7f65314ecc29e7808686a01492307)
(k 8 13 0x4d90e114fc6d31710f5d0963110646061e0e7680ea602d4c8a9f214c1dda522cc2315a5c7dc9cf67f232c16474a13ede9309cde2b0f299142d3d40ee23272d0d21c2aba4385a2acb079ff03f43d783f9f0f5d0340d21c6d83030f070ee72258fe721c92eccbe47f1448e9457f3bd80fba7ca9ce46781a28771ff00e1c251dc831f70d07dc0ce54c3781bf81fb98fe069ee679decc8c9c2c7ccf3b94cb307d52c3bd990e15232d0708c9733258394bd988c942c0a8380fb149854d41992e4e1b7702a0e35cf2349a901)))))
(br 152
(br 86
(k 7 12 0x359424075943c4dc38829386e0d1103f7360f0e802938ad71111f0b658285943f36120f9c43a6e0447c2f5c1d659ec292f8ba0b1b888f87ec7cf9c9603f62e8f86c28430143c763e1fb7141)
(k 8 14 0x1d092eb5c6b23d75041c79c38f38f98e8e21d091961dbf1cbae4e0cc05961de7050f63606f92df174ef9d1e3a0ba76e203476bb1e4e82f2388024e1c4ddec1d4ba791e4b8d81a02069da0ca8710ed6807b8ae8dc7c1bbd86e5d1fb01eba37058ff38d50903a0ad55d1b8088582b54128cc7fc1fb0fb8866711d377f7011371f17c141bef97c3710c6e9eaca1b8887ee0f97cde9dec0dae865d337d5e71f300dcd876620a1386b54241f07c9c2216059acdf5c048fda581f0fd81f354f4241f53554c11a75d3b710d63b0d8f4151))
(br 162
(br 144
(k 6 10 0x21c1c425966c20b28089b1fae8e212a67617b8977a01d8f012f7b30fc120ff3c2f744f580a9b5838b283767360fdc504d40fba8d43f0923)
(k 8 11 0x25393c8080f809c918417928d28a2630027256016730a3283e820f85b88760128918480b3720bcbd81f010d6f2821ac16cb7903a4a391f0d6e63b008731ab885848568941531ac3e036a2539b0081db8a16cc2c244287fa943e82464e059e414e7f6761601091967208dbe46c85996024ef20a1c654a20f4ecca8f790a27971478e8f21dde8351c4241eca01d900476ba4e8201ee3220783a4a0089f5b931a0c2cace407b881e0b25511f11))
(br 182
(k 7 12 0x4f0f823c0415e40f8883a2fd1f703e2291e704acb4dd980a1b8f88b789c8160127ca97c91e07efdc40063d041b6584d0ff80c7828018f01b018f05e77913e54479945fa22a34a01f4d25390972539e7224892d1989546a48f23c4aa2075ac4651091fb)
(br 62
(k 7 10 0x199e9b8660a004b4a91192b2ce432c041b418f3d81ef9c6cdc0acb3d79023372565827b90d80165119ba48020920346221fba9812461e624814250b44a226e002078883968f60f6b6a5248e9d44cbd5)
(br 202
(k 7 9 0x19bdf3bc9967223c66f72a174cc012d65859cbaea49387b396a8a93dbc8055f0bf6a4cb7b39e714c250112e4a163942c8f5d796a938fb8208fdc2b129b93ca8012d152021342c026e4acb396f1)
(k 8 11 0x2485b984725168a61e91a4808659e95265bdf3bc8f61f07cd41f12e4b5265bdf39c81f2507cace60fa0cd40292413ca47aebc938f63c9394c490285a25371103e4e16896a42d0f524448d4404694f72a19656f6094fd4259ba90025a07d53264acb11391523ee3302db35491cd89219424b44a22a208c3c3725066250ac4a3ea6f2a049c4012d659ca0041726371f2539276f1a7)))))))))))))
(br 104
(br 136
(br 188
(br 82
(k 7 13 0x1fa7864120c80b05b7218b4041a8c89f010b005742b5745409971566951848d464fc04d1841a5d3c2aba693b0ad5d7d3480a184904d1804b46d960142d8150aba2a5a80509a1196121)
(k 8 13 0x907c4232723c8b4421c8857402af8393f542908580c8d804b4972109e7610137219424158b5150fe71b116323e218eabd1839c6c3a3213c6c3b4aae0740213720642419064247c09576dc5a0272fa032dc8781fd1b2848cb2c07826e4868401a8c87dbdc8d8753cb70f876b54416cb812128094a3a03c65c1e1765c94912b1b4f196920b0428612048279f90c7309a30ac766a36cb03d09612119a112eba0446c01973684843010b00faaf98dd18b2088da18a31d2d19ad95))
(br 184
(br 90
(k 8 11 0xb65c1286e123a08736a3008492e28e04439f6510c042ce913f225632369e0d435a3190120f9b0913f21cd88113cfc65430f9a3191b01e16178cc648409b22268788c9582f0bd6e9a178788ac2ad4e6ad7915b190f07a10439b5188602120ee6c008d9a83a10c3cd29becfc3e46e8c642e50d940c50c6c042c0d90c510ee76c66c048dacc9d53a1ac42c17bd88311b430161e217dbd9808a21dac45e65e588581f10f15b808ca3285f91b3f0f9a31907ad)
(br 98
(k 7 12 0xf007eae522cab63201d345b01d36e43c6c33064132e1983ee4868407e88612b9065219ec3c4265c6c45848b71b0656f17723e048ea783d85828218cac886123e0fc24749b01fa29dbee941e30a161785e0ab70116c9a2f35b87444a7ca8c2f1c85eee89650f11907ad)
(br 154
(k 7 12 0xb44da8c246a9e13e6c3c87cd18c819a31d730ad0b3508e1fa21cd81fa16121aa8c647c10c266c791e4d464ec0c90c24279882486160b4fc0487ca1d18324335010b405962027226c87465392c2ca3258087ed683afa43e68cae393ac01a7791907)
(k 8 11 0x568088e27c8caa767a3cd86202125b81c00ebf34e121fa211dde4640642f7011734e650bb339002120c9660da3c7c4041c539c9e40f3c9085f3b082b41ce91d6f90fd15a57e901b0ed695fa57e79c190fc86eb013ac370c9f8738d8589ee1286ca3ac3f5725f101fbd65fa033d61fa0cabb283a7a8ae0243c40556838743f4570149e06616b4e91d0fd6f106f09142120783b2addd2ae076b4431695a0f36378df6ca50d781dade9090fde70f9a3))))
(br 204
(k 7 12 0x700f5a2e81c3d445d0ec6e1d80838b8010fd08e120244abe2094243ec04172abe194128225c9402f080b023981e27f2e124087f2e0e0201c510084cb8cc351688451071f50021201e84fd466d602404508483d4604640701eac865b27942120f89f39012b0393cb780807a101cbe56ca7ea12884cc009281c79430426509e0f11f1a77309970b61)
(br 170
(k 8 13 0x2d0c5a8ec1c0065c24fc1500a18f8807d83da8b90ba7f8bf43700f4a187e03ee7d0d3dc1e627c249f073b5f90b437071f506402e9e6e5aa7c646c370cdb9f81bcf8483f9f198b0976a1d009689f192d427b8ccf8482a0ae1812d72b8c80815050e9b8381e8fe7c640d879e5740e9b8c4de2763c49ef3e121b8a10907c7a81e629f07434f50642e9243c5d574aaf8435d0b4646b4f83808071910cb44092a79b80147219240b8a13d573b07a9e866e0089eecf0f99bd0dcc2c968a316004146e15d3dc641c508fc64a107c46d3c3d0b439f090f9)
(k 8 12 0x381b5d00fcf7580838b82b50c042cba0751010828320e03d616a1084b58c80e050151690aeba09007010587ccaaf85f5d03824039b85a0710848c8be0390c42121621824e10701c0b09e70f985a056041f5c0439002ba090852e17ce820fc0053dd744ba7b85a180b8b10816861202c24020e3e200e32123eb4e1740e2a0255a330418fb1f1970b4310c0b090d6b201071900913c131f63eb2e6900e322da1374f561)))))
(br 130
(br 122
(br 176
(br 76
(k 7 10 0x45a143c4587ba839120fc85be8a105c5f5e5a03a2c892d3301c5a2d81ed40b77f640e8d83a5b7abe1e920fc85a3a1785f312666e0787ab20d7161e058327e458fd534f68424428a78b33190256e1669c852cdbaf8b209931241316070f69)
(br 64
(k 7 12 0x3216563f70191703fa5a5e0b420b4bc058b6e4ac2fbf8847359697d3467b5972227e1208421a7096903e15db9f8a649359a50c492d173d02b1fd2f09e14058261417d6a0921691b3d2140a1b0d212cab7014072bb51702c0fc3f81212f8884924492d5b0f017492daf)
(br 184
(k 7 12 0x4b91e0a419a7895b4bed97f88f15a5f6d7d437cbdd7d44fb1590a6d0f0ae269dff40e8165636478165616ad878fb938168243d6c699705a192b0245be15e813b201d347c3c6c0785926369f9342409693db9)
(br 208
(k 6 10 0x7d02e0d57f4ad86af7d0b06a660b82f125a0f4916a32d20f6840fe9ec981b17285d4143d0b9ca3d22c7b7227f8be1994495b4d09)
(br 52
(k 8 12 0x1b2d837721709284dc0b87d88121954e323604812ca5b0f69224158fe9781e07cdcac6c0ad1249d9db72912fb2e013b604f28a2fb420488bd958a49a43d12b61340f15db9f8d2861b96826958cc0aea0e2e7f207e5f4813700a2b170102b09078d88f3f50d86e0a2e0091217159bdbe18a1449b83e224ac93051709650563fa97032560f1b112660d85e7120f0510712078d958bda81f90b0ffc242d0243d2416d0a24dc03f842e7d09695bcf)
(k 7 13 0x852ff01e3634ad80f1b2ff0560f1b024f57cee42f92141b01d363c0d849eabd7cc5c3700a2e1222464660b87daabc17c8fe81f2b07a5ee47d0f938431fbe8862d65056057d014dedc0f0b4ced55e2ebf244abc1d2bcacdc5a84b4c082f91fd0f55e064ac6ee4448ac1f6e4e049820f19a0ed4c10adb40cdaa18021f6eaf176b7fdcf))))))
(br 184
(br 166
(k 7 10 0x22cdd268207ab23a0b357921ecf4b6022fa4d0415741ecbcf41227a8e9305411b572a11585848039387a17cf2bd8280723dcb683d7b4d8e6168674922f61046cb773261e5a8fc525a8fd945a9e922b91b2f707e1cc7d41d3d44107c7a6acb561f80a8503c6f5c8502a083d8b0dad4125ee8e0ac2b8902c3c0b1b270368607b9a719)
(br 96
(k 6 10 0x3362b650cbba40539db60194f56b6d02ec5ff4ac02f9e140c82e14191b36bfe81fb71e0c80a6ddb5b27)
(br 186
(k 6 8 0x508b61e6d1bec0c97bafa8193d2ff01b0fa102c0e574b2a0574b2a032b61e33024a1193d21e91420a3d0f424e9191ca5f200f6e3e5b1f7394935b6f90f7b)
(k 8 11 0x2864f4d4093a466841f9048584285a950c0a4286a36321e0a12f01c070b2ba59506a0ca4c2caee4191fb8192ba127142b607e42e5c45a4ee45b213de902c9ed2ac7a4124aae47692abe7a16add28797f8fa815cad2ba42b09b3507ae87ee167b22095072b47879387ee3d829420ccfc2e34a10cc2fa402d08497f80a0156c3c0256c87a42b11b629a2ff0240b2b16c3e9654508121eb6058b41203878d82b0b97b900a4a95d0942052e81c8b007432b950b0f27db9d))))
(br 180
(k 7 11 0xc107b6dcac512690fdc2c42cdcbb3a0bc481f6b1691f702f98b45e24766e1ec2e760155e2f12ba09d72170103d05a41fb8f61e5fe0cc0a2f121ca1e02d23ef9e032a0a6dac1424198bfc7d43307c4a489d39e250d62ba07b0fb054169bd)
(k 8 12 0x1e01c3c5b12922e4ee179d1d833028b9de257403ca52bbd0b03d24509794a1e8907f28693775d5f0028bc4aea841f90b7d09321ac8cc5a8049341c905db415743bafad41aa48051707012e43947ddec144f91fc26a2c94a1705ab93410f691136234a987ee0c86c1ed200a33b117894f503c0ac5feffb2a00b00b595bfe9385f21f703c0f0703d0c00b796f38bc48b11914c05a73c0320b2bdb1f50a6290f0cb9ea71969a5ed))))
(br 121
(br 147
(br 176
(k 8 11 0x14a448247dd44048fb938a52f28a58024454a5fd24207a25161596c3ead99ab81faa481d2c2d83909782f029b8bafe9b27d009bd14497331f7b94b07a1bab998db4b2f16c1e2f14a5e5b1e84a88fe80fba956c3c36c7dc7f43d2dd2979087d842248bd78220b9b8089f82bad88de97817b5da82bdead8ae5e221e0e1becfb56c87833b52fdea480518461bd3a444f504610491f18b184f6f400b4fb202de8d83f1b3d110f14eee6112cc39e3a986f457112f0991)
(k 7 11 0x2e0a0e09658244457c240de73a9726a19e8175305e3415746e82224d4895f1221205ea23ee079083d0f17c8815d3938841a879c8ed8faa2444089781fd2f05ca50897ed8fa85e14ca45ddc1789ed19))
(k 8 14 0x583c3205e368620882463488c6424171789f410903fa5e178b8c8281b0059d1188ad8385b0b918480a0b85e367eb3e02cfd4118d8498879084717a2d0c0ba99a8241b224127a2f02f2309710240dd0c1336218c8d8bd680331e15355b268d8b15b137640bcfd48ed62c45916a22944217b56497918487a4b2c150c84a88d350c975d5905c320a3f7052a76926c979e02d360b94d392ddc34cb87d4b5b05f4e3ea5bb832b5175325c3aa5978d2b517232542d8fba469c5b210893501f591b1755b4b110733))
(br 115
(br 147
(k 7 11 0x4d8177d05fb4208b96e5e920c891e5122de6b2821847f4910fe9225fa7e5e12460153429b68dd040da98c81fd0b829da6e3ea34275c88b685c89db44465ac3bae52c28e783d5133bb83317838a22b97848a24b49bd1fd01f783b96d083060cf94db8367172389)
(br 157
(k 8 12 0x2e3ea0bbb8363320866240de250c17bb8bf130a160bcbcc01d2ed4be091b23419890be32ef0a1e0fe8ca291711c16018d2c4851ec884eb96d02a1b350029f6354317536902f35b1796a3b87f82f072fd28ee2f0a1e01cbd5f1fd3685a906de145e240bf4b0b22218095f21a3886163fa0f8886faa56d0d412053850f17dac981c2f0596aa6862e3621441b735048351c426e435048bc986a9306a2e86a60ef0b22003560917a1f34743a71fd5f3d23)
(k 8 13 0xfa149a1f8113b428a848580fc448c2406c47a42e1ac8c242c48918f6b911693d042816091b9102c9c467402e4444ec0d8364e0f5eee445a4215ac2401358441c8c3c1fa8b9ca4e09d72228605db8110b04eb9110f07890d40fc9b8662442ac9b4851510a96861e1887d2de7dfdd0c3f21602e9a6d890bcc11010f02e7c0090c6e6d1d48e247712ab90b8aa98d646055ca4d85110f4b0733)))
(br 113
(k 8 12 0x488a62ed292362bc5c1402e4642b4a48c8932e5ec446b24c448c17b22be4692127a10a17353d330755b0d9aa1407fc2ae83aad82f0a461203c46c1108c23b6b62956c2f0a428855d0959ddb115b0b998389a4ec282e85070027ea08f66142c8507b3d1107a2246da1262cb085098d10aae03f6a347d42d8d824b54682ea70ad2017072f1e9fa9b25b01c246cb51081ca55f8523490f)
(br 120
(k 8 13 0x578e8127a0367107f4bc64f4963105158320acd6bc7ee3b42f2c849e83695dcd79196857a54e8cb072e9d85e8fa97e442eee0d525a4b902e42d20d71f22028bbbf68ca05e7c923e6b107c849b1a70ae5bb10af0ad61731e3efca3d03ee0a1352431698f17cf07f42b8d892b64217bd09149a723cae126f6452c0b53469858f17772302c7a0dab82b0702f2b07db0560e465acb1081b3a5230a16698f110f)
(br 107
(k 7 10 0x2140536db56c368148c5c3c2ff04722da3489647721248cffa3fa168b9e81fd850645f1e0fe9e8da851b41c9623cb9e5419a96ad86597ccbcd06860963eea6230708cb45e2401c3c25c485cd4b30fdd2c2cd2a607db9c96355cf126a6913f664ff38583fb43d0f644db1e8d69f34af892e2f7387b234e3fa4487a6a7507a585f23e81c7d2ddb172377)
(k 7 12 0x46126908d2401e2f1fd09232d3d0ba693d658b6854917422449224b7712eee2fda3685c0bc282e915b49232daf00e2ecb02c849182f231fd3d25e240fbb9e241e07f682f17c8fea448ddc44f6817cbb9795efe29723172d0507ee0fdc1e233a03fb624912247a3fa0df3c3d57d28127dbd17232d2b0174b4d02f043200a298cc49a8fdc24d78f45e8fe9b4771789232d8f)))))))
(br 154
(br 188
(br 147
(k 6 11 0x12e80b8fb9dc14dbda052021fc9f8c83c48358c83d0815732ea8c2b87ea7771907dd092b661024a2bd0fb057bba489ef8be29ddfb5cc3bf68cf6b0fd842911090123)
(br 122
(k 7 11 0x1740f12a102f6200f620fea1edce82f1212e020743770b1ec02bc9382700387ce86ee04dcee87e010390c590281780aca181d74471cc2c430109690e616c10f67a2e4f47c088f8594d77010923)
(k 8 12 0x34b7416057b10b896e838075d04807330b4b1725715ceef2175d1baba09c2cac21ae82c5c9dd2c1e2450838b9980bbd8482f5e1580e2795a12762e16dd00edf62f983f55b8581dbec5c569c80e2e3ef12da6203a7eba0c8388c0e86f36aba7ae802120c347558dab8cb4833420c846193b0243f2e6064ac830c8275725cba78089700d88641c2c940bcfc640eebe4a43010b07e074f6d46417430521e9ff8084918435707e32e604903160a27f23fabe1fc806eb63f47dceede8602144ee021c872da2b46d423fa26a845b1b1719076949)))
(br 176
(br 212
(br 147
(k 6 9 0xc9409021f67a3cd79da3573081091107947af0127947289ed2830848610f1793d1f70267964984f413af7701)
(br 174
(k 6 10 0x1d772509002d217fb6d5d7a002364b4a074ccdf1d83b00f0ed92925dc7f44901601288d8ad2d809c928fb8a1272bc3d2880d295e15f3e1782e04247c69017713)
(br 120
(k 6 9 0x8104aef560b894042d3c4905d3c175e801b911125dcacd4058981601491905c17bd0747aa11f70263e3b04c04441b6225aafc817023e01137709)
(k 8 12 0xd20262058c43505afc86a0b819f07f5721708e023ee00d2892064e4940e8f6e44c441d8c876123e203eda853107c4c1fb3047c4ba78646d424b0200135b507e7cfe49f07e432357303f24a02ee1a87c1a89808881fb07e49e2b013113d824b036e7e03eda77024f23ee07e466bfe0db6803021f1173107e407c7dc73770f9350487c4024f5423ee16cd412ee1993c0898125f9497b07e1601608d20b0fd24642b9786d2484e0c010fdc9587601253c9a83b0ffc04018125204770113098b))))
(br 220
(br 147
(k 6 10 0x131369a1597afe856350fb2e45c95c3ecf457dd04ebc741aca55ca22897e87f4b903652aeda0aee41bd7bb898153d1928f5e3651d46351ac35739d15ce635291b1701)
(k 8 14 0x182090e6011d8fe9262e1f8ec0f10fd6c0604d4c10b20fc3c67422021207e401430b1021e640db8165921ad80169b519022b57b0227b2613562609eace6198364a0207dcf269011d83500958d2664992af88e61dcac664992808798fe84b87ce47dc048fdc8933504abb69820904f2e1e946942b07a12d3720587a12ee02260f43cd5e579d816499a9cc2b1ca24049c350ec246c41a783d8309002ae69ad1f173110a10cac6c64b50495a863a1fb06b169301e6528602921d82440ab42c6a09434b))
(br 228
(br 52
(k 7 11 0x142028b5cc361dc947c0b55cfe40414abb742d396d07e41f044076c0a444049d1826a5260864493516deb9ad817c2ebfb7ae64485c04190227a123f8626048b42d5fd0d4121f696248921f61fb04b7204ab89f2509bb84a0489888f83f235168a4350c13ff3529110622d811243f22d5fbd732c416ab924f42b926e42f120b7ac52ee2041ff9e848315f9352911010f3)
(k 8 12 0x91685a0911b907694491bc49e333503a4a122d77035002b61252e95705aaedda56d0af1b4ff00b2b1b2fd03d0046d7ccac0056d5e521222214ad420c8b46caf1d0f4a2034a0ac64970ca798207e6742c9c08fce5a09af1d056af1e848f84fe1abc3788e7b75ee1e73a1bc44f15e368b2be70beb0241e604d79480bb8982d24ed82d1be905a361f4ff09c04ab4fc0b049250c5a374a04f1b9fda509c0916c1b788b73b03f36e3e0b7ac52020d8b6bf9c430fc8264b0913f3a2920c3d93bd3506a29012ddb7717))
(k 7 10 0xb108d584e77086661f928b44404eb5c84415a2d1b27571d602723eeda0fe7c6a31069eb1f70b42516f5bb808bd2f42c6a62762e0f47dcee3b87d832d2348d37a1b9a5df7c07b562212058d211ab191f13))))
(br 184
(br 122
(br 46
(k 7 10 0xd206db92b0b02c647c07d4d4d23202c6b3b26058c129350f902cb107a3ea326a69a77300cc5dc8f9dc356e8163987d4d6764c1ab780f335b110216589aa587735290f9019b91f1e4811fb4a386919770ac7a3a53c812b0b6ec9d38086615859123234b764c3e4e90c29197707)
(k 8 11 0x3743f4e70bdc3f5dc34d2879e70d41b0b0fd770bdc0ebd89e191b69b95f10168d87e8428746c3f47d40d87eeed28430b1a816c6cd4647d4004f43a124d89329015195eedc86e8082ee405c981f0b51a181f28c6cd4158d858cf384f1b0e83a3e1faee1f203a36d225d3ec0579dd0010320f4e36d23040e010502c0257bb4a09e191b6903a9f624d7ccaf76e401017cea5431a4642b1ce852b0b937727))
(br 92
(k 7 11 0x7601e742b57d413c3a7e4abe64eaed21beee6240bad21d87cd66c2d238ca680ae0d245a1581fb94d25350639e9d0ac9e4913c969da404216b45cc4a78acc4b7458320ff936b41c942ce402cec0e09e74092901310cd24070572647012ddd)
(k 8 13 0x3b1ba866ec99ba24cd4a43e40b10d266a5ee0201e844901cb77412d881deba766c250193004390e47d4b464d403999242b9dc1dab9c8ca4c942e9c690f835250d2329250b74b5cc1dd5ca2dd1399857146e62494dd2d011364d8f2165ee76138e54624cdd0f33529224f2390cf753d41290c2c168a90c25b1499a97b80b78c1790040e660392f19b483807064d4cc0524dd2d0645d0747202004e465a54224d444293c9d5c1ce5d3d5a72164b4e3ee00f12ba095084992808120e162c47793011dc153910a2ab18907354b)))
(k 8 14 0x4c2ea10012535390013f126ec4012901f602de6a04cfc56203ec05bdae24378a7a400b78265313ba066523224ca405a4dda51bc0b4dc04325200802ae004a45cbdc2d0b66d821a61d3e0d4bc66521ab08c81bb79681925696e80d3bb834a8d3603e49898251a6cb5ac22ce4d4d2348d28e2612a242e01d2657ba693105c6a5a027e204e6ec41a51d0416b590e8c15e3ad65b3608e5b123ba244a1c857478924ddcb4d479199b427ba69016fcfed))))
(br 166
(br 122
(br 82
(k 7 10 0x3d0369f6f7206d3e5c052140a4e1f014974f1b7b33c04c19cc024606c04058646c3f7b1a0042452848fe8d54d0c05e0a7a02024f47c14c9202410f0a602414f002ca01f7b565cf23191b9319400a7a948291f70a5dcb12d40f657f90a75f3c0127bd391805605ab0f01b73284f05198461e49b55307)
(br 70
(br 91
(k 7 10 0xac13160be6f69a07a182564065ed64740cac8331622c6f37b65091f13c97057023316048a247193f13c1e1bcc8d1a1bcd7c46f3df111943043114f044ca3326360861e0ca4c408894e953c6c1924c329f1624c32413d8889f64613ec8cda93530921)
(k 8 13 0x9a3e7b368074d011195b3b4430380fc2218880a68fc581b432683224d0604ab009cc944124c44026ab71e00ebb2e6601edcf66d13458888c80cdb9b43c4d066dc6c7e2c070dcba7820c9878652e0f81db419032e600f1b1f708ed8384087a4a5c205240e1e36036201e620e016b0b783022be64ff4d1b135dc7e2cac078d809231ec36029a22ebc13fc7dec3db45d9722cb22d87802471b191d))
(br 76
(k 8 14 0x218015b9b8bb2e36cf47e49122368e36d3d4a4db17c87a59916505b2c9dc88bfb74e327f216464195f10a320e036970b0f281b701a743a500fc583f0a3fe8d95c880fc5958ba191d2f993174008247f46a1983d650c15808240497474565f201201dd2b91935312e0200926254587a483e24ed41d07564fc0143cf0027e09c3cc02865fa719017ca6b3b67a0207acb222f96d9164e3e12079ac076ac51a70f1f0723)
(k 8 13 0x322f12e429301650520e03c0452434e0644f49884078d8380b2e780eac8c84e1200a181fd1904908320f87838322181e0e022c8657c1f1457c0e409087a1f4309a72305985270b2071087544970ac6c9c7dc0d93887a40ccb8a23a9312ea203c6c1926c2938380d8793944853d442a5cb70757cc42b6a24ba144ba7820a382d7c1f0702d0c3c10d351c1f0125c2c646c9e9c441e83c7f44e0f574038290c3c216d13f685b0f0141d093d5153))))
(br 157
(br 82
(k 7 11 0x128151dedeb614499265e61225010150f1586e01ad350165a8cd69f8a628ed59453019308c56a980a18d80554c4ab6850487942661e87b72578f50b069e4235ca433006b414a2535422d41f1012b006b46c64588097a6be7da8a43c8c2301e461aa249a0f1c26a36336a06d42732b97a6a32520d855f09185362150f015307)
(br 74
(k 8 12 0xf00f21cf05672568d86a1e3ee084a446c41b03a3ee0d90852db9e1469c1b210071f5296d115d1441ec3fdcc11d3838fb81e437a17ccbea6d10888437a036323ee00b7801f6c45b4420794fb63ee53620fa9954ebd01d1b2114e1f56100edfe1f5296d115d5701e1913485488ca5c3fef40576ff29a7195d770943a28426de90b069107467831fd1b192b2783a851b50a0e2163c8404918e648888b5c90491de85201b18b0fa5)
(k 7 12 0x574a0654c3fb7207246ee2c69d1a1ca987f6e404528c819d3918197752a98fe9b41d9c331e94a3d0f11261e3628ef4225e9263e25f232e54aa62fa4d94741b87a46ee17e86c3d9713edee41da5a708b250f101e460e078dc887aad1167a5fa03c8c1c2da4c3c6c3bd6a4c747f43d06c4f3db92151)))
(br 177
(br 82
(k 6 10 0x3e214100e61f5b2848c9926439dcf0daf62121d3b78a4045ebd86628c6c7a1edca790c688621a7b8564feb021eb0f4101b26ab93c33c6e042b1f50f010712643010a41c29210923)
(k 8 17 0x9469bc07eb5a1faadcace5b40f2102f90c6c3e3cda27a840dc78790d2802ae9fca446fed11bb816175bc520200e8d92a1694ebb1a71d67f258984b1eba79103c8405f5810fae9c2c27a948083b6888da36db963160790c68214f0213680f58428214a9c1c3c03884a4248d5c9c1eb68db237725d1e330cc7f6e59c0cc8c04ca528ba136e6c54a2204bac8e9c9321404918793c94073391294208780e0109231fd04f6f93d03e1d278d8124f3db92151))
(br 117
(br 202
(k 5 9 0xbe8b1bb96701e4219e02ba5e8b96d4b8fb85ab9dc9c10a99260bed17)
(br 197
(k 7 13 0x3b84f0e89f6e7e2149e33160769407d28fe83c878a83327a169c66457d5c0e8d81d0fa525c52c18ba3a360e87ab909381e568d83fa775280b389e730e8045d52d384f1b13c2fad0108bb94d136b45c8da78fc88661d0370a1d573b8010fa51fd03a36a521510974f0dc035a7e06d4e4c06b06369e07ea5f26b90f2117)
(k 7 13 0x7d34b72b6d03c844787d29dc0b13c6c1e05d89466e75842124613ce44f0e8d8cc07c47ac2c11a305f0110b0a98cab939623ba947f4dace328fd6207464930901004a6428248cb1024043ce441d296c44d1dd4a3a023fa11d381d1b5290a88012306e13c6c6404fc010054c058f82b278d80f6c98021d6ca02008ab4f55329ed070831b4f2117)))
(k 7 10 0x443a2c8092e910fe9b467770b127a736ab837651494c5c1c0a583294746d5c3302d09380265c16843d06f307dc356fbb73d4f1bb95102475048281e07dfb4a60b261e8a6360f46ee48507dc85a51b834f1721)))))
(br 94
(br 184
(br 102
(k 7 11 0x4fa59503a4e13e84850f9501fa1d03c97a1e7a302453fc546c3c12a5ccc7b432a3e65fe13c1e1605f5e533a116c3ca403e94b93d6f1067420177a361f0f2761067423d2e40746e949c3e8c8c12a78fdc13a5c2774ca99d089e0e9040b519067c24f47380598a7e96546c8501f71bbf78306c741595270f3b)
(br 92
(k 7 12 0x1ba0eab4ad911b15a3610a4a163e726ed1836dd01e361f391821c86c0fd930903d1cb287889e3616078398b2cef9c3ac775a4a3f700b930c41cec5287de14eb2680e0275858d918784f02e1494419faadcac5c9fa80f1f203ee520e9a0b0f390661e2bdd27)
(br 62
(br 74
(k 7 11 0x3c7ee5fe658db9301f4f4a1fb97f805c997bafa929d8192b0bea4b5a3f70cc1f72faa94ae842f70bdc24d187c8798b98b0b64a30968d8ada585a70f232854a2e82cdc323f703c2d5c9585b2dcae0c94f2216943f5a4603dbc05928b7ae4ddc2b69c3fa9fc485b7af16f10b5e2c2952ff0759fc8cbf98957fb14fd77f76e2fcdbc85eb155f31b6e5955f589)
(k 7 11 0x6c66cb01f3f91915a160fa504aada7230e40a88c1c3f0a296b51e1183cb46f9d8406f9ddc760b46c3e47461996d0a1e9dc25390f101e4a3e1693c4a27842f296d7d43e4c6d4439477120e02d83878a858d39d8c92837df38190f5f5892d1b95))
(br 182
(k 7 11 0x930f9dd04a0203918ee3b8e5940ac1f1e004174e4aefb726c21c88c07c78cf6c351180b0f8f01ccd942843e5dc095b812cbbb47ce1181993edcb60e1f2027740f0491b2a880f0cf6c7d4078995)
(br 52
(k 8 13 0x3a010f948e41f0cc012ddbe72942de7a30f43d1b023490f6e8e819251f51126191cceb010b250d6e6012d0d40f11b76941194d8a49382b0b06d7477336581f529064467207b0a922d1dccf9d84129182d3d0fbb84a72129bae20ec2d2a88460f9babbd60084a330cd08fdc93134e43ea1e05a330701dd291263ea03c7c8d84010581e12bd05b250bb10160f251f01e4aba764f4e1c8dd26a3126a3771c99677ce005248b094672e1615a761824b2fb617626b0947c65094ec25015d276f)
(k 8 11 0x5a237702cbea770174a464fd6064e542498643c7ee4985319cd8049f74a4094e6e41d0b4f41d49ed893251f7704a46dda50160782e4c7d42501f50f25a523276117403ae9985083e4c9c0f2ff1261649aebb81b0fa525659d83b4d1cae4a30fd0240105b4e6e936151bb84a3f737401399303e7fe0976c251f012ff1743e129b8fdc00e7cc9bb8331fb928025a389ba0f85935f5276f))))))
(br 178
(br 176
(k 8 12 0x21ed0159f809285825e84f484267c00fe12519bb8be37a0e024091f107a701e090d412ca0e21cf4b084bdb300b00928264c0480c58b17504962020f4e1081bc64c5ddc0790ded9817930240200f0ac41e9c7d41f9e8213da524c2e05e4c599a83f0bb8092102b35b50483dea9a486e299380fe87d9e8e892091e81342421af6a09e110253daa9de8a753d90641ed60e0520e33ca42785b238464d90704a98360f054127b02598b309cf6b012d)
(br 188
(br 161
(k 6 9 0x14b042be065e405240abb133014b0713c0f5f311dc07d925c323e20857f522be066240fa5d3c567277012524c4207ce4ee892509)
(k 8 13 0x84012d3503f16cd821bd146c57c3cbd2f4e40b8fbaf6242f8c97a0fd8047d64ddcd5243113c940743dbada009435a4fb73f06a3ba75f06a920766c0ecd879883b0f2593108b5740662c004d41e73264a22c5e8fac99a9261e92211b26b731ac04b424190324f490642a5a0b45433126a1993c3b19a102a5a33dd0279cb76c5b44f1240fab7885d2cfd44b8112c4337261683ee896e82e3ea962a2d524d63b190f07))
(k 7 12 0x569a8458945a7213c67cf1219eea7a816dda528405928b4e4a706b01e74b890cf773c17b8c8020b6f06f9e1a82ecd2c350432b12c188607ad4985d3bbf68278f6942c2d28484491684fa107908fa97f81285c58970b213b03e3ee128b73c1da7cdec48922ddd8d)))
(k 7 13 0x3b43b076a1252376cfb2c2fb7825a1c48e5d62e17e243e72a09e4a46a22f493cf094010f8bad391a34ec2c08eb41e629f00f923514b071120f50b78225349c3ab213c28723561624764a0a47d476433e468ecc403c494421954b5d03ea06d457d4c374a697b45e97fa25bb1a079b40f2100f27c19081c5c8b03802a62b41b06e143c3d4f1f75f512349)))
(br 178
(br 76
(br 147
(k 7 12 0x8481c3c0c83853b38ca4cde026a24d2c00d392c7d4016fdd1ac5385c643c03da0079eb29cc0212078382801391bc7740117930791d0a23a53838fa87947926b01fdecd3838be2291b3c2730f3013519530122e53925cc0febc8e8f21ad9e530f30392fd6d87ade2032048f997e9ec88fad3b382b254b9e5262e02072ce7f24b08951d9113b2a74e0ccfdda490243c0f01170723)
(br 157
(k 7 13 0xd41a942320f0723085ad0b24c3dba0461e0f7b4a279165083999261fca0e87ec350783ae9164580967590f105ffb96d80907d288633220167288d8740beb4d47ecf41799581e0b8508646022180326360781a8c9593c01ad1985e850f230717)
(k 7 11 0x3b360b5d1261e00838790e83d0c17935d4b16e3f00564a1051892d74165385c0059cfe42e02c646705a79f112a22e80ad6ce118ba5839981180c58010f9313c1e538057c0bc043e4d74470cebf4e320067c7f20788e9c350783505ca21f66a7234b070dc2308cfc045325e9d7c0ca5c062c538c812460e10ade272768564b0117930b25)))
(br 176
(k 7 12 0x3514242250d4158ea4f2b52e567e024a160161e2970168484267c1f10824078f8acc090786a096510e783a5820cf43c473158d8088403c73c0424054039f1200a2aea2b0f50839694a218898510c049c1ac990c0129968d8151786c3ca109c531b0fe1064020087d88395e579264ff7387dc6c3c278fa9e90e7804878cc1edca79089635c3c7c4288785f1b5355307bd49)
(k 8 14 0x927a6a0b4668403a4c7dd7a161081267f3361262a67610416017fd001b72b004b4078381e420043d425b0613c2e5c7dc126975f11d8d87c1aa493af980e21bd0b4058ba7f6e93168d81c970150bce42df64b8936e0d46cb45090a2b06972100f2d3f9049010fb10b492320e3eea6720081c0583a7a82d4100e4a2d01cf02c860646cb6340b0021656a5d74127e009681bec252cfe4058d406c44919075389)))
(k 0 0 0x0)))))))
(br 97
(br 174
(br 131
(br 155
(k 8 12 0x7c149081a80e94849c00c7e4403248fe8258d00c3f7242455105edd8da08018d8fbb89b481322938740befc7f27610764e89a08890845511d45897fb6d1a0869a4e01df8d88898f87a83e185348b27a727d4e1f91092a228865eb1da8c9dfc26a98f2fe24a88a77f27611fd07c13b48430b51889da28296b0fe22889d8e2c3ce08852ff2a08b72d205bf9389f3b1193eff4642ae1784b3e1ae84b4535095c269297a486a11cd48611411355)
(br 161
(k 7 13 0xd2552316f03421b05751a180c2aab87d358d0a62018bcc362350846030da14612a8fccbdcbf47901f3f6308cbcc791b3ff3aa68960f512c08c852496ae223f3a3350aa084aae20da8abc9c585b7909b4255919784d752048c7c947901eb7e1c577cec20895e8c840d8193816e05bc0dec90c44b10fe2b7276f750f51305)
(br 157
(k 6 10 0x5523040ad87aaac980a88a0484aa2142f11197ea8c84d43a8a968272a8f88a25593006c41089c3d416ecaa91929784608a9bce085fe8c0d8ea89564c102fea4255851557)
(k 8 12 0x6a230c90451eec5ea393847270029a6b3251eee944c141d44ef41317b028ad7263a8270545c0800a046de4008d9384e09dfc8e0177130042223513103690d4a1250030f5131f00cb2350de3f35fb50a1a08030100c1d9b11c71e728a58b225015fd1641d9b084031d4b09405ac127561d319b16404005fe542fd88e62fe76969a0180685b5054210f819a83f9f178a182a0325a3575d))))
(br 136
(k 6 10 0xe8a8e2018a8ba3a1fa02ae4f60fd03a41c0c740e968ad1abf381d7fb0979c0024a3a2a51804b4061fafa16801070395)
(br 166
(br 127
(k 7 11 0x79bf2e59c261e55d724e07e16bc213d07d1d038092e070b00411cf83a0262075ac0eaff91ca2621880c0a08f27d0aef24e6703a41b90472237d8fe8e28aaea20049d7e2f49e944c646c050def2fa08a36f24e2b882360f92a8814c020b07a71f701bbf7908d447f59c193981c7f010191bbf6d8164b8093b38006065c6d040b2040432631f1377)
(k 8 16 0x7570b03b89c9a08ccd42c8081955c2c0262224274d41130516459530a23fa590955c04823aba09abc084144cf7040def81bb54d134d432534020a820e81d1b990361f0eac818c9d34144d8541134704caa932cf4e464cc694c4ca8932aafe338216949a364e6701cbb1b138287c4d640149e8471264746d5c3f93aab8db5419f008d4e02ce867a19c37570a00247591355c82363a3384c6709d88fe0089be95a48df328ec520da849c1b51574519))
(br 161
(br 154
(k 7 12 0x791e624fe54a770ed4f7a3fa054fc432edea5912218013f5e81bb898aa1db784b4e0d5540e962046ae6018386a190d4333a895513110966cd39f812d38fe902191a8044c811aa5a7e83f23340804158992cd6bc408a5275dc4d666ae65880879918790270f323251f70ce56004c406f20021e6464a3fa4a804031b0f81c1f9554b0033f064062b0f30100c1c2505f2dbbb2b55137f)
(br 130
(k 4 5 0x1c6a662144a9232c1)
(k 8 15 0x144519031819380602018fc48031f770e23238818d8c151077a52b02b88ce2c1b003711b12ddc468c190960ca2888057912bfbb807330c825270381c483236d60549c3e0188a32362281aa58894f7a4503074d5706107edbde43c9e90df80a33036f2064e03a84c1259507c25a7258068aa21284a24cf9ed87e11c6df84e2100e5e1f028c102b98060f3e7b600c7c1f906c15cc0307bf110070287cbdcd4076260827790f8183600c9e2415bc4c3d43384c8a46ae8280a011341ccc3893432361354a6b67772b99)))
(br 121
(k 7 12 0x13b10709b07333500e0142a0e751ff045d9158399c38450a96215119783e482b26a4a0968663641c332682cd836d325e420a82ba2b93e453b061229384e5e0a991462f2b5721043ecb197815cb499c93f52f045db573ead9988a116644c147d2b0700a47130167c2f1ac258735014b611a1cbc1cb416998b62f3d495519)
(br 101
(k 6 10 0x2642d154e60fc04e6056bf696aafe11357d0ab3267004012b199aa4807c0c83220fa584c3d401044edf41d995d)
(k 8 13 0x2a82746fa0ab6bb20bc94b3563e9550c672d490f2320bc843d4128caa89613249cc13550ec0260805ccaafe3c92c2741fbd2aa2622fa6a0ce5a0e09826fa32198047d2a8ca48114fe0266228c8386f2580a261ea04c9622fa2f88a47f4b575d6b0cc2b8285705415d019cb69c154b0988cd801d3b080838962382602fe11cfe9613237d1f455022cf227f20797f613e8087caa1e600d2a3b338881f01c0d5d869c08eaa017f7d13193589)))))))
(br 188
(br 154
(br 147
(k 7 12 0x5e0821aaa0767891e42e0baa81dc04aa9fbda04eee02550d8902e3c94434040d55af231723a02af3da025e203b36e6159af0614a747eee02068574d1507dd03f5e9395e0bcfc5233daaa02b7f610d63f875b1907a1)
(br 163
(k 8 14 0x6e8bb26828b83f25e09a049bb500cc6241f9019280ed1a6e04a100c2cc402c05375602c9604014dda876018598f5834da8c534b5068bc40d693d0c6bd42094627616beec6188ec310b508319bdd2041f0edab4bd8058f84a0206008fc8590dabda45e23c82a0d63dd1d3f07ec0b6e8bc68c620cfb518ee948dd1d019f808031f1bc323a164341b030980b4a18e21d21c2a1300d258a8295666d71226d340fd8cf29b0d1d00d010366d34cf7418c2e2a2f0510c4bc933a107)
(k 8 15 0x1a40e0c63f3e430144a021131f60ff9f84dab2db48081ff9530cf83858af31519a4550bc10e25aa08680eb5030076a4a00f0e231707e4e83894070e218948c348b038969c2180c4a4636161f9e42a559282e0bd587e619f10d6a920732fd0f8b9e41755b50d231e41e5dcb521a8868863fa10efc63db6d67006b58b00cfc862ed27a01d9c251702e0193928e71f7676d1e41b270070e018a8587316dfe60455eb2142f2149ed4b67e432310a7e430fd0e29214541dac36245e20055b0fcac861a76014861aaa648ac5b0b62e0a2b0d07a119)))
(br 149
(br 166
(k 8 14 0x24d34642964cf61a499ec4c3c50adb24210437a3686c5e4c3c498d80b8ffd086c8574275d818853a8783d078081c5c084205c10d2dd828980ac9a2e0a023ade88a0d6b9300890c2c9874930bd76420aba24d242a97a372615b3868c80c8dc98ba192ec3c8405c4eec14192ec6713a683c062c0ed4131f902a26386ac3409c144c2b0d5f70641502898550f15614561af607c1a05138b028d2c28acbb050f4e117358cd08548409828358922ef6aa0456c5727e9614843c552944c29172b9335)
(br 163
(k 7 12 0x1e0c83c3a03c843a3e33ea0fd8743fd420e81d0fab5927c1d2c83a0f19dbcc6d7c46e888bc42f11b2fd43126426a0bc4843a5a33821b51a8b45c1dc9a3e1b172849c5d8db2f32fa1210f525cc6ae2f105)
(k 8 12 0x6105b211ae8445547e6047261e1548c5e25a154f431908040bd0aa9682e2f12b05519a1044ab261e6a921f98521311ed13e9a8704d1755750ea0a9f0087505008c2119f3103085879f155d40887c935575351270a126aac60575810635575430f0fc85819c8cb41e4482b351904d5ec4b39683b075ddec3dad548908c0c352248cb409c4cd42b4483c8d54440f113b20f15401672b350cf120eee8018100c01d7b301f66bdd9232d610d)))
(br 134
(k 1 1 0x5d)
(br 114
(br 166
(k 8 12 0x3ae86a3d0d78b0d2309c7a2a32608277719154032a80b0307a71f712406da003711b00a9a93dcc480351056e6032777190d304361f00c1c4c440fc0db51b1906d0300c34647c495500c3501a6a0389330d45ff2681815da956d75b0d1c43e20636320e520a83f239f2481af0a18ee0a3b99806a4e32d6ee561a305646b296c4d44c2e41d344e3d0d81b4581d4402c348c3fe4e01ccc074d13770301)
(br 130
(k 7 10 0xd190701c77448617705ebce708c49686918fdc0558c19173d0561b5e1b44417065b4a46d230cc248688c640b8c948b90d117189350fe11bb99812c6ae3123ee2242e96fe01c7e9f3377d90bc4a08f6cac2f129e8da23034b94b7189110b)
(k 8 12 0xd94d070460e566a01c157402fd0f323010d002463f7072d02c03966443669c1c7f4d940acc2fdab0d230f5b229364708087995607dec86918711f52f5b2474e6a3202c7dc0a9a86a0fc0c042c0bdb7f07b4a03bf918124d41c54e201c3f010b7f8902d1a9583802bbba01c1183959a807055d32c0d012d01c0bb31e47f41e405b24629351977170063e11806e2362e86c01858f817150892c150c92dac6112c442c04d2d01c8d3b09183c481867c96662d846154d2d07dd57)))
(br 109
(br 184
(k 7 11 0x1eaa806289182885818ff874210ae32aa3a97401c58844506b18ca887928032ec3c840f5707ee1eaa2a0a88a0b27e1ac63a12d477e510687ee83bb48180320403029aad85806ba134b616aa690f13)
(br 194
(k 7 10 0x3042b8a9a41c0b8ae171b6908517890b60a1e3d1fb8a8aa1ab08368b81836aed24a32226fcdd75375dc079df0c0f6eba81edd6f0f508bbaae01c868a03c4d64c13506cee03c8427725c86c1eaf17030da4a0b912276f3681912274557695d)
(k 8 14 0x659a83c02b783ac2570634d1501806571d69042d20eab87c43d74690551095d843c1d0421e06d24a214af12042b60a630f0d22e7a2a321f9bb42244632c21a218143f7218ea3ab1a681085ecc946a055b0f0fdc212502818581c04dec4ede0281d84dd1843d5d74172884c0340c5ca201c0c4e940787434062bc1d7703137b09b723501806fea50740a03772709a6100c5e441f90e80c9c0351576901)))
(br 179
(k 8 13 0xaa2683c4d07dd814b49eb741e5e2e0060ec2690c2ee268bf3830df8d2375be44435dc4e17885faeea513869dd1a4d406522e3fe1a434775d85c2c3de45dbc85e2422703d543f52d8ba75348b61fb61fa922b67a0fd49e242e87f98cea3483a68b8a85d1d6c46eaeb78917b1d45f20fbb138887a95402c0c6a2e0dd2b48980e0782c6c8917880b030f250234d0bb7e3a36168777409aa551b116c9a2e92145a4aa110d5842c1d03c45b268d877843b8ecd86222ba1f2605c0a038901707330282e5bba16c940a2d0f1557)
(k 7 14 0x34c20e1eb766581a610777791c40469b3619364061615615183ab803c3d455ec5083c3d6ec847700d89790f5112f2ae4e1081c1084322f601fb6426d9bb6a0f760da249c3d44c2bbf83687a84b4d40b49c8c344d8ac272fa144838320cb222719356955)))))))
(br 181
(br 165
(br 155
(k 8 14 0x8c2a1c515125208da43a0520a4fd502cad23b4511ab82a2a8fc49f61d964912560a020c2bd892d002ee5eaa85ee7dab4a64359cfa03b467d17a5e69015e63d4fcc295e9697a6f510a056f50d2672fd02a647c48c2f42c7c50e7f65ea7c8348d846ee8967365be1e68c477a1dd129ebd615d982eb82d80407cb38175c6da410df53d624a434149f881509c28f82a509c42b460d149129913054511)
(k 8 13 0x10e5e0092c0105e2294dd7451508bba3aba02a1d05e2d2d51a59c1d0aaba680bf980b9f1a81fa85bb86a36023fe01b1bcd931222e216cb0503142451197850e4828761d96047122b1927529052f0e80968aa2ac4806d22ba2803892b81ff03777902fba0885cab127703fb88a7eb2a2b122e4a43a228aeeab8080b87f8174b07e465ab6119dcaf74308082a80a5bf813068092a5b2aa5888ee750fcb48e259c0692c449f7f7d33))
(br 163
(br 144
(k 1 1 0x5)
(br 179
(k 6 8 0x410e83c1d15c3eac3300c3c07ab9f474fc0a83c0c0fc3d5cfa3a4a0d21fe590c9d6d41411d6c1e24d3f1f9)
(br 109
(k 7 12 0x3d643f8ba248a2cb48284b0f0cb3e1a6751466d421a6d46c16f09625ba9467b13b787a8c189574cbf844ba912de1ea44b083f2dd9910c3ea1fb2821dcdea643e4b5304fc879ed28a52518961892f3c0fc8b89512defefa2bc0c5b0f1147407ac95e2f4483b3eb0a3e27108e7f8209b265914629dd09ddb489a0aa1c48285589835a45e25c49821d257d11)
(k 7 10 0x4d3273ab8323604edcf64e7610a2a09c3d4be848419672bcd20a496fe06889dbe88502bd81585114150c031e8179308a0a034300c8abb2696b28d8032d03d3ea9f0430f83a18517617997d08bc41484af0790c4ca1ac845af2d1d41))))
(br 161
(k 7 13 0x1f8afbc38088262430310c812501f033aa183e15dc576272ed6c8604143ac58ea860760aea628216c148116d5c94043c0f81a140777a15b982888223ad661a46fa01bb20a02bae0ab622ddc3656030210a3e1f983be708dcc34144406888730d237d431903d55026760a221544446fa411f9)
(br 155
(br 162
(k 8 13 0x12f021b494acc7d1421ce85e25234b38d2831a3b8d90f63dc0f43b5061ebb5b3086d2523e1325b66820f402ee219cc3f016903f4d4290ddc0f6d50ef5540199670fc3f0f31ced439c090c1ea1da83e6745516a617701eb1554366fa462a99c29658b523550511c8113e47b5f135292048c7c1a8f9548e32cc33b3503f86d2522a9187ee3aca4d4252d2245267b39f809f882d016dfe57e4debd6026a523b8bc68c3f1ae7e1f21fd991b9912690bc68c1f448bc4993b02fddebadaee69ea02ccb494899511ccdeabe2a303d0f973d7234311)
(k 8 12 0x221290040107fe5b1ea1ffb5c3cc6ba18e6bee8e52fec20614c8fa39483090a3a0c6801132a207d443cca4fcc0798fec0fc9fdb9c383f8701328fa014050f3870ad041eab3a015540517b9804993f908205556580444b3b98799496888261f9b984ca1a39db2c57210fdc5e21e4bc55c042b9dd853222888bc47cce508bc5f68c5ab28ae0fa888807e2c7e302019f90c441f90c46351c10594e14c87c948fc8615984876a10ed6367c03e6f50c651ccca0290ef59e536a1023f65df33ca4b51fb3d5c04211396401da90c7c06c3e4db465157114569))
(br 166
(k 7 14 0x220288c042924d940200874ea4f9888b7f522cf410bc837760b020603243fdec444fc1908764e14793d846d2dd908715d90801f3b6277622ab260a10a26f613e623b26b23a8eb6a16c9bae75351d48303818b0f08a31051f941)
(k 8 13 0x579f9180968004ad041fc17f1760113162025a21e0889a8823783d6c44199003412d6104a9fc10499fdcd88d543f918096bef6843b5c02220d73d810088912c2062cceec208c35009f890c45543d040f1561ccb6701ded154e64736fa03c8403cbc8d54dd3766475041393e425a75dd139e19c4e7e25ee19ddc5e367da13e42f14497bc383c44f58fc443829f53c4a44433d9d543bd9b081e613c4fc4bdc3e229111441167c98561d777d23012d0d))))))
(br 216
(br 165
(br 127
(k 7 11 0x2bb48ae22519460067dc5d2ca70988be82216a2622fa5384c3e0983feae3a022b8aed231814ae2204c05464f94e6a011729c2622fa16363f7008bc8c861710a85be978838bebc80b7d1300496276a8351692e95014d5713417631f1589)
(k 8 13 0x1ba07fd93ba228580980b2775422584c2c44141f984c2c4984c2df409a68084d150554b09888282afa666a149bae250978c9890174b22ee8bc535422a0014d12c8b920bbaa1330c658a2936fa26cc69a3fba3aba02636d22667c7e611392428d87a83732262204d341b04d36143a3e285247e600bd213a36d36a2226fa320c24611417294db1dd1fb83f7610aec218dd2af4615e849c17d0aa88828325369a2a5e2097922a19a17d2d))
(br 163
(br 102
(k 6 10 0x1c4710eb4838814834ad27a2f1022df5b528a3a54c85c7dab5e0753e4a06cc6063e410f1762a04dd2270f54c978309be225fe698541a1)
(br 147
(k 0 0 0x0)
(br 120
(k 6 11 0x691f0310d878087c3aae01526828b8f8311446c3c27c043c755c288d80ba682a14af031f37475f5fc288d86205011bafa07ab8e9ba6e83aee263e221fb)
(br 75
(k 8 14 0x8e9b11c0b01edab2840aad9d42c3605a84960426c44ec0885a1c7cd40788b424e0780c6c0bfa2a9a0a03078f87ecdd348d23e29f1a5f476d4670ce0dabb483c041bccbfa169a1d0183c7cc4098068205be9384d050fc8080a9eabdf474dd0781e32078183d7107fc0b354d051f0fdafb8fa2b8fc813413740401250fcc694212d6cea161b00c96041d00534a107ab8160607c44fa96621f4ec7d14626223e6a1f226d463a07816063e1fb03c0f18e7a7cfac1013f)
(k 7 11 0x1309df40193a09d83f202da80fcb4b3815691ff7414c4041f91f443bf9490e9b11351377460c380682028ab483c7c3f603f2220a81e06ae0a80c190188be80982450441d696d0a85257308570f1102c7f14a242202d2063e1fb0039f05969037d0fc8081ec11fb73f)))))
(br 161
(br 93
(k 7 12 0x2014014dd93a826b189ace7dd90554d6341a087d4d4180959a8261384ff487a89888b61286a26223e3083523b11876455156c4553d2147c459c11c080149357d191764207a938c27500a6d811aad8f8754d24d5c2b3a8280893d93a8ea6a16dd605043c7d1f9)
(br 102
(k 6 8 0x2317032b8362b8d22e1e0a1261e6a1f917ea087ec17882835051907c07af4aec0f527050f01e631f2b8cb79050311)
(br 120
(k 6 10 0x146ae2200a0c570bb1be818614564afa3202ac7ca68b82ec2ae11013111b2aa087861170281b61572083e28c6d96ae222bc7c009883fe19351b7d03)
(br 75
(k 8 13 0x78aa3f20443c11751f47d1fd0792c08256120804a311be89f3b00a8c44d43e9d81511ec9f40f4f8bdd055432818f87d2b0131009c14443e042a889f47e4013a88d11844bf40f4d4100b9dc7fc134d9f1f033103e13246b13b04c4ede5eea3111ae174b518b12f751888e60bd791be9a87c8ea20806fa028923203c7c0cbccd43f26083c94751b29a1e03c9a3e0662bee1848c3687a9aaa2684d35031f110ac1e0200546fe2a804444d0c80c3f246fa1fb3f)
(k 7 12 0xf0101349cfc4040d7dc008221e7505811040f25fa1705030131046fa3f203d0400a6a8c44a302a134d518880246fa6a196227d191d409a4a22ea3e1e658044bf4940596ce0442692b0808f825d34441123017d0304d11553e8fc83d5508c3507e48d55f43f6006fa6a05cae0544446fa060f2501b73f)))))
(br 166
(br 149
(k 8 14 0x9985144aa276e8781b00988187a3f200e0403b51a8361504e7f3f911806dace621d407020e1014d133508d860ff3e814fd27d9451c303310f9027134d6eb0c1d4705685131901e4d31035f7631f40ac444c642b862abca09d287804ca30240808d9881c98061f90621e078f8bc40046c850f31035fd0f45e20d4640622098031146a8d289cbf48407c0807a9a0fd703319f0061f0f750517307e1c0c0d8f75cea338844e076a321ea04750f0fc83fbb8981808560f0288e3293358b)
(k 8 15 0xe85c17b10f00a6215efa46b101c1049d2898d8f4130fcc3d5289b98d444271161e28c8403170984711a76aca303e053a07bf4a2ac9f22ba87863458786c0c9ed4ab116276a4081f0e22c3c4d18c9c6ed40cb5730e7563fa39a9483f22ac4d646a0a2210f04c6e94ee06223e0d4034d0045d8c0081c596a18eac06027a0acb5036300e2c6d9c9f29ca71307e9ea5202052a71c3261584e067e263602fe1ce2c6709e9c7dc459e99c562d46b2639946027e36262227c1e67eb5237d19))
(br 168
(k 8 13 0xfc83d04923ea84110f190048260813197308d54731884a8e02fa6a10aa1004d5f464fc07a48fa09a2f3f7d3d04c920f92411005f44e24d4052ad0855110f19631046a07a48131104d04131f0926ace03e7b3e04d1c926aa17d198b03e41284a10260a1e552ff1119210040477e42c2142c2332a27411559c4d82e05e75345e46e62bc8d5429c52ee14c48c80626daf069a2a1ce0ca77723017d2d)
(br 157
(k 7 11 0x118c893410f05e2309f45e4682012d02e1e6704602fb46022f2088c762461e154f4563648d96013302a3b918096b38321b26646aa0985a2a04c641915111cc0b9796cb4d9332bcac8c05f46104461232109a5a1187aa81e2b014135)
(k 7 12 0x2a91832ed40373291f0aa012d410e6386d4e6025acec2002b989a6d5867012241e672241e82aa5a0f9f9b2c440c85382e525ac202126aa8296fe3a45215016092682154b54e131f98c88873018c8138957e0839d396273170116a3f4b0e6b6af17552d237d007991809680ee2e2113dab08f99c2104d64cb353387ee08c1ec36a351f1106a3e017d19a3)))))))
(br 202
(br 163
(br 144
(k 0 0 0x0)
(br 179
(k 7 12 0x823c8783e23a078744d0781e3ac6620f2ae3d1d04c4e01fafaf204eae7d3f631ddd06ea8e4c74061e64d355c3d64146ae362f11d03a934f926f2ae1e4a578fc82909b7e854134d1342a7a1b15c2a792f103fe8233176631387f96c54172290c570bc9886b5634ddd00c2788be5c150269e3bac687430b05)
(k 8 13 0xd405c0ad46bd634c984da1178968997f01e0b6177178a1a086ebda4c26d5b1cd809cbb5d0c13eeb185801939ae53b5cc4442d36fa15e4c8603086f20a0d4861e1177443a10527413b137ba2f134893dd24d640f117750c5a823a0bc7a1b0b00f50a644674352841e57113b2d4358d69178a09082e21f04d4874d9f4b54db04b533c1f27e4345290d505a406c86de776712ec540d58d04639b4d03f59631ddd0ae2231845f47b0876f343bb01113b798a836e20d8ff8d9314d63050b04e6108bb826270f50943163171343a63570f1f)))
(br 161
(br 135
(k 2 2 0x227d)
(br 131
(k 7 12 0x2ec133c8288626c598c18c5c06d20f5052716c3a87a8eac60af60a8037f46bcab8868b00369137b2055c235d4140d309a8066230a193a0803790c41b26b7516868210dd45718c9cfc40322d367c4d2d86c3163711f0431b13885e4488988b5b899385b27210f50915f89e049bb2030ae3e0bfc3d485d445908ae271f43630511)
(k 7 10 0x3b178828886305010c22e2f141086fe10d0287011355445f407a95407ab2c14d44422c4555f40ff640ab1ad8ae047d8705bdd0575013307b3fcf8612f70ba1a086a431d884350549a15cd5c58c7d9622188439dbf844d5f4794192e363f70ee4e0a9f884941a45c4c4379050103)))
(br 157
(k 6 9 0x208fa6f51f4a426410103f71484c2a026a66178a8cce0a8bc44d37a8a42a6a02154026a00ee82a5e2825a046c41d22d37942e2f10aada0d3b4d21193410f)
(br 166
(k 7 12 0x86b10103d324475ff1f44f76370211c27bb0300e7c49ce84e8f921ec13101e3e00b022e62c9c3c0dd4054983a8124c2f13b97e9263d25c6c5c14439881f0316061f90110e291f1d83e87de7827af0c0d3a34709261387dbe898c39d1f883e4bf2205f43ecc5fc040a8349c24cc45d5c02834059cc129653541)
(k 7 11 0x311f80a5a8dfc4990582aa1ba5b260326ec4414301113500f1f0fddba02ea051f487e8a80b0414a1a6c0282052ab36c120849949122a5a054b45682026afbda0221e824d81975c44d50453be88987111fb8221e0fa7e23ba2f1012d0d)))))
(br 195
(br 154
(br 176
(k 7 11 0x79010d07aa24580b486c83fbb8798095859a8aa45c4863baafc11265fa0f64c35eb1706c0c339e9460b1b9f0042f28c9816860bc5fa7a1b5fb284295390a3e553d0e21600cbf4de6a2362e1e8cc3b16c1f12b730b0cc4e1b10cf433770f69c062c346417abd5453bb80850abcbd541497e81e74e021aa32d)
(br 196
(k 7 14 0xc5a5540f9203cc7f6c2070072af59fda9c766a18316dd0fb355821aeb8fd3e7f6578fd3f4fda02ea1a71969870261fd39a841310da8220899243ec1908236074ed20210da4538ecd46218b4c585807458580b004fc0193038b9822080c59aa593e4fb7a80377870f55edd6d00d0e1d3f30930b5087ca58061913a3)
(br 184
(k 8 12 0xa787149a8c8d229c64066a0229c642c1a40c5a8229da4a70fca4d4657ec06652a719608f20692c6d0694c4809a813288cb041960948011960d3b485e2368342712098c40f306b24d4fecc14b1824a01c02ee5669a70b8b0164b0161f226ee038061d1487c978826d3461a46b8200e260d3fb007132f00e6a5669a70b1e43f0798987e61a89834a4069583506978aca40d79035a69c041f9a182602d0c8e1e61f2b3a3dd)
(k 6 11 0x610fd8dd34948eb350260d29dd178a7c89b005a4fc56200ac6773c06bb8518b835dd3b4260ee8bc6cc9f0c9008fba7a84eeed230403ba0640301776929a7ed))))
(br 184
(br 166
(br 149
(k 7 11 0xf227050fc8457903df00fd70542874289881b18272887c8060f95fb07e775ec028780a1b03210131b2e8281d42f081d0d09de87862af0537e13288d81c9982037cb2609e4a143c13038b)
(k 8 14 0x3a7c131f30b084211321c239d84c2f5d742709b04553c89c3f3a303ca51b1e898cb9982061c20fae0541c05466a02d74c10a7430d1f98362632e6609a8025d6085e21b19031f182ba0ac6c51a9d0d0a7a09e0b99820f8e23651a2cf464d429c510d107162632c1770367304228d99c4e2283732a2320061d1f19304a104e91472281e1d511b19df03e1e2f109122df99c030ea88c8511907858d97bafe8336706d4403278b1820f0ea88da4527dd0921e294ba1e21d0f89f754222bb8037124c3c031d1ba357))
(br 161
(k 8 13 0x2f151338999f08cc55467057233155b103e320f878696222ab81e050f507e64ec056141e3e15b3817890868ecce0a0bc484760ab0a322d878f8aa0d1da08077701b12aace5ee5facb03c42c9a0809ad878f879570689c7489c0d83c9f6c3d44c14051d4cc1e9184e57893b8cb3c581e07a087c2b12d5d9c6d962db99130012b35078683193ab815b1f38630fd3d89cc9d82ee81e244df23e60681e977e0a06c420a1f991f983f2331584b7907c1b5d9f0532c421f0f57a3)
(br 163
(k 5 9 0x28c82519a82298c546628c20b24ec3d484bc168413e453307050f8451d41dd)
(k 8 14 0x28413e4213730f504c7c1f570f0e957050f97883307d441fa33f3659a85e26701e2b0135490b41e3b917122ad0814a8cfe42518987a8131f550f19ed008d0d543d04cb00c5602002b6aa826a06bb0bb8091839eb81e0246825a1fb81e0acbdc2901ec2ca016ff770cf17126a2099546011ccd4ec1eb394e2d0f54c81e332240407e9fd9420f274897aa918bc464345080aee8fdd9c65d0875632b8752f0f5dd32e248765bb829a9987ee1fbb3968663f7054bc40c0d19cbf51619c34338697e81b166a0a9788fdc331785e450ff1156c2f2ba11907))))
(br 144
(k 1 1 0x5d)
(br 149
(br 166
(k 8 12 0x3d0a3263a0d9bebb08d443d8c0c07b131906a4d6c3cd40362ea5930f07a0ba7e4c3c47db847a7e20ff3519075ca2fd0f41e62070a1f91544e338ee4e5fa0aaec1b791703d567506c0d8c0372227631712e7727dd7b0290f170f9543ddf95c245edb4e22e372652ba44e1397e8bb293c89c5c8414c13041400a344c8700c980113c94288a22de87dd43c3d0b91f1dc9c4c3c6f3188736f3011b038b)
(k 6 10 0x11b187aa85ba80796917b43503cdd00c5dec036700cd728804b6cc8c3584178968fe0cc69842f130f68343d242d05e25090d8430a29d8d8163e1789082845dd1d5d))
(br 114
(k 8 12 0x6ebb4460083301492e836cb0085bf8363f705a925daf05e9183998b1232f00e66925ddd990fdc1df648c2c12dfccd255400624541903948fdc9b00e662d15438a7740ef66025a0186a004d6247ee660e00d650861a5faee553d1923610077f32d188c0db2a3401d7fc6c8c640d85e3377196080307232908c679fc683e170be255e019eb7c83da530406febe62761c52116321a03a73f8098b8f9b84c10323770169)
(k 8 14 0x383c7f34a6d74099e83c1e8a8be143f71d0bc4055a58c3c0c640705e25191b08c9baba01b031960f698246d252075cc0e80c65840b07ba8135b0e83d8206c1c0da405ba80a9a8385e2231961027920f146178d00dfc0d0980c8c0d84c677e946ec39ba460f0f45452ee8f43626f61a9481e00dfc078dd2c88360ac5c3d3d4ee4ed20a76a8c1fb83825d88785ba8dd1fb83b0962376c63444999ba56518155be528f65621efe01f6ff465e2923041e6207f2827ddb10f827dd4486c1e2e0c97881b1902b121b0703695701))))))
(br 163
(br 126
(k 7 10 0x31da8c6862d4103196336229a7d330cc31888ee8a1518623369a0a0e03f0f3311a6c444630fcb3826839983c63078eab8f2870ea664d1316c63044fe0e9a2a0a022687e8d235a41e13564862583b18e82a711360e1041686b5634d051f)
(k 8 15 0x1ff026c69a1862433b0bba18287e410a2a5183d4bc1486841130886821f0f1943110ef418de87c86243a715c3f5a8c487739e52410f651abb28086f95cce02ca0377c41a709ab2c12097b94f68013f0130dd580838ab018f90401f5813593ac0e74042bcc81407476a3ac136701317f06d46086d504030295cce031a134143a078c40a1f903d64044cab8639906b381e263e03c3a361786c148422e48ce134d05a818ff8c9c43a360e22d2234c24209a2a0efa0746c1505012f1))
(br 155
(br 154
(k 7 12 0x1d22d494745a90c23010d09b6a43132b073b5230318403d3802071311118008888cfc0e431b0b00707d89b481a710981a2aafdb6459389b488809e2c0e26ffda067176a3180d0a7e4304aaa012d2389023432b087da232da126c43a31842215072f1)
(br 149
(k 5 9 0x4c44c21fda268210e91abe20464c118b2fd028788d171788937a031bb569)
(br 114
(k 7 12 0x1699a4aa8862af3d4e0ec204c1c1a220d94fa191b082b4303f225589073431f81f6406218fbb88858fdc2191807031107c27af6a345c00c581c0e243895855868381ff388684d0c140ffda8a71107031b69)
(br 109
(k 7 12 0x1b691788fdc3f717880f0dd581c9943692900300c4618c9c4d346da45e23f7184ea04cc202aabaf683a01b1ac605752191613a358c0da43ed40134d434296a0636d204a6303070270a86162183a15072f11fb87ee2d9d46122cc6d2076a1a4cab513430f11)
(k 7 12 0x1280c74230b056247ee168a311072f10fdc09b4a2636d22f1112937902fa19902f0ffa10787a8bc484692c4cb1141f9cec65f080fb2bd611385a508fde7dca73978d1ab9123f701b22150f12210c8c9c3685541b0564d1b5901fa373205687421a6ec3c07895503c1da249c431a03d13da07c909b7e271b0f5131105)))))
(br 147
(k 7 13 0x1d401110d013556248d9c05b2fd3326aab38bc426b389b230d89b4dc30bf2417747ee220e17888c4c8022a99c4abc8d9c178f68340ae64abae46829200d010388ee808cd8e81c11012f126c3a19a844f86d7aa87f06c489f3faf01237d)
(br 131
(k 7 11 0x1d25694901f31d9218c631218760aea22c31634d00c863f700c955c633a828085808e45690575b50223a83641c598c4206d2260750b551103b92d3266202355110d006616304ec20ec141f8b11750b4341)
(k 8 14 0x10b022ce00452e3fc15348c08b385c487f119360ff85b24441458bf816221345c14ac57bb73246cfba0e00742332eb8dcf98b4a082685c8c7ee6605ccc2b99ccc36d20a9788fdc041c022363fe861f41ccc03fe0e3b86c2f119ddc1cbdc1ba343110507f31410fc620da8d968622128188ffb18dbecf80a08896fe0e33814051fb81c0d83928ffd380a750d2fe11071309a4a021979b3bb86da41b610706cee0a4602160600a588098b4811050bc1)))))))))))
(br 90
(br 136
(br 119
(br 95
(k 6 11 0x371906f162e81139d18c8da18be5d2506c3721473f28bc3c4e27ec636a962c078c08e78d518f8bd88a0fd5f09)
(br 81
(k 8 12 0x14c7d0135004a328e04d40b02d4651c09a87cbd837410586a3d198b00353092041bc0cf8591aa328d4c64194da8cec1905a8cae0c82445941f13783e34e0134efa720195aba204117b03090f013f0049b008481e163282d040ca6c16dea00a6c174e0482c3c08b2a0c091a2095d1448a08b81905c5f48190442fa401059c958ba4d8c8c2568885878f88227d534300407b281fa391979e6c3987d18042401879f42c4ba3922a60061e3d00e0424095d65415f)
(k 6 10 0x250c86e1897d140444d57652fc88c65fe79b1cc5f311f83e8c241f496dc865f12f860b0721605b1816be4a25d7cf60e42c3925f945e7e3163090f101)))
(br 149
(k 5 7 0x568090d466846c06e940c090245615978cd09082d17d68192b991d)
(br 154
(k 7 11 0x58640dc6a22e9c6de464ec018064d388031ff2c422e2b62fad0b071538889f50d9845aeb4641c330bcc0789c8d86a5f5a198395b2f25010b40e018572d9b0346e0381809280e28c64038b47ebfb3612808d802192fad1d)
(br 159
(k 8 12 0x8684f40d2b0beb66c034beb4569f90cbeca1c6846d2b01908da030beb41c2c0bcae640f64272563da10f63629d84220f5a3205f3256179281c858ff83f0f17484a725f5a0228d640595c0c94368d8711b7b02207190697d69465728c340bc84b41e90b88e617b58788cd0878375b28ca337570078b98c97d686e0897d1c59178c832d2c697c6f119b0723607c434bc04a51354aae7ba3991d)
(k 7 12 0x18ccc6599d08b2528e871995084a2d1f13301c1d0b65d1c2d02c1ff4eb4450f079102c0f2fdb69707ed6839cd88666ebe5e1d806332fc112ff4c85a4a3b460e836330b475e44b9980d8381876089968cdc7494040f00dc46606fce0b4dc0703a3251d5f57)))))
(br 154
(br 121
(k 7 12 0xc92801f3872955ed038c9684a2d6f0ed4602d1929550641fb40c92839ddc641d241dc641cb54c5c1b0b4153f94ccc1c049286a661b96aaa5832550b435850ec3e20660e52d6320d4ecaa070b110b40666e7554332e8b4bd4d8fcd70cc4a52d61984a336b9d19070218fc3c66c240493e6d743303f6b1ff9fc82b7b360380f4ebd61193b530d)
(br 161
(br 188
(k 8 13 0x18cfd84be1206049468b2f98c9c94009ad6d4719eda86620e69e29c3c6b424345f1a60dd69f8877a69849881861632f929d8861d9dc3404836635ada3305197569f87e861c83f6f7150903072dab10c81c84c589e7e1a03fe4d1383c65d7dcbe064a02158cc0d104c6b42a0c92aa8b36d1880a92a7ab4669639c725621d684fa59ca78695a71004540457a1a25c052c56242b27ccddc04cb85477250774f9f036120256ad390307)
(br 196
(k 7 11 0x1316072513e662504e7606de0319280cfef9cf276a31701c1598aa803d38f8b082b494063639a73b51b681b17568ac00d693d2485268ac0aaaa2c0e120032e45c0802c6365883a79284f219d81c0a9aaa9984a2197cec009f83fb6b9d8050c569d8057c6c0100424011f107034b)
(k 7 13 0x2a998940601ccc038c92d380aaa81ccc0aaa8b14f0483928c90f88381a582b50c12766207fe17d697b95a3ffa73b07716429fc09a88b330151c9da7c8771cc0d3928081c9593c539cd6c082b250e53c3315818f883868aadb0060bc4ae9bfad1b3b00f5a129595b72721d95aaa5695b036e02b5680868c53e4319d4315b72c612d3e42b40434979e9d07896d11)))
(br 171
(k 8 13 0xa7274da276cc354e7e44a74168e73db49b0086b5877224739e0b4e40d77a7016fed094128085a86d50871d97b8081b7800495ac011f54d6a84a331561454070fd81a580edaca4649607ece46b17bc4c38d3224a4cc19e7803771dd3c083b2f7006ee3ba76f010d001ad134ac4195dc9c80cc9b724e4f2b05f20205ee5fa01ca43e404777e20aad6c4b68884a198a70151c08b855ad1589d891cc0b6946054526625054b40546c5c0c05bc5795a6d128b415031b01054159280ce41c3f6578cc3315554b7f)
(k 7 11 0xba78cc0bae8017f370304f535d0030153090d09b55330830d1b9580d9d1fd2d54b4ad01ccc6087574be03a2b7f054452c1c941ba5803d6b68883256974398c83b6a98ad6ded2d0025a0c90c1980852320e0522d8e928096888ad00848644143025ad0fd4cc0439ce8c8382ad69781eaad270ac0e55672d530d896b))))
(br 112
(br 121
(k 8 12 0x152f041869790a081c978c84282b65a0bc2401232aee2048a93604424be325e360a8320c9c85a85152f07ad01912c5a2a5e0e0d5ed9605fedb3f52f0737330294ba5e1743044be6a32088a37f6527d360ad19d848d8197f1c45c0679d4b160c8a585091563052c2ae97e472485e63f531b788e2ec2c09a8a84f84b182a3672a962c64bc842594a7ca325bf8660b27e8c518686f3e4b2f1102e8abf8493e151b93e3214d8b18148ca485d151ba5857199f2f5f074f)
(br 141
(k 0 0 0x0)
(br 161
(br 81
(br 119
(k 7 13 0x5634391dd88350e67d1d7a771db783e29f07c53f2e04c833f02fe0fc865f6527ced741fd3fc547221904723e20a872069b0bfc732ebec22967c18d0c7c43bd2c0b98a2020a8bea5f317cc3fec8afdb65faf9879af67d4e594251c89fdb00dbc8bb113094c6cf087027e22a760788b101edb180672150711)
(k 7 11 0x2baf9282fcb8ff9c408ab9043197d84d60c98c4424540c3d9c801ced6c9aae18c44ae0a5113b917b0915006ce12276ae488913bbf7b09710d4372f81eaa5114310c5f151cada149f05dc472428a5114715092fad19c7720dd8a51101cd4825e17ccbe5e67091bd4d7b392b))
(k 7 12 0x199b812715f0e2124f04cbc442505e564f05cce2c4f21c265e1e202017ed6733550037f6700d7c4f09a2f330c61921ed80d3c4c33d68cc06e2220e024ac4b04fb11852f1cb0acf5a04fc588b1a79060f62f98b5b88a682688b38b74188a7b195ed82b2f024094f844ec0e9e1e2178564f5f0adec3d9580f131cf8c60f1074f112139))
(k 7 10 0x278269588978c12b032565e1e23d81783af856823d812075f017f01cce092782b67144be9e1943fca71483978c90a8205ab72f2b2880e760222360adec02447294f178caf82a2b116c616e4483bb2b4f032560ca785b07152f1121))))
(br 130
(br 121
(br 149
(k 7 11 0x48560ba874b0b3e04d59046150d743206444244c373080f855f0654c0bd683e35240906bb7cf5287886078acd54c0f01276420f425c4299ac2888684e93a227f5f0909a44a76150d740ac44d41105f50f3917f5f19234dc9d2754c2f0853f2f89110d2d)
(k 8 11 0xa878582591197105fe9610a1e2a318946644cc198792410c3d2d745d094861e160b444fe128b55c7f5987f915721192f07e5e04de9252f0a8250b02e5a32e35a0584a02efe5e5a32560c85a9f60225a32fee3a8b52c3a4843ec0b8c9483b11065fe441698d352d5cccdc48811212f15025ad2f09534250544c466c151282a1e8dc2a22261ac3c15389021e221a1609d212d068563d13111909))
(br 131
(br 114
(k 8 11 0x1b4710d8901c320dbd12c0d9da512c4b2ec856b9d0d770ccda528694a528697f8da04841b73f2150c3626340692e9416d28fa832218b436241392c35dfb40f4946406494192d2ff0325a064b57d676440f4942c89070122d8f997f80e662a960db0b2e81c945ab6da1fd8b69607a7f6059ff49f5c3fb299a8163f3945e5a2c4cc2fad1583a5c4868884b0705c1712ec4cc2c7ee2480b03ab8927b220f42c12074b092074b171505fa583f28db0b12c1d6c22d7cd121607176d7f)
(k 8 13 0x2512419a684ab60e2a04a2a961d43ab256c44541c154904c4a16128846407e9989406b2ff4b07330912ff5d0392848a98fa87ea72c2bfa48aabaf8113d92467b69c40be25b4e2221b5a14a25bf8456db4270ee94358082c443415cbc44649421094425fe16c8416d2c1c944415c2cc4214697d241717c22b610aba5bf8a8481a016a688b586ac811430c86b110d2b04597b6a48e21c5ed4c04fcb12da71110dad41))
(br 141
(k 0 0 0x0)
(br 161
(k 8 14 0x560b8428ff9585cf4b77487a17718905c174b06bb99817d3427f6d343ba51e86d278911091fc35034c53e22825626048710635b3d8889849e8cc540944825fa4e2154b5704b77716733082620a8177771350550d2404b68cc821508b093d05c12eee21b5a17eb40dc2a66b648c28ad5c0e27a230a2d90a7a0b92c1aee6602e9bd212c1aeee35a1995b3871ad1344225c9a19115f3d0925)
(k 7 11 0xb266012324171ad012e21925008f48ad65044c428cd24ba068c8f65f091502e132b0be3d158c928835a0649436ba41771371b61d9c26660b80ee91b61c1906b89985e17998821a0e904ce2f6dad06e5a090bc3a02068c9285e26d7121044c2d015a0a9844b434168b9242b0d3567af)))))
(br 100
(br 184
(br 102
(br 121
(k 7 15 0x1582a488bfc2b37335702d15529fa8128c874928bccc6ea6e1fe3f5334282f30d8c9597817969581b0a820392d192f1e85f0a05e5a32124bc2597b18a87848294d4bc565e60e4bc190a9798483f997f939c62d0a20c1c09518079f197f334c2ffa3b706a922a4880945c8ed885b92ffa5634f)
(k 7 13 0x1582f2b354566a8e29f17f41edcbd3c1280d6c1fccbd3dc45413894ac4298e7c63074f0b390cc4a073d36ee527e0cd518eddc4e53185a79e82f4f071b70b95f552c2a2c57061cd143197f84963db8d1597a78c813fc0ec65b834f0301c9fa98c1fe123601fe3603fcbfdc4fd40957c9462492c243fd8cbc3582c39492505fbb6390706c07f929fd436bea48ed922b339095b150f))
(br 144
(k 5 8 0x3bf48e42d3e141bc2b126a6603abc2b0df6e15893503)
(br 165
(k 8 11 0x4d832b12c260d2f4f06625836b4bc530ee9c9626898353c2f0a8192f0ad68960684c2a5e66d7121155c0c9281b150300c4c2409e9c34db1311459ed89bb807fcbf4950a1a4b8b72b31ed899ca7858269792a144f14ba42a660645e5633064854b934cc4895ae40cc7f9381619db634f13a108a4b150b48a320551496094640636cfd49a5b159157026322c88145098d8185b4505fa8ae20945a5e1fdc956e4454244b428159125928428f8d88642a8a0ac644cb7159070a2dddc83db8b034f0f)
(br 179
(k 7 10 0x7816d2958d8a58b2516c41c5938130f578d8185a0b6241e4e6627889079386c0c5b2b81e1bc2cfc06872de160f274f25006820647e26a27858061e4e276e094bc12af980f25b745a781592966dc2f2d04c2ac604d0c2d1516c098b030f2791)
(br 186
(k 7 11 0x19131140d19891469e0c9283222c653c4c0684c64ce842511426320982a06121e0a7090dad01a6a6625d5a156303058b79ab182516264097d1627b19285809413d6b8848584a03358c9043400c7b15711284a280581a08354119204de26dbd0c29dbdffd5e2db5f09131b)
(k 7 12 0x12803094b0025c6b40604928f985a286b214e21612410d05a5e1686da6f687a0842d094a1fbe17f85e4da5295bc76c244c250a7016063eac2a30f00ca75f5899102d140942ce427db98c412d890d0565a609a8320ca7d085615a2c7fc2f84b18580b4d02c0c8b190f1327))))))
(br 196
(br 102
(k 8 12 0x329ee20562f196aa7854e42b0ac9e7213e7cf42c7ee0912503ad8a85b1740e18c945aea492f155f02bb09246c911fa8924eb62a120274915c181871b700e069f0d40e930601d24bc646318c943f54904e4ab62a9e1e0a84e0797f998249fa87ea662a0b4fd41497f9987256325e0352f0ff09c2f3197f9fa998633d9981fa968c97959b817968c85424319b81aa4b18a807490632ff8b9f194fa1)
(br 165
(k 7 10 0x14d84be3209caf12158780801292ce8c5c6f85d3c0113c2c01e07229ea6c200f4f7611247cc657e9c142660f5f2f1474245916561e9e260786e5e0250d8a808782a0bfc540c37333b019a687eab62a1fb6ae5082a1e0e42c2515a2c252f0fdb4f4b)
(k 8 14 0x15a2d12816063b2241e6f1017120f3303c9405bc1680d84128b584043318c0cec09128b404b0a8cbe9202c12060655c94ec2da2c0c5a0b584de92021e024439b999dd0c885f0b06e3200c251f150af859d88b0b1243c044c05a08320d42c0cdc0328dbc49625a8c5c2409104320497c2c0c267603d89dbc241e2ade20f6062d151701e5e4a17d2403159b89808d8161a82c92963f6cb)))
(br 178
(br 188
(k 8 12 0x7ee0d0164e1293c0412c2d3c1e2410a0815210903c4e054060d09214f390d40303c54259648816c88a8349c1906bb80d3539010030f0581a6a9e0e5ee0b401c483c1c54072280f06684bc857c214104a0581938152511636059381808030f070911400e9c966a258583c1c00e32e21e39214f1f500c01909157c0d6cc3406820de2f915450710bb30d03c250b244452f90840b27351503092843887a844e0681a0309392103c620d074f3b)
(k 8 13 0x2082e128b4bf404278583c1d960bc634fa113c3c29279c9080265c58b40e6584f8913c3c9e44292b93c5c078852fa104e1e9e5fe279c908fa84204922c7d43d3c33064bc9e295183357214bc154f1f5a1212ff02d910693c48de0d01e4e42771a0242c5f0f027a2c0c7d43c9c390e6570493c543c859610d0203c9c576ff6f0a489576bcf0164e3d95c7c40905afd39160fdc1e5e1fb83d5c945f01eaedfa2f915278fa80814e4e3e2169e0064e9f21269af54e6c87c40193de83203104ae0371a70b5f3b45))
(br 202
(br 144
(k 5 7 0x53869140be8ae21605a7bb8350310a71354f89)
(br 168
(k 6 11 0x6166e078b5040d40c254f0b08b494f00d043c9c079783882d3cf40558d3e841e5fe0ad049e7242cb10c1e1dc2cdc390ad5a0f2f0b40f03410555dac3f77501)
(k 8 12 0x6e03c3e57c0f270be1603ea92be1e02cb00216090034eba5f3b01a949424e1a820583b0b270e4853c0d0769fe0aab81d8b9c435ec6c3b27050bd869c9084a987ee09e7c2c4d1789e84cb13ce86a018583c2f858247d40f270ea160184915270f0165818cdccc0ab1a7d084f048a879097f80f05ab8090b276585f0b052926a2456e4e1e03122c57417f9ee74966e06ef8011a85827929392d7409939420f2109b33b8d)))
(br 144
(k 3 5 0x660e97123b)
(br 119
(k 7 10 0xf8b2841157d243c126343c0405898348a764e2982c178ad4c167245916165d08b8d5f22c7d472921e1c816db10a630b0c716325ff1a0d4e54e84840b02d3a4b0f33d4e148763e244af87a28264b0681b120b12684b30842d909c82712be4b0f5307)
(k 7 13 0x1123b450d43b0b8d0a12ff2113850908f9a24772216802920922a1e01f32d3f50525fe3b330e4ac668484124d4350b530e63ebda26026928560e3ea921e0b452f5f067120843ec524b1f50262139142bee759db304c13890264e7b39cf056261fb95a030b0c6cb33a12ff006241580c2c01d384c64ee34112ae4a163f74537)))))))
(br 94
(br 196
(br 102
(k 8 12 0x9e00c1c543888be90b4f3d1fb804e5ebe3a3228c6c0c25838090581e0c36060e2074917d473f0607c40e929f2f27c6c653c1fa9385ff0a0a3278ff85024923f9922060e7ea361224a9fe24922960eb627d84fb5d5f5066ba5fee22a1e03b093d190780914b46418487c28a8748c9583f53189c134a1e5e10a5b0f1518c4a3205cac710b9fa82eb60bb19b9986309ce252b1d19b82e5d0ba362e87ea8349850f1500f1601d8c711b295222ff8b9f194fa1)
(br 182
(br 165
(k 8 12 0x669b59980633151fb82acba102a9e6d99833771c42b120135a01151b030b04a330cd3404863f710bca6b2245d960bfc11a5850464473a46245c6c2503f51b2d808b82f35b33db1520c74afa82233771ff04da51b2fa8710f18907cc114f777e703e2488d8882a298f8af8911b4f0661e241b947417fa688915045e6446c043e40d8489ae50d809d81fa846456c0b39405e43a13cfd4229a22c1ff2f30133db030f)
(k 7 12 0x16a0404062811f103015f0f1040a80de405963c8fd9a8e2150060312a10b486168a81c595242236061e1217c3110d64043c0301e152502a18808781af90c5a3606206be431d5d0254f36cce9c12818783725019af87bc812e206761c42a4a2695ae202a07854ee45e57c41bc9c50c0c6d961fb0b))
(br 82
(k 7 11 0x44928c825370b0e789059981ef2020581ea10061e020b6106f420fa3070d66e102c3422d01a08293c9a83ca440c1c3c0400e062a71e70541525007158903910ac4a048767ea9703790b0920e2d024ca02a921e02df4636cb)
(br 62
(br 202
(k 6 10 0x5a6b32c1201e00848a8d87ed96927a0ccdc168d8ab55743f70be0215a3602ba0f2362f938084878793d394e312cb0be1e2198cbf124e0035a7e0a83b11ad4301565795f1b0b03)
(k 8 11 0x3d250406c0e247ee03ec61394791b5307d8183878085f01e5f1b47250be078901c3c0c17c0ec312a107a4b2c64058db2c3e600bb43ec1900c2c02c3c0c9c03cb40f1385f0f1b03790165b08798021fb064ec01d8476a60047cd7e2416cb4660b5849c2d1b19a1008e36be063276018155f4905f1b035d010a6be0b4545b728610ec45e46c0c041c3c1fb2b5c4073317c3b2f81c642a4a38871890700ec25f00e716189270ec09088387c4075f1b030ba7))
(k 7 11 0x169433e19958012d19bc8024a1f6290880971508320e1fb825330b05227070f1f161071004ccd40a80879e81e06094f40cb464e1e061219a84430f5d094138099825711981b2ff790f2864e061613d245a6b0740f50c28b400c483d4266ba1fb81206c057401002fea2ff4905f73009384d18799639d3c89153c8d886033652f7795f270b038f36f)))))
(br 184
(br 96
(k 8 11 0x5a0b5c46c3f64282a4a3599819878f48d6e20583d340c1c4f13c07158507ec6b073313c071913c0785152507a2a2705404190a83968e500e66e21e21c4bfc064174e76bea4e38827fdf816df70a059d8a8125d17c2c26d389a960e1e36072200c240d819222a6315a3686ba0769b6206eb417f8da68183801e710c43010fdb782197fd39d8060e161c409151b0fd83f6de1b9481f276588ecb156866851529076b45)
(br 186
(k 8 11 0x725006ba1284e0616de1e8160be1f4e32078a92815a70a71b0b3d0070117c647117cc9c5f1b0385d38781c88154f0e20b4f3d0360d928c8834f0316c8531016a31b03150f024820de7e8c0a988a7379f0b02951eccf8cd090812e9d982703a7009710ad6856c88aa78a7070550c0c6c5680c12e2026cde4f42e80f629e0be124a03816be1281c7c53c6406dc4242b46cfcd6ba128580da7ed8a3b317e9cbfc1c0c910bfd0cf604af8125d2109bb6489222ff031b07150f45)
(k 8 15 0x1080e210b086841fb1084200d144f211b0b0168ac88389e095c50a66434201817ec4542da517c0e442510322060236036ba063a1634f221621f20696123b62a0d8155b2c46f6c0d141c2c5c4641b428a80c843c1fb07ec018da2c0e16a100e27030f6f107ec018d85a840701c54038d88b0103938187c884fa106c072ec29160757416071b030f211f52ff09c0f291c54203a2701030f07ec2dbc059bb541fb0b4362e8e837887c8fa838786d8f9838581a5871038c8baa31ca3e60e060fd83f66a81be703071f30b4577)))
(br 178
(k 8 14 0x36048a87a84863400c439e1e8a054210b1fbd281512ec4215d1e8160f22819ff73c519094ccb45bd0428a83c6c0f279103c0f4f21a52ff1f50646f0137a42160a50f150c928a71914e04e789f7a361604842160bfe9c1c3c0d4c0f2be165385401854bfc3c26f514ec009fc82d0180e78030b0e2156fb910168a93f9c6c5e344b05c058181c464d41606be2d9105a2a030b92c1dbed4cbf0090b032705ce90f100c9c0516240b3792c17936b40b179593c00f3998b807175302c14fce4a166e17c3c5f048be4a16323f74577)
(k 7 11 0xac883e6294ba504b6f0431a4529cf052977a1420f2129a500105c6bb48b9e12c27d089e1e431b4a3e65fe0a7370b8d0d52f85dea29d825a68b91a1bc57b64432cd4d7da7f20de2bda03a586e13d0c2c4f0745cf03f6074bbd89))))
(br 82
(k 8 14 0x4f33de804a9efacc10a7c89ea74a15f636dbe714e440b0c904a509797b3b052b602c2953074f12d2243008166b12d4c1d9e242b04904330bce35af60d81d3c0f04b0d3f218d8160e1492c7b0fabca9b3bb95a284a4cc0041676db4f932a8c00b78a13f501ccdaca5ec0b01b492243c40c3c211501e920543cb4bc0105bd8485a05816f2068202c0628c0c015d07c42cfc86360a54e1e07a48c414b28b30fdb4b07053b6429e058f2020583801edfe97120e01e0e4a1e5d2917fb031b6532c0e039481e0b598070f3f979db677f)
(k 8 12 0x19ccc07251962d01c94654c1d4286e5acb06eba66004b466284b401330164e4a6e3f76f16f0666b049049e5f213c96940dc1d96cace9600a944e7b2088b13805d6b8bd84a980105eeca160782d4c248222058d60583c94660203e2021e0b110070b3900e358095824bdc011fb802cb1073c0e713532c0e1edfea6ce1a0ca2097baf8121e3d825db00213ca4e175a06c41270b4f45))))))))
(br 76
(br 188
(br 178
(br 147
(br 159
(k 7 9 0x3126ecc14079f868d632068640cd093b98233f1acb231df0d6bf6311bb267eca00b36359f43774052f1731d0d653d08c9422bc986411a7ba9c143c1c6b0641ae6374340f43c5648c59933f01)
(k 8 14 0x29f641cd464a101fd0b878383594a17e12507230466a3202ae07ae66a5d0d4346c9189ba7350783835195f0a40bc983807991c986808280d1d225542e83556850405074021a0048c9407a17d0326a0079f097964d46408f84d7561f83cf64709a813f08799182f76f678b21cc3879b5958680823492e827364fec8c35559606b072293f953ec9796464d4d9034d9a789231fb80a852d9d4028bef483178b80d016b2b0f0767))
(br 159
(br 117
(k 7 10 0x2c4629401670f0d6a8010b192f9aa29c2c641c03dbc407b788eb9d5c17e9787b762e05e7a3af20c90a2b0b2707c2fd02c7c2f05c2c9eb42702c7d3c1e0683c7417fdbc55c378ab97cec5fa1fb3d3993)
(br 162
(k 7 12 0x1e1d0f1142721a8ecc6140f10741d2f3712bcaf3d0ec28028f8b81d2f3710b25e2b1e8143a1e2ff2f60e232417318802161dd08720f07ee143482dcdc59e2c179c4ac7d388f83e5907c3c119c66c1fb4107c2c0256ce07d0852878f68b2f170761413cd87a820b01bbd0b7b02e2dc6b4fc358ece43fa0164e1fb39851e41fb3902c9dc4271793)
(k 7 12 0x18b1f8020f07230729615c1ea3d6f17107a723fa00827394f078bc9801e2e67b922acf43e160f43e1613d0e1af8160a73b00ab85af8cb540f0e40fd9cb7885c1c55c2c9c7d42b8015c5bde9c9c2cee4d140117c140bdcc3c4738b193f3)))
(br 155
(br 165
(k 7 12 0x5ac162ada453d98592b2c0f1a856d58acd55cfa0d6140b878fdce1352b67018cbc1783578702f0ae61ea134d4214b99aa7a481d59808058566a723e2229e8450ebb58b3d91cd665616fa1996423078280b1182ec80582b881666b602cd935911a49c593985046bbd917ad76a07c0817b9187dd996ab30fec3fba7d9352b670d)
(br 174
(k 6 10 0x4f0f9ec881d2ac7cf47f41a47eacaa3ba7472502b8beac943c0ffc06d5022cd5b482c55354901f511fd2c8008f8f5a41f0b5745)
(k 8 12 0x1d3f301f67350d284570b250d21a3f7408936a2d81bd9009581bad50a4b2cd4b500a2b350d5f77b0fa4a55868ba0d8100aba65d18fa39b588c36d44100292ae0087e69f6607c347e6cb113501b0224836d40d5083e1e0b25002920d1f99ab18104022e6a92074bcf20d594ac343f7457beb000a297a92d36a2487e64524b4c086b7340839b3daeb8b32309e3667603cc0302b56ff1ac16befb21a08201d704a3e009cd9f64347308c0525966b16136271f176582b1727a480b95da6d514110d93)))
(br 163
(k 7 11 0x36550947403998fcc278592d98b3eb2f81c5f3f316a2d51ceded14142522ea8413505e4a593f0cc1c1fb07ed7dc413f03c1e14579c80382cdb883f03b89980bd350a0ece1f560786af629cd41c1c4d504353307c3cff64429f8947d1e5ef7474346ac283a0f15c7f42e925083a4f1d989640eab8166f2d724e401170545027392f0784e394f0de2e7570396f157691d2593)
(br 171
(k 7 11 0x27866c632c3c66ea07c464a3f3ad0b1aa9609f66114b1192b2c1c57339aa661443c82193d7c202936ad6875f080a4daa560fd8056be366291723074f4907ec021accc1c820fd81e0e156b506140fd99ccc0f8887d585f753cd81fb3b88588b714135401c3ec8d9ccc0f888cb8b670fd907ec3ac8f84049b164e12f010700e22569b20e021605eb40167412b0d)
(k 7 12 0x49094660e034464a06838580f9f82325010b0173e0e9e0055f20988584f0f50466605d6dea48670b02d3c235084616660eea07211528018b214fd9d043409b5a87d91fb9f81f75310b14a670d13e4c7ee9202f672bf08080e808158b80a4ab82e9f263f7096cecb0504442d5825c08884b17012b670d070f))))))
(br 154
(br 101
(k 7 13 0x243a059d85a0134e4b5f0c416862d0503fbce1d7b010069196aad084311612063f3390063fa3f35100631919882402c0cb749010fa18ba789711a4817232a968318f82e02121ace048ba0c48c24136b69209232d1d003855d0f405a6b1848f8232d550242ca4b48205262c12d20605a12d622c0c0309690d116030b13e1a5a0b53e7e7f90c75cb20309230113)
(br 134
(k 0 0 0x0)
(br 79
(br 162
(k 7 13 0xad21607e07699b5d03b230b0050b731dcd8482ae6dcc8cb40e9180f2e2393fb9b0b13b0e03b88e5a451144723e19aa91b383d1fdebb4148fc1daf745503d08c867968984a79049d6111444f9f1246098943d086071d1b08b1b1d3f036902f3f2d0435d03ac99ee83f128dee3ff09030b01)
(k 8 14 0xa27e160c904710b02d1da40ca111968092300769190248d240e73601255091968120b144f2438ece6058387e070974c128b011f76903a71425a174024a2d972841402d0c791c80b481b7809a10724a2181c013f048185a5936df1d81d25013f31a40b010b2d34a059a469019702404b98365906c270fb8b01690301f9475585821b480a481d165349203010900ec3dea6d7d46092d2313))
(br 189
(k 8 15 0xc8321a002122f59c64672d0d0bc9209130062a968b801090b24a459161f61787caa7f6ce322a892e65a1a005465a03a5e5a920083bbe12267a462f10cc064ac5d0a330d01a324a06786808e84898102271602034041c2c86c0574744388c5c2f4fd3f41f918f89870e1a324103690320399814b47e62c8ba0797130f40a198b23aba075ccb4820d6565a075645a660210c43050e76e562e1cc7e141d33190ddd00e6601e6c24412da1)
(br 57
(br 211
(k 7 11 0x194f00c5a02c0c5a2e16898320581869384d868c89b218c53d74ec2501f9218597999866a1055509ebac114e4a12868c8f8320d13d24028cf7574030ab8719250fc90e863044c19251040cfda401988039703ec0f94ff8065eedf0e86278279703250b01)
(br 244
(k 7 10 0x2caa0701c7e63249b6b2db30512c922d0729e7e68601c09b7f8821f602d20144a0204c04719f070b03069259f1685a34a48b8010b09e9205c040da69c7e6320ac0a3f190e63f190ac2b3f01dd0cc012d02907009590c65ac0f60459ab2180600959f8cb48012b2189f028384a0501030b0d)
(k 7 11 0x5086828c9b301c141a2085eaa46012d03e7a284b4140519e482c86b3c2849170164a2d005269c7e60b5cc0fce5ac1c1c9f8a04253f010d2b1901429c2c947e6329e2081a3d1f8c8025e21cc7e322c808871906c7e020ed20279701250394f02cf8560501070b03)))
(br 46
(k 8 13 0x3a0507524004acbc3a5a00e2d192b2784d0040e5e5a0a2e016534be7a463a124f0010d1195874b44c8b26c3a012d034320e660248c09116590746c041da41e814242b03ff3e0a0e160603e723fa0b68422c34645a56268293c5c1907ec616015165969010f436050c4120b630bb418bb4c5a78020b790307c978915404a68f9e982002d2069e05886d202c0425362c4c5d016620222c4c2da1553302d0d331a41f90da5e40c0b4021bba0a5593d092307f40973018033f0240149435969131dc3)
(k 7 13 0xb030fc81b4ba78e2388d958063e098e848c1130740d640fcb2d2060740c7f40185a58fcc2c90a16060fc8591d00849189af8360c44f7c5d049d8260b99aa8560513c6c135a5ba26b2028602d0c0b030063aba136ac64018c8131f0b08c1f3907c4d3c11898e84b1892248fcc1a320cd54021602c7c7604c2dcc05898084c58dd50b9805a1552d)))))))
(br 166
(br 127
(br 81
(k 8 13 0x44431f81e1db5a35d0a26715cce2228af8674fd37a87c6d43c02792be8a9e0e0fd5e234f16a0ea30f090510f14476d41d3f0fc1e07fdeebc24510eabd241303e2a21e1455c741c0422c5c9c0d5cd6a071fa7a88a31062e1f81d14a49c38dba8ab88b2701e1b7607fc354401d3eddc59c641447fce27e4310c02db9967c1c0165d5a861455c288782838082fda18020ea22fd81c4d7c008780527db1456d5e12160031702015164e5b57848495f1227f6450149c17932fb9801973189e321d3fb541)
(br 161
(k 7 10 0x17c240a01426428ac0a4ebe76138fc5e625d0c141edb96c94043196c948320d0c135f071170995c98a29f504cbcd8c26b19f848f866571594e64a79920a0274f92be1583fe0a036e0480a0f016515c0551005010d0245f101a7675b07)
(br 105
(k 7 10 0x6f10fb9c938080050c1fd49da8eae81e0e0a00d39271904c0e27010901e27010bfe1a21472bfe01a0273b61e0ece00f0e1f81c05741399c35538f607010d39196082dc1eec00838e89807015119c26008e101070d390f1f)
(br 185
(k 7 12 0x45882764e0f49405ca2672fd13db828a2339ca0c4f0e59cbf4331253c81219fd46b064f1602028ba288ca7916823a0027eb55d07e40ace6dc94609a83e2c641f9411f067194f93e0316074053ec016b029a71901516026a02e1589c5a782f91322ce40062c4c7406c581114dbd3a88f8148b946dc148502906bb8b670f07)
(k 7 10 0x24c58945780848490c8e8120e8243316036a01333c58143f6d6a0e1047c1bdd0283160901064020e7e1284e12106046a4f8fec4e13160d464339962c3c1c0d405241aa78713508e2c7c648b07e47c40c593a08291905113f44d3ccf16050f07b773)))))
(br 162
(br 114
(k 8 11 0x2c8665905c141c5d1540e015c46756321985d33d7015b01c1fa0ae8aa070142f59ab190a407b519504d61407085b5730d6222cb5ed41c641fdb28a45e8641ed4826a09c5c191f06b163f6b0bee3f190fcd7844e8b79ed61643c6bc20e02562d464335502c19ad948322dc5d0a1e2c99da8380b170f836374cd657401e66a561a828bf080a181c465adcc0fcd50473191ac86163e0f44c791c80a4e2e250109)
(k 8 12 0x138cc4386c16861782cac5c0d8c974ad1acac1c44075ed74320ac3a4e1c8721e2158b84dec04218d45b89ac878cf595d035ab7301ff5b9cc2ac8c948278aac043c165d0c8d4447c0e42f260a02e0a2b931903e524988855b57b0f05c220ebd8b23f4593d680a09ad8aa0b327da3f1f8501f11132b35410d63a10b2682398c8f82e020f44e94398e804510ac9128d2898f888130104c6c85098e82e489477426a082c3a0087898fbd871ad1650c1305eb62cdb7b2709))
(br 122
(k 7 11 0xb2ba15f0e1ba517c1f674b809af0247e947f40087cbc279eabc1f2fa5350ce7a078fa5cc13387c134ab2860e6be161cd3d240f8781f2487da8380e18c3fa163e03c7d64578753ec1f3d8fe8916d9eacd28491837ac8f8178da09587a15a08784083e225e5602c7cf47313e023f508ac8e84820b18d47c0d97e208d4fe147ebc3a03bc34a178f85cac1073e12e6353d4f93)
(br 142
(k 5 6 0x2895d3d0c06d441d574f190bf7e148b8431d5105)
(br 152
(k 7 11 0x10472f607ce57c25499489e2c8fa5c5f085128fac84a03a68e25693c1edd5ca46443db9056a5f10dbc27838d65b5a8c81b435d290527057014306443bd83993570101504ec4309c1413d6a0e862d5ccad57193f90140fda8c89e27da8396a8326522e2783e4f4303a0e808f8571b4f19004017b1040fbe5f0861b3f92917d6a0b3943e0e410fb0551)
(k 7 13 0x278013f911b380fb5705e4c1f2788c052723eb202e9e0e29ca47c2307d8a4055c66dcde09e1d935d0be2be01fe3d5f2f0f80db8aba7db8ce5719c52709e8fda8c8e65f4984a392830c64a4de4e064ba3dad27a880c8dc8905540fea950c090047f48c010296f13da70fe8cb3800a145a8395b3829074f1910e028601c86ce17a5f1b7074f04918824f931749))))))
(br 184
(br 142
(k 5 7 0xea880f3093ac7e32048a21eca1cc7e123acba3)
(br 94
(k 8 13 0x1646bea0f8320b031f70235f537887a87c2516ae8418fb9a82c0e9c1950b742d028644641818fb9ba8a5208abbba09406ba00a49a821818085b784a290b40a23025013d0f879816eb1481e0b0f3031f70061e06c0c2c09039180bea6adfe32230f3eb9105d1941c3c16069601c0c5d00c1f2401b2858a515440fd9e87c0fd918181e1f500c5a49239107c3f6de288cadde74ba3086255d0d4090f0301e1b61f22f271031b08c17c48cfc5be066d81604f7230fdf9103a701607edfeca1e06960e2dc643187906e20c6ba25838781f7630b39031f67)
(k 8 11 0x11465c89e68c910058182edbc8231d2fc7ce4346f228016f0d006de4501456032dc9434e49c16c1c3f2206bdf5d03b7fa296e0900c7c1fb90d510560f08f6c1c02c04ac0d1b4102c0100c3cba3a02f15afa93db8b7971781f17b60e9e034d415858080b2fc3c02063622c932fdb070731787b764c2befdbeb94fb231d0913c04a78816de0601cd40918ebcb622e7c07b616565ba9407231fb85f21ced8377e6f030f1f13)))
(br 142
(k 5 8 0x5109a3004a23bb303b09a3290f205010f22ee7288d9463aae5f)
(br 130
(br 163
(k 6 9 0x35452df378320506733129fcc88df434989af8935702c760f0eef57c0b07b3a58429785c411059dab12d60cf12826aa1035417b021ddce9e885e789670f0d)
(k 8 14 0x2502d29ed170fdc2d0fa707ee232d284cc2fde87c3c1c410957c2c12858d54b0712cdfda0b4bc07f237a1739cbdd043c44a093883661050c0bc3ed55f0aced50d6b0ce4a5780daf410bc17ad928036f6459ebc8c02e7a296be14d409deafa0d0969aa6a835d90b1fb8bd0d1d7222e46ce661aa941448d045c389a843649797a1a338b919ed685992922361b226465a04a329391575f045ada16464c1ec285eb40aee252d7c29ad0a083d7107b6e05c641b5a5e3305c7ee0daf670f49))
(br 100
(k 8 12 0x32d440297944b7058463b8957279125852dfb6d3dc52df0279f10b0db13c980c7fc5aba038477e92be2611811948f97c8031f03e5f3cfbb707ebdb6f616e5e79288d86f903c16df6db031f570a546024a409b2c5b6aea14a491938b88216e721a3e07c5c1fa300a026e8f86948135d1b62fdaa30ad2e8f8b9e400424355d1f390d7b0e2028895d05818f8bab809a30fdc410bed037a82808ad17411041601096b0d276f)
(k 8 11 0x3f285c0fdbb5494a3004241491839680e039a80e1e0bcf6c03af806dc2c0c1484bb546354240e96d6004a42da30024e2900b035133af87980d8b97ca4033ba7104030101d259307e1e0746de0782187b2b39bc2fb2d18127696ba0581d0da880703675f00f4f75133a58270ec981607460070fbdb00e1f722ce2909eea211323be0cc1f6d9e9c0301be13d01a880601670f30a401e66bc3d60213ddd6a7b507172349))))))))
(br 174
(br 196
(br 122
(br 166
(k 8 13 0xfc9b857261446c0d040fc9ba4c1f39a185fb07c5a67f67607030b1743ed79a182caeb2c9803d2ef8fe401f7da61fcc5b7b917034e01dbdca4c103b28180815a2c1f3d37350ac1f8b41091288d9a87e40fa78838360046cfc6509e9cde2c0c03805f403d591c1ed28564f14d9f1f59190053e2a99419df1fd01d820fc81d3edfe4c101d26d58f8cac8020f8787b82e61b8b51907e42dbdc491bb290201070323)
(br 154
(k 7 12 0xb33a3207576bc23a9c5e9bce8c92d461f83cc04d40ac1c66840bcac1ca3064225ee4a03f2e60125102191f00958798014b006bdc07113f154e77a16154bdc5eb9804732482f6c2d554f70c1733cde89ee248ddb786af9f0f90b4192f4b4af9f3702d6f53e8e3a5a1900a4ef8350b1380b4c5cc2dd3371d0632b0b1f34c922780c812b0b010f323)
(k 7 12 0x174278658e7c0b02d3c072d07c3aba5e0fabc4b9181c2cacbf0642b0d8230087c58942c9c0088d24035d1d03c27d643c6419019c40f03f9f3db2b230b1f29c079793c4f8f305232230f90523213c2f2bb72327bf0061e22c3c169e0581e465fb65181e47be0e1ea07c45a143dac2c0f08193118785eb2887d6465a5e920fc8740b333755)))
(br 112
(k 7 11 0xc958f874af0665e105a4164554011185e050b0690b9d0054b80d794ed80a23009238b036120a1722018020b07016063e72ce02c325e00c2c94028588c2413d2455092302504321d87cc65612a85de809af06e84a4915280541118360da48cde86a415d032234f0e8f8820d8080e192081f21b012914e16013b036951)
(br 182
(k 8 12 0x3329095440f01e19decf885d0f4f7650dc0b0302cccec01838031b4900c7fb333b03779330126e4a1e42c27b838781b2a88012e9240081838780101e3e1b5d0581c0d959d5c3900c9e0e43c40401858387211928f809231d0f906646890cc2c04818013501c2c94e76c11c6e9fac32509fa1634c12f35e0676fa03c1c07b3a8424078381e166603c1c0f090016bad07859289a6aba9425aad00424930f4955)
(br 202
(k 7 12 0x495a6aa107a383a04aa9682769034101e622d065474984974d24a2e82c875e4799127691daf29d7d031e452498075e5949c0da40f88187a4808aa1759524012cb4e6ed5250f2ca7d3381c6b55d949c0c2c075f5e40b027499302c06de525cc3f5d030f57a3)
(br 212
(br 62
(k 7 12 0xda4238c80e460ae0c21b2d6858036921836ba02ae124250b5710c013281b4803df01b492304aca16ae9ee09247be3e6a211803818f985b382b8c9280115a4a090b5702c37f86c043fb0b5169033b065250b008ae0380f3572749284b465840ccf816192501230978c8321e232d0040f0b2b4d90f98788666460cc825e0785b2fa157194955)
(br 72
(k 7 12 0x1b6ff01033b513382308c029202cd3c2118d20302060e99a8ab80923617a9476fdce02f2391254584e72b82325094d206a201c03b60c8160676721d80d81d780bcbe8667ff73823255155)
(k 8 13 0x3e95455410c82c2aa382e143ea899c058a76c4eae2c95dca7d5533184fa0825f42aa5a064464e67126162c9e465840ece4d4461d8583223017d02c511f32caa8a2569b815ab49c2e4c5515402fa46058ecaa059e472fa149743e42875f49c655c940b01e0b65510a49c1b8c8a21293859d8160d8080bee623f6f73f9012902cec19404a441059da8802ced202c1c1bfda49c040b3b7d03)))
(br 222
(k 8 13 0x1f55c06d215d1c063e1424eae29650a26a2851cca5094abaa8c86907998d2c13c9f49409de4a4d27d030103ece994c9339fda39285565490793fb5703ca7bb2aba899cfa0616001030b00da4032927124490942c0109031240103695102cf2018024aa20cc01030b277d2300e91bcbe8650f85839018f919ce3901670d2248cdbefa4608d241911b4b2a88a2aa3fa1840f0ae5a49a1551901901ab5955c00c4901a7babb2a899cc224aa858559d04955d3650100081859255c04e160600c6d255cd2a2002061649672391)
(k 8 13 0xc01b29da881ce748f6d9c6d9c834818014f7496551570670b0ec651c0b405e416809c80e8ca4a8b2b083307ece819255155061311042a85b3a39fd803692899c0c92aace849572a8493495449613fb0b02cc200b49c8270b348066909d84ad55494165006d2064940705818ad1b004ad255c01b790b04818031b495700206d2a2078cc758581c0c0149670124a19c3c67330bc673dad49552391)))))))
(br 204
(br 152
(k 5 8 0xa30e23202487ce167600f4237858980293c1e8416a3322f1)
(br 136
(k 4 6 0x4b808ec00a5202737e7d)
(br 184
(k 7 11 0x3b380b3b03e070b0323e72ce1186c3e1d08c0b1f0e8798466fd18eef546640c8fabc07a1056bb08bdb23631f0385816059d9b605df8d8af091d0de163e5f84f83e767ccbe3b60e1ea00f9230926c8219350ac35218243e42c7c9b05a8c609a82e740e8492b1697caf8816609a8b43cc8dcc0b077d13)
(k 8 12 0xf4903cb4064b039670f1564a167d071250b0bc05330f551fd0aa17320581ca33701d241789f2d04d7898093724a8ef826991b80f4b41e5e261f3021d3f4b4bc4d337a92aa1d8790302c963cc2d4f80ccfed56f52c24a7d54f34e144063e02c0c92e61e63fa21d2417ed9b9b64d9256f7c2384d786a190dc16472be7c247c2f0f45fb622c2c7b861285b366484adabd540b249362f8e18060bc9cad3f55e138799a982c926c352f4fd2d73137d23))))
(br 212
(br 184
(br 186
(k 7 12 0x32fa720c82c9c23510320b2728ab92828ab91882d22b49c69392885818375109d5c08c32ae4e11a892828b4a08d23201227094c6a2caae16072202c0185b4a8cc89b0cd081c070cb48714301fe757191a6eac91c50c0c2d140c8ad92125d192bf6813702dbc37174640b0300fc9b978191f0d9ec883a4e304dc0b0351a56913)
(br 165
(k 6 11 0x18426321f426334211406613e99c2632d21325e33670672234cca88d205ab3bf3626460c901c891a8846036708c06261e22a4c13230c81aa789f89e3b2c9030b)
(k 8 13 0x2c33224a0322ab938030b671320a0f1153c049192e1606a21304c0304be80322a884c3c01be84a2d9940c1b9e80d1532a200caf8afdb7ccb4ab21bb7cca0626d23a08c570b1f70164e0cb38092351911820b6702c0b34c8a881800672d232064ac06050b67082d20185a8cc81ba8b481243006a2ca168a0b27a1208c243c11865f4d41ea2f6c6f00c32fa1f2161180c197d10c0b030d44759195f169131f)))
(br 176
(br 166
(k 7 11 0x92304337a06403be0647384011c237f8180a887dbad961c0059cab323e982ce572098855bd131830e13b0eacca078380e0901038101904acb844c208081c0f2420aa83e0ddbdd6406260240c4c8faaa7b8136f76fbe8091ba88991f67265547cc4c8c8310149eb9f)
(k 8 13 0x3b7d440ea8a4de809892277c03ab6124a3e6024ffd3e09a4a5a0912c3f64b521ef85a96a961fb23e617956438c433b5d90f0c8d909fbbf6a5e106d450979122f1f343472d11c26f525543b1547786df06406093ff12412048324aaa01d903cdbba53f41f2a8bdc00e1bc8aa2b8fbf4ac9245757bb7c3e010f33d1540040de47f4490489d7cf892df57812134d4164a04898f8472d05825541ff9286e0b033bbd7d))
(br 152
(k 8 12 0xdc4c00859246e4e06f420b130edbea332288d364a4c32774200fb2a1848649c3c10dc40a3e218154405071431fe7076321dc981ea0a4eae16c200de42bf280a05fe762b6dc9a52ae323e17276d69fc9495a4fdc85fe458375a520e1f610cfe4e4209dbade40c9c3721837ad0153f94051b9e84fa79b8147c06e1f792ca009046487d8394801648380e050b3b03510777a209e8323e09c3f2821f052c90fb07031369)
(k 7 10 0x7d0702f2b998caa8495508e32c21e094253710d25540f64892860072495842c55038ce6210e0e32434901d1f43f405746e15ca56e33b2956c2324a4882fdb1cb3cc8797d02cf24e304163e05838f22701670369))))
(br 228
(br 176
(br 112
(k 7 11 0xea4dca884904899477c09338920b074634705848994a1f37c0dcd86a5e09bf0f303adf37aa22227cbd292d2f41216aa4881794ed8030139671649103a0272062627d7e431010249e9206d7d4b74586c041b49035169)
(br 122
(k 8 12 0x9f101faefc07df0ca1214813be6e01e126cb7c4fdbd2d2f49550a4ca14864a6992126bab3040f0938404c595643d1243c3dc17303f26f703b98a4bd4ec080e3702524c138404c5940da40fe1897b6004b4135e6faf401c30135625aa8056f641af586b3a1b82c0635bd810925a372245e048937ab6aa0c77e30d34f4247c24f580a389f3c862a30f36f982d33a02f041f9249a892c12dbd737d)
(k 7 12 0x24d18250c9eb013997e6ca06a2d228ef4095cef5441d797d09407ec9946ccf90c137a9228892ce1244957a31259c3cc44030941171e61f6e6204031e600f5b283cc0d440492aab4c88076702425371945203faf6403f67ac523e636413237a92aa024cfafda393ee63ea2a85fb2d05b9ce8923b438abb207e4063e554702f2d4973bd7d4b)))
(k 7 12 0x4f0ef3abd1978b281a647ac06406d2a3323f302c1dcd82d0c43ec877a601e7f2464058241fa3ea3b47133fb0e7226f000c97a4743f4fcc238fa8ec4e8ca3125bc351d8063b69910036951990af467e63040606ebe29232d226ca058676f6ff11c0b03a899c2385be84fd07059460b036af5835058fb78f9807c903c120b3384cfae6025ac090f07d091f0b471f54b11))
(br 236
(br 184
(br 122
(k 7 12 0x13a06d200da77c191741219475e9bc4da1c69199dab0321e40b4ef8f87e1261e033fdf01f2607f365f9591901ce8380184946ba19df02dbcd2760d4c13f93703d5f92e9fc8c869af8ac918be29d189240c9ea3c98230fc9241d1446d7e6fe418e9836375f95f10365)
(k 7 11 0xa36504a49656f0edbe9d0067602c3292c2ca6f80c3f651b2879824b2cda1d46354940616df221968cfcc0f0587201b549dce761db7c218ddaa4e06f421202486ae17cecac20760643d979d5e8c615581c3f6012191bd33b07cd3649b8610f191a4691f064ed1c078ed1d92876981ef85ae707d641f1fc83f409284679d5c6903655145))
(br 176
(k 7 10 0x942d464137a920a37a923fa0126e49df5e89824cf82ad7cf83e55b5bd137d04e026501f2500fd600b281a88092555913ac03651959caa3fa30c1c071f511c0dc0eae06f4c10481f7b1fd02432c95901c6e47248c1d33103651369)
(k 8 14 0xc8325b066d74cec570f8057e130dc01928242c05076b5d34381687010369276f064d50ddaa4ede0c9db081d8983b0b270430b1f0fd8190b3b6103e8e032c3be0183c09b6df0647c4cb501e049c064af03878100c030c8983f21b51d33b6945bd00643c0cab90419c91dd084841090f4431f10dfe544569383219a1f3ab85a2b0803393086e3d8edd6064e1b8ae3264804e13b03510dc32248dc0e0626d201dcec203bceaf465e2ca07f48ad210e058651cfe4cb2211cfe4ca3fa0fd8160202cd7ceca8ac23f3ed)))
(br 184
(k 8 15 0x34d7c5bc01d7c72434af8e9f587d0f3698fa914c914270e4f8031a8b5cc45018264519070fdc3845730fde993f93d67f6229cc36409cfe4af88fa8387ee8c0482dcc07f5af41c0f0e816e62884c0beb5e83818cebd379b87ed2c4513e6e1913033d60df4e1c691dab04c09b4826fabe20fa063713db0d226452773115321ad17b60cbe806196913070fdce80b24b780b6f0064e6169910d2ce34a8cc8fcc0e35a163c9bb5432c217883e8c0070f574f730b7f819eb6951450067849bab3f95f1691365)
(br 200
(k 7 13 0x6f9bc02dbc96ba4955016de24c321e0b4dc790640aa212d601f6e612192185a2b086700c9dbc7583ec6e03ed5c6424c0b240b0100e1f652105e7ac0c9c0587d8dc21d92520fb87dab964643980b245e8394902b500e1e290102c0f07c90fb035106400a08dc4f070313456905e1d00e1de757a32f1)
(k 7 13 0x2b6ad0413d5ba80341010c8190040d441da4a4570f8057e1302cd24ede00b2407825cc02c90fb06e4e1ccdd44a584168326b8108a867e01cfc039f8087d92fac0587d92dbc551543c014c915a4a4c928c058087db78de6703d552c551543c0659e648ad2523ebda0164e2844c0b51991ac16c201b810fbdf1b63a1f13274050394807e415cf4c07290fb276945bd))))))))
(br 181
(br 196
(br 182
(k 8 11 0x3f5500969b8c18b4986e02aa969a81e1f903c072616002ae11075f64d74329546e5687754569b82e67059903c0207160f42c1e1e43c16020393154554700968483f0c21e2a9842c26cc02858061e6587e666ece0c2bf024fc3f5c1d5559ccca451339d214ccdf83f670fe8d5c2edf87eaeca01e3e27b6227d01e4a0acbcb47ee35ccc1799958ae3ec48e9b80f897969ae2933658282e0e81f61e2957030107)
(br 112
(k 7 11 0xbd1812ed51ef8120bf684fa08581f66e0754aa255092314415bd8143e2f47660140e020c8078466049182d039b87e8ca40480812162080fb9f0bed01e8c0ce0d5a550b23670cd5a1d05aba072900e266580416ce5602d9c94672888e01290911)
(br 122
(k 6 10 0xbe5b63e6296f954dc19875ec170ac17036fd1fa30b42d9303f21f26e4f8c85a0fc8025a6e0fc8591be8332bc0f7c5d2f164561b410325637878f80c9ab985a470c88c0419077d11)
(br 202
(k 6 8 0x1004244100ae84a16220057416c200832a18185f680ec9928b45703058932503f137012d7da3)
(k 8 14 0x21207290662d27024a40767551d64a1496be91801372bc7c4980237079f188012901c3ed400cf43f26e01004a6dc2d27c1fa55c01fa56e4a2d7da306462cb02446651480f4604966038fa948096b082e01c5c0380f221f603f7b2010b03f58010729572306557eb01609653b1106462cb08ccb0394806d062f2b0704948096b09fc85216be8cf22658167f66594b082d0100c2e612a85f68291685afa6e03f2018b0ae4c9411030b0c40b9e8064c0f058040c012d09230f3)))))
(br 204
(br 184
(br 152
(k 6 10 0x6e07df0bddbc0e9b81c4c0640af7362185886ba0c826020e761f8b40e0122d2f72f89cb74043402ee8e913d5947cc76dd57a3)
(br 162
(k 7 12 0xce5e47190240e1600e5ee4a0f07ed96073f873fb1444e138277256253c8ce2505ee1fa17bdf97ccd192c004ae040fdc6402560f0021f212f60050216006046402c7c3e402131619c64127e0c8041e0e02456afaa3dcce5e0f5f911cf4cb399f85ee0f3012d23)
(k 7 12 0x1fb1db2cfec1c43aae4acba300751aba881f2ce01c3a4afa01c1f2268fd959c0b4bc67710e8e495f5bc52c05804e54611c7612252b4010e9697a880a250170a05c581672561fb95a9a038288e325ecf3201d44077d3f30dc430fc8587e0f0711c23ef9181e0101eac7303804b674960012d651f337cc8480ca38b5cc4d848647c19077d13)))
(br 168
(k 7 11 0x8b9461a0b938a3173383fb171c9eccedf323f31044b350cc19bc89475744107456025a0347c2d410b4960d670f610cc5d004b4bc0f9c388e7c1686cd80b48cbeb467330e928251f0144a2d2585a1ace1eaa304947e60d26d46066aa1d0d232d7d)
(br 176
(k 8 13 0x14451338f98f6670fdc8191f07d5a7e19ab4bcc5c0904f8fc04b6bc377c0787e4134303c942c07d592c1c2d2587a05f25e1e3d650bf6c4c56c5cc84819049f8190797838322099c3c6adc84c58010502f4a272f2147a4297b39686aa80096838012d4f8c80199258e1012d09042a09f815b380838783a02804ac018b04a03d600838c84fd03f5c027e122891c121eb38a22503e60f32b67012d0d610129f0b812964a0c95e9f0c84711e6c7c17edaa9e84898258b1f87e121a04c5189d78e8120cc5e1a7aaf552d7d)
(k 6 10 0x6960025eec21a15a5e05010520276048121f6290a4bcc7e568cc071d0a4f20a02c23e8fa0e965e206e0729378352c038be4397b1f0017b0d03af73612039789d83a0b8287cdd7ba345))))
(br 220
(br 184
(br 112
(k 7 11 0xeb51834093b1162f0e899442517b381d132082f510502c230680b2d9dbe47cc03a125f22622f9d9ca3be2be142b19abdec8504cac6605083bb5a5e03fe060c958f9c82d1fb898e409035177476fc09a5212f60123a2b13288f916458e442f38b701391f2b67b9)
(br 122
(k 8 11 0x3a5a074bcf2f62fc6c00ad8035e3a22d6c9c248b22cac192fc0c6d045d0c9160ac1edc3c7c03b3802124116400d28b232362c8bcf63a7a19c3c48b27104038fd646459011b064023a0602c9301090f74a21db878091650cf4641d065641d3f2bc3a5901031f6907e2d190645a4601c64021a08c590d2b0af012d0c8d8560e0325608c290d012d5b1d0160e80848647c3e4c11983aba08c34640d01277d)
(k 8 12 0x174320cc5a4d1c94009487f4619c05a40c14846fa025a0ce3719e2d268e4a3ad9c34a09d8695108d9d461e6062d9114403c1d44070660f0a4041c3e40a4041d959d5c2349bea587e21b81cd25215a1d3f0f30fdbfe8d14791387932c3a72df23e6095477c4b146767f6024326a819c94df81d13a085612d68fb56e416a082c23190193d158d5891d25017d01c025f10768e7f6024323e40838048c0fc250a2881a087e33f48073f5b190b2660756c94373ac7e4f159030129690d)))
(br 168
(k 7 13 0x720f0100d049c6799049b2abb78410250187da7a9bb79383404e3f1010d9d0be25a8b836748c01af89bd959da43fb3780b710e8cb168087b280f674b02dd90b407acd94b235508a3f62eda82d452588cdc351150c5a82128cc169c88c038b59c3eac19896b45b920386e232d2b01c572d1d016108c60a3926de4a08c3cc49cdb7968238fc53a5b362301d9d2d010d7d)
(br 176
(br 154
(k 7 9 0x48c4960c497821908e4b3d0084898812382c14811f82c8e7a010fc7300c087e008fe2ed4b5eb1cc731f80948c86828c4ebc74290fc345a9784abd5404e04a546090b21d3f4e8e659290d012d)
(k 8 14 0x4d948482daf0ddf1d631133b286160a4b425da8783896134c8487a9d6a8860c8245a7e1f9ae4304c5da883d7be1aaa0581480968383f75da804416aef8680199258293f37c52025a0d0961194154fc0f3a03cc0cc10c8f46626ca03cfb9b80e2f3024327e3e20c87c335503da8062c87cc4d3a01f5808061fd00c9ff5819d6622e5a862ca2623ad4377c1b818126211c02122607e823e13c564093f0104fd5901070d2969))
(k 8 12 0x18434434592c57a300287ed182c978777434a66410400839bfcdc3ed9407cfc44c01814046e0181f6069f8c5a093ef8370fc0e930165570863f1f1032600e7d4fc04190f8fc178283f191b81f60693570107296903f6651a41d568294a18ad0901e1d5d03c264c1fb06f5ee6929432f3052218dc93096506e5a93df570247ecf42d029ad1f0fd9bed5148eae86a9fdcd849f83a090523235434262c1bab9681e2b8e804c08fc594e415e04dcba092993016145))))
(br 228
(br 184
(br 112
(k 7 10 0x17412073901601393b02f0f11045e3d808e8191d01832012b1f390d006058d432563e1595ef60d8323f0a1343c62c4760846023a12198822301fe5223012d2f1300a0d8363e056f309074941d0320e1d22c0e035a5ea22b42c326080a16191f658160934916961f89160a52068b21202435a48c04190667e2161a44c96758fc48c1c97edb2f5929010767)
(br 122
(k 8 11 0xe1d2d2f006191b410db030537f4a36053b6562ca2d6c9c118056c01af1d090323a5781832564582b07b70f1f304074b202f6060563d024747cc064c0703c0212460586e090f91988164fc6412460d504320be27fae3ff01290d690232b0b42b191b0645a3ae60c8388e0f43b260d4b0b48e1905a3a6bbacac34a41694bac8c040d2e86b9e8580d2911808485247191f7d)
(br 162
(k 8 13 0x7f2227e9783e1fdba887e8e326588e3f0e02469431f0fc41c2c1a8f232e66f19cfe8c16a39cc7e024e6049fa8ef81f3feb0021201c2c0fa18bf20e320902433818380b49f89187e2960c9ae02004740e808180701334fd04e0503a4a5e7202bc99fa44308632a233065974665eb85f96bf593c4042083e1e060fba80a2b0e51607828180a7e996010f3b7374411aed232e60c9d81e19f5c641c01a08d2320f1f37c9e21980cffc1a6fc63d45c9faf884a3481a7ef584f10301ccc1d1c80e5e4bae02b60e87c0301af29)
(k 7 12 0x1264a14a8cd20614a8c297d2d06707eb0d3d6049a4ed94230b5445d6732e8c3ce4449928026f10330402120b095f5bc0010780cfc1d5e8c07ebc40c004cc060eaea20b424330797e401998061e7e006ca1e07cc0ca4041d9c2349bea583c9db2851a50a20109e7290f20a07894f21d57a33f3))))
(br 176
(br 154
(k 7 11 0x14928025a024940480968b8b7c1164649f23848018127d8553f593996bac0ea8cb400d7849489803cc8569739d14a188e00948489f55008b27e00b98e6522bd5403d65a1a01d3d931f84829552d4b)
(k 8 12 0x257e4a40035e5212002135e1bbe01bb2372643d0f4bd2c240f437649907a5e96137ace2642409a64247cca403c1fce96a088e99090ddf550260d0c4264fc57e47e123e24c80303ce8fc4030fcb2899b9d628cc93a16433071f33f1133ae7c013167f27e006f601c584819acd583e2c303073f10d01670012fa81a883cc048798b8ce5199060806acfc4dc3f109130033f1070fd040fc04fc424377c09081034104d32126204fd5901072083f1f0af0f13f01090d2969))
(k 3 6 0x1040c6e196929)))
(br 236
(br 184
(br 165
(k 7 12 0x2f5101601c388c7cd4665804a59e640cce833be3b07c7d40f05864fc44c1e4168cfcc4e81f030c9f889865e737dbfe8c0b0e42632013b45003023f07e477a218337a520780c520c83c8c0cafcaae1c5587206d21325b0351df1e40f391f3013f10d)
(br 147
(k 6 9 0x4cfa0d01a995109ef805510984c9ba884d463acacb00798361df47d51ab9282f51991bd320d6701)
(br 120
(k 5 8 0x723e87980f0eae80d96de1043201390d32c07a5e46123a2e83a2b19024327d3d1f13)
(br 183
(k 7 11 0x829b0900c67ad0b114643ece936de4c84f7c18848a337a29bb28e80cb3b88ca8a6082c0b6703144390153ec192b17b3cc8562082c0c2b1922d6e1e263e1fb0323785868820b34ccad5ad451bc3daf2bda44c064240b0c8f89832733276cb)
(br 93
(k 6 11 0x1b808cf224a3100dbc1a4128ea200b3cc8fcc349d87e23b5151a28321d994dc19e711898061f88485119012a23bbe1fb0243276378812b3a8243f033f1010d)
(br 84
(k 8 12 0x90d0fc5149dab658816f2043cc593f10106404d78eb2c3f10de04077c1885826124c91426d2ca01806de0c8d20b034517a6f790d0b203320c80c0e9bafc832093d133b01309df06a090d5581319df1f26c16228c9db2c33658093f1034a40c1f89ccc80afb90a090cde48504d683d0904c66cb4d32e1564af0f80d2b57bc83e1bad17426a08042465658c9961eb2fe2579967227b90f4567906eb4018d81e3ecb59e715e260347e22339991d3f)
(k 6 9 0x35406de00d443967991743226518dd1451a1c02438f2029e2de1443d77c2380424327e21a06c3e609bb54c1035d19c762280b2c643505282875d0c9be3f1010db7)))))))
(br 176
(k 8 14 0x32c0e67144048997c8121b8bbd80084d7b3ef833868b4fc4d5eb01ca40d14de82d0704e122699082d5eb354fc4377d5410c641fcc84cfb2c0cda833be01cac40ebf5808df004fcfc4243404ef8a4556715d3226764590910f06592b67012d610aa0701a02430c40e43e606021a0e7e25a806028b004620eca016070301eb6700c3fa16a0737030666e4131170a2cf3203f27e26e0913104121bbe018cab521834644327e9be8e12070039f8bac0183a78ac868094b48010d08e26120096826218680d012deb7d)
(k 8 12 0xb5570ae020e9b9f8efd1841693b024370cc59be5ac201937691d82d3704b0ef88a26d84347eef415cbc68c204243704c58b4093f0246e868ac20b202009bbd80114bacfe4376ff8b038017b28d5e4da594d511dbd41e0b4385a0d07ed1d04471fbb541a0200d047e0fd816aa22803410d018b0fcc614519c0c2640602821af6931f4aa1f4ce1a025a058070e184fa3a338780839f881baa99da421a087ee024c85a8a6ed56165ed)))
(br 184
(br 200
(k 7 12 0xd226a30d27f6219fc9480096a4c8612de0033f4525a883481e04860f99fa29487e1f3a3025bdbfc4b12d9c3f3290608047ceac06190be26e7f29369133f1062160192c2f995d0bf2010fc02069603bba562f991f9838193f369eb)
(br 194
(k 7 12 0xd8124c960d3528c5d0c8dd150c4d914bf6d70906bf5b4868cb9b2c3f103ce043506c581b264086e0d3f12d07d41e60d00c263f306bc8132d0c85a1afa7e2e87f2323e8059fb0d45abe2bf26f51aed27f2198945b1ee1a8b4331296e0a2d2fd05afa4e9fa1bd602033d61f5733ad0c3f112c436b86f58963ea06916bdcbcc4b22dd9960f1c28f5731f88c9f9d60fa9f888a0d4f10107)
(k 8 12 0x5abe204cfc3cc7d43f317c4dea1e603f5cdea1bd601a4c1acb3b4373e9f8f21a021fb6fa300d3f004b40f071f303f655969da7e3e6debd06ed58b32c025a01e7ebda33e84c1c7d4030680e3f719c0c1a5fa1fbeb4b28c690d034a3936587edbc4b02c343f601a1f0e0e7e20d3021a01835bc0d058d2320696b9b2c35c7e1b0e348fc1b460fccbf52c1c3f7d67f62280e7e61302c3204da46e3a26544ce0c898f8fa1b898080f5133832260ebe21f98031f03b385a370c8fb260e8bc1c4f6c00b78073701c640b3ec9898de8a4e1fb9d)))
(br 168
(k 7 14 0x1f47f60087d9f8808b308fa9a404fe49d7c420803278b498790d13bd8087d813cda09fd8fa3e80d1b78c230f59bc5533b547d52c6719f7c0f55082de6aa58435d04e6e5a8ac224c379381808670341006be207dcc8f6de45376965)
(k 8 13 0x2064c7e15c0a020e00a021f8f80df4c05a41ca68c0fdb7a5812190526e5a6a9f81b9394c9b089616a81932181ca5a4cb04e04abb7886d23ec2025847eef45d0fc45a3f370bc41c03828dd377b178d180e936732600b271f593310a1372d03ea1f337074264e041b82c5e63dad433546e03e4c24fd15840c9f81c1fae8656a0e6520fb1924e04193f007d8eab8c8290a43ed5c0c1f302c3ec141c04274581b3f030a64d046bc0aac02c08055f9071f8c80e039387e817b0337456965))))))))
(br 184
(br 122
(br 154
(k 7 12 0x4918410cb488219350ac36c85af932b0f90b1f0d401f30799586d39a8586a13e2c2c8c09e16191b0f9a373006c0c3e4a4190033f090da769036060ae9c34326a00f30495868669c2c0b0d4171603faf2d0f9a301f27e0b0923011ba02033169e06a9c9656165981617f48320bc30f9a307)
(br 166
(k 8 14 0x13c0745e574bc2398192b0d4982f2b0247696f41d5d0326e2781612021c4932f2b18cf611db86f35bb982c832e046e643bf10e4695269e3614647376b946e6123a7a18cac0f0f456336e158f43dbb14456c608c24072b1b8ed2848c5a78327a0042419371d06417809a95c98f8011f64845a0c1d3c191f2b0560e1f00fca03c1c5b38af092441fbb0f60c2717c8ec59b84709228ce4fa322c9eaf0e8087a36d9c4e561d19cb67b2ec9e2c64af0f722278b411b03)
(k 7 12 0x18c4f0187e2c4f228244f0fb1d78123a01c45c194ac6970b4f0e9785e034bc3fc1d0d4be94060081c3252858f9581d19bc83a08cb407352b2f0060565f7f4a36578e83a00926165603270900636821a82cffe090dc5b8085c581b91848e942e94c81587c5a8edc2f6f8b70f8bdb074f07ee3a5babc6f0b4f01801090c8db930b2b006120b00ca3b7070f1f0f5)))
(br 162
(br 212
(br 114
(k 6 9 0xfc7cc1e6026a00918012b004242c00c3c1c039ceec6601cd4e65e32025cc2c01ccc070f030169)
(k 8 13 0x3a20dc88a028592efc009147467ce19802692f91dd0745e00f6c03691f074352f0020b0f10eb2c15be40eb7c83f7e05b483aca32e876dec0386412160bc0b5b25017d390660040e945ba440def6c5b9e8bc04918e81d96df203af60d82818410140c740edf2d2178cc024f55e0602faf206c3a415b05dad692f00c7c178788d20f1d0fd28036900d95bef60040df544005bde40b0d404e4dd024012b0b7d01fe1f2ed682b1041d011b79036927))
(br 236
(br 127
(k 6 12 0x55db54694506e2b1f313c4af376937809c807658288a3480bdbc845abc3a6e1b5b02801691f03c1b797b510fdc0f0db493800a8b070f016967)
(br 149
(k 5 7 0x16d590c058fc7c241d99774740503f6f317ee8ecc81fa271ca3a1f3985)
(br 171
(k 6 8 0x663cad8021205852025602ced9617e4ac1203160fd812027e07dc41905c2c98028701ea67ae7521c170a35c641614808d73f1872b07)
(k 8 13 0x15a051421fe661ed16660582ba8020b0904632118082cac2f1118e80f38c8b5432ccb01056f979004161682cbd0723671e5ba0f816cf33ce3e65780e660f4cc04a8858135e3fe2b40a5b04a88460b6771005967201c4e0a670f19cd3078160723bd0ce163721c37010cb09e8325ed187ee02169187a80a5e221e8575fdc45999420b0507ec027a1e86e0b050903c0f509983f75f0a0041f5a3a17895f3eb8163f708c161219c64ea0584c587ee3a8242d7dc192e9966980ba8616500849f87ee15858ce1e0e1940212672db3))))
(br 204
(k 7 13 0x7e1e0d4fec0640f0132c0f01e939005e58595463e6076642f0ec28cca332bd805d697914012b07c584b51e199665009f96ee8bc401a89e402432072f196070f50f9f42c05879809c8faf2560320b9f33f00f1f31c21e9eec20ece1f4bc095101c0f301672d23)
(br 220
(br 176
(k 7 10 0x659cc7365af887ec190481686760388e120c4e686820787612169ee00efc0fb543d6e4d2208642b428cc2df57e407ec3d6e4d59f13486a7504b0832097d082a2d5033f0cc0b016b66a732503a1f39991127904be8623f690301)
(k 7 12 0x1c8f99a404059a74c02be206a5e1aa88d28a0fd85e983a091d47cc1d85eb809078d8b5051cfec17412c27e69015979c8d2035135190d4dea1a87cf4c350f0b022849ba3a7ec2024fd0a0369410d435019c25f11f3d300d043f208d4391f307cc7e061e02ca34864351d8128501b4a082f13f1a837432789d866199a904371f81b48094820ee83e1f8665996026a0ce5fa651f30b4b))
(k 8 12 0x97c4038783573017d60e5fb01e2d970e7f60783e70e5c8bc5bd57a21c047504bb4badeadf4602c7cc0fddc83f6c3d696518d235ab0d4d20f076580fd3c4d43cc1ba038fb2fcbe9a8038fb2fc807c2d3d60252007747e603d0e0780812961c77504fc6b9af0a8201356102c82145bfc520589e2027e27f2058dfe827f61cc060200c047c8501a0f5b48390b1a87933878fdc6a807840f20eb9ab08410e9be5e41f006026e7267691f365)))))
(br 112
(br 114
(k 6 10 0x583e5e6580219058f9c8667101cc776318960e5e0a01b7439691fb89e278664f1f3e536f64051f0b8b0361f0b5117405051a569e1016585b918fdcacc6051faf)
(k 8 13 0x5e1d075bc4159787401dc43b460b7e07e2c7105014779f74056026a3e1fb8e81587a8320b631f00c7415a78563fce760e8f6bea3f713c1f2bb708c1f0eb2df83eaf11474008f95f3b09c85082c256c0a058144581c6c031f02c360ad20741fcf81c469e36568369e050b096f30741b14afeb169e4a578743e05828360d8481c3906c8c2d3d8c14a16020583d68070d918e53c0a1d2f51))
(br 142
(k 6 9 0x790dc0fcf4e762cce4f2c20134e020385be95e2bbc8250fd3c8de2e7571da3005578087880a03104126f30781648afa8290951f3b1a78d95a330dc5b07031d51)
(br 152
(k 7 13 0x1ced46378019bb79cb549c0493e840381878766a8f985a8801d3ba802c3d4bdc0ba73701ca16ef386e174074e0edfe5200c1cec9c00c1c3c3716c1e843b0b51065d097bf38030f1fbb76ce8d5c0c8de847eec20c8dc3703f4f5719e51044f370c9e8824393c407c915c6c15740ad3f957297593803c1d3c823622c74410e8d81d1b0737510369)
(br 182
(k 7 13 0xd50f90240e537e00c3e40317edf87ed44007c99f87cc8b88741d27e1f23e603a5f2e90f97fe70f2662d354943941c361e06a22e81c118497474818030f231fb8387c8cb0b0fdc3f7078183b2b3ab8933524c46120299c0904a1f4bc21a86646028787a81e3e0e49aeb0860818043f6278cc1cd449b547323250b7d)
(br 62
(br 212
(k 6 10 0x2e8d2060588eb4191180e2d5c016f01c6e01c0fac2502501371046c208df581b4a88070f1182d9c1b8588c3508c32935725004ab91abcdc4169033b)
(k 8 11 0x87006d2ca1960eae01b49182b8d23f6e4a1b8231b69035108c2325004372303659d81605b2806eb236705d0ac661cfec248099649192b50594cb23611a469230160c90e06d2ca2dc945a348191a880b6505a1246ce196320923610043f6cb03f6ae65124ba2ec38061f6587ef97b9be691a4658c996921e32c648d5c3e68c3cc43996167f61057465b389c2d946a9a83f6cb0f50fdc160f57a36f))
(br 52
(br 212
(k 7 12 0x326a662509c1380a8b3901671ed161b22e3e4830dad84f0780836836ea2061e4332f341819963d32c7cc10e48379010367004192902d745b928f8691a7ac4586c1c0a79290103270941d3d0f8790f1036d30606a2ae0bcd21a81de4cc1a8c816352325079013519c511b69037d)
(k 7 11 0x2e82cc40b1a81fa38cb547fb02c9e4d5c94348d464650b5186a0f037356312a2ccc05247308c04b404918012951852237d3509c01671167b1d01eca0d8dc8c0545a40c3768f5c4965804d482354d4520584a6b46fa03e162082d75943e809484912692ca1fb659e816cb1fa3576f))
(k 7 11 0x2c0f64a1c3b65859fd8ba1385b2803411f404a413ee81ee973b383a1c43a1f25fe07ee0b712b07f382d6580cac65c99780b710e92926030f2757a307416338c8170a5083cb4288b72b1783c9d5c0cc581402b483b399b2c126de1ea4e0cbe99ca22dce411dba883a5f51fba9441978b6020b9313c66adb7275725a7)))))))))
(br 176
(br 154
(br 212
(k 8 13 0x226566a0bc94640618219253f04a3326bf61a8dc0fc8e656260fc9d2b72b18d6c942f4c0995e060187cbd80f35a8c8012b2785f581f9131836e4a1eabc0cfc178c8012b0e93f254f0b93170010d191cc3f83ccfc04d46e071731900958cc0e69e7e2e5b978e6d200958983e2008798e2275b250b8b0fc058bc982f058f816a155008987601000bc9e9782e4c941f80818486e730092fa10bebd5409012d)
(br 162
(k 7 11 0x8b0101d80764ac2cd40f4bc86aa0f882c7e7627e8f47e019d803158b82b01879c5ceb98161590c5c0b00cfe2c04640f4bc9b9d731cc04b49b23b54550fd87fe765e00cffc043b0b0907e0adce2c640fd9f8482f732db3)
(br 122
(k 8 14 0x39804b4dc21a2c3ea00879cebac96162d6ac1d096b65eaa010909f0b0a22fa1095504f0b9f16b9d986a1cc025a6e13dcd30f373008eb27b8b93e3f8b550b7f09ee65507e123e0bca345a7b982b0b1f0ac7a8b06c742d2f010f30127a11c2475161cc2e2fd04978123a1fc062c3cc1d0764c3d0bc24b41d198be2d3f76c371793c33550f80322cadfc371a82c3cc06dc0b0b4dc448bcd42513e2456165fa1b82e2d460084ad8012b0053c5a056173e0109af0f9)
(k 7 13 0x873aeb31168a325154b6cc0a4c45abfe432f68c1b8182187cce8a5d6622dcf00c5b660c17f18b4992835870d5cc62579b83227abc046c0c50abd54af012d8f11700262075e4a204ab8e6011fd07e47a60b983718e7816fe022e4a1b80212061fc04b43cc0fc8cc2c2d094b))))
(br 166
(br 194
(k 6 9 0x1c4cae0480402944031732820380e3e20081cc451b28040e6e061880e010300e06260020e0600a086e781e9bcf83307818019941310f9)
(br 114
(k 7 11 0x400ab8393cab8b80e3fa4a1c87cc410c827842098de851a5306dc51051f990326e2bc7b4a127094e3e6022610d1610c5d163270845958585e1e3e60e02410fc16274bd543f6507cdc202121a0490445a0b9851196086351411f14429d446d3c1e330725d1603f289719a2cfc7a0fb70f60c45938bfe0cb799326f183511b0103)
(k 7 11 0xc350402d9434260309009138b8687913868180309130106e0be6406123ffa78b82f011b81d17a183a2f630384898db170030f9011b89bd80dbd0ddcc8203a0d82838081b01090151682099b8193a7b80c9b804124a06f4ea2a30357)))
(br 178
(k 8 11 0x19d9f6b2c39a8c04a1067179580874f4dcb40662d97d09b8158b87b39682794e789e1f0661edee0cc3f86cd2c1c1f9787f3e0392916af1e87ab351518553d1c2ca7e5e012d091044104bd80e0123e23e602384043f7084b283f2a84deb381f84b2baf5400b28820049c253dc0938473708f98080e0920deb395a06cec27573c0900232098b1aa012beb0d4d500849f833350c804179459c3c1c1f978042a979440282288d94f707987ccbc0af853dc3e60f301672db30d)
(k 8 11 0xa40767166165080e161203b38f981dbdacc2ca105838b82632dec53824169ee4e2e0a3663e602ecc5c0f85b3cc946759fc8020905d381696aefe004168097879426605a1e5e0b4be8424d50244e198af01c3c7ccbd9e9c0799c5a3e7661a078ccad128cd3c4d907dfc2f0ce2c7cd9c2d542f2bc072f671467c4a3149ecaf67b913cf6670ce561da79f8065e62e03edb63d8f98980080d3dc9c5c1308f53dd1a7b8b8af1c996072fdb2745d9e6416b380601b2d9c3ec3da3577f05e1d4cd687e4583e7925b3a83998679d1b39e1f3292d5537))))
(br 168
(br 196
(k 8 12 0x58420982fb0e0b3fb4e8623ecf8b3610fa300fb4e988586aa48b5844916aa8072ab3a745e1c2d013f90304c5a59504370b1f68c1b928b409d05a40c05bc005d6d2f600ab834a08d203d605805bc9c059b85725015502caa0ccdc138081b4b384e8cb061c0e979138b81b480bed380b550163e2f92741fa3a513e161b804835ef62e01774396913e86159b8079f050b6799)
(br 204
(k 7 11 0x1ba021a02c7c5c0b2700b0102c7cf605b3b7cc8660a6642f5ea106e669b1749433c2cf8583d549b0377406c390f3e6afa0cc7fba00832dea1f9487e826a0647f4248b4645c9619504021a1ec20586117012f1)
(br 212
(k 8 12 0x64e02d21a00e6e09c0c05a59c0b04e02d2aa0dc04cf6fcd86b3e26cc439b7d7dc0f0e459cdbe02d2fa0dd546700c346706988078703ee7cdc12aa99c8b3d99c6720ef8680b4b28ce9602cdc3287c5d0455570166e41271559c16cdbe812859b817019381a0367690fc0d1040da5f405bc00b7954009a801248c8cf75f438532860f980d3a22f0dbe8f0e320063f0e02f76066282208823a01843174f074507e6e3ff00f840341057174508b0fe10307016929)
(br 236
(k 8 12 0x3f302c1eaa154640e439b904553384e1a02d210eba375501040c5f84043755338038b10420f080bd8027b1040716ce1ad2ca10774198c80532aa1041880aafe101035f10c406d5fc202067f21ec5c4101b3cc8020300f018ec38c40301410d6929064190280d198b5f7004b487073541fb411141a2d01eb17c41cbd99e640f450640203c740f43410d65003ce009fc81697805041935992961)
(br 220
(k 7 11 0x41114043ec61001a09b8087d8c22a9f66d927f63480d017d9d3f11920ff7d1cfec0fd077d921f626df67434abcc9c374742d01a0bece8164c8276903410fb016f0160f5506f06cdda88a1ba4c13a081b784581a08680b48374506a6e0f011aed54916833878d75c340f4541616500f55674b)
(br 200
(k 7 11 0x676f80b5d02cdd5427d0b2443086821a228c878920090434d58400b0801df2919c009480103a500e4c5d7c427c6402525527d9e6411682020600d04dc01936f06e1487e84127922ae37262e378c3beeb07d93a281165ece336a3703f0a45914740682074063e4382c140341010d69)
(k 7 9 0x37cd20fb0021f67e204e1f602de1570cd52e9845e3d61559dbd2c30a8461dd3f0023355350825e0dc64cc0362e9e0e8a708171381a08078ba280f17030701692908a1f63093e4ff587e60e1f67e2002074606f163f010fb6f19c573381b552c191b9247d115a7ac010c8fa067e2d1f405ccc66842b80d15a400a2e06d2610f07291f5)))))))
(br 196
(br 182
(k 7 11 0x3f0103f73e2b99c3f67e1603dcc01179fa8415c98cf3216120fdc936587808070515e4daa12c22a9054a28c240300cfc407958387ee5181bc80ab83f7572ab386a3f6922080e12ba07e06004fcf241933500e9e09005f6c4d3c13263ea1fb0b7d)
(br 170
(k 8 11 0x6983d84378721c1e02920793c0387818fdc6e620f895e0c99cfbd2dea3a55e6f0e01c336a1f3e05e69510dc9e050f8bd297ee706ee22ef66fb3cc87b0fdf7cdc4913c5e16959b80ba7bb7cde7e6433818640227916066ed20d29202278dc0d81da5df6903310323eb57489e031bd7cfbe898020145c7cdf0dfed2184dc79014f5657b0d26edf01ec3664e04971930184834c3ef9b80e81b480ab87ee07845b7f80b48183e010b61c266ece0173e871f02c620dc949203877305b2610edfed20637017d6f)
(br 166
(k 8 12 0x1ec14921307d163b3a8bb1f64982ca6206822093e1d819b8431321e9df4640e62686fa2481d87d84ae69e090e74e873e6e1624c37ab1301587d89c981686373106e0987d9f882e137910c37650123a3304cac3ef8419826561f6fa9217e5324591607df131fc9884ede06d446f2703662d31b6fa4b93c58987d8393b37d4403ef9ec4c27b826dffb609d79be8a23c8e76d9c15874bcce50525c131d41c58070762d6dd236458363303ec3c1c8b1920db93d38264886e1b510dc51488d89bd86f7903ed455c0387d938c16f67650301)
(k 6 9 0x26a074e32c870826a0f01490fb21cfec0106407a4809fc81200a7b802cf3235cdc125d6f6561))))
(br 152
(br 178
(k 7 11 0x1077da4411b86e7e0f1fb8bc44107a326ed2ca09c647ee0e7424e6ed53544e348121eaf263ea3575cd5413547eeae1b83d9603504ec3f77a06fae50a0938121fb9b84f6950a0bdb54370786f423f757652f707e4e0e64f260d0f1fb8411d0f405170169cf)
(br 166
(br 194
(k 7 9 0x6e010ddae570040c1c18ef8708c46d3c1ef42098806c0d041401f08380b28861910c1c708c80df081838085706c0c1cdc4f00127038b0a23a270541a7082ca0c80c218b80d3c1c572080e3f2bc5ba0d455c3f27370301cf)
(k 7 11 0x1d8b86e26018069e019b8ad0500a2e33c040e2d049c41007df370099b81ef8080b05209dd380d8280d4f5314138403c5c1407be0322e0a0288236069ea020c8268703026320ba787a09d071602069ea6ecaf60431d039b86fa709f3c04fc408b03029fc81d3d0187d80a880f01a3650040c882070301a73b57))
(k 6 10 0xeecc8de1f9b28df661455f3d2c6f04f56f57df05e3be09e1d572f14f5655eace8c34c820b4cdeba85aab8a10920efae820a7bbd87e652df142120b5775a73b)))
(k 7 11 0x611e4a20a28a781d510f25117c8293e8f7c27a883a03e4dc149f46075049e1b82809480e5d1e402a7a8b489e1983de473b181c768d5c02808ba073ea583a3312c415f10259544070fc240586cc0d2a81c6b5242f70d00e960db335611fb)))))))))
(br 174
(br 62
(br 130
(br 91
(br 166
(k 6 9 0x2f1908d0462330bd3f9184a481971033925e0c8a246124a0154a3fa118a61ff14c4102d3e4d2a881b1f0aa94ed105fc16ec14f6222df2165342affa004acd3e48885f34d53a57b13)
(br 157
(k 6 10 0x150f8d1c416a10243c7d4090321f1ee9f1044319a17f0044d9369a5e5a178c84d57178782f1910a661fb22377c7f203e68f1afe20ab432332b4bef50cdf05e5912c551ef4017f0923)
(k 8 13 0x470788c284acb41f25350ce2f33182fe233044622260ca84190b6191aec8891928582745947c332de9182a08c942bd208c9595fc16bfb08139b13a268213a82261285a382609dc92da14105a1816251506a2613a83425a3202a8fbe0c965342da889fa652f2d0ca5e0c929084c8c4424251fa8cc20854d5420b1105a0a928880f530662b1a104d54212858321e223ea5fe1fc825158d0820a430945432233a0fe57aa6064840905864944f901619bd1efa69c4dd88b28e192f713113b5d)))
(br 131
(br 176
(k 7 12 0x37c3d409bd04c96fe5e0faac5be04de896ff0a1425a15c5e5a5625e485e9994d5c21cac4d17ead9697d583816c97652c5736614c42c2f15fa40b55c6c5707ac2e18ae1317a42962d5b091101f31210bc942da885b050243f1604979389b486cb954ab60f585073b1026f44b39ecad8128d0b64d25509687a9794a56d58bd7f0916d0a2d9290a2a33d95749)
(br 196
(k 7 11 0x920b42409c985418a04674f620e588ae2a920206b252f9315c540a0be4c1c5d4d6ae2a0e0e2ae2a929612f648b07c95d423928482b931f1117ca3087ad081f1634eae620e2ea6b5749a58385838a7d5c9417d09680f520978b14f95384d2dd08362aa6ae922387ca1411319)
(k 8 13 0xd21ac1625ae80f515490144b03d524547d4bfc5ea3962bd52d3b4c694a1c4b6ae1ea1167f216070877a0a9fcaece8073f901ef4c22f55d74ec16e9544055e9174b76043a51f137b6953002ab833425a016ae2a1790aae324a2b8141860e09574b150bc647d4bfc0b05b763202c329f24b2f3d8258284816bd8285e960e0ae4c2a161a8caface8238488e16098c97b8570917a265d4115c647b0ea4aae174e761053e42179288258ad819431f1624ebb2b136911)))
(br 121
(k 8 14 0xa32d20260aba09849a6355684d57330b27c122b0bdca13e724ca9d09158989d218496a081ef6cbcac662506a0a261787d4419d2d19110322d2f0322d2fdb064055d9d04b2f5d3b09282d2a6096b412024b5042f014d401ea1e65e5a8202b530f30be9cb415b892ab8cbf849350252f9f248c84a2da7c0824b0f9a549bd2f2d10a164285a495b5106b2d2497a96ca24841112d5b2f0923)
(k 7 11 0x59b016445028f32122b410479911c4c143f8fe904ac642508c13350c95832412beae24957ad0b07e407e979984dad9181ea669207e499057b02b1b0a0b20ad6099d97ae82b130415d059969af))))
(br 136
(k 7 9 0x2514fee703ec038aac89ac62780e2bceae2980fb010247c0fb61653444d693c541b0247c0e06ca278093d158ff3b080da7871091f3d11cbc06f9d3c33279b80fb7c83fcee2060f8b2168b2b50fe71b0037f0f071557a3)
(br 112
(br 86
(k 8 12 0x578d2174153506a12c73603858691dab8d46444348080e162b81330b28274e6a32fe9e0f88c6707886c318581605919a8fa681f13338c958512f0a85e5b196d8a21e215cec2382d359c6eb40c63ee2070b1641f5169116632c8208dc198d45a40aec636318fb895a04b1838588807c36d2a232348081218c7dc4ad07d5a0963070b7f045964c6d23e266701bbd09128631f69512303)
(k 8 12 0x2bd9441502d232f5103243c5a5ec1422d88cc11efac43addb4829789838232f02a5e8b4f022b1bd81184b197df9441484288080a3e023096314609637bbf023632f5121af0122a13c12c75e2787612832f08c76ae2b55c0a02d7b38061597a2c00212196917a463b1340b0084b4b1bd83e04af43ed3760a2608abea07eb4a784622c1822c6af082ae4f032460590402408cc1832c63ed20606fb57196905511b))
(br 100
(br 74
(k 8 14 0x17316575b1120c02a7ddb81312888261281515d431bfa482a5a2b2f0165ee0bd241d97b889182f3f50bd8dfd5d7d416c4c01adafe87f03498b0deb730909785b7f50545e5b3f5572ff093111d88c0b11bf9782a05afec65eafb605e052ff6d8fa8c27600a5fe3b6153146612f6d8dedb9d0bdb6762204c1ca32109f60a2b03256ae0b584bd7d5fc36c442bb17b1791d080d6dcbdbc1997b0807aa054cc1363ccbeac25a2fa86f4ff13e3cc2300c66d6beb6e07f2ff1e65394d7d585c55c198ac0b760c60bb61d4cc39df86f3fdfba8287f354fb72f1389)
(br 122
(k 7 11 0x179c872de04713be24c6e232fdb37c0797edbf839053d87217c4db85e39e900a720ace44d0f2fdbb1070bbdb2f015ecdb00b6ef74216decf40b24c5b178176c440b769fdbc3505e058d4157f57ec0539816061185ee226ba60d4bc7f0d4bdc15aec4e484850def61e158230f918c57b622399d44f91b88805318595d889b5d0485b050b6f391f)
(k 8 13 0x5fede07b1e9091888851790a2f3d8780f5f5119e90bf825ab838119bcbdc1905d388818064e47dfc02ce47c4494b10d51f0b03c1c45142782c32fe1c614457b0f01e0905865fc3a4153c44f40592dfc5fd0bdc8ad67484889c909d807a99134e1f5700fdb5301e2501edd3832016c63b5303228f87ece40125fe7ea2a2f42871571fdee844f3891a7f6b032fe127a3f9150211214563882afe8197f6b049c90b0df80bd7d42f2d97f878062dd68bf4e41c07e8c608a69c9285716c443c5b02c0b116339031f51)))
(br 94
(br 196
(br 74
(br 131
(k 7 14 0x249fda38214753807611da7c8c8311f10ec1fcb1b0a38162033f910b1a3b09bd3e4308380307f26f7036300e0d84ee9c2c124fe402c0de43cd840324975bc6f21825018dae90614a3606f2c34e0201c0cad31a48164903f5919261cc0c5d936fa3)
(k 7 10 0xad5a324a0d361531908ec682055e4fe211c1808189e0e2875a924198c23e57d5c4475a4a56805797f12b60c03d390446518c23eee2c606160a84a160c6423b711920812a302b491916f591d08410300e9c538c80b7f1418a90419199245a3c98c0c8fac018063200c043f8818c8a86303413f96120c150b6f89))
(br 102
(k 5 8 0x961e2a5083c12c6932844b0fe7055ce636100f5f511b181f2650871630fe7a3)
(br 81
(k 8 13 0x6504aca321e4d424a7c87808ad3c8f3124a29c4a0f0e626b41fd9bd95e40c2c0a9e42c13e269c642e81e0e021e51d4e32049e422056b41becfe585e6242c0ced4603c5401ad0541f460775a16930097928c1c3c54a709e8e0f31e69d8546324a009150f015196df803878a8161500183150f4908315230c65680ae9463c80a48960e1e0fb907b6224f35a630c2121c47dcdf62306ca1606ce007934f2508c012ca22c6790b29c46610834e76d20ec0b048640f9fa6fb110a36fb63810f0351)
(k 8 12 0x18061f21882cba6689106f6633d126232539d0606720786e1925063391e4c6590f510f2162e9843c71891cf3819d81c8ca6216016100416ce0181e01027b849c8185b08030f03c8c16ce05846058187a8d39461b815753303c0ced2c1c07978328907b8926193914463714481e448580225878c71244859d871ad2c84b0617d4458d44318240e1e38a0c89630b6739031f))))
(br 184
(br 186
(k 8 12 0x4701262ca51946c64226c12cade186650903cca0fce8a02c328e02c0d940185b78a309006c6164f8c908030a8482b5c40f4c2a2c74c3e21e16588f61eef5be37ce328a5ee1744621858461e8ccf998048a81f2736144248c15498588907938c92806e698dc0a3b4a088c3ca3913ce0791b470f271920c6901c3d34471d74c7fe12449ce363189ce71b1a5c584270dadd68581810e6c218d89c64fe562d21c4640963086611f1d40543b101c714303ad0b45a7)
(br 102
(k 5 7 0xf107421b69eb04ed2c203307dcafa87a0f7fb23a3)
(br 109
(k 7 11 0x5610b064a2d20323d6944b8827a899c64e431a7878320923250ca460a94eeb2718d45a41385183c18a9446c17fc1836c6e21e1c79cce3193c483185b2856b285f381e4180965630b671c4b206da417063fe97d40b0781e05b2dfaf98d20b6fb63513903)
(k 8 12 0x2d00645691187a24569266c946122a1e922896851a48243c18da5450413d685819468a214646911d68d28a2b42cba090716128b48e446324a2b4ad630b015ad0b8900b0c9fc89d84195169145464606ca36003656133c48047d6961ece03c8d45461f2184e401b0c49a446a62c406d201f5abeb122c406725880da42d2f43c1e46c3c0c8d445e878167200c3c17122f50a5e81c49622f8818791b386c9a9a4640498c1bad030b61a707))))
(br 166
(br 98
(k 7 11 0x5e87d87994b4e0760fe43ee7c64940f309c191b0fb490418788fb9c82c8fb87887c3c410798388c81f68302df6419647dc6c0d4cad14a124a33116591f701ef41f7391e841928fb8d819182040cee9c018d97cd9429c6cec13c4103811b0fb6fb00d8cb2b58f432816761e21669c9ca702c32ca36063ee24c3c078823702060031b710787d8391e8ff80f9d31b3b19bd45)
(k 7 12 0x14328a32818d806029e9087d842538840421be14f50fb65031f701f47a700f8c9be068f4fda0cb28108834f1b1f703533f914e94a70197fd6509a633cab5ff69cfe400f4fd20a9c6cf6067f2a676004320191803a7451b00646c1e8affac2ebbd15a3606dfc4c60a19a6841bad3c6c0c7dc0ac9453031ba527))
(k 8 13 0x19142f43c8c76892703f919071031f70b2f8c48e4a55e91b3809d143cbfcbd03c163ee1da29c80e1fc95b5606c3c0d248d443185a843c85a845e803a51f58d298797f803c9ef4a131ab69c2c450709fcaf46c2c06de49f2513f95e8781a99d80545a10bca324a031b6fb0b925190191b0387809833185818fba9815a06361f710df75a0a16048668514e4299940b0ad0b07b9c0d4cfe46c1640c3c43e01406723629806cace0074e0e1f14ce222a78df38fb801ae4ce273f953bd8961))))
(br 64
(k 7 11 0x298f2c2420bc2b1b02b2f02f5d0909380f014b9859fa10049087d0a487a4a5782dbc909e81a890a01684051b5b006361760a5f32ed5e36f62197878f8208646eec20d0906364e03fc1187c193aecbcac32bd835822ffef2061062aca12bb1b0ba19ab0b2328613ef6a6066ec44247cc1208c683d3083230f96b06341bd9454c631109213d13)
(k 7 12 0xc80cfe59400e14033d0fb21006151b509395a272b48a09eb40d6c850848545a104119213d116b63d0074529879046c0d3c16465140d88a11391900cd58243c6c6fb394d25003c1c390dc08e27f2a6650fb6fb0076fb0fbbd031f51)))))))
(br 69
(br 136
(br 58
(k 7 11 0x5e1d0bafe76961780312ad80eca3b460e966530248a1f7ce136ba7696248051d5d08ae2125203ec6e2006e71b5d0fe1e0e2a3e8140e3b46ae01245e70fb0669200ae85e1252420254c0702858030702808160945009655997821415302404031b924128a52298065994c242c048954c257f017d39)
(k 7 10 0x2dc40ce9150f45e0dc247a3a1fa075fec2f004741f6007ad2fbf34b0ba2a12824768c3f400c2c7c3a299fc040247c2c04a980b7c9cbe8453e8e91f7a31d0cc3a4201606e2a100e060f14c027d006361da35d155700e05010142c5e99425140f4242c04a983a097f017d39e7))
(br 112
(k 7 11 0x2b897514f2e483bf2b25c420a07e8aece1301fa9e05516900c0487c45d01838e8989ea2039a8b107094e231838185828b4a7ab4338581919c82f0cd5c45279cdf9763301ea5d074f1308212ad198492f25c46122e90446d2454f51a1)
(br 166
(br 152
(k 7 13 0x74e40cd083e0faf40ce49c0334362609ea7811191f51065393f9074f21f6004a034f119a77fd3f9393b03e4608e8060e1c83e1b716fb4f50c340b283e5ac1d47980cd3bfe9cd69fc948050cb58c1190dc1bd590c66b47cc11d6847fdadb105f33f93900411190457cc6c1e064e0bfe9c7287c3b53bfe97fde8194fe46562be6220140e0cd086dac1d3d1f75157)
(br 122
(k 8 12 0x274027f223298531f504f573a0e47c0f4e220e43e44e0c87a021891ef84e1eefbff8191b07ce40b0c806257f41e87ce44e9afe0a2368997144f47dc09194588590444c17f182fe214ad2e4e46620467a3fa0ac3eec1d1fcbdd207dded82dd08f5be54415857437608d6c57125f20ce248d1c4059ebff87a9afe3fa078f5eefc9705e9a1782a5cac9ead543d056a12f9bb0bd42748d9d27a15885bb17d085e7adf20fee92b2f03eef6c84076ac7c0fa1324be6026bd4840896c2f38b28480cb28490b7c8aa18eac123e1d7ff3d51a5)
(br 102
(k 7 11 0x3d5c0bbf04f0b5d0c365014a73d7f0b0f4041fe7554a1104f5448c241f07c7f4820549d5c3cc4049293c432088c272a89ea2334292008541600474f2363c9e8e4118d80b1b572703)
(br 72
(k 8 13 0xac59c7dc570fb8ab7a461542c5d010ceaa46fe0a27da72302cc10491bf8017f6f25002c11d3c814d5d7e36f23f9cbe81f701fc8c9c86d4c379c83fa72f98d8092e16feae4e448005fec6de55c4e004a602dfc8d5ce59c0c328c8864616b56430491a89362329c076503b5762b5155fc653f421aa8581f752918de5503c72510ae06f34e2a9d6fa46fe0201c9fcbf8193807d287da881cab81a959c56866ac0e1ff95b1fa510100619ab038725101a77d5349)
(k 7 11 0x3f8273303e270b00dbc93bf8081ab84e4b8f5641d13ab8a228ac8a2275709dbc940f4a41d3cbeab802ce44aa801ad08c5719a115c3c9c7f0e2862a8ca994271650245582494048c004248c0143a7514909c3cab8570167016ae1b27a7031f7)))))
(br 130
(br 122
(k 7 12 0x7e89a0a19007ece88856fefa1606317bf8476d4a1fa467a02cacba1347a1612048ac66845e91817958387a5d9585bf8d921858511b190f67609f6e744612220f9427aba024f5243c07e9e89a495b0017f11be958921e1050c6e136ad3601055d1fc820ccd4821b82d58c86e0a207ece82cd82ca119110937a11230989)
(k 8 12 0x11a082c26840501c125d930d60b00424baae2a1e06e23678900aabb5839743c1a8597684cc56c4a847502aae165d0f2840b15e4c058255c543c84c40048c241d43c12ae025fc463fa1609a42ae9d4cc1e16de05e856b0f02a160f5d02c230f0084a5928410dcceb4713d0cc00a9c96febdad0423200849e9187a330b05f5a1910c46448bc64ce8407f4bca61d685fc640044b008fbcfb8024e284e2ae3d817f930435609052c28755c942154466ae2fa1d9230f49))
(br 154
(br 122
(k 7 10 0x3c81ea120a5fb6cac1f13c0884828123e1248c1f13889a87a9c8191f07e02fe00dfc0207e8e47c2c0e60d26128254474090fb8f919e81a825cc0e220e8332e20cd43256fe0e83a7a00c074f0b971f70fe42874e6fc2b17e874be40c805fca623270f5890240907a1)
(k 8 12 0x1bf912058ae465082dbc94a101b250123490f27a11c4818fb800bfc48c104918017f6f2528c023ca24720e4270d8e5e55dfc2c571ea2405ab9c918185380a8409d4e1e60216fe39834c6c3cdfc048d247f400cffce6056240f539c3172a2571cde8581f25039070b031100c011d2db5700c4a1fa167a1dd0833bf33944ae1980c3f62407c2c94e5fc288fe41ea0255ef4ec39304810b251f234b))
(br 100
(br 122
(k 8 13 0x6d87f11df9e8428cd765fe422f9042f77e0ac9e43b6064120a179980e6d84974929e4f420fe0f7e00cdcba0c80d24018120bb617918889a8b028ba5f620089e398280c2dbc9e244909e93b613d24d77e018641201864b30bfc8c240382d3c451900ade63981e3fc241182c248a073e7b601c2c4601c9217936acd4050f8450481b98060e173e77e22509745d11464440c80c5ee8ad627a4d8809a11a98250a788a06228e93b11050b6f39)
(k 7 13 0xf2044067661a70f24a28524071e6de0cca4761128512396f4b1e403819c8d5111e5842d428a158143c97f80649233d02f19d89fd46612ffa11fc451109e921ad8949bc450149e030b016066ac272437e568cc3c858182519d08fb806054970285819c80b310cd2684840c9040c4f00a72061601ccc0509076ae33428a4e128a17f0f48d24961993c19a14551))
(br 196
(br 182
(k 7 10 0x33a107a940387f48160182c12d600c66166e1882c0109304665203c160650ba4cef574ec00908025d1741ccc10d083e8c174543c5d330ba2a37253bbf03c6602446376525510030f0703e1b5d6567)
(k 8 12 0x285768d820a8580109608078db28ec0216038318793859981384858499385a8c3c84c41e46d859c8feb381e0b03b0ba71f70661e43ce00811ac9e47f6243081c075d0151878971fd1089a22594ec0761a73782f9b083cc7f40ce3cd95bde42c9c0c00ae8010f058182f0f1446c288783811a8a8c3c74588160114a8c0c3d424e3ee15a7279675180f1b0ea88508c806c40f0e805740cde42c0746c043c0c9c7f40064f261e07863e733a12149))
(br 184
(k 7 10 0x1c0b0164ea36f250321e0b28c8d24a31380b67017ce7627a703089072061e0ece960ac06118785ff424e064030f23a32103e070f0180905878650b610191ba1513901f0193b0c480a8143c27a1090061e0e0794e323ff0658c79030b3b45)
(k 8 11 0x6b03ee4e66210b310231f7293383b1f7e703c1f70b2703002530f094e2a10b03ee4e03c7dd448d2435949123be7224764e284bfc0b5e9ca8a2804821750485a998829c1c3c0444f389c448fe9bde472160626c19533506421530f00442169227a80601926030ab8814243c1d8c8723b1388426846515762029dd39bec0f97fa2401b294c03a73b1f71943906d440c8f890c930f273bbd0b4561)))))))))
(br 136
(k 7 13 0x3d948f7ce26c8e04809179c9b7383ec17dea5be80087cf4540f07cf40a5e0bcdf29fe12bfdb9c4bbfd80cbf255b00a2bd23b461fa298120245012ca29cd8b30704808023704a282d049fc97b32f2cd1c1f2c66d4c090282aa604bf8136602018dc92094529bf1746a9f162221ade8b11f5539b012a67f017d39)
(br 112
(br 121
(k 6 9 0x1780501fa9e052fbf210244f028d8332f0df589787e8fe69bb050713019095b2b4bc0cc58ba238c8da78df58842d21fa2288a4169bb0551)
(k 8 11 0x76e4178287e84cce0820a20a787e8411f10401848648d3ee5442787e80c158d965342b438c8ad0fd09b3609085248c56a48c9780da7c583626978010c8fe8f958ba090c8e811a786401038b017d3838c8037f118095b3806c64823e0617ccbeb411c5802411fc6446369ea2d2720a29e03690338d9593c066a9233836a213c0b37a60184251056b14402df90d1ae8029d946477e18c54e4019c8980a23670b91b030d241bb055109af))
(br 100
(br 122
(br 101
(k 5 7 0x4323006365535490b2aaba0048c396f0bf7b18ce47c391d1109)
(br 121
(k 6 8 0x5505ec64d005636f310dd85e971bcc1417aa87993ed827411b776269c80e5d0d4649c14bb0ba0a4e138b1dbbb074fb7)
(k 8 13 0x4904f2f493e9183e591343e5ba780e0a5e0d8bc9ab77495bf80a5900b36191f0ac210382978897e2dce5d2423d815542c484e48cf4014d419814bc2f35e9bf13c4d74828051d5b390325603198b6008ba8219b7050329a03032363a844bc14d417ed85f6e025541cc025a9a92b6464f1204e5fe231c848aaba138bc36920bd8c9a26dd8190487dc923649814bc9f6c088c8aa1c8bdd44b4eb6d1239a05929fa220e17ae85e936e278141cc981107052fe90122f43ba8baaa006471109730232573495b0f)))
(k 8 13 0x3549018498933270351685618404221e06724e1243d4202373490f50879a8813879284927a1551f703b7f225bc1b7d7900ce450a3cdf544095ffc5f34aaa9603b6f07606c2737e089bd423980e061e4e078110f509c813b0849da8a282b01463b72f4f0565b924bd3c9c0253c830d8c6252f35bf2a9e81ca78360a41bd812c458fa4befc097d25e4a258aaa84609366350b41549732f2ff06c055ff092fe192f229c9387817f9c472f6308c2725f7e03eecf636eecbd54179181a97da82d2f3fb097f85e453927a121))
(br 130
(br 122
(br 101
(k 4 5 0xb62d87ba41a69414490f7b)
(br 121
(k 7 10 0x17e0b76145a6940cb4938270de60f111bb050441f7270f43f4bf6c1ea0833270697f1907dd88264aac8e329a0b6e04d05415d06e26d589a8e0a321e87a9a0cdd9440441504a5232f096500bd05fc46925a2f4e111414d93646121a91602c4afe835bb19b181241005477f3569195b)
(k 7 12 0x5bb108564e51190371185ea68d8c9395841050c89219044248c269984d5905355b890bc0486c156c0711c46066ecf622123e1e0bc144909d9b2591c3222121e43800a687eac9a8122d8fe892110b69a2fdb124134a1fa460cdb63fae900a3fa3296efff4aa22c47f2df6106ec2f7b1106419417f14e221a9054c1eebc6ec055165a5bf693d)))
(k 8 13 0x7f5085b3389270324a03e3a129787e8251d0b4925e4e126b424d6d3a88782f0be9c924e168fe9219809692320d3a8d081f0cca111969aa4ab772198943f6247dca10d5110cc7dee6242d878b685a10fba8a580cc4878a727690660924c4892d31a0d34e44895427f23ee0749ca151a51a42da8a4de91819c4f383f4024923a1e19904020ce8466249c0641f4203c1fab75a920647c9545fc7f4128c804692038252cbc556c04978f87abc19398c4092f009710e8d9d25e4a7a06544f60641ea20241e33760a065245a4b2fa121))
(br 154
(br 122
(k 8 14 0x2ac3ed62d2a601c02d20123ed2a62869c8cfe407cc484d9c8f9a857848f81f20f3732300739a98fa8191f03d380e739d69110d4af8fb00446af50803121e6032012b8903fa0f3db749e86b5f3e3048c07208d46423ac81c62b11ff86a1e9881c37a6038c503be02d2fe1381d02fd0dc5a7802b220864020b2ed2720083213d4c0416cb47402472f121cc444607ce41fa1f208c3f41f39db3d0b40f423ee0ac9c5ba101fa360b2b6d23a7aafa5)
(k 7 12 0x2249c72fe3394a1fa5101d6d85b7f8f32d01df9ca581a5454dbed7a34942af23a5142a22722408c242369490f495440e8d95a3316c7625e6fdfc7f45112400d68070b64fd7f01a70369391a41d888a2d211a4d68062791cb87e240c888e60f889a8014912b48079928a7014951233d14e3907a11f7))
(k 8 13 0xb6bd510034f5104a3222cb2720e4a2ca41144046c0d9c7dc1f00c9c06cf4069e3284f7a1b90cb119111f514500646c1fa7a9e05fe5f54f1b1f51055420a84606364e4207a4a03510018d8e939423d511fd07a1b05178fe2ff3dba4a43d064490fa1510bc0e9280c6c2fa1272105e563d8bc7c0bc7c565bbf03a0251c156c190bedc351243c325b87dc0594ac9c6c0515d08004247dec1f4ba8d785e29c44a67f0366a4165bb07cb731bffa886e6b044242f1b9ac39a98535165096f9213d13a5))))))))
(br 181
(br 62
(br 184
(br 130
(br 166
(k 7 10 0x830a0ac3cbc0f01e3e0af6182f60a7a08303920cc290c3d14a053d9e89a64251c2195a0fd71f1820a1e83c248c2b568da1e2388cf504c407a8e3611cf5b4563204858410f1d656431937c248c1a656f63dde9fd8320acfc2bab410f3530d)
(br 176
(k 7 10 0xf2590c1f91290a1e6216168940c8d95807aad416143c1c5a8785a133d0621e96c78ce86d17c47d417f4b7fe781697a1684651b4ae2fe93d0bd861e1f2961202dd32f7df01f27e7487f58af74c281e5a849e84e0f52fbd0d)
(br 56
(k 6 9 0x1f90b05a0b3d9b10b4207c0a261ec4c54f42485054e27a4a16932e21ea845456868b504bc07c069682dd9e996039692c1a5e2992d5e035040705b7850b4260d7b0f)
(k 8 13 0x86509291a0f310b274962ae74961e0e01edb3a0f6ec0f6d4b0915c0d1081c1985e50090556b68d8051e89813cf04cbde75ecec0b0c4244c9bc26ca5ee027e87cf9f59bc1e6a60174212ca07cc1c0f7a47cc368f41557e90f90dc3cc252dfcad1fb83f2014bd76bc17a157412558c42f4b070f00a5a0b0bc8571608157405093d9d5f503c0cc5b3b4201e743c9c15816bc22c5a5e5612cbc168401cbc16848e515c788382ce87dd8a1050412da12b0072d9d0f7b0242d03464ac6c01412da3660a84079682dd85a0d7b3ddb))))
(br 94
(br 170
(k 6 11 0x1ec38966f150843c56b7d8364a3787afa85d0c83d1c8a761e8f21e816dd32d57100ae2b50f2ff0fc866086d15a433078f2065e217bd6004fc3cc0f072d23)
(br 114
(k 7 10 0x8c243d12169c8269c40c3d122dc9404c1819c8f801090c8627b45806861636cb03f90f7f194a6b10a61e01b2f59c997121fc85a3e601e1f27e2be24483fac8c390ce24004663e71207cfa4b61e1f203e4e40f895f14b07)
(br 186
(k 8 12 0x388ed3df1a6475d6f0f90698cb488e1ef7f4d7443356f4436f0b452f70459b00ae88a0e0dd1c64451c836f2270629fa99e70b4f9086620c843310bd306f2f739c3e5166c0490c0fce98de8662163686d74065b73da51cfec0d8360739ad13fc410a996720a075900e2a7108ae222839cc18e21f99146de405915c44539511043301bc8167100d05fc40356a8513064e02b2f3a11e9969af60c42c82114155a4488a0b7903151b016129b17888b12e265912060ad15070f94539e765)
(k 7 9 0x16c3c164608cc5a401af98463c818fe216dcafa879c4803dfc40f830b7f0855f3151aa5f30b57d6e506e312de0790a0339116051141ce43c4128b77103391f014232d0946979031b01607839c8233169eb51))))
(br 112
(k 7 11 0x1080b00864ac1ec6c26b4e4158ec5e1f03eca3b05dd014868c0ddd82b0ebba1b05bb2f06f229a47c0c45adc7cace40fad95e063315e4d1f1643c404afa801090cb483f76360af62607ce4114d23e06051b0735a5ea22ecf6028fd78052f0461f2b7b16c5f22f6ddd1760a2b1b06d1bad004161903c5b600866e42f7b1072b3967)
(br 100
(br 122
(k 7 10 0xaedc39e905005bb2697edb2c3d28614f6024f4661c9597825395b143762dbd845049798df6b67b3905210070508c243c3302bd802edd08b7db0f2f00a02afa978e505bb8927037849c8180cc2adce4ac390500f6e3900b765b8b0461bd7f5736e9a5b7b0f1f)
(k 8 14 0x390429f29d1121fa7b064e4bdcfe400ae805749085b78210b085740e8a449960305e5b0f211041e8a76006f62d9087916d5896f271960ad503ddf8287a84bf3d2132f768c0ce849c031f5106f0f937e8ccf3fb15ee96f51ec541905e997b9d80916d78df09a107ecdf213d230665e0513b56245785609711f65ee8038dc56062d3f1014577a14faefc0f9f8857d7723d87c2d9287a2b02bfdaf76d7e0bcb622828ac85be47cc085141422818ac7ec4659fd8bdc01536f390d))
(br 142
(k 5 8 0xd28ad81a41ad03c00a8c3434c6416010d51ad1f)
(k 8 12 0xa30f5440c0b24e07dd9597832c91064e0ddd95c28427a0d8054190820bca0c0c31091b3d0066e1b1f7b1301f81018242c2b1e87c644101c3c3f1904807010787e32090f9230339e01ef4fec139fc812190f93f107c1a9741e3e2c8089879a98680d93ecf44c0379bd8a8d884f44c35f7c3f101230d0902b210d0932b1b019852b21134100fca68f495442197b8430f0c87e212460d73c33cd5fec1fcd6a89f88ba1041ebf612398c879a986835c2c15010c849e823090f50c3cbb2dd767a0cc28195f3392b131fb9))))))
(br 144
(k 5 7 0x95540f5050092522ab81a7b5a57a24895703)
(br 114
(br 130
(k 7 10 0x17a1aed06d43459325683c35ee76376c3dc697f80e0f495320c43c1e84c6b692c2dfc0b9b43c6d3d578af172bc1e049eb6d282f2d45c34151e84de80e168480f07758b861094b7f2bc1b6d9923)
(br 112
(k 6 8 0x580212ca03a580f460140d5e369760bba0fc8ace7b402d7802ab50c2c6c8b2bdecdbbb1a2b43e010b0fc1f91f06cb28b16808485605568bddd330723)
(k 8 11 0xca230f4240d448e42d0b42406460214f7403c1c48a5832308c530914c043c70c3281aa7ba00c48015d1940212fede079131a028e512bf52a980316e7918058040c25fdcc07839bb1a44801038fb9ca98258397980ff5ca0f3e948c4302c02121180c313f90052c1dfcac065cf3739ed17a0c8b40f9e6e46058a65fe00903c18fba99c8031b0f81e24016063604816063e2583e791b08230908210e0c2c0c6c090786e4a106121e0b031f658168ccb50f23830e4419187b6807808c596c207b2c62467f20480f010f94b077f57)))
(br 214
(br 159
(k 7 11 0x2f14caf43b44b0a29fc6904c90b4a0b281969c902615ab02676557f90350c4202819735f91e884b66e342f10fccec410fccecde37d84f4a26d20c85a82038843c07108ab0a98cf610260dcf03426570bde8c23247e21f2266786d2b48af511162cbd87ca6c4e64275e80b4a991fe844705e5a3106da9fc3c0f516b3a068b6341f34a7f3d5523)
(br 149
(k 7 12 0x469684496b0a2816a2b080321b795635742d07c5c4fda1182f8b99be34461ea1425a1175b4a1e46aa1a08f9e463280dcf230643f31a08e1985ad0195e3f36e7e296140d8b954164c8103c330a3a864621773b1b020a1f9211320227ed5023242a7c06c684e8b0208f24c43c13832376a0cb3fae75569884eed0a51b1713b281bd74ec6c0818379f1f98b69)
(br 169
(k 7 11 0xca30954bde1fb432c4342086855d3346fe03f22a96aecd85e269a30131f0d31f031b17883fbb3e331a07a8d200f92d20a3209905d94d03d4dd995b2d0dd5b1a5374c0715ad0890f537664ae5a16a09c0b28fc5a464ac574c8bc40fd02ca3600881156507690345099bd2d0fc2b9ea84b46424e7c8f9ebd07e41ec4c3e40e940701f91f9f8d07e426550f9996923)
(k 8 15 0x13e45118783801d187aeb04349fc473e450ff47020ec178bfcd1a28d2cb1a47c67e740bc5cd3346218151b0369e107510da6742f100da74e3469230d190460d2043f2d2320780c0f250fcae82a2b1122a061580a8b9faa040c2b0956eac3c1c398c8b42b070eca67f009d583f43c1c1a4603dbfb43d4af017233f8387aa822ee83cc8039cdbec5c0b356a6266081d28288d83ccb482846114ed741da28679feac3c8c1c44c388c0315ed0cf1da287eca5aa9ae8a6231914c7e629cf9463b4507695701))))
(br 224
(br 159
(k 6 11 0x3f33b004f62710b0a28031e80e2a0c908585a4c9ccde0602146643b528b9552dfc0e6323920cfd84a03818b404032101c422ac2a60ee64376667ec4cbd8a885842743e6c0d0b558d)
(br 149
(k 6 11 0x762f14c93237476c22f117a5144018b4041901b2b083205819dab8d85d4b01305998d0d40322a1b0827da0d1f1321dabb09091a2f5ec0f8d0d55)
(br 169
(k 7 10 0x60aede2f1a3003162102a06ad43004210f54c95cb585140de8a0aba4d826022c4ae1cb4cf3781f68160021e65a32146643b528b9540b2eaba5825959bc3d4170adee6416d0abd1bf8872b03e3b099587a8063f8ecf512ae02dfc193b02f7a055ed8776640b558d)
(k 7 13 0x32c2587c5744b2c5141c3c3081c61a34514c34641280e8b5a0b3569a5b0fdcaaea01aaaea0e1e0c958ba0b1a889151d4561e0e061fdbaf222d680b03b08dfda09d844493b7a28966f079825958387bf87aa647687aa8280b03a983f5d058018a8fc00f5d841d83edbed06b61e960efe1d85e3468a0bc4c30e3905e2660315ed5701))))
(br 244
(br 94
(k 8 16 0x5d1512c07a30f6080540d95a47fa31904301b0ae8553122634c21600d844fda018063622916355300c3f2ca3e2169411a437b4d8807b11f528c0516d499f927023e624e05bc410fb4569650d40e0387d8448b61e3e62a87d83a580f070cd1bf80e0581c35390d4150183c4b087eab0385587d87e1e606c2104fc6aded2a603d8720bc818732603ec0a0733164360d83818af680800818552cd2032396569512a841ad2188a32042a61e410842c0f14cca720206115ec0e21156109)
(br 84
(br 159
(k 6 10 0xc4aa45656100687d85b481369650150d09ce89909b4b28f809b2b49080a9e8161f3aab1a0721a216f01bba39610de060b20a1e818fb898211f70048321a50d6953)
(br 169
(k 7 10 0xcb4d88d2c2004fc4dfda4c8bc48751b483d690bc4c10cb48fb2cab3b1a2a85699235543ec3787aa668dfc6f6e8dda3992a8c1ab184011337818098fcccf8c14131205563083ec64b540805130703456965)
(k 8 14 0xe34aea282a1789a43e8c178d18a61a27634a607da7d95a4642d4139969650de9fa37f1542b01b081ad2a60a83c0d39ed132d21bc098f82726cad3da0390d6f3087a95406c1c5c00e59c90dd58981e1b4ad2a62668c07d87aa64abdafe0a020aaa6655d01f6f2aae899dd0b8d132fe2f1ed035109ca99841adea3554340030fb016fed0991f2e4840d550fb0130fb068f95676345502a42551f700302d58980a428acd436954c0ba283242a4c3e0a2613862811b03656941)))
(k 7 11 0x3484c19150d3461e00dfd12056fe1e890f52a9a4890fe1e30c487a9545322b482809121dade61890f511a0595bfaa8020fb2982198d00d15a4dc03d625847f5510aa5530070aca01ab4a58575db82b1b216848415ab4077236834062ea58b6941)))
(k 6 10 0x3845690bc4474632132eb691f1d6d24e76806cac255411121b650320e73c0d958432b48bc4bd23a308d54dc46b79546505a322083c0c2aa6236109)))))))
(br 165
(br 131
(br 159
(k 6 10 0xa162e57610444c2b88822088a5548cc4613f328407d67dd12a6074840082c5c0dfc22ae599fc8511554b00069e3ce6ff36948cab33b571145)
(br 114
(k 7 11 0x6ed81a4b892b0170123658c26200301657f4b5701b47dd7c54c042980898c4529481f881aac0417ee782f7b6aa61ad21122e02b6a670a960d550a62d94857721a0bc3e428e312561aaa18872855a90bd25b4b5711)
(k 8 13 0x10a1b6277609d7626aa561f9ad9260e84ecae9711b406720eadab8136dcac5dad9bceac553365966cb0317072c2cb1f9801b0a98554f50a5942b01b0816155b7f0a2b6229603eb9e523b01f32ac3ed953d41980ca4fe4a3384a73da45e228c5445155c04018a82be10fccb31a54c3427560a81808055d486d28a3a8c286620c48ad2570329053b92a86956431b4a332b8aba28867e6368577215aa8987e65703111f)))
(br 107
(k 8 13 0x13222ab801573e9321ff92088ae960b9418a80aba2ad869265140474192b01f629052ae96088680896ceebba1785b114ad5c0f50b8270f50b87f8acbcdc06b4bed08229387a8136f97e5222938f22709c4c443d401004a45c14170171502e2bae05dfca4052c14b48e91390bce52228aae14c3408c349656aa16de4852da5ab80992c7dd4c30e7af48c30988aa96fe2ece0a4d7530d01511d74b7d89)
(br 115
(k 7 10 0x34b0d262349ba283483ed45463494a29781aa31d5920304a59ba2b85d3469d3451505fba348681d2f0a9f980bb4c536e5e15450d23615ce457891503011462ca8888a311e102969230040329111f45233de8b54301b4a98685e2052066ed2225448957214370339114519)
(br 127
(k 7 14 0x1120a225746a2acb1ae04d2f243fe22090b0269a1ff15815960886c5e2891d05f90211570431ead2fe60f15b0e9ca240b88aae3fe07a85fad85db5a420c5d129645577f30f2ae890f11b15011120beea6d23e1a044948b8f829088d8e55da4a32f14519)
(br 103
(k 6 10 0x1b7104dc31113050b0bc040377404d404c7c3fc948b94650948455da423022e23e813d711856950814b49182e4fcbea9ee8227d0b9117167890d19)
(k 8 12 0x5700b694486839448aa28f86904515dd44878ae828c55155c348bc5147c647445438448bc53d4116945150226df5c56ac040a7122f11044a408817b55343690a17d17a2ed244aaa98b30f511d70d0bc4009dab817df1483ee14b7d964f21d5769142891c87a876ae228a32133be0088918027e615d9207d8a75c54232987622185fdbdc2308e18598807ad0a2454134c858130b02c3c4052c1789d82614e4942321d8580b0f10111450905))))))
(br 102
(br 127
(k 6 9 0x10401015760dc140605a4411c8bc41f0f5d07a820f60c2a1e1201bb56906c0f129c8f8391b0e4542434642507b060c211b30d190903c3975050b)
(br 131
(k 7 10 0xae163ff0ae32d216c3a4a05828085b25017bb05151f15c18b49582eda6ac142e9a4550d7f110c690d8385a14102c573117671551f0742db88f42c0ff2b81fe1d3d2f250d22e5c88b06ae2a02a142948cf45e25c84706ae1f6228641789494c3417aa919ff8199d08832ca0a4346246064fcc290d5369a109)
(k 8 13 0x284360da4666a0cc2f13ff0088555a088a521c482fe20a87f88b4828021560a82d23aba142ea1a72402150ff0504a3fe0d392012f0ff0060cf4008d801052f1094f474243485d427e60e61ea5761088ae05509789020054f52bb2c09b82f1df2bda81f22b9fc8bc450abe794902b521946ae22d28a348d22d504a48c1428209df698d1540f6e43ee50d294b4a98236114a46aa2f1b30f4720f48d545e20f4721ea2f10107eeb231d69ea525369110d19)))
(br 120
(br 127
(k 6 9 0x4c3d1cdc87a229c87a80f07c0a16c20d837be0f8823652d22e0142e82105141101391e8fdc5d048783e22823ce008b8d85605270b57)
(k 8 13 0x20c2841694512829b48682f26b48981ea17e36aed28a0a04e0a8a1f4943d1303ee0a8ad23aba2b8ae116900245ad0570b8a8f81e2020a2b8eee80b0d22d08691d4d809a6c1858132f0460f117e874bc9404f4240e45c29994e476ae03e2e52014055da51407a8a42056a4087b6abe73a39804a73df48c03f93b1729692aa9813aa918f20da8b483e0f539110d1907403c424d2022e0b9110d410f623130684aa8120b016089bc042494128121e2028acb570f))
(br 93
(k 8 15 0x550c48a6e18517b4138dd140e87988ad270e81b49120fd806b40e256ce214beb5543c1fb01f02021d030d410bc3a1f05e23e00803b51f690043e6e8a1125685018b83d407a939d8697d1d0ac2f0f11ba2e66030105c11b38781388b3c4a8554030560383730f8a1c7c346456a095a0250878068c804ad0f2f0f1019ad2f50c283d1cd682a868cd0b880d228aa461e0550d0fbad41310641e061207c8619d543f020087e0c3c120043e8a1543e2208cac042a87c450c692a8ab42121a321f90b)
(br 84
(br 177
(k 6 8 0x1f0f590835a1f85199822a87b2c667a6081e820b2b06e5d034461509dd0780f096087aad41691d)
(br 162
(br 159
(k 7 13 0x1e3766c023a26c03ba0fad2b4061543b730a0ac3fe32569783c3a1e20743d46e8c8a21e3e07d6b798ad0f50e3ba560041e3ba56878e83a7adf2be20beb47a2ac2f280b008888511b9044bc45fb8a14150882abfabf030f53926c161580936011d99)
(k 7 13 0x1543d041d2a82a3e3214cce1f19022fa162aa08baad0561e215b88c8da18037f50cc0601bfb9f8010390120875a41ea6bb560a6fa3798f8c9050d647ee006cc2f1057670e105bc7db39b07e29ea0e73dbc07b433da4fec1f209481f0f198ae1d46568b6660315808880f15aa80ac647ca422018095a2b41695335))
(k 7 13 0x550f0742435305a4160f5543e008eae80ecc82ad31a0a889426903c0222992309ab01e120750465024ce46098b2cea620c1ece1311016907a121f90b01b15092083e1b0f4242dbc0d960f8cc51ad0fdc1900848e9f98058f80b03568da18074fcdc640f3ca8575643f23f70156f9917889b9907cbc4ec4c9c8bc58401804ea0c9b9484c50ba832159b3b110945)))
(br 183
(br 48
(k 8 16 0x33078a997420781e2a0191141049f44cac21555f4cc51a28a61b5a4c81b5128d5cfcc99450a455530d4f55f52143a0c9583e1e228aafa66bfa0335a3307ae86103ced14621215b361207aaafa03c547c645095a0869ff8078598b2c2a8594c33c3d548c359c03e4a47c098d02d73c5ae7c2be8c80b944677c24348c065141a3eb5034242ed5816190d7d533042647c2cc4513f303d1595b0bae53190e632161a09ca20c898fa288b481189178834d21123e2a31507905740f0906c831f0b03)
(br 57
(k 8 13 0x2841456a88ad514fb10686140b87978263f3234461a67a2c48612a8443469453d014761fb6580d9b0648c9d14a28f9c8820d08a32c11f0fdb2ccb0b873320647cfcc46cda8c521a0fd81e15225c429391f456f94f502c7d131041fb0b31016c22b88822d28a03d04750b154297d112391f2a888c86b2cfec015040b31032fa03e150435543f608a2a323ecb5303f712a36483d96c11640f508280d553d411f40a1f90b6f)
(br 202
(k 6 12 0x2b0b0a8bc2b0780f1f1e81e561d7f9710161a2082c4c5d0786f5a8b56054ad0acd84827a14103c2e1405be8766e6607b0482079d43f21606cb)
(k 8 11 0x145960d2522e098889c611a4a476ae2641f1151138711f570f31a42f134888d39e1b9a4fc58234889b90b95c543399717f94500633890cce27a2a98532156e44ebe30a1987e336a308a3e520e23e558d9d4f5234992a97f8a305889d811190442da401a0822320cd542e2405df4ce32265440b172a84919fd8a12146712fa02a717f90740c7da415178cc418555530d133363e87e42c0d03c2c8c1134a280d9b00c3f21606985153d40d2e9061f90b349fd8d23507e42c0f88a82c1d415d53ab))))
(br 57
(k 8 13 0xd432075ab0ae040494411f90b07e40088d583e01625552c7e6166240c2f103eb6720cd6c07121c56cf4940f315d0237d191964d8f9ac28551901189550fd9a86a051580eb89b5d0a69f21ae9ea965311351655a4d83d6c56035602c044483c447c3f6ea1e83f61f164047a053903e221fb89030d0040f4ae060d01ed0160d012304160b6988327e60f83529010d116900c3385006bab2078042ac2a0d682fbbe958391e80818557d85193f)
(k 8 12 0xdc0aaa61b5a6a056b4591043f0bae05485410de6c035b560a8451f0f19ba81bab9887d078082ad24a3a164541e07d190403c7c4f2b20206ba00d0a7e601b150ed183a6eae8a2a8851eaab380aebc28024afa1a3207a3a11869530dad4101d133d0a63ff0dad9b0545312c443406aa91878148ec451411044a6e629844ecaa1a321645f5a02fad0d098c8788081e410ad5707a9c82e5789150309)))))))))
(br 166
(br 157
(br 159
(k 6 10 0x509cd3c1e00ed41d568f72405e2e570883da87918931d13c1ea943527424282498071fa27893571d15c3c063e21f43406937301)
(k 8 12 0x289f884981da90c8c0301f032600ce43a86f203a3726ad00c3c1c0d8c8190cd0ca5541a806720beb45636320d4ac0615cac06220bcac076a1e0e0f43903830cd4401d1762b601c34ac07030f016700eba408e67e0ad1dab3fb5038c801c0c58320300ce4360e02568a15b5a8c8ad8fd2b544050df41261f422ad683d0bc5eb407176a0746564004ac34a1193541004733f0428c9e8a1a50bc5c3c840f498e6038b01b5142420580a18871700772008b9c83c078b8869f7420e1067aa12105e8b8c948380e7301354f))
(br 162
(br 159
(k 8 12 0x1da184a0309c25511f70107d7a0044c30de9cbd85eb99a8bdb5230fce61fe780948250180be80f3ab0c8fcab410581f02c3c4fc04389eaf4fae623723081f80dae78e77a17ae64135118cf3f39809481f6d10adee4f506c0c7dc3994debd827481a7734f502c2a7f2018067e01dae780be8b83d0edc83d0ebdbc816010f89e433d8d8b800b982cf542a22042c730442cf4076e44c6c39858118541a121a5)
(br 149
(k 7 12 0x8ba7e03d7370ebc28e60601ab41b028bd581ea857dc079b2afcc280c05568cf1a11ab5d0ad560301b513c0bc9d581b1e8c942bb0a0081c087e142bef6a3f8513c550095f0856568aee4a1a519cbd2917ab35)
(br 155
(br 154
(k 6 8 0x1b9c5c08ab593f03f014fd156013f5b0707e07d701c853fabb502c7e2847f4b2b64290a363db543)
(br 184
(k 6 8 0x144715d9b4a2ce07ada55b883f1b1ec2b984e558f84ece6aaa384d4b15eb9835891c872513d672ac1ed5b9803cf86ae1cab73351fb9)
(k 8 12 0x30077217bd7b5281b1706c1b172701e2f4a9e2a83d3f94381b17150e117070f1f70aa4e8387d2808c6a2e4ee65590c7caa00c3c1c85614066a0f7ace00c7c3ee0b87ddec150547dd9c1448c3a7b4a020d41c021ab98ce1cd3dd4e3f9678b8a15107c5c1b67a53843f1ab9a7aad8399aa78e6439a8fe197a5e81806734f0077a01e78f9c24f5384e67f21ae786a1ab9de8b8421702e2501b7e874f41700d9c031f0fa5b529)))
(k 8 12 0x440c3c13c6d42b669b5c06ad05c1703384063e1f6a860af8419b3de97a526a2c93c19aaec43e27f09a82d85eaec43e0362fa52b16f7206c4c1b6da51f13c2b1fd19cd45f843c1703fb9cf089c872170f1569fa610883a4d00a9e2fc236060200e0381bea185295838863fa219560e00b3f302e69e0cf178901e2e0a0e06021610e4f43290895600e6a9f6a01f5c070cd66adf66c4300a863fa066051707d70ad3343075ba4d56d5ac82a07ac83e207d58381f893f03015d))))
(br 152
(k 8 13 0x142431707086325d10c1c7c0f0181e2b8a80c750381b17034f5d04e170f42e52e621cf43b10a3e25386187843c7c66d45d1e80c01949bec7c03458160a27b8a41f9481838b82ff5107c066dbf0daba368f82ff2f99c81938075f3170c100c1ca6fc06c64160a03c36520e2edf61b5743b10d44f40a838b83f6100e3c81c2cfe4ec3f0394818fbab80fe82ab9788083f219745880c86ae0e5213174679cc57dfb5196111116210501dab5d15005ab5d931d48b010341)
(br 142
(k 6 10 0xb83b01208a20ed184ab8721955632a20255e8c440e885041ddf8762e1f9ce3d4c330d5886ab7510f844f50a23e213f9b51929)
(br 127
(br 202
(k 6 9 0x108d82a2fb83c7c4040546c04fc108d8422a0f0422a730e42a7e0212c10b57307ba82fbdab98fc05041d55c241ec5c053cabcb80801437d0b)
(br 212
(k 8 12 0x1641b0a8480802320422a122040467088138fbb38e22e526a3c87957270368961173e848cb98610f184443e888732935308c8b20b8a8fa0a8b87ec21a84f70bbf9fa7e9c83a33ad984392bac85b57150f0177f3b13c7e3e19d5c3c7094872fa36b381e831b4545d6c3f611b01071d40206c25cc00849fa085708b08ae4e00e020074f77f751ec4ee612c22e00842222601c44430c22e0e02ce0053907017d0b)
(br 82
(k 7 11 0x112568da7829151845cb6a0ca47c43c1c15048fc419062ffa0f843c6c3f9c88357368d83f122a0e02036422a03c54e10d4546c1c354496a091b024f5cc13dbf4e2360da9fe911b153f1902a12050046d0407d58444b0ba8480a21984273f60a82464ea2f884ccf610701039070100eb6c3437d0b)
(k 7 13 0x89cb686d010240e221e8fb8986d671ecda6d9ecda36059e898bb090f2c229bf083091b1321a50a4fa09c240546c1e125242138723face0583a3639002127a277201602413f90364d6d2901607010e6320f0a81e216120c81c443885425bc5845690c0e211b2710c01c3ec271ce78090d7c4dafa036f2391fd05f29a396d6757))))
(k 8 14 0x1f42157002fb6201e12422a2b8ae13262e8d4ce49a0926121f002ba1aa084e7b091701258afb8080286fa03e0243390f5b43d8fc0e0205a1bf82b270121f2da221ec4f2e3d9e8fb8ba3d1744436878f8bafa0a8b60a2b4155082099303eda03edafa7adf6369bb2e3e824f47dc930f5b42e8f65c4f9336bff83a6ddd24c2a1223721762f072b0b21d7b01c9ada3e01c3c6a1b47c246c410b5212309a100121be858009f91849ed28056476a028ac041c821e0166c050120ae8198aec404826a0540407230917ab13))))))
(br 136
(k 8 12 0x17251341eaf986c5de42b8d464210b02a315d05808280f0b0a26a08d18c8f80b610d4920eae822ee4c63e2216a218452021b174f006191442e86362e8e80b82ae86b4242820e40ca31d82e51051110f3a37f7430646d9b05c4f17878808a2391f0eb183b160c3e70ea9eb4b1a520b9d8398cd080d8484241b28c0c90d8e6c7410e6c247c059284f3112b1801ae929f807c94ae8ad1b9b43032c64309017d)
(br 154
(br 161
(k 8 13 0x2b248b81226039980562456020e06013171e83d3f39014f0040107030060e1581f89c487e729e1f8180a7adb80c9f8248c04a58381cc5d3c260e53c9407033f094390a81c0c2404129c812461c8a80109139b5b26c03026634f01a18830c98e6c6331091f094629b5504f1cb19284b98c953c067e1ff8340f43c462c62625106f606120386006027e311b232158891501030700e6229dccf629dcc027e008398c8ac4802053907030d3732ac05fe40730a32e60180afb837bb9b1803cf013f0d0961)
(br 121
(k 4 7 0x483f8b8384381ced8473230d19)
(br 126
(k 7 12 0xda8fd740acd848150027e461203a2a02ba07ab18661bd8fd741204839880c359ab290c75c7e020fdbc1658c770e6d7416a46e67a2ce183a1daf4ad0a7e320613b07f0e6c31017b17a42b98ec1d268fcd81f0f1013f090d)
(k 7 12 0x458fc00c58dac78612620fc640237dfcad9b43086021292008bd43490b502e761d9447df0f3c225ade9f8c86208803868607c779e5cde9f84868002267e135603a01c309310045ab9859c300c4a85b53f190c41ffcd822027e121a0ab6a16a4aaa7e3201018bfb0ca60d0a61cd9d6d903ecffceb14e1af4350c0109493d))))
(br 130
(br 157
(k 6 9 0x43231fba84d508c6ab888cd59e24cc1c4f5126a44835411723ad24ca5230c6daad017896d336706a1ac28352317ad410f)
(br 163
(k 7 11 0x50849aba58787109cd904250b508a200731111f6d05c43b61f3a04a05b19a9e8219b41b9e36838f9043c0da13b0430f6701ece0863e1eda622509801e74e73f670f03cad41350d89)
(k 8 13 0x1b2820b01fab01070f06ac4a58386d231ab7227890d35067230d190198d53d0fb8dc8871920939a82249cfc4893fb03d7a89eb350b93d6d138eb1f93c48c91868056e21a13893512c1a2dd885b1582896cb097121acfc206856263e1e0e0fc8260d4c6740f98bf8369a86918da1c59c343513892b06a312b0627a18b2c7d0c0d0da7f814bd90f0b1107eea105e3336888c5961e0e6580f1f250b75)))
(br 100
(br 178
(br 159
(k 7 11 0x1c868c4234901f9ad58168904775cc7327b87b39b33b0d7108c8a0e47c393b0d8503d0b392506c0e5cc643f0135036e22700f122e01dc42af201a3ef60447e4c00a58274f08d3839c858181ff030280b233d08e84064820a1189e21a9f4201841a1050620a03153500cf62717adfe7f110b3921)
(k 7 11 0x658064b1e4341c5097f806461a8061672421a801e98062e4a1602b12060e108cd960382c0c140405ae81104764dd2b0d1901c398c9a8fdc039c87e0216063e06a76010d06b424203410161483806924d58c24db80e2c15819241c9e240920e2e4e0b80a5fe2321a10163e02c0c4a4e1a816089a86816060e0957f4271721394f))
(br 184
(br 122
(k 7 11 0x3f71bf4a2fc3e5be0593afabf8915fbd81b5f52707a13724605f2bea06ed56e9fe4f1201fb73502c1f355fd26a786a2e57cc8c24e46f03e16072e9260fad8487c89309dfdd03772285125e018d93803a782684029a87402cb0141e241d198090705ddbb0163503a780b030939db)
(k 7 13 0xc15028320672426a3f70164689114e43f70fb914031fb8cb3511d0909488900a42726a0187501b704a3a8180b2f0c2dbc9c2308d5c1fba84bfc4642dda30164a508e413c891a491544278254f0040c12161380e411bc04bdc0f8c9044f2f3c8941f07d8cdb7b1bc8425bfcd4e422412737e1582b191f0e53c3d004e4421372460047eba658563e6a09dd0d))
(k 7 11 0x196310252c3ac2c040729b1021a1091badb2b873662e619385b7803d0a78663105808626da94049daba5bf83e01504250c6860a0216026824e0de60a820bc2e0a9e434200a3e2620866021bbadeba0a48c0e4042c04ca62407109c9a8071a9491a78012680cd43a80c4b78292307242508398c94804d49d3c01410212923097f49)))
(br 94
(br 184
(br 127
(k 7 12 0xfd86441c120e6463238854710ab38c64f1201c5431b68c9c9a9122246aca4b80b781b5fd063073f4d67004794487e07395fd0f26a074d062ca1ff808e2797329c1c2584118dd1858315d084d40e0c41d569fae879119f848021608f53ff709183fb27b89ee7f3ceff221fc3f6ff4b369c83b08388fae82c6f919fc1848cfe1ff7f6e469c396d1fd2c1d9c23a30f)
(k 7 14 0x285741f10858b13741eba0e072ca164a214b0c21e08c6d0f1f09002eb82415ab9b609ab74210e207396eb687ae8120480962c300f37feb37a1b285988e20cf223312569c8892b0b50832194c2a37f1cc98781e0840e1f4a10de947b21480ecf62308023ee0fdc883ada51909e91a480e185740e1e308580b61891743283d88bade29dd45))
(br 178
(k 8 12 0x3cb99a80fdd69e41fb1d7c20246a1354907e3cda8c43c21a107ec7e7b03c66c621019aae8109aa08035f7558067e0c9a808586a90a1715896e9981e6250832498087a483f011a81c8b80858467f1d47c15b502c4d151346c44bf9c82a29036f27e2e021e060e508940583c76420f42c930f6eb69883b2e8780ca4ceef42d141fe4c3d4201ef48d24410a82a6a038f27a13a5ce407890b03f3b108620e49884559187d4a7558c5fc1e7dcfd4158122c1507890f0309)
(k 7 12 0x3c460e03917250380858292ff1c85225b3c488bbaba5083c721480ecf122b41f4abd2349007054d6241e0b03188010b354252c012d68c06338a4c441076621296ba10c0407a7ba899c0bed518120487d83f61e88903272242b0b1701eb0070f091b404a5460ccb50f076723497f)))
(br 159
(k 7 10 0x499288b0fbc487bbd3b4503eda1087289631502c4e6ecdc99883f87c989ebd234937459d599e02460ff36a0f8cd86a41311a6deed90b4f909ef7b66761a0233f4f0c854d4070d8547f1da24c400f12fe527e1e01c1402838846c11d28f2f67a0dafe4e72890b03)
(br 119
(k 7 11 0x2b39da91868c8b523492d462a15d0ec1f10ae82973284e61a3204e7242926a01e3e25991928c4108012319b900247062849c392163350b004011a9c8491249c0d24b38e6a724949ac4824ded98a68459868db2ee24ac18c4ba8188320cbc8c6d069c8032989490f07)
(k 8 12 0xac159b399a86974160160f2b0d6581e060e03c1c3a912061eba018b68503c0efc4565ba8ac640c4061eba03c0c1ca44d0940387878ad8070f75158ba078386a05038581808f86e88c1bfc3cdccd434641a83c0524004fc3d74078d4fc0ad8cd497159f80858019b21a6b120cdd40d2bdd17a1a03d137a06461584b893312c921e65912020b0922b010f037f07670011d86da80662284a1d90ecac34ad493541)))))))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState (140 - 6) 279 (0x40002500000010000000000000000000000000, 0x101286001030001000000000000000000000000000) :=
  (br 111
(br 159
(br 161
(br 117
(k 8 12 0x11a0d9c44436047fc270f1e87101a9a723e008f41ff9f4f1bc0025efc6220f78c8c349c08878110f04604754b80b7811811ac22021a2683fe9e46984464f3f7fb660051b6630f79de379f2393a6120440d3808884ec58d0d731de155b4f8b30ff868b62a02177021cba65d3c710aad9e826a0e5d3c0022366723e9b240c7a88859ca88ba8aad87a5823adb641d92cdcb313b08de0d110ffd70466e119b297de0e25b9111868154f14b1181214e208c3496475b7535)
(br 112
(k 7 11 0x4453e0e2eb1a1c58d8e228e03672228d25a184b7108d81c71aa38a78d07d4637f119f3712d1a6283fbd307d52c0fae992c039eb339110d2340dcfd980d8ff889673e96428629f1ff0b33f4b1891c1f59f4d08e10a5c7cb89a89f2fdc723)
(br 102
(k 7 10 0xd58d184478dc70231135310c2e246b993a38919a8f6d5c79f1667608e9fc79d8d0f74e3fb1667f61becc7bc7a739110227202273666a30e391868758d2357c0de1f3de153529c3444119a8eb1a3a7bc762f69422723091868e2089c82a9f2b6631d4fd244b8854e9231fb4b)
(br 152
(k 6 9 0x1aaea378d034440d035c58414e1aea760348eea699bc6869868b66ee22224c0f8cf86b8b0e391a950dd0a5f21113ee215d54b)
(br 77
(k 7 12 0x753f0977617a7523b3235cc0fd8ba5c08ff875114087f3e08a35cc3a846052d8c12e7d023fe309cf4c8d1cf4c6b81d73d0751146afb8089f855d74c11c5eaffd388a35d41eb598a3163d63e5d48e0430a34477e3d184467f3f8e0ec97de35496ea9f09d848ce32456cd315919b2814b1135)
(k 7 10 0x1ec56747202a7639b34bef18f3a4b1cd3f8b1a359ab3e460466a20d8e7fa411096223fe08e2dd89fe9234238a6a8c2113535604d59f23c714e4b29d87bc1586f4c0f9e9e29022b62a58ea63c0d38886a046069c089a9ab3e16c46073c83629029f1bb3233985))))))
(br 173
(br 77
(br 176
(k 7 13 0x6287e8e3b3549f45c35169c83d251a96e0a8b8f416441c74a964a068d822626b86e758101b03876e2492c1bd2124546eb73a1286c3adba7e82a375b0c4151b92827630220a278f91bc30b7370d82cca385a0c51e346a0963ff8612f0d25323629c9c5e64aa2204ea6b0dd5)
(br 186
(k 7 11 0xdf22961692c9d0db300a5a144ffd224a3e86d3f78de0d12c48ce86a78de6a30cdc3d6b478d11b3a0151e644c91b228e07baf22de4a2882378f5dbc3739d3c896888372d167ae0d8dd1c150ddfa8287ec14f78a36607a0b2a108556d3fc947b0e754373453eb87e15751aa5ee476b11aff24b5d1865b151145)
(br 206
(k 7 10 0xfcd9b30e74f03de454b1ded61cc957c733a83a82f7b5a587b6ab586e686a052540a8a3941451078d968ef1bc480f37314f2296359309673efcd12c6d87eb8f36cc944412c9418ec87fc8447490f093863d1d49f0206acd76841ba28b41a078f51dac7791c941549358d)
(k 7 11 0x11046cdad2c1091444358d0d47e966a916fc6241f91a8ecd6b01c362282a37241123423926691acd0511acd45069eb5eb851cd0cd6b6126444e40d022737604724d68fc76646844d4bdc355ac255fcd03fbdef152d56bcd4b1d492c908e926a6291407bd98a2905476b8d0146a02cc8d91f8b5b341aebb78150f47250d6e60d9f968056b45111f3))))
(br 117
(k 8 12 0x20dca288d8054e86a05897487fc59e687dd80280a3f679a1b85b9193598896e0f8968d48ce5341d2393d03e5dcedc1e83e5f953c30cbad65e6a1002e7061b1d11acd6b1aecc6a1ac6a227211c4425f1c691a2d9bc8e23920ea1d2f37282b59ae6a3e60685f3bb1af8f348d17ec44d60456c3dfdccd33445cc0e5765e6e50508d08c8ad87a58d67409a1ee3974f0725e64aa692bca0a0969e6cd4d228ba113a8086a3ea593a66a7cb9c8ad9d8b72d8287b2219ba6b625e184bc333502b7233a472315)
(br 112
(k 7 11 0x31816de5c069ca5c015d82f28a9e300a35110b41b056b1f301b9a1a889c8245ed9a7f24a85a5f3675206a1fa22cd2decce4ec970d4e40b4be5446c8d342d0465f28d068233105e51443b7b0967623051b1d)
(k 8 13 0x14975b8549dcac192a05e53351a66a3655653435a58ba763e8dc3b5d075ac0ef2a0c364a8aa384b39174e611a3a78ea7d015ac56dc7d310d006d9f79d80e9d82837341dd4876340db58474d37232d035ef4b09e718a87676341b06c3a5a16c6c3c6a46922e0286c088ddd81cdbb1873ca9e6a8768a16d643f39b18395b204c62dba82c7adb80a4190639b75b16c0a368e17636957b023ae728384688ce88c4ac89db1829880ffb1bd8353917d1b3a235b49151763617988a3609f7866f31b47394b47797c8d11c331051d21))))
(br 179
(br 113
(k 7 9 0x46ae9d46b174ea8e2e988687f951a8347f8d01aea4692028fc5b3980ad7c2359740d46baa388d5d1ae0a4ec6889882335068b71a92424b89711f94f53c3facb83fe3a3d27095e5070e9ca39a6ba828ea3aa390675732cc114b075b25)
(k 7 10 0x12e3ae381e9912aff87fe07baa38634ba78e639cf97474634b83edcc417475021f8835d51c12f0c74d7078757fc2e8ea39885b0145c052d9287823490fe23752dc71241fb11c14841751c1664747c79407e47230d07ec391186b943b1ff2108cc51186cce3ac8730d0ef06ba969cc0d311706a0d730d41a62420bf2229f2e989260d732583))
(br 176
(br 113
(k 7 10 0x1ac2075dac7547713640f1aeb86a0de1a386a06c886b3a0c637868e2e92068220a078d431050343105919d01a1b5b476a90871a798b6727199a5f22e0a16e72172d828f6446b18866ebb5dbba4375b9d07a2702e186e755b4725)
(k 7 12 0x99516a87286c875471d480dbff92f8c16651c1886894189bcc8626f50941bd21b8e25ff31c39d0d42e1b928623799516a86216ee525c31c52e632fe8ebca028fe38e46b1a788ea116f9f8cc9ba3a78622506c2931490b492358d97111319106c4a07c5acb421085acc41b07e38662933a18861272d96862388da4a884a1b2d8d6751283642494fd164491bc3470f))
(br 152
(br 113
(k 7 11 0xd635dec446100f63b8bdb58f8831038b2c7750f0ea9f6590c26b3ab8e38f88116b014dc468943d8e1882baeb9486e1fe3476278b08fe3b1131d311a06f1dacdc1fe546b3f828885202b1e7635d51c751b9ac2ddace44433445af3c3b8d0440453c4144761b4f1cdc11757f4b)
(k 7 11 0x3f0949f6f5015c4dc2e82d30c1444056befb5988960979eba3f16b11ba6fe6e8e1840d75a1184222e9fc2296624f91ae231d842208b3d2f24810712575d30954b6313ec4fb25b882b1f0c25cc8972b3efe6e9e12dac2209636868d5d06326238c21108ee29f64b3105750f))
(br 158
(k 7 13 0x75335ac6a29c4b15730f251d4b459828541af34943eec0d53c733bcc43c08b35ac6a00e1acbe414452dfc54943a87968375c3bd7c8d750f01166b98c43c3ab999a6e0898a78223117c626bcd152506ce8912df78141146ba8be313a9282702b885c110d20c0a0ddfc9c9439015fe64741edadc42ce7444357f03a221b9d5fc1475648d4757f5b251547)
(k 8 13 0x150eae21b8e854843f1cc943f39a4926468abbcef0b64a2a222fc01e5472222a4a0aa4a6eb9de2553dc477b985b951c8a9285fef0d4228da50bee631052112a924ac28222945654ef0af192892358bf2fe357d548ba687505014357d7f01525931104bb9af928d7bc2a45526364674275244bdea22cfbc4af7a3410897bc7c42fd8882af9745b224232a2c84a8d15c375470f)))))))
(br 169
(br 152
(br 196
(k 7 11 0x12cdf095074b76948467c9f27d02f631daed30534c0a8bfae32a0a9e3141f54b0533070d59f4b27d028dc70b75094c6c710cd73f14b314624301f71af69237f34cd218667e2220faa58f6df03e3ea53da0e021c4cc13a38e8235dbae4e4b331dbae4b1d0965f2334e4448d7693e3c38468ea38046b966bc46eb8e88d91c7877b2d)
(br 161
(k 6 10 0x88e31a814f9163d8158d588b8e58c0453d887e2c227c9f38ba9f81fb391c626044421d74eb3a09cf74ed34397f8e2d343c4c6e387207d4be53c221fb4b)
(k 8 13 0x751d36ba4f8711d63aea780fd9ec05cd1131c3a439a757071a4b5d16ce83f1110cf3c1cb56d9c7871cb3661c39ca8e3a07cd3d4c237f69a60f9c390e993897b888471d2761e35ecb4070cce30e1ee74eee3084e3713545e2438f3d1dfe47426bdac8e21d1c63a0a960b107ab010fcb71fc57f5cb028e0687d51b0f8ebad604a02b886282f280fab7e82b89983ba8290ee0b8a1dcf0c71f107a70107f3e074e20a199c40fd9f8ebfcc496408e6871610883f6de70211c44fc11f3d844711abc7007cf054b5dc9)))
(br 117
(br 119
(k 7 11 0xfe08b3674354d1d4cf142d9a86a4b99a4918933abf8cd93288b34f1752300f8afe82a6a5c15630556c1c1d0e38d03a39e3cd3b975d0104b0101739b708f021cebafe9aad8870110e3fe6b1613f58c25b18082e4b5d970b)
(k 7 13 0xb6665a033b72d9196cd825bf88cd42c330e8464e08ccc669d8aad8083a658758c4393fae3fe6a0eae8b68b6581ffbb18ce5343a023e03aceb5e6dc42b2265dd86bba8ab2c0e96cda688703919661dcd92d7412f24460eea3533062cfdb5d8c0e9725e1cea664a9ca1fe63fc66c8afead8f993c45413c6cc174fb5d1d0105))
(br 82
(br 180
(k 7 11 0x136012c52c0525f20be47cea5d48c751fc1ff0a87675ec0fc43e65f24752029209c246bce6c02f73a4b0d1c7522646b527b9113246a21193b542713e3fe2f9d98926af62f9b8d8e2046f754935a99d00fa97ca7d9b540faaf98be5c61d4d524589c6951f37533a94b0b)
(br 176
(k 7 13 0x2bdf4b46a998c4922d8907e5021f8902b37d2d9b153326683f696660fa966a922d98e2699a3b259fa8665e6be62f912f8ea4b4fc331a996027d0040aeb8048e6a925218f5231a7a48012d18f52929fa38ea7a4052ccbe4e3a999037535ed59f)
(br 168
(k 7 12 0xb0e938014f93e9c9938ade4b192350f9290040092dbc6f89d700496259a9f83f235296ff00178e7f16cc53c88010dc57b0fec49c50b52ea40cc6aea92523e62c6a43937ac4a789270fd2c01291f50024e0f73e167f60fee7c02cfef89c014fbde298201297f)
(k 7 12 0x29c342cec1dbe87ec3b97ccfaa99d13e008d53e7f216776697de1247b59cfe28fa1698a388e5f5ab13ae0925f29e05015f5ab3e3eb54fc0fca540b5ea2497c9f4a52dfc1663f9d010767f60543a5793d645ee766c340520a71d499ae9662a71dacfe038a1699e1f300e02d63b290bad63b9b1838e3a9983107c42a660e022d3f4bcd))))
(br 107
(br 96
(k 7 11 0x1c414628fb871054b044356c74b1b1c479c1ad86abfb34d54b7ff0178dc65413eebc0d8313edc53c0fbe3b949f60fbb88287e9aa5d9c6e23f983f7a56c84111aaffe05f2c68a7628884f9d8d0d27)
(br 173
(k 7 11 0x9f7c619b6fca5f3522dd3ec153cc2738d2cb20fdf48cd7183f23e79204405cdc99d07e48c769f65981a4b668f981a2ad773496762ce659a1f8cde3ab4b232f9973341fe6f18974d0556c711fccfef2fd225b18d50d4fb1f301fee21ffc3fcfe67f79700b664b6301ac5cd468453ee744ba696c714bf498c5d4fb3b95)
(k 8 11 0x8c960fc92c1f90479a5f38e134d47774a5caa79822307623cdc71a87717fcaa58286ab8ca80fd711d07ef1c1197c96608a5ca92b521fb9708cb70e29a0ffdbca87612e54c51197c9fdcba7b547105639f02a1d012552c162312c7f0ab5f937ae9d8083f471c752ea469f604d4be34f30be4462ff0be41faafdbc70bcc912fd0ec3f40d2597c8014fb0be52f8e5c17f58d2e0231d7f52ea90b1c752d54b95e98d)))
(br 112
(br 103
(k 7 15 0x31c910a422be60056c23c632d8c014d2f9197da0088d29c8e3bb0509b2a0df185f2389378ce6a41131413ed76af0d5c4bde4402cbde476dc62248c6ce88d0b3b01c57d67e4715fc71a45fcc0588d28020b4d397b)
(k 8 12 0x2549fe3f132c1c0a02c100435492300fca7d87ec5826bf8afee380fdc7970472ee3a90044fb0468e3b304167f72e9e036178e1d0be42f9b30fe65f217cdf889c8f80588ce83fb0b3b02c4ff1963ef76006ac6b238afef6c73e074049f38858a24608cfe0d014fb0350fd8b03f71c00a38ee5c11cbb8ea7a634628451a5ee0353eccd59888171b3a0fec55a6acae81d07f7665f2bb9a12d7634ec07e53d8c5a05239b))
(br 102
(k 8 14 0x1271c0407fc0b22d5710e81fb06ceddcd83a2480b839fc7023afee3cfeaf480e9d808711cea9abd216357a48c1abd223c70a9aa3a020ea2bded30b8d044963b4228d25858f982206e68e21d8d9d17453f7a342cec47362543b7b12a1f02e38753fc0576c1296300a15010c1395dcd83b3a506738e15010d0d3357108d71354b6583febb38883d5c79f0b2b182e22d80b9fc7305c53ccb1488d9d14e3982bb1d2edc43500b1166d3869cbd838eddd8e2c7e9d589)
(k 7 12 0x8e2271c0b0473e9ec6ea6491c1127f7ae474b232242cd433423123d93e7f147569a04111da11d72b350451a76bbcd67c2c054086acee6cf87bcd5d9b0d11c891592c47823349f266cea7d81b66224152c0e9d5ae9a513b11cd8e211cba3411e08231ce38f75e02560f991b3a66a34ec4737225acb)))))))
(br 163
(br 204
(br 186
(k 7 11 0xa8852c8d27c848d9911a2a46c391a0d3f3311b0e03814549404990b61ccba792858026ab8806d3fdc4143938a79088d0729a363e4f02cc8cdc9469981d050e43a3e1be353c94052d9b)
(br 206
(k 7 11 0x684b06be8d897922d53019897166d3cc5012f9f7346aaa7a41c414b66c1e2587c25c2d7f40af1e6a786b870525111332a389092a7bbf2643f44e4c83ae9210045c23b64f8fc4b4fa781bbe11e38d)
(k 7 10 0x14c1a4e068951a021082a4a11468581b8a04a0200e2e68330f4b05f9b0340401c5cd05c1aa65eeee09dd22912c5fb40d0be4fa2ea602cd5e99f02e344a4692c5f6c0ba98451a03ee7c4a3783ec4f1a02468974f5487a5f18fa8214f3047e0b63264433602a9e421e7693601298681faaf98be6a4fa962e02df407c382c7c0132453358713e027e0b4f2539)))
(br 182
(k 8 13 0xeef734a68d5f01361f36ed68a3245494e40778ccce3122224d7c07d4c59ad6469d949c60378e241282834e4447c2291a4a4688a8d3b2f9d93b51a11c7d489c91de6948a68d5f03c078fab36740f016bfa18e9b3494e41c4bf40de9950164a72498378e24453c05d4e6c498b92e16e5c9b2a661e0313301b105c0b80ca82bc73a3b8da90523ea49836240fa8cc15250fcd0899d0347d67c30c941a1f237c49133a1120b860d3b9b537d)
(br 171
(k 6 11 0xd52f76f0b052014cc4a5eede21c14b66c44163360b43ce8886f9d5f0c1b131296ac682d24c87056f0688815215f53)
(br 105
(k 5 8 0x33406544b80c699a64c76083c7c0780d539b337d)
(br 83
(k 7 14 0xd01cd29bb4492921c16290b40162869fc480207d7b42e7c1e0582647c714020bb16a836740b049c505806c41b3a5fe059d8920d01b0e0ad5898d0ec43a7db590e02034367e02c382c7c0a8141aea27881a1f53f6102c1f5069f80816148342a7f1a9e0e4440e73cfd8439539d80b898dd545)
(br 237
(k 7 10 0x278ce240c57ee36744714609f81e621627f1a9e0623a15050fc750ec6a78886bd32383b93aa8a29b340d13c0a23c603a9e7f1200a0d7d530c4324cc173444d58d9d0cc155b05431710e8293cee6c069f8050680b1a76621501)
(k 7 10 0xa7b59a6691a0a8016b0d11e32f70876286a783321d1417240d18a1a3e04e22e20ad56b8908d2945335da8d011f502506809f734b12184a009083f68a7e085ecc4b105491718297be688845b11bc0443246c445ab1b3a354422d00a22d5339b0de22054941aa7cd0b15f931355be340415054040e8091a523e234fd3c8dd5453b)))))))
(br 161
(br 171
(br 162
(k 7 13 0x1291fde0e49409c731ea463889a727f608e4412bf9934e4e3a656227784653d90463ea3fb318ea1c95e3ff3e2e748e4531ff2509c72de0e7bc4f9fd91e2d99b21fdb788a78394b05b9d3b1f501c8556c974c5987d4ad2c4413d67566e615d7936088be67f67eb646fa071d32b111fb)
(br 182
(k 7 14 0xef0be44a994d113bcefd906621e90784d258b0660faa497c8b80b9fd9d8e7beccbe364231c84615e3bd251debd394a879262377f4926ef89114f03c1195cc84aad8790a268578d2bd2662982f349ef04d0ff49b304d8d490117a924c9304a5f20fd6c5c55fc3f97993c1faf364b36ceb967363643e5667eb64607e1f3b20e624443917c8ee2d9c8bd9f7be823efd5)
(k 7 13 0xfa621f43d2404535840558764be114f3e9287d310a69e7d4917044fa0119f4d07ea79f4cc364be3145ecd3446d997c3f46c9d45c553cfa927792a0887e8139f8b8d6c55de9e05b9111ef7d256f039a56117d4a4688c221fa0bb1c17c8d256c54b308f7a7847aa4213b1b66012f8a9431104411a909f1f5b30888d495f4f2399)))
(br 182
(br 179
(k 7 12 0x35406a99fdf46a8b88f1d47a4a9e12a343f74fd224c1a9f8a04b2e4a92e4a9a9e1f1601aab0e495347daad611a9e1fb210be4114f05c1e897d0fdc791ac503df4cfbc71c691b3212f2bd2778b895ef8d33a9)
(br 119
(br 187
(k 6 9 0x21c463f63541c46fa7780f92718e52b8a2207fd764a92a390fb4d250e58c0be6149997e30844aef390669a19cba2d532bd203956073ff1343ff5e038e446c56317b3)
(k 8 10 0x49173f150ba842451288a087a6244abee7a1df665f3ea181dc5ecfbc62aa57dc8d2cd527edee9aea6604a7e9b7d08819e398cfc03f62f1e3fe07ec5d8e6c2dfa71cd50a8bc6bac0822e94a85fb1177ad90c8d4a84a97cc78c60e66d6c96cc0fc9e25fb5b25117502e7e223e14839722c4d976112eefe938d34718a9cad92807cbb567629a01fe9b1e2a3a42f94d8f3a49a83259795d90f))
(k 6 8 0x2dca878884d9f08a238e097bcc21e3e011d5cd825ef0948e056c3df47108a3fe22e3c098e0842317c71f02f665f71ff9fd5)))
(br 83
(k 8 12 0x119f833b38d4f750230462f52eb1a02921f7041fb07ee24236987ecac40a7c6ba9962b0cc7517159f956490fc68086862a541a31434453c38d390a46845c74f55d413c557638a150fb5405140fd91a0ef6c342322887547dd44c834440d5296f566a8221b2aea2301c4386b258a07112644366c2458fe2d743db8b3b7ab04ee97f1439fc6a7827aa60d2f6e3f715eea870347693973f132bfa264347c4ce2c18c91f59707019f)
(br 193
(k 7 13 0xbbbc353c1d6f44a1d45cd6ef9b46868ffc0845868953cf4156591a923b4a7361596c8f12cb9d47a1193c659c8fb19f82e21c3ec75a737c3e78a234f8d0d0102c5669aeaef6f4f6582308d7f6412a365c2546ad80a487803e5c578fb19f808ed954688408f7d8e642dfa4f44284f17d203847162e3fe11bbc2317630d10a2cf151a59b7a68796e7a62b1861071ff254f9f)
(br 204
(br 17
(k 7 13 0x23ce336ea1a3d04a9e660ff89a1ff1f013b08458ff939365435324a5780e3fe2e9f3e126341d51b3a2dcace58a1b36198a94d4bcc8074d25d52661ff179f09a7202f8a9a0a82f8a4e394f25011962d92f19532a1dcbf544396f07500a4a7846fa2e039255b4f210f)
(k 7 12 0x95157787a4b2c11939282787b2c4f3395355c66a93b78b78facb025534cdd53c09e29aeb1aa901490013192abc62a6caa7b567c5c748e42a9ed5211d222010254d011f05c01234473e9a248c73f2e9f32234d501f12b1102e9f1b02c64a99ba83e0b8071ff39119c6393b4462f8a9f3e0e5bc250be29c64af48ea4f1a5d89a2e094753f18e7d34e47c17d5010d))
(k 7 14 0x621f907ec094fd5767b3545e3c6a8bc58d51707efa6153e7c1c47edd50207ff54ef6aba472230ef06c288e2a7cfb18611144a222ffa0c63b79f4f3d046612508a26a2d0a4a9e1f113e8787b8f257947ea12a2f94f0fc7a684a094622e5e6af1aa2f1649bbcfa22d147ee3c7fc2508c349e1fba4dde3e47eab18270d1096e4aa902a1ff8fd53d01))))))
(br 165
(br 179
(br 137
(k 0 0 0x0)
(br 113
(k 8 12 0x34620355fd5b0f490639582ba83c6249210a43b9b00ad68b1e1d85b95831d43b02ff8395a90b676750529170ee6c315d5fc08ca9da28cd5b00bfdbf42296b72b52728960bff352abfeb60a1e6603c6a0885fe177f4b5b2ed2e1fa872fea57ca58d56d3c3ab183ab7ec79b212c7c5d63fc955fd4d05cc23acaf287f709fb22bb17fc7ff284a97fe6aff87ea034be447f88f1a68114b1f44fd11d7915fd5b0525)
(k 8 13 0x250f085322dc725c1f5d5330052d1660a4a1e229240ff8a8a0a5b8e02e9a97a96a846308174b5b0f05331f1e5092029692e05250f12415a7dca0a5b8e0454fbe13170db29f9701ec79706bd73b16c3c1794ce1c02998fa9f0a446498143c475c3fbe9862296621ab8e42990ef295b5492baa07cb99ac8c90f880aa6720ea7e9a136725e623fce58a9a0a9e1de52b612a2f9e962a692a4388d8a5f32e9ed5314c52547fddc870c72a3fe767505338f)))
(br 131
(k 8 16 0x2ec840463ee9ac24a0b64722cb1c6955b331347c1aeea2b2a30c23d7310638f8ada579644b42465577ca09d22b607c5038ac93912c8b2a2a4a0e576362285b914b1521176612df285b38ca8a99b2c14444b9987c25a6aec30e1f96442454dc5764209a962a0add9282da58a9982af812c58eae26213f8a4a45830e20c5957571114519222255c44b5b752505208b2ae23e2ea2cdc58e0842f66b792922a9e0911129ad96866278331505950674e3f0917f934907d53a168cc443f26bf94ec433155b4b7d)
(br 119
(k 7 12 0x621890a22c78ffc08624d9163c1447ad9982a310341545c7114c6c781114325365495423109b12254d8954d325c5163c142558c83850054b29355171e84235987126c49aa2e971e66ea0be29214c9198a1a13766c2598fe52ea12a6c452cd423d2cd314a2a78849879c78228ad5c911e0a810254cce88afc9de335fc59f)
(k 8 13 0x8f054f86ac78ff8c98f057111e6bb24be4a35d8f868a0a2acb047aa0890ba59aa8a3e3ca1147c5371e22b1425c48953e45c907fd8b37424d92a8a5f15053303e3360f888a1ad1489bd3387658766485f2898f3326b2e6c141187664a68cc166d7c53ad82682ca96cedf4b40152c25ad8172408a7c161ccc3548c341f423ae9f75b094152c54533e88f0516837bc2103e0515a6a585ba9244664d052d119b35))))
(br 157
(br 119
(br 171
(k 8 13 0xc42f9f63e4c3ec7f782e14ce52bb22a236747f468966fb314ebe293e2763dcc18ecacf5c5f76a34ffc6f2989a0b8ac69423991ca62bdec73602afe0a8fc634ffc469885b1715630126c8e0a85fc3a128402f660b94cfcdbb99b2633f6c62f8cc291363fe8d5f9d17d1c46cc85c04ffc4714c3fb47b302adea4729750c40724299a54f7266a7644b7d27c3f4b0bf63f4b3fb29d989a751f847b7a12bcc4171529d723)
(br 179
(k 6 11 0x236ac63360630ea5f0f34940a92e4d8f4f18d5f04a319bc90256f628871abefe0cd4f12503e7561447cd3c6357c8d0d23)
(br 131
(k 7 11 0x8d0f66237bc467d0fece6c09b672f1e3143863362365d0e3103f49a7487fc9b6611b98e24d4b8f5f9f07e9612c47ae628721d7c0de72e4d8f3f1884d8f2ec8d4d97259bd92542e25047671e2f8a81fdd7ec9a3e3ca2d8fe38e2a2d9669b1f56166fea5b0476617ca552d363c236ce6c1347c6c71477cda596647ca7e3175)
(k 7 10 0x46b5c8d364d9e843c6919981523137660be45d2c8517c8353ee8422d093c406d09f87fd70151f18d9d22afbe3802e7f678a149187e8233f18896238f02f1a95a14d3375049e49ffb419d9ba97f140d0c7266c8f10f8e35dcc62c76e07d6cd8423a1d1f66146357e64468c58c3133af239f))))
(k 7 12 0x461577a5f21c47fc2d8a999acd842c88331f19571a580d52f8e141ac2a5e448c3c4a8a623350f3242ca99acd82a0f9cd8fdc1e1329ab238c5c54d4990b91c680815779a84f868961c6a2d8d43c8c4b166b10fed1861ff6c877ec9f967561cfbe056c3d4c05e75926a1798e6b65a47361cc1b9a1f88be1ea603d7dfc251a89f930d23017d))
(br 162
(k 7 11 0x224388df4d70419c38d4cb0664a8d22c3b581d6b0754d9b8f3981f575184ec6a27f1dae1d96021985991c39a93e11b9846a735d4e1c0be3abc3a7e022743948d39dbb45b35ce63ff4d07459164ffce673de164e4e5578e89d1cd9c3b5a98a673016dd5e5b239b7d2d)
(br 158
(k 7 13 0x265d43acdc784e4d04e1e3ae3dbb98c408b8efed70e03d0ed6199926bbb0cf5c0f970ce1c1b26794766c1f897ee6d42244c799e503e3c7c43f9f8ace1c0e3af3a1e62ea221ad36660ce6e5c2399871731887ba8623a08c5689c70d6752512e24ce1d7c11c68ac48f788e6c2b1c6660f9a744723362259bbc11c6f48acef1668d75231701a92d)
(k 7 12 0x3f4fa6a58cc0e66d2c02a5bf8ef0113a1e624e440efbe44fec93247be75be6c0078e4c3944f793687054b111fcb70fad88b39b2ce1c5b3f4b232d0fe43b5968233b9890e1221f7260221d663e736079bc439cd03c0780a6e9e4443b5e44535f11fd95e5bb110eb6afeb17232d7ded)))))))))
(br 121
(br 119
(br 102
(br 90
(k 7 12 0x5e8583357a45c0662d0bd20297f284ff6a83c2e6a0a85e32d5097102ad509072711784cd8350d11b3a1282013d36ea5062562a1606a13f220ac204bac7fa788357f30350ff3b76e445fe0ade198bfe839f2b08bed9f0669de3cd371963)
(br 118
(k 7 11 0x33760e1d30a2f0706e5e135608e94631508c8a1fb6a45974162281fa46131a38882534d8ec46c60fd05e0b890a72276f61a217a43a5248c8b19712140f0cc5dd9a80c97b185ff17a458dec910fd05)
(k 7 11 0x161ea480aea1d4146402c6ae84946b18522e0a6de2471066ecacd431bd89fe336a87e8120cc584923c59a87ea25f182dd8e22f0bdec1fa033b65602849aa1989bb2f32145e1f501ed43f612c446aa5bf849ef0aa99a8f60fd0ad364e9fc24190fbb05915f03a47fe167c1e92078c51616028c87b2fa48bb8b1798c85e6e90b3502f392f307e8051a979a0eec3502e851ff81e9078f)))
(br 99
(br 107
(k 7 10 0x5b8bcc66e4308f129b3526c5aa2f18b79b188ed4eb7bdae685ae2c4831970be066d7c86ba6298a08e04a7af12064479a5da5948cd06bb2bf8a1d737266c29ae8638129baa29360ca1d3c43b229b9ab924e9fc44ce8bf957f5fc59f07)
(k 7 12 0x638b7c707d91e3951522a140d0c82f228a83c78ba0bc5f3767b5f0b5e32f1376ef61ee176df1c750bcc6445078f09a2e066dc46dbbab189a122f9502f3179392376be03d3e0f8e1cb1c8ff5b93832074d952b07623170edec0bfe757fce59113acd05ff6e22121d83a6ca8222ec691a025d4bbcb2a0336e1e4fb7b0ba5e6ed17e3a913))
(k 4 8 0x632e827748bce04be0e668b)))
(br 159
(br 104
(k 7 12 0x460f208323a8ea22230ba0a681d4450449e6bbd2c5aa091c89782968230f03d06d2f8c3c4ff1a08273d8888e4401dae9de311878223b118c87192b3a22be75414d136760379d988af9d50537c6232f0513)
(br 118
(k 8 12 0xbc37c6de61ee446b3aa6db84645311505134287b055d8191d2461a7a49c290a08c231b419f052f0620a10446ec191266c465e0444d3a02984a58d29451d21013a447fc2c26c9a2223271908c9b931d32621192f3d0ee2709b36e65e0a1352e17c6526233d270f4234d0508b261902f977cd135248cbc3c9324ccd37c902e889be4a28051e9784207ee6879184226aec8a59979b8c9c6065fdcbc0a119c79a45579b1d25)
(br 90
(k 7 9 0x852ff82d06c2a6a0831534144c3c15c9a7a162685e0a3366c9b4d15dc4f4644b7789b3d191369a1d52cbc143c949d01ee7446443aa0a6db8985e6303231632b04fbe50976ec7222f052115)
(br 174
(k 7 14 0x17aec5e63d8839a2391131502310d05344d6425978322ecac2cbcc151782a6a0c454164484225c61fe232f2ec4e2f2ec5f9a669fe443b97a582fcb59253f48c3c2449c0ff2f3d1dfc6273b8e8272f2cc9dcdbb0bddc2f91059b2444893ce96613bc79a2f33b8d414af7609b354471886cc1d572f1917615c65c4ac8517878264b27987f23913d0b25)
(k 8 13 0x1c4232f3d0960ff92c8cbc14057789645610bd4e3d230f1369623096ae15d1587347401a829b0a078054bbb03449b0835147f59b352c0d0bf348cf494389761ff268455771028cd233d25190e39d1c76e8a2dc3fc3207130d7391d6ed2c32420a2a5e6014118c969786ae2108461d92d142597985fca42041cde33d8888c4c14540b4f40d11c2a0825c2c988a0a230f590f47788c57cd3d9b00d11c08ff8966b8688cf42c38ab85e0a089fd9a233d1926ccd258864c26dbc444dabe68c8c24d8892fbc17e699a7a21230f25916b)))))
(br 147
(br 149
(k 7 9 0x1a94c299a88a13a986b583dc0de386a56078912f32b11aea371d45ac8a343fd74bc16a4079a974489e922c68603d1a45c77514463ae8351614370686e05e6d7221b8e5610e3475c5114dc55a35157411a18dc450727b912b6b0d4d59)
(br 154
(k 7 12 0xbe4ca9268d6662f29828387f254cc14d43701a67122c9f80ad7cdc8706b5999280a4916abe02d49a8791811c4d73ed050f08ccc35a6928352f30dc6a0d4edda23170d6464c0a072716b911acbcc941dc88cc3925952b19)
(br 169
(k 6 10 0x10eae1dceb0e0a668a1145e0a128232f053309f18447b20a4a9a094cc4388dae4a136567c8a0aea1a822232f30171cbe9506c2f05a92b19)
(br 174
(k 7 11 0xea660bf8ecc14922ac27c90bdac3c33549b2a52697a491825471124666a909726e49d494bc2b1d4e30fe5f2239d78c9724bc23a680387fe488eeb760950ff47752f0f0d68eab10f1a3587ec8d65f72390f1a03817afd87fb587e4817d5fd1ef51aea660b8a0ea262f4f891a90f158281fa878d6ec75331b20e9a07990f2a10d997829c8e4866ea1c66b91712b572519)
(k 7 11 0xea1e0a460e5d0752f05c5007254d2ecbbc52efb4874a83dc1c3d9601c3c070cb2d0e578e488ba257241c18bcafef2aea4a5e43bb43ac3912461a35a1d740781e4603cf661dac234383d4c1c313a8073abb78c3dc227b7248971c28874546bab5e29989a331c6ed38d74e307052f0911f5051a82fc83ff24ea0a0e1e298d58a0488fa879a98c82f30587072ba911)))))
(br 131
(br 149
(k 4 6 0x85108141d44f1410d344c45855d59)
(k 8 13 0x2613577da35250254ddb02a9a64dddbb1c324bc9a4a2699ca82631dd5143af28d64e661ee0e2d4665d59026ca81b3dd3bb78c441388998382d4826ae9981fabb4a8e2960566ae32242174ea7ea28c281fa5d17f4647494268ccbab35202c922146c1c84c93a9de25a6a4974164a842e34ad9827489faab8c92978649d7146a4a5d84dab05756229f3a89817e2ba829bb59b220ffbbc9250cd25b5a7f2448a569c96ea660e0abe0913b89ac9954b0533014e6eaca94b0705132d485354900e0b1a976145aae8e8354da48beba0bd9257d))
(br 155
(br 99
(br 178
(k 7 11 0xcb02fbffa478cbd761145622724201f64ea1fb8d5bcedc9628c99f5f2ad360ea29b998c5e348835038fa88c077f275d84d8f392ec270f709c9b2a668fe8aee6e13654272f0c57f571add976771d5f25)
(br 90
(k 6 11 0x2502a26cb04e2f33194a6ccc62979287f82618c441a02fd907294de6837079f333f50136306ec73e9b3300e221c627b3135f0e4cd2cc45da266e4a9a01aaffb19c837134d252b)
(k 8 11 0x27c4c6603dc8c94dc0ac0f3e267783a07ea6aef34957c448ac4d961fb81ccc4d17980fd71a6af89b1e03f4740fd4d0f725110dc09d77924abe1764b926a1ffb4110d430cd33098775de692af82f92389b2c44e3aeccc1cb18d64ebb2ec729a4a23b61e64d85614aadd44c14df66c34c91b9acab9b25102228a0bb01d34944411eec957f244d898cd0c1312914ac3cc0466c6e4a2289a04d357c4d3725c93a826252b4fdb7)))
(k 7 12 0x1586615c88365e1a9b904847ee1c63f5c97f707490d987b8e9220f34a9c6109e84266f18eee3611db35f06b713f5071cd2f34a958466108bc65d83f48411e988abfac61ee3a05e335c4fd5d4cc5d8a634dfdbc29afab8f35c644ac0fd319dc757d5c0bfa49bb2330579b1b81ad7d23a4a8d61d92b9a6e352f32b7d25))
(br 163
(br 99
(k 8 12 0x4da148a1ecc69a22e385bc6a085f37525a96a26f6cc7b5ab6f3114c426eac8eea4de4db8a898e34513e825e3243fc63179b798745484649ae6c17f266eccc94b2ecee1c65f365aa287b8e9280e8d023afc48888e5497cee2fc4e485f89044475fe39dcdc502f7542b58337253a23c61ee18e056a0ef4d0e1ae27241f1c64e6b55dd1423acf245bd5b58a65f167939aee075de24334778ca94ade99a4d334751cb57514c0eafe6bbce8039787f8a90bc3ff941ff637501d343118c7ffe3b51d3b9b33)
(k 6 10 0x423685071cdd99c6774b2f029b378c51669dcd83ea8a1eeae4a2281fa9babb54841b81f52f946a55355c4bcdd4ac92e2f3e8571d372533))
(k 7 12 0x17f556408d8c5e6e4a0b02337575487ec2ec1fae36b29a298a45d30539a9f0237a5d94a596ad545c90c93f5819b050705e7125909463017125e6861fe354849b593f518e3f53754b55d4d585136cb26c346bbaa59368762cf83828023236e2621151983882322a61a820bd105d454bcc8437250b2b35)))))))
(br 131
(br 117
(br 174
(br 159
(br 62
(k 8 12 0xc52743b4ec9a59924ea5d387d411c2c963ea05f3bb726220b62abe61ce7402b780a8f8a09de520422b72a2a96bea009d20a9cd6d2e4dfc734e881152f70bc1f1c323d380f9e4a393bdf361ce74477fc514f260bebcb2a038fe48eb62a1cc7cc760e23aadf1b9cef7a58e55715c5467345927402ca97f87a972fdf18a9362dba80a228e2f41f19d4bef8d0d6e22f0443d6bb70965fd22152e9f64b215640a90a16e2af8602c447f495b23)
(br 90
(k 6 10 0x5e0b0a98a538580bb30bc147f150765fde96bea59bbd8a193ff00e2a138280b1a021cc050f42a9fe8ee2511cc2a0aad8b215054d00a59a6808e3151ace7de96192fcd)
(k 8 12 0x6294e164488fc60a8bc163407ece8a58a3793bf84d17e283f4038adde699a0ffd1c44cd6b2491812e24bfa489bb02d763992cbf8ce31a87fc5732582fe307e839ce88816ff769eabea2ef8c276f0322ca38884711359248c4c5993bdf764b858b6e93a4bc8c8425d343ffad9dfd25fc696bfa16d34c50bfd2cbc510fd13ae62ce766c1f119bbcd0ff26c514b032de24b7f0d626359252c8c07e9463cc2313cd77)))
(br 119
(br 161
(k 7 10 0x4b0df663ba5a7a871cba5c882d92ac6ffe420be497e3b325dcc4c39bffc8ef87f51fa98cbd0a00b644b81971b2819723ce391155b5fd047d271ca8deee0c8ef2723160e34abad988fab239a88eab731311c4755b98de4735910bf7b2754b4d)
(br 155
(k 7 11 0x13e75bb3b9da26b94ef9b2a0894fda27ca7736442ef34974ec8c3a7d821bb1383f4975d8bf8c2707ec79b6135cb9bc72a09bbd98c52f3b83b1129926fe3b88efe3bcd915711e924710e9f29d6f35)
(k 7 13 0x1fd2cc2316045bc91102a960a8bf15d4c59f12e7e310962594d1a25e6c8f186a4eb4d2c2ff1c78f365455740fd6d8be6eee30354d8909b1203621df3407c5bc05fca726008cd0fd1384b7f1f7351b233adb08d6680ca97f89a236454c12c9ff2b3a25f0e47378c544ec887e9f1acd83351b3b23c6299233aee97de09c350fd3bce94c5f9012349)))
(br 99
(k 7 12 0x46a11e23d35ce6c1eac875aeac39cd8042ed7ec3fc3ad79211d7ec475a8f893a897375c510f223361ecc4fd588e48accbf2417dabae289a150eb770e6a322441641f1e5954d2d013b7f1e79a9b2a768df7f4ee6c8e2d58954b1693aed29c96ff8aea13e4b669787f896ea19bc633497c72ae2539393ea766dd82f27215c45f566dd9ca155b9111c907)
(br 89
(k 8 12 0x4d77b59d71424d65678a11d7ed2d749f2cdd4cd1fe4c533fd889a0be5347c5c766020ff2248bbc981f3751c67738e476677bd2c9f16c5bcd26d58871092fa425e453c50eb62ad0a7fe87b5d923490c962e68ea962a3a825c89fa96f264c2de491838756111ade10a45a64dab5b122155b5705fb5bd92545be349baa5858cde338c3dcee66ca85d9fae498aed75911c66f6f1669d2e321b307c4633b8e9d2953b8beb230a628530f8ba8dea707ca4ce5cdc9913f55719)
(k 8 13 0x64023a174740d4cc9b360cc9b2a9607734074d01054ffe4d0b02d1fe05417b8aca97f8a6239b5f325d1e5b23560962aba0664d1348918463539808fee34aa452d24119a92c2f656c5b0634d0b0d467643bc3377120cc5ba8747c1987e8337602dfc464e52a899b8a02c17fcb99c282ff1513adca8bb08c9ca2de206693de96ee0658c4b8397471753f50be6ab0b49893de01dfd48d1fd7cc07cd77ca8754918b9a0fc62ab60c82ce55100e0b9733859157)))))
(br 118
(br 159
(k 8 13 0x622bb58ec2bb170d66334bdc578900a2b89f8f0c323ea8a09c544993816af860f882c6401b37f610e62720c36ae1502e184e4d0e89a2b8a56dd51c0423e66f39ba8089d219bb38d26c4b8166dcc93029888e23ba81ce65e05feb79a228d895e509b919303ad87f932705136b64262884971d4bc238083e736b7222b9ac3e69d45e3150b62a1907a4e622b80f9e31509c65bc4d2da385888162f09127dade4db4e517875ac2d908276d93110bc2f084556dd51c2bb59885106c9c75abaccbed421294902a5b1797c85efa179445b9157cd23)
(k 7 11 0xfdcbd8c4b93ecd2f0704ee52f753f5097e35d1d015e311b22428b0b0448a05444eb9a0e469c60b1fafe82b9abab60739b3a88e2826caa4423bf93f684e71269a8c8ea72a1418b18e3157107c59a31e5750711f1e505fe91cd155b11070505b5dcd07e3a5b038326a0ecd8883bb8ece6d4c0e85ab602438fe4e2f19ed06ab56ca490a5b0b237d))
(br 97
(k 8 11 0xb64d1f17503ff4d9b1ca5b255347c5d447140e6cfb463269a8c826d9f68d431a68462688ad858f808da83911b3ed05222eec9a22de6a1a83944ecf684d29cba6ecc13627b43fb97dd366c45f282b0645a69a948358b2749008f64d62c9c2308c4c26c5a58350bf48e2c9ecc258d7a49345a68358b27110b4f08c08c04b43357fc5e4db319ed1029e40ad8ab1229702b64616028191102eca14230588e328102e0fdb703f40b8be94ab7a78462d0956f113646d81230b5b357d)
(br 90
(br 119
(br 188
(k 7 9 0x45bcd425cb82a6a054f44d31cbcda485e6d0fe5c5badb942ff1cb88975f71af18aae897e322ddc6d12217e3155b0652e3f25e2d341ea5d3497171dc6de38b630b0540b0a8ff8b3cd2c426bfd8e4552d3e415c916eb65b85fabf2f4d044fa4b92efe61787fd9f18b7b3776d07)
(k 8 14 0x1ca22753fed09a226a4d866a69484b2fb3ed490117121004268acde68488d150e3155b17908970af186b6e7e0bfd22af9aba268b62da6db8b38d25c014d12e9a7e23c6212342e5981fe227d4d631f566111fd46d1ff5b93a5e2c2c08acc11dd53e3ea66bf8fdfdfb40552e8a4598cbfb5241218cbc3f9b18229b164598e5c2c0cc187f317c8ea1ff66134040575b10c978e2268ea4b0ff2f1fcc4b0ff972d8a838f886a01fe5eea1216c2282b9db84bb30c978259787f82597e88ad8a838155b3e897459384b2fd45ad94e8b63110b81))
(br 159
(k 7 11 0x44baa2832b307d7bc1945612249744816212041ecdfc8959f7a58155b0555c0aad88e9a4e09dd62c26c7c4e30bc2b2302b64211c9cb6138280aef1ad1e6cb6341e938bcb68b16c845a05816b30c8541e040545fca0ab88285e8b1682a0e9ad622136e61f11d4239d9673b362ab61c49b3638f289b4d590b64d1341c444ec891feb74d9b150506b190705b1511752fcd)
(k 8 14 0xfde0c5e668848d6585d9bc666838aad83b4e58d1f175c505b165342f1fd669bca3e2ea0e01f8f28f8bae28e50e5757f72f26f68d4641167e794388e22f48f28f89ca1feea0bf9614245c794cd155b17eda2d1d5acab2c472a5cfd82a16f2ebba8f8a683888280554c1c14008bf2960e5e4d8d7640bc641782a583c2822d71b42abf2ed0157f77a59a807110fc0ea623f6808221f81c77b9968153fd9539b5b7d)))
(br 76
(br 188
(k 7 11 0x166ea0e24d6c058fd41de36d028e31fab6c9b0ab8072ead80ec201d84a4072eda8f817a4974570be5c76616b61482f1c97cd9db859cda48b3e344ae9661607eaae2905efc766da0ec29e01e1436ae8e85e2e81c03b9cda7db802230e41691b992cef579b5b7d)
(k 7 10 0x1fd661249016350bc16ea13de126fe6a1b526fe0efa0485e0b02c25d4178486da70fd2c2df48c4388c02fbda0da0e9e2ec8a010d84624a5978f8896e612c211875070501c466cb08b5df05ecfb47c4500926ef24ddeae00d9a58da2f334f417e680918499a334248c23ed7d6b))
(k 8 13 0xbc2a17c99fa8ea1d4b7b44d0705aba96e283ab79a8c87287fe496aea0e220a038440bd9014220fd49a238617daba8f80bd67b416076ca680e0b857d0768a24d2cc2fe1860a02028a98bbe7d0e56d49bbc323a8a9faabe689da52b8239e8578c9e3471064ba752f09cf50a17a688e0ab94038ab8a5986021d454e5599b051110ab2729782697e68088405f34cd4d2f0eb9a3ad58960e0a2a1388ecd4d04e2621164ae2fcddf3d2309))))))
(br 120
(br 104
(br 157
(k 6 10 0x7ebda04c3f59136bb87ea35238b046118915ff775f5b50bf224382d3cfd437c1829b792e444b118bc785311c8d79ac28259a918352341184350e42fda9638c4e175b428748ed4135f1b)
(k 8 15 0xd88836ba1ca0a22120d858268d85c791e003c622237d0e517888915916b22172f23050906c244454c0478d234e5e1879404141d5340413897c602c8a681be32448e1445641c11bef696b2c3a82145fc696fa0e1c67eab2bb9a0eee3595d530f61b271d80b27db16c358505f55913601093941c16dcb6af7b06216298142f2b071be31105b0f97d0020a0b2036e17daba84e220e13835b7850d858ea38cbc147731cb53d2759092302c0be30fa4e29ccf2ff051723ed13))
(br 118
(k 6 8 0x638911171070bc24147d04ec62d908482458db4248a0a2a1255cfa0238a5a18874353f54941af)
(br 97
(k 5 9 0x281d71411769f4b6440be714e5341564054f)
(br 83
(k 7 10 0x2f0920c5e0e1a858071b0351b1908a362f07053b41b1783904357d2d2b00a0e023220a120c5056b00a96559dba80539610945658a84faac4c1c1684ebe0e0a7d0d410dba15750404714054b11898b461450959)
(k 7 12 0x7b3505e26179681214c4d04d5340ec2514fd5642d022ed004d4b5f4089aa095816888c5c405a4b11b75a839785ae5012266d02bb7010e7b4b5356412c251454141ac880a1b1ec00cf8c409472759214054284e5e7b5991130145e057354f02b885b749fa814be44857c4891614118494c2717af89885024fd55c070fd427b7090507ea5d57536d77)))))
(br 118
(k 8 12 0x2c920703f463972f816e44cd29073f515570d5041b23423492f2356c240a88f1c249b4125e7ea0382a2f090bc2a92c60c5740e3685852aff96a5e9246859189f60bf8e5437c18da5f6a3519850e2bb192ec5d88edb69c63891d2811a49a87ec5a7908c52d08f3511fb44c8a0a6117343f6968c91a11119141b2d0194d8078c441786f8c8c4c228d854632f2109003ca3243fcea5e15dd464bfb95d6c540d90cf8c5330042fd116d311c45e72998363f99d4beac08f5c44c41b9f1300400f299968254bf4fe5fe3347cd3bc68911450705)
(br 119
(k 8 13 0x26d49146415090545be389f2f9504d73b7a91308108ca8aa28382f3f50545ec60505e7ea17afa8b6631511a4eb88489be30d67527bc42afa88d8be30fd02a2f090544b2f07059102a0e0476e131a17c05c091848236d124541cfd443db89fb70b046922a6a0bc2438a59153e0e0b8e0895fb549058d4046921fa6b16058f05ec60d430845cedd1ee238e2c121583978c8637197b682d8b6e209110a6b6927ea038c45b4963150b71501cbd8c1890222114545eea1208aea2a2f0771059521)
(br 113
(br 99
(k 8 14 0x64134042dabafc885be30bd48ea1d5342ff2ffad808d78b2a16c442dc8d5815c888b88710b97e442df185ea4711ae5f08baa682997fbe9c62ff111c62ff11755b95334b0ea3a99af875952548472cab688988d60d7578e09a6617edd5c47c41de6c089a716b9511456583801952542dd8c2f719563871571ac4413b7a8d75710456d7e452c8405b47f97fc0d591dd41ee74223891e05d654b702262b50f73a11d3f446de44669fa99a232a0e6dc4b9107f3711195076b4509)
(k 7 12 0x359d4fd52c1c2dca8cd9105bcd914b5f1fb86d5c1ab1825afb1c1cfd4363e0570bcab24ada59fac8af8492f0114b2f6316e22294be11b74b13b1a5f274fe9692b72a1851a8a2d8363f52f1222ff3f5574bc709210a9310918e1242254bce526d482f5f12a9b52ba66cb59))
(br 105
(br 159
(k 7 12 0x372a224691a03fd1c8a0111954d2a4a98d04d00f1d488b68c700655d431d2bca2562537344d2549d91278d6b07bc67b08e5e3dc8af8bf8e07a8e0da5a6c7b01e3a907a4e1e80534074487a1680f1f2ca888286b255d52c950100b2a004f6a66fbc272d78cfa037c76613437c63ea2263ba831eac62474fd115f0913d273b96a27e8054fd47b7c76b23)
(br 163
(k 6 9 0xe5127b0cd4680d490a832a08f569a54c2cb84d42ca83b951350bc752da2543fc5f25ea4fd43ba0aa61446afb0c23477520241954d43)
(k 8 13 0x2cd80444460529d43114105310c0454f186bb727237d2ded09b2a085e33db1dac310ebca4d1f13949ad72a5a221f1121793523c67293654157c09c254f6fe6a9a0ad64a91ada3db1ce526ca82baa0e285a91d487b4a82af80111d489a3e04645c7277287b4a80a682b5846638f87b0e4f6d722769ec3913c4e3875e505a96c50adca029b2a0a4a82726cab6e741b13404ec26d987b010070c147ee006750f8c0df191d488811e300a96d658af8911cb8c1443b5537d07)))
(k 7 12 0x21035c3bef6b14359d7941cad7921fe2547c4950ff752f07050195f06ab71e1fb9b71c841ca5fa6688dda5f22e136ddecbf220be1236cbc70ea7bc506a9a0fe2275ed1346f91355b198f051f)))))))
(br 141
(k 0 0 0x0)
(br 161
(br 117
(br 119
(br 76
(k 7 10 0x1bbbe9c8a37b0836a4dfdf401e5e55df669615e9c96010df026e458fec614fd392ecfb425a9c191f64c4dfd7c930c8079530cf8de6d8703226c02be6dafa722f9f4ef5b4a89a98753506a26a62583292be12df463758118d160caf9b8b32d966c2a60f4c693573e8ea9fb3816d23)
(br 86
(k 7 12 0x6a1a85c041a97e802354d111d45d5fbb30027efa599f407ed1341abedb884c6539bca70d096deabf600a68971eafb84f181c440fb068226a5fb12f3e63064fc35045673e0e9aa72a3e829869bcd4447d5ba4c0894cd41129cf83a68b77d178f)
(k 8 14 0x91138351ff1344f8ce9269d24db710922e913c58152706534024031abef2fc62dd358c5f709e1c2738d344c26f198c554ce3599f42d8b76e214582bc722013188c0ca848ad83f4440226b22b60fd7d07fc9e3c9111c62238fa8478d064457c78ca717f8238fac8f19c6a60122b22137f7d0b7c62712fa48d7c1391897011a89976272fa85b352ed2d7f4210466a264b2f35f2ec3d270fea02e60ba580b89a683eb787ef48c50d1345bb71327358f09c38c4437140bcb76e4e0457cc2708f181c355f4d1305f6e4d07e83d4b97e99589)))
(br 107
(k 6 9 0x1d25e65b5f35f0d78df4e31b9f42b2d9d4047d9509a6a571352d7e245b0643ab691ab82dab9f9b8a6237d14e131912c2766235f77)
(k 8 15 0x23864aec9a8bc8f2f8bf321cb08f92a8907f3e92f38bb8d672ae05f2f32b82f979a69aecbe827974588408cac089f231264e0c88d5d840ae98e60a8bf4c6bae0bdccaf2e11c08ae3519110f70154d0ffafb85fae4691a010d1661a47021fd66c22cc348c65ac53896d60de2b224b7d7f102d6462052c25c08653cc119a7c72e11c086644457c24f4036ce545f08c34bcc3e112de5e6955700e445bdf6540a935bc96be6a2695c7a00864bcc1e87f27192f31027f23915f03fe19070271b155f95092b)))
(br 135
(k 6 11 0xfa1787b88209991164611468898f198225f46c2aac8f1362d1c4c044fe15163310a595e390fa1133890d2041157e9a95e975d314f)
(br 120
(k 7 12 0x1a81ac204c24f408c4c6c8a0d04c3f60d31e24241b06e7c890d94c3474a45c406c9eac4d7c09c2e1ef18d89d49a958bea92a43f60d0ee264527cfd47489e255e1b031635c045d2a67e145f633111422e3c091e45a3dfd445c70103464a90c27ea30c2e3cf8383725872224f91869dd525f0927c890d3b8110d4f9dd4c0bc2d483bc5a144d7c1702e9a21898f354f)
(k 7 12 0x8f45a78091b0a8c71a98e32052d98884ca9ccc98e3f531874c0e3803fc25c47c6417992f1cd46c54ac6601fa1ee2f34af190a639f18e2f3094598c03dfa636148c3197aec22dfff541fa0f703f63fa4e90221a7491db8e99d0fd07f1dbe9d5c78908d3e4f98cc40bce041153234f9a84ff7c780886f7c09660ad7a1a31cf88a9838960888c34de13e07a71ece3b36f119509394f21))))
(br 171
(br 96
(br 122
(br 99
(k 7 10 0x13821edcbcc9d3c0c97985f1baffcab880201ef6e0b4beff2a6e329a4a298095ff270025e627c716e5a2ac525ee255acbf1a7f1754d0535640b57f4bcc62234173b0451a6c96dfcbe4bccdc11cd64f8eb22f8877f298954d11078f33)
(k 7 12 0x192906632220cedc8c198c83b80ac837214fc649401334d7f7d06d8e064ac941fcb18d0354d0535643f88edccc9c305356411ac848872905f29a93113041ee5f0676e4d4987c9181919db8be0f74d0ae4dfdf56c609838e60a6acbd9068f06e8f197f317c0d111188b8722cdc5d8cc792db80c9be3ca60663c6ebe4a9a06efebe0e45f29b1e125dd8e8f53934f))
(br 117
(k 7 12 0x8c79c82806849e8ac0918a1c15c40a6e25e6560fc28720b4e46e9a1bcddc414640110efe11045bc1a3202a986e0b94896ae7d770b66e0692df41b8385b872d05950c50fd6f1083705127bd2d7ccc0f4e24db73f011b88b92dde043102b198305cee2f3b7875317671210dd2d7c47c80fdef5ffe95d81ca98381ac50397d3f6f194d8f4f)
(k 7 11 0x1363c3e05c1a2b90e3958530d02e5ba58a61b0e1aa2e0d953117cdccc43f4917061bb8831039110db7532f30378886c384b5f37c721072270d04b0705331c47203f524a42ec7d4bb5307111d2bb495f218f4f18a1a03f5ec0fd5d8118fe91d21fab7714f210f7)))
(br 86
(br 117
(k 7 10 0x56090fa070504a6cd826ca974120a2a03f2f37d0fc28ac158226b4d370bcc5426c449fa9b1e0a3209a460e368c84eed0044400444663dbc319448c0108bb6541103c7c090e0476e938f0aa480a13456540aad92a9b1e0e3945e62a0bcdb4056f8f19534f)
(br 120
(k 6 9 0x2a51f360a029a6808535b419b592d08f126a6141547828b98d3c1c4b204496e22a0ad61222296002de222313044461b8e0020a2249a909)
(k 8 13 0x15b88325e68f0dd0f8e0a3b402535040222de048528142d4d2b11410ae6dac0ac35054d641f1ecc71f210414d2b1bf05666447b8cc70a7b02801113071ce938b9438afeb94d5b7c781062c61715a9a3c853ca90f6d6264c882265604823c7630e38e564209b8e951311e5fa211706d950d0a72a268f9b2cc621c444abc74a89810c7fadce38e5bca869583de3a5434255ec4446260892b0206402224b6b21090515)))
(br 101
(k 6 10 0x4788f0d991f90850fb36b722330f71c753322149a0a74b36b65a26b23188254952b7365a0917f7d1306891a92d2b93)
(br 117
(k 7 11 0x19864020269a214461c2a320a0a84d59439982a43c28058f4d197d0622ca6cd86424c9e7423470db26020057e540448cd65f7e323502195f91150910f6e318a843888c83fe51ceddde041bf58c2a9211a1c2a32a60de3287e51343fbe87f5f54683f4140cbfc88f03c7222abe26c467fe0887e5f4d044bfde238276f878b198f4f)
(k 8 15 0xc1307a40a60a6df4474d8478212167c6fa0d000f1d982834242b7f04eda0482c6856a682b209a120a0b409025044d3408c84271c0fd0029bd266b21ee012dac75900df189c4ea41bc72b9316e831319a3c0acc618d0a47d25e614c644104988bb0ee36e318817103dc8c6213ca35654be31a9c185e71e429e04c2438ea42412a3f17b71c683101111184898cd6409009310f7013c752da8f12336779358c5611b56475f122220773a23c61ee9509130515)))))
(br 176
(br 96
(br 118
(k 6 9 0x28bc7497341297c844fa1a032fab60fc9793d7e06412b60fc9793c0bc6263a43f23a4f4324a5e2dfa4290fd4f21)
(br 117
(k 8 12 0x1e8ea38965e120c94d5b1d16ccc273247a24a6f197968641ac042429906023a03fc740943926027a5e26df47d6b1646e6cc3af9996819ab9f73466be86810a7efa1bae57531c63e613abaf8c9798178289a06979e83a02120681b1b8b84ca4298684fb7cd7d2f837330cc5d5c6402b890616df40a9fe3a17c89d342702e5e6272dbe95ccc0b6fa1bc6570b6b72716cbe44cbcb5dc2d9780a3209cf40e194f8f)
(k 7 11 0x72b6273040eeb65f2be5a5e0d65e65e3e835db968249f1c140ef365afa2d80b78e15acbcc278f0fa2e1b8d65a003aeea0e4f8e0a6618e26b204c04ac42868c71313afa5309f1c34ac64138871d1e1054c17c8081aa78e565b2601c6e66012425e099be381307248fa0384e562203e386a98c7028980e0902417a78a3524bcc09c7215f10432357a516920ccfc9ac9078f4f)))
(br 101
(k 5 9 0x15218e2fbb97c97aa44c1238e5ed62b10a5e2b026373753265a1f9)
(br 159
(k 8 10 0x182bf3c616e5fc6be08fc65ed602663909795813c71c626212f5993020f19097871ba4bc842dcbf8c4d643dc016a4c4748c4e92f0f7214f122089278ea427023c6be6b1306b476d1ac4c1407eaa58eda139315064889b2933613e9fa1fe04456451c2ce198af83a0892493d7093260208a38a81a74908224f8fa1b6a4924cfa8fc65e1ee2c8270f711e445411f8f34932390847e34d35c02470d2f6b25)
(k 7 10 0x4d96c4c2dcd88e024a5a0475f252dc50853e1f43df040e6020eb5be92968684d82898b466af8132d735f7b494252081ee9e6b1169e15828d7b527928892620417d9b5f482f29d9b5ed495f4346413eb50f72d54df45718a5f56be4a17d65260eb77537d0bdb2be4a5a17c844790c28e9218b09c271799dd4c2bdaa7c77015f254f49))))
(br 181
(br 96
(br 117
(br 155
(k 7 11 0x34330e8f871269b828fa1bdfc29cd5f0c5e32f30c5e36f0f701b0b2a225e1989c331f19a074d38828e2049387c711b828de0d1f43707b87f2a22e208b3714bdfdf5c1d03a124e214cc3a3e38a1c228e8be2fce6a69b82a7d8bb01d4c091ba2b883f9979ba614bc1149e1c3f038dca4cdc53357)
(k 7 13 0xbcc50509c1b99ab8ea069e86e3a5e164e4757116417f15d61ccc167b40ff07c9004395fdc44032ab5752f09f66e3a0a5a0023aa584eb25e0a07e85943ba85f0a0a66178179f1a586e874fb051d5d0f43a134cd337bc1a5e7a395c4e52ca681166a589a57c979ac9782cd80d12c8e0d052f0110d2f1d0109))
(k 8 12 0xe526c790a5d8fa2e960ba7d97985f712dc9f64f2a2e8752f2d05f0a47ba8383f26f8e0a0ccbc2b19db81eca61a022551a6e3d89c00e397c86a0968cd3406f39b00849799782dc3fcb4010927c7083860b4120204a0db85fe2080e2d012f9954d055905ba682f2f309f1c244c141f412261b024371c2f00ff27b7c7052d0721a428e83a71051f00201482e23886c74b41149c9a2614c34374571192f30e20a01514b70109104a62b89d1405012dc72b9302609af78e5ab24ab1ce32f050f7))
(k 6 9 0x8a20c8a6a145481a829a0350616642287a5e9a03506144c4297a6c06a0a281043645ec3657265a1f9))
(k 6 10 0x1ee825a03dc1d1581ee1b265a6e08a3185137525b262d81f9153e58c6a689a080f72f33595d)))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, true), (121, false), (131, false), (161, false), (111, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x40002110000000000000000000000000000000, 0x121286001822008000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x40002100001000000000000000000000000000, 0x101286001030000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, false), (124, false), (108, false), (100, true), (130, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x40002500000010000000000000000000000000, 0x101286001030001000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed2)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3.result
