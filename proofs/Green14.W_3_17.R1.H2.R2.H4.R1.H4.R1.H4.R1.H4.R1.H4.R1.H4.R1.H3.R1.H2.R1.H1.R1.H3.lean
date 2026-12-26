import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude 7 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 79300 leaves before up to five automatic splits.
A leaf consumes one zero bit. A node consumes a one, a nine-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 256 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. The split positions here are encoded directly.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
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
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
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
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => forceBlue17_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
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
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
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
      let p := Nat.land (Nat.shiftRight code 1) 511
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
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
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
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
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
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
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
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega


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
    (hn : ¬ Goal 279 c) (hc : ClosedState 279 (mask true l, mask false l)) : False :=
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

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance (tiles g (low 279)) fuel s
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

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 279 s := by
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
  exact trail_sound hn [3, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h code s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x22040300800000000000000000000000000000, 0x40000000000000000000000000000000401a8000090000000000000000000000000000) :=
  (br 97
(br 155
(br 167
(k 7 12 0x29a74ab60a156c2643344d4b295a7496118f17162d250ad874a8ec3a9a33b7618721c2c6748fe0e91fc7b17d15129adb8372c5ae2e78908a69d114d79cad87ec38ced3826add9d21c33a56122253429a2222ba5a4dfa9a728fe39e1692bacf85d57173dd314d79c931255bd8b28c074a9ac3ad21650cd0b8b0ebeaa274b461696dccf868b0e1c35a47f169072ad23fb7e18721c2a2668fecbb160b4b166fc668fe0673549358d2f)
(k 8 15 0xa6826aba8ca284ad16a034697925544a517ab88a8aca2e61875257b05094a372584790e960547534cd1251624d44e56507f056b02a3a9a7289c8bf0a3a9a3c9a275816967d5f494595390ae9691e451c56cb48f225e469ca0a39872356933419c5ec8f34d4d3d4444c4832e4795a2f565030ed3afa5c55b05d56f2dcd3849a5eafa7a12f19c3f82c2beb4ead99712f1ca334eb1bb1874bd6905f561355215441fccf8312df91edd836ac49aa0d15c51169c15e19a22d8724cb752563))
(br 163
(br 176
(k 8 16 0x312edb0e16f37a5cb466cc1462448e9a234c2544496a08e92a274d119a14d5b4d51e452437676d873661bb5a5a34748f67434c11a29a3c9aa2966884743733c8b16e14d23a3caa223a16912f11d87534cd0d10b55244c8b68978c3a428e8f2ce829a4ca9e29ab691d11d2b2478408699727e8d10ac93a2b20cf336b7a3a9085757f12161d4d1e5e517702dd6f4851d6bcc50a6ada12f5a4baa3a1bb3349795106a8f2bab2a12f19675852d4d5b42d26692f1855d51d61c47452d872eeaea3e2b22fa534534791ab346c08fd53ce90ad0a7959304cf04eaea3a45a429a47ada9e959354079474a30beada9e9a23320bd6ed8708e8f21d228aa21621fa2886a8f2ba8ac851b1e2756f334fb)
(br 183
(k 6 9 0x7592105649d31c2b2508ac8f2909aaba8564872427485a890aba090b4e8e96d0e91b95d4d1a9ea893d3f40a7b72ba94b5449e8228d590e3460cab5ae09423149d56511)
(br 190
(k 7 12 0x19eb484848f84849931d1d1215642e6285b106a8a1156ddad2484cb5d45445d443ab2748ce890aba090b4e8e94f2daa89fa2ee16d5ed3d04756d61c5b57b5440c77057b29e2961217057b68d594bc12f11e7ab0253c2a25486293d1874bc5fd4b5a56d0b9b6e0a568d0d852a1b3ec322294654797641ed817057b5654d)
(br 106
(k 8 12 0x5255f2ba8e8485691f6a78524a89560b52d22299e2922f6312c3ad2a6ada06389d242bdb2a2feaf8bf8575751951f652af6a6ab20b9b2a57d5915163c5241e44bcac9562b24cb2a0b55fd5f2740815a51d2b290b3215d5ec575750bf93627ad18081285951644498eb4831d750a494d5a57f53c3122ac5a4cf2be228c48afa924e8a48448284af12f61c5904bde961c795a54d5b5c317517557c322b9aa2242ae854431d495d54f018e50a42ba82745a81461e8d319c534c7285cd34abdab20acb4a2285647505198e5593a1595ed4d5b5a7)
(k 8 12 0x159444e511123c1593945ecd1444749460fd61c5657332c2ca8ea5e1324842daa8a221a61fa68a3a13a4855908e9115742da88897975475510b99210e95ec670baae66dc3a57b1fd5969cb90979561d22ac699690f43a469861d4d0535876ed690c4a9ad29f6328888b725e5a80b5485650cd474fd0e916a0cd564a14bc1d219e4a90e1a24ea22cc8698a88a89a63ec24269b4a288438b69891736043ed875343a43a4d36442b25d4fb6946503a5595ecae96a25e53429aac9821fa2b2479a61fa11e28d4d33429ea69593a4a169cc7)))))
(br 99
(br 80
(k 8 13 0x29a2a8b7824c43b6ea78ce296254534a304314b19c8754429408767d6b0a691e11eb5abe5bc0fa3b8b590e97ab20de1dc5ac8753cc1060853c872f467017a60ab2af91e698a6810e5192f16f5ad3529aa78a68b5564e9062cd192153d51028d255654b2921463a457c4bdb708f25ec3b1630e047ad68f851ab6ba823d6b25e2b2afaa2d3a9a668b597729e0ee9782de5185e146cd85285d16b3a465c7e89a9495aca31f5790978ba334654558ac97a5193a29e2928e866d8516b1f55948419a5b433cadab2af8b5851ada1a31a6d3ab28f8df85199e56d4f534d5)
(k 7 12 0x19eaf94f15f29215f47d4d1443345351d2b25dc272524a6a3e0a523ccf57cb7853428b7a2e4b7a9e328146449aa0a32f22c8b78fa2de7d82a297abe5bd1d0908978a3145791f6a79a207f2b4ac9d2558438a694f043abe1875354f19da70a5ade14d69d5f23c1d24388f12610e05cab07f07f25449896b59a6081112668448e9012c30ab24799e6082249b04cab24793a021c498563e8e95ac296b78139735590f4e195b57c8f34cb5))
(br 91
(k 8 11 0x28da756c6dccbac636e23e285510534936dc0c591adfa9a29d8758d2f0355a756c1a21a2ad96b58458c61da7355495dc23ab08b90eb1a730e1d64eafa0eb4e4b93945240e923d3d0c391ea6afa15b4f427c56d21524242ad91f5356133415975c6dcbf56c1f4728524351121f82c690a922c69e85a2f60f27e8b1a42a692615e8f9aaaf8748a10d51e40d506daf0b508714e0ac962d399d15c7923c57c1ca2288756416a278468b521c0d5655a72fd633a40b1936af99a354fb4f56f)
(br 83
(k 8 12 0x172548544bd0b7b2e479462de65c484b90912acc1011e558a78a88da4c9fa5c87e8b902641b52c1e5a714c0fe2421093204843f2646b2ad6b11e6282d6a7a420f22e427a2dea5ac653c993f4c134c14d5fc47a964842642f2a78c597969c6705e9020816442057d274a32fc11e368489820f64bc9d2ac2b43157d0a5a4a14b2757d44418b2c65ad514bd1d09d1630ce6dc25ec79a961d7d08ea3eb0a9a3c9a20fd69c5e852d871872b230eb0a5e125564a5ade478535490284a34bc23c51a4a30559274cd)
(br 187
(k 7 10 0xf2304ab05cafe1322725c84d43f2ad6b34c0acafa9c97214f1fcb795672833ecb96b5642de5595f52c14b5e56d17f2d60b5624cb58d491350e90ae9322adbb11452c52d4926abc8b594b25e90a9e6a8b584459515969c0e92e5a95855b1870b59ca9aa9e0cb33a5e57d316196b7a96065a6a62cab0d13523356152487)
(br 195
(k 8 12 0x29e27d6f3a458ca594f04856152423eb0a9ad3858d5f2de0e91cc58c8f5840d39fa4c87e2724f4a5abe5cafe2b61634f56f5acd30272162a6a3e478ab5f414f3a53527ab79ca25e2429e86341ac8f57c9e857d4b29a97ada0e96fc69d6f0a49210fd4f5d30cba7ab5847dcb5fd5f05aa3e97ac61220da698b514d4845fd4b19712697a9e6a80eb5d5350e94f56f0ad9b3196b18b18cb52c2b6b08cb53dbb13918b14917ad592614d5b55b14d53c29a4788eab68f8b188e87e2c6afaded38ad82acb0a921615a4334fd5351f0ce8e94f56f5ac2a2558cd0d613a172728b099a4982d2b0ac62d605eb22b4ac6a883954d52d1f4bc87)
(k 7 11 0xdb89785723ecf8728fe14b4bc67c13a908fd19d5f0670acb922ac7f53c2c4b187f69cb914b19f0ceaf819c430cd1fd4f19f0fe8f8d494b09ab52a784bc671111fd512e467c146a782b2d4b3e29e3fa5e728d32ad8b062d4b4bc0ced385d59f5ac10c23ccf4bd5f01fcb96dc5659f0db99f5d535097b16a5a9ebe83956b15929e658495cb1b932d4b16b0ab6742c6928b19cd674332448b919e2c6adb5e4784d56316b564e94f56f))))))))
(br 106
(br 142
(br 163
(br 167
(k 6 9 0x5649d242534a31694bc5b4ba8acafa25e18e51b86e082c2a89461515a52f16f1bb29ab4ab21516942fe678c3a9ab4a426285bca319e19a06f60ca331cfb)
(k 8 14 0x3c8ae96a156e18ac95d664574b4ac211e31c1e47b9562f661c6886bd211eeae96e3982fe5a8de32c0b53dc8f0fb0aca5e5a8ee5581122648f2d430e979561f63d98e13f5fcc386748f1422ba17a47afec995b0d10f72d429a518f73ed7b2dc2d2bd85ecb52d22c2694b48a2e6823d211464bcfd12f1695ec25e55ae657d9976c1962c2ca8b216e68814d5ed912dcfb17f0525af5fc7e9423068f82f6518f72dcfb575c70bd890ad25a8b09a20bd9ee63829ac8af65b9f60672c49082dc7927e2d2479eeaeb664d83c8930cb2ac29a051b06558f66285893f1fa1832acaf94d1e47d0be9424caba02cb3ab48b79696545246ad6161c17f23dc10f7189485af23eae96a0b0afa644ab090a925a85c8574b552479344af1611591691a2b097a0b79a2b084fc4e9ee4855d654564ae8aeb6a5bc0fb2d4fd15d3456160d77))
(br 123
(k 7 10 0x63ad618e28d6f16b4bc33a3e85a96b23c7da7a2ee1cd15eae8d38e6969655775ac15d1d4b517b2ba4c8d38cd16e2ba57ad60509a64c84d96a0b726cfb58d7f5245745756b2c62ba2ba0b496e4d9f6b18694b495e34d6b5fc97a9a14d62c544ac93214234c2e4458a48fa55ad631a1792841f445b2251aba3120c1936ae81f4ab5ad4904d95d2f2bf8cc99f5ad592d53f)
(br 99
(k 7 10 0x5f86896b4bc33eb784d8be8b527490abe9e85756b0cb95b5ad7717b34a5e42d49d05a8d15842bd6b4855f52428c3356b25e15d34c6dcd3aea38e62c3357b36ea888f8b5926c3abea685e4e08fb2fc03eade508678a2bc9462f22745ad21524099142bcaea159644145790be932628484f38c22f27e942a8a5e0bcab6ba9695354f)
(br 91
(k 7 11 0x1462c65ad2f1510cc96957d9d0b523c09d26cb1abe7da7a1635643345ad211210c3ab658da71d455aee1632fc332bd9635642d2ce8b191e2c67da7a1af18a2c632a3eaf2bf96b4855f52469c978b184bb4e0b484aef868b22db8224792c225ec584dab6c3abea685247907d5ac2b21f4a10b19ab69d9157429a519a213d52417abf8bfaba5ac5fcc68d95e5592d53f)
(k 8 13 0xb913a13d23c53d2f2d460cad99629e16a9e8a78a79722fe4fc534fd26cb134c05596279abe14916a264b127caf0ac9751835bd3505faf23262d6156d3942aca7e16a024962b481243aafe5acb566428c558bf69cb0a92bb8478f315129e9782d2a7a5e658d318b047afeb1815ce1afe4bd4f33c58c16a678d312f2ac2ac5f8e626d5f0af858cab15d970eaac667858d791910bf2855d60d3f0530570a30a35e4a1121314cb15b065b062b97e25e03c85e518545b94bd832ac314e286cb222ea2c2525632a2d585fc910a31f55d33d4f69c4fcaf8f315129e29e29ee28e61a2c8a5e14f136589a611e48406b18c498a49e6af96257829ed5a5e65b0e2ea584584baa6a05760169c142aebaaaca7e15d3cc1965a8ea12153da903069f9635fda7285495dc97)))))
(br 102
(k 8 12 0xa897202dd47534fb0afa9a92ad2046b163e80579e6a3902ca96a28e1acfb5242fc57d250bf15e2b80c65a91e1f65f8524b52bc16a4949333cf708308d22c4f4a496a2de928b7833c2322c534a49367d96eb189283a8f30f32d604496edc8b68631e640b2a5a85b9f6a4aee033eba8285cd5ed4947c16e9f94905bb2aa6b163e82fe7ba9605e8e25ba7e0713a415ebfa3ea383dd6327a1632dd3f11f1d2a3b2a27a02bd1f08362d8d2dd3f5acb518b030a5babe74a7a16958c978bd8c757d4d05bd8b31c19ec59eea5a4a09f94d5fcf70b1a7e51ccf09b0a133c1947b31c13658d5f1d752457d4d0366a6af64da8e5b9f6ac8126338af0672de678659d23ed470fd13e29a62caf0a69421267497e9b815c679061063e8e90a318b20c20c570c59066780ceb483eaa2d192124ca10a10ae13628e5bc831ecfb31d4f)
(br 167
(br 87
(k 8 12 0x4d8559461492b23581faa39465c8f60a331c29a51a8e7985a82c5c31f45344dc5aa9228eac8b22422da3e8b514d5a42daa3ab23c83cc5a9fa121574575cd1635b47d2e414d60cbaa9229a908a6ab24cb8229a19522d210d232a28ea68f224a25c5ac28c6931c3330d822c796b5475642c4ae9511a21934dc1a560ca30c3a9a90a8e45a9217a16b1461e5511f4242a387e9694dc8b2e4c503cc24ca35dcc719318f0238ab1ac49aee51a6ec5857c772421932fcaf98e14b6649a85596f16a2d6c6ab248428432cbf24263860cd5afe4baee04f98f5d46ac63d5b78c306c797764ca34dd79)
(br 92
(k 7 10 0x2f27eaca28e594d0aba1a606763c5952151c1463b8d318515a5fa6e17530ea585585197e9b849849a6e32c146c195633d2f25d5116f27e0bd5e45b4ae86c97a2292125c11490a8eac85bc13e6586c956c38ee2a20fd5458f03e8bd2ac67af20bcafa5746d05faf27e88a0d3afe0d969d2f5e4b0ac64b84bca89612ac58415a265a15e4bf4dd35)
(k 8 12 0x60c61d470b515c2844bcb502d2c3a9a6c84957728e5198a3b8242c19820c51ac499461820c252cc54bc9701e47d14d079274c516f3a4146628c697d3a5771dc19c0dcc514d3a5470a498a08d3144855b53415c99074b065592e658bf828d7f0c54bde70ad19c544ba85e52f050a9a90ac6d381b86c8fb19d4733c5341847d8f23a46ac991b70b6ab29f851ade0c61264c92ebb8278370ce04c92ebc84bad29783a44b92606f1695dc4f13a359469b97e0892ac2b2195b52fc2d45344d0bf5b5790978a32ac12f145511562d5791f41324984e95617d26497314146ba9f604c8ce4d85352124c54407d1dd2f304ab284c7)))
(br 172
(k 8 13 0x4854b5f44584583dc9fb9a0f767d6d27a3ead61210fabc84ba7211f68d470c58b618b16cbc8fa0f716cb59791b56d1bb4f4b515f17b51c2be9c80f272956228678b62343dc08f3dc452ac3dccf1b56d05dc971ee9f828da551cbd3ec2c69f84fda72dc25cd6828c7d15f2d44b8b74fd77019eea96a2c6cfa7e7b83981e63c88f5ecdd8b6485475743dc2845dca6afa4c8e38b79ee0a13dc6393211a2dee38b798e0c591a2857f2de7b85b5b91e6bb8fab585bcf70a1121315470f72ee0e632655a8e1ee51c1c15fd477bc8f0bb94728d3f16918d17767d1f0c72ee29a7bb16b58fa03ab9a468484638fa508bb94d28ebe932ae864c8897f51c4e4654aeb825083c8b5858bae5bcc71ee27e68cb5aeec584fc4fda30f728eaeafe16d2fa4e9954e43dc63ad68f83dc6b57752c16d1e5774fd792d40b726d632962d231d5f2de0d63dc529ad1ad4e577494af)
(k 7 11 0xb0825ec384baeebca6aa583f4bf2ca5d4b684bd955842645e816abb97e3dd9556c2eebc8af83b956c3a969c8908469320fd1e4d10f72d45747d1872d674a7a16d4bc25e3098964447cccafa32a2965857d4844bd6904586b2ac11e5585f9a62bd3704d8c657c3145f9562bcb73f551)))))
(br 103
(br 92
(k 8 14 0x29607dab2cc87dac2a385751d0a5afa242d38c70c13dd590becf84fd1d04b8a734c29c304479ee0c65b9560f312f65ca716e1322dcf722d5907b8b75645f0f306ad790edaf233916978af897a7ed38c70a8a5e4e4f712d8b051c9caca7a8222aea7e16171d474742d43cc88aba13f62d6b0b792f52c9faf23ed5921c4f41821b82d63452f54422c22c374fcb76dc5449e84588e92e67c2b24749711d12cd94fda70a593d13f2ad110a70b12ac45a722de65b2e1824e4214b08b5956979eeb180b757d391a72be97aa24f4196cb8c752c3ec6592f0fb445473ac17918b6dd2f0ac9427991632c065b82314182a5af2be82b43b62d2f0cb2220cfab2ba816d284beaf29aac618216126ab19d6a8a5ed392e2223cc25d2f058d7916325d2f69c2b2888f36dca70099285514bc9331c1e6ac83cc97ab2e0832d1d0cb182ac98a17f444fb51d4f)
(br 99
(k 7 10 0x1512852f1461460a13052f2ac4bc5a82f52f1625180d2ac97a0595d47b9624199a27a049b16a8823cf334d5f08310ea385a428ca11b214266aea05594a3452f54469a9e8e814297a9e2a25d55f06283392f2f57504794e25e1c4265752b55120ceb)
(k 8 14 0x16369ca38a3b863185b82dd2f31479062a5e29c5454734453c7b822cc515f28e7d96e6684186c94e51c2b29299a175312ac8146aca960fa9ea4a7a81f69ea222b252d253ad6f16310e0589f623a5a9ee6686288b06892eaf9d601623588b3ac9758c27a3d409618a979161a22d44e4c51aceb25d5f0179564f50d192e75a5ea580a8af2979d64babecb819a69ac629616a20d634bcf728ebe8a58f703cca752c23a5653f2967bb1616e11d4f49f94b65c7bac604596e9e84953d0a752d973ad6f23c32c18a62da74bc2cab582185732e9794e25ea38a78b728e14a5482ba3ea221472a52f2d45642dc7ba9a2a20b12b2e68b49512558b4bc29e518a69525298a05bb16664a53651d052d2f58c25e53a9e14b068a5ea6ac605a559315c12f2a7afa2d64956f12f0a78a692a97b4e25e0dc5ac97a9e53852d2f3dc52457d4d2dd8b3d4ab)))
(br 94
(br 102
(k 8 11 0x29a1857455107311e2e25a84788913d2e25abb2b0849418e3e925544a108eac25ab7211d5845845f4509faa897227a5345357112507d91aa6ac26c816ace830edd96e7da8e31619d5bd4b4945d4af8b292f62c17297ac635a4bcb88494511f6b2a9e0fb58497a3aa883ed7d057cfb5851d4f429cb192f07da3a23a4088f58453c53c513ae29ed198e1f63d41f67e8a353d37535690c70baa9ebe892ade18e0a753d7d1255bc2de9291ee08a685cd4d14d5aca71612d51f14d05fd2f53427ea6ad6538b50a70c75346085d420c1b31cf353c54465c65c8f08f774d6a962be18e97a9a92b1618e0af9472054d2dc23cc10cdade535253ed59)
(br 108
(k 6 9 0x1ac62a4a5380c14958b4bc970978a25a4c713d26a53c5a4b0939062c516443ec8d445592e42dc28c29c5f8a362cab09eb225a4b90a317e14d145912d263a3a1250d1584810a396e9b83ecbf2e4eb)
(br 105
(k 7 11 0xa6ad23143cd790bb86916b2c4c75642f615121cfd2642c42d29caca6884e56b1111e62fa1625098e0b13cd7b265590594875e431cf31353f54f2e40b921c9b0b925c17227234ab2bb8a684dd4d5a49c823d25196ac91a051c8f4f57d026d4d23d3727c07a438be96f52c296929393dc62d59594f515907e942a882d63f54f15951c2854d69cc702e54f3f45647ea7e0f72ac53cc75358b15915951c9e89f9473f479ade11a5a44f4b55851d)
(k 8 12 0x47c132be96f5e41f425c992e421c338a7830637a9e1524c8aa10d75050ab210ebc93a0bf14447497942a898e16e0fa0a3564b73d428e2fc9796e7583e8fb05dcf716eaca4a578314f511e27428410e75ab223c24a7a956b78146509325c996728b08b92f21d69c8a685851d2e49c84f4b914d4e45164411ea68a6af24e454417925d634e4b95f45a85796501622c8c5494af53c5f49b8b903d8b12bcab3d412f65432aa8ade40864caf4dc0fd25d7d2e4eb5a4d1))))
(br 121
(k 8 13 0x274872d42d4c70a386e16a4e813aac9355f4b905aafa63a9e063a9a58840831c712c55901d2c3aca9a82749905893a7484c8b1315592e45d4a885e5772a29f85f816953c4929c16b1255f2de2d6a798eac98a8e8172a5851cb948429c4f44e98209d21cb509d27a5cab24c84f45396a2e51d3d4d30b52ba0534c529cab0a131c17922c638bc94e9a972a785c8b2851cb527aac85ba9a559ea05398a0e62de3c93f2dcab12f0baab29f93d2e4242c38a693d5d46998e8e9b20c7534534a49620fd4fccb84384695e5b9161a665c0b12bcc551c234049a5e5098e528438c74746102e463ab2588faa7823c6394a0870a4ada564b723c23c4189331cb114916f4fc11e47d4927e5b8c7474b505656f2c2438a696e0a129429ab48c58b514d285592c4c7494cd)
(br 136
(k 8 13 0x658a698e0c516d5246a4a4863ad2a69a21caac95e1a64f418e74ab25c8534c51a909eac25c80c75f55f4f5990b096aa49a28e89e8b509d27a535810fb23c16a29aa79d26585249d021daf2bc7d0a718ec581ecc73ec18eaf91e689d603ecfd3446c9592e42e46385359125e0c70a48ea21cb523c2c6b79f69e9a28e8b7813a3d9f6a38b7874a8e658b08b9364eb2dc52c1b274a7a1a6a885bca39ca04696a698d92e5590cb04a87d5945b434828d4d1f4b134459424a56b5a5b4234146c5acaa694a2e54f0c50a6b1629abc8a698a6c805b84e5c5a76453f1910c8adeb0a8e3061b2c8a9a2be2fc16a1acb113f28d835242d4292438b196e6747d0585496742dca3b5e4782c65b9475bcfb4f4d1474ab)
(k 8 13 0x18b0a695e6283c88d47c1a4b894d0585496551f0a904395246851d610875ac2928f854949585951e48f29c5242c23198a05a58732ab0a8e2c29e82bec3ac2a491e5a82deaf847d6b2bea48408bb8ea346af88751d610a398e2425a45a5495854d3eccd01cd1f2de0a70a347d4d62cab0aca7e5c84c82ea4c9423398e6c88f8c89473f415b57d210334876442bcce83c98a90a8e28e28ed78b79473ed3d5842c2a3858c8f4f41720972e43d5f447c585631a52c6c58ca2c2146558b91e5514bc2c697818b62551194c707da42146302908f264561534d1)))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x22040300000000000000000000000000000000, 0x40000000000000000000000000000000401a8000880000000000000000000000000000) :=
  (br 123
(br 112
(br 91
(br 174
(k 7 10 0xb491ea6ace051a9ab3820c6285a91eb0a8ed78b093b1690c73254d09dace2ceb0a8e13521c9daae678bb86a83663cac28ea8e18b0b52bcd54f45ecb48be86aad23c8c95357f16115955c0d55641691e561475ef51c16a11e628c93cc32468853ad62d22748f55d3b1892c23a258cd54f56f050b1a142324a30d52c2ab83251d0d50d5735592d53f)
(br 163
(k 7 8 0x1614f4a695104d98a3563d53d17f0af23c0be1ea4da5ecaab25a8335612760f958497ada0c4b02b0a7a2c225e11ec098e2d26aa9a6882d56f0b7966b485bcbfafa18a5c56d56423a1aa5eb222fa17acaac212f3456d54509)
(br 196
(k 6 9 0x9c818ae18e69915b53f2724e811e3156f27e4bd514740b55ad5917b16f5a551023cb55bd5b4f42aebe8c906930e3249904e9a6324a7033d6725e418c93454d)
(br 64
(br 218
(k 7 10 0x4e55702d66aade9d829cb506296ac6a7e4e40e96e47aad69eab230e5f42ae8e8575e44745645bd7d77c3f09ead22debe8e60b35ac4ecd164427eee89f8abade4bdbf29d5117d30e09dace55c8b18b29d7911d1aab58978d53454d)
(k 8 13 0x27217d4e55706cd575e462c316bcb82b4a9a09794eca83e8bfb9a8483328fafe29ac593d0af6456b13f29abcab211d5e42aebe88e86aa9abcbbe19561cbe8675675e41672d2ceb1632a675797e433a848be9a212f2f44bd1d13f5357977c7318b2fa0996fd6f29c4743442856b3542d62d2b3b165f54d645511390bea72ab89c858d8b032ec5b1a9f93d5bd2f04189b4245a9aaac84fc26408f6c51d5ad6f3cc9c84757955c6444f4a501cd6b62dc34bd5105a51d25ec597d1aaa6b960b0a7a2f29cab617a0bd4e5950d2ad62f6caa7aac84e4b0b4a1a62cc4db2a16f674565df0fc11d5844e5cd65418b5bd2f6749e8e627a25eb088e89ea5e5856f29d510acb4a32425ec585fcd358569535f7))
(k 8 12 0x4f49c8316978d55ac4ed0956416f4bd69020d2f5bcc754418e4c8a7534366398be96f21c2f2b7a76ab84e4354be87a14e32ab22fa0d55fd6953431c6a8b90a914a0ba18a3e93212a18e4c87abe86693d29ab48c382a47d14d475791513446520c5340cd645510d55357b0b59594f4a6ad20d5474a685848f1aa66aae3c80994bcc7544a699206aa720c51aa3c8c94d55713f1392f20f2b59f203c98a849aaac85f4b918e2f65a4f91091a26a8b082e2bca76aba3aa8862c9d18e0c95e51d0d13554d0fdb5)))))
(br 121
(br 99
(k 7 11 0x2ba9e94d0ac9692ba6aa8e2962ee1770aeb66c4a96535bf59c11e2bab3b7e6bd472bc5e42eeaca8e0ceb1633647595064bde62ca3544aba6a15b1a5564d196a18923d5d0574a11a56b4f56f15111d5e416d4d55728e08f5bca3aa2848419af14723cb50b7852aae398af29d2f)
(br 105
(k 7 10 0x16208f26423d09064b6a11e47d8929c172478b6bd82f48f23e17f13b5bc8b16c17a848a694e24ad22a202653d2e48f5ac2c42d247972ae847a1236811d5849b2f4588a38b59614fcab1fc05e48f5bd3b0bfaf29faba02b91eb794b06a8f923d4702b8be2ac5fc9b0f90993548f4fd5914b4d42ba478b4823d6f15d62d8923452d1d0c585cb125644756923cd54f4b5)
(k 8 13 0x14d23c31261d7b11629a51b1625e1563f85a85aaba16a4691e4d98a04bd592d4ab172648a684391604690e558ac93d23cb50979471614fd5908f2c2a8a126682e42e58b0c4a8e4d413251aa2b799229a42428eb096a6683c85854d09caa22c2a6ad608f28c1c4a6ad2ae91611e1772feb08fe1024885749d17223ca329c0388da0e248ade5848f1390fe272488a327452c58423d5151cab424312ae86556f2baa38ac82fabfb5aaea965a98a0a10ac91d1e4c522c11a62a1204598aae84e4c6969315091b40bd5e42744689a84513a41a126292201e450aa2bc8992e40795742dea894d5e48b0a3aba4e463d51424c528c147694bcab227ab48285770dface9e9475742842e48f52cb5354af)))
(br 106
(br 103
(k 8 12 0x54413b34aac8e22bab1ace3162bab39061762c41a52c6c5ab25a8fa1562ec0da5d823d7b34c990a5af255c8b0498b691eae8b685b2c65e5590592ba9e96a5c8424af15608d4ec5884249c81f8535a46d03f244af22c62c9d814a3c9165782346d23c28e8495d16762c424af15d4ec8328cc504196356416a3e91d5e417366457aa231658cbcab2b5858d592ae1725a462cb1ab2b5aba50816a518fa042551244af04ecc528c25e488534911325195e3c8b496a358518b116a478ab92f14725e9e85f5574e42945d862c4b051ad29d9620e7946b392f2bd4d20cd1)
(br 99
(k 7 10 0xa6b52295470f613929ab39470d98be1cd571bc1063d88f08315716b62c8f1bd6f15111e11eb7868a9a15b4242ee419a29c837eb38de5dd6b2bc344285b308126c238578529363b851862c8f17629a544d120c6f0cf8af1dc4d956978558aba6a52c156398991a22fa132274dd425390d15351f)
(k 8 12 0x23e5c82996a05aa3e19c9b2d63781bc5097a08b5a42ac6d2e42ac63c58cb08ae49815c31afe5084d40b236ab22b8c495d28eb093611f199275593a4b523c05717c1fb7e16a1d23153b0bf84f15c9b69c4245aa3e0ab1514242e4b558c1592d45726d2f017d6b0d155d3916b5340a33745dcd117c2e65195726d3f0b1a9a2f2ac8bb8262b25459905cc5f20c37a408a689e8a2b98545631ac9b6cd2f1bc3444c82d5590932e468b3e1622ac63c575bf1bf1ec574ab08c0ca2345a93218f59cab0dd6307b03db4e55c3f0a689cb4eb385e5b355c571bf0b39996fc5707b1670fc3eeb196715da74fc1a2a68265b355c734931560993145a49e9a23db1e9d8132bf8588992d44242d484b82468ae08b1f211dcd13f66412f5456308d55db31bc9b23c11e4086291a2ba08d4e58d023cb9159276629160b11e4d15a46d0b58a8a126282d23ca9a16964551344912bcbb)))
(br 116
(k 8 11 0xb504da1216ab185a84da121222d5634bc0ab564b509d1371ec55a123f84c84e88d42407b275592d48f3140fec58479592d408d6353f07f08d23d51424cd04dd2f10913d2d48f3340de1dc7d055ab25a84fd592a2849ba10958c9d91f05aac69782d49d8f629a58cab23c29a63c9fa763798a5d82c45d862d8d2d245ad604691ebd82e48f2f208d23d6b1b42e47f264139234b31628481641816248f2353d0530c589d3e42de5f44ea7a4691eac96a6988f855a5e2a229ac097709aafa192a6af226a4f4a6ad64c89e82d65cd2f4f425ecaa8eac96a26a17d55c25e4eab29c83d91f0a10770a9654dd4bd51424c7)
(br 151
(br 99
(k 7 11 0x2a226a28eac96a29a6881dc7b0772aca707709caae0a14e5591472ae0eeb5aa2848544dd0c9a9a544833445394621214e14429a64c6698ab48e20a719451d696a42b251d092844f44f4a5947564b523c1baac94d0599b5375a909a959374490352624b33756105aa7aac8ea13d564a109eb4a2840b32957923a6485bcd11a95acdd54499)
(k 8 13 0x1020e6b093709ba12324544d115c26a4dc5c99216f2042c29e9726890e0b558c4d8a70a89ba688146a89593748e94d3249904c8f22124684696a08d024ab25aade3d8564b52ac4244888d1612d467428e3c8b55856f3340a41614f56f1e45a9a24782f6b1aa22b215758d51151664b90312bdac6a88648655511714d56355d3711d06757b545630b505a86e6682645a4ab19455cd29691e45a98a18a2a2519bada82d4c50a89466eb120dd4fca680dee39365dca3132b9ac25d817622d6d2e42d405788e50a122d46b0b795e2122d5631dcab1512b2316b08316a8ad620cab28c2a26e8aca7a0791baa8ac20dd07e2b27ab160ee11d6315e5582d53d2e49905fc43ac2d9827aacadecf8a882d5a72e46356f0cd0b56256158c0df966a8ade040ade598a596a2de418a596b2ac4b16b21c2de5985eda737e5acab58d8b23ccf))
(k 8 13 0x1370ae0578f62c4793446483448f27e5d813b2c57d23c13b08b2bd67314ab33c28e39eb395e2ae0aeb12cf85f15eb399e63815e4e82bd0915cc501e47b2bcd10628d14fcbb0dface5dcc70348b12ae6399e18a1a6538b6869afa848469bf2c42c41a68491ad682ecc514e1a6689f213a0398a731557156157344558d31457d0a703690668ad204a98a8491ac491e09147c5384891e1ba6883787c91e04eafa3c9a25d8b087f34c17907a2b8dd624172b591a0c491eb59626780c49badface1babb95e0229bac48b118955ccf07b1621c13758947cc726539))))))
(br 106
(br 132
(br 105
(k 8 14 0x5bd252d609f5742fee1a72ad95905dd7f56c19ebfac6a485753b02ad9758d4902d6c4a76ae85d5475642feb186eaeaa4b3e368136a5a6a17f6d4c493b28eac89b86e90a1023caa209b5fc4dcdd52409f11ec49512b29d85fd5951c2b45fc5fc796e42d6da847cab15a3eb4a2d66ea922d823e3b95617e65c6444d06f1e49b04ec2d95a2f83cd7f26c9f13b1596d42b42b22daa8b6a3cb720678f2568a8972c88264ab09d8b626c2ba3e9565cafa478dabd81515bd6b05748f315254ec2fe3c82f49b27647a8e2fea482fcbf9361562f45f8a48893a46293e1b85fd4b14756415a4082b4812f55117f5244905bcf30c4a4a0e92c5595fd4b0790f36b447a8e2fea4823d250c931e79823d6f5ad3b1b56909f13605f27c4d8376b4525972d615a26c8f31c04db129293552c2fcb784da9611ea3ab215a2b22fe4097e09f3744d4ad1f427c1955fc812b45f0f30f35fc9b524b5)
(br 91
(br 157
(k 7 10 0x15d59c2bab39df33c59ca385e423d7d20c544628689065f8be91d18a4faaed78204c4ab22f65a432248aa25656b0102d29795ed594946443889d0fb18a648575592a2bcaaeb78c888d16531a16b5442355970c9103a56560cbb8aeace5aca31592d45442f2418c556411a478a897ed385958511d5e5c355d3f)
(k 8 14 0xad34425cbd08f18317a3985e91a408046b16e192219e63ade32233d574d413a695672c60bd47cb1877c46b4a6456754433c5eaae9c8288ae91a05eb2a625a502f5956953909b31aac83222358b70d512442d6312b0959068b22116eaabac58aeaee51819e2f4bf136ac96a05859b47cb38544812ba31b2a33c2d4bd55d3f026da75fc07515d18c9b5fdd70bf96a4282b42d48f15d3ed7f08d16a8fad60790b1b1a469223065acbb94605f136bf8ad1025aa7e17747c2ee31b2a33d575242f42c23c93f0b4b6647aba0bd3145b4558bd26d5907302f5912c2d2936051ac2d78c50bd2de4782f57559caf5446541d2ca9a71d4558cf52547))
(br 95
(br 154
(k 6 9 0x13b7047d8ce28c5d5371930c75d4574ac94b09118e18e41aa279ade2b206358d49296bf85887304e97a4d8ac856b220c55f60529422c39e11c5f17b4eca313b1cc2749b70d57)
(k 8 12 0x52c3162ae62d674ed591575244fc9c831648b42565495b42ba9d8bf85e5574ed5903cd7f564b2a922ae52c2c6bf95752427c3cd5905923ec1a7eb682ba9fa4a2d25fc55d3b04c91630a69c5e49f64c9da7eac82c69f97f56447d5b1632f2aba72c49361573241223384faae6e85bc3f0ad7141b30fd932aeefad213b3345bd692ae2ce2ae9d94631811ea5ade36228d3f26e05f59577c65473322d996555c9b04dd935a41892acd38e796764c671e6488b3857b1e3243a53728c525572355114b27202753b6b46d564146d68d154423422cbf88f0ab3cc6d18e2b6524545371674eca32bc2feb48c70be9892755707906894a2143caf22720de9f93a276649463981b48f13f3cc0c615c37a7e4dca304e8ae13a296be84cb123789f55c9b041aa2524132a4afe0a507e4188b09902e4daae13e2924c84599e2f48f02f53f1672ae9d85e06f4fc9c93a17a4ed3728c136228564831c40f2ac939274f3244c5))
(br 103
(k 7 11 0xa484e4b95b4156b18b395e15a097bbe488575892b4dd1c42ec578ae862d3b0b3922b1b2a56857848b4a2762d8abac65c91aa885456f07916323424c7155d3500f251aae9c859d5951c55d491a515d544a484188f52c2ac4fca30dd8b0970972ad630ab0369062ce65c59cabb664592225c59c2cebc8ab97b16c831572ce479469d8245eb036a5e5582448b07931e5e4a31ac51c2a2159245a51c411d795bc122798a359c832bcc5)
(k 8 14 0xb54d459c5448d2e41642dee18fa2de4bc5454723c9b08e88d1e42fa4ed5927263463c564c95a46d07908b3240da3c91e1471e49b0b9a8e28eb39065182a2c489d70c4d822c7709d26c790b3b160631c44eade4192262847c56a922924ed7b0a48b99834fc630574994fc9db1217f5257b26c08d18cc482c8374469225eab29c84955d2b29d8ac8b092227651a7e13f564bb84db062d69da9262831abf93b56c2c6bf93b56405dd5b2c6c6932bfa929a89784d93e23e1b558d2f16c02a86e26e24ac697ad213b2f65a5df08e83d95e31858d2f26d910578f615e9791a488a3544bb18b0af28ec495907d0418bd1e6ab864aa256a6a0ee2ac055ad6a4a3e27cfb0bb0be8ca4785d95612f0af51c8f3cc8331423e2bc7b13e0a49a7164b51d41f64f871047a8ed283ec9f4dc9909f1373745a97a25e294ab26cc7)))))
(br 142
(br 125
(k 7 12 0x55c18ab5a92136a6a3e2ae16f27c0735ad4947cc511f1475bc9b31c64c4795716318c2b229448aae9a84598a678a68aba92157524a693b6242aea48bf8e1aaea698a051a9ab396f13b192abaa217f58c26c2fe4db862ec52aae9a97e02fd4d59cb78bf9672de2fb160bd51c1d455a92bb81ed4d0b78f65e82ce4199e47c5f8418be16f2ac3718d6305ecb4a9abf96f0aea9aab85340ea2f5b323d7f0bd5bd4726c0575796bd572fc6796f4ecb7)
(br 90
(k 8 13 0x5bc179564a133c5d8798c49792445297e15d19e5085797e3181f4830cf17c1023c88923c52415e3d91e1460bd204ac8f62f8ab90650822c9114a5f96e1262b42d2a49420b592627d490525791e4ad0bd08108b0e54917f1e63c9423e85f8b58ee18952c2f89eac64ec8f2e4d30a4b3a292bc8b48b70b4a92c382243ca92b691e32a8f82e6cca3e11f5249a8d6e28564b99420b751c8f0bf1ac5b42dd61189525873043122659d1495e403c872dc8b1524ac8fa29250828d4947d770c4a7a1698244196d159275e71596942d2675491894f52102fec491e69b0e26a524312a48d65cd791641795bd3b27e62452ca3ac211f11e5b93f1353665daae09fada5f85e96e04c8ae27c8f34d7f5749b)
(br 76
(k 8 12 0x2ce90aa208f11c20c04b20c8f1ccc50a511e4d98e29a26ab08aba9215e2aee28c1544bb1630770fc3783cc9b27c276ad96305cafab091e6982845d8c605088e63a6a11e11e6398a09f1dc2e43991e69ad60c2ab218569d492841a65c9922b218ac484d8b189d314690a3ab250afaae8c4834aaca7e192a685fc9117b1e42ae4593b6946484d942a498a15b2fe27eb5a92192a69a613b0a326c2cee195e0af2fc34cb913b3143f77c2d655d3b714366638e61925f55d54452458c978b198b5bd514d579)
(k 8 12 0x8eaba7e167534ed95e16959c2eca68bfa92abb661514fd8b0146c995ea894d05e8c7a42a8aae9d823cb78645514fd3b02e59123c5bb160c53cc2423c96e578485510dd3221ba9a82ac7709f5dcc52ec2b41e6508aa314c702f9020f25a40f239977524ad2dc27e3b85089f969292568be1822e41e4b49492b48f34c7d5ac62c55d3b0bf89d2fc17f5a46d242698e627e2ec23cb70abb4e2fe55c9f03c98a5b97e4d83c86d14d16f5e4a3064b122dea8a425785a4b70a49572ea5b9421060c71a43c91e628535ab07912c1e4a314d5a4bf0a117d14d5a4c52bc6542ec770a114d1e4a32d24d8de027ea697f5649b09f96e05b5ec909a65cb2218a17b314565512e57d0479a61765b411ec59a6568b797f26c2ecb58d486788f6ccb68f262ad2292352bf9570d34fc5a4ac9495aca11f55d))))
(br 157
(br 87
(k 7 12 0x14705a4d13140f26bcd12dd67068ace9c82eeb389b5b42b2c989c95931a15964d691b4534ac9222ce1f25f946628272d7ace2ba047b164dab2b796e9281421164796eb782b2628b74e4aeaceb5811617a4d91ec38b68c55dc4e42b292892a721465a55d315670a391e1695740f29284192562559314326ac8ac95d4956d05aaf25745ad594d40be1422d63c91e458bc9b114619567521265515bcf3)
(br 95
(br 72
(k 7 11 0xcad287905e98a26d7d04daae18a26afb90231a4d4ad0678da0a691ebe87a16e26c516248b0b709f9367982355926aab96a2a22cea6831418ac4ada9c815cc55343155155cd115115162459d3905bacea683144704598a308be94d16d5649ab9aab9f639a2b2bd8ac83edcd5b41d22de47b9ac49361d208b5bc832dc5a45a54d0b6ade59d5931525)
(k 8 14 0x24a2babb96f05bb8624a5d828c57345570b79573ec5a810a3591a106ae9772642ee318518ae0f25b9a20d15ec2ba5257711c11a4c855cb71495dc477342ba17a46932b285e5576cc556540d105570dbf55c2ba929575bc2ee518b509cb12aba7eb685e42ba5a9e61f63cd8903042d734b286288f0b56b5994956f0fb0bd9656fd8509298ab684c82645713e3684c982bcaaeac84fd5d16a3a427eae8b515127a74b1227e9c89c9690595e339ac4aba1cd5bd5949426c1795ed5d3f2418ae9320fb5b40dab69362ddcd55cb9068d575643cd491572da544fb14d0c88f35bd59494cd0ad04d9024d54d0c4ab226aab96a15155c1466543705198adfa9a6882de478b49d24d85a54d1675657b2da0bb1b4564368d128cc549416eb38c49255bc18d28d675341b44c8234a3315573eca5))
(br 103
(k 8 11 0xfb13216e2ae9a9420832725b9a20478b64182424c91e4b81675adcf2f63585a4d120ca331411e3c9491512920c5ad649471564a133431a6295928e11a11a62aae16d23c23d6b05198a18aacace51c2dc468468da11a4c82dafc88d22cc555dc316b09c9693143155959d8b09aaae0c259551062c6116b734a109296b734c55656f2441215749916a0ac9f6e698b5b43ed511571251a222cb108b1064296e1260f359c2ba368fa17d264a11dc15973c5910a09922c2de1f4575672645b3cc8f34c24a08b23dcd5641250b65e5591b56d1510f32aeacafa08f34d5d314b9)
(k 8 12 0x1ecb387e2c656c13662aae59c5702d23d98a4884c8c52e58f15d2b635e17c4daee0d793615dcd09b2640991acd991a324c555c9f05e557544628b69632ee0dfb265dc5755c9b04d96b28d9902f23e98a26c7704898a26c8f69d3f0aca4a16b524b513f1211870992b22cb7216a42824cb512122c28419f574572645b3cc8f2e413f14c4fcf327c51c51cab14d18751c9f85c8b28efb325aade2b851d87015dcd2d56f27c8f26cd31770bc82e5cd5f48355c05e26cc5092864c8b55d9720c09b294e90ac9d2e385189b09b1462bb6e03ed594949b62c15d5dc66c5659726d2520c5f1790912e4564e90d7845b26ab92520c24a5ad5962c1726083c9226291eb78495970cdb1ab389f1db2d62e45dc344852445f041aae2d431aca86108b2e49123c24a2d5971af32e2785f0494912e42d48d23c9b4fcb7))))
(br 102
(k 8 12 0x5faf619527cd32d47da920bda926988faa206b047ad669a925a82ac6b0a497e4d8a496e2d65a4abaa27d855d5113732a1a65842dc69b16a6ad292ac615162c4f4544a102ac8f34c5b9d23e85f82fda532a4d8b709faee26c525950b75acd32d40a12058b0699cd3a40d6d6b16a5817b665e71c45ec9d05e936b1a7a16159c62c9b0bfb223aab49d2a6a4a14d2fc069c6b58d4929a5f9361571b55ed4d0136abb6abda9209b5ed472dc5a46386394217e28e5b936a89f6ac8c5862d511492b40cf1ad492847d052caf3166544fd6b5641c41ad9515a2842feb28558235a53cda30a1089234bbb2a4da925a8508630cf0a6ab22aea497e4685649e94d06b524bf26c136a39492dcfb06e4b2aa25c8ca872a9ab481c44ea7a52c59c55c9b535594956d)
(br 172
(k 8 14 0x6798a2f251cd3052d8b2c667858cfb28e5b816a47a9651cd32a23e82c69c9f62c60bfad2b1a969291a1f6296928ab98b2d42d8c90cf0469f62d433ca5a4ad287d9920d33fa9faf23685acab19e16a1b47c8e50679f6494b58b61a627e5b88ad2867d3f5e47d5b42f6bf9570678f233e4848f51c0d3754b50c51a6cf9574fd5d08d12e139544bf1252724fca396e2f65a4909a65e867d6b0cfade92879aba2a225e59d7b58d3d0b69355bc4d54b0b765459cb785353514d5449914b2d57909a8b3aa23e85bcb3aa25c8146cf86b13d2053516f544a10b3b1a524a696d26a2cea88b789cafe4598ab584d56f05bc636b447b1233eba82d25f4c559d4d0c5ade33e8f9675ac534a381ba4c8b526c28cc56245a428c7d0b72d56d0b54d57f5743165e57f2de3125b82ce5f8a12345dcb7936b68b48c70b697e19f5f5672fe9c8382b4afe1895a567534c516b051b9e19e798c759c5b4a593d5bd51494af)
(k 6 9 0x1575853f0479a62fab4a9692869c318b756c2fa92a9619e2da5d8624912dd574e45ac52d7d4f41252dc132585b52ed2f092a5eb485f52f48433c5f4bb55d51))))))
(br 110
(k 8 12 0x31284a6e26e5f88498e0bf4dc6383ec5995631d6b30421228c668849560a3046b6ab8a129b9660a747438226462c54946a8a1263a5e0639f6a89d20f53240c75c431d1d545090d31614dc4244fc2b28eaa2b59561612d68e90931cc11090a72ac9b81022ad6b5640e610e408ab545092cc2a226c2ec15ea8ad653a3a195146a8a1263a5e0d34244253707aad60a3565092ac15128d0931d392f4276b788e98e2121595ad67010e4caae8498e9c88496111d1390995450931c264132ac96a0372c62bd5108318b18a428cb932aca1255a5e6782c4648c5274574b595606d34c4885744897e18a324af2753b0ac9162d4cd04caa217ec4831469ad6ac82fcc394e2de2de57ad60a8ade698bf205610a593f2d416f4f55913f5444fd495acab474f3)
(br 114
(k 7 12 0x929564ecaf055ab25c85649d9166685bc4e42ce47848b4a92afa0f925e5b972ac827e4d96e0b726c4897e9d85a54d027247ad6574b7564f505b8fa15729a5b9f607b11a5445bab29299a5e89289d9162765182c52505bab227a0d611ac4a9abe9ea4782dc5198a159494cd05352523425eb18af2dc13262d4d314f514d0a6ace27e5bc775ac18a18ab7ab216762d4d4953b2accf)
(br 116
(k 7 11 0x234b523d6f09e8b1564b94ec5f42de9a95a0a8ade9a91a8483149e9321492c42ae5f47d151087166ab95a9aa126384685452515115118aaca1205657b5bd25151424bf0da85a5592052516a2b28496e5299a13d5bc5f456416f495592353d2e416ec593b02ad3b23c4f83cc5f2dc7d08f9612ac9b8bd9a511f16eb5995564b5334f905697227618e1a6ac96a063a925b88f8c7544fb334c9)
(br 105
(k 8 14 0x4f49f94d0c117209e96a9293905bcb39729291aac91d0c104697d59cab534cf13d02d93e2ac26d375341095658b26e9c8ac8b90a68cfab2df85658b1591b5ad2342bab78a6a6e4f852d6f08f4dd65494bd14d3242742f2628ac93a0bc93e6285952513e5e91eb7816f3e48f17ead81921b4a75bcb492154459462c4957d2f464aba16d3e43242647d31427e648b105a97e4fcf92745d42856b1162ee2fab28b12645fc4ed6f494bd564b905c8be0f916c8f16922c52432a5ad61564b5013eb7ab25e8b1494cd04dac20a688b23d8b16156c05a4bd23d5d62d4b5fc52d7716b05e45fd99564b52e53f02f58b31c2f25a8bc853ad2a88368c59792d55d4ec33e674a8853ab2b5a7a0bbab25aa7e16aa5ade8e80dda3a47b16a584f8a597ebb8ae9591652a2a593959c0c962cc704589b2f429cc91512e41514d4ac98a2f215b6745956b16cbd23d3b1352f608f62cbbad2a5ade08f5bca482c4c556547424f3)
(k 0 0 0x0)))))))
(br 143
(br 156
(br 106
(k 8 12 0xab2be7e84b85b9462960b757d2f55ce505457b1b205e92ebeaae728e905f8ee09b1b255ce514d3a4970a69d25b986b185acf30b71b27d85acf32bc157534fb1ba1631ba3a86e8452c655863957534e930d590acaee1fa34415c7996ab38b58ac84bc8d58d5733c3445a8ab8a69d22ae2d450a5e6196e1d2544a5830d2f162b68654c3061aa216257ad6ac98e7086382fc5baf60972344d8172b5aa25b94606447762411a97b2ab681365f8b728c195644b70bf234975f5573940af951654ad6b4524568525a50b646b1a2ee55c55cbf18e6e8b195f0af92ea58afaae069395515f4e91671df0578578ee5991a0b30ee5aaae6785a82056d1e4b70264dd5645886e89d3a4c738509)
(br 176
(k 8 12 0xc33640568871569aac61955f55930ce904d55f18d2fa4c986023c8d3155906198a9a99e1a21570d1894cf1ac564850212ab92e594d11cc344538e18fd07eafa6892e5c8c72f40af1f4d13e4eb04241fb6a20415775cfd30c1fa6198e748b49a12fab38655a537226a0cdc02538cd8f618d2d5b3655574bc2c6425a10c715708f0c38ae7e94e31cc35f54b0c711a3e46352f0ab9f217355d2f29c0fa274b715f31c58d5730c0c32d58d0cc96ab682f4c35f5090c29bd6945ed6d04fdcd2d44fda56356b564e1)
(br 99
(k 8 13 0x1fa619ba02c54d2546eab2748b983a55155c2a2424e91baaf816a97883314cf084afa08333d8b2f4eb04bd812b2a88635594242ceacb6a15930d7d06184c8cea88d30dd4241baa886eab2da8ac9955f47314d16756434c375510caaa20bd61459d8d5650969c53429551084ab2534375511cc2d24d8d31ba1fb16fc8688c59a619e6550914d1597042fab697210623ccf0e90284815452f6545906590e2d24d8679ba34c3f0a8a5e2b216ae0874b2a3082d4af1a65c84bd9f30e34d691cddf0a8a1216754436a97aae56d810b98b9b46618375b50679baccad60bd1ba5f58542559169069ad207d30ca153430c0b173caf0dd6656b16b4255962dc514d14d2c419e4c861962ac85f4c4ada5654b14b34e29a31619e84ab2b384d8c355d2f29ce1)
(br 92
(k 8 11 0x179654e10eb1624d41863f8b505aab23e82d4af15929c8d3856d0ad951384fd0708618cf5954b01d65eb4ab293505ad2f654e1544654b5830cbd6b434c23ce15b55962c1950a594e30c1b4cf6b56d38406c94eca97a1a60c311a19929cb573430cb5b4a70adaac8544e10bd5653569c1c2b5884abe30eb180c5424bd39433c29cbd3ac21c5b4a73854b017a5f84c8bd25cc3394179264af98633c33c538424452c64b97a75859ccf3855707098617aca8fb5657d)
(k 8 13 0x1e66e8ac8375593a4c32120469baac9ea16d52c19ebd8979faa886985b0af1fc19e6e859c8f0c52dd6d2d5593842dc5f829c59cb7384d30ac9ba15133e3f8a33941fa5382da5aab25b9c261814e6e8e930c848b28f90618cf3641a723d4b34d4d061a9a19e6e82dd0934d593d414e6182c44c94e2b259cb734c5ac23ca716e679c255b1605184b8db92f2dd57394c314b2ee2feb3855d590fd18632d4b29c60cb3855d95564b738418674829ca595930cdd14b2ee0cb5a567065a96538655592dc5ac658b733ce12ac0a5062aae58817f234efb3eabac6729860b197a0a32f54b0468cf2c42fc359bd2f55739509018633c9752d9700aedfb3e2125e49733d670d1072b6658cc302a59111a728235bd109624c533d573ac29c52c5bb2e29634e58ca761c6fc61d89067b7eac833c6b33e19633d8952d670c298614416b30c30a6186e62b7a19e2358955ce123d7d)))))
(br 164
(br 106
(k 8 13 0xbf0c32dccd017555d4d0ababeaeab26182fc8d2ba8484d863abe669f619e04ca126298e6e8a581e57515f52d6d04699e14d55cbf05dd572fcc30a32bd4f07916d2345d565056aea2fd954242be11a67aae10933d470a39f630c1e5092dccd3945d4ae82fee1abaa382fc670ee0c1946a395ea781dc5749760c15d2647712e0cf305575651d067a9e0b695ea396a669e60a692e658ab97e31a15727c639ba5340d311ac694d25c31aaf8aba9a5bac60dd5d42dd63564c3069aee17b55cbf18e1862d4b187d8b55dcb73341bac282ee5fac6c686e97506399a0b1abe4696ec6ab23962c24685a99a18e6eaca0b758c4e85a8b1b5a2f258d8d2b42d42fc8d19d1e4cd0abb862ae5f8c737595424e9)
(k 7 10 0xc93ad4d0b73a409730ce90ac99a0bdad66e8669b28e9e61ba1862fc5b9d20d34746696b0a753cf362cab06198237419262d4f2be192ab8cb3ac099544eb1790b10dd4d4870cd32456453cad19aa69867498e034a57d952dccd3e407ca96ab95a0f223c67864d573e4cb3ac0a8a9e4f86f4fb2dccd046b1a2c6568d295f09f16e7c99a534c33a41161a6a787c8caab25a99a1c318729e3c90223ceb3cd61))
(br 166
(br 106
(k 8 11 0x14713555c66ab22ea5844d426cc35e54f05f855c795e4c318958c2fd4f394564146bf828dc333e1463eace19159c5e4ac8fa8eaba03f4af59cabaf20af95eae8baa8e346abab2a79e61f60c4b0e4b86c9572dcc305b9f60611b2ba96315705098e868ab8c71b55130d5906caea58426a55cc35e54f3a42b23444cace2b2a384c8bc87767c264689221666c83454b2a2a382ccd919a29e1dcbb55ccf0b185e47955cc32dc0c36ad4b17919a0a130c30d8b3a55131ce1)
(br 134
(br 112
(k 8 13 0x186978978f314b32c870624cb2643154f016221d63624cb345670cb04399661a8e06890a51d690e555c25eab8624992d63456732ccf04188761c30c186e08c20a11a661b56a583a46ad2f61c30cd35a409530ce9544c701622b9a631d6705fd8758c36461b16a5855d5905a4eb31469ace798b1858d8921c55c0315bf55d95234795642c630e43986a58ac854b125899616764cd586b54f04d90ab698961c62d4b18755c0a13f455ccb61d634bca705390e2c4978189345675a433d3f62c55c5ad69564364c48c3604b7)
(k 7 12 0x1ca0649fab38e52bd4f16906092eb18244544a32a4295695b432434ca891a29451c5f4564a131c61d6953c3aa6c8c4ad2b19d26185e46c8518b117e6897a14732c6c83146c94e468bf0b18c76dc32d870314e528c5fccb51c9730c29c1cf22ca73140d12f25b4bf162ab82c5bd10a18a3458959ccb0ab97e0a71e4544a15d42d2348b114f235672b408e538b69752ba5454715d2ea316a8ace0e52a218d9355ca333ceb))
(br 176
(k 8 13 0xac9862b2474668d93cc1b70d961d6330ce90cb19a34e10e06c91aa594e1a232c9761c25c4e868902a387489731cc304bace0aeb56545470c4ac65456720415aa898e6786c8510fd10e51c344a71ac2beb490a1c336425c289a23989d0bb1fa6397a75856467a8e2b2538b58d1159074b0ea598618758d2f06889794eb1995625a505b5ab2fec38b381b2658c49fa53b0eb185ad9b3129f8979891d2a8b2216d61c099186639d2a8861cc30a7625635f42f20f212f1e453c69335e92543f46c88e86e18633c6b08d34c19b3f4a72140792341f4cd1ab2546912f215e9059c6252f29d872f218f4bd4f754a916312f3aad284bc63b0eaf828e8e92f29c34cc3544bd035a5e624058ace349fa2ce5b9a63361955452f1e4d15a4e1)
(br 99
(k 8 13 0x27c304c353c09a982036b9a34ebc992a8857d7934c9502e2509fa34c69d8b2fabaa9e619d21a226a0a1155752a27486286295a6782b4cf16729e6597a05e9367e82945b4b89793f5572744bcaf04756764c1d21325f9faab8565791863452f5440860c35445d4bd8b09305707e4d826d5d01f62b9365faae4e815a3b986097abebc8acae61261ed672655169cc93ac32a6482e6c4992da847429db5325bd0979d71dccab0e1a661cbe869cfd15f2e25b52f62d4b0618b7068b2229d2f2042c4349895f425e64b6a053b6a64b5618b214b698916b25eafb0e0c99fa2dc9534d691590a50a429c5ccab1a63285e51d2da09530d5932415f30d910e3830d95145912ac2f24c8a707719e6194225e29c32a4d84d9d64c81ec3bb56654c3325a70e90f66242b66985b83bab650986be85a5671bb34ea58af9672dc12a619d22d26245a4c317957c345674bd8b544e1)
(k 8 14 0x3ad590c962407d8ae759925face2f21d61925f8d359c970619c21c27594e1ca1221867e9c25b861833c186c3867ace478b734cf51670574f559cd33cc12e619d20f319eb38478cf0c3a5e34cfd1e6538474d31891b26796e709561d614b264e10a79ca1a27582da53a9670af20bd0c3334eb0ab96e70ab229e384e90669e609730ce90b38c1a8e658cf03f89132c2ceb48791327e94e2dce12ac1ea728162b68cd169099624f539416333ec4ace1e30c6c986299614f64d2f55ceb33c296334fd02967e9a2335870cfac630e5fdb355ceb03caf20a5adaa38bfaaeb4858c7ab124c9ca17f29ea382c437852b1a4bb0e26a18a7284f99aab9d26185d4ae869b3eb38668669a6c39e629e2d2564a70b4b4616978c6b2c415952c5fd6951c52c53b0e2b2144deaae61867d472ae2ce34cd11575e429d87624e123d7d)))))
(br 154
(br 167
(br 171
(k 7 11 0x25e0c33645f4f95d45d45d43e4e95bc61c8696f594067bc230da35d56b1750e13925c8979f20e0b2a619d2beaa20c911d1446448569c2a431ce95f46445f9af0c767c1c263874986b583647497ed1ade063a5e708749633ad0d5c43840f26c8eb5d497825c61afa10e384fd3a5611752ee175354868c0aee0cb29c654375812fd6f68c30c384a70ba8713548699e23a182cf8304e965cc75ad59)
(k 8 15 0x18f2ece95841dc73c1a9434de8b93a4c30b091a7592e07e9867094e97b0e23a5e4c9829ccb0acaee6187498eb5858d830c72eeac86188b0e964c7cb22b0ade17905898e1d65fb4e7e83ad835855d1610c75ac2c2c897e56421c6ec6592e1aa3842fa3296b30cc73a418b3ac9714e2c2594595c30d50e130cfd0b095e0e930c2f4cb0b9324973ad870c3064b0e75861cc33a42e4da8b890230ce131d2f5443ac2b46c9e61ba08e88a798f93643e4eb69c33c1961aa619ca16310e619d21fa62c8697d3ac9765c34c6183ad2f2bc1fa6e90e0eb57c34c1a6c791edd92f075ac25f4cb25c3647594ec38ac8d50d94025f40b925c22b4a21da930c3ac6c9f2bb80d930cfd3742f4679d60452f22d661c8730ce931d75))
(br 171
(k 8 13 0xe51613a45746c8e9564087624e502eac49ca2e274afa1953a56158c05bd5131cdd3a55930c17ec482855d5641aa799b20b5354354fb3751d030d6d64406cad68696f5c46155105cb0e09d1e45ab2ab0a5e0c358c639d2163058d614bca716130d950618614c56f49d061b22a89635ad5938410d5c59f0b1b1234a5bcbeb02ba8ca95d1d2ac8a889d0ca93ab78ba81866e8c96555118161cc70e92a229c5aa1ac282c65697e312ba82fac4986978375755656d0ba93a61c2e464aba1d27d8a886249d5f40fd275a35bcc36440d95d433665ab22d45cc5459b30d9517557433cfb175063b0208d264619769782c6619fa16330cbb3a587584eb)
(k 8 14 0x1322c25acc331c18ece830cc73f431c386ca98f30c38661abe0539fa61830cbd31d6b62d2f061d2f0970619d24bcc76540639fa5f445af205cb561d23258725c6398697b16af818631d2f61c29c1869798ec5815ec390e2ea53874861a5e63b2ab79d6097065cc33f4b73a42f2db818b384a73f40c592e6191a75b0e97ac61e61e60eb69ca36443ac624dd5d408d3ad8703ac192da9c24caf202e4fd2dc639c218e75986af831ceb1ba0c75e453863971179654c798670ade02dcfd30c186449a931ce15ad2f4740c730cdd0435792bab79e61a757c31c32ceb5bd751a72f60619421866e9d263ad60d1abe0749bac59a35bcc30eb17a06399275a3abc83167098e65d6b4bd59)))
(br 168
(br 151
(br 117
(br 99
(k 7 10 0xad1320996a42b8474a90992bcdd087284e107e8c21ba4c81ab5bc8732d092f45c4b69650c599d57cc4852ae28484e96515a6883f41fa2cbf22e2d5b0a302109165f93be2e2d5b3a4c99238e346b78438284fd25d8715f14b69cc3b1607f5bc770a123cc3)
(k 8 13 0xd10a3324572bc30e5790e192192b38a797e17161cc325c29e6583949730c344f903f4bf55c3384f90e0aba12564cb25cbd0186186d5abe15f30d4b25d9705d8af3e418a4b986c385f84699e30d5723d7d0d583bb0e55cc30c91fb0d12044790e068b36336c393a1a240ace5784c821cd1212fb88b045b26212cd813a4588f11c3bb46ab97eb780a921ccd0d399e68a3a19a17d264d13e42fa3e49d0d1204bd032c8718959ca395e70ac20c919e0c93f4af0c899e3385f8cf1dd6707c99619569c17aea9c15f4cf0c904699e338344f91922b97eab819ccf1670c961caf51c5b433cc3853ccf59d8b0b69f22f56106584c99ecb832cbd61d7d25cb9))
(br 112
(br 99
(k 8 12 0xbd154a3a121a218628827591194ab04cae25b41a22659519eb39ba186264c90a795616f3746498616d30c77059956398618508a6132598c4996438166b796d21c1863b9920ee55846e1836659a120a70ddad02ac50b2a4e83a5953358104d979040942ca94e106a79fa04db3a64842595374d115c614176508b785ead641b2a0dd264264556d410e6cc5798b375890585872bc5b41a2caaced98654b8b0ea7a8e11d55ca58b697151c5c436ecaa9ec58b8875d8b6556f06e9121425ead661b52040b2a1959118b5a43f4b694202eae26259d324a5)
(k 7 12 0x4eade0c3ad255c8d584cb09d0b4b1e4782751d3f40dd2759533a4c98628e18970c911615a40fd29caf82d2ca902a7b0e05eb2a7e8654fd2045e58959c2d2c3a8e79808f6d4538773f58716151cc32bc55c2c6abb6a624a38645571fa0ca97962d6f5a42745c9921fa614354204fd5b4a130cb718b1720cd65434e5596d32a8eac21475ec2ed57354cf))
(k 8 13 0x5eaf28e80ce5f8c595eb3864caf51c3265faaea78334c90a79322da6498614e064d47354af53cf33742ae618b5831cdd0c7195614cd30d590f92ca1aabe83e4ad28e6685f94a02ec7710ec38beaae4f8970d517118b594c931cc353c2941572fc6388a061abebe8da6aa127485f55f0dd26467819630d095bc53c204ce85caea15733c994257d2f433408b2e4be97ea79f215758c28c5f55753c0512f59111a1b964416d145912dc5b48d65425c1636dcb714f55cbf5f509354e5)))
(br 165
(k 7 12 0x1c2beaf24c8b198612e384394d542429e5a4e50728b92646785c9f21722b2868c72f4eb0bd9ca6a825ca515935412ea79f274aea1f22f431c30e5394711d10ec499670829eb2884828d094357d3542faa79f2384e958416d324c30c93a45942651d09d17209b69cc73243241a753cb1972be8b1aca1925a51d2f4eb03d93a16930c5c9d60b90b919da734c474cb0a10c5b3a29ebeb7632c186d58b969cc7384fd)
(k 8 14 0xe132d670f32fc424e90b28bf59c748425892c211d2b2b3859d9353cf31870cb18933d675adc32445841d28491d6c416eb78c5ace0a7b2662d675adc328c1d20b295eb39e6a78624d5474312658d3384fd14f2b22eac48212b293619ea784758919717566d596d41856d55909b625a7354b0819ea7aca05f9e6748e15650d55c1d6ab85f54f3cc29eb280f92354f5f423a75b0eb08355650b6b623046aaae07c99675861ccb16e2126a9c2b0b222d206498e759fad699a2ba53c1a253ce11a721a192639d67e853c625953841fa32a3c8628af19e46b2675ac2b3859d5d0cd8354e168cc30d51d6848fb55d590a79aa1fa6e86582dca3354e51610bd31c1955a4bd3f418721cbd18730ccb04399633cf33ad75055cc730c18e61831cc33858115717517d55cfb564312638639aa31e1c2439868480d56ad753264f8708c999209d5d4d531d4f3a547)))
(br 172
(br 163
(k 8 14 0x315bb5f50917b13f1835b45ed91075af6322d9aceae9e617b714ca8af989058b863ad0d03b8790c91ac589a65caba0c3434be9d216d2d46559f0c3212a5834d952123ed7b016a3c8a32bcf3574d55fc14f314eb17f06eada21a5f57f57460d4f3cc0b721cc33a460cbf82bcc51a60cf314a367c2127498e0dd3ed7b05b99a1e41f6599426c9aaba808730ce942453d7505f4c31d684a9607593a29d95026cb69c2638eb4257b4bc1d632a67ae65b43a40616f595212708748eb0e96f46085ccfb5d45b50969cc7030d9731c5b4b70849c23cdb503ecaeb12136bdada19e1a332ae095d30d7f70cd50ae93a2e6ba8748709aa84afa0e90baaf60e63ad7f29d950eb5742f65ccbe96d384354be96d33c75a1286aae2fe1d6ba80c56f4bab66b987589f9c2cdaae14b2ae6a832acdaae5b855cc53ac30c5d50d2fa74a1215f60d4f0e93ed61)
(k 8 13 0xe1714424e903ac538c762c1d64b9b75dcc503ac9765c6ad7757d75033d752d6cb8705752eed980d533d9768cb5ada08699e31d09385570cb0cb0cf14f1961b2619c297b4e25e1ea067afa979d619634c2fa19297abe619d24bb2e0afa9e9782de57a5e708709970e10d330c8f3a4c70e906a98653cae870870bc21c2e4b7a4e8354c52ba0e91aaafaf2012e9797a33cc565d4f5d4186749821d216d2fa679c22c219ebe8e90be98a384cb3ad0955d4b03e479b22324d90469bab687982bcf337405f942ab8ae8c19a553d673ccd508497e7498a05749b0ab172bb9e66c8669093a4b70e9015ebfaceae94f0b39775e59b17f05c9b22d57768cf334c16a7982d6488b53cd6718d06c91ab0863462a1aab94e2c236a21ac48d932c2eebc82d5775acf32dc0a71e4438b132c6345e57f2d616a5b84356309353d57354cf3853f))
(k 7 10 0x5c96f0a33645dcc49aa7981673f4c73ad47069c6494e698ab85d4c73f4eb52c2ae3565b5693842da978cb175031ccd5a4bd3f45f465418ec3b72978e188f196189424b71673f569385470d110919a2fa68a5e3f427434e6186299e4799638631a4c855ccf18e47851ccf18e6a81a2c3a8e2d211e34587624cb0548b961c61cc73f4e152d61)))))))
(br 103
(br 163
(br 117
(k 8 13 0x3ecad18a3be14e2b262b4e18aec8f215a29c56412f6aca92b23184bd4f12f65479315c30a8a9e18aca862ada688624f32c21115b42c2548ba9b2caa7a064cf359c345616544444bcc95b464c79a9ea882223c8fb29c072b82b6aea1ad12f65487444a10b712f3ccc55656f0b0afa332b28ae88894204694eca888abab3a7a1c22ea445c104694e16f2bccca9e575670bd19a12f5d54f0f3574c51113ed590790aea2211a0f3614bd704a10b707932c294993140951a2ae8d22c2468325094bd670b73ed512e41421fcad0c50f329c930c50f365c19aa88798fe3858111125e68906638314631951e40ba95d0a74259b1c443ab2ab80e11e468ac2ca996022c312848e258ab262853c84aca5e9e60564c52dcfb00628c6d5afee1ab2ae8315691ab22c2be2bed5ad2578b4832cc3564e50c51ad2f5756542b2ba8519935a54f5350d)
(br 112
(br 166
(k 8 13 0x21a2c24386395e2f618f5a48f16160421a73c6f18e2d2b0b2a0a13541426a8f260411ac48bdab20d51e4434695a48f68cc3062ad23120d559c588c5152b4956324394169394ab30c2a53b05a44735e558c72bda30a8b52192c48b38b0a5eb4b2a68830d0d06a50d050902e0ab26a86bcc70bd94631230c58ab2868b4858a7603ca1a50ab26ab22058ab2868b4818a3c95eac8624850452c53b35567169302b0aba1b20be8f26aab20d55f44bd0d1a62fa7285fcd52c2435ab5a54f)
(br 158
(k 6 9 0x15d11d5a42cd5909f90e2bc27e4699615d1a2579aab08418b518627e565a30166e7ac221aac95e2b22e65bc166b795eb0a7ecaa5e2ba0d55742b2508ae8aebc2b3ade57811eae9aa698474870695675bcaf4fd11)
(k 8 12 0x1a67548f5a4ab8b3816acc9562e42bcc725428c5b54b355111991952ba458212b3bb64380b52ccd5196a58b7a5e618c196d1675a4b7a9e1090875756705a4ab1c43558f3143866a85198e5995eb08434a30b3a3a5b8a58cd059a1230c63d4f28cd51b132a1aa66aae29e0c928ca7b0652c23aae818ec1a3aa7ace88842595058509654dd0b88cd4259d1670b09a2ce8b38d1152caa3a212192306fb98a11d4259d05785794eca86aa1253d675b52f5446242baab96205fcc499b2cd95444c314f14f5f45fd5d14f0578f2ae85753b16dbb05198ad282bc5b5c12041e4c4855c797a41e48130c5bc366caaae199734be9955fd090bfb862fe11a70d8923c17f28c814fd5d2ccd50c329e1860538ea3aa46b1219111a599aa848b4a9eb683147d062ac246821c2bcb359c6299a06206ab321e8b23320992cc11b86409ba0b7932438578bd98608d3545bc99424b3435954bd59)))
(br 114
(k 8 12 0x1594bc53caca222a20b330ca7ab210967c162a6a9e0791592352f018a51adab485fdc15654d30d7d23c1a316d16684ab29791102cd594bc07f2ccc344599068c18a2bdc1424a7ab2978618b49594bc08f2c4ae85b48f68cc36254d5f4ab027659a1232c10e16e1324696684a5eac8a782c559097ad2a795e15a2d2628b6952099314971690a3196ac91a61a9a868166469860af57559059aba3453b1510346b6ad2a691a2d2284d353c2b45d413246ab2544b3424d5)
(k 8 12 0xab3343346198e888639aa1520675fc186acaaeaf9b20b35646997d0b68d94bd6f3d425eb78a798e0b2a765b88d2e4162334564f55bc1215bc2c5c356466a1a6e84ed670f55748485c9892340a78d62b253ace5c85bd3b03597aa791eb28b788498e12e1dc53972589a608d4ec12e9d8d365427e1a62fe628f25785685091a3142ceb795e3125ca76ae8628166bf9670d34ec2ccaf3155906284696657aa284817f5a434d6f1c55917503c98a5d469ad2a68146c984569428d8f057ad231c715454f354f3))))
(br 171
(br 106
(br 112
(k 8 14 0x116849790cb9661dda704683f6d48f0336ae9061dd674ec146418ae91e15d20c670eea789798605aab216a979320cd2765983647922ca514f0b30b322d3b28c3645a82d4b35642cc418598b523d2f19a18a2cc3154f18651bce16a04c9666c8b55642b24c84594a9785299a14f08f30d5108f4fc5e44ecb3424a380461042a9a4ec2cc2e4658ae9666c8ae9b72be5a86588f1665dab21660ee5a89d886a9e5d962059ade276478ce045a765985654f1094ec8f15ca309d94d2cccd5fc0508ae3c8b10174a10cd1345fccb85f53b59c5915cb302ba445671e4668ae2f9160760bc916b394f16786c2c45a9a216d2943357d65c29e5285c8598f22c4992ec5718e418598bb16a176b382d45d0c35ec2d5794bc2ec639890aa14d53c9daba588564a13348f6cc0c52cd090a114612659828c571ca4248f30c18a19d0953d4b)
(k 8 13 0x5889d82c650ab25ec8d02cc5c8f21765fab29a9b20cd5645451d05987142417d4d5093140b34d50917d9f084ab217918242559084ab29a9511c40b342591151484574bdace468e18a33153b02f2c99b318c182ac8e2a88a48a89422b286a6a14631cc553cf302be46942ac859d6b1a22b252468d511594d54f29453c2842c8468b7565253342b43883e8294bf1510c65691e029477154792cd3502fa9cb22b18b3a765b8434a50a32b42763c96646a120a52fc5647901e56d35e12eb191e2cc8d30ce5))
(br 134
(k 8 13 0x4d44d4b919a6c853d591927982dd5915153c6681857142c58918930a4ca7e17d142234b74ed59424e5064b1217f39e3788523458859cacb122c4b705199b3122c658a9a6585ac872c60a34254f053df914eb18215592e284a6a1a253c53dbf2f2a6a5e7082cac8aa20b131416f66c545652641c4bcb125b862a4aac83ec2c470a12c88544595092dc6546ccb2a1265ab21620848a25eacabaa6a06cb7e41862ace0e120c1a43c98aac82ce5648d162df96558c2b20d12fd8908534653c565252342dcb16fc2ba34591594e50d10bd1a25f9670cd97a31262ab2a88594791793941e4c48b13141621e8a12f575534eb)
(br 99
(k 7 10 0x304848888ad3744242f89aa9e7982da97a6a08710630db34e45e466884897ad66cc8708e8814bd4f04792a0992ccdd30d513841925485b8ce17232423c4d4bb1240c56d54d5a42eca91542b4604a7967064a9aac92a064b6aa699a1761912848f1b516f84c345c532241a5ea889a84e4832c41c23443148f20d2f424eb)
(br 92
(k 8 11 0xa5ab2d3a3a14f276b79e610a3041a44695a7d9b2139234b08a904fd2f23cb50c4a7eae8545a705aa5e5a5614744e41629cac65457d38459cd79a33361767ec3b0cd15c1353156d2ba3348f016ed1a6aba831535424334325bd0aca5eb6aa2b78ac85e8cd2daa894b0bd1595b53907d97e0bf23589163192588b6a5e9ab4e0f34e49a89aaea05897a9c87d8c54d50909790906294e234b14e425e46a6ab18ac8cd05bb220fb58cbcb9a5d4bf163163704645794bd515f4eb)
(br 71
(br 190
(k 8 11 0xaca1215d534b100cac894a2d4a934458ca88a89521f6ac99a16725ed9825ea7a96ba8564a711aa88ac8235392c42349d8ae92f52d1d08d4d509029ee99670a504c972342fedd8c79bf59ca758cc505753b2c48e865d4b30c18963458a9a2b29cac61890b395246a7284830d59544e10b107a98aac80a12f59111a84aa20c530c1ac2a5bd312c682d2d08d60f5575892c54d06459d30c0bd674c32c42da979c50b164418ab69af0c559c8d425390c31392c4ba88494f4bc4e41422485d0b14e5096453505e58953429abc861a4ab68bcab20235692c4aca4a046b12cf862b7a9ca120c55a49a84bcc55654f52ce5)
(k 7 10 0x9d82d53542423a518cd5442129a85b53515952cc3062ab24d54f394167425930acb4a1c53157968c64425e8495968c2b2628c8959395934d4159424a8b269d842535062a1372c5e509b4632268ccf8e5b2ee9ab2a59d619a18a18532a9799a3c832aa8a5e4e48d09ca124fc29d632d42d46588e8474a91c25a8ad34452c2a28ea9266825e9c9c21634bd3514b0235894bd51474c53ad61))
(k 7 13 0xc336479852d891861954e46555126a979c204697a334bf15a08d2eaac846ac66285f5a70ca99a5f5d91e42b4bb0c51c217aa89a2758c98518e530c334be84385eaf2ca814272b2e3456d3ac1d639525075aea1e6848629caaca9602c4c564c3cc0a7314eb1b25bb36ac80cb8cd66d672dd594245a421c1065b9eaac9ca16d5643cd915453b109186084ada979c20fa16e629d62761668484bcc53acf34d56f))))))
(br 159
(br 179
(br 112
(k 8 13 0x2ba1a4316d89594bc16a28d1d25e4782ba1a51116ec481b2caa7a53432a5ab1a9789785ab1247ac213d15c5751d25e2a225eac8c68c4ada9cb3214629e338276888ce2dcb308892f2722b84753b2dc8f14d29e53b160af09eb2a5756f62462d2f584ab0aea224e44e45749eb623f8d908d11d4442da42a5e5a97205d8a321c2c6c4ac265818967c7f1b265831273c6f189214b091a31258946a685ac6447f0af28c6cab22f2a6a5e8685793b0a30b51460a1365630a32bc33651a76458cf8910ae9165a85354f15929a9d946478ae1ba0af32c9109d91e0a14ecb328c7144681429d966c89b233858834c578f2cf83864595e2ec9114f364584ac8375597142b25991a0afab23c93d574b51dcd5)
(k 8 13 0x579111aa06757cd90594d32e4f513b29e23c29e40ac208d022c871ac2b29d91e2b96a2ba5bca79b25c815d5659f1b4564b50192c4abaac8cd3750d05e51d05a9650c57555d1c30aeb5ab20b32341dcd298a8495e0af34c2b2574a30911dcc5045b8603bad6acb3eafa76020c8b28cc50ce0e195e488d91dd4f354f31510cd534574a7ab22c62b2a78ac9560aeab288902b7806eb1284a5eac8564162cf8fe2b25195ea6a1a1460bf624aca7653c31aac8bc86c891565e128411a2b2c68da32a2dca30ac91a48b4a1092bca78d30af2dd91354e5))
(k 8 11 0x34cb93d42d6868558a34e46248ea220af434cb38410e7982a26aa12728ac9ea0564d32e4f509796a2962f2979b212f11d444b5031b165190e1964454f384a769c2b24ecf304454f2942a26aa12728699ea1ea0a3544ac92f13b4e4e129c29e5198d0c59c2c48ad0ac8acb16978f324a4082d48882d56d4e4e12e42b2708f34348765c2e4364f302fc8305fab255ade1092bcb18bf8774ecd5021d095650d39410e5982f2b1966bf82445a95e16b5653b16f58c7713b2c6539c202fcd5424e50e50a73848702ac911b2728478910ae8bb1793064591e5a89e8cd364e158da70424b339476c2b257ce162c8715f1791ca4449c8f35653b02126ab1a728635593856365cb7))
(br 167
(br 179
(k 8 12 0x16b0b6aca19f3ccddaba0e52c42fa799aab4a4a0c5acaa88316b2aa28882caa89e6b08424f32222c20e52c4212799aab4afa064aa27585bcaea126646c9e6b2a4aa585e4e51a62fa34c34c5e4e5385b317d3161e6e1abe15f079314f31d633e62c21593384162354f334c316df8be9621a61a2709aa72ad21925a48e8728f33543d4afacaba8548c91b219f394708c5b7632c584da98d64d6958d4d0c5aea0534e5314332758a69caaf8a69c2c5ad20d533214ec595e18b2045698e1613167592ea88545971510baaa2cbad60728cabe2b498a0a6baaac9c219538479aa2c5b6e0d997518b31a72a9a2da6cd595a42cae1831da71a732ec5bc2181564cab6aa8b262c21695b45a4e1534222759710dd6555158d2f)
(br 99
(k 7 10 0x2be4d46e852d250669a723d110544629422d48f0afb6e41a5e7585aca69aa0925351102bc855a4374375b50dd2da408c5986a8a5e7084bc43895284478a71463025ac26ac0826a508c53556b6dc5441fc62a922ea9ab2e41811e8e92a15e29cb134cf3)
(br 203
(k 8 13 0x3cc2eaa585a54b79c1c21c21bab24d59f092935394708f35bc8f1251e622270972070ad297a1a12523ada8869b20f32e48683e2f22ac52d7d14b14b2e455b164342d2a584bce12ac17d23dc112117d1e57914b62cb90f325e86bce03cdbb62cb921adb8ce0f354449434cf35640f35d418ae5afe23a70430c8e98ad3ab2a583acf34d56f29c08f34cf5068dc13169789ab3e1594bc92a96196159494382be98b4bc8f2ac8682b5090baa6a146a894a30cd539418a4d4a8a5e44418aa5a4a24a16d69c5e57d0ad11ec5a5e5c90d3ac97)
(k 8 13 0x2cac582c4f35bc2d6698e12ac3842fa0d95fd1d34cf32e43845640eb4d5655d4f343429a698f309a88e758888b1a5e708698b59e629a7083cc55a3a1b8534364e12ac5c90d19db70e98c8b82ac8658545ad23a79a6ab7834cf50a31866b415f70cb1b822b2c5a5e22218370c629795f429a47b165582f261a9a8682ea9a95129443428c4d49123d09354e504354d2c444457d4d30c18a5f84d4a698a0565f11c47aa961351443143195f1ad635f48f18305f56354458d6d18c1355f5631fc26a15aa88d61635f48f57cb94bceb25da7))))
(br 165
(k 7 12 0x849e6058cab494c30a308f2ac6aa12728316ed82d46b68c6182124698ab091e0ee2fc26ab68b18f55f48f2e4eb0278618ce5bce129da70e50e508b20d8b0558451ea7298612576c1ea25986106d182fa3191e32c419727582b23cd6f06ec5819ce130ca719f092922c58cf8384c35bc8f17243b2e0c3047986a88af38430c47811ec59b768c833acc7)
(br 168
(br 117
(k 7 12 0x18b2fcb9034a2498ab091ed3805eaf25c97e109314474d123c18a2e48f65c9705f597424b706ad8b061942d391e63abe109284146568d59864784d40f247a12cb96e10663ade08b17b316dfa1205e91a1150920423a6284b9a23164242ec2f4d165481584169192929e627ab08b2a125c862cc999b17b6fc8331d67)
(k 8 12 0x212c580b918d59494235092bd673545acb38b388b159494cd18616e0d122d670b3ade4783222ca46b165b95605688f244b71911ad23567355093940a362d6f0204a35bc146b7b4e538425690af96f5a4bdb6a27a475890c596f5a45185bd8b65c6acc8b6e4096e0c5ab2db81863b88f70c2aca557c146578478a762c2cc0ee23ca10b3375a930d6f31c2e415e488a335469c2c6caade1595ac5b5090cead2cab160e18c71645390e05b49e94659b1657bee4082ec6d109092b48848fe06ab3657855b1651810668b221061ba2a90e0aa1065195e63b6a1095a418e329912d2558a69922c25ac8491a33a1a255808328cd12bcc73758959ce1))
(br 166
(k 7 11 0x618314c3564e51c2d387a81a33957d23ceb07a8eb6dcb70479d663abe0eb4941d692b6e0eb30c6247a8eb49453b4eb1815eb19c20af3147a821472ad270838472ad2b6862ce50eb5a42145a4b158dbf0b0ac616138569654d1070b661c2578639d6bc8334759ca1ea3ad6349567)
(k 8 13 0x2fa34e65d6d0d59162bc11e0f523d9725c63986af814e5eb4eb185386ab2e31c6dc29da758c2c63d48f0c514221d970a10e5314b708f31d5f03957d23c3acc70ef88d384d559d090dd1ca3321a559c8d0c5b2e59d6d0665090b38e25798e6e9c2b581d6388f5186b787097b2ce0694b53ac7ab32336167384b31893d4af5bc0b72d4eb0c594e0408d52d57359ce158d95046ade0364e5b16728c59d6b79632dd2503d45796e728578b1a1a36e73c7296362c31a5797b59ce15ac5a41d6cfaea0e5332c58564e55ad6f072af6186ba892ac62eacb92e19962c0eb68c20d8b5bc316b5862d6b2856371c3227085c8ab3d475b6e5b81dce11d6638316e7ad624ab497503842f9a2c58eb5ed6757d3d))))))))
(br 99
(br 167
(br 112
(br 168
(k 8 12 0x222222ae85ada70a360c2ba5c8beac217d204aea22a5859cfd0478cb2cec1a22a3a3a0a328452c8336a0dd1425190217926e51aba14216f356c19461852ace951cd506e8b89fac285d88e9962d66e8b598b20d9508e8ca2ce648dd6d468c2f2daa6a04f29c15c8305e5111fae69422ce2e229dc33759519118729d6d2042da5c58716d60c30ac9acea3a5e29655cb586694b3f45641254b4441813745c4fd6143226eb2a26e142e2857d5b6457d3a430e29c11b860d1a8ec384dca762da94bcc3)
(k 8 12 0x2ce5a5470810beb1661a960ccace888b39fa0e4b0e2cecca222fab0a96ae8bb8ae9aa0bbafab49d215d35511047adab08bb832c9d69cb095752c14ecc9ab191212ab85b45b4af215694bd590d30bbab210ab8a5e192564172b097161c84aae23a5e410d3a55964c3f47497d2f217764c1466a8e96fd595ac425571d50b51a5564c8b26b0ade15969c2e435583584425570579460a12e4b12967eaba9a85ad8108897656d871790558d35e4511595f436428d790705812c55928413a518953255d1931bf62cd58284b118b35666b461470aa588c88d994e6ad2f0a3b6657da361c1aa748658a72c4d35a54d))
(br 121
(br 105
(k 6 10 0x12a2c45f8588fa21c18a8e8d5043b260ab3542c44b11d1aa30aeae0864d590d523aa4ad28486a81266a97e2c5c106a97eca81266a97e1fa58ad25784384b08f24ca3821d1d4d4b9)
(k 8 14 0x17908359c1627e9425e85345c9692c4c50930732fc2f43e828ea897a309062d4cd0bf04197e11d790b917eb385bc83126509921870bf2bc84ad20bf19ae082fc735a5510c197e08f14a5fb8217e15e508bc8af212239469a819aa8942099154ae97e7e8265510993045ac479220a320c7d01bc59093264bf2941752de5296b29217e2c569164106518d25781464c8ee14728c8317d2d25fa12629aa0b123c4f84792618a5c814d1fd7557c13e8898a07d2b43243ea8ea899a15f2c42c4a885f98a6a867d0d16f2b535424e907ead25742a47e81cca712605093e669062ab0e1520a5285350cd14d284fd0cd0a699a418528b919a5088614d34a6684d42db7623abc94d284142669922aaea3221465087e8498a1314a509a9425c9822d21c414ab4883142628328c911d28535424d9))
(br 117
(k 8 12 0x19a38abe3f40dd154e90ba9513a4444dd1fc25e2ae13597176749521d226a1455f1351d42a24b82d56526a748dd26404bd5f285873a54d3f4c30618fe1361325349364c65cc38b893a13e2a274b4613624c4fb26ab83062882e4fd2659918614d08ebc841ace0bb544e915c3162c84c94214d3162c8a109d3a49b0710fd264132a89d23b9269783b89515f14d64cc1ace0be2741fa5c8ad544e90a69bb34ec182bc5714d1fd933ec7b3241596552f02ce97aa2aca220951369789f1671f63d99215f07b5451104bd6919c53575050ad20f664aa27e99a0fe09098ae787f1bc5e45445d4fd2849f32cbd)
(br 116
(k 8 15 0x62897abe02c9963ed475445884d4ad09b1a64d50d04faa22a2b282b5514d4fd09d14d3f41f6a383d8fb2b551334c909315611e4d82b49b5445241ba4c8d32beac81ba38aca5f55110d2be2fa4c8868ad2ad35424d51351353f44d44d5a90a93340d5942a69fa1910bb5dd574d46761c19aa4829ae78fe29a54abe03e8cd2854d3f423c13ed28dd142f585081d17208f2846e93ed497d4d439e29ad3abe15a37535019ac3942a6850a6a7e8ce02848f26c4947f57c16212169c86942a69fa065de31d5eb14d172d4a6a2aaea0fd3241265bc7707e8ea47a6a6082b5110dd2642f92f0154993f42b42b4c90dd2647f18b06dbb06495a0ca942649fa0c968cc59360b593ecba6a278568550fe11e4d819521ca14d40fe569927e8d213612f324fd03759527c5ca6ac3aa207f13607f17dbb19c5bccb8b92d21dd6b19728e24c24dbb0750ad0a68ea509aa2be29aa39321d8355a726c8f34cc3)
(k 7 10 0x644b497a30e3042ee3d99a424c905d5354245f81ecfd334d507e98719c4d412aa69faba8c130c28c54407b59d5126a5799201f4876a5511b206545554407721c554d4a1324c305e982028d4754460451a6a649fa06199a6486185d5514754715109223a325cf525111491921fa618264c5424d53ecdd)))))
(br 151
(br 112
(br 168
(br 97
(k 7 10 0x2e25b54761c11ea3af60fe050b024a82bd913747704c9d32cc1428eb3a1376fc3787f62ca707f0b7b460fe2ed7b1dc51c5d91e11b861d218b5bd690a71940992cc7492a648ce98b1d2132599ba2d62d6ff9fb37e3563a82f48f1851d54716b2ec23c23d1d15e264a7285a9)
(br 163
(k 6 8 0x2c2d58b39870c526c3367bd6f0570dec395e538b09b33020b3906328b38eb375950caace77c53ada6886256705eb221672bc61c6eb66b0b2a32a32afe9089a20bd59dd51675c59d0b88b896f1759d047b2ab08d55b509)
(k 8 15 0x8490e05d91e4c90914e508398870ee29cc90b589e9851cd16e21d955bda9053ade798af829d8b5bc5720c14ec58c58ca053ace1a2b78ae0d15bc6556718b5ada93741fa6a452af23441ba4ca1207b2bca732429c2242909d0bb264538ca1d25642544ea126e8598d12120571cc5794e648aada87e88497616f71c5383759514d32af0ace6885bc5da122ce6885787eb1653bee2121831cc02f62d6f07360ddf0649a2c89660af6fca70d5a121182ed091a21dc2bca715dc31910855a429c848264877dc654d6bc25094a0b68d6b3a50a120fd1cc5794e7990214e09d694275911943cd69059c6511d5a5c716f1660d16fc9b0b793653b16558604c5b3a03a9a26158b3f46751d052af229c14ec59a2a69921a210918b3456700a32cc5959cd10c5ade53bee2b86542e23bb3a848a7065a12118316599a21672cc3ba1218b59c2bcc5ade538aee1815e8e98b29c32a54899424654264b3345a937589)))
(k 8 13 0x16d4e49aa961861bab5ab20ce906a38585574d42d2afa7a18618653a9a1af51c17129d574d41773f453aae9c85b56916d316afa7a0b3af6c8862ca75a428e6884d94e41830ca72854d19d8714b1574d429cde96b053b2aa38bca96ac86ad5902dd8957c11e2d453b2a5ad595bd3d0510c3106c88a1053b7a61cd59921796ad4b19114eaba9a1835dc1d46194e9c93a1872b2a38a385ab122e53d059d4734430eb996729d4d05bb125a42d413248981654b5ab2166061b52625610b6b0eb4a7a08f18629d95565475bc0aec18af9675342d659ca75653905654723c5dc5858729d4b2bc37e32a53a722de2deb8a6a2d22d2ca847adaa385b56f16f2c25cc605670bd91eb6a8e2ce1732ce3bb7e16728c5ccb38ee5d864da708f55c28d6729d3956509))
(br 117
(k 8 13 0x5f55f4f4d10ab9323342d5112dc11e4c8a50b53344d458847932749e617e0acaa2409422d415a849ba125212694c507d4d4142bc8b7a4a0ad5bc25d674255132cbd00d15456f77c470c5aa2d7851c870c5aa2534934dc1a2a68c09870bb4942ed0902bcfd164d1545670929423a4545af14d31629a50a6e2123444726c151164570572ec3022ed5120c151164873441675456d074aa2aca4a04193215a20cf3545092fc59c29ac08a89fabc8b50a6ada29aaca4a28e14223a30639852bf2306c8acea8a123b9920a69fa508dd06a5511b46047e9327481fc1fdc307a6a4e923cc3)
(k 7 11 0x3240b894ea89926680c115629a508e653a3a4242d4315250ac951494cd1510c5aa2bc8b54740c9102d6847b0aa882655131415a0648c2c5adea89574d509354f3013a629e63240c9274192daaa29299a0bb71c4d4c118b068c7711e11b86066942479c76a55130d590aba6a2b22b258856a6a618798bb2ae51c176c2935544d5424e9)))
(br 163
(br 175
(k 8 14 0x6190919f05290d67c9307e96247487186708c180c9186ebb2a67ceb4dc33e2bcdd1d2027af6418531f675ace14d30c848258af0509aa4d8534aeb3e3785355b30ce123dcf09e9891894442ceaea9a70817d833ac2de425950325892ead688f5641d67d909186c09d2059d5d4442ded1ac2708c08baab274835e619976acbd9d6f1805ed4d23cc3564e902b647986279832ce7083d89b074b862cec086acfb0e630cfd17ceb73cb709b16e65c0eb5ecfb59c074a9661bb667c7707096600ec332dced9861c259c3db3e3b8de0e92cc0e90f62de0f1de0316767c7589e09910e346a69864241c42b2a5ab614d30e4c90914d30ca1027589564b53848f69c56432eac86199a3f4dd0609861aa849d2061ab2478a6b0e0c9565090c09d2565513842da7e8d99736bc0bed98565515cd973ad5702546a84c962708eb57431211e59d5d05791ed1ab23acb5074aa22ea0ee1aa4798a0b10becf8eb3a559424f3)
(br 183
(k 8 14 0x167584584b394b544336b09690b3b02c4a7a7081464d8fd37434e192caab27480a335474b2252d51059ada9e82f874b0216647ab2709860e908496e474e117c087474e123c0fe3f4dd1d2191296a8834c8f4f4e130c109354f309e9fa151475110ca9593542cd1d584e12bdef011e888fd3851d11d0f35b53d03848f070b12efb2211eb68c9aceacb3e2c223a9085396d2c2acaee05bace888b39fa13ab0858589195192584189155750d58aa57aba7ea4206ea227e83f595062561654b6b0e2a8444a91722cec48e92740f320d67030cfd384a12bd3d04f8c314e5749d0872ba578384e94255903f8e92dc0a25e83f429c576248e9c2418708b7021ccb2f49f23a16e61942196474444bd15730cdd0798b20ab8be6194216e55cfb05b9f6099654c33a4c9544eb)
(k 8 12 0x1ba151424e91930c30a91fa41864936ab80e91847317c60c9b2dc2a2cb85eaba659d61672222cea69d627a2ce8885b4adb0e5cc5cd67534e10a89c214e2e6b39d67985dc3129e85858332239e18976d9359d1d574186c08b08c1ace8eaa27081067e8ce2dc7985899675b5e5786e818a34d97564e90fd1576bc55d973ac03f5bb0a6b38f632ceb05a53d57419959d5d4445a456c1a2c4aceaea9a7086983855d6bc18138469abab39e6578424d50699860be9aaaca12748312b68b4861989575814f4132c382d2d1986508c091d34d4d057aba42455c3a5a30d357455d0935456cc3564e123d9f)))
(k 8 14 0x15f3a41aa6e819733aab95a9a815f6ac6259162c16eaf986a8867c9f1832fc55d5f524d53a50914d0a6b7e4255b10955c15160d670bb94631230cbb96ead82ee9cab65359f2bc1d284816aca9fa312aea7a1aa3a41bf71d891ef084b12e38f617113274986c0860d110539fa18674b12c5aa2b78c48a5074b0262d510cfb02a68cf829a4259f316589262b6618545812123db9e16f6240e9605895442a2bda721836054d030ccd08698674aa21895bd3d78c0c333474aa217b24cb7a7ae796e2a2061b3a5f4e94255757ce10a89fa1f65b89c9ba03ec74925594b7070c928e96556f0fd57c7b54457d4d07b1090beaf8bf55cc9055d6f13d624bb8d215e0335953f474aa2b78a6821a74b2a605892eeaf8f615d16a478ae9570af534832c4e10af0478325250c590e7496ea885d45f11eabade07f2dc55c1fc5d96e2f85d4e914d73cab8316a89093a4b723d5f30ceb))))
(br 95
(br 155
(br 117
(br 100
(k 7 13 0x14f2ee31e5dcc3031ea8a9e61a5e2dc4247e83709d09c6181b8574a891a1387498614d314544e915ca30b1aa20c553c574bc544b76fc5dcbf8ae8f928c2a29790ed583b82349924aab80dc8d28c1635452f21c264928928994bc424688468bb89a2ae2aec997b2149928c572ec051aee594fd53c21231474a6aab806883a5bf2659515cfd24a518928e92dc644302cdaea59d5716310915f2e261b161a25e42f5096052f5456f)
(k 8 13 0x1b216e668528993441462bc370978a315e1b89718c4382c637a5e16e4585cc6f28c25e6e8c61ba3026c86e8a69b23186c96edf8fe068aa2978518fd1514bc270a31fa2a2081545c74bc28c32aa8a5e138de068aa297868aae43855cd92dd6f0314d11bc364b729cbd0a8811eaf8dd545390b1aa226aa7a5e051ae657ce55340b99caa6ad2096b182b8a896319c15a33916af9d20c7aa25197702e2e792f69d5158c5342c697a6a073c8d4bd8b31ea8a9ee98fe15a0b9a9a55dcf0a6b9e18155dfb5eca316e5380c59469aa9e04c862d9515dcf28c5baa27485c551494074b32b8b160b8b0209909d9568c5c468d6526ac5aa29784bd7b03a56568c302bab36a8818a3a4612caec9814d5575bcc3))
(br 114
(br 132
(k 7 11 0x2aeb4939047847ad2928aba725e83225685bd514bc0f25688d3a4c34d408d3a2289b952455c2d2c1b6608128c4895ea882be409b906d2c56927212214aab857d2f2aed9833ab4a5e57aa2be8b4939183525a11571575741a15fcbaa9ebc8ba98d52419d5f52f2ea55d514d4d5)
(k 8 13 0x544d52ba0bead2544d549411e4d8b73442d29299a17955c2ae2e85595a2722c4b2874a6a478b76fcb78d38b716555d5b30d630489aa06f1aaa6aba0b493657ca89aa68855c2b4888bf9573a5bf1fc44467d575bc5bca68cfaaead98629a0d5afea683e4c56cc3e4ab86aa9ad297b0d50bb5fc176cfaaeafad292a760669162be3091a1695452f1622be2ae9a855aa2494f900de74c7f4bd510a91b22f23086f534284244c5494bd0bfad253460d491a60488c21bd794d42ace183a56528c5f55707c95e21ab2ad2a89aa0afad20d362cafa9a4d431edd87c911275510c594626a2ae0d855b760b18ee3c853569135a13a414d15c9d15f0e929a9ab426ec8f6fc7f1511574d56f15718a135036ea851b7674857d9f15763c545a723d5b30d4f))
(br 116
(br 132
(k 6 12 0x544588a88d94d417d1b5c121a1029c82766cd896b4264d9830b1286aa22d20c560c0c53648d57d8d17b2be024c812dd5f05ae68c1b66306bfb2aa485d42ae46b1aa4811abe9466cd514d4d5)
(k 8 13 0x30d4903549905690d3548b5e42a2648869aa92816ea49f2494cd06995a2e256c5c4b2aae545251510bf9511a755de724c2ae5a8d3055b6a1a6c08fedf8a8ade302adb2a61ac60bb13a6a8b904e9aa5283549122c4f42c65287c9a3335492d419ab48c48b4abe9e83357b0de2c54d4942be18f22d570ab8362ae58dbb06991a315a16fc7f0a8aae16367c545576fc29acf87f17f14a1bb5458155de724c18aea834ca89322ae62b762ee57cb756c16ead95709a96ea8ade61a760b498a4d4a89aa1a60275ad215510bab769a99209ab5a5689a951434d52e429262935051acaa8825c3f5bb0dc0fd154a30bb0fd28dbb14d27499324a50a88c222c4bc534fd2a2648a882049334cd50afa92544f93342b64b96f055c794d434c1b75411e699352ca3160d6c7aa22a218b545d324c2d258c7f6fc17773d351a62ee2a23f8d31351a61a8d606d5b6ec15a49434d4d26a2c634dbf1fc34c931355bda130d4f))
(k 5 6 0x12530227a27a929221a658c9e9860d55249e99a19521a314c90c9334dd))))
(br 151
(br 171
(br 183
(k 7 11 0xeb2422da928c496d0b6a12c88d1af2ac82743ada32d408b16e758e568cc30ac9d208730ce50c0ada10e32c64b2275a129a83225b4e568c0e96d49b1090e51d261874936d1b8e1eb6fc7ada706890219515ce984db8edf868916c98b0859cbd19284821d673459b17b0f3064a124f8479862383982f2dc192848d115da33ad51)
(br 223
(k 7 14 0x159544179735516549a872ada2ce14e61861be22e614e618186728fe29c030bc98a28b7a1ba9083cd0914d345890669d236a6242f63f9867291e07f19a7485e9ca5cafa2fa06186e7291e3447e816a3197253c14f69c6319c1d2b1818d9353c572ecd515926a5343a4728f353d0d)
(k 8 14 0x186728e909d0c333419684847986728619babe829ee1884a7e74ac205b9d2648f34345e4b685445e95f3945dca79e62da14f3cd7969cd50a79aa1161c11bb1ad9353de10424e90b9395db0314bd3954f6d41a758cbd9ca61afa0a7992748ac9ca21253cf34341a3354f30bd99a604e958427ebb8cd8cdafa585fb0da94f64c5dd9b1af37668ccdbf62c626abb86dd4b31e64d7d2c2ef87619a2fa7291e1ca23c4456107e9866a8c98a79721e68485455f07f58cc31dc21a6e85c9ca4383cd090edac653cb91864bb4ee99261ba53814f3a50d324544312758e55f43642545457b36675ac27c89282b8ca8c6b189299a4745354f354bb)))
(br 179
(k 8 11 0x798799aa0bd9a27591d08d14e2be1d23347596e92ab29e83553927a212b083a57905bcbd39479a12aca7e0ac961494cd23a08b584eb5343cc3a4324459d6bc858421cbd0dd324eb344214728ac9e60c910eb78654bd584eb49415f04996e5e9aa7280cb5bc8716e5e823a4c88716eb79927580875bcc93ac6cc19c4bb16126579aa79a12a88326e9aea31e0fe6fcdbb160e5434cc8332f09b55b5d364d690b68fd535631b510a42479879863d932ad990852123cc6fc60d910f9159325852740dd20419cad784395b52ad8b05e9d63a42f4dd58409762cc992636663cc997609770c518fd60cd55454f)
(br 187
(k 8 12 0xd53143958b05d9aa74a1206aa129c8848314f3495610e90e95e41aa72857cd53a5095653f0fd139344594316b2afa2da18b5bcd5abe1ca3341e6d6afa62ab20a1395354241aa3a97d0f34e41fa7485c9d69a86c8e91d6acaf20fd5e44244357f0fd5e40d5344e55b56910d0eb29418a728b79d6d6ab292a960bb1d362c62c4d46760c316e9b6e1c13a6acb260c55840eb25cc5565ab5d41d60e957d7910d5c5351ab0e91ca3aca50c6ba618ad5b5aaca962422da18b6ad5f5642be5d8e9a961b579c156b6ba6c98b090d6ad255a54f)
(k 8 13 0xb547460d093cc5e49285344b126618545250d52d424cc35644d41fa64aa215158c4e94a0fd2a249986a78272af8aca6a544d5424e901aaa8a9e5c8be860d350a3544d54242c62586a8a324cc3394186b180b117a6888722d5f29ed580c95b52552c2a268a9e03256d49484a96192a78aec181a2af8b186353cf91925d9d61b215130c53cf3374a700d18aee7b0633abe1ca43458ce90619d2ac862dc32d228c324629d6186424e95456f0cd0b79860b9495630355594fc1aa2859103556958c1025eadec5aa2849ca0d1926af861ade2a24fd0903f48b24a5c83f46aaa2534c3151425633a424a9e858c9d534eb6dcb7))))
(br 121
(k 8 11 0x21229e648a78bba4a1652950933459c5bd3b16711d2ba4396a18a55c60c30643869d8315d6f59d4f3742ee8683356105aab28689280d6bb90e2dcb579c930a790e2765bade698d5833e2b936c1826c7eb062da57c7eade30609126492828cc5424931dc096d381fa0db4ed584d81b346c192ebb85dc5733612218a5189774c0aed983f41b5dc11d2122bb663785e4c896515d4f60c34e378cd89d83729eeb89db4e2badeb38066b6a23876026d5f68d5969dd355cd5)
(k 8 14 0xce1772aeaf8fd2f442466992026d5f1fa33aee2deb38e98af976ab9aa0444ab4749b16115716eaf99a7c8669ba27629e2a2b79561254ecb702acfb334f915712510d0fd2754f2942ae7d8a8a4a6687e8afab215753d512e4c904b819d7710c58c28d771091562b2544a359c276928a882358d565092dc5760c069b4e2bace24a2b2848bb8365bade0a318c2be3b8675dc34c62ace07d8b926d5f13b54462aae5d9aa7485b829eb3b06558544ab0aea765bade11162c24a88ade5e82ceb79f6494f905197615160c571260d31dc06f28c0fb0bca331a46ada176af8cebb8a882aca6b2257c0de51aa24686c9a6b3809e4d96357c694c88d3936544afbce0a89f66684ec570de1f6319365daae13b544ac884aba2126c847884aba12e4d8d906f28c2764d88495d2ac518849b2b78ae1394ec68855c790712350924cb7354e5))))
(br 91
(br 151
(br 117
(k 8 14 0x1722de13a849421721372b45c9d27289b8928b5584cd051ced8a3b0e56ac215f0848e6234bd2b4534a14dc424b936449416a74a6a0b959c2b2a8942849920a13842a228e147474a68f2b08a6a6e7098a13d51c15a0f2628e6b08b9056aae5353736428e1593145e53504593a84aa2b780ad624b8a12a894d4dcc91dc2044254709b96a668a38314790499471e42de51c7d1d2c08e6b08929092e40c52f55729a302425474dcd90a3865d5f62cb90748a107e98a2b8c885ea8884a8eb78116a8ade29a50862c35a3ca12a894d315373249b0a6ac655c5dd471510c3aa230ea6ac655c1d2c3a8eb0859d3d0c90af0c50bdab0c32355118751d6f0c39572ce0c51e42f46189923450adea89472e4cb19717607f2b45c8f229a2945bcad2341fc5d9c209ba9a11a4c98610230c2046194226a564b5384c503f8b0976b385daae0135456f32c68c9281d216986468b53348f)
(br 97
(br 112
(k 8 14 0x5641875847e86aada9aaae1122ec3f826edf8478ead494ea88a88d1ac2a382b2a39aa0478a25d8b1866aae539475845342c29e94d1441fda34dc564316aca7a2aea8aded280fe5c92a35455c7e9162ae564a68534951aa0b7b2a2e4b32755170c6cb220a6a6e75c510b08fe11d655472e41975ecd5826c1b14ec5aa22d69eadeb48ac8315f71724dc1166293aa8868cc5a6e4354d32423c0c52ed391614d5571390e94f559062ab2a396a137544ab8145372ec2da2f7058a22b25c8665592ae545a351c28eac8af84e8af5653d0274092124d5c30a96a5515bca1)
(k 8 13 0x1594f45c8b294d4dc26a51c335514245c426e4989b976ab8b884d48b14aafaa21211766a82ed875854d58c0cd5c458d4d2345bd8b07510e28ea6882163534c509e8534d924c11e668fe3a82e4869b2324510cd21d5f04090d36499564e917715f65c4982648f2ec2b24c85fd5965461c21ad9afe2c54d51c05c8416844d57555c4f4996e42fa9c8b6a6a51c51c9aab2ca82dabea721395b5350b6a72ac8aca7aaf8c58b4858ab21761fd635f49ba9a3c8ac89a947135544062a8e4784c966848b7a6aacb2a16d4d41b55f53956418a31647a12a8abe2c62fa2f686ada21a4dd7f023dbf18757c9362d4d234e5))
(k 7 11 0x7a892821ab7925564b91773342b27c9ea15125cb782bd51355093945ac9289eac60b49573546ca4a2d4cd1513062ad093a41766a8b096f08c2de55d0d21c5782dea88b1a9ab485d8990bb0a733479192abb6a172434144b483f8910e55a4292ac534c9624366ab85a4a761c1770dc4344895eb48a888b55cd151c28e56577053a7e0f24590926c136284d514d2ad63364e1)))
(br 159
(br 121
(k 8 11 0x2123240fe3e82b2d1a8e5a9250ac94a8499a0a39463c8519422de5845848f2d45dc2de5dcaf1fca39960810fa4247915905dd47565612d4cd0a68d98aec485aaee649c21262765dc1c29e8e96c47f0494af5b42e4b7a3a5dc28eb3a767e85785dccb8fe24c5dc5653b5bc5f0a3b6604fab2b7a764796a69826d7715904d8be65d770c4ab29dade04f16f366c19361c2334b08cbadebb95610608c2cc9b1591595bd3b0cb8ae4f8ae9091114945f2e4d9)
(k 8 14 0x1091ca086aae4c91d3842fe29d9b0acade51d930b68aca1a5d8b695951d83043aaeed9360913942eca382ce68a8e7e8b594719b3deb38fe7095e08690e334e5077cd3aae635593845241722ecb7ad6425593a57707486c9c26a8a7159074956cc81e45ddd3385611fc4f41c21d215e709561c26ab1a2ce704c4997365595bd630f5012a2888172c2b21eb6a575911427081ca2e5750bd4f4f51612ee2ba5884e8b58ca2853d384748334e51ea0ca1b55acaeb221022eeae94270b1a3f84f48f062d671f44748f29c51cae94215929cb79373d4384e92d42f24e4f50a69d22a20b129ca3a9ab382e4d50af0a762cb19629e9c27e81aa5343550d385590f50e11e43d414224ce117d8b06a9c21c23cac69e8e9364d3))
(br 117
(k 8 12 0x2ce51c59d513f4c90d90385f3364bb0e118a1d26ca8e29a2ae708534e131430ea685354955ccd23c32429a649760aea9a64a8e5780cd5947c87d99274a922760e55ede737ea683ece9193584574214b0b2aa6a8e3fafe057a42648325674949e8b08b0a7aa381d27098a136584cd04d84d9f67e85d49b21292992a8859d7b1912ea9a8c896705c45f66d75545575bc0cd384534c913c3a45a95d2123342d4849920cbade2ec3989375c65c8730c5f0b39c219125421ce530c6691e015aca916749f229a29a9e8b1aea08f2ec0cc7f3a4c314d0b92f455c356c0ac27c99a0cd13c4d47f1513f419aca8c4b02a6818a335c11632244f55cc93ed5f)
(br 105
(k 8 13 0x212748508c391e7a851c6317628e5583f4e11473d48f0930fd2ec186bb98756c5f2bc624b88334e516319a1aa849d23d5490b3b1620f30c23d8b2ce7a8b3829de71bb6ad694ed4d06191e276278ae8a11d229c5988493b23df30d09772763f8af59d475fc2ceae94709d91e1a35c5cf1895740c3385810ae9629da8e9e8424e90fd17a0e91fc7e91270aa2b7816a22458c299a3284e10bb9427a89e2ee3869d9631fc0fd284e107d09510e509ea5783a53b039b7e1fce12cc32e05aade0db564396715b19778c59dcf76c2c63f89eade29ae7b7e05ecbb19dd702ec7f78c8730c5f0cd0d5424424e9084ace1515bc30c7f3a458430d354f4e107c87c82ec687c90a424f523d5f)
(k 8 14 0x27ab18295651f2534484c50a3284f504c93b2ec5a5471f315721d5f10937614d1392c55f6448d0478b31fc4d49eade19a2c6ba8495634f55f1e4e50aba1230e55d3b04edf31fc2c63f8ee2ae53455d9717b51c5f1571574ec1fc4ed5758c8f5fc15723d09058c8b1fc42408d1fdbf07f65d630cdf303f99758c65d5721c2ec17c6775d5f033551424545630cd1920e623dd71c315117ca34ed6f3a45341fc5456f0a12bca30b08fe324346b48c9534cd0668bb53410e3fabe0cd5456f3a4222b782ec6f19c28caf0dd8fe0de2bc3fad21955bca315f3647918713a2bcb54f4e10c302344ea928485a85bc9f28d3b3544ec4ec7f084aa2b782e29e9490b455d3b2ee4255f3342ae0f96d45699a0492ec594af8fe61ac62722f49a8ab8a391e5bc16c4895757cd542427a16f1fce930c15713d5f3553b394fb)))))
(br 87
(br 155
(br 117
(k 8 13 0x27aa892515f01e59524d514bcd105c8a890697828da505da5eaf80a320c814bc0a320d2f0f55110d0a22d42649c81ec971065cafa13aa69fa688dd2f40b7b163152f234494fb03c9320588f24798a6882752f374c31672ba3121a230c795a40d123d3d4e416206eb2aa8851c83535671673362d2588164b56253d344fd1712720d157d3d068ad2a686280576556f17651c7914720cd10509322de47986a8a5e708b38499ab15151ca3031284ace2de2deba96728d5149410eb385dd6716229890890926bf85bd931510a6b2643ace0628aea6962066d9515d5114f6ed211ec5bc4d462d6553c6ad4d0c7a9e31e21c32666d9515d6f5440bf8c6d5aba2cea6859cd129ea8a8e519fa1712ea9a9470bd063d4f1ec494688a67e8374438b22841727e8dd1ac9903022392630c6b1812124395a0b8a12b3815d8b5bc62d4f28d510991865441a2328815a54d4bcc9)
(br 105
(k 8 10 0xadaee0fd5dc5f0a4aee3584389f2eea78499ab2b629c356a787aab635b1e09dade58d3d1691fa2b46a99a1ea1c21f2c68fe28e5bc3554f5a467024a7c8fe7287c9ea2ce2cec79470ae0b544429cd59473f4873845364c06a8ae0991acc31b40cd2b4c31fce503e4994e43343e53d4947e9ea061a7a88827a1bad22d4d50575f527e9e828e53962498588cd09927e31244a7a2b9fa70afe15630c494a79091b4186668fe0b4b46132c6a9a2120873f43348d5941329293930cbd062d694f4a79393e4f50d51612ac16a6a8ae2724a89c90e1fa0d55a54d33430c3f8c496a1892d53905e96a6a84e8b505ab12468d53f53d3848f)
(k 7 12 0x67374051aa2888f53744e45a54d08f28ed984784789791a3689792219f4e421d2514d4bc7f57c2226692f122212344dd884a5eb4856ca391a18b53c9d8fe51aa204256f5452f4d4e50adb1e0bfb8667d915741623fad20cf97f5cc518af91e9ea721690bf88f2d46b1469e85a8a1334d502d2ddaa2668146a8ade58d3d44416f57d3d0589615a54d16f062d6f70c9114616f62d695452f384c3)))
(br 117
(k 8 12 0x22c85314544708708c505710e5a8d626c28efd98b20cd10325511dcbb8212648d15456708499227a05708ee38caacea89a2a3ade14f32c3d430c9734438452c30c97345610c30d121d6f0b79c218a624385612de658544f905ab065bce13456723c52c356c5a9e0648d662d5f0cb1512966891e43832c234c5584192a8ade3b83b8b7ab20d117525d8b53d770324be96158d4d02b98a0d6648312ef8b2126c89a20cb1a24386885186b324575bc38a1c2c89a2068b12709bab0aa2b38e199d2ce15171c1a2a8ace0ae0eee198ab085656d16105c50971d5167411c3b98a2b232a6fcd1159425675bd4727452c17a688cb192a7826cc91dc0eea58ef860d7915c1924bb16a7aee15953c1922b9090bd5842de6583f479324f35456706489e8b0aa268ace2a2564c551cb9)
(br 121
(k 8 13 0x2842c2ac96a28e1472cd6142428e478284a74342de848da14743413a53ade488a38fe658a69512de27e306b08ee29e161655092a25354704d93a0c381b8851e54d5a50d05ab0e28e2d5c316723c544474a6ad23cac20855456f29cc504ca1a10951d6d0a79562ce29d8b0b4a121fa53adea8935006e6256929d0d534c911d1510d6a965458729c21c070adecaab2a38ac94e5a8ac851d595d41924e8a3956a8a9e6e88481cc71ca78aec18ee018a84a4ab08bc9095653f07752c6d4c1a9ebb86d55114f27e0b371c4baa205c88f1cf2cc815456f15c2d22e49098b57c16637eda8ae1664baa249ace070ab25a85fcc983862389b22c18a3cb66a6ad21592d262870d8359d5153c1735b49b1932fa6282f430eda9671b56918f17d60ca35450951cd5)
(k 8 13 0x53cb798359c53caca8e092ade559f219a2ce51d510974d4d5394136368319223661765bc6d0bb2448714b29e29e3baee0ae1aa73cd2b1a29eb485bc7f16f15c3f0b787f2648483f85350d2ec87051aa22bb122b21635854d5cd67018ca32742ce518169154c4ace4691eb08da8a6b128694e21a19b5b4ca9a253c2de438a78fe1a251b6229ecf815c479ab53c21aa69a2b4a8e708156468a782de538ab1aac3aa22a2a39fa6e8a68468c51b411a3b86b12648862c17c3badea58aca9ebb811aac811ab4a1aa6ada17d564c51871592dab7aa2a39ca0af9325bc1ad4f16f176478434354bb0992a2b7abe3b811e5085308f1ac910a69511acfd29d871390c5a72acaee0a6afeb080a16cc6b3545350d059a3a535615a4169585875444f4a88b6ab20b33545649910d32c1b5bd47384c3))))
(br 121
(k 5 8 0x2acb794b2cec59b2084916518dd21c3d453c5cc9b36413d1e4d914b2de24413c6547f55c9d384cb)
(br 97
(br 112
(br 76
(k 8 12 0x4682a284bb0218d619c55cacb2e1592357b03b9462a40eeacb7e2482a46708d0f2518ea18b77428da902cc672745d84e946c7aa21f8248434732840a158d0d2ec434a301acdd1d406b025c30a363d512744f054ac64241ba1ba86ab211a28c54b52248468c91ba3a8275a509d32426ec591a375511fc0fd1e44348d2a41ba1ba24a6e2e48694610914d1e4950a6a1a469b20b307ae18598b90a31ac0a375561181316a8adec785657b1595bd0d2745f)
(k 8 13 0x5ccb18fe212275e50a6a6e5859d09513a3257904e9fa09d09d1e4670fe026dbf4dd515bca30d90b183584f0cec3a9a13aa89fa0432ac4e91e0a89024e81375443b1511adcf19c3f832a9baa2b79460ab1607f2740fe6682f47f274cb15135229a868a88a121a4e8ac99a4782849d086ab28484dc62d6f6fd5128cc504eaa2063c7eadaa8b4e5c858d4d16354439ea8b2e15129a7eb0ec5813a5185183d70c28da90519021fa7dc9d028dd30ec3d91ec7aa2b7817c358bd28c6581e4a30f462c6e8518a887e3cb1e03c91e668a908f28da95851d))
(k 6 10 0x27a4c8b909e9322f6a6a6e0bd8d64d828499314534fd2ac15962c2756d2344e4c587d26c2722725d4a7a6a3249d00fabaa9e9aa1a13952c132c396d544ab3f4dd))
(k 7 11 0x53cf91ba0a38b1b12b391a5bc59c55da50315a559c8d062b3a2ae15c4c8c559cdd018cc526c26a6490eb793a06291a3f9470910feb98a78871224e8428628fe13c6684f49918a3c9b25585a58704eab2b78364b4b0e5bda114d15713a38e26ca31b2ac93227e4d453414271c534793643758c51c9a94d26cc5434e1))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x20050300000000000000000000000000000000, 0x40000000000000000000000000000000421a8000080000000000000000000000000000) :=
  (br 155
(br 157
(br 168
(br 111
(br 158
(k 6 10 0x654c35bc5bc09130d6f6b40feaf85f45092218b30ca35bc8f6c46acb186a8b919ab79fa13518968d7d02fc9119a558b79866eaf61953129a8528b7b127c8be9a91f208d2e58961557)
(k 8 14 0x62c1ba48b621babdade14ab485a45a4fd17d165b91712d2d18a487e9926e87e9690b49fa1492d246829c51ad25585ad185589d0792dc9b1bad699a2f63f4324618895a419d5bd7b0895a4bf030d7b1fae083f56369ccd02ddaf5ec35ebdad21696dd5b0a78c62fa348a483f5b16749d0ceb2a35a3f5b12dd6f28d8306198356c10a4e84e9bab785c42fa1ba224910c328c4d5bdad0cd23db105f9d757c2faeb9ad5bc674be8dd5c57b18109f1f2ef8b88f926a3985b85f56f30dd717d6ed57070a9a2141466687c9ad535a3061b5a6ead27485ed7103756f6b42acfd62c35a66af236a2d2c58d6af2be828c4d99a1920b9324c53f419ab48c9375850628c93f430a7eabe06eb5ad886ead23127eade1a70c55c5830c32f2372375955bd7b6752f))
(k 8 14 0xb483757135218a2dec5b1e708204a1166192bc9c60a319a4bc8f15727c08d63c8f01bd6961c7e42e2dd91aab93e74a0e0384fd4f4749a62e208f3a56f097ade0469c20c66eaded89222f22b614f14f1a4e914f385c35c40636c4dd06f074b629a8d21953626e93ab79461461a33846e99a1ba3852f0f58319badd8d18dd61ce95a4c304f4fd0e95a57f0b794e1fa5c461d6953d2f15b14f306b79467195e12f30c0cd3242544bca3284c338411e468fb0234c930c6f055cb78e6146e286f571062b7abe91a61a6a7487492f12f5e45389e86a9d27d9c65b81561564586f53c14f4bd690caa5eb794e0c58d615262ade195020b2a31b866b4164a55a4c3394066a5e2c86f5e4674a7897af24c86684b942539c613a6241229a95a2ae15abc9320668d6e585e43e5cd654ad53c2946984895e26a2ae6e89a8469ba00b761ca2ae32ab7a6a5b8235690ad91aab8628591692349161cc33a4bf))
(br 166
(k 8 12 0x37a61c1be5283e42b89f79cbb99a5f80b7334709bec8ace32230eb386086f8bf1913343144e9d2de83a5b50a71c6cd8f91912cedfb0eb8839e619c21f2bdaf2ab80cd5fd8715e06695ed58d30b161cdf6b45fc0b76b583066b5ac38d337deb0699be09f37dbf0669be1be628234df38459c0b1335911c2bf9a6d6827ccd0335915fcd33e5b31770fb7cc2fedf98317f24a53df314f1d259e053941cd5fdad0e50fb2dc70aee09f34cf96ada50e90d11f20b751dad37c38437dab34c1a230cbf0314e92cea3826c6f0b76b47cb566f9ca0df6541bed1977385875ed69)
(br 164
(k 8 12 0x17f1be3920c299a6f824452b3a33a6697ecf8664d59be9eabe02759d37d9f0cd31218d0c59e52958937dbf0cd6c53d0c18335a56b58553d6f0718bd9d25b87e867c7f1fa3989e9122d4af18930a0c4b3abd8468dd6346143758d67cb10528dd674e91950fd2bc5ecc30bd9aa488bdae2182195244d509ab5a61b1a9e8af8bdb2a2f6b89850fd07e6fcaf86fd9f2ac5b852986c699a6fac60fd6a435aed8bd94666837cfd1620df15a5297e0fd6eccd6342f23f4f294a6a45c4d699ace838c2f6ce9d2568bd83a4df0589225f98a1d22fcd337434c316dd8a7b26d295f19d5eccd65569)
(k 8 13 0x5f4df05bac6d28634df1caaf818d37dab59c31a6fb3e1c60c0b1a469be3a58956c3941caaf8bd872abeee99a0629b537c72a5e17e2bce95f54f02fc13a5fafed6ade0af37c5f4e919f0b70df9be4eb5a5f82bcbe9d2b1ab61be2f6a7837dbd55c29e52830d4f2ae6f97e33a17e37c708af3741b12c6ad8cd9872c6ab986be9d2b8a6a06fb321d16c5895bc6c43327bc68b62d58ccac6058b3ecc870b12bdabe312ab84d86559173c655990d30718bf13537c991891996541c23f89a8e128c3a4b56c4af56c19f3e66f9a60b52bc5f83658d0b56c4b773c1bf634cd32accabeb782d4af0dfa6a6f837d2f0294df3e59d57d635c43865ecdf0c30fd37c34c718bf0e92dc3847e830ef795ec49beb7ab601ba3a5896f49d0d918b624c15bc0d92dcc10e161d670588df95b30cdf58d576053d))))
(br 167
(br 151
(br 154
(k 7 13 0xfd24c8b0b52acd53bc185544a11d22fa1aa7eaf2718302b19750c527467c8d067d7565c7d5f40af8f664af27e9be15a1ca38cbd0509be7e94a05aac25e80a313ebc9926f8b298e7e836aa88b08a21d24f98e6e9c21ca1d26e80dd6d5513847498e1d21fa17a558638fd2fd7938c28c7e8648a31793f5750fd58cdf2bc0e9595ad0e137a5e8bc81f46f07d704e909933218a749ca0a360cdf5f40fac58a118a050ae2d48e18bb584e9374c3)
(br 168
(k 8 13 0x6286e9c212214b002dd9875a4e90c50b291a1766eb1631606eb2a5958b6a4774d6b1e7094e0cd7042fa64af21d20c1354a12bce30668a10a519a16916429c6b30d8b0c3314e5046d8570418c1226a8a50319165c8d60ab334595e4e30568b099a1866eb2a18b0e500430d87334244669bab288d8e09d530e61afa7497e0c917d1cf2f4a138c33462c54986748b89dd1716a414e668c2942074812e19a9375952ca7098e0fd0fa6a87185a44eb5a3f4d529409d714609aa3062d217d1ac7f2ace530c2f4e13bc1462f67847797217b60cc35f418e4184181b6cc142648f60fe0bf1fcc18a2142709863ce32ed883f9475ec0a46d57d5a4ab33428c3a46d4c933462ca38d1b062eacb9866e84082847b324324e13f4df)
(k 7 12 0x38caf8ef06c8f93156118114a11e314654e90c51715ec2fc37dd713eafbba668af874872b021ca2f59530d7d5a437aca97d005a986778df73d796541567785e4ef30c57afab1870838cbd3f4ba8c086a8bc9c61626f972beabe0e16141c20fa0549de3e8b5385cd2f4384fd6546a42f47eb2a0ab17ad499530d7d5a539)))
(br 163
(k 8 14 0x478478a3314e50a6b06169534cd3842ca1bacaaa24d44d54d3a41ec1aa628b91c2518544ba98a1aa7495e17a29238aa8b5a051b76b4a9a619de1f63bc374618314e1b2a5d4cd3a428c3147d9ba2d2594c19c21ba0a13346e86e812e186eb521bab2830cdd0c330266aea74aa21b23845bc5bca32ea6e82eacb9ba74a6a18328c6682d2529f6364ef0cd3842ac7083397530c326c08c9142579d2a698e1ba3f457c5599a1461fa1ba3f4a35d4374e9031c7e9f5154518f60519f6d69652ac32a7498666aa22ea18a3a4619ba1aa0c95d4b103ecb95d49f3f53502f6b49716b4b29921812d2d186485098a5786299a588314c90c51650c5142d6992528e10bd8336cc3d99a4f85a5ad2ca558794a11351de19156d7b3a42d2668a1314c3534df)
(br 175
(k 8 12 0x3851b05d4c5a366e83a4d53bc3a41d26aa367195e0e911ee785887099a0cd5d46c9d2bf8748d5aea8d98e0e959426674aee0b90af1ace30af14a7487e23c1d2588a89aa8d97e0d198e3d819a684e90cd394bf23c544b18e9af68d8cf9db1121a2244ca860c6b6047083547d0bf234b95f45d4604f9162a68cb831d5129ae08a8b4e2d235436565494cd37cab0535810b95f4df0c70a6bc63e4df3341c68d97e17d29a6f8bf03828daf6a699ac8835624b0489e0de495a15a4534cc91b5ec2f6be837c7d75d513a42f6be838c6fa6a7e82f29a9fa1be38d4d29424a6384947b17b2acdf3343bed5838dab46c67c705ab0cf8f62ada337caf5d49f)
(br 97
(br 187
(k 7 9 0x6eaea9a9b232e0dd5d5353a413a9a84e8a1534e10dd9493a4146728a69d26285bce94d42fa52d350cd0e923450a9a7095e09a8d65e4302344a3314e50525a128c30ea698a14a2ded6a6a7497e0c72f60e96f56f0a173c7b03fb760e579c284c75ec4d4a6b9e03849d4d492b5a5f56f28cef)
(k 8 15 0xbe87f5a451aa20a58d229629dbb30ea8aca1d219a70a9a1d22b6296f19465fd351350b0837ecaad25ec585a53154d1bf15729c5e55b4d4e503769995b3154d1bf1bf2b6b8aa23766fc6ecabab69a9d25f85f5512ca06778c0fe0fe43946dd832e2ece95f5574d43ec5f8e1056ce92342aead97e72a9a7780c5335755243463745f4690ef17b37c9d28c81c6ec8737e63aa229215e1d2d886e9b10dd70c386748ef1be349460de1c36ec8731d515943945783798e1ba6b41de11a57afa6841bab896f274545610beb421ca4eaeaf19460d916f28cbf0b790e63b761b21632de488b52bc63afe14637428ce086ebae2b9be9a8bd9750639de30e5d57b17b09a9d23bd7582c6b1351de31ebdb7a06f5eda353583))
(k 0 0 0x0)))))
(br 112
(br 187
(k 7 10 0xb280c330eccb3ab0ade2e204eb5a61af2a5859d5b063aca2d20bcb1e1975e5a95a57d0bcafa3756530d4b4e44cc4f814e344af34c3bc1a2349262664f98ea38334b38e931c31ca11b30f2334749a65b861cef0c51813a4af03a58727c18aad862ad2579920a7334749a61cf67cbd8698ef15e236d297b5a4a130d4d)
(br 177
(k 7 11 0x13556c27a244b48fd37d5105e4af52ca89860df54437c5c46886c8ab37cd54f55f077af22e2585571952ca0c35954b4e4186c095f4f4102624a70c08e61bafc88d07f176ee8468375955a429d576a4c3059b6e6bcd59832d227aab8408cd189185164c93f4df5452f)
(br 197
(k 8 14 0x37ca684f4b286ea6a11e3bc362b795e2c85791a1714f4a594ea88b293529605197677ae620e3bd57534005f28c57674d48e6b785786a56f37c8d54416a478a8835946778b48a69a3594af52d8330c0df9ba61aca4d43f49a93d55c09b2aca709e8fd2dc6488d0c18a759c0d6625a918910252ade559be19215e31cdd02bcdd70c5bcb89650f42bd8f164374ee86eb8619232a508579bad48e616f5c4b28595571bf2cab7b520ab16974d6f16555d8f29c5c41716a4c7adec28e68dd5948d30d514bc4bc4f4b5059d655342fa63a7a68809ea5e2590626cb70ce88d097b3a52aa22ca1693348d53434c9f9514f4ab37d5f)
(k 8 13 0x2fa4695e9e89eaae1d217b5c53d5441de5d9330c8907325570748749de468314af3255b534534534c916a0d18bcb865182cad4ade638778df5ed5118f2e618a1462dc9515e64868caf1a70254a36f42bda31bcdf2354d30d8313902ad832ce6faa204f9be668e09d2a6abe00c95bd9d30d8306cdbf37d6754417b30d690c90cead266b2206c96923464986c185a42c261bd24a8b4ae274a9a0df17a345612ce191189734c32cebd8618cdb461d2ca9675bd3d51c55c0af37d6706249d2d5574f45e4d28790669be468bc8a705bd9d274254cd30c0c76749d0e933426cfd37cc95452f))))
(br 177
(br 97
(k 8 12 0x1252969e837cb53f26a431a3e99aa4951037c9b1521221be5a96e0d491ac69dea48495695456505aafe0b56ecef05a9d23946c96e2a217b1bc16acfb8205296a9eb1aa49be9a84d477a96060d7f16e72816e0fa15c1619ca52ea7495e0a13528387496e77a92bb85e4c1a6a39453819f58462569495833bc2e2498bb1ca26a538135265bf1fcdf06897677aae19506d60dcd0df774528498bb1af19d61d836a419d32a3e86e92e748df844b066f8375953ae0a72ac5f48d14461c6b395690a71de37d575452f)
(k 7 11 0x7eaa29a97704f4d13bc13d69c8d9de1754f4df2ac272ab9510d10d12ea1aaa89be9e96eaf82646896e296544ab0bc9562a2578345572dc4d41923d89a926ab95129ce30d103c966285750718961352646fc71abe3d86355c60c69c9eaae0ab354624c93f55137d2f0a483649b5c4df2ee11b18d292306a882e25f48d69d3d37cab05a9d215a7d8ab9512924f4df2dd5f15114e034452ae2afa7a0b71564091b544df4bccd))
(k 7 11 0x5841c61ca61ad2a580f24985f91a618e31ba0b29bd169674e92dc7509fb663f42bc4f861acacb90e04fcbf2dce91a20bb2dcfb57d4906197e3ec1a65b81ac1026898a5f9867284f94702297e0228e65fa660be266579f65b834db30468999872fcb71a6d2834ec393e0b88f2d68b494a604bf5ecc33a415e5e89f38d4d)))))
(br 125
(br 119
(br 97
(br 106
(k 7 10 0x58cb715931d4929616f049ab267ad611e28d8f55c69433c4514927430ea496921c31c27421d7515108771d8328c5253d4746942f58f0c1a9643ab2a3817aaca8e0b95b40f2b6a4a0bd65c28dad5654b02945faf239a4e82349d09f284875b42dd6352577055cbf17752c9d074ad655cb503b8875dc10ec883b8564672f443b4aa394617a2ac5e43222893a5184e85ac672842daf48b58d624826c6b6d48731d4f)
(k 8 13 0xae857a9a2d4774e18a8a9e56852437e63a7ab5818ea5afe1bf5356b5dc52c23d590588e95fc5dd6b0b6ae2534645a7125a91a7087175087575a731c19c80c8f5bca11595454734c29cb785d86996a47847821ca15446998e1520da699720b1adea58b91562d42b2b78b934cc504aac663c51d6f07d2e416aa39560ee1ec2b2ab94723cc7304cf1770ccb9e13a2f44784e946dda8e28e1722758f55c5dc2de9ea8e09d524a6892df82944a85289569465139139145910b0a9ab48a696104ea922ea62cb0a9ad289c89c8a2c88b0ad219813aa693213a2289c8a68a2c885854d5a4496a418e28d47063a8e8e8bbac65b818ea7a724f453cbc83e8695a409d5b5574e54d5f4d1))
(br 103
(k 8 14 0xd51820509aab6ab21aa9a81692ed7746c63a9a13d2942ba5884192a1620bab693d294c109f0c704cab28d922054aee8d8bb98e4397a988638548b51f42d4a50b1ade0d321cc702444956421c10e5aab24c89e9528d97a0bf2b28d8c73142c42c4870162c8abe53c8731c08f24424a92055c65524bf27a07d27a38852465695591e4b53551d0b28b54d42b53917517e52c9c81aaba87d5b4ae8ad17a9aa9e0fa0a15d4bd4c451c51cba92a1631636454328e53cb117e8e8079734d50d55f416a6aaba3683546d10205a902ccb1a04baf62d5995f41cd58c439aaae8fa04396a51cd547431c25cd32f5592e42de478ae8ad2e407b2beab91e2e42b42a45c8a55d4c734411d28414450aa26389a96309f544b92f4eb)
(br 91
(k 7 9 0x5784ea6230623c2742b85689d51c7b15f2eceb0758ac93d5bc11a628aeaf81ed750eb3a462898982a39be14303c83c96a9eabe16f4f41e57551d1d3444e42ee55d475642b2a494301e5491634f56f07913d2d49357c15628c9b1ab21d47474d5)
(k 8 12 0x871a615e36416a5dd1d34cbd11b11d55c14321c50d77474d3354057962698d55dc23a21d870875dd5f27c13627c315610c52e4df0b934c194b483ace908e88e866d48753448731c31c0b98b5aeeb090e8e9a65e84f8afaba34c10e4d8ac8ac9724f84398ea782d48705a90e5185a8870b50872c55f27c2c42f4930b521cd3058ad2142544ba834cb15a48731d1d3554705383a4af31d6f0d51a20ac9aa1973546890e8e8609690c1644a504e9d25798ea7808d8df60d1d35424cd102d4b935468b2e438a782b216a44b6a66c2d6439626a8438af14d46cd1474c757c1bebd86f9b209e9826f83986f9366ca620a4879116cc9871a95d4d10730df26c1516ddc73b6439aa8e829a528b93642e46446a575474d1063ab22e431c4e860da528d1d35409d31ca50a49a28e8a88a8aba0a8b52564d5474b937d4f51cab))))
(br 111
(br 163
(br 157
(k 8 11 0xac87eaa21a357c187324874755d0649fa15f2c4cd0790ae92a64a3ab482bea7aa20b5b228e8a796757d5d02ce8eb2211e53c2dd6757d5d69cb904fd5955c56461d49574a8861d492a2b48ab8c388eb22aeb4e061c8f5b55708eb2261d5d0c191661c564d35a5c3151059d5f2e42d45185cace8eaba16276c544a30cd56569664d50b6b0659c12ac48c4b86c88b683351d5a5311891853342bac49d22d214f28da560d4919d0dd6ec29e51b061921562c89f3a55115d0bfb36386694b498a57d6d5646442b255b4a35623d5f4f56f)
(br 117
(k 7 10 0x19e5886696e0b733411d25418c5458326cb73249d03f4cd04dabe10e26cfd344b104d81e5bd274cd2dd610544b78ae26cc902be69d3515cc927c191604b6a6a4c42ea57d59334b7016eaf92aae85b99a679720cd16a2949b13e14a4381fa0c59930e2a81924a8b91ec9d2c40b914a3faea544cf0274c90bfb661d8648be4a82745309517cb916615f21c0cd0dccb8c897f17c7b60c9b2dcc7)
(br 167
(br 85
(k 7 12 0x564b685eccd54417c5355914d23419aac91d0cd1724685855926d6d009528da9274459921a9664355752e53564419aa881724bb6669d3561c1755649b1650dd4743345c91a1835649b5b42dec1aa22ea0a53245c9469ab4a0b919a6a85d5b70cd61d6506655d2d234a35575066b96c3b6634a1366aaf6199565834755f)
(k 8 13 0x2eacbb96d98af8b51910cf91eaf972c18c88b116b3066a9462d63068e82ea3989b294d5061c551ccb131c2fe74dcb11b78c5d446c870baab2cf82c51b15f35408ee79c375c5a59f5fdb31350b9159355a505c91eafb0609b4742740cd6957526cb9046d7521ca51aa03357521d5f2c4c70c1ade1752a2c19aa1aab4817258ac21a932535644a31ec15f564c105c9693225183a826cb921d59354026cb921dcb0890b921c544a31ed750b93a4c914d08b61c26c654a6a6ac885656d29a2da564b91593aa3e46cc8b4755f2c49f057cb49628e8cd05451d19ad280cd31d9f5d55f2e42942ea8e8cd08717531d5f3225c9063c60b96acc784bafed998322ccf))
(br 142
(br 77
(k 8 13 0x2e65592e2fe0c62ad7372c36e478545b765c1512e5730c960c5b8c60a70a772d6f2fe15957da3053b56332cb829d6f2a2e5ae62d26f4544af8b7b4a5a48915f2d25a85656f2ba5a59160c7b0c8ade19175c35af614e274334c12a2b98a885f11b2a234a6091e11b1d46695165d832adef19b06f44716a6a84cd972e5831df38610e19757d9902d4c8b32c1bbe16960dc335414e28da30afb5668dcb06a8bec1ade15f2d2c1a363d864453ade04b88e17dd70d6bd8565a917b0ba88eaf99a2eaa8ae61c321c73c6706aaa2334470b49736648d874d735bc5f60cab71c2542eabf9731ec5cc23c2b2cc8bebd95615f2fee58236d58ac97570d7f1ec69cef9732be558d61620c757cd501addf0ce23833b2e2a23348f0b99cf71c5cddf17cab60db3)
(k 8 11 0xc929c2c2a696e1cf2f66385ecb916731d990b55842dd1b33c4d41fcc709a8f227a4a8ac99acc84f489063af6aca360d11aa3c8cd584ab09f09f07e91e638c192e3d8668bdb2e1fa1bc27a688feb38344608ea08e6691e55828d8313226a6786e88d1614d461cfd2ac5f67c14e1984c8588eab5826acd9320d511c4f8c757c7b063af60d15ec470892b2cb82f6af8fe2347eace26a13a7e94e558588d508d962324a70609626389e9590b30b35fc47818c41092539624f82cd7b17317c08ee5897166cb8624d11612e42a27e88d83c6945457373d670c919a1923346910a53956d98e619719715f59c636ac2ea72c39653ac2318cb956b98345730d160c26aba95d1831515cd992e42d4574d10d32e4d5055b068db8e0af8f6d5834d810a71972ac69cd361c59cd4aeab5851846c472ad8367c87))
(br 152
(k 6 7 0x26d7b564335690ac96569cb91572d20e621c27c9b69c1b35ed590d98ceb4b326384f8ab0ab1891ec9b0b10ba956c4819e2aca75b59b67d6f)
(k 8 15 0x1aa0b1584f90162c09f28d8c09695854d0ab0cf0aedb8830f95d42ac730c796930e4197521c5ccc187caea4daa230610eed855834ec297b2ac7318321dc70d399e38e29cab0a721d9f52406449b354797342847d0368c12ac1b2558af9aa3c8b10ab9aa4391a15626cd98b3b3e06ab9a468b557c34c5b85b8d57ac34ed98afb3eb3b22ae82ea5588d5b433c5d4ab5442ce4a9612dc156b681fcab12d9f0af96215f1c45447f17b0bdb8efb967234ab1cc2da58811ab68ea57cd504f17b20c1620b83557565d6d0bd9060254d96455f0d55ec4f05882e65d6d82409eaf85ec6b306b6bee5582adc717b28c3e43e5b30238f617dc760cb726c16757dab1331971a759d5f6cc2ea2c5d1016ad9b9a4cc9b3e5830586091a4545ef1c71a765c1625c8ab29d6d5cc8733559))))))
(br 175
(br 91
(k 8 14 0x8168ca48c8a7a14923666ac618d16d31a46a7206393614d644bd87eda8235490a553481033d7b5351b334334335d914d6041c63b94a19a0c54e4a5302b389eb2e57ab20c902551b324b10529026d44a99a09510e718c897946d7506490ab383c8cd18aaca9a17b16a528ab8f2a484d8718cd1a21366a8c585bd8b2ac1aaacb661fb6a09b3040f45a9a2c4a7a8e84e4b90b513d13d274a509d27a604c73a4644a89490c09c6a699213617b155b5026da353408b5bdab52481334eb05f8fe0ab92a295911672ac116529aa678645c70c8aba0ee6a91d75c69c4585a89eb22c599b2fd6f0fd31a0d11d2cd91d09f35455c3f6d4344564d52042ce2fd9b1a72ce8e81e4b9079244d557427ac68608d11bc59cac93d2158938d3b)
(br 103
(k 7 13 0x1720418e234cb50d32e48f0710b534caf02548b15e5c819a1b46cb8a5747113b1fcab0579c63b85c8374e31a65790eb3858d7f13b2cc3ac9d8c8ac6478b18598d191e9d8ee0b523c8755c29210eac99a26a0831fd8b10e8e82ea9a97229466a9e0b914aba9513acc7)
(k 8 14 0x5bd5700cd354e32cd571ec17e2fa2fd671ac3f823a6482ae3194a6a97e2bce321c04dab25c9aa29e64872d1d16f1c69d82e4648d638c8761c0a553c438e932453c474608e613a759626393e071d1d29ee5853dcb10d8306d0c95744685f9fa7182664d89991a5c86253d34453cc90b9a7a1332c62e6aca7aeb8b9335970c587f65c272578aca9ec1860c4757b53d330a6a3a2661a729e8e8b21834743f14f276276668c1a3ae282665895e4755d1c40d65c8998e309fab23e46b3342662c97e468f998b099a3ab989c9752a2d98fe43ace14913d38a1fc4dab21651ad4f33405fb06a49fa0a5091334bf04caea6e821c9d3447f06686084493a5f89eaea688a526d1d31cab)))
(br 157
(k 8 13 0x6442b2d282d4d31fac8b4e5380a89566694eb58ae9515bd870c1ada57427c16d2ad830fd38c8761d4f0fd0c1962b682da1a22046c9fac59560d31fab187e8b690a6356938d4d070d8d2de468162f4856264334af2dc62c31ac597216a579a619e2dc634d297d2e42dc679aa62ab23161a2578614f290a6351d06d0b52bcd319134e0cf3ea6859173ca7ada05c96e3125a4d50a73251d3f55d59c38c5456f0588a35bc5bdd715c1920dd3241fade5386a8aedf8718b30b10669c66494ec782fc4737e0c528c2da4e8c12a25fade3785f45c8fe1512fce305449a97226a719925390e1721365f40c6d38892725c94e2b20ae6a8625910e97949d098b4a624c108113d225515bc1915b4a890a4d44d4544344410ae42b1236e62cd538cb701dcc522c2c69a8c57ac23c5f5632a23f835460963644b733d57)
(k 8 14 0x46ab29c8312d2ab29e842a9a04c59731d4f07e94e26a043b2e3f98ea78a789e94d0baa9a3fada0c9474fd0a799a04a992a6a3aa8ace55ad618a0cbab23680b590ed3ab25396a6980eb725750b292a2fa58b069a8ac9bb13560c17220c71a6a43b2e26a65c334550ab69c54462ab21a74d462b0663a9e0bdb8a3057527a0b92dd9105b896e58162f185bba6c58be8c48d57ed6318c2a275993161047ba6beac63d84d53101f5355d4575592e41e462853aa266ad60b30b70cd5445f0b108b3344b62c19aa89d6cdaae1a556416a57b3616d5ac18ab68dd56539060d592d6d2834cc1ab2bea7a0295b5694b718a18a3586290a34d4d59ccf))))
(br 103
(br 117
(k 8 12 0xa182fc319729a8ce1a25bc286339c613b1fc50c672e5671611c60b113560c2c53b65c58da70a1a6abb9724b813e19b961756ac7b09aaea0f625457ca18d657aee26a11e54b06638ac83db222de9d82e4b766c0bd2e53514916e0e3295355dc4f4534b766c5645ecc8a7a1c6a68bd9b91f29aabeba8b0867c2dc5711ebe98b0479e318c61b4e5c8c7853aee15933e6258f2eefd82a41c4548ba4e5d14ece358c12a64866d7b29e5e8af93b049af65959b3355155c0f2568d10c7b3214e458284cd5456f066aea5645d4a58649629a84a858565335512e4294284cd0528fe1a2548688ce12a2942f466b2e344555d40373341923db6acb8254c96055131d47)
(br 113
(k 8 11 0x2dc529820bd2a40692a4a5305311590b73044c4a92e462c9d850d912763d85ec713542f652818ca750c5aca95dc2eea18b481b4ad3254d262b299a0a95a4152334935ec1221fcaf0a193b5a42ee66af633ace17e2945443f95a2ce1315a5772a411d50d67064c49a86b4aee5790e14333417e5c8cd0baaee43952ab8286375690dd244af0ab88e8c6a18a9304970cd046ca95dc87009f2bc7121d6b20c1925c85c90e2a22a4cd1ec0fe8e8d6850da75956b11d60c236528608af0af1c54326a16d294a95dc6b31d4f)
(br 108
(k 8 13 0x27617750c9d94a05759c18c5485dc9db226992e0da2a46993b29cb915f0498a75dd433341662b4cd0b315a336172c894a1633349dabe3f857d63131020ca73345cab2bb93b50c58c30d754d430c9d830cbf27a988b093d0b2b16192195754c4cd2a55707905f2ee9882e59913d5bd3b0f91591e42764c9754f44a9860b214ac889d89d8e2af85bd3b11627acc8bba36a18192baa625499aa386686694b0b25742e4564a564419ac895d57c7f05cab215f5642b54d335430594cd4c4a91652be172ba85c97e0972e54b4d54f)
(k 8 12 0x69a620594715656723657829cab2366681c4d505d48731d310b110e10e8d82d23c9aa0875251b2d41a64398e8e82a23f98e11b63c1aab591b21cd330c564b785a4690c95bc1eccf8c3664ab050aea2ca30d5131c8d99aa382d4d50c303154b27a8e96a3351b11d19a30c10e8e8c319a8d861aa263aae0589aa2ad1d13530c1e41351e48da3a4389f8ac9354c45a51d2446196a03fa3a30c8731c0551ec872ee16255838813eb58e230c2647b21cc72bc276ed8284474ad544c90629421ed4901c4a131c63c2046385ed4351c712ad593354f))))
(br 99
(br 163
(br 117
(k 8 14 0x30cfd17c4f84f87e8b76646701323357f1fcc306f073d7f66cdd8fe3d832461afe55c064adeca8d2a9ed485eace0a9654cd1ec254668324b912a3d89b2dc550cd07f0a13f4c316e33aea0a13341323f9ba19a5b82845f05649f1c4dd2f4286a783347f11d2557f0308a90dc19a569fada8ca8ca8aa0950c5ad1fa0950c5815bcc95440ae9365a8a91ec5e81ed812de5b8c3050c439923d8b703254d5fcc31fc37421c07b604952dcc91bc37450c5b83585f1ecc927c9d)
(k 8 13 0xb530c2ac25425575095544b7335590a894d1512b4c30a8aca1463d8d504daca558a898666a9e15a18616e155870a95d4cd09e96a0b75d4c9275311912d23544c4669920a23249f09509f4c416f5954f334ab0bd06492a14d254336a43045651b0a694a2364ab5233246dbf17c14d26d4f11e1fccd30cd90ab027da72865593616b67ca790e0a89921921922693e192559361a62d6d7832eed99f7745acedaeaaf8baa9e43a3a15a21c09b4755f15909b5940ce3fa3aa79566682647f0d308106489d1ec325572fe4d8be07e94e4c8ab1fd6f0b6ad65bc1fab5834d6b475af0749322f57f27c1464384393e2d63f8668d126c2ea60c873f54f30cdd))
(k 8 13 0x6fd7b047b4e162bf91b0e326607369cbf91b52c46d430cdcb0cf8cba96e5871b563d80a2529b23a429411e1ed752b25e9c6d9828c511920af2f44382bd6f176519ba04d59f1af34ee190eba88d81724194610665ccf9c321d752b25e9c617209d2c4af3a56b03f94a2366685785794615e1754747f21c34e3f99a6e85d48704aaca354cd0871516fc4f95e7481751fd1d21c668c096b06b334e91b2af95607e92ad48cd0cbb220325912ec873f413521d911fcdd0669523229a9d20a30dfa9a6c8e95ec548a685d5493742542554d364fd05d4bb3746c82b595132534e94d5770d391e0bd29ad484d99a6c89a9d20d92f426cab1350fd09b604dd21c26a748d6192364748648dd1b27e8a2de87497205f15cbb9a70d92a428c3d88f3f56f60cc3))
(k 5 8 0x5dcb3ade9d82f45dc5599aaf85755f19a2ae4d819d5f2e53b364bf)))))
(br 165
(br 151
(br 146
(k 8 11 0x74871ad20c75a42fab09652d418eb2992143324394638e35a5773ac286758ef18d0ef2d5611075a4107324eb545630ba8c5afab085dcd0829d8f774ba99a156bead20a199e156324e31993a4cd0e91debeacaa78156678b497e05f9aab499a16631429cab30ce50628a11972acc33bc0af94a2ad4353c5e4598cf0a932429cab334e3060cc317733cbf0438af20ec186385499a1a25699e649d6b6819ea19d6067986be9de053ccd33ce503babe99e619de0c72f418e5e8cd05c99ab699e75942075ba60c3395c113abe86283955f27457c8d5b433ccd0c30c60c53948f14a3121b2c88c8871b72bcb5a5e97e0c599e2bc14e468c530ce5062d9729ce316d0c730cef2ad59)
(br 167
(br 154
(k 8 12 0x1cb38c3ac970b51b132c75b0e16a0e365db10b91c675aee1830d66a8cb1c608735432ebe9965a85b4870beb06c3956778758b2871abe1795942fa418ab57c9765c2eacb8664b5594b68146b69426a82846738d7717118b5f55733c2cac184385f42e5a725de71a7165664346d887e8eb69d7d60d8703a5652da5c85e45b5832847c9aa38d771752ca1c630ebeae2ab97e02e26cb0e55b320b89c2618cf0ab3bd8b0e55f433c2aef18c614a2eee4855ccf174930d932e559c6538508cc98b5441995c5912740e15dc9d0af0dc50c26acad6871813ab69c25087096a4786c8eb0cb3841712dada9927194a1751b55e55f1912f2b28374970c96d5713f4c7)
(br 172
(k 7 12 0xbb86386ebba5e43757759462c14ed28c7ad2cb838d8f063d692f4314cd23ac597e03bce307189a75b9a5e87599a474a11310daaa2c58c5375750a197b2eecc8bcb221995dc354c52f2cbada2ae1c6638ab8abb8631829da72ae2aee18abbde3c8d38c58c589a638d3aeed6838db707598e31e4bb4e2f6ab91e1de1defd877b660cf3bcc30eb0c13bcb50cf3741de4b85a58f29cab65d7d)
(k 8 11 0x63b32b29c22867181c2d5aee06ea36708e35c460cd38315a52f6c38bb87551b0cf665975a57d0c7aae31e0cf65d7d5a41867e87e8b497a77ae2baa621692be5e8af9ba32e5e4284bcaee0bc97e6a82bc8738c3745098ec1ada03f5636a434ecb9835b4a1031d5f744de82eadcad258da962c19933d5f0af9727185e9d6bc87185e9ba1deb1a62bea7215f3ce508cf0cf0ab38caf0fd32e0eb2fd8316517d5b41c65f9fa43b0e0a31fa3ad83075b066781fa5f9260fd1d65fb06c381aa2e4ab3bc5f45f55f2ca67b2e4b879d8f16565c1de38cfd61ca70beafe5ec0e925da760c36ad3b160c92f2b89650c1ae25943705f5710e15b4a123c2e25085b4eb324a5097064ae20eb69c765a35f5b53f58731d51)))
(br 188
(k 8 13 0x14267833c558c33bd630cf1632f4eb16d16d316d296916d2841bf6358b2d4e1083883afab181c645b721ad30d83053b0eb8adaa88594619920c757cb518d1fa708cc86747c97d2d55f031ca12d4b29c2bb81924e8c39167080a36b4cb9426a8eb1a9192332509c261ada0e11d63bc384a761c3f429cc917d0a75bcb55dd634d42e24e8538c333435abe97a0c36dc0c762ce141c18b38c7094e1c261b2e55872dad06099a13f62c3056f2f58d0d294a2eed6ada0eb80c3acb8b5a3cecb83a4cd7657d2843843e414e6c99a1c23acbd63419e19e618eb3bd7d2d5590c395618a06c94a5f4b51f45f4bd33c2f4648648bd2d43bc7e986758b19571592ae4c83346743e97a5089a9923163161713f56361cab29ce304e94e0d929d8718e2de0cd33c63b16838294d6ada648664b4b3a2725a58d0cc8d68e219a5294e2ae45ada50846cb4b3a3361352e47d634b538531)
(br 195
(k 8 13 0x1435f41d6a1b1a286764790cd06396a708e323c286758638579ba2d4e134402add562cce88eb22ccaca02acc7664e10c18ab6242ee70b3261ada23a5b41c2b688e96d7bc8f0eb16d384a511d1c27eae29a86885ecab39414e559de1c60d939477986b18c58538a106fd6529cab5b4e14e418e70832ceb58c14731ce10c598e718374bd143324eb474057ada62ce131c066956b19c6384fd29c584b1869d650c714eb8b161c22a4648315832e2d49990c59565f4c1a72b6986a8838c61989071b4e5c5a95d413562d7158c32406cb4e659ca3bc2c6c497138cab0cb0c731431d470fd171364639567089c82fd9111a758c18c4956728ef08b384c35b531)
(k 8 15 0x2ae8e8839574c571075a3a58c9caca1d618e1f27591eb080c7384dd5941de5388daae23663b1a0af65c538d687791e63afaac867997018aacade5f8625a533d570e1023ce1694cf1593bd470991312ac2acef0cb8793741de488d92ace507e93a2a22e4c90c59222c66c9562b218b5c5a917163ca1384a719d16d4c40bd15980c8f2846e8778dd6d44b833c23ce16dc2f69414216d284493846e93a0e15b4989926381ba758275993856d07585384e9ba0c760ca13856d4e418e758538f49b531d8b0c90509aa778325f911a758468a73856d5440c73845dd9d0bd17762d7d0eb5d5691ad1de0c921c679d619951c6e85799215e46ccc94270ada98b62618c88e30c319e5f831ceb2d4624dd0af1c20b49c2558dd5b4594709630dd0539c232e61956b6b462ca384b186e829cc3063bbe09d624a7384ab5b5bf4e4d1)))))
(br 103
(br 167
(br 187
(br 110
(k 6 8 0xc546c30c8d9ca0579066a8538af31c2bc4e4a31968d9c213516950c4d4a19320c653b5a15e2d2e5851b06cb86bcaf344e3)
(br 100
(k 5 8 0xe11d6050c6b2bceb1c26382ba70a628d85fd9716d2942f6cc898aea3c8668ab94a60850d3146ce3)
(k 8 13 0x19a19ad697d2da1d626277972061af2314ef35428c47455c6b2625284c5356b4e30eb0cd6b4be85bc3fb321c23acaf0be9de608b295d4fcb90f30619de6098e1c21460a33049faf213f18d433bcd50359c219614a519de8d96a070b4a8e95d0d0b227357d1a13226656d09ab7a0ddade69d9117b6656d2945753f0b48564bd5d5cd37a3761c5665795743625fd9906e5d36ed6f2362ce146e9b4eb687983ad750eb2bc8d8f619a2f24a96d0728da33438c6a8339723eb9a3c86581d64bab25a58f0718ce32c31d670e325df11340ee5c8695bb5a46ed7b08d8e263c79baa0e33948dbce31afacb85e5351a71696ed592921de175564eb2e419a708af0528d230cc131c12619a61831c931ac659c20a55641725ea6277a3611d16a15e32cc338421cae85c97a2b4ef35412e388873565e446ca18de29c4d462d4324c146bc9a5179644cbb9617528cd397f60ce36b4a1)))
(br 175
(k 7 11 0x3f8bf9227181635f46350ceb0a18c620c3d81e4ab1f214368c2faa193e2fa5b4b97442faa1aca1c68e92ecb879823c7b126bf8478ab0bf97d1c44385b4a51a2648d6d3836a2c4f320c5e4574bc84bafaa18f62ad9731c2fac79910eb09c96523ad284e57d63c8f69c19733ee18664e11cad9afaa185c8c73cd67)
(k 8 14 0xbfabacb9574d4236abae2041b2e59d8b5942facb863af623632430c5f831cc32d4ef1bac5b660b929c648a88b2b4a1c4649d616546cdd69c5449a8a8877b762a2bfab23165e56509a93f5d42ca62c98b6e67d7d11d5c426aba88eae21d64c423ab2a86be92ed385a57505aaca5a57d05f5690c55d5590dd0672ad6529c0dd5d45ec9897917b50d7d564286be89aaf2b292ecb8545711515956704d5711795941aa778e3305bd0bc9435f49a965394179286acafa0bf5656546c0dd564c517d3bc725355d55763c0e21d85188e6cc38c54426a47bf6758c61a715928ca113f2d43bc2dad3b5a474352d38d791e196bcaca4bb2e0af2142d4f304b8f6bf819d75182545a731d83)))
(br 163
(k 7 11 0x14d0ad0c526232898ad214d5b42da32898ad2709562ca5a88e93108db2e2e46b4a69315a47cada5098608e9c25a8169474e12d4af0b6a62169384b68b7a6218313d5fd6d0489c28e85ed28478b28ceac2709590b4ade98b1e2b211e306558a15b54d30da30a12ce1663ac26a6e81e4b91426a9c2b682ac5085092a0b392a1f5912d4e14742d429ac88cc83851b332c8b8250867dc106a9bab68284e1644b35655d)
(br 171
(k 8 12 0x1795f5b3062ab2474c30a6af2c58594a6b16172354c366c798798ae814d62d59284c30c74c4ef13138cc112511e0ef1e661b8608f3acd10b90689d6719920ac86aada619de38c3bc549d6508dd5d43341a2b78e306323ceb051ade23c6a9862ee1d63855d24a508719ba7281c28e9a21c20cd1c2508669bb2d5591712ee98af218b2f2778bba6247418b66cb308719b62cbb96a70aba0e52a4394c50e1afe65c65c65c5766c1326e8cb9422f8534a123ce130d1b)
(br 131
(k 8 12 0xbb853858d5f0d55dc156628d3565253349882fd7902d48b2ee69ac616f66c2e4aeaee989de15e316cd8c596357c58c3745ddbf4e42be55a9a6885a85645645f67c1b44c4cd2bc5345656f62d9b16d05caca14d5944b0699662d48762c3556357c18e19a539422fa334b55dd7905c845896c58284950d51e4af0a68a68bec58a695eb3858cb30638e20f6e195ec1839469b3e172b180677dc2f956cb81e4b53458b57c2d40d11c4af31c2d434c571b25caeeae9c20ac97231d3105dcb94c43651d5740b934d59494f3)
(k 8 15 0x5658f18b0c35659b05ab062b2cd8cdbae638fb8494b51426187598b2c653807b29ca13acc5b36cb81d6ec8a556414aacb6e1c23ad9757c38c4c4b905395d2e418e7998669860821d6d65c32c18ca71860e33ac63c0a05c92eb18a6ab20b92f4a70d518e61b5a2c65640519aab790e31cc306d0719822e47d1632f4a765d790a4b426643845c8708de17a5386a8c730dad0c71e60f321c63b3246c5fc3cdbb2eabeb2eae8638eb494a10a30519c26a819643af22c61a23eafa2b43cd5d2e463898a365aaee1590a6af270b1e09897e4396314ed38564af2c62c615eac94e2ca0d3b7ec18b7af2ac816670a8646d5f21d970474af66c4755f59c053b76acaf249405aaba699e62f2574ef15d384b90e11a21de92870aba6a831aac870a9abc870853b7e1de384a15751b5dd3f)))))
(br 119
(br 121
(k 8 12 0x28e4c4a7816aae8618b5156a7861a62cb830cb52624798e147063a9e52853972559b22ee07d3f4c114731417a5a95d05898a2f5250bd06393aae972013a50b2ebbaba0c517d65d775e4c35640b95b57717d087186b6b0e0628bd30d775e44fc6fc2f4a11972f6beaeeaea62698274cb18e18e2ae32ebbb1614e31c61d5705649c93ad6863b2ebbafa16d4d42a2bcab2b798611a0920575975dc8366cc7031d3553c2cac58cbafabb8275792baac9865a831c3162bcc518e83af22be51d5d14739641c98883b16c38658618b51b2538248cb31d4f2ace1)
(k 8 13 0x5dcb5354718bc94f1d65f8d301aa4ba9e29ec383598e8d82f87712e53c354e118ea186983456d0b51a231463b1670a0e558284e10196ae8d12ace15b40e96655d5640ab5b5874c547021ca131c32cc38bf98ea78dd82ad7932c2b2bcade376c38558989b91c21a62ad9730eb794e1bd30e708a78e51aa5f8be8ac9aa50aaec780a329c439a24e8b9051892306929aa0a338407d21ca32ae6a85c4d503e9aa439965a86386381fcc7125a9063a726e45e94d5f4d30e10a71366383f56f55c1575f45656f274274579aa3d80a765c9d05393a3c9c20770fbb064385e18384c6b354a302b9aa5f40916ec5259d35e6aade65942bb87094d0a691e0b48fa29a47b3a1511ecc52ac10e4d5992856d02adf709d7056d29a575590638b6956cc85b5b11590e15b5a35bd3151cc3))
(br 131
(br 121
(br 146
(k 5 7 0x64aca1720508fe5899aac8d905dca1054ada5f99a2da2da2a577324eb)
(br 153
(k 7 11 0x31d495dc5dc2fc57b3e0dd3156f5642ee638d94c42eeb78bb93e0ce0be4e98e18a32451cdd2625642358b0314639970ed8b0df97f65d7d2debb95e70813e4e99609d5fc2b24eade63805488a4e99a13a64ada08d62d352fc32c6e8a68b90a531cc92bceb)
(k 8 13 0x579771512ee759311711495941ba5f9ad0f2d282fceb16c544a49991b23889d4744d4bb83754906984923d61474b5023c5a98a3746ca3a09f1cc31c3c95e7085345a9c23642c22289d374eb29c3ac5f5591594c417d4c4e10669c25581fcd6b1669916013ad6aee989a63ac18e13a648d35fc5dd6f384a716505e9c2525772d5790dd0d32e43642e246857aee69a621b28e8564b695e19b2e298834d7d5642d410e5c8a134d1d67c37e31d990bdb5a18e2bd975f577018edf8febf8172479a632e16a4798eaf8324690c9234af62ce10de93a54417e4c9c318c192be8630e12e40e12744d31dad0c90af2e42d4c765c16a16a7098e3648f3ad5d)))
(k 8 13 0xd1192062d3f2d41a25c8fe1722b6364b523ce134c5f816a529c206493a689d663864816aad9d65f82645a9c21322d4eb31c9f0ac9ca0c5b0e14a34414a2fb0e4e84caa27098e1d211d1fc67c62c62d975742ba3f8ae91efb8ae13d5bc23a688df9975761105a85a9364788e8fefb8e2039e76dbf5758b1fc8b384d32ad5f0989562662664f8312b689f1832bd332ace113114d3440872e42ee438ab664b09c2ae9a605649d2bc2b24e90e999610af0c91ec3244c53327cb93ad47))
(br 99
(br 163
(k 8 13 0x508cd262131324262619a67982be14d30d7f575590186bfaeacb88f4c4e90af0fd09f29d5d19929a9985954d344142bf823c9d70466c9a94d674c3023de730c15eb6a660dd8b35fd99047b7e33250b22aeab226630e4cc9f16f13512499986988618438579860aea662693ecb85fc1024fb466195d0a161cfd04e98618616930da92845a4b523c332b682da584af0f5dd0ab70c332b0b5268a3a0d12bcbf830caf13e29468b3205093a1a253adab7aee7084f89997a06b27c5783457f1fcc31312ba262c38b6aa22ba59c7485b44d4c49d16f0a53cc534a88ccababf95e6486656f0e92fe57c6f0e927c26c7095e5a824c5757b0fe3788eabe1a91520fd724675d42babfaa24f86182945515e32c34abf8ce4fb3215161c0a55b5594cd6f284eb)
(k 8 13 0x1c23a4fb9461c24c46486fc5765d7f0e10158d6378384a123da70a11d21313242fe3391b02f266cb8236438927e94270838410b2e34413e13e51a627e9babb823d910a191b20c17a509c607191ed3871afe46c4b72c1c2a1870936d9865d331ec16238875aea2d45f807f474c938c5b4e1294384d10508c96943ac9716219238c6eb6a7e9262361653359701975f533664c3a862ce8d9c255abe05894213e5f97a0c315f27c0ce4faee50813a5493e5f99a0bb9421065faea2caa88548fd15f2ee3f93a2bcc90afa3609a94a539926c846d6518617d5dc32cb50b38be64830c5f2ad9709f0b11865088d96a479d215d32c618a707b0be07b315ad0dc27432d51236268b294a16d2e4544a73244d4ae8b3b322bc8d96a2be11b69dad0a8ae257dbf13516d4062493330c39a9c8cbab209d6b4295595b412a98ababb85758715d46c6a551474a1384f3))
(k 5 6 0x23aaf84945a99a2ca15e4c88e96a6e81724c9fa11d21cb534cf3))))))
(br 175
(br 95
(br 167
(br 99
(k 7 12 0x14a64896e584288f0af38c5db0639662c5640e961d255a41c6c3aa2d98b39ab03597a1d25db0ec190e1c60e30cc1c6358bb0e312dab72c3a411e2582599271b664f8294e31d22c41aa7491e33e4e4a6a360545b52365e9c619a7486a8b90d5294ef4bc9303451d4bc0c2669d223a2b22258311d4ccdf2ac13e2ca2c4c93ac172e8965062a668e9be066926479813a4f3)
(k 8 13 0xcf9be0eb17618c2e4936acd1a5e0932442c2bc9d668c1b2bab6667824cd5041ab66f8ca9a3176396c1a5e1aa60c1d26a97611d03a4b96cc9d9769793e23a0e53141726aaf23a52f24c970306489566f869d5127217d545b116a0df1c6bc86ad5162cfd0a8b1631632ae691d6ad694bc8761c1d60eb19d7f1e66783f4c519930e62c585ab5a42fa9a9595ec5b4bea7297aee1a723c7983e410d8308e88d60d3313313323462c7f21cab0ab30e1ac2848ea66799be2d21695f5250d5ad22fabdab20468dd6d57d2da9c85a5611853ba6e838c6eb6660cfd0fd475514bd67))
(br 157
(br 111
(k 8 13 0x6a816a319727992e1628382e4b11aa438d604e59b1895ecab2cecc8072826c488108d574ab41d8b15115d0d34f455d5162c3945ed515f5d31fc4e4545a72fa30e05b34d6706cb4e27273c17ace5b9aaad83787c92f0b54f462d9121c1aa4095d18a25e7483983996a316c8b0e16d3141cc4089faba5082ba4d99b23422cb13a5a72dc192f082c46a9367284f58b545575bc0558c591a488544c93ac8761c0d55743753921d6702bad3af2644e18a8b1643aae04093a9782953d13a6a8598ab0529421aa598e6468575671ab2cd1d2dce3)
(k 7 11 0x38ca884955939416e55ce50928dd6145e45a8c3aa2ce83549106491a354b9574e903a4b75bcf34fc1a7544e91513ac1c61226eaa20ab9c6a882f4e34e5792642ae1d6bc874b2aac8b78b89d29e96a0bcadaab85bceb4f4d10644d51c6c38b3872aaeac8354e91c69ea4a978344be8928d12ac0cd2f6b482cc9b565251a26a9ca13a244151334d505c9aaae9161b24c85c809ed38ae93a4fc9f0b919a459aa5a9d2151176d595b11e16a344b93ad07))
(br 142
(br 159
(k 7 11 0x990d116a6685bcb726c6e82e49916a2366e9e60a13542843646a86a8b70d55458b5e48b0bc89b364990f319e3640b7524a1354b50c53d618aea86296e689de09721c7983cc55b6662d8305bb3299862c870c5922838b75bcdf)
(k 8 13 0x5d41aa6cae22eab084c81fabcba66f88386facac18718d993e0c93ada70609c637413e71af24c8c083ada75e418738d9b1b30d6d598359c55c34ed28e6aca468c1b56c59be97aa20b09d6838448d91162f23146c93219136413a3caf2689de1911827c8a516213358416762c7f46c324e32dc11b644b32ce3bc345a518321c09b32460987574304c3aa2c59566fa9a2f21beab862cdf0a116a6aaba1573bc34475a0e1c61ccd39becf86f8cf06aaba5be150df16f41d6560d4904f9c63bc41c798ef18755cb506acc895718b5bceb4bc779a24cc1a24e85994a18321c1acb38c658859c63354266d9838db32ccb70b90c12342cee18c62ce19a4e8b91e42cca511e79818ec1aea122334478372c3ba61e9362cc9876458b5bc136639674ccab37d3d))
(br 117
(k 8 13 0x18e5e8292cf93264a0e15a3a45bc4c89e9b2335070cd0cd1495bc810791b2324e309e89e936748399425c8598458b32340b918ce92c40e632ad5a920b32953d0c099234666a9a7c93a6f96e1921923749916a0a5192b2859d81016e5cb129eb1646862d3d1922ce6e96216a16e6682f6b3a7a5c9f26f9e616e2ba344a88bcaeaab99e1be06e9beaca7216e61c2aed2ab21831cc61d910334b75bdab65429405a5885c8c18ce5e8cf6540c1a72ef85918b644b119eb69a21c62e4063b2a5b58321c2da5649d1672e4632c43065bc9d0d938cb737d3d0c9066db569ccd19503f58127c9caf24c81954f4e919a52821d813241fa5c8cd2dcdf5452f)
(k 8 13 0x11a2ac5b9f26f83166c8a96e4cc855cdf3e53d05bdbf1573e4d396537d490748d15241c6928d15357702da469be9c83166f8bd6340b562cbc9de1aa74869c59cb7234df5753f01aa8395716e6fb161e638c07f4461bb161562dc730f934e4e48737d670999250b737d7b13e2d4e94f45348392f27e074b1a0d92dda30f36553f2d41c630a74a7a535250b705a96e748f34cc2920fea6b7e18d1badface059ac2398399360b326dbf2dc3065581fc23ace102748b32dcf91073222ded38b38699665b9aa1ab5ec55cd38b7af6a893f4bcdf3341334fcf325e156034c572d4999e69f84889c96a97ace0e34bcc72bd59)))))
(br 105
(br 111
(br 142
(k 7 11 0x1470c153451ca6841d470f9534a4b3e1471ac2e47d05ed472e4b3644b114d02ccf95359108f1075340b311e8395627c23c875259f33431427c69c4fb1a2d42dd7b5241ba368b54fc21c704b30b119e62a8eac88385a98b1ac16e41d8b04d90e1c65b9076bc7d0bd9822bc5c8b185bc8761c839472d48f0b709f97b2ad071751995ed472cd3d)
(br 112
(k 7 10 0x192a683cc43a7216511ac5a9ab383ae59d7b2d2a880feae93aa69d202e5bf21c5b4cd82b89b04da8e59b7e5591a0e92dc0b51e5c114d04e96aae9d2a393e2da0284871f58d4fc2dd3b05fc792ceae96d51cd55642cc2ccab1592ba5c89f04f93a1122d45445455d2e48d6242f62e22ba3c96aac9390590871146255d1c94d4b93553d)
(k 8 12 0xe518a06a99f51c9f0c0a8e634b4b223689e9392ce2dc2de9e82dce91aaaea8e5a832e25cab0fd2dd3d02dc8d63408d635994e416767c7357b575470ae97b1672d4d5046b1a2cebd9f29eab25c85bc4797f61c1aa47a8e11e27271ace16e0fd3549704e58d59c870d785886759cab0970b61fc3129e9fa5b966059cab354791d205aa8e5590e47821d8705ecd516a67ace0b61fc59cfd2dc772e456416f4f48f2fea39369d82ce4956953409f635695243223e4a4b62584baa7a0a141c65cab0599025bac627e0ab5343b838cab21d6701fda713f64408f67dd507f2757b2ad070bd98d2ccb70cf0b516e08f185235bf336559d21561623559559d475642ac4f58d0cfab63b85996e27a05baf640ab2b38cc8a8b4e26c27c7c8d523d474eccd)))
(br 119
(k 8 12 0x125092ad267c6d06aa4a638bb8558589e6639472d42a27481facc9623222bab582ad8722c5a9aa9e83025ecc68da3655d04686d41c13d1e4d511a6c916036baa4e58d0b131c4f57b2643ccbb88d08728e6a96aac9720b93545e82c2a194d010e6a96a50a92cf81fa458d12e5912c451c0a13145e9322925aaf217b41c63ad603647d2e450cb11470a38fae68a4b6a5a9aa07186a35838c3521cbd575590b50a4ad61a22925ab3a3e86886a8bd0af0f31ccc896ace83647d17d11a2fac896a345af23c0b50b52bdc717d20ecfade58d434f51d)
(k 8 12 0x56415e21ce16543842a26a89eade9dad606aab20b53553d3855d016a74aba5791d021d5d56457467d6f4f406eaba4e8b5604e9384c70494cd3940ee6684794712e1b23b97279816acb90e16b2cd4714311e16b2cc4790e0b550cb58eeb39c20cd39411d2d4cd058a3a5084ecfd2e4f30b50acb1a5c8cd3a45dc2ee7e8f20f2ac8cd16f16762d3d05749e91e5a9d27096e9f8274b10c889eaf6ac9d21aa0e62cabc916156152524b7344928558b73a44942c5592ee7999a16b2ba3581cd6b16a5883163faf22d4cd13f13f6541ba558c70d98be1cc8f5ad3d4740d15359f0bc8b289fb7e2eebc90e9c8234b2b165dd4d59c14d2ac6aad60b369c1991f4b91e469c5dc0daa19aa2659f21d5d56432eae859a8e4fca885ad5d2a25dd350bb93a16646a9a7485fcb5055b160dfb1655ad609362cc491e21c8d05e8fa18e3655d0e917f624b196a6a85b8365712d45446c85c8b56256b4753d38507)))
(br 90
(br 111
(br 172
(br 179
(k 7 11 0x2e49c89d2bc4ecb70a389718e13d4e47599e3d89c9564783ac8f07993a638628eb2bc6449c8dd2ac6b0bda5e332182bd8c4aba9e8bd830ae3b4a27adab12585471b507cb6ac68cca7a9c84385bb1635628e6adc71816cc2345bb1657a7e4182bccf05c9564b8c706f18e4ccca8354711c22355d51cb3)
(k 8 14 0x18a055b0a4f54713f2dccd058aba46cc7028e2dd3f15e46c8d33416e234cd0236c2b8a0b76148d335cd0b74742c227e8d96ec698afb8468d504d9aaab82ac4698227a6aa8e0ab26cc703855d274e90408418b75258d315e5046d3f614292ca9857344fc34e665cd654dd066966081334c54740b75fcca98952416ec89854fc2cc3848f0c2b9a2cc7516e1c327c588c29cd354a151d5d0d3a66be86381360f62393e65c2ae3d8ee6a9420669aa31cbeb2e598645851255743c2be8da312a491e9eb8219e0cd67c305cb0cd4fcab16f16608723ccf55c102cb865d6f26c2baa493f3bcb713d332574d58a493946c16e8e98263b1626616e2ba58d574ec18a8e88d8c163435465df55754905bb2a36a3151d0830e923a09b1dccd2dd8d026cb769d5d4fd79))
(br 142
(k 7 10 0x17268b2a15e2d23cb3aa385a4cf9912c40fe33d3b19136aa38c68b10952cc664bc9892e53f59d5d07c9624bd350c6a76236166d588d3342ac588674953e427efc84d8876ac6348d3358352408d2ce5cb32332c485f47918d724c483cb32b08c482dcab03896616e4d9aa6cae20304ab1aabd96f4ec344b70cc9731e4b8847849634cd5253d)
(k 8 12 0x16725e9c82726a8b8a5e16e6ac4e4af1674fd894f58b13d08d149097b2a9e8e6cc8a485b85bb2a9eb562ae3061d2caa9218e0f36ac1355d1a2caa7a4e851cd130262caf3ac17d4bd390cd2ba4e53f04699aa485880d6a499a2e4d505cbba30eb8a5e9eac61623e469ccd025ecb83b76c09b2e52f69d7d4e40d52855d04183b76c3a5a712f7057d4d45745a4bea5e92a9e2fa6ac61caf2c63026447485caceae82ba5c9d29a8be99117d59c5e4bea5e9c86149114a654668559d2a4855dc90b96643325cb1218b3642e5990e1167182274b96255d059cab4bc385890634b3364d55c411eb786e8c6ade0d625d630c29226555d355494f53b)))
(br 119
(br 112
(k 7 9 0x13503eafa058cb71f4d5574e9016ebca8655d3519d13f635394bc364c285e8cca720bd2dd3f6341571f4da98150d7d1e709511a27c6aa8615633c1f412474b6a6aa7eaeab225e08f5c4b0a3a026cd52dc63b563ce6953f56419e1aa5b9e91241712dcd51595bc1392dcd55f47d58d3d)
(k 8 15 0x6aa7a5584e52f1431aa9e99e15d3545749f93d2726782ba4e96214727c2baa392628628e479560721435749e8f209eb1250ded3a4b7354af564033da72b29cafa2b2ae9721a22722baac8e9354af53c12e51cab13d25e5b839a67d492c49785f429255b3a3e833a5b8e62fac891e16e585434f4d105249346c1722863c93e1721e4932bc1911430791f5cd0876d55d56426a49a5e149674163674730636448f15950d3d2dc524978e0850da5794286ae81c55d1f5cd0bca7e1434fc49236daab20fa2c62c6c891e2c6a1a7a559aa027ab1a865c8a135462815a6aa921b23e88709fab25c86a09f92622cd513c27e27ed182547d10eaeab227e9782fa4785647d68d634f4b705bc796642ac23c458ab8f26aac616310e6aa7e418524b125e17158d3d344cf4741264e84f40e2aeab24e96e09e879584b736415e31cb134416e3442dc68b564583448f0972e56333ceb))
(br 103
(k 7 12 0xa511b166668bb8a92e413f584cd2366e9e6097ade55d4319d32aa381791e47d1b5255675742f258ca79574bd3518d2fa1aa10e27e369721aa63463966ae81ed5d18a5b8634be86a957575430ae9aaa3906ac8312c58ae8b75653f097ab2b1a7a05e5cd4fd2f1671591f57d0b3b7e286b594f3749ea72708b785b91e2e451dab08f1472e42e5ab22c5bc344c70e12e4af0b791e11e34e27a9a8a925cb958ceb)
(k 8 13 0xab33427a8e84785f1593061e44584f26ccd36411d3148f09e8ae2364f91d26ce1023c4f9726c84e89f09e9723146691e708584d90cd1d219a3c8b0a7e274e12dd0704e53d344648408c901791e27a13645ac26c96e19221c2749f0669c247823c790a49924e9762ba5246c8b099a5ba0e758748a1874a924f41d24fa9e11d17c1ac9f51c4d43a53d4bceb074a862ba9e84d4ac9391ac59c749595754f13527a27a1aaaeab2a389c8bca6a2b29ea5e708c10708aeab2a38748ae8aeab24e4e153d1b01d69aadea1807111dc711eb7a7a27a60416e7582e5c33851d0b4b2a30a998cb8748e123d5d565470e193515d172ac85f5774e4e10a1aba2ba4e855b0e7482e4b48cd38423ce93cd4f2bcc7))))
(br 100
(br 111
(br 166
(k 6 10 0x4fb7e1813ac669f262c3e459c26cb70e123a83b165586684e95138406893a5946b2c4eb0669368e98e14f59c3848e8d60b74743068e88e16ed78a3a9e4da36063ace19d322b392a8e8eb0ab334e3)
(br 164
(k 6 8 0xeb3745285b9b50ab18ccd08e8a10ab4ecb105592a08d27c559420c70c116c9f05287e304ab26ccd67c1c67582a2359562c51d05b92a2d26c4ce9363362c4a133583)
(k 8 13 0x1acb10955e41620e12ac9d12a688cc991147614332a393f7947243f5992c463808d77591664592e567019ab4a5ea78b68b88953342e55d4ed250e9058936284628e951c1d2b899155c18ebc8ae9d236a18a18e1fa97af23a59906098ebebb61c6284588475754bc74b820974bc2946283564ba5e07192e5c90ebcaea165574e969d4f4d44fc675470cea8e668c084d57947418ed387e90e18aa3a9eba823455ac62ba3754f27e09b02755d2e4eb60430a4da9ea38574ab0ae8fe16e7593a04d99a7cbae9d9d207e8574b93ad81063b6a8e87e85adb520d4f51d670fd2c608d3347eb0227611d4edf70abac64ec33a2c9c53568eb5e12e1d6c0b2ebc81fa639d619d2547ca3ab3831c5b88e0a531daf01c2da8b2438b765c16e758cea3ab3b160fd21c294295b50fd1ac2951b31c1352e4fd19916965d1d25d4f4bd51)))
(br 103
(k 7 10 0x364b38a8a5e116669c20a7a5e70a360a8a9e2b4689d619a29a8d812f2549970c52aa27098e15d23a7085e89793219a17d2ba4a932a89d65c819f534a1a4a66814243aea0568c26399a286b3a9e05699ab4831d4f4d43044596b02e9af13263a9e495514bce3)
(k 8 14 0x4baa25c87086892501cc45aa2bc9d69796e04c9c25b8688604e91325b84e89795d5446897275a0e14329a26a1323454d2741d24caa2708748544e9264689d6083af24954307e9c219d5e43f4e160459c3856b0529d6bca3a495514bc1d24c9331a20995444ccae94d07486f575513ad810689623356d0b38cd38418125437aba1671815d55d4cc59cd13ad1d51c21c668a8849870d1d2ac4748759c184a899a062d1b0d6e18a55452f38427c17931635afe49824c4d85686f1ad514bceb023a528de4a8cd17910e3349f13505082b46f0a5c911d2fa2e84f88e8de05690ee186e6ddaf5452f38c24cb28a6965334589e60ad154c08b59812bc1baa894d38424aae9720ad18425525334e953cc7)))
(br 111
(br 85
(k 7 11 0x3899e0b3234c102ccd551c9b06315912238838d6729e68853c59d59244c12bc13d11d0706088e18ed78524b141c31c1829ea0ec58d61593047d0638fe19e3888d59c6bc3459703549b11ccba8e19726cc70730fe235672cd1d0468e94f417b2d2469d2a885896523a30465c3a54713b41c8d52431c8386fccda8e29e6384f84db36839d234e2a2638a893b27e83b1606b20e3f81f5c51c416920ce18297a45b47d23567564cd)
(k 8 12 0x11a2cc13e668af3142446683348d46cc10870ac9224749f060a3a5984f8ac8d62b24ec4f8f22ce9786090e579aa095063b5648a3a1ab2443f8102d59226299a07192e51c38d671b438c106a38aeace6a9225799e0cd35e1dc9f03c9493346893615904db5623549334149474c50b3ab2524cd1cd6104d92207926c579a209b39426c13e3c8a3af63f82cc793ad99195524cd2743340d667d494751b09b09b56427c1fa1ec6b2bc4fc6886326d3b09f09f22c27cb30beab218322d4926d1d354b1))
(k 8 14 0x14f2f45a4d11c4264b30991dc15965cb38995ac4f4d10bbb1650c2b48dacea790e04e44397a719a27585da0e0b59d2a791d097a9e10e8e829e4cd591c4574873acbd0c08cd53c7e9561562642bcd1049a8e4bc264689562ec9d06b25e5984e52f0d526a4e8a382ba339562ba57a9ecc91b13d12f4e587053d2f4e427c2bc5749d1bc25e57932acc223881eca191b53c1d2a793e059d6b20caf1660832bc9f0a78b395ea191b2ad47071ad61760a12ec830af0a12ece353c4e4d14bdc3384c70bd94f39453d1d16728e18eac95d11d3440f218e4a88d8b3a5e0b4b56aca86439c6a795e19519520cb6ab213e458a89490c78faaca9e668a78a791b0d12ccc703e9425d856450aba0954e422d5953c4e4d116718e29e9c959264af384cf))))))
(br 110
(br 190
(br 151
(br 168
(k 8 10 0x47415638d5911d61ca70538cf4ec3251d5ac5643345799e23a36ab69921633345ad1d09707eb0e53a76559be1ca0c93147485b58750c70c2fcc51d232ea1c1a4b825d970c947466a3627217e37c4e5af31455c21c63982156169334c929d8b0655875a5436d54f0a79fa14f25cbb0a796d2356b0ab18e304d583ad07235c3075a3a56462c314c5b6a5854f5d425c0d6c395707f25cdf0eb41c1324e8b495619d274559fa53b1e1075ec5b42b23256d31474ade09714e628e953c316da9c318b3f5572fcc3)
(k 8 13 0xb08838276c395e33c7102d5872bc53b1eb186253d04eb525b430c638749be758c4a3a9a862c67ada3161c6d48395b55b53b1d69caae030daf316d48ba99916d5c4c9072aae58ce94d465c664ecb0e0d3932cc96558c6c4304990cba6accaea1972ac5e837c57ace19e38c1becb9561bbae0a197b61db505e956cb93e4ed694c426a3e81b51f53562c1a4da985315bd061a6a6bc30c1fab1ba66bca10fd59c17762c2d29dace578538b1ba66198ad484ecc31872bc4ecc502bdb54ed675b43f5314e54f03c9362ce9c86657b16335a33298a722ae9db9a16326c5cd391631075ed3b286d18332bd936018ce52442ed693153b286ca8d985a4ab65c2ae629675b4394cca860b397e33ce50c76fc1672acdf65d7b53d59))
(br 131
(k 8 13 0x3a47581c130d833251d0ba99204f986709d2aba6a04e8b395699ab29c83cd570b1ab22c89c80cf65d6f30cc582a2ab986e0ab25084ccf359c3023acb195930ce94f40712bc63ad61a60b51d6334ac93a13306ecb84cd8f6044756b2acaf3cc05acaf1c4c70c90b563cab384cf50c0c530c9f06f0b53cc15930d513acaf05a95d3cc55cb104098a3acc32fc54456cb115d15960c2b26289b56cc337c15e2fce90a89925a459d5937cd5008d30d7b63d512ad3b)
(k 8 13 0x38c8e8cd151236394c315916b58c5ad51236708b78a10b79c23b89b2ee0384a31bc61b5e2a246c50c7111b6a409d32d313a4ab5ac5648d8334b11865583356f23679821c57a6a057acee185792e0cd59cab50ce30cd1775642d4b18af59c31eac8ccace2ba1675ad991435448370c236518668a320c2d658d671bdaf0c70a8ab26682de33b3210663946559c267a9e1e62b29e82c53106a8f260462ab20fd4c55d4ec33c3144081325f8c93ac9d3cc30a9e83958b4e408e099275c111d6bd8f1af5ac274f34d4c30e52a20aeb12b78c4ab64e8cd8bf16956c679aa1aa71a76ab810e5faae25c28cac9a760c2629a834ed7a6ac199e19e13133c8302ea63a629a956b58192d7a6a1ad2bc61a721062fc8d8ab4c4f303a5572ce5f8989672ac4c43f4608e559c97074a6a1867e859ce30e30eddb0e32722a84c4c91d24e5a761d3b53cdf)))
(br 180
(br 151
(br 168
(k 8 14 0x1c657850c8333c063b1655b760eb95731d8b20c112558bd0bd0812843c85e91270b2a19209f38d3b23a064976334e318e70b0e5382acc717e14770c35455b0e5782e2655672bc1265f8cf0ddd702ace131c18f59ce32bc850e34ec35427c719561561643c99e3e838d87057ace5f85ada51920e13248519934a4f98e3788d82864f9c26388d8cb9d730ec59431711b5654654370bd2156738ca753c1ab31ceb062c8716704829d955b4356639d6e1846c1aae1ada585950c7276a792e07eb16ab97e17a024b16ac841d7b32e0db762b2278165955b4ab06399203695e6a865479585db17a14e15e15ed58a73845b48d2258730c2d62c87904098a2365098608d30c5ac28cacb2e0b7a8eac9d2669561021423c8893546b41425199a19d2551d324df)
(k 8 12 0x2d453b2a709892da2f65b54f0384a71be718b585a872ad6b2a8619e15e6187e9be19e19e2e6619be16b2bcab5bc1be3f45d56b6d43f43856b664c751c32ab3850c6f146cc8628fd057b2a5d485017ac9b2ada93e638594ca9c27182f4c51fa1572fc678df05e98a3f47086eeb8b290a8da9e988384b19aa1c27180a7314e131ec28c7adaa7a721632ac15e394ab51c18ab3a762c6332a393b7340b69cab78d53146b463815e619c26a8b6adea38cc87194ea1b2a1ca0c56d43858b4e420e3e8cc94ea1ad60af70c30a0b3b5ae1b56579750e1664d505395e1c218e37b862fce31850830592bd992ea14366459d8b394ab53d59))
(br 131
(k 7 12 0x30d6d54457459d912daaca8e2da1e68ea920bb99aa483ac6fa8e8e8bb8e6b085251d0c786189a18618674b5a1860cd3a4df65d4756427663d592a2c5851d1d58419115d624575bb565470508df475495bcab067aee292b598e15930c18aa3a3a16d35661dc315962d3b14718615e16a5fa767481222ba284792bd59384d5)
(br 111
(k 8 16 0xc501e4d52bcd35653b0870b590e6184e4c533c798544d50fd38d3b55c5641c63555963c28c14e798cf20c55ad61871512ad6f1c62ce31e2ce44b0e6aa76a7830d1d043831469ada5386889d8f334c9b2c45cc4ece388e13ebf838623ada4d826ca117cc35bc2e6564f09a6312186bd8ceada7283356d61c1d2668a15441bb33aa499a53c8e85a8a10631fa58a620284c3175334810c614226b5a0d311d13def1062caba8a8b766259756599043a3ab09561363f430e664ab19c14f334ab07eb5661aa26385454f0b12a29d81e49b04d3140d31e4af59d590d31363151d35453c59c59c6f1672251d46d47)
(k 8 11 0x2ba21d3119aa188d8e5314544e118703793e0384649463793ed784c4cb19128670956b582da9dade46c29cb3956177276a19c60bf46cf30c894604ed6763dc31bc2aeb58b3a763b62ce51b5e2de1312bce3043ab228cd575c830cd146559c267a9e0cd0c530d6f2360a8b6e14e62ade1622bc18a40986584b795646ce513111b1671e5510ab013c574832d4793555938430c53ca899a18698818643992181254574872f4eb1851124c42ce64aa2050b32cb9810a12255938429e6484cc5aa62558205952ca15e34d592a270834c870ddab2544e130ce931d47))))
(br 185
(br 151
(k 7 10 0x59447466ac2a184741be10261ade98aca23ab0a8e09ab52625311355c45bc9e86c9894d4355395b43849a91d585570e113930c2c6708274c351ca1b2a272b5830c55ccb936bd862d6f2aeb6832eb69860cb98afb9c116f4c49b51c2ac31c3559730d3937d59)
(br 131
(k 7 9 0x16d5857752437c99ab213f2ac67843a8e0872c25f84395679a3a10e3345181d29f956698a88ab31c18e5389c96a33267c50d8b2accf3840f64e84eac20545352fd6f05fa6a4e9e67585d4748c08c1a3aa8a6a18e9c8ac8a885589d5656f04eab26a84c8d78fa2b26286f9d2b0a8e2ea1be2b2b785fd992dee08335992ded79422c6564e9524c3)
(k 8 14 0x4c48e9e62ea1513ad812ee1366653102cdf30999c23598605384e96670986378ac861a13274335a50e93249f5fc2ac4c4274544c980cc30cd93e1ec55c1ec6f30ceb5bcc70cd23a16a2ba348d12727088d84751b3cc2a2ac8acaee1593544f51b5ace155c19a0bcc79860ab39426464841ab270b2a2622ae70ad6a399e069ab29e88e9395442ca0ab62c34d1b5ad3116b2a28ea7e15156407f30cc71aab58475350baa6ab78ac96f0a8ab2c593a79aae0ab4741592ad992c26688e837eb7b8e9890e1615247dd59068ac210e6a8364cb9c72ccab474266cb8c70b10a72ad6f4c49b1591d21515b4acb824c428410e3d89726c2663f96609726cc70a11666ab2e0a1136b7860c2bade4e8d509b31d7f0a1066559285c10b0a3ace82b2caade988be618618438a72741666186193ab082ccc331ceb51cdf)))
(br 131
(k 7 12 0x1d65f9e61492a2539861e62926185dd572ba25e5ad5162c9d02a27597e7989e9eb19a14ea89860a185b744335a53cc2a22296318337cc31cc4bc798265512926193ab081d29e9c20e15452f07488e34c2d6a89c26198e2760af4ec9e98605a8af17e61a767480b527c544af30ce9384d51490a4ad6618ae86197b12f31d5138418e5ec18ecc93205ad2f384c732551034d9d5ac79a928e81bebdaa21d2ae8bd82fce95758b4ecab)
(br 111
(br 97
(k 7 11 0x60d6b0b0b06b181ac274eb0993f48718eb785bc4bcc788e9a89798f3f43a4314bf12f276fa8aa1d62f6469122a218325cc509d96f1dc274bf3f5a753c31615d972b6ab83ad6f12e46c53cab09f2b63ac0d511c9f09dade354af5fc6b06f13b32e2da2391a0989df69c470de629660ab0aa0872762adf516f704474d42cc2ace92341563e8b7a620c1a9226599284fd17d47)
(k 8 13 0x6390ea38544e34ec19a1d6638e35452f16f019ab0b2a4e8b091b21d4701a64397e27c362a4902b7a762de46c4d5614bcb112f03156b27d1d09e92f27c1fa578244bf22c16a579a643a766a8a887e8a8a3a9f818e8eaa20b397b18d5126aa7a5e0cea922a2a799a15e2923ea3a33e59469d4f4c54703583590e59d8328e12f2ce53ca762c2a2a79c61c30bea384d40a895e359927e88e34c870292669fa238a48910e6318669a653ade9d9561394ec0bf3ad5104397e40ade19a3ac8eac21474c48e83885f91aa79560d34c45251d46cf3))
(k 8 14 0x2a233446d3111b474f30d3015ade55d514ec011c536a4e10cd3f577012e619424c4fd14f0fd5d4950eb1c29e82b4c933415e18615e30d3d604e10cb85a951604e13ac5d4ab9654c42ac2f85946a95665a9e74a8e6382ac6a92226a5a8584ba93953c62cb7874b863162ac6a9faa89862a20c35456f151584eb058d1d584265510990fd4e54f38c0ab8be9a8abaa227255ce102a21d9a762c9d23601b48732458c99544ab3f4c30a89921432a2468fd2ac1764885d9fa0be5ac4faae709c65383144c4fd0d54d5570baa624e45943a45f1611d53553c354558b38e91bc474990fd29c1d2a7853aae1fa18b1d2439d6b7986a897e03aa6a0ea334baac2a389e870a720e15ac384fd0509865da6aab85d531161050976ab9754d49ca9e0af3842e21c21d6305c31343856b474990fd05382370c13253b52709861957b4595cd16505e9262ac376b46aca18c30619c25397627216538450d6d324fd53d5131d2f))))))
(br 105
(br 180
(br 163
(k 8 14 0xacb3e4784696b2bc3a416a579c26a815ebb99a4740689525799a3a4e15844c4654cd0aeab2798cf9672b2708ae9d2b780c3284cd0c323c335610c346cf30af0598a7116b599a18a2b4c3394142ac816b5bc43284cd384cf0b7a620d521d751d20ae9aacc8aeadeac9de0baa92b691d0cd0474793347496a0f7ae6669629885a8c297533559035a66a92b6858a3a18a59d59066aa24ec59d596d405d4ab5b49d99aa4862967565c3354262cf85b54932267c6b573334574e92ce2ba1bf5fd6d5656f066ada0c52c466a3ab0816a2da3695eac82855938418a589594751b37c2de778e10ef0d12b27090e18605097a344873bcb115d3a4c7)
(k 7 11 0xa683354d66c1c2a69e60b14c4ae8c68b12fa19a71a9a0409626686685748d2d45f45b56f1b4af5653b1432921e60f3524a1a62079ad6a6a3a0a10d56a54929a61aee7780df33470a9ab396f0668e1023cc3585635358f0cd1d2286708778539c2678a6986bb85253108f14937ccd14d2b2708a188ea9230ea69560989d2a4831d8b2fa1d2b0a9a61ad605dd6f335490ac8ab62cbe866ac21c2b3a9a05395e5bce10b5335433cd07))
(br 190
(k 8 13 0x5a8f35653d0b199a3854d0ccaba2f6ac8ad8574b92c4f305caba2baacb1a9d88e8c388eaa21e6aca7a0c3ac6b58f350c16b2c661a9a1e62c2cf8e90f32f2aca86bb9de29a01c247af6ada7a2c6a68da2c65a833470a9a5bca188e85356330c728a894d37c63430d7b11d2d4e163ccf04c49929a7483342ba9a50ce105c9de0b5284539c2678a6986bb8a695114d59c5456f14d0b93bc534e509e9aa7099e27a19f0749c2c39771b463a9a61ad604956f5645ec474b556d3d04e48d3845dcad986a683bc6fcaf61cbb8bdb1e1653845751d5bd433cd07)
(k 8 13 0x65c3849894e15666c29c43ad66782e4539c24c4f311d13d0f34d4c305259f17e0d9534a1ab28e850986bb9de10e02625a90e6dcb394e6f95610e10e6f88e97e798438708cd2cacb850d9b1315ad670709aa46c584ae972bb99e9f8544df1de2621be8ea7e0b1ac2a6877aee0bca9218ea69de37d6b30c2865c84c88b10e618354cd39429ac78a8ad66f8ac8534a1334e133c30c29d1d11d2b2b784fc7f0c35ec5a83fb165bc9d13f1595bcab18e04599ea193f2e4f341c13121d3f0b790e3f81e65a90e0a138431e21cb93ccc333c27a2f6ac9862ea56450d3d474ef1b309899a1fa2cebd9c2077ab2bd8a884699a35898aced99562a22a25c96f1312de5a90e33613a2625c9e62de2d44c426266aea4f4fd09895975c35af65593606b5bc584ac96a27a1723144c4a15d4fd09b09b8ac0b52755975c26c41cab1ad7b30cdf0ac98616f3a5310acaa25bce131d47)))
(br 100
(br 185
(k 8 15 0x1750c310626ce90eb074866618618618d6798186359d63a49f0749861623a4eb1bd7f04c60330c524989513ad6f31c3843847598e26a5c82e432e43a3670a7e0eb2e43acc751ccf028663a6274859543061adea3818eb6aae9a9c29781332fc2e4c318e989d212f5bc25e3798626a19eae89d0c328cb90519962a2618cf2ac53455ca693a1865b4c5aa2639c209f0a69520995f5352fc2fcb918e6180c3316a697e4e8494bf31cf33ad0709d23a0b6986c1898ad6a48618ab030ce161cc70e10c733c18e759e6b3a9a0b91310e92624393e074a6a5c86f0c711cc35ac2da62d4d26a2e437ea693531cf305c4c5262b6a5eab833c97a3a0a6956c596f23670a7e29a167544a682e55129a75b0214e29a54408730c3325bdad33575524534a8b821755459d2842a20f3275751624bcc33156d0d509b15130c9798a59d1d0cd0a71364e8335752da5c8384cd14926a8e86689aa5e5d56d5bd3151cdf)
(br 99
(k 8 13 0x70a9a50c9784f92f0989d6b7a8e0a199a3a54725ea78ab883a9a19a262daa8e19a4c4a38b68fd5241d6839470fd53d4d15575016a4185aa6230ea7a86748a192f05faee4bd4f1b53321ab19479856b6a6648351ceb061d4f1b551d310bba9e17a33547534e12bc322a39670fd0f30952ce70a9aa7859ce12920b3a9e708df5351d0a188e8bd3854f4c51b0529be1be0c3334594f194a97855d4d06199a0bd674c29fa979c2c5819a618509bea38c18618a95f52f5b428e12a979c228e14725e4a9c261852862c8514d1462492a6fa3a066b6a50d6b1b52ea0df6b5671d2a38c582f4eb15e1c22ab0e066ae27588d9c63a425c248a22da4746b7c423acc88e89230e4b85f5436d49f0a51d237c594e12152f53d51)
(k 8 16 0x7c91d162a6870861ca890e29cdf53c2ce4954f0e11bea8a5e17507095e37d8753418670aa2838428a485a6d4474650524a39beb69972861be4587487e9be57b0e19a29e41c13661a5e7088e8fd032942254cd37d515bc20e748534c395141ce114d2a21360b2508b5066aa24aa9e6fafa04aa7651cdf0254334a11d2a39bea4820e6199a20e186979c21473342848505b14616721cc5a3a4a834a8e8b2529bea889d866a9e92b32028e4a98328ce133c0c3385514bc32e8e96701dbb60978ca8e94d2254f05244bddb3151d51cdf46c14a17e669d213b2f24d80ba0f246ada15726ccd4ed250c508511d6e43e4b893697826d2f4ed51062ad64ec19a5084eca331547524df354294708ba9d62ee6683356b1514ec2ea3c91b5dd4f08d0cf276a8823a42ace5b9be053a86a782c653a86286a7a622da0da1251d0e10df47416737d1d7948507588747429ce10a7055164cd6e5514bce3)))
(br 151
(k 8 13 0x16f20e0e5332b68394c56542c52559d3b1250893945f405d9aa38d6d4ed874e5570b09ca2b24ec67830ce52f5b30c597a3164c51d08eb0e1872ad9317d0634758b77417733d1d0c5ab214e18c52a625eb667786ad9506d4e32f5313f470c565b31790b3b4292859db5565935b41862769293125c0b6a4a2284ed251c4d55dc1ca9d8bb94a33475ace17a1be5598ebda9e20e0c36758b0e51d632a1541be2c946494cd5b432ab6ab218638c334629be8e8654cd0c599aac82dafc90631e66d750c362ceb06a9be8eaae0cd56429c1126a9be8e88e8c73ad6706f8729866685b4e50b69caf28de1be4289b4ec061ac2d9871b260fd6542fa9d91a0e375ca762d570728c7bf6428caac2b382da794d521438c37c17921ce31be3c8f9355b916d2fa0cd0e329db306fa3ad5b2ab0b0e1d236624cbd0e92acc753d51)
(k 8 12 0x14d3ac06ac8d1accd534f30354c55b41396fcaf08f1aa62ab206a91ab688e96eae82dce35353b13929a2a2798c88b71161aa728398895453b14d23609c96ed29891395b4e50eb2caa899eab8354b0aae10e15733429cc563cf306691d54431eb68c559c3146b55161d3b030ebb99a37c2ee629513a4f331c2a22a2b38236a6ada5455763c3142b2a8aae9d87196d18abb99ea780c3a3ac185e4c3adabba92b783aca714d284629310719d61aa61b1e1be3a4f31750c33957755c2ac6cd570a72ae618628e93cc68c3cd7b0ab99e3cdb30f361d7753cef0395594e45c423ab7b061795b57752418ebb85b4c318eab85dccd1611e67591d59d4d0669d615130ce908704d99a15b63cc530cdf0e50e561c29a574e559cab1512b205098a26cc315121cdf037c9b22426d7b394d54ed07)))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 279 (0x20440300000000000000000000000000000000, 0x40000000000000000000000000000000421b8000080000000000000000000000000000) :=
  (br 125
(br 111
(br 103
(br 175
(k 8 13 0x33e5449e8e599b1ab2c631a8617214d294e797b2ac0b52bce31dc1ab38caf21d6708b0872e42fa9d8b193b15c172b190e47aae1d61060a5325351542cc4f8c09357745298a1515748d8479350d1325dd11b29421c192569d6035b6e372cfb665ed4f5d47f31c1924a8a51aa0d12943249538c10e3acc7075aea71b960af16738c6392a0c9254528649c63545513d24214b120354795642e5210b92c4910564c1192718438eb31c4ecb92555d0bf9574ec2eaae9610abaea59d6550c38c55a9a0489566685a9a23553d2b465c2ead7821c4771d4d0b7bae0870eee3ab2a4a365b827d9705d4d14f46691e07f2ac3348f11c2eacb96731c6accd860c8f67c2b455da70abb4e5c91b71c8716703b2de6a8ab0beb4647a7617514ab3841b2e758d59511b1068ac21561fc63ab2cfaea19f46c46dab5a42ea418565752ad7b53d47)
(br 163
(br 117
(k 4 6 0x84866aa218a15a29c1a256896418688c51ecc7)
(br 157
(k 5 7 0x2fe0c15f4b791e3b61623ddc12e4162bf85a48b76c624551572ce2faae858ad2e09aa3065bcab)
(k 8 13 0xc731e2a2c18528aebe61b46aafe0b73557b0c499559c5ec5ede9565a517f0b3172a8831d7b0b35fcb75a475c2ccf701ed1b18e5988b5fc2f6386bfaba0f2caacecd81ee5c9162cc5ec2c2f49b16dc2a26689573cab5cc244528598ab02ad596248daf64680c75657b2ce55a862ae9a82c95d16764425c2363f956a18aea6a1720acb06be93e18e418639666284f85c92e69896cf816e688ad354069b86b4b125d4ab97246c66c18c5a45a4bab8628a45b36b382e46319b22d7376c19b50d67306cf90e17f2eaa885357b2eaac8b08565755ec5442135ecab396aca86be833eba97f6cc2b46a8c708f28a31df51541f2568424f71625cb820fe2ea9a82babfb6669b4e0c129a4a8a196f2a25ecb9565910b091b18c1aa0b176d610acada8db1e18a18a4585884b97269afed98e084f85c91e2ea41b662ad7b5a54f)))
(br 205
(k 7 14 0x145276b791f0d10ad0f73666297b2a23863456151423418c68aa21aa31cc509515d6b40c9215ad06ab225a4254c970c630d51e45a44c8792941e41e5911926896ea6817c18ed59c315176ccf90e172579060515c30c5912ca4585793b0af32a0f2ac93b67cab50d671511ee2b21667b8ae16e16e418344b722c264b33542b2a2859487116a182ce5b82f9ee45a765c826450d970b713421cd120c3ac7b31d57)
(br 157
(k 7 8 0x2dc4798d5bcf706296d53419f704c6abac482bce305cafa1452e59122c037b664bb3e55a86b380b72e48b62c5456f07b9aa1eea2b4a08b2641ee4c8ae13d344d50d107b9165297216226a2cdeb15119a3f82e48b50c8f5f557)
(k 8 12 0x14d59c59c59c9708b3dd4f0be97207b916bf9aaab82ae41a9e0ba8f720d4f0479062cd5712dcb0a694359c08f5f5631d362d57090aea5442aea1afa5a54f0a6ace18226a5c858c8b355570a690e21226a5c92ea7bc61d61ee11eab84b9c6a7b96318a691f034d7569c23c2e45785c91e418588b922cf753c14f4848b02448b2dc53c3443688b12c973541631ac3192e286242a696e71aced980b72e49554405caea4b8f753c17558d7d55d3516706aac6aba7a05bace7191b0b73554d1ec15e2cc7b23e062b4aac85457f5156f0ae87bac29a87b863aea535a50ba9970baaba638f74d57d53c14f38c598a7956bd8a68c906332e6055954431c6944695d169192a6961514c559d83)))))
(br 91
(br 175
(br 163
(k 6 9 0xd1c1e2362adc704f2ce9d83349d066afe65cb398e75815769c8db8ecd846dc76ac31c31d9b3ac1aa42826cb93bc26c698645c72e59772c87)
(k 8 15 0x72c75a860ef33431cd11aa9e861ccb8378598eee382e2c214a31a6152118b565490ab0ab3342acd109b3553d06ac7b026cd56d47771c1ddaf4edd718b055b169e826dc734e55d3b2fc05509db96c6b0e15619be635a56431655a7a2ae9d97e178cd80ab50caf2760bbe618b5645acc59634f4a18458774edd713b0de1dcbf15d6f00ab16369d9162d4d27a4ecbf167069c9e91a599af58c3165f90e27a62c639d6df84edf316327a2ae9d97eb781912b4cd0c73453d0871d6a1b2e3f81d6aea86192a683adab010ae3992c8a9a18e3ad4321c624356aea861ab21d4d59c524a182bcc10cb9673acc925435487564064b4e2d5ad524244648c153435a59d894ecbf02b4793542f60fdb513b15ec49820ad244d785aace68a7a7180ad5c4cc9695d4345610578eb68c38e3db56c4a7a15971c14a63b6a0f60f6638639d621da7060b6e302d3ac2a6819b26c2779c071b22bab8e15657b961ab18ceb50d33))
(br 163
(k 8 14 0xb92cc2cc990c6ca82556709520c3e43786aab259a9a175386b3877ce78c723eb3af661cab05d51f66c6ac1562f87b66d6705587b66cd3ad60d118c5582a268acecd80c72e48366c3beba80cc836ad8772ddb21c5ecbf89905f2ac17b18c55c1ef782f81aacdafe1d47b17f0e5b561916ad7f2f6f78c651844819da71d4204dea9a2ac2f65fd4d1326285747907b69c1696cd7f2f666d4d1566a83554d17b38e559827b8356f7b0e4393602746328c4385895a19769c31c99145534953245ec31d4d0810b0b4e4c8d2969535673141366383e461c815841366498ede8408755bccd3ac2fab58c297f5a40891ec59afe29253b762d25bc2feb296933471c545892d63565bd7f28d910a2ad61ab28c29dbb5bd3d1892ae2d6e38b596f026d895bddf17cf702decdabac48a2b020c4b32428a69624256959d3b)
(br 157
(k 8 13 0xa484282adaf425510c906f136d28608890c928d51031b5a1c76a56b57589038c3dd8b5a54d0c91692142e45bd436340c95e543425451ab18706490e62de52143dcb102b4e362509060484a8636610a63484b86c49c6d7831271b22e78342c3a8619138a73c62c6bdc37ec8531a31a84b12b7abab3869413d175095f4242b2972165544fda8a538848595514843553d0c4b7a1c327ac4a12b3ade0c4972314950b91aa408204a716f28a4a8f617230e66c630a5029da570c52af2409361450bf2e4294d50c794e13bce14e31e68c59d9b3147b0d538e0d2b863c981181224bf64c8b3dd57)
(k 7 13 0x5348f87b8e1a3eb380f2688a299271853aae29a70c18e3d85d4c720d5747c870204a31af18d95029483146c9ae22ac326b39570a347d4d0a2ace1bc2ce558e31fc23eeb96720c4b03dd450f752433468a7aca859d4516952571053ace1468fa9a2f8ab81a21d832244aa241b268f90ec583d8e383d9eeb783d81bc518a68a6b26419a271ace2925351f2bc0fe598a68f6106084b4aa29eeb78a6a3e35e145694be8f619a23e3c9690f75f4b355d63))))
(br 100
(br 157
(k 8 14 0x51c07311d470c53dc13a2e54717c03dcd53143f69c7728c578ab8c48a2ace179514514b2ade302cd83189b04081e3485c87ebeaaed382745caaec780b95aca3644544cd10959d4729c2de5782fd6f55c60c16f274a288e51a8e2ae22c55c2f84e94a2ce0c56256f06293a2a2a2aae399462bcf71bc2dea78a70eb14e1aa29c51b2209b0ad3ac4760d470292d4aa22ba1a95ad516256f3dc9f07f1671ec2545f1910be2ce3989b19a238c88b799a1fa3756729c39eb394f0255a90fe2d238ad6a88a7a6a7b9561515ac2d26a82ba4d9fac18f71c6c38a18e357c14ebe85ac51b223dc53d8357426c30eb5b322d6bead25154714d1e51fc5755f0a2828d850a3794b921434eae9627e819f51c719462ac53aba17967d4550d670354ad1727b89b0df8fe5f84d57d1c1146136c58b693569cb919f18b33ebe99b514a755c87)
(br 163
(br 67
(k 8 13 0x2b430656b8e10638667c7b1d6cb820dcb03587e8a65c8f6a782a2a295a02a2c78a63062fa9e3185accd8cdb722f8fe5c946075b96d59870564b97bce5ae623617569c77c2e5ef7ed731ec10c758356efae634eafb8ecd8574af91f71c0b4962a69aa05f624b9236f78baa9ec19361650baae6dc83f43d872ddb18db95f45940a8c48d2d39722d616b71c72ddb5cd450cfb3659cb5a365382ea5892a2b45ad430275512e4274a895a7e82cecd96b1cc67c67d9b1ec7f1750529d6cd85d60f16923e30ecbbde2eaa7b064d98e2a209513470ca784a97d67d6b09d14e06f0cacc95a7e88e039ad6116c1bd60c1a6a3d8a88fd72d970a7b3246c5cdcb50c37453d5d1b729e16710d9f50d5f1c42becd8db94f0a71a728619829c56b022bababe6cfad63861917bdb73b6b98fe336266312f794f60c2d2e19b73b67bd7326cab)
(br 85
(k 8 11 0x793f45ec28d6b1fc12a5c8c39590955cccd6cc17c1a4a705886929c710cd0d63dc7f0a706d254470a71fa0790d2538e214e2d62748d8f71b42748d8f76947f67c7302a24a8424951121b8be0baa12a8828d752b2a18ae3182f832e368d4a124a8ae388236afb0a172be99117d0b915ac8a12366366146e5ad65eda51fd4f084b0617514ebe96217b8ac2f63cbae1621e5831090793546b56457c17c2043f88e0b20f21f94eb98a68c28955d5593349b)
(k 8 14 0x5f08e0bee7862a9a28a34a5342e43593302b9722fb06a78c605cb4aa78eb264a30335a56cc132d98e6538af8af83557f535910538cd162eb811b18ed59c36cd7f0b95cc6b17328d75014ebfb96a8814a638d55fd4d0bf98eafab20b916a2f85185a8be2385d54f0848a22f85187e63b064d85f55f0952940a8946e58ae31cb905443dafe0acafe5cc7b15972ca76cc34e588be95128c18e4a8b95654f1cc18e3d80dc638f6c18539620630b518ec1b96099b06a78af8bf8d62d23e4a8b06d98f6ac93617f60c2549d28a0955fcc73ac9f)))
(k 8 11 0x149030ee5a9a67c7315ebf869d9309a8ac8fe7189a8fd69c21d9731d4f07e94d1875451f0951691c43e2da8b49623f810e688d395a3f98e1353ae2b83889a844c0e3f90e7ba9e11b2e66d4cebba2a27e810ea88fe10e29cfd5340a88e21fddd29a43a86b395616b08960c133306ba96b53c2bad78aeb96a1b2e438a8871838d4f8445714a2860568aa9a8cb8fe719515d4c70534bf29e2661c44cc7f59c1cb1675cc44aba5654365c870a89fa0873442a2ba95a04293a62c87089294bf1fc286be8295593342255126cc72ad5f)))
(br 106
(br 157
(k 7 10 0x3dc16a9e85a9ee3523dc5a4972c54713d0e359c1369e8cd162a39662ce55c0abb4e3b98a7b8598544d125c314238b69a5322e78aea394606759c4d4f7059c8b1a27e85a5872fa624710c382fade448b7b4e4da8e5587e89eb0e2de5f4b49910a6ad258834d694f547061d5103145116aae9516256f3dc9f0c1b0e3dc17ed585f9c6af82fce359c0a526cf755c2d25881fa664795a4b50d318326cb951c87)
(br 163
(br 67
(k 7 9 0x5a4ad09b0ef136528b4844b325698e2ae5746e807a47ab2be84255d64431c69ad2588345490f7236448a1885264306ac81b4b10d3205691e4b50e395628c28c0f08b0f61613dc60c008f2518be9511c7074ab3bc69871d9b02d5992ac2a2ba9ef1ed730b4b1215105440ac20a8ad2c497571c1916ad6153d8326cb9)
(br 85
(k 7 11 0xb12e4fd07b8e61612d46385443dc1d7c4b953cef01e466b0667c5f0ac8852d42cd690b392ecf8e60b12b25a8cd53c7108916208f2c62b05ec4f0f29e86155933423c344972c5d70ae8ea2d213c1d4794f46684783692e58b060238da4b85a45f1696a4bea7a112182268608b523c1a75b5a92a23cab208f0f2ac99a3581b4335c31341835654f1de3c8a50a7b065ec8f3dc9b)
(k 8 14 0x18acf858a9e05f67c0bec184719173c31cef53ca306285f6cc13262b3e59815f575e35fcb785655f68c25d730525595bc5f55d0bfb226645fd090c746c7bad25458315103dc7566ca68598288750dc7bb062f8598ce2a22a2a687525dc717f0a6b2218eaf8e1afac1a9e2ba1696ac5a5c31ac2d4f715116936e70c6b5cc5fcba8a88d6af8a88a8abe1d5565a515164470c3dda10a8b5a348588b57556960db326c2fa4c857d6b0990fd1d5cb1a52d234ad38d29322b20f75fd695340b31e55957db31cc1a3013dfb11d731ec0ced58238675bc3dc2d45888e3d858966c1b8e0b51d47546b06b4f422c4796207508f545cb1cf1695fc7b3ddb326c16a2e4790c8a861ecb58a49912fac19460855a4ea86e857db35a48b063cc3a9ab4b523e215960dd55f4b153c9f)))
(k 7 11 0x5a54d28a67c730524f767d6f00d6e394606b71d6f32e63a9e1351c47785258747c3f4524a896f1a719721d4f3bcc70a78c64d4224478b93bcf70a29fab39561332e45a826cb1058b9643b0e0ae2945457531c53c5444cc71026ae5886c18529c6c384f4a507e9729ab2e4381125f9fa13a08921d1b07310ea89de04d5649a8a526cc72ad5f)))
(k 7 12 0x19a0fe0e3484c11a733453ace558608718294cd65c0cd1b4b8a9e1435f4ac90eb3956af82cca509b2be5880572c4b357ccd08d14e2664d9821620b09325c817572d432dab096268850c11e46c9b57cb1334870afab215946c5c8d2892244565330afab25a9824fa8e045aae2ac5a97e2a214a0ab2b4796e45a8a8b2268813652ade38c38c6f02d5475bc9f09094a5598210e14359cab3353b)))))
(br 119
(br 106
(br 163
(br 172
(k 7 9 0xc70c29426685fd5f29a1b8284c72fe186abb2e0cf22c665751c135a664f72940ab5eced93629a60c2ea228a88d35357b30c17531c7baf673db323c55c185284c3021d5f26cb73340cf2dd7f19939ea19572d429a618a6956518a2850ca12e458839e47afe50cb534c79)
(k 8 12 0x5159116d5f416a6c4310c2191574645351e41e4996a43344c82c4891325a82c489645991a50996642fa644a31fa186bf9a90d299128d992e55109eafa2d40f715d2a25198ec88ae96a448322a89462ba584f72e5890669861ee5b826d7b2ae5886145fd873dca1014f69cf093ab6ade1eeab87baba5a8b78cd16f2ae7bb4aa48c193d10e0f28fa7b85fc81312a88bfa8ad28d193d051b3616e58ac2c780b72057b3dc16b3ddb717f0cd5ad8758433c5b8205511ee518c89752a21b320416ed99127b98e34dc353417a678ab0678ab3dcb5161044a9a2f4b70c30aa1425e99e6685e88714d14d584c30a88bb9eea68872aca303905891e0873dca11640a12f4294a79467b8d21c32ea5454d16e0a3534c30bb94f3dcab0b13e262487224c76ed69))
(br 175
(k 8 12 0x1860794f4b7189055d4d1e5790fd15769450a925f8a185fb0e1435dc2fd8721c30c67aae0c396f524bf08dade55d590b48c8ab23ca7a5b96a2ae2ee2c665c524a555ccf05ad8721c2b2a4aae618564a48ca2d433ca69330dc5e42c69ead215155d5968c1615653d0c6ab2a4ade2e4b73341261862d649b0e3b8a19970a1926c390e69855c830224a533429a6693d23c1835d56b21cc30a88a88f6b59430aca9214aa6a365584f424a9214a348535d710e09b4cd7509d15c892dcc7)
(br 103
(k 7 11 0xb784998b186ab831d6f063a9a0933dd7f0a2afe535912faa7b0614f25c5bcb70b70b1a865aaae16355c5645a54d53cf763c05ca8a8da9e1691350daaca8a524910f71432ac46c10e25d4f3dc932d410eba8529ee63829ed68a524ccd09304b972d699734d77)
(k 8 15 0x292bb9ee21c30ea4862cb19ee31d6f0c1843b2e638be8508c9ad2fc83c97d2d2e289ab227ba9e025cdd99d3dd1b58c1ee69d595ac2c6564284f75ad4903dca30df9ee63ad6a6817d29a63aea3d86449d14d3dca309d2ea07b31cf75ac2d27b81d4f75351b53c2b2514ba926162b7a86bb9561c321c47c525c50870519eed787b8beae8a6b22c58b78b796a2ad63058ccd0508b90f2bc8b1ad27b85ac8716b2ac5a571565450b1a3e0b4ae252855ac6051912acad67ba9a13a1262d67bb0e0eead67bad2a48a482f88724d435dcb702183a62392651aae08761c274564de96f53cc760c32e6385b860d4927a63ade15931c61d4d1875251f028c9d5bc34aac8cd47d575acc3))))
(br 103
(k 8 13 0x7913d5f452834cc72f416157d210a898eac98a0b0b1e47851c5b242638a39720a10f2b4a9a0f20a531c990c72a42c4908bd19a5ca86568515771775bc17b2a26ad215243ad3d57c3ac31ec08d15dd471770cd17731d470c757d4d031dab1a758d5f0eb51c5bc2643caea156b1aeea18424d2aee26a57cb18eb23c0f75dc830cd2ee3d98e0668be5dc930f65caae5b89e8a50b717931c5492a17e4f4b514f0488af8d61224a831d7721d5950c0c7285590495a54d27a5e8294bf0264792d41ecc7564524a69ee6285d8142ac853afa2e91619f1eebb8cd97755c9301dd7710e0775dd4f24cad0abb1e29a2ae34abe478152be8ba14eac82f94f24c7b19b2de29a0f224c5da86bb8a694957cb73351b)
(br 102
(br 91
(k 8 13 0x4f4a6818ea68f614565c29d630bd29ac5aae0b498ea6a3e0a730c51430c6365450cbd0b4a8a11aa4ae2b7ad613a6747e8b78d3b0e5a56102b8d217e408ac9950fd5f47510e1615bc5e5575c54505aca712614e438a48b7ac231b2a191584585592f54307929234a17b2559156458458d455a54d5dc212b780f2b0aee5c8366dc99b0b95f5610f70b0b4609d28d6f30c75b4e3a830eb0b7a0a1aeeb09724383ad6f16916a30e46ac25e8645451695854d51c55c29a6946516a6385254d46c176da94d0c74cc370266d9a7a2aeac90794709b4cc8f191275611771860b5774ba899c5627851daf1d60ca3dbe609d4f4a6bae63b460fd23c0ae23cd59261591a4644b49125d82a5874cd610a88ae63a42075ac2a3831cfd2c20d394a7eb5a5654905d5a32f6e38848c7ab2b0a7a177584a4a86b78366b0a8e191585432e55f)
(k 7 10 0x23600b96ed6921cc73f547028559051c815456916455c275472242d2af94528e28a2c21e569534ad1451620ca28a5349518a408a2829aa3a8ab48f20baac2a38c1a8a5486395f05098eb58102ddac216a284c751d493f4c3))
(k 8 14 0x24228a0b110cd7a8e5c9fa23611b2ee49abe10e2b42e4fd51c0b131c5a5473f4c32f428e28e1eb222d455c5d4a8a8e05d479545572b417d5acc712155c0f2a88b117d079544a31510f26942557d5d5473f4c30a29fa5345345347914d69450d7d5d41435bd6b05aa92534a2aee1890b55854329a18e1521f4628a56e43c822da7161224b55255f4840abb72568f20afac2d58afa865aa7a04089eabe5349514d2942fc5197a1e84098907d424b5057cbb2b4224b51e5912dcd1))))
(br 110
(br 103
(k 8 13 0x1590d158431d312ae03d90e63a8e0996642ea57cc732410e63a8e0e23860990873247f0a197721ca95d4c755cad0d327a326a8831c994d431e5656f2ce26a19c57c5d53569c4d59353c1e431433b760b51e468b4ea3ac202c54f25c0b11e47d186a39a61661acc702b53518a4881edc308b65c7d3dd7f04b85d4bb92e43ab2038af6ac89110ea3a860286458f25a8bb1c431cc555cd51490b1b06a597718f27a52ca4ade0baafa9881759725c544545313dcaf82d2a5a8a2e21a6b4a62bba9e1755940992541896959f1ed3d5f452d5f0c91760baa869894524d770a1a961711953106184b65d3d63d57165064afeb48152c4aae31234c30643952b4a7a0f21a2848345db17a4c8c48b48a7b86318168348c1b861d8f229e68952b08668af8c7bb64386698617b3dd4f54414e2d21422658108ddd14f22c3544c89e8cd66c355696a54951d1b)
(k 8 15 0x648d501c656aea304c901125d8aa519aab5856543236236af828ca95ac0fe136bb8baabea183fa36648d52ac13e10e4d9aa236af828cd51a61fd6b30c17c558a193e15930451b4a15f29ea191b21c30426c43829e5bd515d4ad09530410eba85513651a8605d55157c9b09b2ac2d6a790e8d9921751fc6086884f29e34c4f47f46cc305193e064aea5690e32e0bd28d6b4d41322848734c52c5198a29e10e4f821c9f65c2a2ba810e4faeacb8a783693ee189a2be53cd126cd551c0ba8fe6198e18e60828ebf95730c28c5d4bb0a3afe6993e2a228c186518ba90e2a8c51a6639aa8f80a495255ad6608a3a3601222bd512ad6b147584c114746cbd0d9aa22eea289a8c516f34d490ba91b53c15118e8fa6a3156b2ac13e4d827c27c3726dad0c55ac0875ac9f34d4705249f34d3b354f7))
(br 113
(k 8 15 0xac85c8698bc9fa508b50fd5a56b14307b46c15a1c7154a350c34d1b5acc90afa3623628646caf0c10c64d41e40a10dc9353446c6334c2b2a1b2e344675dc04c95e438bb8cea1ace1433440632e4d3354236bd9511a60beacec782ad7b0ac8c6a5aeea19824b83d9351a6013e3db56ba94b50c1fc69a36af98331ccf0bb91b32416a5dd35039afe15abb9a66a8304648a786304385a8e218d4f4d4d55acab01bd512f453c53d3505e93e699aa14f3246aa9a9d85f857811e694c11aaa49450469823254d5fc34a5e811a83cbd0e55128a04eb4a608d55246342ba4fa122ba60a76b7ad605f89d93e6aa8a0bf9aab4a9205297e27cd504a91a608c9535772dcf7)
(br 117
(k 8 11 0xa898e1920a53441265499a4782a57531cad05855166c192cd8ae0a93462fa589613348f0ba98111e3d98e5b80fe619fa15f5bcb71a210e1431fc50c9f2b42eac09430c0afea696e0870aaba8c094927414266aa27e9921612dc3145d47b17502a9513254307f1755454d2b412e244ad1752a24a96e6399ea3861830cc751c2ea6399e28e18619a33d611515141a757c4d9926395aa680f6a39920c752c31d5f31e2ca15263a8e0a2a8e538a898e66821c9d28a15152cc7324c33f51f)
(br 91
(k 8 12 0x9317cb7822d8b55c2b29e85ea9ac78584428c62e25285f51f2ec06358d7f0bb5842b29a8bcb4aaba8a17f2aeb4a92312314294bf0a5176ab823e3d90223e26c3664d97e31ac6a6aee1af0beb7862cb1afe4781d4a494d5dc9f0870bd55ca494d47d6b0cf17221c5bc1265e99e1af5ac5e8324c55349f5dc17a0f2a683a8bd23d7f07b34e2f455ade4da8e0a3126a398f02d8ab0f64782ba5c94611e65c7b27d6f0324bf59c14a5faeea683d85e4389362126945756923d6f04d88b70cbf09315d22ccf55d3b)
(k 8 13 0x1516bca11770cbaee3998a1930a608cc52ec292cf817ccf8e6bf82faee69853c9b14f31411b53cc52ec3144d4671465f80fa3791f13e62853c3d88504ea9e47c4f8fa6298eb59562a22925082d6a78de0b5a9217839afe4f98a17f27c29aa789f03d85f53c4fb862685349f2942fec18870a6afe3d91e4d82fe17ab5b3e0bd1b42193635e5ec2f56b53c8f10e0a6136bf88f08717717f0bd6bd9f1cd6b27cd351c53c23c17a3983b87d3145a45a4732b49f5ac294b394f13555cbf4ec244b48ad0c128417f53d8309f142c78c60bb2945fc2eee7aae48816ad29322f23c95a0ac8fa14b564915fc564a4aae50a6a2ee51c09f1e4ad1472e447ac25340fa0720f2259724b812cb922c19c9314723d7f34c1560b24d45eb862d2565971f412e51559025c8b1e5472e422ca509a8c627c41846cc194753c55d3b22c91314cf)))))))
(br 165
(br 103
(br 167
(br 121
(k 8 12 0x4248d94e135182638b6a365081ee31a6a1c42cea88c5a6a04f922608a3314bf0aca861971f410eac8aa087564634d45c452422b4a0f75658f3145a4286bb8bf9ee18262c6294355d5915752471284d5050c830d23c8570b48b48babe8ab97724d1b1591352d451815a7b90626a3b95e6a9ba2b21ad24c6cd1b0c5b66316c791e1b21722de3188f7644d410e8d8b9565ad69c2362eb2e53846cc78ba08735421d1b5641bb46c46c630ba9722866a91b6d5ad27e49aee1421265c86d58f23c6fcc7afe0c5bb2c7ac27b821c370418375659703b0b082f0a96d5a71ac8f31cd3)
(br 113
(k 7 11 0xbf8a3177065c974d58332d750c71a762cb3ac212e00d6c58c6d392e09624cc757c159704a10cb9a69885093172c2bef1b16bba362fa396cb9671670b699725c63ab2af85ec49869d8b2ac0d5755992eae5ab2bba860af60c57c3182b4a31fc32e5095e1352844c857b2e344675dc3ce35657aee5383163f92619219235b4e14a3457731d2f)
(k 8 12 0x12f2aca2850d5746c32c32e2622b48307d40e6595697832d7d2ee0648c665b1e8d8c796718331e38897897b5e3765fcab856a5ec5a6a2c25fcd315717f60c1a522ca10b4b1a564ab4bc5642d2fb8b49597957f2ae386b0b1e629aa7b8b6831d5957c18eaca860c903709a18d594bc5643f98e6e82b231d7724c0c1565772acd33d416928428c47b1655c18d2d58f584d5098afa57cbba860175b332d570a10fa23cf70be8c931d5f131132063284cb8d16c45a4ae8b49b14c46b08732d7746c54438623db10d93557105a5b15dc5442d2bbbd2248514a732cc94bce1)))
(br 174
(br 121
(k 7 11 0x1e4c11466a82bca88be839acbaaeaca8629a6281a17355756535354a10d9143065c6355d35354b514d14d5dc0bebc6dfb161266fcaf0172d69262da17c8f62d5f0ac863857dd362c936b414eacb2ebba0e1433545dd1b4fcd3)
(k 8 15 0x15935e62d35021d7741c142bbb5e1bb29abbb1669814d2ac7d5dcb18638a12bcc5083883abe3f855d5905aab23255f50c31ca18af85dd7d0bb83fabe25b165584c8af926132ac84c9920995f5472e408f096c5abe06e65d7731d0734cf503254d02bcab28d7d0cbafabfa0e2ce9f8382b4afa11b5f4b508dad218546d89325570be8be96a15e2e4639928393f60c05ab5a35a362369f868aae26a17d24c9a8cc989042b6298992d686c4c4992cb8314c9345075dc236ab85c85598e1422e4324b334c192b4816d085971a264b125aa0eaf8558559960b567c67cbb81d95e5c8849770cf8a159caf2ad070648a16bc2fe598a123419b2cd892d40a15fcaf2ee62a3617d0d11662d262baa5585b4b32d41852da3cad2509aaa39c22ae15c55c8f01a22a9925698e758b39830e134216a4c457ca156446cc95dce3))
(br 132
(br 113
(k 2 3 0x14e5dd1b)
(br 121
(k 6 11 0x11e628a88c59514d430455ca3314d50ab98a0b923429caba6a6c82aece8598ab896c584715731631a6a6a96a10717246cd928411ebf8a2aee26a0b957c18a4c86f18b2ee49935115a5024cc5354478e20a15dc8741cd3)
(k 8 14 0x1072bcc50d308d2ee628ae0bb9970dc0c965d7718d0717706358c18caf4bcab05f8b89ba38808b62c912fd3508f087674126bbb1669863c4b04fb7e2b2be9675dc5141c4912bc25c12e31a8ab198a6a8ab85a85a847a8e1850cab4992a289a8a28b9983585472ad2f028e38ad2d896113515c0c4afaaf80d168c4b67c67c8751cb523c16171410ad4b2228e6fc5f67c67cc49731890dd0a16b468b2225b162e2515771a50c51c46495e55a0e2ee27a1662d56155c18b5dc9316f2be7043346e8d30cd8fe2eeab96ac586e81f44908b174b56757d1928382856928a2c2cc811eb09665482bc549ba0cf8af675612d4d151d1b051c79264079584990b09512bc913741514bcb0a8e2ee18a57a0e55810703895e1466448751d9d584d10b8b222e22fa3c82fa366a38f2ce9a2b09352ccb5354e10bb8ad55c5844d5914bc0973152f15c1611612b58f55c58c25d970624be91a5a8a155d2f23ceb)))
(br 104
(k 8 12 0xd51ea0e15443d5f420e70834aa89c2a38152839c2be8ca558758839c211b55d8f0e108d9c2548f95f462419f15e8d9c2b0a8e5a87188385d152be871848822d1b2a4e124cdd0951d638c90838d6d2caa480ba5485492a708e31d6a89921d620e5dc38423670b66498a50e15f4ab0365715143ac52a925a8a88c485d5f42a22a4c49c2499ba12a3ac71850ce34841c656871b12595490950a309531ce11d6a8992df838c20e4982bd075f40a9544c30c52bd47384ab0758abb1e14a9794e15e639070af51cb504a84aaa2708eb324057a0e3f8c73d4544cc8d49520c328c57849952c4808395631d9d26551324e1375a3)
(k 8 11 0x13f10623647a8e0c91471435f4711e50738411e08e23ce141c2ae1a6839ea38c15624cdd1aa7b86ec5813c2acd986e97870a0e2fe08f77452a5e7bac603da5ecb8c705852f23670a8e04d42165c73c5889894766c7938507135079314284d50172988f2839c27b95e2ae75897834d4d0e14bcc7070a361d608f46ce12845f8dd55c1a67a829a6a8a71e40ce65b2e1b2236544a111b2d46991e70a8e08f63c24cc7047b1e1bc63b4e65c3d4638d38ba24c31c594548d965d354bc15270854aea30417e18ccb9e618f2da478dd131284e146d5706588d8a10ab18dc30cb1aacb86c8a894216d46cb51a6479c23ad476c4c3)))))
(br 151
(br 132
(k 8 11 0x16151c4914726451cd505844c8c62c5472bc514b082e8ab23c544b09325389a8a29926585585597a0c91c419a5591e1924c9c21453244d44d59d11e47c28a5598a6a9967b8618a10c52c21469a9561451862cca736410e598f70b0a865781c24396618a7b828cc52bcab15905658515f5c57d3149a883aa25f9aa7986485855732c2de61c8716155c2b54730c04c98aa296130c970c916128a65a0e02b56d3240ad544c927447ade2fa375610509c22b264a8a5780d1544b0b0e18b47c5a56f55cc316f2c25e83b8265590c1a0ea893a514c92fceb)
(br 167
(k 8 13 0x565770b498a2d4564a131c16a06b304bb9324985cb065f8159154a10ab26c2acc531c4d48f8b495919215946c4b956629967b9aa0b88ac956538ac98e618514bf3e461c46ca119613511b564a131cf33641025a8a106490e2bc2ac6494e6182ee5790e1922aca732c2d25084c4a16840d95c4a14d4124c931ce10578a7236618544c931c2bc538584a730c32c5a41bb5a344c7384564564bd0b49566486582f47086ed698e7b81971458b0558ba6594e2d224c9a83dcd5564af1c32621691143898a5f9e66e8a18bf1cb02ea3e956e5b2e0d5285770af1b12be3f499063d215447eb0e5f90e1261771fcab03f8b627c5841693f57778c630e4aee498c38bba8632e9a9565e826ae58c62ee559c2538284bd19206a8c65095e13160ccb0b4aa2382235350c9384ab3dc6d410e9ab061592843e85ab6a4981fa32d834d4e104b0e1165125e907f6d4c931ce3)
(br 195
(k 8 13 0x4c4a881c6a6b124c418e708639d638d5132412e27ccb0911d6578c737415e3dccb11f20e1c2e086c8dd1dcc71c655862cd5aa2364244dd04791a7583255138cbf0559c60c90b92acaf32c071b12a6871c2ad8b1ac16f62c8747ca1aa26498e1d65f9a20b0b1e7186e83886c91a719920fd2ac584cb05c90263c649c67085c8ab0508e66c84087935a65cdd3cca707181c64299270ada1c20f33ad891910a55b5714d4664c4871a42b28b282fc2fda75f4ec8f228e1aabe8b28355a75f5ef0c49b95f4b2bb24783e5ab2fe2e4d1584b50534a70fd31c18e4d9ba7a8544cc9322e41352259909a932c49ba06b28429a5094e6c9e62c22c24b8b788f2bc2c2c185848d47c3250184088f1dd6f2fc06b0ee649fa0ee5498e7585845843751c2c2a38b799243823d6f11f5842c24690e5784389b0f30a12a27e8d60b92848f31c31c2a2b794206c86c886a391a2e4ab0a893209d544fd324a7384c3)
(br 104
(k 8 12 0x758e30b29575c5450a30639d65f8638e30c71d638d893254d0e117e028ca730c2dae19a931ce109d0610935fcc73acc906098623630c2daa384c992639c20c331ceb37551061a8e09d3242bccb0649d65fa0e0ab3845f80a3544c9384146709ba618e329c1ba6181326e8ab51ce112106e932136518a6875b16358bf9652de8f8b799b29aa1aa26498ed1871945031c758e3624c9534384be86197e3522a4dd083b6620e31d8b02759171c6458b352b781d64ab52645650639522864eada64aa21ba0dd384a90e12e42fcf9585b1)
(k 8 12 0xdd17e2b237451c649c26382ad6332e1c26380fe55ac6396579ee71819257a0e31ceb05351b1562b2534a10609426381e4a71ad31cdd3d40432bd470a6b5a1511ac3249b3f42a25091e638a382bc9937426ab89423121463167eaa26494e7080770d6569922ea1c2a8942374c73ac26a6649917214211b284a708d94e31cf536454465c6ec279322366c9e66e8a889d12e2ae5f804c9427e992a898e197324af3ac324ab84589d51c3241424c8c951caf02ac675445786493a5381ba1aa50aa23582847d29a59824864a9a0ddad0c18b346c172508c9544fd02e5512848f31ce16c4c3)))))
(br 163
(br 123
(k 6 9 0x30e424bd017f6a4b523cc70668c9425073842944780f661c8f26cb505fca123d5d023c9b2d418a5788f27eae9966a841cc396a047b5e1aa4fafeae85bd0709f09b23cd5424d3)
(br 99
(k 8 12 0x3f4a11920c355c8d9ba08746c2d4bd0478ad69c5ecd385a45d5fcfd05794223d1b30cd33d434e08f8fe61afe64827d870cd5d55717f36a584cb0c389d1a7050986bfaa2649fa75816930c8f2846486898313e2c25599608905a90e28c9962416a47ad26a8509a315f1922855d0ab186cb82e4c305356930ca10b3b122dab485fd616a4b523c1676255b0f495ed48649862ce57cab3451b0b0864b562c28d85a4a1192a88ad8ad8da11e139a606991ef388fab62fe1692848f17f26daf68cc30c92c2192a89a217f5a462409f6ad7f5a51b1a95455d029da74c46a5510b5585873f4e1)
(k 8 17 0x584a70ab344e10dd05a8b494247855c4318717ca704f16161cab8bf95e6a80fe5599a13a538584cd10e57996709861ea1450848c35fc9f35426c618c38479864f9fa709a61fa1fab082bcc90cb1fa61a8a7581672bcab08708728427e51956ae9c2021d5134418a2851b574574bd3d433e23d5f0ae93629c344af5fc2bd7704da3e2de2124fcbd95f0d167c73084abe5bc9b2ee3f81c43ea12478645090d15cc345772bcab0c4b6218557cbbaba17335e67caf2be11e3456f42487384d30544876fc38464aba1a22f409d2bd6f325093ad07)))
(br 121
(br 131
(br 132
(k 7 13 0x196be85f4b0935314b506944e95e6289f996559c20a29665a9b219626a5982cc711693842bcc52ac2d23995126a0915fcb498a5f9aa08f1562bdbf34e0a2ab257aee03c8a21d4ab11a0fa6a8508c505fb4e0e6af83149909a9726abde3c8508628f2205ad32e03f8b52d2c5abe4788ad28bb8af85855f205b30a12d2ac857dd514211ee0814ef1afe17eafb16be8e22b22fc0ab6fd9f1595dd6f21cd3)
(k 8 14 0x13e2fc73024cc734caf16f1ba1ba5f9d62a20eb545c51710d529458462cd5896184594b924db30b2b761aa544b2971695350484af0dd3acc5aa21d1765615f499033ebe91eb086a834c4b16118446b66a4831501847b96b69710d5525352d42f432c5a4c70c71725a4a116126a0eb2cc1e4af5f411e7b98e5a9c216611e6384857d2bc1c2be9352d40a1b9aac857857bae3b9691c42e4e101e5cd5642bc771725a4c52ac5a45a85c9325f9aa34e18ec583acb32d4d90bf80f237afedf95e27e11e5fc9fb4e1352fac3b7e37e284beabecf85f80fef1b7ebf8be8d8926047ba619f85c2585f78c936fcd599757d8b0578704c4afa4c8b56b40c55f4af65d7734d5d))
(br 123
(k 8 12 0x2bc424bf0bf169284710a897e292564a14d429e638af0a798e15d5146395e5584c8ab81ac916ac12239afe0d28e648ad28497e628354af0b4aba2fea798e04088f1ec624b09066286296618965c0d9ac25cb0e53c8f31cb501e4b53145bc8f16614f0dc53c4d31cab3841322d4bf09116a578988b086289346caf0992fd4f37408f1ccc71c91525ec23cc72645dcb50d3afe05393ebf8bf0b54fd7757428463d8b09a9ef0a297ed68c791ec5afe14533a2b2508ac98ad682ac9f65d7742423c37831cb490e2f64eaee16962d8f062dd963d6117d04094e24d77047bee1453c647b8208f80d8b63d7f53cd3)
(k 8 13 0x5dc1fa4c8b561c122c38b537415161c990d31fa5a8a8a126a80bc17f564a1155350a48992fc524b49427e8b49a513a6282b262a36292135565750f506294a3f46b146608a495946ca13642d22682e4af1b32fa8d96a26a07eae28da6226a2d2beaa2509c205248126a2d237c06248cb04094e2ee4995b0dc37ebb82d22eaa24c57d02ea3fabe17d5d57717569c21565971bf02c2cf98724c3b1871ad5f15b05e8e61d86b69c8f0a8abe5dc5dc5dc936cc0d969d712be9a81aa508b15a4126af97717721cb95f4fd34cc7)))
(br 97
(k 7 12 0xe13f40479a68d9ea0d3b167e83e89b15b23d1b3855f06587597ec387e8b09bb0eb32d8725c1c2a685343344e9920d38f2159a67085a4a13acfd29c1aa47808d3ac70996c390e0eb32c0cb3acfd65c970bf9c20eb0a11927093a304fd31d8308f1a721c14a2fabfb0e4b834da30fd75c1595b54d0c905c94234c8f3f5a70eb18235414962dc50a89d63857d3f57f31c18e758292585872ea758e13f4384d50dd3055757d1f)
(k 8 17 0x23650c37e344cba3670838ccb0e328d3f006b2bcc934cf507f33e0d11fcaf1691ad32e344af34c75c5196931ce141c1ec2f6e08b92d26585a49fabaa68b7835e578bf35470aba17e84a0e29e1aa65a367b81aabf82e5612b2a1811e698c93d45a4ac821c99324e315b3851b31c0c934cf50ad98e7080c95fcc73f4eb47c11e6886e8608758e161cb507e8d93855d0e49af324d131c5f81a22d4c93d408b2e55d19f4242c41424c83e8ba5a81f55d2e47f068ab6364c708497a1a25c8c59993ee364ad96a479c269a0e0ac8b489916a172689927a84fd5d2121661bc9a83d4b524cfb82d57d1c44591e19a2ba19afb8ae1095a4711892ba458fe70a0e38c38cbf0ac8ac9ba0d141cc93d40269975a51b53c2a246dc341ce131cab11b0a1823d5946c649c617f35413447a361b27e9c26381fa639c218e0a19926395a0c7324fd3ad1f056c5a83646b574e131c2fc3245a83f4c9574c73ad0727d5f))))))
(br 110
(br 175
(br 111
(br 106
(k 8 14 0x28e28e2e209a688de4cb122d61642d5670b12cd690b49332042fa132598ccace37a7a1991bc32acc902a18a18a1baa1224848b1695f45a56751d6116902ac9b2fcc70c10c71bd710674b38d62ccad204244ab85598e688568488ad76c314c94855100f262916545210c29954849ead609b286061c8b2c5953152127aa3a9216969450d7d06282ae3cafaa1b720e6b12c690a09b116df8e3524132e0841c9f3142ad8b17f50def13c25c3149b0b3a9e578389672865584d84daf6644b31a42ce578a195613259855d8b17d50cb396a418e082ae5aa7a4fd8b13f59c10a6089fb4e53cc51571674fd435b5591510c718a64835a3b97e0f29ea922a20b5265c115131438d4356535)
(br 100
(k 7 11 0x439af0ee4f8a18c526cb115110762ca195a2d259c57866a928d827c16721ccf14327c972b4e30335491811352feba8bf5445258b2ce292a195a6385247f0e2031c9b0851fd9154431c83b1635810ea88fe1c5671350cd16f4854908390633d5950cab)
(k 8 12 0x1f4c385886293e2fd570bf59c54425cb385447955d612042ce265512928d8358c10992fc2fc8d0359824b9562fa0af1ac59a8e0b525c2b4598379592bd6738c13520cad1666381a21743444b4f4991072ceac850c910991f5350848af29e4184244719f50c839671ac59a8e5599e1494d419aa4851dc32d6b090220e1361364d44716d41d472ac5246055131c1ac525d50c713c18e359d62a25259d1f42542acbf0ac87f26c7d0a493b20416b4f5072ac5441349b31c6b62c2c41492c48d1c303116a3cb560a48eec390715155c735845251b3144cc2da55b2e0f22055702d1611d60792c56d2040cd694470e1b3246d972ad470990aa1223f86c84d26cc72ccc3)))
(br 113
(k 6 10 0x143236064aeaa198e04ba8646ccf4fc16a5f82d6c4932354af0708cf2d47709919e06a8bd2656b1a216959d4f2bc8701751a4875ac7f0d133c0d11fd51324132a884289970ce131d2f)
(br 121
(k 7 10 0x5dc1aac392e15953d6701c58726461c4b8c3aae5a81e55730c2365a9334fcbf0bf0670ee0b1042c084d25cab03bab2524d547c30ca78a784b96a6a99e0c3484186b09020c792127cc30908f225c6784d97e5a84b86197e699aa0b68695ac7f17e0bf08d0bc7a921524c32ad07)
(k 8 13 0x30c27a8389786989f0a48fa47c9741cc30ac9321925652f0b541ccf2ac41d1b08dad20b58d260ab22a21846893332441ccf06495a13d41cd312f13d41c9b30cc7070c355874bcaf13d13e1aa27a4396a83827a5586685a4a10c21564aa7a43a0e6989e89aa5e21219aa8a0e0cd51c33497aa28d816a9eb1214f1e5692126a99e1323d44bc6054321c6481aaa390e4d459c2cc9a84c9df1eab58c49b504cb16ce99297aa225e35483a7ae1883ab6639c215730c2ae9797e1162b47093502b48b30cbf41c0811865fa5e01c243b3a2923e8c530c8141d6114703d9920c35d5572b413530c38642468aa26495a0c31ab18759dad0bf99268aa24ca5e1092f43442ec56943424c90e130d0731ceb))))
(br 190
(br 100
(br 162
(k 7 12 0x4bcbb5459103dc8107b9423689528c0f7284548da6583149a85adcd3925a551254df0f7067a3628e21297aa250ca307b94265815450ca8b624a9be2eb3a1576c43448482a25a4ab254589bece8e21c96c433625d2f674344286544a30f24a8ab91b6a42ce6f87baae50d9d604ac9320c53dc0da5889937cd5)
(k 8 15 0x254df5952f50c37c0c15ed650df5a4ab12f1be304c751c2d27a4a9070ad2d6a9e9885bd650594b7b62a7832d4f6a5750baaca51c5d5576040ba9beb2a861912eab2a8e0873dcbaaaec4a6a0314ab19ebda5e06fa622357b0d55b4354c551c1561569785599e6fa86ac8989830da91f18967447c83a864c49f0a1a0e1ee8f85d4c71eea7956b5837d31286678344ab9be16f5acab9ee1aa83a761be28623e33c61a0e12a6f95619d33c6f8a79ee8d86059d0c489946c60b860996544c4daa9eba98e05644d704ce9323dcd551c186608d51966d465c638d525c1965082e92a5586886887925c1b4cb8d10369aa3cb6a4c80a337c758f23985f8eb26c61870c970f611a61817e75adecd90e0a11022c6e08c232e3b8bd96f28cab69c2624c88d3362c653c9760c2648483c9be1526899e0d137d08862838d9d182354090cf1c5c30e32fc6c43dc539c60c3204d563d3b4bd51))
(br 121
(br 84
(k 7 11 0x5458926611b584988ab8b09eeb4a9e16f30ea8945067ace2367ba9e28a2ce2367ba9eec8c628653c4082d298a9e8d82662eb3a265450bf1020998bace89951419ea7a36f78a794310246c265457647906795146c262a79512ad970544af2ac2ea9a869a8a8382ad353dd6b)
(k 8 11 0x55ca78674244d53140adb02e096269a8a0cd31448833481285510c114335427a50d97302d188fa6606370c1a66a8b4956cba9e15155ca183dcb50f737da30c123e9983dc26b861692ad9701b84d2ac6ab5aa7892ac85794f26629c584284384b5354514315a514f5ee291bc1bea7853cc506faae53d514bc2a26a94541ddb0355455ec186508c5544a30d5098a7a514a1b4623e998bd8810578810cf75c8317e34cd553d591e426aa283566aa6a302a2ae2175236a7a62030cc08e6aba6ab08107605675140b598246d714c54f13d0b7a7af487b8a3304604b289234e2d6b99351023caa2cc858543046d854f432e5acd54d557047d6b036b3a40b5a13d2ac5cc45102cc8408ce98b23e6a8b79569aaa2c485455728616f4f476545286d188fa66197146988618bf2054f56499))
(br 103
(br 111
(k 7 12 0x684545890632c412a62831962348b0850c6335428655850cb09752ac50cd518cb1564151344914241672cc5a9c6048543564b1090ab2489aa3c89e82a2248ac96acc8b216a1bc950b51229a8b29572a212225450c6d5642ea12448aa2565ad14327663c4f4ba95951d810dc0ab122ac8b215e10ec08491229a89e95913d34c286c4a6a3689a027a38922c4a86688a19510a31662d4e31592a24d4d51e499)
(k 8 12 0x41c2d55905aa864c8c70559522ce4c8ab8ab32c2c2a78a89692865854713d55cd500b316c08c6f66d3d55c5a460d51169183545611694f54746c2a413d0dc2d2a28f2d196a1471463c8c193d264c302a2518921e4991612a4d106756751413250a7a84a0e7084d4991520ac932a28c088d8709aa3ca8ed182ac990b0854aea559962c22ea584a904c4791bc9946c66425ea29515a4ac9aaa78508a90ab26453ca299627a06351cab05d0b88da4ca8a838708c292216a384629326aa127b85a84c9a20bba36388509aa1aaac90913112f65c1b44d0699d52bc5a8f23449953ce3))
(br 97
(k 8 12 0x354355890544776743144d20428ace9752c4df0c10cd16a2c4488c137c14f4bc1827a88f9bea3b4e1be41d83125591071be3542ae136a39be13d3849da0eed841d7b090ac2b685d4a11aaa894608112f09147cd537d591e44f4a2855d3528ab882ea6fa9e98833a6fa6ab08135764baa62a781bea390760c9e875a5ea8b320baa6aab8baa8e2ea1d60ec5185f85f9bed3a5ea8829c35aae0df51cb32629eb1212f2ac51c34c25cc56ec58c6983caa28f9be18a081734d1aa275ab24c85146581024b8bf544994bc23462a0e23e19a4f50738418a4889e8a2ae218ac282cc9b1a6368ac9511641516ac4d2049937d09)
(k 8 13 0x8313261c9a8aca8657805598aa295153c5aad20b8a5ea7ab2136654584a8b0e3325654f0a8b326256b2641a6315450578c505fb82205df26448aa2849ee1511511bc28d35264132268544997c4a18a889aaaece93e0ea0a329e6285859d26c9904d8ea29e2bc182269364c93e0698fa26cb10992d4871611431c41323e9a62864d956a389a81a2aba7ac482455142418aa29515a53b02d47926c18cc50ab0c569c1a5715642a248a1226a0ab8f29a90958427accaa21361a4b883dc636e5592652f37c41cd48b49a901dcaf354f71452de8381634c4cb53ca8a3e1c328c8f8a29ee19a2b663a0e4fad609f5ac83a760d51566584082accd27a69835455ad665a0e05acb5354d33dc50c2a4cb021c91424d50f727a1565985448d94370c6255b1576a487264c751ce1)))))
(br 180
(br 163
(br 141
(k 6 10 0xc30bd31c186838a7853c8765cc08428a7946b598e32a30c3154f212679c21c22cc19e3c96b2d40c50fa55b4632c314cf53cf70870d32ac5440876b55159c62992166314c30598de166315c133cdf)
(br 162
(k 6 9 0x62b2a8398625e14f4bccf16b354f70f708d4241ee9d8cf31430c164b134c33c2b2ccb2e5ad5137c0c75ad9d18f58433c6390a0c75accb0658848e2e29610cb04ab22618255092ac25e61902cea0e1026645ad85354e1)
(k 8 14 0x9a4d8cf16b20e6982acb3067966698c537c32a674bd27a7080e170c4d0e15ad2f0cf37c2bc41ccf042842aa2978b5a0e708588334424ad2045d4b5962618a896723e649be5581f4d318a0579666982acb326c629be384d566410933c34c709868382a248b120244448bac48b1674c31671514c4c937c35a17b10a70ad69784d8c537cc70384c71ee97821cc341c7644c5890a324213622451a76ce898898b120891469db3a619be408628b589b31c16b1f5a534c6740f25993633a6981e4cf314df18505eb2aa89c26aade33a2cc3542f59d06583c9aa7b8354cf37d9531432c32ac7a0e0b35ac15ec28f26a9c22ce6142422424598a59d951090c6604b5b3ac485ad9d018c4b87d6745986a98ae1832238587312cead6caaa230225e302e998a0f26059d5b561)))
(br 167
(k 8 15 0x1aa4bb2eb89be0651995c51b28a678262514f76cc46ca2b1e262b28d9ab27984c44c4f746c5146b4cb9ee798ab86a9263242c2bd8bb32ea28ab8dd8ba8d28da6267aee0c59567b8c58c518e19a8f8314d506595634cf33dd490cb95737c196558ad0d35d4c74c56b00a8946649be40ade38c5ac2d67baa26aa760d518e33c17a37996d786a8630d51f44c4cb2ac0c5324ab1612f42f620c9733c2c26299619e11b2f4678fa0cf0c92acc532c3775c31c544d50c5585210d54ec4c45148d2da16115a618d50acb2e5acd6992a886498d2b2629be0508508c66a82e2b3840b0e4497a16d30e43992a89c62f62b2a886a91b6b430eec833c9dace3ddc318c19ebd832a6b48163cacaa23c831655ab2cb9e60d98de5d8b114e2ce578cf02c2379763e8a7037996578cf0dc9d8314a29aa18ab093e18e3547142a440b9a61545054b2a18ee2a6235e59c63cc5584853852f)
(br 162
(k 8 12 0x8499e11b3cc254cf314a885843146a86297b2a279ad6b785a84257b5848d8cc9495ad770848314c937ccf018a23b365cc314d35acf35fcf70cf01c5c51a12b45ddb15fcce9e68f8564b886c5712b267b1e05458f5bcc33cc2d418a384cf425770bfb662fed08102ce98a186708e18ce976a8b1e9d89e8629ee2de6182c4d303f9a6c585ccf72b2629e62de0b53dd9d1852843dcc53856b41c324332d982a4e163c0b098a3c9e605db1e378639027094e32e1bc4988130d9501ee62b86318b996765cdf06491a0c9164b889531408141ccb9d633c5c4d50cebaa64aa20a70cb1862ec6f63c354810428f21025d99270a121512ac3dd3b0c5354618a88f4b3a33a544a10c70a33dcb3185314e15ad2f)
(br 164
(k 7 11 0x19e2de19ebb93b1b30314ab922276409bed09e61be156ce8a895a06f34c4ec5598a6a81be6a82bcc546d7f03798a34d6f3cd6b3dc183584c30699ee6a842577061c635456b09d8cf3dc7d67434c8d8b5ade50a0e02c4f36656b18e0378815acf35bd1f)
(k 8 13 0x13eb7b5eb58b3a0e0f32d67b816b2f5891aac5a0e2de2122357b2da97ab213b16b19e54b122b24ed6d18f2760b33dc31d2f5ace155d3d03cd6b47c1e6ac8324ab2aeb59be030d0760d8f0df5643167b8c5a0eb5a7a18f2ae6a88395762c37c1be408c919d0d36ec3cc6fb0eb59eeb7a760639c22f6814bd20438d8f0799021c6c7856992c38081124e1324316ab841c5f8972058f6542c2b186ab1e3258730c2ce79812e55c8130c18a3c9aac786a9cd56446c59dad0cf156cb9926f83843dcbd2040df30d6f2360af384d563c1aac58c48d55bd59055b160c73851b0b6b5ab7992848164448c929c191204312488814242a428c8129cbd18b18b2762aca7324f70629aa0712acc937c2c2ca86387b8c71ccc8b3a04397a236d498e84818e2bd87644c30638d69991259d03d31ec48b2863b3a4287759d584a73856b4bd51)))))
(br 185
(br 85
(k 8 12 0x18647c2a261a0e14941c51ca1a5e67859d4528e30c5385152f47c212a29511a6183544c341c4d4306a89922c22c2ca897a12a399e7082c29a9594bc1b15ad512b28f8292d990234a9a9590df95e47c5153f5ad073cc0be2bcc916f2ceac8234cf60c2b2a193f2ce7985451f03f8d365446a0e1e61921a2a2aa2b3ad62ce58c59d7b27e1974d545066545564c382b243b8e32ab1acea1a5e09b10e308579460319462d44d469a8a5799e10e2bc6989b3540d341c6b19708486e4f49b11a5982f8a8b32988a8a3e61a8e6f8408a899211f54410761daf5256b11f12f37c4bd0915128ab5ab21af34c32c838b58df34dc7097b5e1dc9b00c6d28c941d090b532c59cdf2bc5157751cf7)
(br 106
(k 8 12 0x25e618d32644bd092bc16151c9a93228a2c2a3a12678ab85459d286838525072ae61850d5913560c4d459d5963ccf04d57151466450d0958430a6293d08faae9a9435652f034cb519519e18ac193e5784f8ce8971ec9b0358b326c264c530c50c106cb841a86388d313643a8e6f8314bb1a609b37c2d66990ea3828a3798a040a8a84976145314df4bc04895e629be0eaa8ac7818a41a8aac83e96718aa3a12679ee2a22c25440b58f2a2ac22e2a8932cc830d8f040aa26f85ad3d1574d4996243dcd09351070c53dd6b52426ad48e08a2a3ed1859cf714347d6b564f3)
(br 141
(k 5 7 0x13f28a2921ee1ee37b1e14559460d51324cf0ab9a120428a5a81024caa26fb1e06f2bc4fcdf5acf3)
(br 162
(k 8 15 0xdf33c18ab59e60b3b2a6942aedcb6ab884bca894e2a235829c579c2b3859ca70c37bc5ac9790628e7598a1593cc654cf50dd92646e45acb391f5c447ca1c022a259dd92b41322122eaa20c362ca1ad61862ae6792f325b112f041c6b62c3acc530c1be135c30f21eeb59e621237c3844d4df7bc292ca8df212418a39a267ac215737c2b26f82bc5399670a5e20e2ae0be70a5e618e60832866f8057946a8b3a6fa8e2b2978424424cb4bce102cd470ab93258435060d9d51dd504c98a7585459d07157f5649947cdf30c50c8393512f32425e849ee0f75942e84bc994d4306a8992332214332cb98126450d61564df33c55cc898325e1321ee318abb0238247da356414e838a19ef1a441ad6798ae1be15937d4725e25e7089784845658f3ad0706307d65c3224586a3ac28e41c631512b2cba3e6f9860b5ac22d6a8b3220e3dd491a31995ad593cc81)
(k 7 11 0x2a25250701516742a2ce90e379868384d8519d62fe41cc199530cdf51c3066f8ab8aca8e61a5e0c4aa29a8d1ab27983852f12f30c25e70831451ce141c062a0ecea8e19d306a3aa26f98625e2866f8618f725e37c30c524df135c30caa923c837d515acf320561)))))
(br 121
(k 8 12 0x5fcccaa20f74d4186c4ad6a486f85f8a18a18f2ec98124c21c524df143149134664a48f2e183dd5760535028690a9283ad62862a21bea1b120b5a4283829cc50cead6698544c52fcf75248158425ea18595312c2a78cc8bd9320f75aca95445845848114f6843dd35037ccd47c2de90a0e16f6c4bd869a427bad6a4956060aaea881e4a1ac2545991610df54458403998a47d353dd512658909f8a8b5a5f85ad0748434c2ae5f9022ae2eea7b420df5ecaba6a0e615e608629776542bd7f5acf7524d50a71754c4165264bf4fc37c2fcf75251b)
(br 97
(k 7 13 0x26551205075846388d85452f26c46c839a67a83551f0af02bd51424d50c70c72ac994bc27a15e31d2f545073844ec60c4ecb58d6ce8b5a3e18f5bc524bd8c7242b593b23e03b8c73256f03ba4231d6b4bd5106ab2e47d5709aa3e4ec3158311f63d4f0cb97f26c1aa2ac16a1849b17ddf0c75fc6b1a702fade558c74c4354265613143551f51cdf)
(br 106
(k 8 11 0x25e4c95e34c15126450cb382f547545094bcc712f38c1572d56d14f5c46244ca7a062a5ea793d04247d67462a8eb0864816d1852f3254f063a5e2aeb59df0a39892f462535304990b598e4ecef8245ad05ad2f28e4897ac8a12a8818a5791f13518a18a6993eb584d85acab314658b59a6a3816f34e6993e2bd6b4ed493dc5246281ee578875259d286038b3aa899527a55860c9b1970d650c8f90e1df0b165d9d23e55a8e26a14322caf1a62864d89e838c69ad6a4860aa24f8485512923125253d2ad3b0655430caa8626ad4932063b2aa1a12b084d4cc93215e28e4d8ab42418e438af14318a4f8ab325514bcdf)
(br 112
(k 7 10 0x31c31d1b066ad628e6399613d31c0579a931d515acab27683816b0baa898e8383256d189594152324c754431c204a182a56b544bb584850b58c938c5c416c43ac20c92ac19255b4e14e69443871d9d2ca648dea898e4c829c51cab584132579c646c51c2ecb5aae28e0876a56b544c732d2f)
(k 8 13 0x62416b1ac4398e54810297ac219635a2ed2f31ceb11b14710e63818ea8a5e236a3828e63aa2062a9e5452f09098aa3ac2d49522ce47c46c58431d5129c59cb52a446c51cc726589181063a5e32d5105ad514bca3ac2849ee097a62a884bd51015ee18c71d6a8a5e4cb1225e6c9c60bf14e1211d69d93e6f91b0a92fe09321c37d350932a41be43936a38a18aba6a5b44d56504297a1364c8b58a3b822cad590ea8a5e6380a8a425384b8a727cdf4ec18e1c43ac8d5452f38c062ad6c296552437c63aa211f2caa481a2908c74bd511490b2a5ea8896e08658a4a0e17b242a8a5e3b88d9070e332c19a2a2248d91514846309894351c9b37d952acc9)))))))))
(br 105
(br 175
(br 111
(br 163
(k 8 13 0x618572d430cb910eac85a4d51755f53d02e5b90de1864daf60b930c186c4956d1a4206aa125a5750779563553d04f4952ac1566889b0ba95656a0e236bf8254c33bc6b02b45ab4e4fccd0b495e304354ad1490e15a4b54f48f674169645c70ab1ac13f4f4b50b15a5d733e0a499a17f4ed2169c16edf82dcd57355913b20e15635483b8e1696cc8d84d8af3557f1bde502d4d54f42ea5c84d9aa908b489f91a58b820b765c67c26cd519e83ba659830d0708f08f20ecf8a499f30ccd011e20db353ccf05356d5a45a986ac83aa61cc358408b2b4c31691924f9aa9098a2de38e53d750b10ab3246242e59113e53ccf066b6257423c83ade1aa3347caea36b3e05b8396e6b86beab2ae8b9ade5a8ba9fa1615f41ab5f4caac2c08cc8b71f21894f4b0afaba8c49b51a35f55d48543)
(br 131
(k 7 11 0x2fa15d9705c90e1695649b5bc67c534cd0c496605c9661f867d6f1ad7d26a9e9c203f936a186886889b2d2b78d664817d1f40e48f0ae9eb2e03c88b2b4d509b0fd21c9d1ac2b2a48bd8610b49c24a8c696a9eade61813d2e4b32640834d4b925415972d630c615a5b4c323c0cd70c3259f13d0d222c4b62c0951f4358ac91e1a85648f5b4c32accf)
(k 8 13 0x1c61755bc0e25a9c61c62b93e0ae1acf302b86b72c17e5d56f101af217e62b562198618b39635823cbf13f286c88544fd5d462c172309091b4b489f98b2865aa7ab784f97d09dafa316b59aa324e301c6b5956c58106b5a7a3e82ad8b2d647838dcb04b33c2b21188f07f26cab50d9721c2c417e6a8c938c1927c94912117e9d9ab0b90bf354649c60b92f2ac8172c58c556490baa0b167c2c47f242b699ed387e81e6beaba0f31fcc68be8834855950c1c6aca9209d0c11757d2b29eb2e4b833c3f82f71c2bc485d710ecb8484b91dc12ac68b538c15e75c43b2e1822b4264b08c119e5c8ee10e16a62c2d5435640975fd870d171d3d38c7d0ab0cb8b63f44b05f8fe6cc4f44fdb365c7307f0babae2fcfd58c75c64490b4e0b964433d2171d3b2ccb7)))
(br 119
(br 121
(k 8 12 0xa7b6e67c9f8d38a7baa335592fa29a2369f96b0ad97e9a8575435f5871dc48448427e5c916bc89f84849361c50c1352e44b33da732eae86ca124b83341265acd5484aca9217b354b0a9a0c3a42c59770931ab25c16a2f8498e647b3ea182c59116a1aa2fad78fa0b50e6cf89b0bab3e5bcc323ca1a7a19f1b46c8d996b2d53f41c26a5f82ba6aa92535210ae9aa535590aca86242a494d80414d356c59424d4264c085bd5d23d5975407d24d4d27adf8265352424f42845e8c5172acaa21591620b95752150c3553d5f4c7)
(br 106
(br 97
(k 7 10 0x26abf96b0b5b0e4385682d6a4a42564a104790e2d690932638bd84386287e942338d98565751f4a691ed38bd93d19abf8275af5ad471590b55240a8b2224ab2081484b7840b4ea494209b0a3a424795a29a2f6a49421d519aa496a3c84854727a5c85352134e5ec4f4b526507)
(k 8 13 0x14366c15e5088f5ac10722c20e45836d984584389912e51c1b66c20e5089718ccf08d8336cc21c630284a1b0e43857a8eb593e1721695f44d59f32258841c61d4351d21023d0717d50cb503eb3a312a1ad69e80f24c8a196abc80c769ded2ea83841d9f50c5bd1b574a786fd075ad592ac1cc4d46d08646c67d432d6236242a192e2921211ccc88cc87eaf2a78c796aa182e5915ac87029eaca9a8d84fc4396a53d435dc0bf53c990484a150cfd0b523c53c21dbf5acc70a78a78ce2f647afe14f5d5430334b52bca7ad6a382fc4c83085f9faae8e60284732fc284b922d910bf1494840a18fa47b0e2926653f4f4b541c93))
(k 8 14 0x838fd038c9950c38cfd1772868d93e2b22b243846c71aea11eac92a050a0eea88d843a0edf9625581424ca861c618ec59613f413f62dbf41c41c565430a91b22654d46c931a70baa9e18e5a890813cab0d924253c9710ebb94714f17221cc72654306292e08706914d754715657715931d1b05c8691064c83e8bd1b216550ca3972ae8a3847a7a848a48bea7a18e0d84f1471434f56d1065aa0e6783e6b4a8e0bd51cc708f34e5ac65c8714931c1722d2ad84796b6bd751a71af5ad2151cfd0485ab2f62f6338ba9595bd4718719f2742425498e0a93346885e91e2f662ac2a68484d11592c266a920c726c4a87d0bd02d587204cd23d3d41cc3)))
(br 121
(br 131
(k 8 12 0x1e75ec1326397e1ab61cac866ade32259575012a50b3eac82842d45cafacf81cc624b57345649562d21575430b58b7334142bdab205098215a7a98e58414274c730a15ec5acb5355215241c23282c465090b225ec790e170cd516b12101e46112ae9ab2ae85a479152364c362c1692423c8a930d615340b51cdb315926c5645655d67d3f0930fe06ec584799f0cb8fed98e617d1fc6cc8f26c0ccb1647ade2e29fb2a06c89f8e6ceb660a131c1cc8f67c11e2dd6f62d6b09b0418fa2f62fb3e0b75bc0e162d691615ec67c35a5bb16b7bce388bd866afa0715a413d7b62c2b426c16b9a6656f6940932e467c5ec3723d8b63d0904b97226c5f84d84db163584d8ac97b0b95458b0b76bc7d0cb95b25c5bcb719e09d26c4b97e50825c13cb6b3eb49752f633a6bc3842dcb51365ed8b5bc8f30d3d)
(k 7 11 0x46dad19c2d6142478284932d609d6dc8f1ad5909d29a58811e578b934662c9309a9fa29a47ab65f98e02eeacaba6792e17912633cd397217e2b25a88f1591f51b13b2eeb796e9f85f4aca9e29e2fa0619fa5fa6ac38ee15d5dc6445457561c971c71495dc2ea568b905f0e629a61866f982d4cd06caf234eaeab2eb82e4fd292534bf2dd1f))
(br 112
(k 8 13 0x23635e65c56d4f31c51c9a94d41c50cae94d16926a5355b05996e2d28391619e1665b90763d9106a8fd64416a5a4cfa8eb081fa64af25a40bc94261a0ecf84584a8f25a42dcc91f2c8a9a668b485856f2d2638364a194d2dd3f04a96e1b2584c486747919d2842ac8f5a4584c4b2a06b23c18f5a48f24c5bb0e5a823c264b30c69856d4255e92e5891610a1124cd8b105bb164586342f59d7a4b88fab4ad62d226c33c5847d2e43643649b1611616bcb923c2fa53429a6c9aab49426183c88f0d882f449675692850941d3d)
(k 8 16 0xcf17d11b53446c372f99d933a2d2c8a8e4fd5103251b5342d283853d4731d5121c0b595d0a153cc131d4d02acb533c53c38250aba6381472d4b91472accf2640c1574b510e5ba8611e2fe11ea798e8d8bd82dc995ac3045b8bd1a30e61b2c880cf3249531c6cb4e378398a6af64caba1a351c3243146ca3612a63a9a61a0eac8618618a196ea385f55d15953ccf02f2be96eae83727046e5af30d7d51c33c16a5b98ea4a0e9082b26098e16f2dd3f01b2c38e616ebd9320991422c6d199e14216f1bc6391e5b96a13618e18ec589b1ac16ae699d35e26c7d0c12de1b22e44f19e5082e4730d96443165c85b9b2bd8ce8beb125a91e61a0e9e9ea14365c0feac92e0a112c2d64395917e498304872b264846dc308712aba99e63850ccf12e1fa16b0852eea196a11b2ba5a92aac82e8b50b561d3d0b92fcb74fce3)))))
(br 180
(br 163
(br 111
(br 224
(k 6 10 0x2c4568269660b127c9d8cf314276408b923c1629d8e10908b133c4397208f354192909fa55b320e12d4136649561626a8ac83e86d5d4b95f42e49e833d7f3dc1f2c08628c63f4b151410eac93d0632c51b)
(k 8 13 0x12a0b175c9b0c3b6629a385a323c172cf92e6182558f09d91eb780c65c92e23e46c9505c98647afe67819f68cc9b3ab782c42bc4d992ceb0e5585d4cd09eb4610a5897204f4952ada30ba95658afa1565d4584cd47c47c040b9a47986358a78bf98623e55bae13b25425c38a4091e6186657b06a91e1aa4bb0e55b3e1dbb6020479674ad03856109b8a59d03559d1e5210e14f4b518a0d5484314f73242c29099f0cfafe107674bf8bfc1eb7ada14d2c25148dafed981c23f4ab26c314c32761aa515db09727620e0f2598e61751e49b83d7b2c46f06fd9d2625586a86a9ee27a23e648d52ac9b0ab0ab8ac5ac06ccf04da3e55bae0539723184d9563595e04db2a6b447d912eae182ac9509711f2543b1de1c24dbae05599e19e238334af41c9504326c6b30c2d62aca70b51f45bd3121d730a69aa28a09530c3554f0bf9861aaa7bca6798a0ba972678ba956988be94547d59))
(br 119
(k 7 10 0x51429ab59fa023ccd21d9516f2aca6a0e1935140389ee3d4ab5dc5bcc341ccf0caa0e10e0c323d8f29ab097a0c341c1f5af33a20e0b53dcacb4a14272c2e450879655212ac2ba4f5c3047b1eb097a29e0a130d070c35fccf07baf618ab084787316b6440b128521575c3534d5)
(k 8 13 0x9f29e0a79421bb5a33a2841166798a3c84fad60a68de5684ec26d4d2b4811af109704b90b52848f3dc1722d655a0e3f418957413623c679565a93d2b283ade05348f30d3d0a7ab20b92f53d31d1b3d4236429611c179c254b0b1e2d61b43c9660f2a680ee8d99e1fa196fe8b329a6381425790e0e2f398f29a83b3e0cb47c254584550b794215e1059d26247d731612f5070cb19e0bd2d4848c341d9f3345ac3d4c316e32c6a86a8354c368c8499e142156478548988a107917247b46618ed8548de0af46c6256f2c25ead610233a754951612f50941d3d0478b908f2d6509aa16f1f41723e86f5745ac4796a05aa8a508514710bd584b3425073dce1)))
(br 167
(k 8 14 0x62cd69650bfae218b3dd4d6840c73f5315f4406218565d713e09de708113e6f8cb99e12a13e5f8b131c564be819a47b16a68c9b7e2b229a4999e0b0b0e0c51e426c8f62d4d1bcf76cc2fe6783557f1e67b83540ad23d610ad514f33dd4d63c38c126c9849afe6a838c98aea0c5316a6ab28d80f719d93354658564ef46cab0552b21ee76cacaf61b3326cc96f1755f4a2b5a17d4c5970ba94e17529cef02fc936ccbe98e7e9e6bb82f20b93cd3121d970ab0cb96f21c564a73cd77058b1a5643cc1027989f65ca737c07990a98ab21ea38d210c31c219721cf32c4c70569aa177355491af1c32f6bc86ddb362d4d0ad0b515a378568628dea481bd452c262d4d3ccf75ac1e6bb8b5853b0e6f85c85f55d35415a798d55ac1926a819e6f9561621c16fc705792b4d562d4d3dd3b)
(br 143
(k 6 9 0x32e6f8172b18669c283986a2b1e07b96a30d450564d5b4a1367b861b1ea2ade7982dd450f307096e3cd455bd77)
(br 131
(k 8 14 0xbe9c2a29490fa86319f66d45037d6153433a29d950ce9ee848318cbb666fa8ab182c2be95958c3d433abe9c2ad8675631715bc08b2c56f37c2122c4b894270a8a0cfb46a286f8a95854d30d8f0c7afa06191ec7a8a17d51452418ad2a8acd86c4c321233a186bd857862bd2a8a8ac7ade798a2838433a849eea299e34a2b2cb832e7b96ea4adebb89e94d0a4b2a08f5ed7118f1456fd4d3bc2e2cb96f37c14e66823c2131a2f437a7a7084789e88da9a7a8a287ba9a04242f56175c3dc6f23d8f145316bf8a8ade9e9c25b87789e84f51b19d5846cd8b53437cb986f525870aca8a524386142e3ae23853d5bcab0b79510312b7b2217a7bb16aca7a35e2c2bf89e86f5bd4906cdbf08f3dd8b0bf9eeb0a9a0cf8acbce3dc8f63c3dc5dd9f2f6bf8f48acaf60de565a55bd453cd6b)
(k 8 13 0x30d8f13d3cc514a4830d711e69ead61592ac678b59e60ab1e6b5a9207d14eb5a9abb8a29091be3cc0df70c2fb6607d35429a399becf85e83ee59b8617cb186ddb362d4d2dc0348b770c5f6cc13ea2b3e045a9a47b1679ad604784795614967c9f0c691e9dad66a852462ce39595156b0e1b5e634575894ecdf10918b5441aac5ab2524336c584daf60ad5ac5ad7f6954508f151124574b508f1496947a5515ac544cf85e95ace8a88ddabac4a7679ade2de1563cd6b17f0b7302b081421f49f3545bcb716f2f679ad6a285e4b0877b16b5a9a0b5b16a68ae8a4a120c5514a73cd3b5dcf7)))))
(br 190
(br 163
(br 112
(k 6 9 0x1a95741436a55d5846682346aa120d5544b099ac88284d50e397f674989be28a13619ebbb921450df26dc70b55dd910d7abacfa0e7b8a297b0955853d)
(br 111
(k 8 12 0x15935426cc90b9131286648b09f2438438af2dc2cae095901e49b2e4544e085bd432e4c95ccab0b51922dc2c42b2b29722bcc3098ae678c5cdcb186438584b789899d5ec1824d8b95ccc30a197264956dc820e8f98616a1366a8c916e05ca4218a58846619321aa0d556453c4b70447c8d047b820953253117319f5ed1f2e4ab02a2eb8c20b51f5ab67405a936308b930c3125d4b93253121da70d535216150c23e0f213be2558438af2dc4c42c4311ea2c2dc9865c86aa1218157418a7b9212eaa8992ca85acb6aa20b528ac88bfa42b28a1aba9d84782f66188723cb501755657b53cab0c123ca70af0d54ecb30a79ee1aa23d593142343542f6a193176c485c10ec2f66194f69c2f6e6823cc368c11f5d57b53d59047c6b30d732e4cf)
(k 8 11 0x2e655961142033c37285ad14f27647b821962e42a24c945314508624990b518a848a89c12e48f6bc2c24c82d48f0b1315096740c11fa6388f9951216e50730c20eac8839ee648f98265a32ee31c4f0484af182bb8c721c2ee839ee5b8182aca9e0c756490aba1822d42f66191e2a22eeae9728399e7a848499095056c8f69d212e417b4849917321c5ec1adb71752b2b7b4e15212123c3f4672e433290932caa0e1592d46282ad770c530d0733c3124c8574a799e1a9485950ab0b5121664484fd21da72e434e6194f0628f27bc485a757559354ef)))
(br 167
(k 8 13 0x1de25bc628ad9b4e4b818cdf29c212514d53dc514c302b2bda86d48bdaea1820cd3bc334e346c2f29a945354cf5dc5dc618c68c68f3b4e27ca737c32a438b131c32a3786aa8a7bad60cd2ba5d5612a22eeac84a869c870631fa538da98e5f8bd86f19e15164dbf1b563c5e56b3dd350fd064cf72645c84c863982acaba332177305595ec09530436a3099aacaea988314bf18e5dc5acf7514f30f32860a8b4e5387196f61cdf084aba5445456b3dd3b)
(br 143
(k 6 9 0xf73cc0c369cf34c408b2c66fa0e0ce9be8399e0b195b385071fabb8ac8bcaa22b22eebcab679a8a1c21de384ab04b12631667d9b0d50cd3847aaee6782bab09620a9584cd17919f575593cd43)
(br 131
(k 8 13 0x18f0f75bcf30bf9eeb583340b93cd7f4856b4c4484b782a4848deb595918f0212479e6c7b821ea0ef30d6b1093cd9d56d3d0f31711be3845b86755133e79ad60ef30c19169cbf9aa212ce87e81bee69aa3f5a7109674c358d8f0cf1de15b1eebc9c23cd7707096e2f23224f59d13d5acc317f19d3366f8ce9773bc27a84979384cf0bc9ee2b2d28ceaf60acc06bcaa279adea28d38cfade1debb856577177384b70bc8f50b096a5e4e11cb3366fb1e1ea1612d4ef5dccf05ad7b5dc0ef48561057a42aeb0e13d5456f3cd43)
(k 7 11 0x4393e1fa1fa27a6aad6618cf1970ac98a538674c338e67cc73cc16b1f4564b53542f21096adc12f6ad9e61592ac3545e49933c30233d61179564f350d7714509b3cc31c9e8574b71e6a2ad61be0c6af2aea761514f415169d9d179355450bc9be1515e42bad3b5e6aa76b58544aca7a19d71d4509e94556ca88625af2f2aea7679ade0e09970c5624f35742b6b583825ed5b6745ed6b3cd455dcf7)))))
(br 163
(k 8 12 0xed97716a25b960c90b3354df0962fe0d526cdf3ddb31770eb9be57ad601accd86337d452bccf0ef02d4b3354df08f8acaf661cdf1ac37c9086fa8a7b81aa77a8abb8778f713d0564794f425cb93540cd29c4b972649be4d8778df02d4d53bc1368f9beeb841c8f9be3595e5586584fcb7b225d5070ab3b66f80ac9be55bde0a1ac255b8eb796a061d435acef0b92c2354df4842d66a870a0e37d4521c1aa14c3557f33c2427e84383f4a119cbf821daf5acd53bc151484ce8b7890959514a112112175cc53bd070f9064899116568bf936358485510b96645fc4d9075bd310c885cab2a282e4fd5d51f0544991615352114d564c537cc3)
(br 121
(k 7 12 0xa2ab218a9a94e2425345ad4505659f515435dc5ac5345ad455dc28aacade7b8a283dd4556c3342eebc95d5654347c31e1e4c0ac2179564c7a8a06285e4792e4bfab2a28515ad33e5d4515594d56f0a28a6b0e778514a71c32bd8f0a2b3a4c57f5ac15929c5f18f0cf8fe5588f92e2b20dca762c29d7716f21c2de4383f8e116b2ba5ab3e57a868383dd5d065c7babad990229a1bea8b1e2b62f210ee18a8b321791a45e49d514f75ad3f)
(k 8 14 0x28a5788756cd53bc6bcbb86fa8a2f228a508c5354f70cb9bf06fd4329ac58a694967c7315e6f8ef010e6f94ec3870a0e28a1cc514589c70d567c8705450721c0e653b7ec59ee9f826a334e147c4fcf70b09912b2588f711f16b3dcd53bd772ac37c8f8584644d553433422c2e4873bc19122d1f1595bcdf515070cb9be29277837ccfa8ac7853afeb598620e043a7ec889faea534c906fa3e1ee0bd8f2cf94541d6f5641dea280d55155972c5fc515076cc19ca1956b1846cc94fd770a1ab220e20e6f85a8c33bc4fcf73544fd1b08f866a0e70811aaca0e6f88d8bb9aa16f64429d5933e839de1aa41c18cdf3dd4563ccf))))))
(br 100
(br 175
(br 111
(br 98
(k 8 12 0x6195720e1732da2390751c0b6b0e625494845ac2fc2fde5625590ac88a9796e0abba669cbf1514bc2f2e28d5b12ac89782b90703f97e4b9861d334e5f96ec582765faba0d5af297aa20a8b46425895657d2744bc16eb39215740abb6a34e4bafa978caa42a885a8c2b8a2a2242ec9321a310a3585444925589564b913b09b4bc25c0634cc971211ec9b2dc12e3b82957b0b93aed39361ac1e435810c9b11625c774bc12e0b75ec9b1e41164d90207722c9948412e398b7b4e53cbf30c085564b1055d97564a8a5e2922bc2155106b22d2127cd50a896725c1364f8c341c59c614116ae97d5fcb3ab2a384a8aca1226c1fcbf2dd1b)
(br 161
(br 77
(k 7 11 0x1560ab4ccb70639561563f93308c073354638838964f89996e18e5bc31d3306151cab75c18e20e2593b07720e3193e20e172a39563580a5604b164446c09d5f5810b75e53503369988e5bababa8c582258957460429445adea4a420f18ab0baafae593ecb8838beb2ec885d59753d5921c5bc2de9a95965d2f)
(k 8 11 0x9d84489511cab0af025b820b3a8e4eb2a33cab1ac13a55816ae09562585249d1842946399e41821cab0524cd2ac470ee2de31c27643855e0327c8b031d671cc2eaca90e2926695635832e979af4d448418ef385d5916bd67574a48a784846f18eda8a3a3662d4d20cad0870b38c64b8484b71dc1751fc8705f54753c10ecc8ac962b38d655816e4bd794d42dc27ebcace4855d0ba86a0ae90ac88bab6a4a8354bab9679d6d564832e409f96a21d8727c0e232a2e4b38fe4395608493565c8702e4692ad5905caba10e55ace4b85ac9f31c0e6565670ac9723ac950eb15d59cac90e18e10a31d591634d52f2dce3))
(br 179
(k 8 15 0x34a9fab21755e438d695344843f490bca1fa2d2484664fd7ec5a47e921794850eb4243447e838cb75d45f98ea88254638b12ac33c848a698e41828e1fc730b121cab0ee08715ef282bd1b214848a698e4195a0cd32a5a4c19332acbf13b13b21c09d2dc73066ce18e18dee08a8b4e169534a8bf65690e4284ecb7424639c62381fc3895628e14aa695120c0fe55833c7b1dc4fcac8c589536aa89065c82e49718e2ace3014a7190e9783347f2acbf16417e09d1fcab21c1fa6a95e01fd7525cb9030a7eb325c95e07eb0a5c818c970e60e24395a558438ab2fc08d25cb9027e7eb3246cb92bc10e5684385d46325cb92ac2acbf79485051d812d2ae94d2b25885c8bf0eb2bd09012cad05c8f64a89d0398872b4ab1fc13aa894d09d51cfd31c6b)
(br 188
(br 53
(k 7 11 0x438b90e32a253cab03f89b2e55905c99e0b953dab4bc2764397e2fe4bc5f86ad8b14d74c60c34ee589d92ed5a9e4384fc37b0627c4bd3b04d9aa2e45bc4330c7761c57417569c7f38c302a4856a9a66836a5c8605c11af1814d4a6b4e56aea13a2acbf544c70544c72de2de3995a2e40d15452f0bf565c513b57557031ccd16a4d818e4f8534812924d99a5686182741ab2a5a4ab2fd07)
(k 8 12 0x18e2ac5b84a9a209783615975c43a665b81849d12a558565c3079364b526c26633cb71f22dea88266d3a9e7185b843aa260c950638c59330fe4da9a18e306398535d76ad4933438c1a75d47f53438afb85a59722c53d755452f2b41361dc2acfd2144a810e1c9c61d63f95a18330c5449a8d592a26a3286a0639c61fcad02890e0da3c8ca2583f48b1dc9d2fc31c31c950a8a5e688578ac92f2d4266cb8cb85f59760c9714f33a6383fa0e5593601c6ba90ea7a6a19a07eb6abe9754bd5104db922aea8ab25c838c3f90e18e07eaa24d5872ae43a5e14a2ae1fa18841c4b5245bc83b024e98618e1693062b87f41cab2fc59))
(k 8 12 0x569810953025a54d0bab66604bf86688512a12a63c21c3b97f22c604daaea11625cbf2b59154430a604cd0d397e11266b3e15171c1c130427dab71c5fb0e09b3350704720e5fd4760d4904bd6f12f38cbf0e30675514bc9b65c17e38da714906749b5452f65c970cb96f26c3a6b797eab8675510e35242fc6685faa238d4d31c17e07f26ccd02fd912ad515349da0e15653c18c4bd6f05344330c9db565f81c65585c99ed392e17e276b78cf55c0ab2fd5105faa2a48d58e30bf5454d31c156033ddd17ec8956a8a9a4ed071ad8b)))))
(br 113
(k 7 11 0x971750952b22f256a86143154c1043aba38407b5649f08524c7f46cc7059cb550c8d8bf0cb9d750c5dc6c8b559c4cc5a92a1b25f96e9f85e4a7ace29e4382a2c393210ea797e1af30e7589a9b2344564b52dc5e4ac86d5592d2a781fc46d6953c68a9a2ea174d78d78de18b5ac59d4f0c092a1d6ba8a517ebc93204395a3f8b73455131d2f)
(br 117
(br 99
(k 8 12 0x1435d434e55ca195a0cd30cfd47c1ec2a2bf85d430d515fda7050aeaab81ac9f0f6a195a2ae50cb70c303585f30ca10b1242689faa385d42ced597f61c2ccc31673454d014abc95a358b302fdab2fe4e8ba852b820f621da72b4d106758b09b69cad42423ed585faf23124245ed7930eb382557b3be17ed5afe4caa29781324f8b70ae9091847b50c60c9085b96f0b72f6cc93aa484c8c3061b4eba8618b39a23225ed8b0d107b30da72754d09517e306485490bcb66564159204c362c2dc0d64088f8f661b4ea6862dab2f230624c0bad98f66885f84c94a33a4a8d395a848e18bfaea093184a530d2f54507)
(k 7 12 0x2fcb490e28600d986c5979544b74bc1422d42b4a930c5f8645472922124bd432dd070644265795452f026cb750cac86446ad794bd510bf4d50709a86ad795452f11f1492845f85f8a494231457497a865ba0eb786454d09915aa8830d4d0c4a1230d512dc30c11a9797e8f872cd7b120c325c30e035f41faa8a6a50c2fc18a4c96e10e02fdcf1648faa216247ca125cc35350762c9d))
(k 7 11 0x4bc5b95617e33d1b0304c70f2ac863863ab2979ea0b541c11b5350733415e16e6d45fd9d70c1665b916a885b91b5352f1430cd41c5452f16725e5c8534cd0b70d15352f46ccf11b15108dad2a6b8656c0a12a2a6a0e20e2a242853d4746d6725403da0e3f45b986a699a10909d19d254d15440d1604b4a9a11f5fcc58c4b6a2d609530d7f061912c5b3aa8b8602f49b46d4d3652f31ce1))))
(br 185
(br 111
(br 151
(k 8 12 0x604ba86a898adeac93f05bd312ceb2818b29cab5ec33d67565430ba98108fb12b2a6a2da2eab297d0af1862d2e3ade988d3804730cc569ce59320c5734cf07f16926cab56547025485594595210629ee3065ad676041a2012cb8f75941c2b5aae306b3af215633c32e4a90a35428630262bb27b49956431466458c59d992acfd062884a3ea3884ace70ad2a28c188715730c14e7e8e116926cab0908d13f455c3b96926c1a2bc830dc35a4c53541672ace107b3151b15930228e18a7bad2157345795154d)
(br 163
(br 162
(k 7 11 0xa30f430c8b26c36e6ccad17ddf04d5911351863995a1aa1cc9b5fc3662a2a6b225382aee6bbe65c538c985356922c605511692b2d4856557615f70a8a42ce98a3062a2535910bd93255c35aa8a9aaca3e0732ac6554d1515ad67)
(k 8 12 0x2a2569672862b28f90916716947ca190e2b234aa88aca3e1a55454315159c27c558a885d4a88fe9890e26221c5593623e17522c485514c4c369cb90d398356410ed38e1306a88a889719e384544b2932121544fd026531254daaea5c87bcbdaca13350d5910910ea8956be8ac821dcb50c654564a34c4545670315830c532a2cee39323d8b38cda62396a190e1952b417f11c9b4c460cc530c811c703fa6250c41cc30cc19559cf795e1671edc720cb905a50910ea88c89212b2151644aca0e26abaa6204dbde326e3aa2a18e3ace55ade2a205190e1c5431434d4ad050cab544b91df0485a35357f0ab50c534a88134815651f26c54426c06b69d5930c9909b15e1364f841d2130d4d314d5))
(k 8 12 0x15720ca707094d55d9f03ddc32368395e1622ae9a90e1695442e54307ea0e1c27ba7e11637e6cccfa0e2bc286388a89c233e3f90e8f80fd77470972df8185d71bc28a3f4a88e6d382c5431c243ace5584b828d6f2d614660cb5a6a524a6a0e28a3e25c8cb11f1bc354a288eab9861671eea6829d1f1ee2b832db30f68d820e286b39060cdb3059db322c41c5156720c630b4aa25147b2e4264b28d398b5342aea18ac98a2b865a3628a28a2cea1aca09518c6283149951410e41a86ac97216717c32caf2ad9b13f0a88ab5356760ccf)))
(k 8 14 0x578c65594714d17627c58c578978b59092bccb17e5598a15647c55c11b53455a5e538c32fc17950ca733c23e33cab2367a9b214614507f28e5195e0bc93aa294e978514a706756f51c2d42dea3946c18a699a8385bc9aa8e0ab93a53a9a0b4a8e5784e85f1ad284668669b21471bd8f29d454bcc311b156179514a6a5e1072ac21283a8e099514a6a5e599ee020d792652f12f32c062a7ea694632c1855a5090c504a932598254833dd794bc5705a90a0f725ed68cc92a4c97214728c059d79515774fca3a8628604cade57a8e83859c12abcaca5a54529a979560a6a5eab857466a861a2a6a0e28a534f746ccf3841c24d4c18a68b7b064ea0e14d0c33f5450af0e195e10e4b9860de0f6274af011c812bcc35bd0751c0575a72655955c55c5733ceb))
(br 111
(br 157
(k 8 14 0x14618d5129218751cbe829d475bcab06317e1124d9aa38c51d4502d6a8a5ec380a72052f0b94855155c838d19090ad1bcf70538c390926d7b04bc9b61c7bada30e7e829d6b0b93f429e55c97295511658b16d2a21ee70825e4dada0ab92e52aa22c85a8a892a07bb86b69512b4475e44240af70c7ebca056b82e1981425890e30718b13dd8b5343844257b05388b664b19faa2ace14f3dc53d510f7189544b905294e26c624a892a2e57d0f716b5442fc7b9511120f72a2568de408624890a890a51972b785b95138d311570b10e2b32f2c5216776c3f43dcd78b62fc3dc7328c5fca68730fd2d6408dea2812e5192a12e28c850a88b60f2214973f4b9051c8b70c3dc3b05b88b12e3c835947214a3354c5)
(br 163
(k 8 14 0x635442a2559fa3667042addb1465382ac978de30e2de3bec39562382fe37b861ef71cb795632ac3b224d82dd950cb1bc2dc535eb25c1fa33aa29c218ea69060cb0cb7948516231cab0ab0ab16d6445f04299e41846de5162658a68cf156538b22f60fd28ad9bae15611a385910cf29a3848370c6b05590a2c4156d98ca90e336578b78a8a362a2a285451b19d515fb214574b10cf424ad0ab070b368494e23ace0ad54416d66cc3aa230eae9720b52bca88a784a9863064386617b41c9798974cab0212bd98326c564a72ac5cafa0bf82c48d60cfd05fdc33f48b6645ec3857f424336bdaa2a2a3e061c593be4d82557529cab1720c29065c87b866c8734aa8956b7a6212e76c378a308121213628cd506f19b6945150918d831870a789f6acaf1ee2a2a28b3a36a6825ecd87628c574a28de7085c91b33cc5)
(br 151
(k 8 13 0x5945951b3853103149733c55ab22f259c2c64b85b56f66c59d8321c25ccb85c8f21960b2cd8830b925ca533c2e414e2e5992044a9c217d3dc2ddb70fd61c64458d790be9a57a4cdb16b5862d650c5b9618b72c7f1c2b597d53c31631624bd219d62d9b5bc37ec498359cab54466ca79630c51673f459c2cecc9fa43b0618e32e15ad296e32e2945e56b5442cecc9fa55865c52aa223e5b821495314cf14f2ce2cec199730203590a5c9fa06f3156b385450674c38c21893d24ab9ac58c5aae23647cbc83e57b1fac5a9e2da156df9871ad0c1b86c386a461d9d70c2146291f6b5bf1845157959d4d)
(k 7 11 0x21545535672ae2ea5942e4b28a29596e4871c215762ca291b5342b25c87191b53c46d4d0b3afe2cea6a8a67b1e29a41cb788396f0a88c60a890a295455356733d8311f14d066c385355720e378838bc85e54d75c8305bc5448355ca30a6aae37b5e14d1bd8727c55c47c870cd28a7088fa9a5b862d5106b29241d6f1311313854f0334fd524a68c596f5451f2ad6b))))
(br 113
(k 6 8 0x1635348d99e1c20de2ad6b046d4529abb96e062ca353d4d4ecf70b584296b385451672f2a68b396b1c317630edc8c729d5102ec6f10a31d510bb8c75341516bcc7214e153d2f)
(br 117
(k 7 10 0x21257a8e186425514bc5240e1b3637aba1951bcc316d4254741c41c0ad425514bc212978284c33f54731c53414730cfd47c12ea385796319730c32e3921dd1f59c8b5e433c2dd3b04ab3a11a254710af2f665c85385094bd45)
(k 8 13 0x9d90913b18c2b4276568bf1090d5671425b829a57855a9e37814a3887925d090529b91b32c54d0bf2ac25e5b8bf4ec8b31425e5585352f46c0a68a3675794bd4508d9467a9b22ae20e16b4bc3dd075bd4703888546d4f0f70518af0af2e5074ec236518b59ee1ee1c462884857a36b3b122ce7ea8eae8c1883ad620e9d8b68850cb0be956838b3a36ce88d8644c341ccb96b6247ea8e11a31423665aca5b431c8d8fe8b396f6b481332cea5ea8823e5b9ee0a74bc30d510a73dcc70cb0cf1670644a331ca153c6f0a799e3dc8b1070c74bcc346d4d16b19e23604292a8d8b38cd3f4c751c32c1db30ccd3f51f0c512a12a5185989518a33a5aa367b8322a39863dc33ca6863ace32c30aa787b8cb425c320c42419e518b5038946849061b72dc7b8c71bdaf18519d3d2664c2af209567442a12cd818628ca1334674b518a2d6109674a6af665c952ad2f514e1))))))
(br 95
(br 175
(br 111
(br 91
(k 8 11 0x19180c4edd306c1dc575bc9980e6489aa718a689d89e94d27655ba610a4f4a693f2767193304b8ab0c613b2747338c4759c14a2b96707f1331cdd303988db7e3f8a894913b48429246ab2b7b4e26615d4ec9f85a5ad08d565495bcb53143446c8668d12241221c53d15134e5943043d2657d08911b364364266644d5224295a426413a4499a13a1cc178e32666091a09dba63f85859b4cc13b1ccd5091364e30eb2c60bab3662c4755c4ec54444ba6645c704ed9566c0bc1cce36ac3f56369d6f1e4b3)
(br 97
(k 7 10 0x276c797d5b43145c93a6ac0ae1ac12c3591ee5872cb7a6a218ce97913d5f46742ea5caf29a90e04f4b923c62b064bb0e2da27ab08b697205c8964b89e88e4e84f57d6fc998be85f447274759750c585708d11c9d5456f55c31e27abeb561fa73ca48b2866b22a6823c5f46b74c11e19a35936c8a7ac182e55116952462c116da84e8c64d8d90a53353d5bd07)
(k 8 12 0x55c55c8700e659adeab8c3835aae14ab38c60abb1659d3d2a22ceac93521d2f08f2fa4d429ec182948d0fe43ace5582049a8d60d64d8389c60e306c5a43bb360af59d831590e30571c62caf259c4ec5449ab063590e09eafa2a29ab0e55c1ac71ace31a5e1352e45f40e33057d69c18b5bd0703593663b229e8534a7ab22ce52ad2559aa0d62fa33a1aabcb060544d5565ab69c9709708f0a794a3987e9562182c48f14f2ac3b8ac92e0ee2b24bb5635835446a7a53d3359c13d5847f17918a998274830c5aa25983ac9b11d6f55c53c398ac97d2c453c758b91664c8669561330fe478ab07f2cca531cf3)))
(br 113
(k 7 11 0x11b0fd2366383541b307724d8735467a9a8d82d4d514d36403996a6aa92132a69425b9de04ca9a3f56716746c16730ec5a362662654d1331492d4172609327e96e9f82d26a90e0c3a9a24d6931c21c2b2a7ace4585dc9f2ca18e6ccbe86096ec3861c8718ea79321ab0b768d3f16718e1b268c365872dd3d2d52f)
(br 117
(k 7 12 0x6045e5a70f96454d30c14a979a21860a8a0e619a209ab4e62825e61aa220e9e99a0c8aa23229ea5e6891ebe84585698620e68827a5ba5e41c25e7984f4c341ccd107344810b7033cc368d57018d3d2dc30ccd1a28391eb785b94d26616e16e9e96a11f55c2922e85245d04f8f23384f91e40a0e062ab627ab7a0e5b9862fa31e5f4c334429ab3834697b66ab99eb08c7)
(br 119
(br 98
(k 7 12 0x16e1a81e54d2922582363996e6c80b75249f96a488ab33c116398c30a89950ee18b535691cdd300ab2843caf2458d11cc61b4e2922bc6c977039a5e4b84bc8d9260e65598ea79aa0585572b48398618e11a24d091492d41024f9867984e8dc95946c294812dccd)
(br 80
(k 7 12 0x19e30c081524aca12187524b51867999a23608d91a4d8849565b9b202d42d4975e455c5bc67b4eae9335653f1792ae9a87e8490ad33acd89a8499324baa20995e42bae18a7b16b48ae867b4e156c5ab2a68bc8d9b0e23655c2b28dafe1691ccbbb3a05f15719b5fd6d5e45e4c3b3b0a96a18746d4f0acb5656c1fab7861ab63b8458c333da7524d5)
(br 188
(k 8 13 0x16a49a362acb73642dc2ddab0bd12c6785e94f05ab6a1a8e216e16ebf8cf254d1027e489b213a3c84bd4f16a4c86a30a19f674351c42922923193f2d4b48274c31163c95a0f227430c459221b229266c792d410e4e849b0e4c8ee6a85f416130c75204212798409aa49b0e1864e8274c30ac85f1cc930354790d48b2dccd020e49b665649a9aa16933a0f2da9aaa8804b972dca9e6aafa0c341c4ccd51571334246180d4832d4f33346b05a8839866880ba8398618e04e89a254814240ae4196a102274c33cccd0839721a28d99e29a091644524b56d413ac887916a29ace86a2d2794534535a713e53dcd13420e5a89ab7e5f56d35459)
(k 7 12 0x14a33c5e9a20c30ba8382a41c4a54245a9e66685a54d1891331632d5694f469c4d461dd519a5aa92079345513542d4618d9015c9b3cccd0838c760c5256f0b51725a4be863b7e499aa06712eab846d4d41ccf0a49a21a229e6a8f223427eb696a10718620e679a229a30ea79aa2f82e4cf18720e16aab9aa4597d0678bd34406a4e8c73555106a85a9e6a4841cc3534cd1ad8b))))
(k 8 15 0xb72ae16e0d12dd2f2ac06896ea6a5e132344344cd1369fa361574fce985c8c753c1915349f8495641575653f1e4a493315b1792b25a5670ad8ee5a4c753c6f08f92e09b3344eaae0b48f219c9b17f1125649d41cc305453b1a752507016924db315ee98c389d69cc8aa29782b2e68f22b2d29914fc1694bd6705e44e9226298ea7a121420ca28415626c9111da7048448982838c702da0e2744b8c774c2446189b69c9f07ea3e0a519d770af59c24cc753c990cf0565c355c6309eafa27aac83c93f08eab82bc8311f1cc23e398b60e6212528d64b8478b313b20c2041e49f93e39a0e388a793f3f427e4b89a89a9725a468d3d41c9b2d4f3)))))
(br 119
(k 8 13 0x2920a6b168daae053481314df02e2b78d1ac683a8a6685b85c54529a838a6aae6a8425071455bc53557046d4529a7b95753ccf63c20eb7819563cc3ac6292b7a0e61b061aa1aa16341d4529a2ae29a51898996a799e2de2c6a294d2dd7708d98a1492ae31ea798a6f8a29770bbac2ab8bb8df97731d4f1453322928485f4c78c666d515bccd061cb78af41cab9862ae6f8ce8bb9835249e96a0df98ea7870d7555d33354f30d597751417623653b0ea6819e6bdb70d541c31e53b0ea8836466b0e1b70cd61d6130c316c39bea6818a428b96dc186c79092f2838bc9095dd4558c63c988c9853b360cf29d8b54414e3558b0a746d4d55c2121ab31498b8e62c3cd7f31c2c246db332638a63c19ee28668cf29dd762d570cf36e55d770f30cd0638de0c6539c65e8366bc9d3356498e33558753d2f)
(br 111
(br 121
(k 7 14 0xa4ada1362dc2a2a29fa5c8b78a2ace1eeab816edc9122923c9fa0a555c29e14a2dd6f61c294f70a31fa2955718c55d4d0aba3e14ace85b84093123e5295acd8ac87c97167567544cd052902023c4d2da409722b4528c62ae0a8ade379ee4d8378a53f4d508d05929414a2c949018d454242cb663f4b104905a9c318c528b24086a8a685ba92d282e67ba9a53db31492b25c453c524f7205511e4c5)
(k 8 12 0x534a78b70a6a3e1515156f41c654b894d55c1875345256f41d8330c29e5356d0cd5446b453cc5060d992c6b3852a9a7e85c8aca42112b88d998310e2de55c60d6718c81544d50c59615cc62cc8818c875bd5105ca3ea788f96f55cc314d14d63c156a888fa8a16128a8fa9adb98700de2246361c08974d8766d515bc2e21facaa8a32a0ab74d715440f21616cde91ccc886cde930e6548953567035487544a6aae5ba5e0a55b4a88102848c610e4d8ab98a6a82dea8a5e1835fd070a8adeab9860a8ade978a88b91aaab81bcc686a962b68c69096941c35bd5d625672dd3b))
(k 8 13 0x38a314167244c50d98de4247e98ea78c58b50b7aa22de1fae2aae61853ca298a17a5c40d98c6b3b5640aa284a5e0b55b415a2846315e0ad335095444245798a838a68678534c53cd4f0c594f33c2aedc8a89022deae94f4ec8b16d1770792ae9d96e5a8bb8bf83cc910458f21e648b666285fccf14f3860812bd6f3cd515143125b8294d98f2244c51071b355d514ed093dc55c8f80d9b0e8da9a18aa294e2d45b54f4bcd90c78cf055cc3334f347c0a72dc0635456f0c1aa2b0831ea8adea2986668084aee4eda52dd45365070cf0cf2dc514b504794558c585570d28112c38c6a899a3126cade618628a29b284a5e75867805ab5a6aaee5b9ee0b39fa6a8a894f1510fd0cf19d4f59c8b0234b7364668534fd0c7544bd29c0793648da8a53cb54bce3))))
(br 158
(br 111
(br 96
(k 7 11 0x6893518c3125584b9c615e598e20fa3120943aaac8e22957d09a8d6112a3a764d84783446b031ada3448f2ac39a4b8c738c41c11e388962ce57858c8f09a8c65c90e4199e0c59721d50f42e58f2cc8d0a51474ec9b30c2fa2aee682e57d2ce9992e31cf30e30c49a238c4705b447624aca860d95c438d591f4b7)
(k 8 14 0x38c5588395723ccf06c9322b4c31350595a441d71083b56a49aa16967426c41dab2860a51b24db226a8622e2564675611470b0986838b09432dd6f00b71c5713559d17d585691490be9aaac81071bc44b3ac5ad2b182dccea923161861aa3786a8712259d5a58705b50769ca184c8b692f17b1915a57f2866abda1675c5d9099ae21aa1aa44ad2ce86e4ad0b73441c44699ab0b323c82e4e102cc993d4c31a20593e21991649abaaac8d58d5b9aa49aa4e8a18f08ac92232e14335567665330a4b0e2865bac6143149286c390e1896746254351c50cb75bc33c2face8ad18d584cd0b90568de5647904da8e2c9aab495e0d12e46c835458ada16ec4a9218b36433acc8838b73659118931e2ddb95c4624312a4971143664d55653f))
(br 119
(k 8 12 0x5b85798e09216966461d7d6c42c6b88b1ada2c6beb4e838366b6a7e34617d645a758d2f0ef9aa5f55704fd712d2d88a486ad7d5a4d50b7a126649f8322b599a38cbeb3e1691335850927ed985c49915a16b5c4b49aab191ed78b08850638b219a4a88941c2ac639e60c322c578b4ac66a8355491490891b2ccae217d4bc19e558c741c30ec7963355691f42f68493f16161c63c39821dd134a21261d8f6445f4f567c2f64cd9904cd7b5846457d4249fb660b5a0eb8883837883b82bead2b191ece84259109098f80d89031ab795771ccfb12be813e0d15b4b761d330b72fa42557075b2a0b7764688675095adc716b67d6f58416eb19570cd18f3553356543)
(k 8 11 0x2b252462c6c982059d8d5ad5950c798758970eb1c6c39670509c208f364eb07913231658c5647918b2c69f9b27196e9787585b8d53843ac708acaae1e62d6e387707194a1c27991eb78599095a52f31c2c2a193f0eb0eb32e4b82e50959c1c284884af65a4c706c9ea38cb74bc2c2708479d61827aaae6785c85c99e0e209d30c9b05b91e2e46a9b2798569611b27586b44257d6241864c9890b591e1362d6599aa6cae230e42561030c7961cb1847820431c49674a14256938507)))
(br 172
(br 111
(k 8 15 0x1630c5833d675ed2f1674cd4f07192e19a6395709b0950fabc8f5833dd711c19eeb9066296ea485b8b68b69f20c78f25b98af2815d354af0c8aba60afe17d5a5890b6afe5ec23d5d46dc103ad5d5fc5b4b4b125856751c316d396b2ae0b718a4ab122ce18b59c8304a87d5e446cc52ce5bb1a18a18a4c862b120b762c5ad67304304e685b8ef0d4172438a48f23e9aad28b398331a8544bcb5bda2ce18b69d2f2d631a62d5735462c33c6b09b31a43b12b6a7e05290e2ae4f8ab3042fa10e17f3049f836ea85c9061de1ab6a16b0c64f85c9563e851d5d27e27eabada6a831d3306092e31d973cc31c71867d672ac12cb18af2cc62459dc327e55d6d08f3ac0c15f48f0af2cc31cc51572c62ce9f9724199e28e1de4a833c833145ac3c8574791f43049538c2facb87588751c9b2dd43)
(br 113
(k 6 9 0x2dabc9aa0d525c638b750c9782c246c5b54312a6792e2362746798ea7867877850d7733c77067a864b862da70c15ac0853556d50c50c46c59cb5943574c12543161b2d5b1a5ac1ccda87d68d2f2dd3f)
(k 8 14 0x27e4791b16327e7a8245891815842364883b97230c9931430216ec6ac2668314848a494323ccf3ac1c41c4cf0cf55c2420d6bc8b933c9718e15d50c2c6294cbafae082e5b918d2857918d0b71bf6e4508b5b22525a505e5571bf5ada51f5e51a516e26adc949030d6347c21c3c96e50815e58cb123c27e5089219919e5a5a51e42aeea91f2e47d7341dc4fc1631dcab17f2dd4322415e51d1f0498af156a1baa5c84fc5ada50a4916aebda2864fd5723db50a19722fe1ad575436ac62c8f94366416b55d492868d8438e0822c872e4ab04595d21ccf0ccb826ac6796e9fada779aa2ae14f4bc9709f9e65b816d2ba319aa11b55cb3172798ab82c647a86558609727a99e0b71e65585591b0ab236f69320a391e6784592f2dd890b694a2925747d13f2c6478458932e41164b9472ac63458c508509360796947d7345aca193f6d44fc26c26c5b1e56d2dcd53bcd9)))
(br 164
(k 8 13 0x498ab354ef1cd16b4ec7c9be1c61c628e7c9be1a20af13a2365ac8716b58cef35431423d6b0a39367c9be58b060e26cc5a48917128e3447a4dcb0ed3833cef4fc62cbc981030283b3a2c88d5c5a507e8ca0e20759d07798e41db363418e41c810f95aca3b2a1b5162ce85288107990283b660b49124fd955ac13f37d9551d830409fa1691e55c4653545c46a85b9f217f356b8969204ad0b885d0b73e45a4812b45c4b49aaca86042eeb7ad2448c0b4e0e36053f67417f3625bbae1aa6c5b3635ad334156678f3058d6f2dc112c48b13442043f4c7195584cd02ac79664b199e1326e4b49890c487d7946243eb9a312dab2a32a39ac4aba6a9de28e17f51d3b1af11269c38e5b54318a60850d610d78de2256f2bcb737d21)
(br 154
(k 7 11 0x16128e2c20c15b4b896167c3e416f41c6a9c284b22588c0833cf90df665610c09953ac31c3850762c1c283b3e0cf72d775e40df61c3bc354cf5dc6dc24d872dd7958c1be6386f8bcb0eb1a9e19d5b42fab6ae23723e56155d2f)
(br 174
(k 7 11 0x3129f86259151c0bea86cfb020d5644c0912276306645475a4b10991b215a0b737c890e12e41e65c92ac489d84ecb74fc38416e6f9322fa2fa4c90e073dc5384cf0b737c7950d790c4a8eb4ace05c982678f3019e4caf21b2c4a861aa20e312a1b561893558751cef02dd7950c286ec9692f2c38bc9b51475bc382a38c4a86be95e1b22fa1129d947624c137d21)
(k 8 14 0x664e2863b6615737d3b059d913826fa8e1be1b95f57b0b5b1a31abead206f92e1e663877926d9861db911f0df59dd55f53317d1f23d2102102e69c567424c4085e493735950f95f4cd026cdf2dc37cf9084a6607c96ec7ade66b2217d0f316e6fa66b38bc8df0d119938c8106f9125686fad6978625950624d519aca8355875f4ef0f90cf11213359c224b72bd951875f4df485430424cd41c3f4236c196716715dc32b66386885b91b11b23d692ae212c099e0d12c4b3820479334eb1690b490e63ccd0d520ec182dcc50fab3230ebea86909de1912c42d2c38388cab1e5a599236077b3a4495e66816e63caf65430ea1afa9086556959cdf51d61))))))))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 279 (0x820040310000000000000000000000000000000, 0x40000000000000000000000000000000425b8000080000000000000000000000000000) :=
  (br 151
(br 111
(br 91
(k 8 13 0x668a88b38a15358b15f0571572642f6d983a55166d5f2fc19b57cbf1922bea686c96f0d938d5715129aa3b020fe66c2fc6362ceb0c5aa25bc62d5f142316b39ea0e32deb896901eda36fc0f6fd831b7e538d99c6ab8538539221fc335691bf14e38d5703197e324eb545630b4b8e3165a4b0af60ce9bd2745e47495eb081f48128ea8ade29a12e4e84baa2ab820c684736cc7584b91b06490aa8b16183106a388d9c657ace16f654495830c63060d95bc3f8e31cc306c591a1b25394a1694f4d158d45)
(br 49
(k 7 12 0x56814a2ca8a4d85f481017cab1f4a526a5c9aa1621622c826c5c8b15f4ab17d2d4d1062c9b2a27a8af85857d5440b9355794d54f05453d2953b3042e47585157d0d55343acaf95159c534d085cafa2a22341d6af8e7aa29e94ac58b204093536ec18c5adea2862d4f28a578589d61322342a2569021aa9a9723589a81fcb13ac23440853cad11a9a9723061513ac57dbf1fc4e4a893538ca53a4bf)
(br 85
(k 7 12 0xb09450d128a378688334af95153ca297e1ea378334af8fe1513348d0688e26a42cc29ec986e5f93625afa1635a4346635635f42d29ca9e163164428b887bac64d89e8cd385451690cd3845a49b0c4a7a0ad2fc66b2a468e68a790611a57b8a0fa2cc1fdfb04db1617e748608fad1afaa894a2a202c99aa88fe06b54419ab4a9a4d9920be8beb4e2bec6ac6a781aa57ade2f2b196151535)
(k 8 13 0xcf936bd8f50d1abe17ebd9d618b2cc689c207596f58cb316f04daded1870b160c96b46885149b0e32cca558c4b72c3ac3ac3ad472cc14a384b31a232462cbd8bd95f3acbf12c28e4d8588d102bd5f534c93ac7a8e106db30534c915129a5f9d63d426c585350d13843245bcbf5454566c534588a69a20bd96957d3d28ad082d2afa7a5140b33a4bf544a519d09b534c94ec28e668136609427a81664685a9362de579aa1473842cc8d3345c4a6992a28136af99219219225b962c21c2b48bc97b57db31791d25c40c6b561adaf26d5f60d4f0335ad5a4d089e9452a2528af8afaa264a764f80a5385450791c21d25291a668a89350294a17042957926c4ec8d30419d27433a2c89b335511350af545450eb09b3354d3247b))))
(br 95
(k 8 13 0xc08a2a4a05f55124caf53c1454944c94a0b92345b96a27651460c5585356926a15aa8926a795e6a823c2dd8129e458b533449462c6284385c8c6458c18cd18a55a9e728af8a68b493d0315a129aa791aa293605b8d10d15e4a7af6a2862857d4f22c16e6294e16e68a9a669b22ae4f45e55105f42caa214a9aaf22722faa882b4b914a9a9d2a782366aaa2179354da8d94d54509eabe04898237aa29d9c607f11e6881fc71b362ae5453b017131545274c93a44781fcd114517a534d92646f06c9322d4132a2862a9a9296e181494494c09453640595446284785298ae98fe0bd27a5297d5bcd118ceb)
(k 8 12 0xb53347285a8cd1a270813a2346f16a7085455f0c551c498a296a6889a84ea8a0ad6446894f5440af93668b2253d4d3243242a23858714d2f26c93229a093534534a1364534c94944d4b789a92651c3345c4d9514b52dceb05454515153ca5053cab544b90b51a2708514a7b2e1729a860841992a88689c25385980b49d2a78c6469720a299d2745e9c25a85453b12116aa79822a20813856705e9c25a9a25786c9771d614d284b39ea1a3132132d095f55c3455158c34432468a3634216a23499365452dce3)))
(br 157
(br 111
(br 55
(k 7 12 0x15f0345a15a426ab7a8a05ed3d6855f0cf93d58d355244840c96449095ace82fdb338a17b57d354f5510618c91512759d1694f5475fc2a20c9544322a8a6a56b3a26ac6857d691955453d55c29260867d490324a564551068aa2d693a24a35aa48a49654d46443259d35aa895a2be25c64439a5291a6081f652ad26884886085448d2d27494a5fa7ac48588a897e1f630461a8e0ad95ea89924d54d)
(br 79
(k 7 13 0x6985a99ab28669c124a6356905098634da105248d5ec2349e9c20cd235510b2b9a2bc2a2f999f57db3046982d094a0669666982859d0c31f45a8af8a8ae2595d90e68e93345459d6042ca6995f6b57f0234ad5445a53d624322b28cf9c117b28d69535471510a51512b59d179046b467499a1512bd4d32413d5ecababe1572b5650550d50b530c6494608d6258d5bd35)
(k 8 14 0x4e9362e403ca7a4da8e0a14f53509d0a383d3062748d4f4a52cc2c4544fb16a6889e94d0a8a7a52869cafb3a5e45084e96a189544a684f5c16348d4d4c102b9662bc17f75c4f5c5234a5059caf9515fc5ed4d2354733426ac08a5029c59136a899a13615151caf534c91452c62ce29a2643685f89914d1b427595a72be292d08a88afa4a1b3545892941365284d852b3a568cd09b534c900e9295a758ca8b12535352ac27457cad02fd5f1fc57c9298926ca5069862c59545bf0d3165292a8b4e19aaf99209eade06b49d27abfadeeb8ae15b2fc6482fc2fcc485eb782fc2a932ad85fce916f1635fcbf1fc2709d27a534576fc5fd5f4d41352d4ad27a13d3a466cc184784b936d1b3abf85eca8ae2594146bd9835a54d51cc3)))
(br 95
(k 8 13 0x2446685a9c62de6189a866a925147192613a1635241bd512b430d3d0a89351a64c8ad8a32d59308b1322d415161c99051a925a8b2a9e498718c91bc16535a9aa925441a6a29513345a47e45a5c55453d30d7f3a408f4d579064864afeb2af6068992bf81a264afeb8864464af2adaa2062b265fca718631e08f63c931926a85ed4f03349331ebf986748a88a89920fe5ed8f28d6953411e67431ec9b1a05698ac6a9eb480a55fd6957d3d0d30b3af26049d023c9334d3d51431e14f2bdb3026d7f24cd31816256916916930c28ab49362d224cc7922bda9a928a693d06c8de0c9535892a42ca9293d57c29412666a9a19a3ad4531430c608324c30c368ce90529d23946f54414e53c32274986a88364c114d2b5814d557)
(k 8 12 0x27a709861461a62345a9267185449d0a30c930c7195a0fb23414a61ad29e8498ce99228a14721c5316f2d2479a6c98648609c60b529e19a7d926698a88a395105ab465dd453349e986bf9d22ca2ce325792e20eb5fc1d6bfae22f2adaa21c604f8589267d9a61476ec51d7f30ce90a39866a8708e315130ca35a54d0e50419932fe2b61644291e499a614d314eb0214d35fc519c692817b2f24f94f26cd509349414f1dc29b261b93348f3a41a6928708af53429e5385a8c927d5738cf7)))
(br 163
(br 111
(k 8 13 0x11e59d894f4186bd8284c35a54d1510509623354d0a684695e0ba5349b324484234af94d32407db4ab0abe534cd2dc3a41fc6b0b72ccc33ac2345f53505a5b311a668b70e90b492a274a130d4d38581023c8d2a24d4af14d14d284334fb26c7047d829a648cd1ec699d24f8a692117f29a508584cd2fa1715ecb4a9a74986a7827a5c89e9666a8a699208d5442365a9c26682dec9859af672c4b0c605aac25a468457ae2bf9736ccd30d5064b3a4d9350d108d3341d257992a88f61d233459419266aa20e95c4334e15a57f0b55842a2334e90b4afe2d2bdb3e2a232450b06a69860b899a8d8c19710af59cb2870ad2bf8384cd27ab0856c335ad3a416977dc71695fd830af59d4d2dd45)
(k 8 14 0x2365a813218ce946d4f0366a79d2c98366a29d28d90e08f384a78d50479872d40cebf82754546c224326be94d7048f53ce924c264728284d506689d2d40a360468d69534a146ce1034ccd5dc0c55c44c8669c20cd714bba9ad189e8cd6c54517d17d46c334382d1afabf8a28bf9bb5a54d53ce930c3243248114618a26629aa7992749d606cd9302e4a696123cd50668b923ce924d4f34cf7060cc35340afb22a694202bcc3535912ce699c21622ce11a90ac2312192335ad0fb37ac8a9a758b08b0a6a2c2a486886442d2c3b5ec093e5fc5a49995ea6aee0534e137eb39a20c919a749d613d3841c2b49d246c0e12d4cd27ab087485fcaf60d4d30c0e29865dd7f3a4fb514b7))
(br 175
(br 91
(br 177
(k 7 10 0x13912103f3224847f1c6ab868c60c9b1574d57d1350cab66346beb2260d9d0e91832d28d9396b5510d33460e375d8d0c496f19aceb060eb2741fc7195a1d707ebf99ad6a921a23a437ec69511bf5a4df021d9717d6fc7f1a30b49bed99c6ab85ed950c1b4a6845fdad5a465468ce15f53909c97d5a43d5714953d)
(k 8 14 0x16716705d8d13d214d30c69a6618908cd0cd6745096737c0b3116356319d25f84e4e91c2628ab85eca88c60aa3ca9a6482de1e56129a2a823d4d08f584810534fb1fc9995a6682ae2b93375c2decd8b7ab643855d6f06faf65bd5b2fcc33ac1bc4189b19116a6182b830d3d0a6a7a3989e94d6447f34c09e85ac689e90a47812e2b87f23cc30b79366f9ea1510b39b1545cf32e3f82a29e80bf15cc35459155d6f3ad8b16708f1211f4171c624260cc30b10a699a2c58324224250871ace6f827eb3a721a6a881b24f94202c47f30d9134d4d3840c4a9a5f8535893a5ad0bf062ce098f6cd4d82c1cd585512e45456f6445456724275b02075cb51f5651394fc335490cab5a312c084a8b13d430c2bcab0c334ce10c313e34c3ec605331e49f8708d9344cd53577))
(br 111
(br 97
(k 8 12 0x19105346c91ec88ae0a6ab6be9356041646642cd51064aa22cb2a1924d473ccc84d4bf192a8b2a1923842fc164359923fb16fc8b78d997d26ac080c65faa2cab227584e59137e0b367d970591357e414ac68cd3054906b49d2fc7483ad7f2ae66aa21d91916b57d1514d418c25cc196f26c2cc7f2953d58c382478a1050b0617b5f42d58d3a4590a699229a9abf20be936528a699209560c534e94d4c103f8cf91ed996302949b6cd3313556c3324d97b2c6c1b22a7854426ca56cc4844cc1424d94a9eb421a323cc589eb3a162334378508ba11e142ce85448f62c570a891e1ebba33a29a50ab60558b523c7f13d26ca55f4f5)
(k 8 13 0xcd066afa6541ac2940c16753d5f4730cd860b06d789eb3a4db3e7a8608c914d28414d3ecc91a65886498d4842942945c9920632bcd33a45345297d09b1d26499aa784d54d052a7a4e45f54d62c4f44f4b919ab18285830b26849a8a6992139294c105857b2d231ad085fafa4093505fa725291a2720b91425c4e938c272cf8be97168c29ae79995ed330b09515ecb1b06c8a9e0cd0e2a89a119d0c4a7a3889e868981535dd5f40718e226d3d304a53d4ab))
(k 8 11 0x1ab12d1b11b38c20432ed9a3638cab16f0d518f16f68ce91ac272ad89c8774cd9f05f54f58492840935534272528b7a6ae791e29e70c68d6308b14f0d518d3a56315dd714d27a9985a5c314f4cc5a45aac6c1afe151183534e115107d15a9c9d28d986071afe0d63388db3e25d4f0cd0748fe03948d74c7f3064791b53cab01fc2ccd539427ad08bea7274ac614d6046687e41397055b6448f39415ad085694d4e4e953c047ab6a68b7aae568366bf8ce23cb7807f644e523d5b3a4eb30cbf)))
(br 154
(k 8 11 0x1450b08cea797e0a6a8a7487087d8585c70bcb4e6356337d4560cb705155b5342fea783e85e55b535453a411eb097f0e955c3a5450e90c09ca15b394e9146a69d65f85341c2c8aae75817b56d4d3a5452dc53458ccbafe1d229a6fd7f14d28cbf14515b534b75dc31e708a30b78a6a8a14f18d631c274afe0bf963394d50a316f28a0b518d635fce92fc29a748b08514af3a5630b5384b70b0a9e2ca5845854d514634634632a25e4b098958cdf60cc3)
(br 187
(k 8 13 0x59ca3344e103449314f64c672366981aabf91b049b4a5198a1d269856ca10688ce28c810e924ce130c5141a2bd99a062b1e18a344816ec39e628be9bf34d7f0933121cabd9466197e1697041ab585450970932bd6969419573cbf5ec0fb63caf0af0fb59c950619c2748bf1871872bc5f80af6cdab5a57f18c2f6b885eca31951ab514708deb48f2d68394e90e90d31fd7f0b4b0e5fc3358f27c38cc18b4b52186ad8618719bb6cd7f0dd9d22c2c8b1e578668264e90adb5a629d65fb0205a5671f4d32fe1c21c27195e2fcd10cd0f51c271859cd10cd29cd34fcb7)
(k 8 12 0x1be28408d1f4509be7a8214b085856771cc5aa208d9bee3af61be0df215671652e29fb66a28bf8284499c2438284e127c2a2748bda9e5f827cbe8c926c0b10b491e764c0b4650afa709be35e17b5155b2dc314204509c23c29986983a5691a61335a4e16cd4f17f5cc0518de11dcf38428aa899211e69ab60cd5a45a4335b334c169394c515b34d7b0d306999a0f27e4ef98a74a8a3162a46fc1bc4094e0a3604caab6629d65f8b285f8c39891a658ad25840bf29da301fc5d3466248f2c43164cd911bd571a31ea2f213e34d7b51434c17b314eb2fd8156cb763cc3)))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 279 (0x20040330000000000000000000000000000000, 0x40000000000000000000000000000008425b8000080000000000000000000000000000) :=
  (br 111
(br 157
(k 8 13 0x32216d53c56426cc8ada34ca769c0e325d4f0485f35bc71abe18353c539560b6b0628671a9e0bf38d5f21d8714518d69458d6914d644514c385642bc6f73c5658d694162a69596448d09c9c62724682fce51396647f57c0972e42e4af33c28a5786f1620e363c625596348734c2de25cab0de2b20b95a4a2bca1462de29ac3956fd90a2de58a86b3871857d6f0571fcb30c905c9924695126a53814a5fade3781725147f18d0afb02336b6a6a7197e1454d46689a9925390e28a116a18568569d6162668e20538f603c94e3d856f585bc8b50c5bd5f2341c6b185caa23f99eab8334b6aa269c564ab95105fcafab24dad26a839ec4ada19a6745656d5241164d828d9d73c335b95445c40d1624b31cf30450caf9624784d9aa9eade1515fc604c28518cd5fda50bf9a65456951547)
(br 163
(br 117
(k 7 11 0x5b5590cf06309b1e4cd1a219a39ac209b2c44380a6ac2de96f604b733409b6045ba9a5445456f3249d0cf0cf0ad09d5f433ccd604b6aa208d33c09b57cb719e66ab25c86c86688b066916b0b321cf5c4b093a1922f64189954545)
(k 8 14 0xd985394967c524a8858a9a4d860c519365b8584a733e6782dd610b0962169584ad5341652c45aac2a485185cad255d5121c39aba8d30cf087136af91a0d367c7d04d9aa0873547d0af93e33c588a890e46ada14e16229db315f67c1a34361b8bf9837dd6d0470ceaf93615f146266172d9828b8ec19365b82cd1f2c201bb9a598a767ccf19711b60cb985cbf61725885d56d2a28f829c4d96e15f26cb15848733559060cb10b11ec9b0ad33c4d446c8709a9923049f2940da4cd751335845f421c7f2f65a55109b1612be5a56d1750bdabe4f8a190e2c267afaac972a781d24f8872d43546896e09b14e648b7294274a88cf09b21c1368d8d32d45985bc71d8326cb73345b421c4c8e95f41366a85b8cf584cd2e545))
(br 175
(k 8 12 0x1a65c853cb922c46caf07195eb38b184399a10e75aae08d2e44cc9c8bea86a78649d608753d8727c0d991a57ab21616cc3666348d60d4f02191a38c08d2e4584cd56417d4cdb3306a7ace0c953c5444d54f2b25c85d5593359721cab04d9914f435a6856f524136d3a9a2861695342de408b7a36a481fcab0aa2de56a7a66ac62862864681362e4136d39561fb6a16121c5249b2045ec38ea4b1a8d99a1c61c619a1c660b9633c472fe2724f59707b13933d672bd590254811ec5c82b4e314d2745a8b92fc50c254569c615a5c8a1951292302a693a648534ad1720a1adea494d204cd3acb7)
(k 8 12 0x29ab184f415b1627a5789ea660e309a1e46895ea6ace0b694f3341b2c8857b4aac85c8316b3ab26694e5582ce0ad5b51f3354d069d4d33458d570535a562c38caf59d592dd6b05b88d0649c6569d612a166ab846c9116723e4a8236c59225696e28a28a6488d96e5399a0eb55c25411a5c9622aec8a9e9a82dcc916a14e0e3234909820d316e3e82ac71b2e1c6b391a5a95e0d55b41a54fcd326a05a90e6aada5f47d13f32266c2ae5acd2a7eb697d234b90ab1672ae598535672ae23e5b92a1562c62ce2f8af5ac234cf97315646d9b29ccd564cf))))
(br 143
(k 8 13 0xa69865642bc55cbf53c2be5d8ac97212e2d40b74d4b558c0c51b57d091146a6ab2619aa033abe5584398618607f55c55abe5f8b78b58c5abea682c6afa921ad3022ea5dabe1aa2d6655616954d5dc34a2deafa9218616958c8153430410e5c8cea3ab25b99a021c2f6c1abea488d83665dabe169585a55dc322a38c89f1144645a316319155dbd5b54d334b70ab8585a5314afa9a18d5240f2d2857d575f53502dd1b5a457cb5aaea6ac629218346c6a95151c15f645574d414b70c910baa8e52ca31a729616217e4eb22ab82b51b5a54d5b42ae5f8a694725d4f30ce5011b57d4d2fc2b28d8d533ccd1492ae51c0a3a3612e6aada4d80bd6951b28c0f24b9aa62ab20dc8ba6aa6a0c158428e4d828ca73151b0ab97e14725c9b01f47925c1e4bf314d5534c33641615d5350539860a730c0cd59c8133c52d475840a75854728d4d0b11a233c11e6795f58539026a1f57d15a534e508f334c33a4eb)
(br 103
(k 8 13 0x50c55d255bca283888d15a11a4d4bf3541aa33817e699aa4b85a82fcba9aa9a88d952ab80509a6a692a8d81e49e9a66aa8e618598a394e15f55c2a54723c2cc34aa394e3882b2469562ccd50a3a7a0a3a36a1a9a5699a2a208d1529f96a0a11c41dc8d3044ec4ecc111b16b276b196a0545572fd3b046982aca7e0c119c121235590d54d49711b15243a9e5c84e53b2b210e069ab28daee59d4f2bce3059cbbafa12e56a862762b2d38a68ad59d3906290219a5c837a62a8aa685456f066aa25ca86a38565250be8935645659b05cb36a396e26a286af8ac9352e42e416e428a92f40871559517225c5495a71aea13b51426a5b9252e45644d5fb2be0bf2b4a2a7671ac605c8c54d4cd86259157c5bd472dc4d44d58b1a35bc51d612b55155ceb)
(k 6 10 0xb69a556418aac94608f15946cab57c1a528d8b2de0a324cd515f19a0a329c9b3642ee59d6f3a424a55cb90d2846b22b69512be48855cc38abb22b695f294e34ecbf))))

set_option maxHeartbeats 0 in
theorem closed6 : ClosedState 279 (0x200020040310000000000000000000000000000000, 0x40000000000000000000000000000008425b8020080000000000000000000000000000) :=
  (br 123
(br 151
(k 8 12 0x31aac83557d2da265455e431435438cad2366583149a9aa2b25c8e133d4f025c678af3556905e8d38f35cccb04697267ab29281e652a8a08b294678514d52bd4f1a26485142bc173634b49c25158b22d790bd829ab6ad257ab2032e57ae625cc5355454942366a8e10a8a362b411a8f839987314971d204694aee983394cb0ac89326a6a8ac9c2678648c10c12bc544b91c271a9e5585f42fa5cac2a78385794d40ab5f42accd32c33c29e468b8936659aa15e718578cf067a36a79793855902ac5a42ac7d5f4669967484d44699e26a19a286b6936234cb3542cc5b46699e7085b5cb0e146ce3514b5)
(k 8 13 0x29e69c8d816d2bd250ba92e46d4f564cb0ab19a0bfa9e9a88d8a10c50a15e4cb56408f62c8d2f217963d4f0628fa286468628d32f432e3e88d5b5252e41432d42d4bc97eac99a6a82da50a720b50a10912d4d55e40d66a82842848f63d1b53d5929a7099e28a08115662a4a28a0bf97e6a831ebf939354af1c2a7a6a18315763d8b36617735426a6ac2231255c31ec59775fdc90cf13a2bcc12d40369452bcc535469a4a0bf33413a2e46697e03eb1a9a8c52bcd5063d1b2d4e108109d31e6cc126bb823d7b63cb96d4d353d593cc1a62bcc396a34547))
(br 103
(br 163
(k 6 8 0x2a22d4314478166b6a6a0c55b5452d40d55157108da9a29aa2ad2509860b69c25a808e7096a5787086288d91e698534d911b046c6d23d4d384a130da3)
(br 171
(k 7 13 0x1251ca758c3092ab25144d54f7643341aa69c8d9b22b272986e18d103848f53465c5142b2cb90ed9812c439c2c59161ea08f394eb4940f569c6341c2e08cba86beb1e5dd5901aacbab25dd6d1e1236bea5ea782f28d9c21c2ac860abe2ea3053530ca11970608c222d4f0eb4943acd13241c2ac84394f18962d2f0c31ea608b895f0d90b30beabe478873855946cb5)
(br 179
(k 6 10 0x384d11254fc3248f8b09250ab0be8c62ac8f0e18772ac1fc3ac9723c7b69c0d319c8f0d52bcf312517d4e54353d5f)
(br 187
(br 167
(k 8 16 0x15e46db10a12fa9cada3165f465c6c5995142facba4ab485f4972924e420cd083cd6d324beb2e292342286bea72d6abe097af20c55b53965c1b150d7916d4e5ad4d4286be8608d55b42d450c8d05aa863156d06098a6683aca11562fe57819a629436642fa6288d942c681aa5e92ec58c2097314354368bd284c30708d521c304972d4630bf95e15615e4386717917d6349718417a509861aa21c11a6092e5a89a11b2bc558a197f272316366c6b8a15e18a66aea3089c846d39714b50629435b5250ddad0af2de1c62046190e13e10230cab08106a8ee10e65986508ce15620c50ce30e31566592ecb8b68d90d318a16acb8509915b58d4fd59)
(k 7 13 0x2fa2daa2864a9a29a0d52363046317d05f92e31bb611b624370af4d4b5016d2bd352b20ee46c377dc0b6bee9a95eed96acb83254d3457905a99756415911caf0dc51417e3182bc632d40beef8bf0dd590cc865ae66ad5965c1753ad69345db4945340c15b4714bf9896355929abc84e4f54953f))
(k 8 13 0x758544545a33acd10ac9ea0e55b4b19d692a5e0c55b44e551151286c7875a6a1ea3160635f56330675a5e01ec8f4e417223c630f6979d60d61722a2be91e286719eaafa9e0b53cc1021a66185d4cb60c18d63cd33cd4f56449453d43071a9e8dabe15922c2fa4d55f0578aa2055953c2865b559494494689921593cc7589a959384b54bc5942daba93960c1432d57923e1390bf9431f446afa1aa5eb1ea7ab20e33d42faa191b47c17d4e48f09c8d523d7f02e4ad6b43d57d50c8da9eaf8324be9593d42ea2bca897216d2bd453ad2f25d97)))))
(br 95
(k 8 14 0xac8a78ab0b68535632da8db0e2da5655730d5f0ac9e60d13355f4fc0e95642dab1a8a3ad25021c3ac631ac3ac5760c49a9e08d21c1a275ada18d151484b90630636442648d3ad6305f55147c5449ab0616d2a27190e04b0c68f83ac5c8c611f3ac9f60c2949325d4f61c28abc89aa050f31823543ad356b49f8bc93961cb50cd18b13212e5a86a98b16d28462c0a0c6ab2af8aca6b0d94a057c9762c6b03555957c1bd6d071ab29a9420d5564a298ad6a9e1d615f5642b25e56d2843acc56b49f82d23398a0a1324eb1c61695f4e9295250439d668aee1351875b54f13509d5141aa5a925564b916d14f22c46cb51a26684f861c9f1323185157929e13553c92c0a5289294f7640a318cc5344eb55d2f)
(k 8 13 0xc18c65a82d4570fe559d2055ac653ce961c384871870ab65c2943a472b0e055afa74b2e2b92e1a2a389294529e29e648a78b53342b261cbbaf22b2928c3818aacb2ebba9e6a853ca116a709e60a38b911e65838545344b514d092ada29aa290219711a28ebf92e14d4945a8ee4e84946892e5c9927584c8e5a9e14f74c345cb2ac3042848761c1c2688e919703eb2e438775e45e4b50a798229e65942bb9c60d14bc4f814d2745c9929795e29e075b0e5790e0be95153cacb2e15153d8725ca39960e621c0e121c1c2508c955d5f28eb68304648a155c1fd4756457c57d8716d0e156446cc91592d5472bc0e91aa62b0616363d4d06a9a35643951b16d09cb16bf85aa36c38ac8728d55b55757c0e93155951c9730d1f))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, true), (119, true), (112, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x22040300800000000000000000000000000000, 0x40000000000000000000000000000000401a8000090000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, true), (119, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x22040300000000000000000000000000000000, 0x40000000000000000000000000000000401a8000880000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x20050300000000000000000000000000000000, 0x40000000000000000000000000000000421a8000080000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x20440300000000000000000000000000000000, 0x40000000000000000000000000000000421b8000080000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, false), (124, true), (155, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x820040310000000000000000000000000000000, 0x40000000000000000000000000000000425b8000080000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed4)
  · let fixed : List (Nat × Bool) := [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, false), (124, true), (155, false), (125, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x20040330000000000000000000000000000000, 0x40000000000000000000000000000008425b8000080000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed5)
  · let fixed : List (Nat × Bool) := [(128, true), (129, true), (137, false), (138, true), (139, false), (140, false), (149, true), (150, false), (278, false), (135, false), (115, false), (145, false), (136, false), (142, false), (124, true), (155, false), (125, false), (165, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x200020040310000000000000000000000000000000, 0x40000000000000000000000000000008425b8020080000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed6)

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3.result
