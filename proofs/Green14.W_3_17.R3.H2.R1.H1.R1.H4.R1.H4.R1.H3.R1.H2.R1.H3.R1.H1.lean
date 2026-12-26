import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude 5 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 86694 leaves before up to five automatic splits.
A leaf consumes one zero bit. A node consumes a one, a nine-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 256 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. The split positions here are encoded directly.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1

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
theorem closed0 : ClosedState 279 (0x40020008500800000000000000000000000000000, 0x59640a00000000000000000000000000000000) :=
  (br 116
(br 109
(br 118
(k 7 12 0x58c9f84e94d0b88e628d3f1ec36a1f47903e8f25594a1831729f8a50a14cc4197e34c15aad8214ad0a32853f050a7e4ec9103da9a04e8e673a7e5c82a848a7e14917c9d85c54d1cc790a48ca1f49d294bb06d0275596645482a47513ab89720ee332b08122c0850b32ac89d11e368a904f5a7322418bb83129e3d8bb8daa9aa98a993eb894a05903bab2369711945685c4771712153d26cc1)
(br 62
(k 8 12 0x6986995618f5345354f08f09764c29ebbafe0d35dd5757411278844853cb2a9256844aba42ad65783087b12e12e3c857461244b70a993a0ae27c34d77266112b595e0d30814ccaf2a42241e4eb05fd695042b25a4895acaf2b41e42f8ac95e169535410bb8ae2ee9b82fb4e1742bc895aca52ec2c61e44e83d8ce0ce1e45c49d294a903d8972742c6bb8972ae6483c85c56b274a505b852aee399525799627a05b9c15c4790f927454c32ca59f254a9a2a60f11b92a4e71712f2ab85c4791771835c41a6379f254b02a6a9e1711711e432eb883e475b0ebc8bc8cbae2dc828d71284a9535410549ad2b42ec4e818765cbcb72b89e22f25c450834d4f196c0952a68548528911e22a5b913768c604988ee95b5e5775f56b0af0553823c8b89523222eec996b0911453f02a45ddcf534af0af0534e72ec7317328d3f1ec5dcc98bbae629ac085bd5355ceb574b9)
(br 153
(k 8 12 0x1cec385a4ad5045bc5e4b996f64c2b57556415ec689b021c855a4ce8acb1a4e8b984dab65a55d5ac304196549c20c12541265495a0f61ce7c93a5c84a85b95a4d81b49506d1525686447b0e710c3b8bc8da99d5a4f9274af53415e17c2bc2bcc90af3048761c2b40e65d94a15a27a2b4b92bce70bb16b2bd370a688729e548c117329e5acaf2dc5305b90e05b8e65d9c202e9524a83553f5749e87394f0c121c9d15931a53440860952569720c127425c5b95a4d8de0c15645a4a9b5a1cf5ac2b2b48c1674ad0b79935653d08916b56c30273d6b4fd5d05d82ec5b8ba548c125439c644290ba1c23b8675691b509b675793e49d0604a92e452caf0b726cad53445)
(k 8 12 0xa90ab3244fcb91aa054a9a5c8b72541122a4488a6844b3a709762dc2ae248aba9a09f8dea9ae693d5cc7b2e49d00bf214af182b28c09532cac695a2caae84e82743e4a92e46092a17255cb2854b0256a9a0c109d2e44d05c4b90d355ca493a32834c1a6a6aae0d3152a6b025c8b7165073aa6ad9824a83049b14d2ae1822a5812e4ad1bd4f0b901761e9723c82c634c5d2e45d9524a820454820c6506d254792eca50659522e46a85b89f94d2e4955742d66d58d05b9971e54d09717e3685f85a5c11e426e5d90a2d25d45f8dad685d94d0a697229a14a2bda52edad2542d23796b16b2cac687056967417ee485c8bc9657a45d534a92b541))))
(br 105
(br 115
(k 8 14 0x548832c427a4796a0ad3042ed6b2ba0f962cb503ead69892227e4c4504f902558f5340ad8be4988f10ecf9635ad3313315618247b1615a1f24eaea5c85a817556d6b4fc12a4e854d912f20ed644bc90654a9a2f82053f2622882c414c2196a3e84082c56b0fc4793a7c85ac8107d32c2ae4f9762822823c815ca921c4f96a1765686582b6a99415fcab876a9a196b5952574b11b49b16b18f2d614d3302a4ab0b921d6b09ea7e4087c82ed6b534931f42749893f2d4af)
(k 8 12 0xd196326c0ac912aeac653caf0659362bcc714907f2bc87035a0726c65c5d8272bc3e4ba85a95ec38578ba94902a565224af61c8705aa725bc2b64d8af17c6098eb585bcad93e0b51dcab92605a9f2b583b54d55c638639560609da2d55727c0b5ab6a482d48f15b5ac9361c2b6a4aee439360c70f92eaab9262acb954c1922920895acaf2ac5044793e03f0af14c7f0bf56c2e4162beaba504304ed70456c6056f694875dc0ad8ae4d8bb2c429a18f2d45e48b3adcd15e4987c85788b5e415edd8bf5749f55d3b))
(br 101
(br 157
(k 7 11 0x3060b5906b98b5ac6cb8294b55fc2d43258305bd6b2ad630b1ad673aee28211623c2c4932d408f93a458588faae9411ec5ac0ae18c9d5744184e8b52bc8916115927a27595020c7d64d6b2825296e29a0c132abe96a1635e56b03945a926c994357557)
(br 181
(k 7 11 0x518588a52d5630c78be5dd87057ae658c29428caf11c2e6bb8b9a9a3baae081ca92bacb96f58c58d8709d16314660caf060ac624c9b31cab0bb03d93a5482748510610a20d7319f58c9b02748b2a42ee26c2743775c26cbbb7a5d8852941525295d0a903c926be95d1f414a4993a5c9ce01743e9727282fe4da66266ce8bbae64e8f605fc7d2d49b15e448b185d8ab952a6822ca909b2ec9d294b7)
(k 8 12 0x398a795e14272822db72ea0fa5796a15b575410a50eb14a7289d5641723e8a094a163504266c38418b958c7d2a415d12e579aa2d2d693a2ca152575413954d1651654c45056906f13ea685056317d14d14ac1a9e14ab7826c49ab631eb1b2e4b829a999520b192e27a4496a4d831e5bd33564152a6a82528112295871cc4195e5b8b28a6aba29aa7aae85858cc91622942bc70aba146a7852c7318328c2b2a08b096ab183c8af1410f25285a8294b50a55045358c294a325c0b55957d05249d574c0ab2639562ea2eab7857a9e2bab9825c4d8ac8e62ba3196a2baa0ac61954f4a0844aba4196ebb856c30645a9a4e89e89d0b18bbaba09331c54a9e3ea9a163534aea8204baba2d47d05ba664eab25c8a788305357d0b55659f1b352d6306d0f6b993630e06093aac854a9a9981331f4a95354f058ca953541294e7)))
(br 99
(k 7 11 0x1c20972c429a369c24983d8504b91c22ba57b062621263d8b2982b596e1361621331ec385832a613120d6b20426c9339c0a6ad69f89726cb72ec282bb8a6ad62d648854c274a317c254418f67085fcd3ac6039c5365d635dc20c2d44e926b584b88f9822b62968f8f6a993607b16ec1860851b2e192282acb06bb82f89b05bb064180c11856560ca30f124d6b2bcab)
(br 100
(k 8 13 0x730f91121cc931825b87886d16957455d3d0b296b4fcad0bf2e604e8d65b9731cc5ad3326c2d611cf904e9f2ab83096e2ae4b92657855c24cb51572eeae95e05796ab282d5635dc2ba2bab18c6142398594b524d832dceb02bd6b2ee27e5dd3714325c0af5c462cb2baea18bbae6aba1612e2baab8bb84f85f92611d5709f09369cbb92ed98a489709355d4354c54c14327c6b17e0f90d6a1878aa63baae0635cc5acc99269ba760951e42664d84b8892d62d69995e1771ece12743067581f4732664d81f24e9364996a5b9760b74ec4dc274b72bc025c772d57723c0971acaf2dc13a2d4b71cc10a1dd4918229278827a5aaee32eb595e29ac630e18216a274af2dd4304495e09758c6054f2b20af2d56542c2dd3b0af0ee21c5bad64984985d87310e25d7714914321d8754cab)
(k 8 13 0xad04982aced4fc459761772765695e4282ee4ecad2bc9105b8c222c1814fdb50a32b4ed2a40b17344d0c097736a52851a7e7682dceb0b74fd5d05b9d64fcad2d41225a810a4182dd6b24cb52fc2c4b593305b90e5a83982e69cad62d6a78c223e0f25c8fa1654c4b524c1cc25c9316b2fc24cb504b96209a2b5612dc8b2bc10e1265aa160bb95e8589f2fc25c25d310e12d40c23e823eae8c29f85ad393e41cc274611163d95e5b94613b3944f41f225c931f422cbf13909113a3d860c31943254972dcaf0892b60c1897112aeab29f852caf13b274f907c97113abe93d4c4b52acd5))))))
(br 106
(br 152
(br 181
(k 8 13 0x13a0f95e432c51aeaa68d6ada060af22759d0dcaf2a696d0b488d674234518bc972a696d215930d497919731e61d7553416a6580b542cbc8863eacabea722f22f2a68e0afa5b4f10bc9692341f4274f5078b8265afab78c998317d56c15e7caf215b61d6d05b9f24e4a09710f95f456c6b5712f23ba7057d6e4f508919214e0bb912519962bcf967430eb685e4f52daba843ab607285b9ef10e5cb72b68cead2b1b1e07d07d205390e0b0e3242c5691690a73246d05b8fa40b5a19d5a4e50af0910b7186449460c32243d4910af214a73e5650a305a9465b8bb98618f2eeb69710f95e5b90b717730d8755ccd)
(k 8 13 0xe699d2d25b42d2ce87a864b9a33ece99a5b5751972de1e25dcbaab616e2ac5785c9ceb1afa2fe5d463c5f57558c1ceb6aae30e32c7398f0cd53c5f466866a9ebaa16b88342eeac65a452d6d16915b2d2ce831e7cac6b6afea0866866bc216a175224cd6c430c16a4b8cbadebe863d571b15fd6d04296e1265b4b5334910c105a8cd6c4f95e44fcb78578ceb160ce204db5fc33a66aeab485c43698218616a3b861afe1ad2e23ead2669922fe342c387c8c7bba6b4cd0e72debea72b2839d8f2fa2ea5e412abcaae2f256d654e40ab98f12a5796e428362bcaae4e8b689d0658428c623cb7224cd3e429c55cada2e7b41f44088b8db67d7f32447c45c5b9461c92ea0fac8ac6146ab840ada578ab9771ce698ba8d8af20f4e50ab91e15765c08ad886123d6d3342dadc8335970b6b726f5795c4c12e54d))
(br 180
(br 161
(k 8 13 0x2fac5862d7d7642fa325836b4296be9a2057a16ce9a1306b585f59f1532ca2fa73b162ca39ca9b262fa5e4b2ad6a7862d6b02d657b6e5b8162df9b72bce760d3f03d473b421ea68d7d0d59ceb88335a117d7b440aca8b8d49a1073b1630c4cc8b89af6871c579964099f60c1e28b873af21656dda34ec1a562c4e466b42b28dbae610a10a2b8428788cd2c5a90d68dbbf64282dc59517334b17759d5ad7f13b13b3dc3169d84ece59af6dd6b2dd6f0684d59bf30685ae20ab3d4658e71af2f20f16e4ceb42858e38e71b35cd8353462c2c4c19795d4b98e754c6a4b0808b4fdbf1756bda12dece9735ad87)
(br 188
(k 8 15 0x408685c11b5bd0d2baabe85957d1ea27659495574068b2a9d8568cd5059d5842ee32c73afa18f5b43e59d504674e297d4ec68c19c3348128d655fc165705bd0f915a504a9b3a18f2e4a9adaba81ca3dc6daca3d8b285947b1f5e502ca36b825bc788f6de80f2669ca0792b4d133219a6086849d05791a2e64e99a7cb3a0f932c7383e4cd6749d80b110ca3335655f56b05ccd98f219260b3a0971e44e8c16f43423789996e17273c859d914f65d108ce14b73cdd8e798764dd3064c8d0b995e388f2305b97541622c8568c107d15a588d20b132c1bc6d95a3c854c970b6a765cdc91bd15ad7902e085b4cd061a9625c11e5699a3482b4cd1e45b45684b92a5c9ca30e29ecb8d0c4232e2ca4a864865dd55f4f5197675d317d2e66759f57461c36d7740a0ce90ac98ce99ab58674cd06495e27434c3196b3347d019d214af64c674cd5ac5954b23d973e54d)
(br 197
(k 8 12 0x2da2e4b28b69ce17f674b6a7609d5f411a4a828cb715644851afe5d59d2da7a82765adc15f45f4950b5aba061ccd5adc15f4f5066aea276276f6afe0e127439c8d07891a335dd16f0ab3044ec891773e5c117f266276b7b4ab5b3a13b3445fce75b46b0224f55745957d05955d0f95f4f515ae08595972de30e9f85b86688529cf909d88e085244e4ae644b3a1c15f42cabe9912b415a68b3a1ceb6aea1c15accba721655ac7383d46d9461f239c9f9a615e0f661cbbad66188e1655ac7385ad65705af0d115d39d915fc7d1770e15ac159674b68e0afaba97f0cb834c5b15e23870906cead67a8c39392fe1ee0d311c34c8316d6b10a0cd0f63e56b2bd65071ad61724b8b6982738b7820577306b0869ad618634d7f4ec8f)
(br 206
(k 8 14 0x6b58f5cc18727e66ae6b285745dcb718f73cc9ae6cb857830c38ca595e6d83e58f884670b2a2e1e22bd3b7b45dc4ecbb9e20c95dc9d95e15b6cc282cbaee6db3ebf89d9870f113b3357d0669b732e57865d773466d8b19e20f92bd335fc5dc186c397717765df333e07c8e2cb8dcb4ae48db9ad2660db34d976c41862dc890db15e3b832ed6962565c90cd3e5c15cd6b0b2922324334b10d196b335990892b27282bcc916268aea16f30e1ad1cedcaeeb085b9932a652cc38dcaeeba96b1651c227633839d8f1634eded04499a3c468dc11a36956b5fc6b18732230eb585ad870a0b725ad775841923e4af14b30c1962d6cc8b2196728489f266aea16545c3c53b0b2a2e276f689a061ac68b93b19c14165d7767c1a6d98b7b461e2b186fcaf4cd6b5fc8f)
(k 8 12 0x276bead633eba8a682dc891751972cab59967a8d68cba9a56ae60c9afadb8ad9e25d499afe0f15ac61d750c3ad60c353471031d6b5345742c54d3d4cb5cc4ec8b8d10f110a31d6b0b595e2d62dc5798e2c4e75fda917d06195e3c499afe9e863d4d1931871b430caf0a318678afe5d59104ed6b2ea3e8950c313b2ca0e7695e51f44ec9513b13b6cc5f5a53d57f14d15d29a39c9515ab08ba8bfb5a5345944ec9517f3d55d6445f4bb89dac20af5949d89db660f14eddd5fd3d13b2ee2a65958729a2b6ba84ec7d13b2b56b1ab05acf56cd650d34ed7f7048f)))))
(br 124
(br 188
(br 96
(k 6 10 0x274ab0a5a9a29a5b48d2e44cc13a7a8a6942a598606d8c2c986da960db2146d09705ac6329a4cca111e3091a5784ec7a93a0a734c85117234cd)
(k 8 13 0x5a8ed8a32759d0b56340b58facab9a1eac6838885992ce99a29a33a5a8578bf27408d5acbf16b2e4cd12418d32612628d572bd4d05659d0c3634af2742c6186ba83695eb696a0cb1465c82bcb59756e4ce86590a5a82fcc3274cd02fc9d1c4b68be9432d668c214b99ab5c5a5125c9032453cb91f44695e0e0863d572d651a9a5793a15316b5dc61d935b4b50b2afe13a5fc51ad60c613a18c5b54d266b58d613b2965fca6b2e14629c29da32ee15e674a690ab58fa0af36c2d4cb16b28c8f3342741f4b507d0b965c29c5189d5accd06454c12abfad63442e45a8cd0d292a4e8d617d2e4a697f1652fe172a6b2e3442ee668a690ab58fa24b6231a1651f57d0bbaae0c25dd930af25ca5ada3a25f4c693a13a13a2da5a9023242da3a88d1d51f4b933599))
(br 176
(k 8 12 0x29a18655c9d73c2ae5b9a1774274a690b0c196e685dd7944d0b2a9a4a828c6895e2de61a7a16b29c7085ac9330c1eec78c7ad655c1a2c9aee57832cb50b53842d655ccd0cb5bcc31b71876942eeab885ad6c995e47b3a06596a29ccd0ab3425d4b90c7a760893349319661a8618614e66853852ddd34a11ab691e578165dd28615eb686694309d99aee89d8af5b4637a413ae68ab84eb9a0af2749563423429ccf86196a66b3a27619a23caf5b5cf0af25d8b)
(br 184
(k 7 11 0x14d2bc4e84e96a3084e87d1e4234c103356d55c2ae4f5971935b47257f1842daab866aca6091e16b061b82ab93d65c334ab96b16b285730c33422ee5acaf1c11c11427aaeabfb5e16b3047085d4c12e428c5acd30b597216e5a99666829c5d5a33342ead1ade2aea5986a1852caf16b5cc3356505793a16b274c105394634c27428c8930ccd3d58b)
(k 8 14 0x2840c12854d0f5052c396a424444b823e99a0c324418718c2691e60a7ab28cb97f034caf27abb8fa2d60cb30d6550c35257b16be85acaf0b599a534f55d425411266b3a15b3160ceb826a47d0f523d7f18d02dca314e44829c7d2459d5accd07d12a2854d59419ae6863cb588f62d9d5d461c5957f09116a16ae994201f57f244970890c79a35ac5acbf8d62d6478861121e448a09051912245c95dccd67415eba9048a5b92bfb16b6a820b59731f49eb2a0e6173654cd67425c5f5e51bc2caad97f1421d75acd78b5b4a0bf91e66a82ce8b28b292a2d67a89d8b59ead48d2b3ac5b1a30654c54da952c2ea6340af2d4cd2eacea822de0af62ccd07d29ae08b9816e359460c323caf3347056f6756b5dd59))))
(br 96
(k 8 13 0x2c41b4cc8953241a46a5a10d0a9adc9722962ee618b699a0b58c35b45d13a2da6699213352c2e82554d14b5b48d05094634ccd0970f752c9e85d08911f14b39c6b2345cc7a99ad484b94b08d14e66b325cae20da08d5bc2854b30c0f76748d0da578618a13342ac5f8a70c33941bc5b4998ba0db334590f506d942b683ab88d11a413a668b68da0cd5b57112a648a582ae5ad935c45d069ae2668b68d112a46972bc8e68b29ea2ca9e85acf50af19a2682bc4d1ead68da0a73345945948f4f43d46d66427a534594a6bf21c84eb4a0750c25791a4aa720f12de9e86191a2fa2e6a18b88ceae60e75f5af5342e4248689ea675754cc1ca344394af234184bb8af1722e24eb1a5f45c427c955346bc284c30b8b2e5399abc84a82bcf167434a7a99d2743c49ca9a15e15e224734b89426187a99d29ccd5ad59)
(br 159
(k 8 12 0xd323d6b4ec2feae85b8db335410b699ab88b68c6ad65d45d59909d88f62c504a6a3e50d6105a8cd1e416ac9b620e10e6578d307d1c216b5cd6d1e42aeb599ae48ae88596b2d442ccd665712e42d653862d3b2e423e9d850d655acaf0b295636c2da4f44e95e1ea5b4cd42d7132439cab862cd39ce0b56550b5d40c6abaa0869b4e73832e36d631a6caa76bf808b2e2c8abaa68c88c8b2a31a6444ed9d5057f0f1171332668cc8d16757560c07895a33575069b3abfa8219d16abfababb84ed9d13b3825fc31cbbb3aae8579e213b62c5fdc12c23925dc638449ca03e9af1776945922599674cd5ad59)
(br 173
(br 92
(k 7 12 0x1b611f36c7913915d1e4d31ca2f22f2e484f8f209f6cd393342ac2ac6591628c22e1e59914f266ba822e509967299a3d85b9332ea1610fad79ab27655c8f1590cc8d35854147c89051aee03eaba65a9a0a32dc55afe58438c45c5b9462ac850ab24411f2dc731c62824989d8e308b24c38c416dc2b42eb421535e57539428c45c4ccba8fa6599a27656424c20b6e4cc565752d497)
(k 8 13 0x36d610ad0d3575390b55640ad31c5b8a14e45ac68ab22ba192344192cc95a3681532ad4f068946bb98e3d85b83c9560d12acf10e731c975e4f5056856b9205196e162638f61622d46d1e5790b50ad7045085acb298e2d5794e40bf394638f61960ad2d48f2f236889564e10674b2ad623e675615041a65a99209322413b24c392c464424c5956b704ad0a32dc16e3e85b8b295ae091e0b11f42044b96a50a72043aee31dc10a31125b82ee6346d664728bf0892dd411532d69981b5992d55906995a5741e4e503243c9261c64f96a07927c4986d8d323cad0b592627cb11b40f218e40b82192cc8e51992c408f1e4cb2dc0a318c6656b184bf1ec1c65a836ca109ae18728b116e3c8518db23c975e4cd))
(br 166
(br 156
(k 7 11 0x59415eb59771c15ccc8b2e2ee64415ac682b58d2cad29915fc594ab845d65266bf8aeb22d791e2e62d65d4b9b526442d6d685cda9322aeb5e2ea1911f55d0c69652bc1734cccb9460fa2b4cb5d481704a10568f20498658dab5b1e19f384a9ae60852bc2ee214af6f435e7a8d795ac6aae2eab29021c22745cc635571e432eabbaa4a80f2348b116e5f47d1ea13b2ae4787088d1e42dcbe9a165c9557579)
(br 172
(k 7 13 0x30658c67432e668e572478ae60c92bc2e4e50c6b2e31a5d48f3345c4284e512405cb3ee4ae60e5334c314b22c7901e4ad394f15e439c6742fece93a3959717f1ce07d33472b2e2fe39de1124392cb84a8b997704490636c60caf7259d274112112e4b3a728c20fa05799ace91a788d08bb8738db5fdf7055d7965c8b0bfb82785a91e55d0af1ca0950c6b92ce93a31a1c17259d1e55d0d28fa2ee0f2224e5674cd015e658f6508ad3c56b)
(br 188
(k 8 15 0x1a6e09026684798f0b899a64d6b18f2d65083343356b2bc51856996408c219a1161bcb10428cd2fc8112412e2e2b599a2ba3347282e225cf7215c912425c204af0f71f415a3d88b04089a2b49739423cb58408e52ea3d99a3097205fdc965d5d0cd17254c2bc4e8b699ae4ae204eb9a3d42bc4eb220552759d57419a275b15c4610a18ee54c5ad7f3c4c90cd0658d32c4334ad061116578b6ae240834c81394192c992a0b133e1bd7d1b62a6648a985f5a7366b9b522fa3248b5741ee2696d0d4b3a3d55d0cd19f326e482e65fd9f326b59536bc5b5712041866392a16e33432c3593b30c334b93947b0af0c33947885699a1ea15e4aaba3686386599a2e2574126d791a1dc55dc10999b626665afe5782ba7b8e532c3dc7295628cb925c79)
(k 7 12 0x2ea5b46116d1e45b412ac696d1e5a9060c0fad791f65da96c431a65d1704b95e34d3306d9462bc382124af25c3d0cb1970db224d31f5c90cbb522e652c1a6c9b52fc834c4b89a1f470822caf1a61a63eadae48f216b63cab829e34cbab2ee0bfa053b926c5c13d418f725435b4cd5c44ec1843ca8606129c61a3eb086a4b282bcb965c7d05ad8f7245cc790ab3c54302bc7d1e44ea3e11f5fc1e4b9584c9))))
(k 8 13 0x1575c427a62c8f14147d6118b23e3165d5717241a6618cd11f76419ad6b7219a27a5b5c909d19aecae26481b6ceafe5d455d7113d0b58ee14136cba91ece86688f0b6c58c98a099a5751f585991652ea4f4c88ba8a09652eae091e2a6594ae99128407d34d652ea644b0b169c85fc5fdf717f1c4344bf5745d40d367c5ab3abf9615043d4de961068ade186ae83e85f89d146ae8e53359d5ad590729992e438266ae233a33ac5ab22da0db58c718f50718fa23ccd0e32e5790579a25755955c1535c59905190216332c282b1b3e146408f20e32d4c90b516332c718a32e5790f10b92d452c52cbe96aae8b1953505595fc36c5641b632d63324af19a0a32d4bc85191e1468f972b085e4cb06d8da254332acb26282a59c60db335531750f53dca34e497))))))))
(br 101
(br 161
(br 115
(k 8 12 0x2a4d10214a94c414d2344cc7d2a4f92c45f4b685c58d27a0971f57d4c4b504e91e3065589d8c1a9e4f98205ac8d4c45a54d0a691a7c95209d1cc9d9767085658f17555c22e3064bafe0f960d870f96cc731570b597660d7f4ec1332d6c389e52d63058da717160d4d0d4952305a104692e7885c5b33065ad7553cb909d05ac8d4c46a4c787093b1b43947b5347c9522e21b45b4f92d419c52c7f304c30a69c210a6884cce12ec16e398ab1633e4b50610ac8e65a855a962d22c24c4b4b2a53c971691691c4a69527289989f17617620c58453c99b4e4b8ca13e25c30c7b1064e853c972ac61c6193b13358c8f304a5)
(br 139
(k 8 13 0x9daf215eb88608f95f467c594d99c66ad4f019d6550b5e40a56e4d1a160cd5e4f95f4372d68535b942d8d67d6b15d07cb5e35ab485dad6b0830cd39825a4584f95642ca5ad311ad2cac9864d7d3e54f60c5e4618a306850b34acfad61f21ad35ec9ac25958305595e30d4b63c524535ad0b491a1c2b28e60f9594594e316560c2eab89656ad4f1834ec3344d46adad1e4528c193328c4ccb70c10cd13419ad79cb19c2bad796a47986bf83e48f0f922c55816ccd27c64cc1855d0b15729a7cb663983e4d78858f917d6b17510b6854d67c3065885a54d2bad68a68529c22d272a165783565a4cd2bab88aeafa18f6cd4d30d87)
(k 8 13 0x1f45a99a068ac2c1827c8b5bc3e468afe9d814ad3ade7b82623e5711d753463c7c81bc5f42d6b1dd8707c9a22940baae2669f206730c5a982858326b0ade5fc2ec27c61982193694d09f2bca76ab856461e0f0cc266d389e30eeb830ea694a7283acc363c15d16a30d6f3ac5fd4d0c31935bd694ec4ccc78c9a9e0d12ba459331712caa7ade1ab53c2ba7593b29eb79ee3260d1105a119320c3e4564c329e99b4e0a6aba2f25a5650c35657f0baab20f9654bcac2c783ad61061ad29d8b4acab7b6e1932c2575350a509999a7c8b08f93ad4d61d8305db4e266e5818642d875a4988f908b17652b5e26653c0e522cc35bc7b5acb7)))
(br 80
(br 181
(br 206
(k 8 12 0x2dec38ba8d09652ea44ab60c95d4a51f22ee2eead8518c196f58d7f052aee2ea1e272866b32adb726941f2cc830cf16f439d3b5cd5904ece50e513326c5dccd56c7b19926a394c10b508d23c1f4ab3e57907bafe5dc5e5350e542c1f23c557072af2bbae61f23047b8acb32d287c8648f9214b7b0ec08346c09651a35e5b314977439d83041b262ecb70668f91653949aaf22ee19a22e518ccbae3958f5b5b90cc8cc8ba332558f95b5874c408d2a4e10a933541)
(br 182
(k 7 13 0x31e739b93325c9491497f42e456c0f72429a718a0ab6558609f2030b26528f907c8558f96958f30ec086a4b91f2a0ba62ee1496c48529a0c32e464982372a08cc8cc8ba332558f961d3102ee5cbfa2e85350b0e55ddc91652ee558304a93e41922ac7c982d28a697550579)
(k 8 15 0x3c4728b88f90aa6085c4c12758d0b888d1f25c8c39c20c339cc1052b02172bc9caa68b995b5742c445c7b072af2988c10c10d25299a1870852358d0c39c222e39cc117930272a9a2ee1393855b5744c46099af289a31e1f2c38bb8528baa9ae49951f2b982eea0ab61161776f4c35cdd30c081864cdb36057f0c0986b9a9a03c47b2e55b5743045c4a494a66b5e0cd6a4186d4ae6524e9819a525870cd5055b1712ba1b46686093ab9b82fe8182558f970429ae0a8219a15c60533036a2e182619335fca4b5ef28ca03d8f92e42a4c953456ca6aba18e03194657a2e29a9d8534af36c6199a3e89d9a3199302565731752821cac0959064b02565731595fdaf0a504293b5cd5b0708cd56c60439575295af524302cc83855b17553460a720e119aad83957529549052ab6304a689c8bb6f5597041ca1cac693616224cc699a1ca2664d88b98d3347b061b7a372c69820c14d41363d8c13954d5e4ad)))
(br 186
(k 7 11 0x15909716ea786ac4716e618294ad2da2742e6ab82e4e514d3c4c9ac6d39ce0cd50438c29a718ce19a2b8b730c186ab861a9633e52d6339d8f14114f2824b8c30c9141394b70789861dd534b697273b0616e14638c29a3ea62a7866a821a35bc58c5716e18273986bb8274c90c30c339cc10bc85289d674a6ab2728ab9791312ca31ebba924e42825285dd6f30c16ca697927d5933517)
(br 156
(k 7 10 0xc78654c34ec18f3354156c6855d5e4564565172762b2c7ade03dd5b4ed951b35641ce6555963d73028cad02048b2b4a9040916429c215e3dccd0a310b2de61982b28468608c20e145c5582e46f0b9184db0ab1b6c994616a384669c60b72d573071b722b25a84e8ae0c136caca2e1c6738b730d77)
(k 8 13 0x5fc22ea5aee0f130c2b2102bc9e23e85c9161924eb7a16d5e431abcab22e25642b430d6d5e5bd0b6af2565e13045b4dc8ae8d48cd5b4b905c9ce35e5b837857a2e55af209db3a2b5791732eeaeab272837260464d655e54f02da54a8216d3e5816e41415b58f6a43947c8728f9734334788fa1cace87cadabcab6c38b6860d6553c152738b730c3e4334308791a92a4b950428c1c963d6d1736bc8f972b88b98c8abaacac61634ec69c9d8e9851936bb82b6bbae63788b5745947382c6b2af28581711f5b938d7753c0e55941cc3953b16553d9324c24c6d849b26518a786cc39ba607b2fc4fb72bb9c68b8182b68cd29419a42866b3a588419951f25b96a1f22ca9882b266b9a1f2d88e22b216f4ecb29d61355dcb2a621d62ca988f91c42d413abb99a2eb3a02a4934eceb2b43c409d5e45c8c92a5bd03c4b96e41e25caf2c385485cae25656353439c85833ade47cc130d57))))
(br 143
(k 8 13 0x186bb807367c65cc339d83072986c7a960d2b067395d0709523045b986b18c182f258ce763d330634793345c8728bbb0e54a821793342f2c18bcaee5cabaad85dcd30665f333ebb8565772d2b7873a960a0adacf851aeeadb060af14cc38d314608914a5b96ac9839c7ba7630ec18c3b1e0ab1ce0cd1cc528892dcd102959d4d4ac96a30d7758d610578c30af186cbb061360e526c45986c78172609ce38e2f2cbb060c9b065b82e58329673b1eb18595310c33056f0594e76cc67cc3b06ad8ac8295950e70c18e62944496e688c358cadaeeba8534c30a69868586d85a9632dc6ccb1864b4609d1cc34addac62b858c732dcc35dd57)
(br 188
(br 62
(br 166
(k 7 12 0x1b65786186d1d6c39521022bc4cd870f71523e4850f20a938c759e25883ad872821265655d0a79571d6c3ae21a62bc6dc998db04e1565790a7c9721025740835acb13e40b72c55d0b10972e4f93dc27cd3045c9f18636c5f1d62ba3682bc2e4db234f961c17240aea66855d7f2d20b5afec0869ad213334ca93e45cc6187b89d38c2ac368cb8bb2bcd35dc1732bcaead215e34ca9594c9)
(k 8 13 0xf91777745dd5d06bd771b47cafa1921f242d710d34ec850a31c6276ad8bb9d65687c8176bb9d63e53b0d1b5e1bd6bc429d64c436c215cd2da5f4f9595b1038caf2b64b8eb03247a8af5dc971d6de864839c5d952b2a620c92a436eb29592d4f96742da2da36ab61cd2a4788988f913177416ebb8f95f4cd0f93ba5b4850de82ac5893636ab656b8a1652dc64d7737a5f45b4bea6210a664698b29ee5b433454afa7cb62099936de8859650c3525690b11920b13345dcc917c2c4648f6988344b50b52a41522c49b1261ee34c8f334f96756b0b59e20af42c22e4982eed998f774be9024f8989862e63ac4b9312dccd4e459467c36ad6282272b2ad23ac0f64d8eb1415a44eb3a1591ec2c46d1413ac28238a6226216238b3a0eb5045ac758b2ad2e084e4b11c5dd3342d2a096b5b575))
(br 71
(br 182
(k 7 11 0xadaee13104096a2a4f9175b106d9525f43e45f57f4ec0ba54acace8234f930410a1527cb621b90a920d310a93e59d15b1a580456c30db923466982b583b8f910619a394394410e5164a919209a608394750ba33426a4285d0c0a6645c6191ae682e8cd644b95341a72e54d17f2c656d831415ad75)
(br 38
(k 8 15 0xc170565169061aee75aba08b5c4ac8acb566049db1a1872147289d1621f21f25adc314b6a445982a68348b50429c25885648d0c3534be9821622d4cd11c09d384b1057872986a69822ae1825f455d8d5accd20c1333e4851e21613e4b51622b26089d93a11a1c90c2306775813e4850136999f24686d90a608384852c455c9d93aa686089d5f409da9a738ab8572b6bb9722c45aaba0c20f92dcb509745c2c43e4b530ccd7343044e83934a3320c355cf97745dc4e48d09aaee4eb1a5f42ee9caba1872ea2bae684b8699f2d790a0758f215e7c90a58842982a69ea0564e51f2469822ba1c24681e4c3334b10e50c13e46695d2d438428c334609862d5772759d)
(k 8 13 0x6685a830c5d2721caa699a46825c60ba20aebb93a0a916a66825c7c96e2c44d4c10b59354c46096a4686089d9597442dd77274710305f755c564182bbad62765acacb1a6682e48d061d17186dc99aa684285d08514104f8ba349521b61628b8be22e1527756b4c4cd08b8ee2b27c834c708af3e460ad619aa68ac8384ab32a9c866a9a16a30c7085dd173356b17c16b45ccd1820af5acb54c48d674350b713a2342e42d41ab3a2e8bb97121422cc10aba76276b285a9415dd3902a5311f26348d0e70c35dc9d0305172c45b85b98666ad60c35ac4eaea06199a588a918207c88b2141e48d049a2e30ccd2c422ca9085324351170d322c3088d0a0aeeb48b593b1bd34237a685cd322cb860a6abf8822ae0499a67cad615e3a825c7c86984e428ba22e6688b8c3234b9534f5)))
(br 152
(br 182
(k 6 10 0x21439d710a9362305650235e91f21ce5dce556c3241b6bb97222c2e4d1986ab8bba96a685a8c10cf860b1ee687c9772fcb9054b3aa085dccd5f56b0a096b2d4608504cd2e575)
(br 38
(k 6 12 0x5c58d2fa1822e54d0214b15342c4cc9352e2c697d3d42e4b885c8c116e5056b272274186bb9652ea4e4274308a31ca2e56b334be860810a37bae5881936cdb9342ad8c0ad655cb9535cd0608b12343e4cd1352759d)
(k 8 14 0xa92347582eec68a345c5a99a19a16e2c46089a96a4689d1c45ac5ac126b5bba6685adb92ae5954d0850a08f25ac588b510a6683356b16b6649a845ccd16a7c91ace86a3062ae5d467d6b75c5d5ab05898d2344e85b99a22e266bfa9ad785d5ab0bead6b4873afe2382d42c58d2342d6bb93a13e668bb84985891aeb8469b326abfa9a1485d4b5bae2ee5ad8d2fa1170c61e4b5b664d42ac9aafea68820b50b5b3a534b123427c5b99a1a84f8ab16f08155c1565189d0b119a46ad6eb8abb5633a5f56917d0ab5ac5bc205570559462344ead6eb8bab562fab48b219a2741f2c68c22d66342c54d23439dab2d220829a5891a16e5accd0d48311717608bafea6b0216a7389c8e71a61f21769a81a22e55de95ac27445c2dd6b334266eb8b58998c36bd7f5345926cf5)))
(br 35
(br 86
(k 7 12 0x19a3c85b569382549350c339427c2ea4f9ea13a22ce10b11863824f86193a0c31e464916a68da1572a42a49d0a93945fcf51173340c32757f0c9a7672a9a13b5fcb786189f13abbad23d86880eaa08f25b86893e3d41a26d89f0bbb065b95e4b827caf04faae39c39c9d30cc10c330609769c30d5703996a30d774eceb)
(br 65
(k 8 16 0x13e1821829c9750b1182a6b821824e4bab560c1534ba8db84eaeeb5ad22fa1776cd4d08b2725d5ab10427c13a60b562ea0b145cbbad6b48521821592d6c699a19aa68534b599a1f24682d65499a08bad6b4854b2a468bece8a68428a691a5887c96a304186cf87c96a146b599a7a86a1622d42746114d1f24684f9460f9335951ca0cd63cb7b520d3bee1ce5adaf58cc18608f968c2d42c45a91a18f5dc9d17c19ac796f6a59d0498db16e668eb15e2c69d8499a6326b785bd931935345dd3906093ab5bee19355c326b5b1e326b7bbe3725ac18660a9a2de2fa505774e5a37942eed98609c908d3e5730f911ac984f9462fab48beb567a89a0b57243045d1573e464ca69750a35adf70f91820bb2a460a9a5d43056b68d6d)
(k 8 15 0x38416a274c309d335e50a6b9211a7cada0ea2142d6b4854b2a4685487c95727246864a9ada8708b194d27222eab88bad6ef85a55d31a162a6bd614d5a472ba609d1843047c91a11a51866b2a395cd09d05a8ae2748d6744d13b29a18f6ccc1aea5ac45ca6864aea5add35b45f0f91c23ac1d63848d0bba2e4e42a54d08d5accd18d0c95345ac8b87c96a66b6a0eb16b3358d29a2086a1823ac45ccd06095e3841828b8b5335e51344ec1caa68c938413e3686091a09f1b43048d1042695e29a29ac084697612628d6b3356d016ed9afead94b0d32c6ab899871b669c845db331e332c1aea08d2a424c519021b44ec7b182b59ea3b873866b021f2b582c46091a13aca8739ca2f87384e95e3ac66b520933343e44e5952343e4b487c84963425c4999a1875a54d6d4534410d41ca9a8f909f0f930c7584e8d307c96e4299a1f21f2578eb03e4b7214cd675a913471)))
(br 182
(k 5 9 0x3ac7c87cad60ab33ab598204284e1e22fc8d2e464846855b0e11a7295210a60a9a0752e42b6b596a21575)
(br 38
(k 8 15 0x18d17d3041a15dd5d4e4635751751623054d05abb20c15dc9d0f91821f23061d0c117436c619461724f85b89f25c4e99a135342b08685774e55d09d09d5ac9cafa1ca3045897d028c46b0e428e51822c5b901ca858eb2e587182d0a9ae68b295d31a13a13ab5982193634aeac2165334ae860afa9c855c851ee3944e8685872c40856e4d08aa10a275c13054d7943ac7084b99a0c3282758e1097335eb0e12fc304758e10f93348308d13a38416a2753b3ac27c4e99a2f8668274c30f13ac6697e08d13a6185a8c33ac66906f28574b507c9a21e25891a0c15dc9d26d9d)
(k 8 14 0xf90b5282758e1097334274468eb1c212e668be13e162f282a48d3842a45a84e96e758ee0b53341e25891a0db5dc9d26c4e4564b589c975634cd01ee42972468c399aa682d45d0e123425c5649f3340759527091a2fa12e4e53b0e5534b599af2b3a1a8b58c10cd4e4ba83e473b7a09c2e84f99a1331e2c38f72354d08b86716ace8c119d09d3056b08d17727466a7213e275750b11521627b83426bddd56c60d4f2aec385c8b15d460a9a3b8608334c15ac2344e86199a9c830d6b13aba81cede8a9192174850c11b43dc5891a18666a9a4d83e59d18206193a60ad60b733460a7213aba8234b10ab3054d20cf5)))))))
(br 152
(br 181
(br 182
(k 6 10 0x192c0aae33a1632e464a9a3058f0c7b1abb85dcb90e72ee7ca821655fc665775f41747c8528548962bc770559e2172648b2a926645d4f97341923685c99a1722e8bb90b16e3b8619560b9334f92fd87)
(k 8 14 0x9c9c22e25944cdad3ba2e2605e91862dccd1390e0adebaafa18f0d0b5ac399a2de2ea7aafad48b782c5692ca468be93a30e594428d305f5bb16563d775bccd674604a68334f914d2e58d282326b485b977051a2e31ce305d5c15f56f306d18c096f3060c119a419cd1345bc372d3b063eb52a7831c63ce767c33e152d18be8fb048bf18d2820c76dd7d7354f03d4b50c716e3eb2630e9988b9461ce699360db03b91718ee0845c6db6e67ddd68ca313909cb9b168c71b339cd35dd5b18118d29ac78c0866aca3e8535656d422e39c31da37c458c44899936f28c39697ac16ec385bc8f1262757d11c3ba668c0a9a19978cb2afad79ea332306eb9a313334c5ddc116f4d41632dd330f160db36757f))
(br 171
(k 7 12 0x2ca39c1a356d4d5dc0b9634b29ce5a852c5b4f163c192b6aee0931c6c6a9a0a93245fd39594c316d16d534175644b698f2fed98648ccba22da7cb4615ec9ae20c799a2d4f9272b286e5ab16d2b6e98519cb0c897f28cdb0e330da30c38e613ef99ab09f2ec17e5d9a630db306d9c65bd935dd17)
(k 8 12 0x2fc418c215b2c65b8f22e25b48d1711652b6c096217121429eb891a2c42ee34d6308f61ccd16518714f5955b0478a569c63d870e539d636a4a90335b961c31ada97f1b9645631812fe302d79cd1811f55b0c30cd3e431eb1845d8f56cbbb72b697216553c60ded1630c08faad842ada5c88b8c305217172456cb2b523eafe648b48605915342dcb7aca9c81720f1524b49923eafa16953c1695c54f09b0f95dd5b45c19d3e45cac631e52ca7ad2a0831e8b8c32c46085bd1716e15b45c5bbbe44aca6683354f14f064aeeada2e2c69a93a3025946443d57f58c3e43247d1ad1f27aab6a68bb8648f953414b2d4669f25a5415b575)))
(br 71
(br 206
(br 181
(k 8 12 0xf907ca9ac086d8b71c21f260cab873899896cf93b0d1946bb94a33e33e5dc7d1872822ee67d5973464c518ba9a64cdaf26d5b0b69653e418d534f9192c0834db316f68c65d6307c96e99ad20bb99a2ecaf1e20d36ccb1ad22c6a0ab2bf85ddbd2762ee31d6f13356c2dc2dd65216136ad8685871631a6d78b75dc8905a91a16216e2d85d4b11c46e5a5334f90a919a1a20b1aeeb79ca3e864ada52a922ee2ee5bd5916f5a47c834d8710b0d356d770c35bc051875b561)
(k 8 13 0x2fe9dab613b0c142dd75bc5945954b0d30e23264f5f75bc19a718d356d770bbad260428258d776442b2b194b276bf85dd390c92b28b9330f906999a54a82ada9a0c1ac6c382d4f98eb32667d8314116a2b22693d58c36c3ac324a494a7186e58716d67d8315958c684d356d770a51860f9595a506191a1f226a6a15b5dcb2adab7ac20174c9224292388c91ca528a0ada3e8565830c32b2296a0aee038aeead82d5775bd173341623257726a2b6186b793332aac93aba8ac8b18a69b6d38c9a0714d3e4326ac84f96f5f45b54d74429a61aca8b81f25ab2a45caea161935bcbe8619595fc5bc64cdb1eec0a762b22b222e30c28c6193e19ba622e14634cd110b30c9b0e30e327c42c2bce32de61b721634ec5bcc307c9863f839db32760a538cc35fcb55dd57))
(br 224
(br 181
(k 8 13 0x1392ea1620b76b4b2977334895a40fa69416ec3861aea7a99a7c8335752940e11b4998470bba9a29a7c9410e10c12e466a72177335597344d0b11b62dc2c46090b05899a3049d26c5dc499c21525d46094d1497f4a519416e668c090a19a9c85dc4dafa2ee274cd5d42fa2eec099aa68faad8bb93b13b09d0f921460bca1821343025f4f91f5cd6ec1344e47d69431ac08e1acaa68634d29c619a7149c8851331ed6902dccd4e4429f20b13dd4d0c3304f55fc2942feb885cb02a68c09415d46e47c9713056d)
(k 7 11 0x276bf81823889d72c858699934ed6f15d17f52c524c8ade0b75742dcb556d7709dafe17d65c2768bafe31a5748baeeada9a05056d5dd4b02664d97f6cd170564b538c69aeead88b90b15b2dabbadeba824da309364c162bb9c62b20b95dd390b92145654d5740ce7c9710c1564d1049a2e0e36cce705797764d0b2d43e42febba722da0ac96abb9ea42c32a335491c5750acb5e27a7c9821a364468d970e35fd4d30d57))
(br 176
(k 7 12 0x2c6ae85753b0c15ac9d1a1306a68ae89d4e442c66860a9a7c88b89d0bb9866694d56426aae8c9b4a2b2334aeac642c2e2c68306b5a76d689daba4e822c619721f2588c1535e518d0dd96333430c9d2bae7935019ad49a230661861a2ebf8c19950aeac6ccaee2ca6ad877740c3274e107cb061a2b189d23445c61a1613a0c3274e104f9863448d774574a6a6af28525171630c1bba6199a2c642d8d0bfa765954d6d465)
(br 200
(k 6 10 0x2e266a9a1922d25954d0cd4e44e5571811692fe9d9570cd4e5e5042965535b51945d49c816ed285b952668c95347d0bb90b0c1abacbac62ee9c85042aac6ba85f4c10aca2e17261a9a3465d57755cf5)
(br 164
(k 7 12 0x2ea2b2186bb93b0d28c39753d4f914a16e13a9c9756b45d4b28baab616e30d777756b3341523c56b16b16231c9a869aee2de2dc6509d0f16f45284e8cae68bb85516b2aed984ebba7aaea02dc713347d4e57d05dc895a4ad8bbaae13b2d6498b74e55d)
(br 191
(k 8 14 0x6ecb199a5745649d0c09f222e9c8d098d565b30385174e434d5977414a3689c91a9a8cc83894d3e42d4274a6a2e9c8608410c11141826193a58ca6ab2268648a309c8ac9b3174565dd334be9f227630ceb0cd13a608619353baa69ea3021a55c5c93322ea5355914d05b99a7ca723e8609390c153427614a7396a0f239cc313b34a535177342d639cc316f2768b8324c1272186a6bca328ae8b2afa19aa683344ea72192a6bca1595d43e53929ae68fa3064ec139774639355344ccf91171ce60ad67ab520b5ae2306ac8b8852975565b334a366d68595690ccad6acbba6683d559634564595692e21a15a5dd26a1711f5a5535b5)
(k 7 9 0x3e46494108b4e413aba96b29aac8a68a69f25042dc2ba5c8cd5ad390bab32ac89a0b9534a0866466aea535590cd4e47d159066ab2ba85ca9a09d22c4ec3356b2d5390608ae9723356b0be9812e54d79422eba8c3a9a14a22e4dad6328604852722faba866861d812e54d1f5a9)))))))
(br 206
(br 166
(k 7 11 0x10a0af266b495215d4e42d654ad27896209996e589390b70498b72c5690895655d0564892bc16b7045ad735a45ad812c415e448e67c81e4b58b5ad2b187c8af1b6c39526686999707cafeac85cdad03dd7336d77057aba2a5655a4c9)
(k 8 13 0xb68334d79122947cafa1875dc5bd7d4d45240e35dcc92945dc429f2c081ca5295d5dc654f95642ba588448ac97d3e4b5061aca08927d591171732b69d92612e3ac1eebb8bb8e67c842c5713a4496e66a7219256c758688c90ac8ac8f64dab607930ceb6f41928b98727219a5fd5928214130ceb15956c89044ab2112688ac992528bb822e6696232565195564a0ad2ba8548cd099936de85d8b997f2de9982157564d6902ddaf26c64c2dd0b564a08665411a516eacaee16230e5ddeb10b2eed782ddaf56c5bc1dc55aca2ca694290bbb4a266d9b5ebf85dc575cd69224334214b10b10cd0ba214b526c10a4d95e0cd5a4c0952152214ab3e410a2a4d11690c72d2dc85bc61564e505a4e31dc22c5589d2bcc92956b))
(br 166
(k 7 10 0x5a45a4569e22e439cd305adb15a4b88186b5aeae08b587bb1e306c3b52668ac83e4b96043c42b2ba99ae089c95905499a3245d4b9605a956c5c4c082eac0ab619ab2b8217222e22e719921752dc6199ad48704705751e9695692e2daafe0c304b972739e22ee22e69992117204704931872ae0d345d7727c0c64488312e5b8c333591)
(k 8 15 0x6d4bf9495c430ebe95d6045748513b1712fa7c8be95d5ddb10acb7a14a564a4afa5687c8c09690e55257d2ba19a1773255d214524214bb9121575c4525652fa7cb6217d112bb8d69c1044a0138ad6a92b48ac8326295bd654d697d13b0b10f64dbda0588da4d8a5715490999362d25c86d14a3025f5ed17d715c156cad5ac102b295d1f217216b6b4ac8a4afa569e209309345c56d0b2c40935753b22e4f856c56cb589d64c9315d2d6b996e66a721925c4564da9910448d1564408c88b5959524397e4564564bfb6a1695942956b524710b4aca5045a4ca8d1565c105ad5b7341a2b5a924d41e2a48b28adad6b4b82d695a12e3ac2c46d0b5a9256c56c16eadad6e0b5a2ee5cc5a4acab60dae685657f6d4186bb8adad6a4bba668b79592c60d3524c8aee1867582ca4cd6b5256908bb663acbb864b023666a46cdc15a431c4d9775655b5f575)))))))))
(br 96
(br 176
(br 161
(k 7 12 0xaf2de1cea5815e5aa766482eced05da164ec2ed6b29c47c55c690b5b0e55caf30ccd0b71790f10c6ac8b903f91f565af0cd3e4b498616e11730d9f0c35acbb07f0ad29cc182dd6f4ec2b51f0aca7a579566887385ca2e18f5cc05ef48b15bd3b08ba760c32ece75acd3)
(br 143
(k 7 9 0x2ac19a58cb9ab219abc90616542c5dcd106896e6684d4ad0892340b65c8bbb06066aee5cae6769b65181dc2ad3b1b64d8234ab2e42764f99a698b984f2ae0b75cc5dd572ec2dcb195733460c69c5d8cd684181735592f2bb9695bc0a76dd8352cc3)
(br 188
(k 8 16 0xe514b1a61a6c9866b0658dcf0d333219a68bba1935c5a507683954d31a46b9e1a2ee8b8b4af289a15e0af20c411361da688c686ada84ec9d0e513a31c2bcb95349509511a33439c9d674186699751b62b25c58d02149b7342e5b53b428c12a73986a682e44eb9a6d42759d33459085aae0ed1a67398630675866885b5639413eac8394cd5aca69e231caf11c694ee81cae689a10a1a44e84595b7f4ad3b418627ce70f74ec775655342e2ab869cd2ad69db1a12a01e49526a619b6106698d12341864a8d115b234345a516f0af22cbaa6a5685dd571ce4e8578a70ad344cd6748f)
(br 197
(k 8 13 0x2e42e4650b90b9195cd05c9ce4a873861956ce89d8699ce4e8b28699a5165276ee9a214634ca70af30ccd18d2ca04db1a235cf26a136ee85c89af28b885c96b136e79dd0854d413b30cb9135cd3b40e5684bb97215e1b9684b9192cc8234b93e4b4ada1360cd20c2dcc309d34c5cc3b42c56b34c5b0c304b99a15834cb917c694ec2ee5a57316920c3e44f9a64282e4ed0b9274e716434c215571650db23436c2ec7285d9d7346099865685dcc3334af0cd0b79b6c9821cd11c3334c30a71ee69a761a61a65390b39c8f)
(k 8 12 0x2ac2bc5d8c719a4182acaf28c33427a688cd4ec334ab866aca1dd2ec132bc306789ce61855c2deb1aee9d89c9ce6984ec39cb2b0e5a855c691ce19a579861591343c48d19a68869c831861b6b2860cc339c57ad61773448b85aad62d62d67cb061b655c36c359830ab0951a26db46579462d60b6aee5acaf68c2ee348b594b2bc73b06618688644c336c2ee5ad691920cd5ad592bc5655709dab273ac62761ce2d419a7c9692b268aee08d1866d8835acd323d9d)))))
(br 181
(br 105
(k 8 13 0xdb05491a24423ccd0db1564d823cdb04383f03b8872d48f26cab215650a704e5332de5dc8709c8a909cbc6b787e5ccc714e6185dca984389d0558b16530214e5d85a5531f2428438c72a46d056b022a63e4850f94e429cbb5d4ab3d432411e6684784791a5c82148d26cdb011e7cb96538b786714e34986ab8b2829cc35641862c49d06d0f70fcab5e465c234f70c355c3dc06d2adc11c4adaee47829c5da2e3dd434ec23c2ac23ca70a74c487021c8f4e42acbb24429c29c56a7211629ca904587f25453976618254b68ba0ab23cad0359860a716c3590e4e823cdb0bb4cc8d2e4e7)
(br 109
(k 8 14 0x266ad8695812cabf8dc8f91575c56d1731cd6a4ac853ca33465cc29a4ab520c339c7badac08568b9aea5945b4266469f2c084cd5b2fe39a2b57356429e30e32bca29e195cd18d5b571704a116f0d62b6dc8704c32b6d29731331a92b65dcd1afe1335fc6b5a410a9983348f1222ada76059d0ceab260430d3b0b49062fe5a463214738b28122bb8f930c4d4ed5642c6c79735c40ed28da127e64d8128455c595530a519a4181bc5b8af2ec2bd6330c6b09b84e8bb30cf90a30bb30c910a32ac8f62c1ce4e84e88e2667045dcb294654c534b92840b92544ec9b1ac30cdc8b894654c534b92845d04a8548851746689991a5c826c8d0e74cc6191e05b94239cc3274f90cd13375c2ee54c9b27428c57899936478284a30e74ccb91dc28c58c9b0a32bcab5e41742441ce998ee4781468b91a558a68788bb2345c4cd2e419a578e75f419a578e75a531)
(br 104
(k 7 14 0x15e5b87689d99a0b96847c873ae20cd695590cd5a4ce8d60cd564157565a711c13b33a66ab2448334bfad2057ac666ab2b291e0e75c468d6950c0a920c4687a854b7a23854acad78f95e4c30ac9790bc88e9b8348af29cc304899a234b72ec604b68bc971165564ed1370b930e2b61ad771974d4e72341e2739432b4ab)
(k 8 12 0x58d3309c9161acc18549390a9272c3a66618ab0508f128c146c08610af3c4ab02c4e7172bc80f24695aac82e94f15e4ed6905c97939c15a368d22b211c5a94f3c470c5948b185811790b70871a53b5bc156085793422c426c568d215a57952619ca02d8af194b70999422dc2dcaf26c294294af0a7053aea328831572ca3b8af2dca304499229426cb102bd1714e31a1614e4ec2c4274a545c7b011e3ba720c2b482c53b6645913309b29cf907b9362bd712dcbb08914e0f969cbb91e13926c2e2788368a91948905491217754cb49064e80da448ccacad78f923cf51c30b714e5d8bcac69d85383686bc652a4890ac872b5e3e5652724795e2b2272d685393701eca373c5949c8c6272595811659909d2a455c29a2e843b5ed394f5c4a130ccd))))
(br 156
(br 105
(k 7 12 0xe70c331c55820ca917214e2fe4d8c715676854ca32ae4e82acf52ae35b1601dd574eca993527439c39c9d0e731c26cab1ac1a45d8e718e23af22ca5f53104f8c31e47384d1650f239c5943304f92a26bda17530dd30ac96a4e82ea7386930cb9073aea55a86061ade0db61d650db55d530ab94d0a9604ed1572d57715717f21c13354d872fe6185aaee7382c93515231626a349d10bbba62ae5dc9b685794ec8f)
(k 8 11 0xa9b0e5cd3330c1775945dd570af64ca307398754c21454d3b62c15a4daf2768b78a30e754d4f05e4b939c2b2534b91752e64d94208f534ac95e998e18c0b1e22e9d8569ce15a57833a2285f2345645d4ac88a4e8a6965037aaec78acaea56942619b614d30c769590db14e30c76bba0b4a760e8b28b296e3b5c11692caee856cb29b611e768dad684e8284650e42dc538c31653b5c10c31da1da478dacc829c6b0b110aa18564565c10b71c429c6b62ca193a0b729c194c323cf90b71721862625bb2e2d20d2be8b91e436c8f2a4cd))
(br 171
(br 188
(k 8 12 0x54c4f9362bc1464f9726d87285bc8f1e23c83c86d92a0e752c788ea5c84e8d26185c5ab04a936a999205499a4e8395772ea5c8394c33c43ba4c49d1e21863c44e99a14213e30cf11532749b05b99a34c2a44a8bbae26d972fe8ba03197628c9f1772dc2a67599222e19a23c9f34c53c136b89da6d8ee1520b7ab23091e2e41ce2bd593c40b728ced0ac9e21064e85d55923cc333407f26c479860ad13a619d664815a478b90b926e1398617530ced08d2dcd109b0c31ce478b934daf0d102a664a9a3688d0a71866691e1b63d412a6d9861862fc5399a4e813a6194f36c27ccd2e4f9)
(k 8 14 0x5942da5cb7266435e478a982b44a8291226d9861ce30cd32e422e2da5f4396e430da10698ee2cad7952cc823d99177332bf847c7754cc902e4cd0b91ad8b142054d875f46d0d12342a66889d95330c28d173348f3e58109b97d3345d4ed06691e0ed23cc9031af191a618ed0c334c54ccd2e5b90372b6b82478b6a867c8734cd045ccd6448f0a596aa191f1174c5995c436c23e668db069b5ebab321b6b8862c9118b09f2e413e348e723daf3441ca186688da1a1644186bbbb2c58c59b6ed86bd772de50c066b42b88b2aee186b79420c9aee2eeb194a47b22286286c885db5ebf8768618d33342947393a1da674a103ddcd1f2baa860bb6bc3b41766199a488f923d8b45d59))
(br 161
(k 8 13 0x8f8ac8a72962a4af08d11e12a548a7a9673854d8709d2dcc900670664faa64eca73ac0a545caf09f9725b94627613b15e8b8ac9da2689d8b4a2e05f54c9d93ecf9762a614231edb88f8eb61ca708f2dc13e448d791e17f5a45a4bb2c69d823daf2bc28c18da317152ca145cc33342d2488669f21e216eb49716bc45c29d1f11f2dc16e8b95e5182b22b23293e18d564b713414e61825d5927d9f2ec40e268b517119f6847caf20de2945bad20cf9768b82d4f11761cea5b7e0ad2d445d9f5e5592acd10156bc90a3dc2f2ba97361d5305fd4d5e47ba7605898b5fd690565ed334c985d956b2a2e1f22e44d476b261864cc30c5c94e5482ca269b930cbb39cd3)
(br 188
(k 8 12 0x13339c2e455b6e0a92ad811592762bcf105d2caa585948f17765c21630daf0a12ad81054d33296619ce638619920952e42a614447d712e45d0bb96d0b954d3515322e302a792a08d3c45fd4b5c4770871362e65787398153c23c296508a59ce4e9867c854c4d9da0e7106c98a353cab36c1862b4b69ca2da35ec087911e548b98a79a931e7a8b298f5b57109d93a0db1d44286b2e40ea214f52da479f2668cb8bf9ce14e478276cf89b5fcbb1331b60f53e57508f67c2b45c85fd3b23ddb3343e4738c31532ee478c708d1f21b41b4bb04dafe2a64790a0da54956c08a981f2baaa65391764cd3)
(k 8 14 0x17f5a5330bb8bbb22346bfad2564c302dc55ada5c85943346394e548b96a42a6698768a99866d8648c706195336c234d32e5b95c42a6998334a585dcb77f45d063afe2ddaf0d32acc35a436c2dcc19a739c6046053514b5c4ed5651f04aab65b45b4a9192055ada594a96a456cb69f217f3e467c228c9013642ada769520a55b5b947c5fdaf5c41831dd330f930c07394af4ac61634cc2eed78ab30dbb13364d9109d98730c9982ad6345d7f5a456c1cebb8b1afe8b8bf85c59147c12e73b5e76ab24780c956c56d4f15b595cd32226a394548c91f2b6b7216d342548619f22fe33aa9992d482da6d9af16d18d7f5c16e432e09d30d1f36c3346db6219a324ed6a5710c32c62c609f675734cc0ad36d350cd5c4729daac94215b073ae25f5630b1986b69722fe16556c39c146b897d7345f5b158ca96a531)))))))
(br 91
(br 176
(br 161
(k 7 11 0x16b224a68f905d95e7585ad690eb574e5042860d3d2bca30a50c1a7a5787c96a5585a8911862bcbb3442bcb89590a7912b28534c363c534b48a49d69d82e6645b763ca78b2ade29ac3b060728c5a7e12657b6e06b21657b0e5189d8c315e5dad66686182ed4d27e708b58539761262bcc333431e5bd3b1651b730e3b8568c32bd833acc9)
(br 143
(k 7 11 0x325775cc325931a70bb5dc2deb495b60c29c28cd164c7b05c9b60b6a92769411831725a4a094d574cd0c1b9e16a588ed11a18615eee86944d7942359d334d12241a2c7866aee0a33345a8d164c31c6485199ac192e2b61dab9868ac619558c34476b26a483459515b2dea0ad218e1a2518c32e4a5)
(br 188
(k 7 12 0x5184edcf13b2e44eccd60c5dd731832e615e18e72b26a6828d932e6b48a682bce11b64e8b28470b214d214350302c19932e6eeb9a2684e85791a14e2d66890ace99a7c815e5d8a30c919a49b2614610b4eccd085a9e57b060db4ec5dd570db39d6325c2b40f24e8e79ca6181864e9726d812ace93a26a26aa695a648302c19261413e47357121430d3b011ec192616a29c853e406a46b32575dd17715d4eda5334eb)
(br 197
(k 8 11 0x6946d81e4a52ac3e45289d99a2bc15ea78bba7639b0610b10616d5c4b590aa4830618cdb334af58c334b18234d109d334850c70b1b061722246116a6695e5183e4e7033ab58b52249d0e6579860b110b3564dac65cc1775cc730b49a213f2eccd20c618b98b69d8b98b4885ac6276c18e61a21da2ec3e50b3348305a8a73345a4d128c8518316a36c2c64d8b91066387c986738b20e70e721639ac6097694558db30614ab19062d214a3e4e717710b55cb18c39775acaf30c8f)
(k 8 13 0x16b0eb18e2d66685d906c987582ed7720c3ac9360c2ac5dc2d4cd3ad630bb0793345acc196324c2fe9d8d1aae3862ed6b0669126a5632bc60ce730c5ac16b344af0b595e618b5926d18344850d12bc2765a95709b15eb592605d96abb857ad61cab7906c985a439466856d08688cd20c1a2669b616f63cc38618429a2bba920c30cd3457755c4f42249d07c9a20ee4499a57ac60af334089274e119a1ce2bcd156413a708d10bb95e669f22ea03b8f2b196b1a257992c18b5855cb595e2d6e198616b3445accd15636c55c61d6b24d931872de0d136c41873986bbb061c20792b4469a216b344758528579126199a0cd2244b80c65aaee30ceb3256323d9d)))))
(br 166
(br 102
(br 124
(k 7 10 0x1631631754fd6516b14f14e505b708113f0ce174895d4f507594e0ca61823c7913a3e84e89f88220c605330c0a6223d7526c9308b88a33a10650c988ca14f5d4f518428615c2829f906db8b9a661eaba94e1062e6998bc9b63e90a0ce93a215310c31462c4428fa0c9bae1ac6d8999463e9360fa4c4b90999761a35acc323caf)
(k 8 13 0x528549123989997f17f5a42a4e515c162b4832489574548fa1262c67a8ab96b2bd310999ee5d415a498af395790b9aea1124186193f0c363caf50c2e41915749b4fc2a4409121415a45b4b195252a3e2863726746749b18e498ae90a2ba7a8186b49ca5751f14310a47c27e548499ca19147c4cd9d2d6aeb6e15d47cdb1715d61714310a47c4fc15a49852a3e72b6e23e6d8b8aeafe8ba1923025c85c8ac8c92ec51a7e1734cc0b92bd3336c2bcbb1730af60ca19463d8398399062ba234419b6106518234730812bcbb22450423e408c213318476ab22a4a5030a8207936cba8fa06760ca73ac77016b2bc5ad7545c5d4ed64c50476ac6498a08ed20c20c8b82d2b5857b823e9021c15d457ae20af0af2256b03e91225c9b574bb057a820a920ced03d5712244b88309f912578fa5182feb182fe448a558c2b6842d2b1906044ae24991f5d41e4528ad02947316958ca9224af30daf))
(k 8 13 0x2142665195207c8458ba4a858c5d2b4a909b9520a11ce7ca660a91ec4484488f1427c95e4e85c85caba16b1ec529520a31d65c88f84589315c1ce3da66548ba0b9051972c0847ce716b24c579523d85c84a95252b5e729863262c61844e8af0b189d1bca12a44cc51857864c7d1cc51af2428174559527684a8a50519721da2b452976428b18f91561424fcb18ba548508ed2661461dcd68f92e423c28ca105c8a32848f8ba6193a709b60b10c313a5c8529527684e93f0b11520774cc2e4af2747b0bbab211eb494a70850858ad215a25c15a294e7142ac823ce723eb48f212e6041dac09461af604c32e4e531c15e50c7b03d8892142ee3d93a5d81762bdaf2745498618353c5dd5d04e9f2174c33acc9))
(br 156
(k 8 16 0x1690af564f90bead64c41495ac9d5a47b1d61da2b4bf07b12e098ad60c32c5771ece131c07b2b43e4266508509863d93a7082747b1da5c9b62e65dc6d8b589d96b50cb9976065d792fe32eb9a762867c93117356d99042d952f245d65117564a08e18c5b26b5aea0a73e42e630d6528218b28cc9ad644b0e3383b850c41ad65048514104793631d5914f0892ec0ca5d986b59262e61495a4adb5604787d24d5b6653b1e4051a9255cb98f60cab9aba98d1575f4f9028c619ead08f92256b0971a110244a760f5574ad8ae9122664b87a9f2ac93a0518fa448408a91721ac5dc8f2862ee4b81463eb5e1dc895a4286b28c99330a21021023e8b52256b4c44c43e8b28b50b51ac564b28fa4483d56b23cf92bccd)
(br 161
(br 100
(k 6 9 0xb595e30c3e4ab16b09d2249893f3842145953f2d630c2764096b14e2ea214892eccd0bb081057aca5aa7613f19a0ad53cae90a3622a45d5710ad5e4b55944d55960ceb)
(k 8 13 0xc22842d2b59124e8b48eb04c4a116b2249d6745d0e216a2a42d654ad25685793116b2ba23eb7ad27282bc294a95a44fc4ec4ec810c30ad2bd6b5a4bb0429f20bea92bf9875a4c7830d1f0a79065d4f513f2bd8316507b5744686bcb12ca9f8f95aca30af0b2b062cab5a7e16568c8fad23e4ab3444ec112b285a5652d62fab89eaba8568225655d416a1f247aca5ad9d0b404bacac184b8a54ed6947c10b5653f07ab064eceb16b2ca98b1a13b035976b591e1ea2923ac16f1ec44ad6b4b626747105a4c315742d710b4a2e2f25a58359453c28c5dacab5aea0eb5242765d833986b495a588ae85794611213f24cb942c1753e58316942d650eb2d29d830eb192627e05bd496bda71af61d630b92bca313b0c3893524af2ed6b214cd))
(br 97
(k 7 10 0x5d05dad6a482ed6b5645245642eb3a17668cb1aea1ca334ad2941795958f0579765bd7705db5e67419257af258d3b3ac1e4344668fa0cd5649d1790cd13a0cd5b5490cd5659d1742a42744985e4b12bccd1c42742746749308f2bccd5d4f90b6ad6192b285b56b0a9192b28b5815e669f2b2892ce8c693d16b3347109d0224c39f2b285d9875accd5d531)
(k 8 12 0x27e3562bc5ad3f33427e669b61653342761f2b599a5d815e4ec2bd6b2ec27e3989b15e8599a322674bc91f05ad3f1c2429763acc964c9303ada710b176bba6a1ce42c5e5775642f2106c58f72ec5dc2ec8336d6b5cc1751ac1756646b1cc13c4fc6b24c4199a2f20c99920f723ccd18d773ac0f92bcd11773342ee6685e4cd42c5955b1cc0bc90a6899a419b6b18ae8ed0e10f92e4db11f09d0b522e24b3a33a20c578e207cb0e5785256b4fc850af0f95945942ed770af3e56b68c5dc5dd6b5cc45cb588faee18b564bca16b199a165214c78ce97945c3e41f2bcacab587c9710f95e42ecb791f64c2f24288f8e2b98ad91f58d77344a3))))))
(br 86
(br 161
(k 8 12 0x578a99462ac2a6a48c6ab26685799209f2d413e6694e0a721c14a5393e3242d4539a6a9815323d6f1c62ed570728672bca730ceb034ce756439cbf9872ea59462cc6873b0eb0873ab2b5a7e306186b9869b721733725c99231e45cc3830e2e9527082bca71ce7285d88bb266981767b9020a72c4619ca2d65499a2a617554c791652a64796b3257904f99a32463cd38c797f45c1723958f14b5fce730d59534534b2815e3d986b581222acc35fd3b034d6f4ec5bca7aa67b862c2c261b069d8718c90a9334f51535243345ad6553c10a2c5bf0b5a92d68668c35957f45c0f5535170a48ab2c411217c8730d6b03aca72145d4f50a55255361c2bc394ab0c88da2962d6a78f6176529860bb4fcd339d69)
(br 166
(br 80
(k 7 14 0x5b4e099a39475472b02135274156639ca18e1ca668f21b627405d384c30e12fc63b7a0668eeeb8c9aa61c2368eb3fac38e52a57902f2368a930c0a955c8b2fce11c117535a408a933539030c7d33409f1f4cd2049a8639caac84082ee30d7f36c63a6a0a991eea9812a4c9)
(br 143
(k 8 13 0x1875b43b58115b15b7343b4394c35b4b0861d6d15b055986b6b020c339466ac2dc9720d354c5b45949b5fc30d613242a699819a31d8373cb0836da30c760d7f50461c3d9bb1461c22eecf8b1936bf986b48186d3ae613a76ab21b633438464864baa4a8604c9aa69a839cd309d1620ed19ad38f22e4c339439c24c34c810d4ea87281e1534cc55cea8e572436c39d337f45d063946186abb5e2ae3b95203c9867282bc30ce51a427c790d32a4cd1d51534d4c91b40a93842e42e58117333e1464d9527298636c648f61ca32427ccd25d79)
(br 71
(k 8 11 0xd29ce63ab63025657f0ac84edb334ab4afeda84e4b4b5a3945a45a5e91ca5493564434c3b581069972739655840f22d2d89920af32e64a6a1652243c870ab27281266d84993e668c7045ad264952ce8175335171da505771695b42e41dabba721ceacab616b2ea152b2a7222e0d36cc65da35ac99ad20cd45c76ab2bfb820d30abbd2669021c206f324324e1754950d30698f2274ed04ec9d30ce10c0972302bf8378c0b4ea99929a8638c904999a31c6493a0e332463b7a1ce2a6d78ab8adbaa368eb61c19a2e873b5e1b4759a6548ab8738af52c2e5810c333430cd3030cb939cc739579)
(k 8 14 0x2fce106daa60eb1e4c0baa6492a187187326eaaa612e7557f069b9212e3b9fd5b428c54dc935e0a99864e8f63ac4b831eb5ad2fe8d09ef30235e31ce7755cf2a43842727085ad8116b64cc954c3b46482746d3857f4d43b4708388274e11a41b6668f2368334334695ac13e668f24083b8498db2bc22c5ac2fce12bdbd1a654b821a631c66860452cb11a44ec52ce71e455c7584cce716b0de498f65498672835abfad22825640ad9da325e92a58173419739cc70ac9da698b489f18666b821120cd34c810c9102d69350810d33b464952c881b6668b499254b3a04f8c71e4cd1e20db13e669020274e731c699da057b3a3081a6c0aa6428758f264a6a1b63243249d0c716b0f264b7a0cd192d78770da3ad870ed19a15e64827cc91b41dceb34ca95e47d))))
(br 171
(br 80
(k 7 13 0x1e214a5e4ed05d9622d6a7827c5284f86d92e2959d038db95256d5dc0f66d94956d1705d9262b22bc9f2d4cd09f15b45c27ccd0548a53b4db2fc19a5b5490b9ad6ac878858d49334a503caa61b6d3852aee2769b849999153524673acc30af0619d61865793a117186a499a0975e44fd812a4c9)
(br 143
(k 5 8 0x15b5950b2a621609f604634be90226c769b61875d468c571590af15ca530d77)
(br 71
(k 8 14 0xcd0af3241b62b864aea19236c0b14e4ac88e6185acd30d32c66185acd31a3316346239af30df715c36261dab05ab3ab08b5ab2ba9121860cd30c19aa4b3ab18668af324a55dc0c92b24d4ba8a509a89a27c5730d771d32c61810c9594bb986d184d4c3382152ceb2a2c634c6d836c577dc34c64916bca760ae0c95d49f0a50ce16f69c36da30b5176c58ae61830c5705299a4f94ea99d6159192b29770b59a23b4b29b60e33250b4fc0c96e45a9c62ee2161c6bbaf2be839cbb9a69d833433436d9d2a5790cd4e436cc959428c39cd35ad5b)
(k 8 15 0xc91b63d436caf06d8458f65f8c91ea0c90f25ac2c4bb45c5a99aad80bf564c35dc2cad389f2ee9d85384689330d533ac5ac372b5b7a1a67689a82c4cd704f68e0864b72e2afa4e42d62ca294ed734192b2a7a0510daad84ecc33ac324a55f5810c79915dc26d3f56414a664c90c3aee1623259515b6e45ac6e5775b454c56c52ad6c08758758a219a0c3176bbb0e5ac890688c93c4a55f5490cd4e434436c648890e5294b5aee2ca5ad3f5659d05c9a23242ec5646492e1a232467559295771533ac1daaca7ec586d8719920d326c126b599a0cd36c334bb1ec3242ca669b64bab605799236d3b0ce96d60436cbb54ceb5e47d))))
(k 8 12 0x7a85f9c23422ee6db3a366be828cc699a19a3dab60db334970d3a761a6a98619b67583359d0d3186e7830ccd18c5886692e0f130c1c67398e1ee504ba99a1a60a915ca099a4486692eb48638998b53355b053aa634c6d854ca726e15e2d49baee619d647857854ad23ac30c0bb5256b1720bc9ea36ab61564b9ce6383b48934c1590ba44aee0d30d2a48a95a42d6fc81b5491c4b1040b822a49f3347d05acb2b5a634cd06d99a4b84cce103dc8b384bf07a9ce638a987d16a66ab619a36c21c1b6b29594dcc33aca1))))
(br 81
(br 161
(k 8 13 0x14d61cab814e60d4d61cab95e2ae14e14e4e8e65d8594a75ac09f05396243b0e71829c9d2ed530b5047926126534595695ac529622ec1124289f0b52725884f8b5962b485956b13ea68102308b5224a52bd1702ad492bc2acf90ac9ea524b2ad22ca3e421cab5ac1567c8c3ad2a99a20b90cc5342e47924c2bcab04c5652c47c8588770af1c68b956b58588344873e42e54d02746696a4f9d6a99a60935aca683356b4c463cf905c9ea24c262b58a111e6684cca1126708be3ac09317d9f3060b12fa2d2708d13d434e54daf5258705d9c23445d56509a8a52c5495fc334688b1a621ca2b2284cd5358f45c54c74c4e93163c1a2c790b19c5942ec668d31a27ca2eab869c8ba9a3561cac785ac93142d3a62126284f90585b7072b4e6dc6d53438424ccd4c419a498a13e5cb0b599a09315ea69ca3447b1491422bceb29cc3)
(br 166
(br 102
(br 97
(k 7 11 0x2b21b43c42c57508d58c11e448a934cf50aba6222e4dcbf022454a62b594e1122c42c4a9b022c634c5888d594ab91e4984e8348f929c34c8f057436ad63e9310d323c892bc2b2448699528f85782bc6d2ba9c833ab1aba5c5591632a4a1)
(k 8 16 0x23ea08708ab95927c2a4a5184172564a11755e4ed0ed15b14f3c667453d8119d2f2abad61527042eebab2ebe82a4e33b4b10bb27c7d14f09369c4394e8581775ace32c4528638c3b7e2aec7858ceb98e11e5385292ed39261a616b38d870bc90b61ca70539625c829e5956b2c45298e4385dc33aea2ea4e8d327d530eb01f2398eb61c772744dc4ba7e0508ca10e19d6d18447c509da09f2b213a34d771dc338c09730bfb0e8f90e3e9721f226247d4117204f8eec3850a6e1f22e54129e3085c4595411775a45ad592243e45dd5d0932d2372309025c8fa579b615736c1ec58c5382921c2ea1492611e5e4ed14a29e0da5d56517555cd32c43b44f8a52fc274bb023c89085862574409720fa509b626613918d970630a453819716d6b1f48108f043ad604c7d15729c932c44f8a52bd17))
(k 8 15 0x23c1dc76942708295cd2da1ee3e8af15d22eab81f23e8af6041f23eae607d1ec7caaebc87c9812ae9883e89511e45c274768cb98f1876043e4acafe3e8ee14f1f43e5731411f2c790e5091f2e429429ca109f2a4bf01e57926247c21ca12e44dc338b104a9423c81427a85591a2558708758ca90a10a10daab8b59772e655c25429c6103c92a9cb1e5793a70811223c870b105d2a4a715904ab5ebcaae4982a455c9329d1f0528bf12a34852959224af394c302a5912725882a4604b92c452aa607b2142a46d33a0af21452b0206d2a56513117e1411b445942558272499421524a828573274c30d3af214260533106a99c23020e1156508f2057b3a47ca55a42855910b2a6284579730b1a1654d1f2e4e531c30c72854847c9b3b4b105cd3315eae8a91ea0db11764c0fa7bb02428175332a4f92e4d3))
(br 102
(k 8 16 0x224388bc87c93161c63c38aea3385093a1815dc5e56b2bc56c988f90b5b0e4e8605770aeb6e2ba585875acaf0af0f9224224810b59f238aeafc87595b1171420adad610e49917216588ed1732924f8fad7836d9909d0fa0db5dca991e7c85f55318f59549152ce85d43dab625c54c1b6bb9a62a6ba9d6bc8b28a48a48db17730cd32ea2b6ccad698bba1da1da2e4db0b51724f81948904791224493142618478b2b025ac45c63aea07d112ad9310499867cb0e3384f84f96a2e44c42244891e619a60890933e55308926231a7cad60f53e55927427c11e44ad20c35ac55d654c46044787a87d5acf92bdc10b4853b1e2ea31d7730c59430c67050ab24e87c8a103e5655ad312bd0b0b11490c32bc7d08f04e8fa3dad209d23cf90c7ad65953145d97)
(k 7 13 0xb108589f13124cb509f0ce2d6459520a7234a105bd9d09523c5093a0bb8d63dad22ba234eb055d6b2753130c13a3583b5530f6ad84ea62639c202746f284e104e9422a4c313d13a3b4b936c2c40ab17730c893d416b5249315e0af6348d0b595e2b27a93a7c96a2e4d3))))
(br 102
(k 8 14 0x13e15e3d830eb59572bc932ed1704d87b2ec14e5890e18e1573e45c9a61f267c2f88b9363acbb24c16a718549a62ae3b45dcc895b56430e4988115b3841b48d6cc5dcad8bba92ee9432ec9f54c24c7b8ab97f664356386a182c47908d275531ec564a193e15b55c932ec053afe7c9260f92d49f34d3b0af0af56449824cf929a30eb4aa61975fc5a44e8d35bc34ca68f955d3b0356ba89d28474caf565770b114d1f257855c9d0b124c2344495e262508ca13a29a4c4930d32bc7d0751697f4574cc8ba17f224f93d56b30c4cc768a11772ae4ec9d0605c1134b91a322e2d69995e07c961224af09106a26e5345789d194a130cdb)
(k 7 12 0x1f21e4578a104d274e10ed15732654c932665c8759310ab8fa3b4b11b611a29a169524651ea4e8eb08d0650ae296126398e24e95e0a108b2549d0af3ac5f5312d4e130c1365dc16b1dcab1864c45dc619d67a8ac95316108956421d8d2345acac8cea6a31a46839d7d2444493a7c96a156644758892e4d306196a2c4698ad96f12614d5ac2bd7730c534adaa67085353109b56c4c4a995b61c5aca9afe0bcb26718c31a61c6a59530d356d7739cc7)))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x60020008500000000000000000000000000000000, 0x59640a00800000000000000000000000000000) :=
  (br 105
(br 181
(br 183
(k 7 11 0x850524dd1a53b1960c7aca4ec850c7b6a7a87c8d79ba6596e18b29e4ecab1862926786193b0c302c4ec61b960dd814de87a88f62c375756bc0eeb199e5bb2e16e30c186438d796e7a8cb1490d69af525694ed871870e13425a45f07cb2e23c53b962d21ba9d90e1651967c8c10a737478c3048f0dd32daf2dc2d23e856a921ba2b56533cf7)
(br 156
(k 8 12 0x9d8e31873d4748ba874a1a0c7b5a7085b9ea668384b993a1c266afa7c86e417261ae6b38da9a11795fc0e927461c7495abe85b99acba9232e5d419a7ab1ab2a62049986538428f509330ca796e16221c087244b129c21c61cb76bc8b0870872745d8539860af63c6bc5393a1a531a6a90a5b92a12622e5785890e3962ca75daf2dca93741696b4be93a3343d46689e0831329d94f1dc26643826c871972ddaf22c0b92dce905b9ba2b4f5254276be87387391e2ad652a4c11670b395ef78578428af29c7bb16316e18b98c69a1316b28d29a11a75e5492ce0c10e2d28a4af23d4126538e730c2f2a48f562d9776ccf)
(br 174
(k 8 14 0x5fc45c30ccfb965f445c5bb16cb8d68d6b5e19d3247ab42c386859f2762fee58bf9876bc4ec2d2bfb9630ed78da067c998af65d7f30eb4865d735c4b08bea68635650b2a92316ac8bf85aab2369322c662c579aa292594ab16515e1595fd630ceb426358b07a9ee61c892dd3f1651974ec354276538af32d170a71aa35e4c98632e14e9f8bf9a118b2c62c665b2ed796e6e82dc749591175a57f3420cdb3aacb1a31a31ace8c5ae6074aca3247ab160f562ddb17367d69062ddb5cd7119b053afe62c8516e3a54965ccf)
(br 102
(br 210
(k 6 9 0xb9856aca3169d80cb58c14e42b165b9f26e8b38679ee2ce4383448531a0c36bc30cf9374b73d4152679c627e53433cb70a9304ed)
(k 8 13 0x6c4594f919d2e6d49710f958432eba8b98f533acf860b1aac8c59751a117d65d9f0f90b09f2d082dcf965d875245fc16573d7f33e8b8b1862ca4a2ee78382cea2ecfb2e1ad52473c6fd9d276d082dd492e6cbb0eb481aabf97d14917ca703f0374c6afa53a2e498539861175346e8d509d9da3d4c121c27630d9730e31665dcb13b31632e41b5e2ca9f96e16978c32e418c68da498664c68da20c770c5b2eb982d4813d40cdb3e3895aa499eed85d5650b894938a63d7565c18b595991b11862f2cf87bb16ba8acb1acd8ce9652e2276bc8bc9992eaa4afa0a730c65c7b99e32e5bae6ff8a497d2e6332634b717907caf2bf8d7865afece85d97f4ec0dd1f2a4b36c7a2e10e22e49826cad33c2c45ccf92dcf70354e52bc33cf709318f30c4c4329562926794e2e679c62ccc867b1aed862daf58cb765dc9))
(br 93
(br 210
(k 7 11 0x3e4911821f23047704889d3e44ecc12e467d6917f0f92fec386b4d50ab3e59f10c30c738dd0c30c139cf90b92b2186b8a9a0e765d6917c5a45a430c7393616e6eb2e1614ec5858f0dd525a10bf90a16e6e96116770d656bc62c5243046184d9b562d972ceed8618e918215e6ab3e6785658b0e72e431673936073112c39672bd3f)
(k 8 13 0x6c432ec5aea0c5982acb1a2e2584a486fcaf7bc27e6bc56a92c593b61c524655590c39e33d49d98f292d08305596343725cd690ddb82ac94965d9f0a4b4e13369ccface0e7685870538de30c3e46098d2e6292c3861ad273b2e32e5fc0b762d975a423c43b3e0b4b5aa4839d4965d876bc62c35e6fd8b664c383d4872dd3f0a49735e42dc569ea1175fc15a738c30bc9cec5b2eb485345357d65d8d1970ad3d4a4b3e67bb60ad5245e4cb19531a9f8ef8768dd0dd3e49f94e34eb99af63c5e4a99590bc95a1587bb3e634152fb8cfbba1963dda95a57f0738be6bc564c687398b0b730d6976c19e7b830c5f29d9f65dc9))
(br 84
(k 8 13 0x24ce75f41a95f4c6a9ace97317d31ab282dd9718731a31a738c6996dc8b3ae6b882b461c6d39c9f8439ba32e67a921822ce1f21336a4c139c5f0b9a62047b2e3b98219933ebe9f2e582cecc99f79cc699ebc8a78ebafe33e0f91ced09655fd170b994e1492fa62dd739c19e538de830cc16a4869ce4a862dbd3325bb2e149685875a419ebc99931a33630c58cf92dc0ed5246346966c4ecf92a68b8999712d24c49f85fcb8b1a5a49893f1b42fad08a72667c87499e7383e4534c30c317c6794e2e21735a46d2622fa7c84d84d8ed3a4cf39c72c2e2b1b5e33cb765dc905f4e933c6e87a86086966c5346785c9827383d5633e42dc39cc130d710738e917ce584e8b2b42608b29c931a67af20dd2dc8b8b290d27e182a78b99af5fce75a5a5)
(k 8 13 0x5a4c10c598d5641922ac5ab623057107c982bc82b4e75a4f50ab07b83b4815948699e5689f96a11e1f2559824d8b993b1d238c2b44e9ea0954fc534f916309562ccf1593166a4c139cb9073a7e5346e86a8749cee4839cb522e0cf59c564e74fca68689ba24862cd0ac2316ac9222fe7dc8b8a68dd65d692bc2e42b4374af0f92e42b45787c972e48620e729a374af1722482e4e75a40b9214635cf3321f2375b10c4b493a18d5942ce1b5653e4b50ad16a1f25b839cc30f92dda124473)))))))
(br 169
(br 164
(k 7 12 0xe72ae67969157166da81da5648bb26bf864ce763d6502b5172e6cf833c75b2a66c5ccbeb1664d5731e1930dc9ba9caea1523a5711393263256961dab0bb19a1a730ec99692cc152ec85a8a91d27386acd39932d2569766785ccdcaae372334c9b0e75af23265cc32623ceb186ab8bf9ee1711764f82d2c9a765583adb930c19a6483ad7563c3a40dd6e42a5c164c995f48761d6f)
(br 180
(k 5 6 0xb7b222fa7e4830738c953c3d4bc8bc992c3b160beb0e9c88b861ce729c324d164d75)
(br 188
(k 8 14 0x21c6083265d8f20c317455952136598c15345b430e724a92de332705935f4f916f0ab97369cdcb923e4ca9d61363042ca276478e7644eb14f2ce336c398f53432631ea6b2241bf23262bac384d8c333c2a4688e93e4192c996f0e763c1dc7cb0e758354c305cca961c69c61d9b5754d16f1873322ded58ee2fe63dc93ac2dec78739732dec3866b327c8a78608ba22e55dc90598739829d9561361a24787594e7cb26368608c3854b26136598c153413e14e438c9bde764790c9aae0eec391e1023dc61cc7b56739d616d4d40eb29d9363c61c35673b923b65d8abb265bd7d3e4991a72de1f25358f0b79574ec39d4f64c837341f216f3e466cc799ef79861823e54f1650c7ae655cc38f22ca478c78d58cf64ce73ad751870e91ce176559821ce31e5d8bf95764ccf0cabb20dcb2a10e42aae3d48f0c9b2a739d60e764c2ecc9ada08723ccd3e58b)
(br 184
(k 7 13 0x7a9520b31a25490a18711e54a9a1925bc3ac8506194e1d6478d12a45716f20dcd1b10f72158b064ade2ae66aea10e62cb381d65a8f22ed5703b4a916a4d85a972739d22b207cb8e438c3316e488f867aba1751751cdc73161f2619760f533ccd664d50bb0e975c3d414ed49923a4ed0e75f4ac8c68bb0d1334b7bc61935645bc5bde35f4830eb1762ca6683d4c95bd750c9073b0e7b4bb0f533461d9362cc1)
(k 8 13 0xab9dac69730830dd26476ade16763439ac6b6218b5fcb9b523165bcb9b1eb286785a9f20a92b4dd0dd1f21243e47d061aae58826dc727653de320c2e6e68bf9cd1f2375cb0ab8b337439ccd9823230781d64faae31a73bc6d78574b2b9ac993231a5945953b62d7d049b0e0c79f2c39ea0f961c64d4f0769d6c69ce040b827698f59575067b5e3d47386ea3e1663d439591634265670759bd574176f09391826458d326b28668ed0c9b165fd172ce0c9afeb286bd7f33ec6ababe866867d7d139644ed0cd19937a3747c976ca8594dd1d6aeae60b2afe8b84e4c9aca31ed58e69a9635955d559)))))
(br 157
(br 180
(k 7 10 0x1171ad2ca316ae8c5b2a2ba344c89652fa1baca9eeb782dc688205a12fabc9ce1c20c9b4262d5939d175fc16ef49951ab5f45f58b0b7192356be95e1ce35ad58d69d764c6acc5b360e16fc738dfb261eecdaba0a764c6b59b53464d6368587)
(br 188
(k 8 14 0x15d2743c8cb9062bc15e558a92dac38c9afe0773c2eb8a92da32e124394395f91e454ae639259464d6d5fc6d06a96e21c5f4ac9ce0bb32ec5bba16e26c728e91ce388b28b2bf22cac5b5263c32628ccfb2e392594b6afe057952aeb0ea68594589da0875fcc39ced09661d22c655873ac21063264ca9a1651632ca559613b416d6a4b939da1304564a4854b422b2524d093a1937354d0d896a17660858c9b2a56d1990cbae6418d8a92060b9aacb160a3385a1334f90b798718f1871ddef1877647902dca764c1863e5a75bc69d7f0f961c8f00c1565bf0215dd15c38b4e53b263425f5870a48b290253afe738738565bf0e710dc90538bf96eb28df96527c2a49c95d39c7714d0c3334f91630e5b561b9755bb55d9565ceb)
(br 164
(k 7 13 0x2feb299a30eb68b296d1952fa32a26c728e911f39c710ae9ea16e728ed6a416eb7b1ec98ae9870bfaca2c4ed18739da12cc0a321cb116e1652fa588b70d09592cac5bde30e5fdd91e447c61cf718729c684beade688ca85956f2345957f2ec5645f422cc3336ae8bf8bfbaeb2b2e6e81cf0f778da56557331e1ee17d575975bc32e769955fc32e6855d61ceb)
(k 8 12 0x2bc9165cdd574574344ce99ab180b7574dd69cc78c88cf9cb31e7683e5a565433a6e8654dd3f23c891332aeb2eb9839dbf0645d5594b990a11e15ecb8768dd1f2304d133464ce08c9ae65dafe32a56461c1d62fa6eb2eb98cb8be91e1ed684dd0b139a1624a966b7aba33a0b3574caae614e0d49dac686eb165b8c6b42352beade15e15cee81d6549dad4afeb2a7203e58b06899a2ed8f6843e59355c29a0e71923b4a716ec9b4e34ec7ae60f972c1dafc9cd64c21465b422ca1baca8dcb421956bc5944c8344c1735931b9685a72dc3043c87c91e16e1f243976345570264eb1baca8644d1684f75bd61))))
(br 139
(br 178
(k 8 13 0x2e2d2b8e2b20cd3042acd50c328d712ea0cd2b41da669562ba61af2cb809b5e57d1790bcafa3c8609ce25b961630dd2bd9324c0cd6bc39c5d94ec785f5af0609ce53b166189c8c99fd21c5f5a51391396bd8f66d5702f23b45f65d6315d05bad2d2b1634e15e69cab17d66d9353c66c1f2d08c113276c87066b425f54f0559aa12666ce117d394af1752fa2facd869ca76acc359c1babe8738dd21c1aa369490e31ba0f7204525a51cdc70b70a312c1c6cb87924c38cab58c08724c6d2eaa782b5490a715642b16668688498b109c9327c9ba0cf334ae9ca1ba53429a19867b365185989c8a933cad04e4852acc13b49b019e518b758c2d432cb712dcb1c729e0ad16eb4ac64999b3840bb384574e524c3e44e4ad0a7304e730d7f)
(br 184
(k 7 11 0x70866c852c26ea920833e4678ed05d92666c619baab80cf65cd387cb1eb1a9219b19b574214a91e468aae5181690c790a5c902cd8ab39c0dd1e42bce766c61aae6a87682ecb91a5176619ce6081c253b3604fb5ee39362ce0bebf8192abb42cda9e2bccb)
(k 8 13 0x57996b382bd672cc524578cb3742ea739822ce1675e4cf0ed2cc6eb2a0c31da6bc2bd9316e28ccf04e4c339cc11393758f0c78e52e4568d50b19721692a4c330439caf0bfa9e31e53ccd1870e75fc9b0cbb3657996a6855d751c90f230579073b1a342b3861aea18b136558304e730d910c99e337e73ad2bfab22f20f91e40f2d0b363b87c8bcbde1865d92615a5747c8356499c26182dd9b2bac387caaea48374d512619e1336fcdd30c2643486e9aa0a7374030cf139374c366c65c689ca578709ad1692ae14e27d6705a4a9374931567c819ab3b3e2bc559aa14f0f2344a716e0571aa7095e0ab94e708e327d9b32c0bc972dc8b19367c8b199b09b2acb30618ed2ec0ee3446d0930b1b962c6eb936678b32a4ad02d4f926ccb055b720cf5e58d3540ad13a549720a7106548bb30cc139d7d)))
(br 199
(br 97
(k 7 11 0x15734a2e26b43e4d15bc6b473a721ce2645b859cc16f42fe17c2c260b6a2c5572ced09760d2aae5d85b9cb0b7292d79ed0d50f9584a4b4a668b38b3b561795f5574e414ea48b39ea47d6f5942661f2cab2e09b55c5b85794e15a4347c8c1344cd06895a354678266d79ea39cc10931ea1ce608b73e4bb5640e7695710b3b2e668bf96707c971695872ed4d)
(k 8 12 0x1a55953f07927e1983c8d29594fc931652ac55c5841d72b4b75256519337a3e43e42b4718e53555909e83372c38c930af2ad65654b509f84db2eb284f8c989b0b758d6524c0d62ccc589b594ab18b197734a684d84e55762d6566ced0cdace0662accd8ab89cacef78f22ce2acbb18b65d7914d2ca1f23a5710d52ae3042664999b5cd5914d0e91f2b28688f91d2b886ecf795e3ad7919b1792ad5964c55cb383aced01f4b934ab1a665e54d0ed2925e43b4a4b4ab295217226c578608af16562cab2ec15eb382bd33173655590eb0d2afe5cd950eb5e5654e4e7))
(br 205
(br 103
(k 7 12 0x4fc5f5970325915c4be87c9995d55706ebd23243a46aafa32a32ebc94e0f57a4648d1afa5a839c2adc726c55c73b1676839cabafa15276986bf8ed86a87695a618be95eb381b5a727e186186edb2e15e1ce574a70e710e67ced1971ce61afe1db3b41dac9af2575675346949c8b99711462cc7299a1663245cda527219234acb8728b51da9f99aca811f5fcb38f266af20d0aaee18bfa7e0a73de59caf0d530c1eee795762d9705a98d354e757559)
(k 8 13 0x16a2dc42853859d8d2b43695214f32c186b096e7c8b0857ace5984e5753045fc1f23046b55c29e62cf90c3305d70d51822ba4c860986132326574d12040c31ac384815fc695572dda10c589b2cc609da0f9394b483e4b56941822ccb131a69470d932a45e5392babeaca27e2ce1f2b990a071afe5993f17f1db21c5fc9b15e42b2617f2cd3917f0c9afe15eb3966aeab207c9cd61c8517f09b161265871da1652c41ca4c972a782bd672fe136265871da1b92dd4f215930b997226c1723c8b292274aba17953c5a4c31672d226a3b5716e4132a78af3a43b4c382fa9e21c9b2a54d))
(k 8 12 0x1d61d65b8598cf584608598cb1311662623acb71791635fc3372c5e45e53119e4984cc4d96633c98956ca860862d5709cb42b3860896e589c931139182ee89cb52498ce93915a304ab5f45f4b396d0c10c13a41866842ed33254b915d0e97242dc4cc933e43b461b5e266266a78c32aca95c464cc68d0b0eb085d8ce830c955cd5d14f3962ce55b26bca9a0cbac6bc8694c3156c58d2afe1820a95342fe244a93d49318d0cf26cab0549d6534609867681a22dc60952b88c9830c71386d29915e46957f6840babc867aba15d24415d2457f76c538960a95e4678c116729e9892613219e489af026cd2af2548bb2727c98632658cab5f5650cbae616e0d51ac4e966ae85fcb34e43c65fc5fdc721c4d8b88733260cf2e55d58c930c98598cf5756318b0cf58d7f2ac1f25d93904c9d65355d30d59)))))))
(br 101
(br 172
(br 181
(k 8 17 0x33ac185d8af0e5292674a742c0f773d6907bb9ed28d98f767c21a335cf14d4d42bc9c86199a2e65d9ba1e219f3745d8f175c3c45db7a17353486851939085b3e5d9ba4285e0bb6dcb196eba8674cf1f2535790f13363741ca788bb171694cda9ac68618578c37fc176738b285db665783664596e39cc30c139622c519fe1a10f9694cc97628d3b6dc29c618519fe4edcf1e30f717329cdd0dd18678c85b72cfb06cb86f5990b9b320dd73da560c6f46e4ceb3ebc8618db9fe216cf8b28b96947845c8ceb7acdb1ab38276ccb4259437ace8cab3e6657319f66c1bd1716d5730f1675971b73366756516533a814674d1685695fc5d418253b3e2c61d2534124dd2bc58cc16941ba5786e9829c8458728da1ce60870ca716339ccf3c422e57824c8527615628dc32665389996e6689d82bd6710b29d9f2ed8f)
(br 188
(k 8 12 0x729a133c744395651ce758394cd3e419ab28569613a2e58be9f2073a96c783e4855fcb3a9a0ab5740cd745d93ac65c64473839d4b66d8f09f0af21567535f91840ad52c3555d3426786f54b1d95f4eb01ca73a96c78ae9b759c1aa3b872956bfa9a18365c0d52b5bd29ac78d094d30610ab3b361ce37a574cf0cd3ac64ccb98f535737e4790ce97d1f43447295a05c96a738e505aafa2fa2eac68708e56f4ad33d930cb95e39463c66d9760c3847385699d39439d8f5cc63c7457d057b823859b5fd4d05c58365cbf8a6b1e0ad19a6559730c335d13ac5f426c5a99a7cb921a257429c2e4e764c116b88811bd17f4ec5c9caa685a8394a10508925ab7a29a428ae8469a25c99e1ce759e202b5a12c2619a219327cb193b17d2762fab197209f64cff1a129a3e4c339c22c39c772c229a234669f27585c49d3a419aa6831ea5806de878a7619a2b4b9394c1)
(br 202
(br 191
(k 6 9 0x40b326e83a53919b3064ed992cc2e6e49a71a73fc9dac60ba976575e10429f215e2d4428e2385c90f91aa1aa4e8a496acc9921c3175335e10c1aeadb8de9737240eb70d754e42ac7198364d8f)
(k 8 14 0x326322c78355f9392cb8cb8cbae2be86cd0b17d1b76bd8f0cd66d750c8b2e16a334186ab94616a335d763c64d751915f5630428d7ac2fc8d2b325a42d23499d3726357d59c2ba3ac7c8ae8f2fc8668d98b19a54eceb15d0f7695cb06e8eb5745db7ae487585d5c13967ca723360cd3fdcb5a434a2c6695a733673864ce50b53e50b55c0eb69469ccdb261a7336c98f2fc8ae8ae8bb6f466d936642bc99ad2b38d29631a764c64ccb94667c10b64df9332b3b1eb98372b0a2e34a2bc61871c5a5b3574d2b9e19a322d2b561fe2163dc728e2961274e76dc3721b9294797e473cd5ad2352ccb26b383755d15d724d2833569167694133426598384af42dbd1916955d73c2d2aeb3e2ce191352f6ad2352bab6ecb83ad3919a322d28b3b5667c6bc272d7aca2c2bab6e0758ff39db934a5f59363d83))
(br 174
(k 8 15 0x17271ce769d9708599b65d570728eb0b517267b2e58c29acb82656537414d3d5a9635675f40993c66bcdd594ab8595a714d3f652c099665c13757d070dd96ccd399b1cf1c24d44d61717466c7714d2d2f1b22cbae608b644cf81bd665734f418664c30dcf1c28688b64419ee79936756707593a06e9e13244eb5e16a1724eb7a578ce9ca342664784cc9a14f5dd1a11e13429e816ade95e16533cf7674710cf95e52c4ecf1b9e1737d419d73daf78cc30deb9e322dbaca169342e7b3645839da1064bda764e799314d385911991657c4d0b3a86b2ec186f59705a59d322b28b1b2e35ec686354d05cb1ad78cbb7ad386f5972cacd9ce1970b29ee428cbb7ad38b28deb2ecd9fe19731ad98c32ca8b8a69af34e13d665dd18d0cb9663459d1c409d39c5cb1a186146e79931c2c884286e8af0b53c5bd6750d60d7f)
(br 153
(k 8 14 0x69d7165ce72e60b4b56be8186c6ae235ebeb4e0f964c39c674f95f5170c9ae235658ccf81f4dd6cd7d42d6703c5d739c3e4de8394dd6bd670e70b7078bae73ac61863a45f4c159d710c31ce58d7516707c94e2dcc30a598673ae6c7866416accbd2b38374f90c9ace8587c85c59731e10a13d305e959ca513d1677a4b91c2738665671cdb333e1aa0e91cacba165780ce688e763c2ea16eb4b2e0f94e4788cd59e170675752d2cb83721bbae2e43e46ebd2b3b661975cd9f30d83)
(k 7 13 0x33c728619ce356b88d599d0d9b7acbafa19d5d46cd71057ae2c9aae0af6ac6ad8f057b56c68d0b2629a2ca57afab3852d75052dbd73c5d5b7356c78a58bb1c6384bab3e19a694d58594af64c372b0b3e2e22965947c9a239c5db1ef4b062ea3843342ea4d9766e8d39830970c11c22e5390e564c2d27a8e6d985d4b4b664d8c1a767383942d472b7a2e4970e3306398a330c3042d864dd72767a8334609ba598304ff0a330d8f5957f))))))
(br 184
(br 181
(k 8 14 0x17f0c1a9e5fce70c1a9e5bc5bd7f3dc22cb784d88b176ed87896931ab1b2e3b6b3836a65d8d0c161c8518d30e18229a7183e9d2375a5057a9e2c6cbb92548cb8eb8b961c18d22d6732e67845874a1a608a799730eb49e20dd0ba9f2738baa16b3833c13ace2f89b0d9b0e5797614e3dc58d970e1ac6c3adedc8374e78af1b132a7bafe2fa1b15d4dd65c0979ba42b421d71ed214dd65c30d6f61d490535873846343059737459cc38574a973c609d232e1ce59dcf18332e574c69ee0f16cc35e5b95ec390a0d995d60d87099b4a19e78acede8cb9870739e2d98998f130c16ec386cccf59caf2e57314d18728c4584bcc1b0e57835567072ca74cc51986f785bca314d1790f122d6770cff0cb92f2dc30475c6bdc92a475c678c13c4e758d8f)
(br 139
(br 112
(k 7 11 0xb7375a126618f04d9bad59161b132a6e93a08b04593e23c5f6cc4db0e4283063c82947913a40b3261c0d52dc6e48f61db309d0bfb5661c852c24d9762d26c45a4d893a1ba274d50dd13ab08ab94b2ba2cec9866d572cede8e48c698331ea5859cff11ec9b562d221666d932bac390a5782d257b562d2c38b48bc9691c5c50f91655a5b1169354cd)
(k 8 14 0xb90b92bce6857a7a08d2e41729894d2bd6d057b9215eb482e4813344e9ea04d90a5c89d14d0852e4214d12a40295c760c772e42e49b2ec5245c85d58f2da5f4f92d42745a4a509d2e42742a4a50832e54f0369332a40745ca96619827384d815daf3d459cff0c10cd1aa13660912cc85282a4ccace0a959db90af63cff0af0af2a4609ea648459b917f59466cdc9653dc2fe5d89e9a22fa30ee0861d4d6d5973d427426cbb18214d294a939d690a918f33463c5957f30e428b2aea342b0a920bf8c390a4d9760c798726c651871cca90618ce186f68c798726c8684d85292e30635ec396e3999a7c9ba1a10b55d59b17560c1873d55d1d71eeab82d5c71756e41263b8e702a4f514a4291ec38a4afe073b0e66d31049b42634dd55c736cc334ba85958f60c2d42d41b8a490a3882147913a54afe7f83447129a0a94c4b51d713e669862d219a32454b9a1ab334372d5952d097553ce3))
(br 133
(k 8 14 0xaf13a33430e578de1e215e378648b91854f061caf3a4708e74cc0d52bcf104e9767094e1ce33cb50e31ba1626c47384cdb1374710ae99e14e3d429c9b3748515d057aba3e8c68aead23753316a74853c53c9d15ed5869d9131a57469ccba6632e61ac635e35e4682dd8325e57b0ea68748e7304a904b8b70b52e4e903347929ce105b85b8e666821430e428ce539526e9f209997207396ab3b6639814e6ab0e5786e9865981c299ace0e14cd830d99c761c9b187266578684999af61c4cc9d0e93040a31f4e91c657824ce31c266a9e0a3384334e330c9f)
(br 151
(k 8 13 0x16766c65d018789d63567fb061026e4204af029a585db66c5f26c29a408384e71fe4d8429a32bd790409fe2bc2c26e8b09c24db2a5383e4d51d21ee1612c63196e75839d310711161cec79d62927caf21d62bc31ad7ac2156b1b0e2ca33c2dc2dccd3ac58cf9654b50b18b09791b4419d60cf58cf1027d613acbc99559c3065bceb65c65c2a4e31e215e7094e16f3ac2bd872dc0e10f12e54d1af1566095273986179304b485957f18f32e2c2ca9795ccc39360b3b966e814ec3ac25946956768465cca9875a4af06094e134182539361674d45299e61861c61ce716ee38c78718d199ed08b9b56d78b491e1522de2b8ca97925d6758cd1)
(br 178
(k 8 14 0x68afe1a2ab9360f76cc27cd19922dcaf1861522d41c24d9a2326bc855d4b2de1a3694b7b2e152304d130d8f059cc931e5785e4ae99263ceb0eb14e31ecb8b7ace6181ee419755bcc996ec18524524d13747082d23c8c19162bce30c10ba2d2ca9ba1832bce165c60c16aae8cd65c3342bd5d5fcb79ee0d119a2d4830cd5d45782aca906e95241866a92d380fa6e8cd16a2925d4eb1e40c358ccc9522d48b15ecb8668b53dcb706e992192618baa9e1d21ba64b2a09f6ac27d6d19314b5b5bd5e5673fc162758ae97614d684cc86e94d1d21a242ac654863d630da524ba96a1860da374ff304e7)
(br 166
(k 8 12 0xc38c3b6618f61cd09753ac0708e96b5694cc61d5d2bc1d22a47b4cd1c9695ab53c2ced584b8b7134366c383e5a76ac670a714a0b9346b1b2ec79860a765c1524f8cb8788f25cace14ed182bd6719737a538cb986bc95d33c65c575ad15d2f26a83c5ab32e0eb65cb70d59bd6c4bcace619fe2ba5e41d20c130cb92cc29e6093e2fa7c8a78d5afe156c386ad8718758e250f918d30edc86199e46952d381d2548bb61c61cae9d63fc3e46aca953c6f43047c8529525c986c181524d94e0e61eee18d0b56a786085497261b3609b5e43e42cc549725e4c3986024c3c4ab2a5d758d3363ce7)
(k 7 12 0x1525385b8bcace7f8bc8a4860af27f829e5bb06f19622ce0eb1c6528788c134458d970dd03c9ba5286e9a265dd11d72cef1b1e0b096ec38304f159cf1b066182a4dd078b0e14652d8f30c384664a49ba7fb363722145f4468dd332608b0a920469824f8758708f5634344d88c15b4855e44346cd8713a10d58c4ebb2584435750bcada274c12e4e7)))))))
(br 164
(br 181
(br 103
(k 7 12 0xcb99f2de0bc8e68d2b7abeb2ecf830d975bdf301c4a71eebe97976c8b0b5152054baecb96e0b55fcf758c3840c3395a716f0e534aed826c7fb9e34a75da33b62ea5e4d2b96cfb2e538214dd1ca7b94608b1793dc5d47bb3e4d8708f72bcbb)
(br 110
(k 8 11 0xa5152e48bf854866bba1bbae2721465db7a2141a55f5af034ad8b86ce8695b16557f05daea4e4d2b1eb28518cfafa12f07397615e7ba7625e42b5ec387247cb4a59427234af6bee1a2ee8d294ab4813a5d8d19bd30e548ae34a52afabfb421af07f8c36f4b1afe5b8c38d2afe53ade0bb0b11fc579ee1767385da130bb6542ecc921663ca70b11ca05f1fe26ca72a43fc8b95e12f1eed9853b3e5d85e0e72fe61d95057afeb287b97f5a41ce5485491619a52afad284585d4d3b669989d9760f66bd632dd97)
(k 8 13 0x336bc97d2bc23c5f4af6647182fa6dcaf2de19acc9c2394a71332c65bc2de709ca3a4b71a117d5bd87030eb697d2a5d70d99762f261cb1952de9ce070976b683e85a8e51b57d0529ca669f21ca2342a4738b79ca568bc96309b394cd0cd0384a92344ccb085fce12149d1ec1c24e87099a44810a7099a1cbb23425d465c98af2078b0e56b5a3346a4cc9875741362c5fd0fa2f21bc5e49b0f12c4d195abe8da07cb3abc83dd9f2debe8738e95fda5065ca74bc22c538c395e38d170af061c854bc9d09d3a4b7013a978f76f5b31874ece72ed69)))
(br 178
(k 8 13 0x1ce2ecd19171a7056b7a64d175f45d450833c73b665daf2034ace95a57466af2cb8bab1eb18655a70dd0bb19225e5b837575205b31bd3826a43e4c9af2be8548b499a7fb2e34a34470c70ca734e25e73b2a2fa3357963d7305ccd2986c7869d7d14b34ec7b461bd326beabab78374d58f22bc63ce50ba8af2767f98f29c76c34a61b1e4ec3752f0dd0ca9baba84bd952bc25ebe98f394a719b31e2ea1987596313b395d70748f21ba30caf1ca9796ecb81a575cb758c63c978c794e2dce569c2da574a91a52d42d57512f0a116a13254bae729ce18f374baa2e0ca9d65a8d10de8376cce70d13fc3fd173dd7f)
(k 8 13 0xd1b5a1ab2a59b02b5ad6cccdb0eb4865cdd0dd61d5d0cdada0f9374bab565e55717f173061dd766c39251868cc375d8f5b41977259510b0f130c68ccab2e186b7b1e1b72963c5ab66d7555c61c55d751796556304e8dd0e55b43c430cb575c6acb69731875bca363d614d42debe81a76ad736542ded28d7976c7ac232e6ac6f5792de3361a17b5b361c19a6cd970b361d955a52f073ccfb2a6e83757d2f21ba5e5a161c3ac6bccb9ba30ed0ade0beaf222ed0afe5bc5e4b78374a71ad68c1ce53b261ba1ce568da3260e73622b47311ed9976d0b0eb4961065ce75e43acae96961c61cbf866af2ca98f58d3b)))
(br 176
(br 181
(k 8 14 0x1650d08da16973cd50b79ba5cc15d3728bb3e372b7ad2f986dd171690aebb2355af0d5274a69ee518b78b395e19d0e1216dca2ecf976c185ccf90cfad21a1334f9674a6af23420b959d4d634146332e1a2729c042b42e799929cb3b4a1ca33e22e59caf70c29a5394658cd509b15e33ecc976c78cc8cfb0608537486b421bab78684f92d275c5a4684f921414e61adece85bdcd0bb31aa6833e4296f29cb3b420b9684c1b5ec782bcb90bb05b95e42857972c198d5cd87)
(br 178
(k 7 12 0x2723a45357917319353cab87bade3061c230d6f75c5bcff2dc2ec176c19ba2b416f655832f2f0860c4ecbb6dca5868b26cc87c97906e95e6890a0eb2b4b696a0ad3ac6e9826482eaa7b2629e654bcace0ff5d56f68439c19327d991f26883e57507caea60c3710a8b8ab9832de1d637430cf95cd950d5b065bc4e57568c0f96743e5dd3343954d5e58f)
(br 166
(k 7 10 0x1a31675741d966c6a5916ad4f60c5757311f06956766cc7b5663425e648cdad2d08c98f78da33a23c739aa2ba3c5d90e71e216ec983ac8133e5385b8e7574bb60d870b70f239c3c5a73421350c3bde479c37cc6d13b1c36ac66d7309aec87c87289a1a71f2ce8fa030c7963ce52b4d50c3b4e19f29cb3b060c13e58f2ed79)
(br 157
(k 7 13 0x1a11a363c55d7918d2f263c2ae728b19eecaade1a70f75bd950db9ca2dd8f5cc64c3421c234461b62654c69996dd2f0a71b723e32a47c713dc15e294688bb374326529ca169664729c28bb3e199684d786559935ec9b1e0b496e7284e8ae995324f75bd83)
(br 154
(k 7 11 0xaf45c3fcf70a50f93445cdad29c3246e8b995d1a34343046e4793741f7642f2356c3bde2baec864d4f346575ad1b42e42dceb0c9ace35642d872bcbb0f911764c3065ccdd7645cc1ba5d5a161d570dd2f25cda566c434664a509d1a2d08758c396f3062d50d3e43324e82ecf90ecb063065bdb1332648f26eb2a34614ac388b9798344e4ba8684a75b40a56e4c35bd571ab2e61f2b7b4a085842d8760caf6842bd932ed8f)
(k 8 13 0xc38af18630e5e4eb07cb3a3041c25db721c2d68384bb0c31d6e88274e16b5fb3240b92ed1716a1c224c61ca567c2f236ec3ad25786e872ad26183b2c39792d4619d6e28688374c968cbc9fe1d60bb45cc3b8e1e22f2738385872f25db7219230cd183c4af1863ad872f2d585e4d11f2ceb4207596ee396714e22e2c67c8eb72c356ba9730bb60daf0baa2e0d16a44f410a5d8cd6c4609f2665872f2d0b1e1622d2528b918f2145a8b9bb60af1c25d9db334342bc83e46e9aa4f463c71569179684bb60c63cd096961db71a118d5ccbcb4a0bab9a7c8d8b421ab685695bd95))))))
(br 180
(br 181
(br 195
(k 5 8 0xdc9db19a3c46a4ce839da91ad6745f0af35ad7b6e58c5cc6b4b79a16755d)
(k 8 14 0x9dafe7bc276bf9ef1bc35a5957f2de7f815e518bb0af38411ce51c11756d4dd5943c51385d5bd175214b788e3425f4ba9bace86e8678ff6f415e708f12157365c306b78cc86ccbb2bc6c4e55fc374548832de0e572c52bb61836dccc8b79ca2bc8b19d2ba99866ac63660a91a2f795e5db2e5b8ce86681765bbdedbaca65419d76d9733ebe866d9f16565c336db854b72a7af20e7b2eb2b0617617611c2ecb716529db70c1684675335fd1705185c9362c4cf0be8b2afee085d46d0305655fda5176da8704eb9bd2decb868afece9ba1e25bc33c1cbb214a369ca176172648a538c3d45cc1a2d0acabf97d0b98de29a5885947d7942faae8d13d5a917d29abc85684e95e1e2335ed08b1fe19e579465d59d354f702ed836dc10a7f84197976c30d3315d1c626cbb2c6cb8152394730728e6ed8d993b2edb7014a3690a608399632a45db422c678afe32e0e6ed96353ce7))
(br 178
(k 8 15 0x375956446f5796dc6557303acc33ae648ba9935f43da6c4af0bcb62ba99312f1ce15618c758c32ddb76cc6f42a46091606ebb2d293d3ac0867bca728c15eae9950708a72a48b1793ac2ea53946e788bb267f833ad9af2b185787385796e17507dfb1831ee18673bbed98335950cd37abc8146db9932bd5d3fd7365c073b66ba97d64d4f12f14f3dc35ad5a2e0ae3241827fb5a07f9ee394811d2c1829cc11ca3dc1ce3fc9b0f72046d6cdb70bb1794e41a360cff17929e68db36dc1fe8b9a364d750db94e1364bc12e6899e7b8344a78e630cb72bc1522ac7c82a4e753ca7097b2e0c12a4e730c68c66c9d9f26bc2dc73956688bc8713525d42c4f71828bb42bf82760c160cff6dca70dbb0614f116db8836ac6dce52dc1d61a27fb0619560d3b3dd6f)
(br 157
(k 6 11 0x2e622ebf85799b36647c0de2dc8115e1e261b065e41b40e129dad35e5db42c38b98ee8b699160c33657af219d2ec9eb42c38d6860db71ca5b8d69ee19160d875bd5d061cf734563)
(br 166
(br 193
(k 6 11 0x17323e1676ac15acbae647c0e76dc324f17642bcd508133e5db0e538d9861cb72bd330b9af20dd5cc8fb22ae82a4e11921f2574575f113e68c6d1bd356d28d5973354c3)
(k 8 13 0x14f65c0e361dd742c0c9baecb83fde36ad7f1ab61d170186fdb56c3a5e3465d4bc8548718e7396d680d5186f4b56bfbc68b8c997930e8580c36ad7f45c5fd7930e97b422ba1523e5170c396375c0c365d6772d0b08b8b3af261dab4bd7d03e5932fa1f2bcace1ad1f2ba8d08d0bc6ce85d4d508f78c395ad6ad7f1ad61c04db56bfa2e3aa6b4dc9a1356c38d58cb9e533abf83e5b7372c383aa5699d65d735e52f0bc9d52bacb86e4574c965cc315d186f1820454af2978574d1afed69fe191326356be8ce8c9b72bcace32eb18176bc95d65d731a906e9521767c86e9cadc8fd8e36ac17653ae6c3a16d9810abcace14a356cb8d09cebf97317f34653c6d5870dbb0ed88384810b9394116d582f8b361ca95e5d917f30e53c5d45d48116e3241ead499d5f5970f11b92045b8c92fabc85e5c118740ad68c3abad09aa1675f46ad7f6959b))
(k 8 14 0x2fe61c59c7a99d085acedc8be26c15252c27cdd59cbf98730c0a539660ce16b46ac6ae0f66caf02a4688c1294e714f42c6acceb5a136382739c73566759b684334272d09cb356dc94f0cdacea5aea0e11a234a61b62342334b6af20d10b130db1078878b5ad98db8649e2e2830db96858716d5e5670675975e48b867471c3b65d8f16cdb961c0d56a445987061b5261dfb2c445cbcb7230e6eb56b386acd119f5e4334674d69e2c3ac6be853861a1619d2a466af2764334d50dcaf25d86849d06eb5657b4a33e61d636552f)))))
(br 188
(br 166
(br 174
(k 7 12 0x19e42ace33a0b2b2e2ed8322c1aa384a716e16e3fdb722e306b395ede8b996533a39a0ab4d45bb3a508d5394342738648da1ce5d8634773926a9ee11728c5c8738789422ec368789661722845d85c9661b5fd17442c66ce7276306b98cdb3a3b814e8a53b0e5674a10e53541ceeb83d4a97546d0749523c4b32ad87)
(br 181
(k 6 9 0x7281cadc97215e42ace0f16f46e4e529c66c7c9ee2e61e232eb9bea072972dc867d975cd0b0f70f72e4d1b36c683c58f19b0bb63db90e70f16f40c36dccfb2e59cb95cd75)
(k 8 14 0x30e4bc7c8c38c38c3bde479c3064cc139e0d1b4384276c383e5877bc8f1a730ee18c39c117f13561db7078b0e60d8f39ca117f0f10770b970c738f2728f93540e11e4608738772a419a539f2c389a8e4b821827cafe5d8be98f0e61d23c4810c14d439ce506dde92a438535033461b3aec9ca1520b9764e57f45d06e48f2a4858e70a91720e7215b50a96743349a8e5072b3a356329520fbb21521ca2a5bd14b27c2a4851b42bc394790853c4d50979161ce42ca72ec770ff06d1aa7a8e19b71b3336a58a78f51fe22e57b26dc86cd4b326c787645095237a72b3a558548c10d89ca3dc4d464982db83ac728cd6c466cc7982ba9f2b38bf85cdbd0549c21ce7590a68c0e9205c10c79827c8e55d5b70d08c959c4bcc19a1183325971bd02047fb82fbb560758cd3e4bb6c58f52c1ca2e8729560c9304f964d65)))
(br 124
(k 7 10 0xeb2ae58c1064ccb502e8e92aee6952026c992d44d0ca1d23e8dabe8664a11721aa16b2cad8b6e5d4b50729320bad88708b588d394d0b3a548326728da09936e5c8eb234c15b412e7b8b285949b5ace512f27675833963384cd)
(br 117
(k 7 13 0x32a2cefa9ce32a2cec7ba20cbaaeca865d6319555ce707719365461d5d1a10b794255d9558dd14ec18734ebe8675a76556302ed8f08b60c770cd655674bc5b43fc6495a2fa3fc64aba31e31ee58bf842ace2fe0cd765973fc17d5cd6732e10abf9ce296c7b6634a73c1926f59752cdbb060e0b4a4bc335cf65cbfa763b81cace95a3ba674cd65565)
(k 8 15 0x2ca2ac789aa27658c7f82ed6d2e417254956654e7072a6a1d23942e45d0e7b0e55873ac69d8748e55959312f0f514b30c5b4b90a909d12c13b2645f3fc5b4b91dce70e91ca1ce2e82c65c85c9ca9a93b0e5594ab64cc115715773465434eb19675f52f07295a5743fcc78c790605fdb34e59731e36b9a2fa3fc2ad8f17d4e4205a51b3306ae95e272baaca19f15e5d8dcac60749026e5a55956b0384d294b2b415eb39575751707195e2cc8b09b15e15e7094e15e0af38478a960f134563146558163384a92b59568457416738d0b16713658ce74d426c1d2408c92bc7f829c9b17459cbf9560688e5674ad6556564ccf0c6ace0738af16d7a4ea9520bb3846f45c9ceccace0e72a434e73b32b1a5e07f9820deb2a569d53842c4429c65486e5b737a2fe63da3395651732ca2c6f48b1b322ca5cc5bdb93956b04f8b93042da649c61761b41161dcca95256856856afa6749d3841727382e4a166ce54d531))))
(br 156
(k 8 16 0x32a0c3b425ccb7916116c8b0619565c1bad0ade9d8d0832acbae667ad618718766d6704e8678811f27a82edb5061bde67dc163d675ad75030d8f2e6ab8d89870f16a453cd8b22b385c8b51c21af2a4275913755d029e608b905a9f2619ce38c06793ee884fb36d78669f26e84e9c2b38709d52aeaea2e1d63746446556f55d3b060a16694b393b0dd2ceb9ad6be85485495631e23c31ebeb321ba459f218f55c054b367f8c3684384af59c0b23e430c374ff7dd675d463c65c3758f6c583054b5e1ba59861b1e6957f45c0cd3e4e118307c936bf9ba07a98f2dceb2d431e354708dd3e455986d183848d0d54f4384ad0eb335951831832e6cc8264589ba3542cccd3dc19965d832e63063267fafe57aba31a1bd634f51a92fa635a50d29160a7374a30c687b9ea45b9e2fa635db65c3d41863a46e982d2afe1eeb7870c519fe30d8f5ad65)
(br 178
(k 7 12 0xc10cd18208d304e71c616b1a453481394a96a42a45d50d054afe5f5a10b5156c8843479182dc82042dca93ac434549c6d49923c216a3082657f19a0dd19af08f21162d6b1952d08306bab6e5bc29ec9bf21ce394a96a40853745bc309ca508c904c8830dd22dab16b58c729521ca16b20ca93345b46696ad89f20fa0c107d2a5b13226e85493d2d431adb96f5ace9)
(k 8 14 0x3a5ab27c996a46a44cd7318f61d630b9b52172dcad62e645c0a96a5ab53c0e52a5a91d232610b2e4f118f2bdb961c63c63d7f1335cd6364436e5bd952c60f910d6a56706559963c1e26198d0dd6859b55c68d634d41f28b94f0d8bb21826c5a961c4cc39cc358d4d18f33a0d4b1ab3ae6b5aea0325876e5671872cec78b39a3078b7266587064b4606c4bb6e58759d83050ace22eabb369a8d88c7b2222e5c80776acb961db90c1b627ca9a3720f10dab3e2bcbb6e5670dcb0eb1ad6b6842db9099a96b686354f0f961c0771f2238264e76bc30c539bac383e4b50dd2a5954bc6acec9a50738ee2e54f1db2deca81825d8f16e4d4b0e9a81ce5a87b87396a30497030599374a9694372d98af2ec66a2eb381ced49523567c8a79a707396a85861da563d350a51ee2dc1ce549a330c1b9684c69e25bc6e4cc96a30d874bd630ceb4219f3b6b397619217229c8b1a92a4f119d2e66696f5ad7d)))))))))
(br 103
(br 91
(br 117
(k 6 10 0x17f2b42b24bc81284b503c9522e42a4a13b4ae822ced2ba4d8c78c7b862bab78b2aae0f60a492a4589b0cc1a35958325e31b2e3b84fc6092a2a460c8b0c18f214d65caba7e518c18531dc17560ca3284a7)
(br 93
(k 7 10 0x3d48b1821ea47c5306886a92a7a8930305c70b51ee9796b18c6b1571dc8713915716b1acf715716b1ac6bcf53742d655d17048906689c22d618365cababa7495e058a2e4bc631170ed194930930ed4bc85ae61b3126b28319621d285aae18b15ebf8304594709eebf87b897bce3d43dc684c5b32b2b2eed93f5ac9b)
(br 81
(k 8 14 0x7683dcd110629ce105a876af2324e12848f816a4a8429a23585a8609a216f60cb5916418b33d429c2ccb982d49f88b65cf50b59aa5345ad65284830dd1261972de4e565284204f55d404894ebfb561975ad6f524ff07abae63c3347a8708a515c294b78cd0cd1ed750cd16242c7f83e8cd1ed491ac1824a8609a212a16a6890a0dd1844288128416a4a88b31e8f9061a722ee5966b185387a96614eba81da7f9661fe53a921663448321c30419ac7a3e18b29225ce528422c564d11c23348526c16a4e42ba308cd68c3a43c8910c21169c8cd14406f354950793448520c28470d5d0853447b91711f2feab8d60dd1d23c8910c21829c8cd08b0d13748526caf)
(k 7 13 0x1ca15d25c530e50b91ac3a48713623e3d45322c1ba3a416a4b9cab187289b0e515d3a4af22c8320b2d604294eb287ab16b78538608e515e0af3fd9726c32e57b062ca62d6f64c14922ebf91f11f12f5fc25c2a433072b5a4983622e3db8e3581170cdf309311619dd765c7707732e16a304670e522c65caf20c3344b89795e4dac655816345cae9ba0910fe19d633b4cd15d0a71da669ca1da62c3fcc98b791626a0e97956558d492a4b3))))
(br 96
(br 97
(k 8 13 0x1063b4b9837852a96508518e547c3d4970f11ca0a59da29a75b1e1f2b981e4a3296498af29d9717521a05f14ea595e0a716365c29d8f2bcf106d0be9066a9ea8b8b98d896b2f2116b98eb055af27694208b1e42b4bb2d6116339170d10b5aea3c4871acf50538d13c452ce51d657ace2fa15eac8bc9352b254ceb05d8da5e4ed0eb2e411f25c831ca6a8728d11792a4f155c05d234a91a229c1422ec2454b5642ecf90a70a775ca91940a11ac25ca752c1422f88358cab05648d3226882e825c8d62c11f76cbb20c9504398b0528ba788be29ca92e4e7)
(br 85
(k 8 12 0xb51a2cb83344daca29611678a3e2961fe26c26ced5959729c2f20a92149b1a2cb8cb9ca1363945e43e55903e5592e2cbac650b1e16368cc98548c7b46a585089119a0a958c9b3b56508519a1b42caac8595972fe2c63f8a5936bc9da0bc94231871354f545c3941febc96b0ba9ca21a78a2e1a23947495ec781b4ba8e51d27f8af5943c43386b0d51753b4773d56709f1e22ec14a0dc539da45d9302e47f59c53a962962163d442ca564d8b0508d13d4284568419a25283b8d10772a4b958c2e45a8d12bce7)
(k 8 15 0x2bc432c61e25a839d6b072af2d594e0ab8da2185e46d152b182bcf1394539362f23a4728a985cc8714eb583d5675e43d5173c48b1570f929c2842ae10c6b1065c85c91615355c9b15902a565214508e70acb16fe8ba1654e4395591dc59473ac2539da01ec419751dcb927c25e4a89f2d42843b8c1ac207faca3b8f965c0e23d88339ca702a63b8f218d6709c9831dd9722d793ac2ce788e905c90eb581830ecf10e710d3c4832bc63c1b4f50a9afeab9368b8234528a92e41671dceb1db2d65643d5790a939c15273aae2f94221a2a4ad0b2a2e2ca2ca8b83b9b554d5726ced02349b15e7884389b3b4d12ec3441da4fcb59423423c49329c1fe0f67583b4ff24c12a788eb1225794ecb8b78f10af344f70f908b0f129d790cd90e2a6539da0788ed5659b2a668aae0f126c498668ff0bc9da2ae789365087887886a8ed58c8302eb463b49b3d431e334e5086b2e0bed79613c4af45ca3)))
(br 106
(br 181
(k 8 13 0x1e20871dcbb04a9762e49c95e0af08ecb8b49ee13922c4e4bb59de305da2e59c7b83c8cbad21c359d592bd9d01a4af65c2c61dc28cb195ecb97f45c2bc2b4578d615a1595fcd990e62c579767b85742bd3922c35e2ead990e30c70caf2ed675940e534a509461a52de51b2e14615ee18a6b3e58d1709c8619e2458cf976b3b1e02bd7f79cbb34e1e230c2f26348718616570ccf95e5dace0772ec116519ee051175214a329d975cc1c62adc30ae956b180af20c91126408952ece7)
(br 188
(br 172
(k 7 9 0xcd3e4728b29575741572bc45b4a1ee38b920ab95e18d65df964c5d42ce57975784fca9a3084a8d111f10ae08708e71ee388ae8bf967534d0bc22ae31e5cccdb2efc8f214d0b539430c359bd574a10950c3284790a13a4f1)
(k 8 17 0x58d972ae5785a8ab95e4b8418a722c0a6b2e14d65dc932a579061dc2545f2ec2ec458788b29ce579661f220c19aca8ab2bcba86ad971670539753526754b326cbb06a68348811f297822cbb0ba88b2ec870b397661aa60af59c2ec2ec22ddb21c61aa6e292616d2ba3c82e56d5c43063ca9a0b68f2b88b695d0a13356529a40845830c795941863ca9a49b421675b40e128cb9a96326ce96d0af1ca1e4cd5940f121cc58ab986de99354c32e458cb98616552c788de0f12cc5d902a6b1e0f708b59d530a1197334748598f2a6869d7f066aea37a57ace15d1bc19a2896268d97594ff0e10a690b2bc1391b4af3841b4711e41c4f108f98b30c579ca0e764c9c8f92d43925a4e52723a428c1bdc10a698b63d6d1c12da858728e23c95a15742c15470822c4d2d466b160e12ec2b4af19ad097211619a9780da708712ad6508b53429c458318552ec22cb319528c81153077156b2878a9a378ff2c57d))
(br 174
(k 8 12 0x1a9116cc8f754c15ed48beb32685652c217d34260d4d2a636660cb98b9a7e1932bd7f2deb2ad216a3342541ce5790a3343dcb986a4af39c7907b9ea5cc895a432e55caf3a42ec2ec8516a3845a48d2e571197061b2ec1829d972aeb98254bb07d2d412a5d8b51b45f465c1eecbb22b981eecb916c1906e68c194b23e0d6c69e20b3916c1b4214e23e29d971ee0bb2e4e70ccb2e5fcbeaaec582ec52cab70c52cb3842afed4805990ab9b2ee59fe17355d0b065ca35fc2ae51bf60a11e41464a845942428458c3146489ba6345fcd499d52d9b19d19d5348587116722d832bd59)
(k 8 13 0x1650b95c41ce408ff5a40af65ca71ee15e38c5d878986ab8578b315673ab215e22c5985797615e5342bc1e4b95c40cd2e57129a17658c57aca40b421f20812bd3929a19a1761bcf90b519a1c257972b8b1e2ca0b3595390b31462bc1935d57f595693fc1e2378dd0378551c25cae20c78b32bd670e70812bd654e419a12a789ea17673867c6f0d5ace0f520d9752c244dd2bd695f51714d05d5a90dd14f149223a5650b519a0c32ec284b53e416d2d4e12e474ae20e95945c5575841972fe8b9ea0c365c1562ed7f45d655a5a30b303858f5953909e8cd5c455d7d2e42fa739655a411a214b09720dd0bb2b4af5a46942ce55caf64c2bcbb564d10708e74e42e49c90a3943e47299a5389c8106489c25d8708f93342d26696f394c3063d3d5c4334f90b309e942b88e5073b263c89e9720cd674f9564057966739023e5392d595))))
(br 81
(br 171
(br 169
(k 7 9 0x5e479176334528458f7078aba14a68b8e159574688c7af2c590e1ea6bc2857f0a538c1e43dcbb17c7bca73ac47c45c539121d619599068b163ad750cd1627284e4575af2c48b26c47c2727ab320e27286bd6f5d41ca292d88e21ca56872aea3285d5af3c4c3)
(k 8 12 0xa76fc2c47cb9624c1da508be99917d3e4651393c4c317913e3e412e4e5cb0bcbeac58ba8ca3c4c35641af8042e8c614e2147a86624c1d365da70bb1743b46530d650578c6ac2b8878ae60e530c2d48709b186539da1c317d7bc5f58b2bc6bcb5186ae832eb9b4a1362bcc96541ee4d8c309b1863684d8c36843357517f2fa5d58b17d1955643445399257acacd8b88f10e10579c65a82a4e50ca15e7194eca8192cdae232662c3a5975f55d07887929c13ee58deb1ecb81e4a70beb9663d9759429c2c642b2eb8af2858578831362fa66cc98c98cdafa38666d756bc5f01e2c79862bc790af344a719b38e39670c24ce358c1ca788564e515cc35fd17))
(br 123
(k 8 12 0x1832d6cf97f13912f3c44f8b196b215971592d609f162e484f8b16bd5d05a92a2de458570b5204e10b53ac2cc0d1214b3324564b51692c4f13d41425a8578b79395ac15eb48675592149caba6e82de4586492a7f82d56f09b2ec813840692bd5d39565058b2e32e22d6b16b1662ec1bcc90f109b1bc5ac8b2c55d1530ad384728649e25a8ba84bcf12bc0bf8d6b89925e466c3c57f5648534573072cd116a9785f42ece15fd1716f16f2e6bfaa60af5fc1166e8be1620ad65d731632bc9b5ad49)
(br 139
(k 8 13 0x67d6b53442c7c870986ac85c4bfb42078a9ab8b2eb186682a4ff0a926ced05aac6708159335753942c6c789c8da16a2ec8317f2c6d09c204daeaac865d635e4ed28439461856ac61da2c670b421da3957524d6516d11619aba8bf82cccd2bacbac619a5fc3345f1fe0ad29466ac6718296c791632e5fd6338431e4d88b02b5af26d750cbb72b19daa48b18ba9da2ec2c62b8cc96320c3b5750c30cbb1e5fd63524b508b0ceb1e17c63dc71695fc2d4de9a30b896a2e25890acbac61a26f42daa49592d5753c4f505ac5f16b29d9f0aeb3a0bea9216aceb3eb58b5ac6cb8b5842dc717c5ac5c56365c60c70d6b29d8f02f8b594ecf84d85f16b29d8f0cf8ff60cb596365ce119705f597594595592f23485ad9f16316335e28b2e0cd65d6515963c89394af)
(k 8 16 0x1427596a3441ea688729864d83d4d10729423d4b520c1da5a85a9120f15e43ad9506490216a458684a48ba654a93b5ab054c6f29a508933941c21c29c94218649b321ca1a4429a20cc8e52858f0c7b3e49ad61fe3ac15cd098b292bf849ad69f94e09b1bc0aa142728f120c5641523eaca7196a0e5b1e1eacd93668823e72936618d498f11619aba8759734fc2deb2830c7facad586185ad752722884585e4b8b623894d0dd5d4ed2deb981da2f8ff1833ac61aca2725e476ab20b13fc6196f5ad8f28426c2d65bd8f09b1d6b99ab22c5bca483fd656ac524b2b1e09b3c475ae6ba83ad7f03d94d3fd734fc8505f16513f2b4ff0c69ca0712a47930c930513464fc66cc19a20d2324cfad633637abc8bcad208560ccd8859350cd90aa6b3a336a4aba0e13fcc78384575bd62d491cb67d6b724166668d185ad492155d272ca8292ae8f114d67d6b244af29d97))))
(br 86
(br 90
(k 8 15 0x4a8f2bc939044b320f2bc9392bc2ec66cbe9c6a4830c718ab5242a579044a6a292978524a95aced0a49662f24a9ea1122a47a842dc85249c9662c6558d11391fe1222e4ab176768e50e71ca1495f4caa5e2722a42bc635942ed533ac810fcaf22c24885f457193296c7b322e65f414b5945957d63d990b5b1eb08921630da2c6c5af20bb13f38d8f0c31762ba925489a97d0b599b62c57af22d615cc7ac25c8288548da4c44d466414aca5acaf4e4e10599da12e13f25c851267184fc6312e2bceb32463c59dc3018d8f595970bb0b31351752142bc136ac5d94b45c6949c8a49750af2ea1ac2234a4e5f56545d4869491ca768b187b976b5b5e0e55946741caa5afaa487590d332394b1b16085b2e55cb0af21a2844344738a2ca95e19d2fe65d790bfb2a8baeac982eb088635997d5950bb3b42ed6b4fc0921e448b2625c384bb19917545c2ea729da5e54b6f559)
(br 83
(k 7 10 0x5bc1c4a6a9607726c9709f9c2042a2e3684289327ce30449261dce5334049a96729860ff38c9703489338c618ce5483948307395221a3fc13063ce162c7f8728aea598614d52c30e1b0535bd0a2318a59261d83946342ce32bc2bc0a963ce50b28ee66b2a0af0c363c5958365c152729cebc80f24193e2a6292219021ca4fca93b4eb)
(br 104
(k 6 11 0x428a59ce2de2de2b2a59221564b9ca1570ec52c64ca5afe55cb38d60ac922359861ce38c2b273b2615924471a965995e06b2bc5a4098b4a9609b39c5a46906b2bd6330c192b49492cca9021caf0874fce10853b4bb)
(k 8 16 0x1ca1ceb18091204549ce15eb39d25d82ecb90a90a91672bc2d216565d990a532ea499a2a4812cc2d60ca3c9362bcbb3742245884f9ab0ff64d7509718d64c2ccff19917c790931562cd6303fdab1e425c59ac6549c615e1632a4e305adb50e1ad63b87aace57976708152b1936163284326ba92671839d9304dacaa595672a2e09c9023c841826c26c377dcd1aea4fc9f16f122728bf9672ae2442041dc5e4815d47908514921d3f2ec1636843958b5e43941ceb2ac64fd492a4ed03f96b0e139ca902949f0e31d63699a2ec292769523c837438cb31990a5b2eba8a527c8699a0e76ac5ac73ac6548ce15911719d4b1172ae668c582b957524a93941f763c296fbafe29629628b2e73852cb1b2e8b8728728a58668709229cc4a358245391b12f2a5b7a1d62f2a593eb3827c728e14d4b284a8e5565572bcc3))))
(br 116
(k 8 13 0x2c5cd6f4b485a4b11b57d05958365c5cced82bd9b52d675340a958c5d4ed8bfa7e5d9ce0595a527257976b385cc7f87195e1522bc770bb21d6722d6b0648b58eb4fcbb05d8eb4fcb19621761fc204a92e417652d651c7071b7e5ad7f14b65ce705dad6b38acaae578758758738b58fa4d9760bb0b12542ec7d2a59917f14b0a5b064bb2e1592d67385dacab3885aae578598a91672ae589ca37820c5791f16f2b2a4b2e2f2564b58192ac8cdaf257acab38d38b9b66216cd832472b5ea9aae45aba2ae21c55cd591614a9f85c81e49f295750c5949087116d593f2ec524b32a4ed)
(k 8 16 0xbfac6594594ca94e2ca5a8b2ad60af45cb59a916329a26a2d46896b3d45ad730b18789ea8b8b1ad6dc868b525c8559b932e27e5a96b1a25945ad733243245cd6b3e57105ab162d6b981dad4aca2ceb999232a5ac5ad732e5610cd02cda10b924c2a4708f1294e72ca8b81665794a2ca649a20bb39d6b5a4152788b38b38b3b3ab58d1057acecb9ea19a3ac5ac334c9384344549dab28b39971970b59ee5d9c217676ae61523442a45385c96ac683459d5b4a68549da73af21ab62c0af5ad8b67c356baafe05d9ab62c8b27ed386bc2f9762cc09b5ac758e12ed7f0599baca9ee32a3423b5650769162ed6b65d49)))))))
(br 117
(br 97
(br 90
(k 7 11 0x1c233421c2dc438d62cc4ec22cb714908b5c422c5d1c48f0b393e25ce30b70f208f1ac67334f50990ae1ac11e569c273827c6712e12e1e43399a10e10ec784f8e710eac84796e7094216614b14b0bec195a2b8ab8e735630e39c15d6760c6b04f9321fe55cad38caf)
(br 220
(k 8 15 0x116292548f2768508af3c4ad0ad13215a2de4c8438b70438b77bc2dd975bc4b916292654718732cc2de29a5d95a264951e41cec196f0b4976869826e831eb385d8f91696bd8721c08f32e518991e49703049f55c15aa483048f4ec63d670ad55c8712e3482ec8f197176549421522ccaf3242bc0a363c9f0a115e4a850850a72458f21321352bcad2a4e102dc2e49925c3e42b5950835a42b5492a4e701fca939c2f24c8a325c690d19327242d2ca8cbb925494b2bce5)
(br 51
(k 8 13 0x11e3c43fb5660c25c38579292cb847847b5611e3f8dd0c3aa615ac79c67a85b82dce11ba358294dd1c25382e4459322b4e3284197374b304b9ba2727093e2ba7295e01cc9d1acb31c208f32ea595d394e70524cd0fed5983097292cb82924f8f9334f50b704f99a358564dd1c25385644595a7194216638c708e52bc12e729cef6839ca111e11e2dcb30ae30e15e23cecaae15d72cb99ce05091e6b4cd6ac2ba73b0635861c61dad09765c990f529255c8f38c5242a6b98cb8a563c5253b2842ba728b32bca781c17223c7f0374a10e52bd671d955c394e71ac4e4cb863d9726461ccb91e7181cc9f0f9284394af29dd3)
(k 8 13 0xc103c9461ce22cad0e7304f50b09625a45c85c85c8a11e46696e19a394a30395955641fe2c4790e7395492b40cd5d4b73042645682b45760c25c43ade08715e709761761e47283d417ade2eccd23c2dc2dc728dd06696e17ade598ae860ad2524574b79ca05d96e1767393a16e3c9c209d21ccd1ac1692b24395a15921c2e497264e381c4d015aab8ae4f8568a121c2c67a8a10285973749925c2ec3f9ce0dd13b11d570a121c21ce71ac176438284970a121c9938c584588dd0e52b46086e8a30e70f2568c11a41e44c8c1284a70a9aae1ce1592b4876bca78738990e70cd21cad59c1ca4b8c109d04b93e6e9320ae39c22c872b45f05718715959c8705c92e15959c87264e3038c5bc5754d570cd25c0f26690e39c8f13425c0f24389713b0c79522547914a538d20ae30e59c8712e7a83f86b09d0a52b24c8c129ce70cdd3))))
(br 100
(br 91
(k 8 13 0x5645fcc78b19a71ec17f575490a60af5fc6334e16ac7bc61eed9aca1b31b326579047ae22bcb09652d42caa49da9782b445af257461c17665c772c2bca5e0b52ec7443991e197524b32c4292768b78e95742922b48f2d5654ec2d4a7831bb26b4574bb12f16f31ee387695d6bc574284a912a3e57f6dc4fc35e9f9ea285a70b09c735e2394f1612c497b0e0fa2bc608a90cd2041795946e5593d4b50a90f52d47323c0bb5d56f0b2aba2ed9712f1f20a168c2ea5690a5842846f595b7057a9a744d68b0a5e29e7cb0e3b81822a5b93b4ae85852f081594992cd83)
(k 8 14 0x14916160c306c396a13a0eef785991e2cecb85947b0a160cbb027c4089b23ccbb660f22d2cbb0645859d65066aca428f508f32e5796abc80775e49f59c176b390e768a48cb8baaceb283064bb2e518588b3979284a482eab39da2ea214b52bab296616727c59c8b0a5897664595712d456428d65574af3fc21c5288f183066aeab3823cf50775258705e58764c10a5a8a97655727c12e3784e86f0f510a4c8748851ea5a90e1572ce768c38a4b5e3d41e47b90a5a85347b84d8b67a82245f136428a12649f2ec0b55fcb783bace7f82645bd4961c1762049916a7b8ae92e4f84282843baf24c85bd872ca2f25243dccd2142f2176b8b0e7a96a1ee61d5d21cb354c274748ed0d493e21c1424092e4c8428a48993d4b505a8de1324f8ae831ea9976bc96921c2ec2c6bcb2e4b9660cb93e59432ed28f122d790a31573a55d0ab8d63dcb52bd3b))
(k 8 13 0x5492f2764395a28c2a44d96e18754c0872753b28c30e9d85fd0d60c4d96eae82853b13b08139cad07b0398f21ce40a760e720451b065b94e34213b0b31a12a5653fc594be8ca9c839daf1754d4275715641535a4a7132c3829ce70a754d4f3045cc2924fab214616a598b98bfbf669c1dccab6617527d8329d650588a529c0a5066e9852936538ba8ad1465a90e0c38ee7685196a019aea2a44d9822ae14aa495a5393ea985a821ced1872d4b305286606d04ed382d56f0b55fcff1ec294e98b521c31e294ad27ca74ec16161d490a493e59c276c390ebc859c7b93e14929418f276c38861723a93e5982923b89727c1362b477149214872ecb54bc3047a87aa5e1722cc5489d94e0f553416a29d835942d2408b54edb718f1ea4bd8b10410ab282d4a783b94eb2b062ca97aea06729cac8584b54bc1ba408ed18729c29cb54ed492dccd)))
(br 113
(br 106
(br 171
(k 4 6 0x30cbb06555930caf024caf5c41a2ac9ce9f931)
(br 178
(k 7 12 0xaf19a2d55d1caac8a6af206eabaac9791b911764c9f8dd7e4790e90af2fe5d41a55acbb3755924419a2bcb5342112176ac82d6ac95e3c9ba1616545856b4fd9906d0ba8ae95ec98f69b9684b30b5976384dd4e45fcb78a785d5ed2d6bfa2e1592d65d9ce14e1dc29caf04fa2e33a2b4a73345ac1542fb1630c564b595e5db2e15e1a216219bda1792edb90af16f2ed6b3dd69)
(k 8 12 0x30e65569068966bc84ca9a2625e465c3cad2b587b83067f8c193e4bb2e15d1ba7f8ccad6b3ab22f25ac306ac8b594ecb89f9712d658c2f230891535870d29930cc966375952f29786ead6b38cc8e514d5e45ac5ac5e49765c3756756412e3c88519a3861729893f2d5712858f0448552e42e49f0ab0ee0aebd2449392cc1621620cba6134634cf91a4f99a05912a574b894d45c17c618ac82a99243aa607723c17530ea69311dc4c4a6b1e43ad65d82e54d2e22f2216aeab210e2ec5c86e92ab595e7a85c80e62fa7e25c4f82155907327eb59a226634419b4cc796e44cce92ccaf0c6aa61325d55906895d564af0b8ada5c84bcb5b3208d2e5714c408d2e57115d13e09f1ec4b9a2aca7e5a854c59895072ac821c6d05ab325742bc630b5234b306d06d0aaba854c5f63c9f1bc3742cc5916b2a636859aba2545d2ece7)))
(br 104
(br 81
(k 6 9 0xb48cd15355c54c42864ad24fc2ac4384f96927e3484fced214cd09708f0389524290e52a9205ad8721c2c4a74bcaf)
(k 8 14 0x6696219a558bb0ff2cc2c26699327e348599ce1613fc5a4a51664fcaf07b0b52cc19a2ed692f2b285a8bb0ff10e59869419a58b162585890e1667f94ea481bca49c22c42f2b393e2d2524a52bc850ff1922d2ac9790b90f22445644b9e22d4549ce0bf872aeaac9ba4fd5705299d2d62d61bd655a413e59af20a539c0f27393e0391e4528b396661ab25785f58b0b7b16538b5b2e0de332acafe17d76c122be8de2feacb7a3162c2538beb2a152468ac8578d6bf8b368476c54d5916613e15ee9878b3e52b2614a17f7d4648763c413e45d7d16f0af5fd6518754c2ec5287b5ac6f5a459415e53ad69fa92568524ac95e0852bc6712f0f75259f09795e19c4bca4b3e15e1562bdd333e52b260b595ecc80b59ce30c6b10a3064f8f213e13e4292257ab21521955ac2157f2bc0856542157f2bc0eca96842bd93524dd1650e72ca2fe61d495ac033b065acaf39d594fc99))
(br 97
(br 76
(k 7 12 0x172ac9e213909c8f22441163c8e62fe61cabc1635861c7904692ecb93e579ba1ba2c616a2bc7aace16d63d574d40788a95f4f516f0f122c2bcbb63d670e70549cec7ac697821c8b07a8fa29ca95ac4e42c4bb16a16254aca988324f11ca06723c438ac95e1ea8b857b0e1763c4e7057b0e39e0b1ac2bc9f0e72e54d)
(k 8 14 0x2c622eb28a48595496745d16d2fa61c3357919238861d490b55e464aea988668c953409529c3349352432e5395e39d690b299a0cd5953105acb29263d45799ab4a7232e0578f2f79ad30e43878a2e1e27381791bc58ace0a95f5634bc2a422c728de1ca58ad60b51ca37872962b285a86ac5c9953846495215e72a6a9883941fcba8a5524cd05accd5241ca66ab22ca5ad392bc1491e455c4395e458a483cab24a9766e8cb82ed170bb29c23c2d6c390e29c935242b2b38c390e7a82d6c3897b2e539672bc2cc52c7895e12a5d8a939d690548a15942a4f51871792b2b395e05c93a5d8bc9692a4e7534ad))
(br 102
(br 81
(k 7 13 0xb4ad642c5a5531650b2afe60d9d0528d627d750bf98f04bb1e6443158c13e2cd49274850b49ea0e51b41cab5aeab284e8bf8a75a5492c4564d094d2621391b4baacac6a2e29a1fc29a5888523c4f82c48b90b12c1dc316978b59fea48f615e23c3fd3f24ca705aaca13e63d0b25d9716b0bc95ec7815e4f8ee2a617d54c8f1765ac873d410a29c29d614bc2ac8bad654d4961c2e29f898a2e54d57)
(k 8 13 0x2e21665c829d655a431eb8af21690da5382d4a11120d20d23f8e129c9f0ed27e1653b4892cd490a910a2d622e2d57114d5e4f50b5832ace86529d692c4a5868587585490b11da17959cb50634ff3162bd9729c2c4c6a2eb28a988b8a4aa622ed09662d69880588ca53aa6a48f51172de14e45d97595694e48f15715e08529c5950d1b415e528a4956728588b48b2a1a2ca565492149982a64b9925a9660d224c24caf04994e52cc92a42d45a40f224d7970445d991b44bc564b4b826942d2979531fc564b49c28681691a44994e2d52f053b26a9a921ba52ca927cad))
(br 100
(k 8 16 0x8715a10e519520b55c42cd7914d13e0772d4b323c2a4ba8d09310f1152a6af21762ba5aab24c8548a996a16a5584c4b51524f95a1691e45a59908f58c5c57516b0a9ad22baac898af23c8b88a6af2428b53dc1632148f13e16f3fc9783fd5d2de4f9ee14f42c9765c1530e64f8ee16345c6bc9315327cf705e56954c4c56b21d8728cf50b4a5e5ac2da5a8a916d2145ac3b4d88e22da5746e90a13f2d2b68ed1baba94613f5b4368ed1ba4c854cb313e78c2a6b689f07128c5d156569ea038ade518850b594e4e8be89f2a4ff02b48b29c5a422eb490a5d8b508709f93232a5694e549c20be856b16cf98f1a12d62d57f45c5ac4b85d56b2c68bb2e25e04e8ee97ad654d872954905ad6f2ba5183fc709464285ac8710a5d87f84fcff12ecb89888b3324fd672a412e3065d4771713d415a7b8a73853f0589529896ab28294a70b8a7e14a5493e2fa2e2dc8b51ba2e298a2e0cc9872959354d57)
(k 6 10 0x14ab48528ed14ea4899895043ad654863c5390ea980af21ca929d2f0368a71cc1b4458588ed0b14c4528f21522d27093a43a2e568b5829c8754ca3))))))
(br 115
(br 97
(br 112
(k 7 11 0x1352722da4344e8b684dafa2e824c6b3741265a8a915e9885d8a91261caaca9a4c85d85a8bb09a8ae4342bc5f0da54a621592725785f45716b4342e5312a44344349d2ed690af1762f212610d1ec2f8deb4952a695a29a3749c847d6929a3e4a904e9f20a71eca92ecb7)
(k 8 13 0x53962b48b487f2e4316d58c593d58cdb829adc8672cca90b32662b22c54d574b70b6af25840fe5c8528b95841e2244b95654d2642645347f07111e2644696629c29cdb96325c6e43384cc5d29c12a2e972548b088f1332ac1dadc94e2d22a4b952cc1179063c8d535592d215e29c2e47f04c2b2378b4962998498af58c5a45a4a6a6605adc91a5311c90576e56958ca90bc8d3ab2a68bc8af1732fe53c675a54b2b413a3c8b10aca764c84d826c53c9d19cad52c21a4caba0b30598cea595a1ca0ec1ca82c731ac29cd59634ec992bc3e426cb10a509b274594951e4274274564d39651e4952b4bb14b27204a976ac9391944e419cb312a4e9826e8b284ba925640b12b25b92eb4825c56ad278856867039a92091265593742dc2b2a595ab495e15a1a12b5692a42c6558ac96358415a1acd382b4a5645596bc5856908d25c6bc47d692a429e2d2b285a5650cded03f91e2ca53c6b19d4b304d1))
(br 104
(br 85
(k 7 12 0x4fc5645696627e14e5992e2b214e4b82fe5bab2524a514909b1662dd594fc2cc2dc7f0b1b5e172c892eb49ca0ad204ac85b94a1612dcf904d9752c2ac8d504bab256a7e5a84c87885b97216e4b8a55a416b1cc9910626d3f2bc1711c4b705953f524992a414a5688d08f09918c56406d9116a3f853cb9234f1064c998d62cc1ac6716a468b482e57911f26a99ab25692e23e23e308368831fca91791656847c87c87cac25a42914f08d5946552cc1)
(br 90
(k 5 11 0xd6ac8408295711025c94903c95aac8a4860ae2292408ea11a434a764c06b2b5594fc304f9)
(k 8 14 0x30e7b89f16e4882646f13e6081eeac93219770d4b0b90ac8c64c90a1ccaf0998c11ca3a85782bd835fc4ed1f1ac58cc19673dc9705c90a2447885645c92e728564ad2bc09122e3cab23e42da469726085c81d497296488f11ca122122b48f90ed2e4c104294e54866f682feed90e132b18b18b196e2a4b90789222a4a5183183724ae8c18d6578ac81222a4852dcb90a92944cc2946b2bded0a98ac87b6cc990c11ee2fee38bfbb64384785b8a92e42a4a558c4cc3595f038ce0ac9ea2e485056a960b64b9223c40ad1e4488ea0f10435692b49118c6b05c90a2646a94e579020e51d4031e5fd9b52c4713e5689d9650b2afeac93257825ce50ac88e27c3c4594ac90a4c95ed58d60b712e728a947c04296e2b256afe0852dc56ac64b85685fc3ab424c95e1721755648505fd592641ecad1ac16eb297d1d4913dc9b)))
(br 106
(br 85
(k 6 11 0x58ca99650b50e91c4708388e11757d0728952356b0970af0578723188d2ec382384b93942ec5a8469793049f04697259ab20c112e384b904e86d2ec9516310e5992615e1cc6095d12e13325c950c12ccb7)
(br 93
(k 8 14 0x16b5a48315a1222d65794e2762b45c8ee08d2e45382bc9dbee5d4ad02e59129c9705795a2d22bca70aeab215a584b6ad65ca7e0174915b4b90a58fa1725a56d0874f4a702bd6704895ef28de2c4a595a98813320c5393a7080d253ab2053afa3087d33257569244dd2042d29995d0810811745347d1c20d61dc8d2e42042c8409321c2234b929c9f0318da1744989f85a8aa4084ccd68da5c4f689982f2a98da4cb727a8608a985c53d654ae85755915d54d8b17c1021e49f1cc2053b0498b2126b883c902858b895d0792048d2e42e20f22646d6e42b2998993a4272664ae93213b4e49d16542c5941b5390932b415d5649da724e8c60de29c3e91a4095e59811c930af08ed284e8af09d2ca10e2bc936941d03d9821e41ccaf0e430456498922043af2498305a5564f5027d3324c10ab28214b31cc812bc630b584fa665796e15e093102578f20992e4c123495)
(k 8 14 0x1ca6087284b92a06f254c12bc3042620fa4b90229e4a95e5b814f25ce52e410a5644fd6b2e4172359ca10a10a584c1254af0e52dc930bc95d3fc08d1e5792ba7a85749715d2e4e513322e3fc45cb907f8b94cc2e5177b42724c8234995e42c6a682f246b062d27a8b95653322edc9821321395d44c832e21b7214e2358d2c24c57913f574326c793f4ccff09fa7a2ea3e80fac9aa65650b09eab22e2c791a5c96a09f30e4a8cb8858cb8debea2e14b27c9ca661394cded0ca92a394c39170850e614b1e49f272998305592d22641ccb927253b720792640e631e9cab2999d208b89c87a9e88d2142b24c89314e7882650b26609918c6b1263c8ae8b494e0f2398ac93e1695759109985fda9575594e49d2044f458c58c2b55903cab216b1a2da574851971597254b0acb1eb0b262c6595311650ccb2a575594fcb52bcb3)))
(k 8 14 0x10e26d712c216b5c4b094e02bd172d6dcae25485783793a152204a50810ca9025294e13ab5ad209d07215e65c5504993ad292a0a517c2989f9065484fca91661222bca109f9520811062cc492749b0b58830a9594c195e17f4fc30eeb94b65c9b1f55d04093a09f1e420ca92942a415261d711e4215750b310210221c852749b3b4564b58d39831592d6d98e60b494aac82943d8beb5b162b2152b595e999d20952bc2049b076936588204731616542556b1da1022bd3329456457539081294850578c60fa3984ec2c87d2942056b29c254574539024d93a07916b2bc8313b29ca92dc1e41e42bd3314e4a829caf0b594e3b53f2a4244578790792541395acaf2a46509309b2cc14e2392a0575a4a927414e10e4ec910a726c5d03dd3b24429c9b59409115253a7e14e4cc9d384812b42e226a9c8a909cab2152b99634cc19c488ac9712667f93a5984cc9516b20c255dd0b595ec797502a56b3d49d2ecc1))))
(br 123
(br 89
(k 7 13 0x1ec469fe54c16e538978b7344e503d48f99a3982e6ac982324325950214813255d05cd9b05699a14ec196727d590428ad2045fc9b594d13fc30e32edf93e66c5c4b484fab27a8335712fa2feaca9216958cc18304ff59c132688bb0b70e63fc9b5fd6545c14961ca70f52ca30ea4a2e0c92bc5a45bd493fc1655d549204d14bc3341767a94945c3d5870a319a2ed5d0b790e16f5a419bda1ea5a4a4b3e1322b452485204d154cdd)
(br 93
(br 112
(k 8 14 0x1692dc14221425e4d93a5b8a48438da2ce4095a8b8588a357422c10a5b8ad294a70f90a695a408374a71721722d42377453410a539f2e189d84ec319675f51715c13a2688902751720cdd1691990772c4b394d1b42bc812b42b42da3ca9a5c85794e459aa1362843e498b8615a1e85694a0f9294a707c90e5e4b53342a6a688b86e93e5181ba40aca2764f96e0dd12429c6eb6a0a75e54d4bcc902c4ad1a1215490632ceac84ec5b1612f23482f25b99a429f20579aa458cd054cb589218c871ea48ad20a48b12dd6b4fcd1)
(k 8 13 0x5393ea483446b32445c54cba853a2e2b26893e2d220cb130416b276b493612a204a52b41623253b14e2a6ae853ad65183d83189361c12625c9b5fc5fc214579a214253a5e30e5bc5a44d9620a75a52f06bd5d5ccb7aca9d8ae8a760c15eb2857afe0f5344459970aeafeb293f26c146428a129d6b2dcdd12f0538d14ec910564c1040922b49a225e16929a9d90e1322ae9d8f65395e07d1064589f15d16b5c48f09dab2122b49a27a89d81022f8af4bc6f15307c8ba9d93e2f25ac6549e98d11f67c39aa616d3e53b24cb915322e10eb58578b390657412a57ad66e8438b59ea060ad6358832bcd108f99a0992453b1572764bcaf29c630b284f8e62bc30eb4a7668481022ce2af29d9263065cc5a5535640ee3987a90e2ca4bcaf0538c61f45e54d4ed6b23420c36660cb59ea3987a92f2d64386e841a9a0bcade41ad29d83447904aa2edc8569025acaf2dcd5))
(k 7 13 0x12a27d390578d629c0b51ed5d0dd5bc539c264825c9b1821f20af043b1658c9b5ac9da920f2ac90a27e5bc5a4a491f25ce513f04bd492b2429ba709a214f0af45c2bc318934bc1a22d5b7068ad2c58d795e9d82bd6529e057afeb289daded7ad63588b92f0662de45c7b16929a9d8cb87913b1ea6893f60c8312f1260498e6215a916f5d5cb16b1ec2b26948508b5753f29cd5)))
(k 8 12 0x2cc65c45c2918d296d795e12e2ea5b98215a14b15e8b89722c29cb316929218222e2c2b3ad2579a27886085b87a8b36840a9284a716ea699a768cb812ebca9a152988cbad217f36e16626d972dc2b2162989691e45294eb98b4a9249829d8f0c797f29db70b712e15d4cc5743d94653b2e159534988dcad22b22fa5cd697c4564ae94b152deace579ca02655d65c5292616e07f2cc2e92e116132ba9ef02cc795942ccb292ecb92633213325d5916b2b20dab2a725098212e0a765c930cb92e5081ad1713e29cad072b2e29ca3059aea20c16627c7924cb733429629d8f18f2fe16b5fca76dc06a8f24992e0cd2dc3069992e4184e56b35628ca765c4e4a59b12ba5ac57429648a72de8d594b27d672bcdd))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x4002000a500000000000000000000000000000000, 0x20059640a00800000000000000000000000000000) :=
  (br 101
(br 171
(br 185
(k 7 12 0x729612722ee1987c8e54bc3e43b8ae98165cdb18106e986ca8c097161c1862792f5adaf0b509b19731a57ad617133669cd997726c57aba748b18c306357161c294d986ea6aca96b4bc18671c471630b62bd9736ca10679860eebb8619630729860eebbc1e278394c31af5dc16ebb866f982bc2be0f1dc58d9736c5345087c9aa1925ace114d3a52f5e40e6d996316330d67)
(br 177
(k 7 11 0xbb99317565d491710db2927caf22d615216e428284f92e57117934a2f2cb8524dd1f2ca8172d3a9ac88fa32e1e2c38dea782eaa4ad626ac38608b59f22b43947c8ad6345ad6d5e4990f13d2326728f92ce0af694c98cd6645accaab21f2b885e5931362da5282d651b3ad78b8b4aa496a15e1822d45e4b925c668bc84bace6d8d28cd3e40fa7c8cf0a6972b89492a4c3)
(br 201
(k 8 12 0x23c73830e548e56ec61c72bae2fb660a523d770cf14a1727284c9b627caf0c39523943c4cd0992e42ce8b96b2942d4295990a561c22ecc98771c7307096160430eadafa5b41ca5c8e15e53b0e50e55ac2dc990529ca5a88f86329c9b24c23e23e6782e4b51f745c8f5dc14a7287493e23c3d42f2d0899384a74ec2d46785a92e23e2047294e4d827c14a9d97715c990630f915cb50338fa2656b0708db1ca47a2e23e23eeb84090a4eca72bca30b7053b425240b7534ad95214e2dc8104c8cd1725b9f239b660da0334f929d7968423c5e4f508f2e4994ec16b2648f5dc5842f2e4822e36af2d7a9a1d22d62f27a8e51f42d62b8b723cf92bcd3)
(br 113
(k 7 11 0x6194215e67867474b36a6866cb5a9ead819e6196f30eeb8478e743ebb86ed7756c33c5354f15d14f534af053ca52bc22e4485a9950e553ca523d7766df318f15e17987d7704b87330c578ae847a2ebbb360d3146bb85495eb5ba60a93025656707095250810cc31973426bcaf33c31a14ac898166c2f2d58ae9a64bc1b65799ecb85743a57127d875345342d56508f5ad5b02a44291e398478618b539e61c7376c25c29e6d8fed58d35ddb3)
(br 105
(k 8 13 0x4c8b93a447827d8729a18f734d09f217260af29d85bda711f1d2cd8ca99b5ad4f1791ca0fa4f4e911e19166cb5a9a5781871cd019125b86094e16b2ee9c95d23c19d604f918215e1ba2d6adb5e29a3027caf23e91f04f4f9099534af3a416ed7839c430f918241b2e13ecd85baee47b760ccaf2d781baa4afa5d59b0a6af2c382dc738e616e47aeeeb8c094f18119a2e48315b2ba60429cf519a2e5a1039b02baaced988b90194e2eab3866cc3b42524babae1ce71c730c099757463d794ec0b95ac8f5dc1d223c5ac1f466b92146c0af27c85759116b07735e368f95e54d2bdd3)
(k 8 13 0x1ba2c2d78b694223c304394f95e429a69d7929e2f2c78788bca72c38f78b2a9eb7b562e264429e7cada1f2478dc847bee1ba302508c091ecbb3a29a29a72a3ecd8a78ceada31e6bd795ac11e0f127c478ce0379b6cb92e0e565c0971bc33b2e6d856e18a784bb2e4bc69c47ace0fe19cef9671bd172cb826060af29c83749f0f13940decb96736c9710dab0669f22a42ce1b8b936c736cc63c6ed9b09f05e4e525cb906712e12ede8394972e4136ac63cbb8d7b0e13e6bc6f45c94217227c8f66c152de8b95aca30a90dd3e47374cc3))))))
(br 181
(br 179
(k 8 14 0x11723c5d421b4ec98830b896d0f1152be8ba99adc8665592f2ce861c85063ada11ebe972c0a660a745c31c6f0a92b6304e734c1525286e83b94a5d85485a8699527a8a69812e42a4a523c0fc2a4f386138c2940fcb910c5345291e30e5d4bb31c17517cd32e604c94aca8e560c34c3d99338ca71cc2a429cd306997e1c65399a18e2a4de81f22a49364c9990a52834c8b9060609e52b2c998e498ba98d3024cc8f2e41726086daea0e72ec1ce5d906b983e5c1042952ca85d8bf0549ce4797299808f6bdc123426611e419523359508311e5c9a62f81a6119521ca2a46f0810ca8be5497606dd730d3172c988638c9331c0e5294e723c1ca999731951b964ce329c7367c0a52041cca919e31cbb038c3b9723f8998f61c64197e0a517299865442b267181cc9908d3021cca934c8f5dc0cab4a595b30d7b02f19a6a78152394a71cc1ca478a74ccc3)
(br 116
(k 7 12 0xa5036ac63025c8d294a3e85d8e114a328cf0a52fc2e6c68b9aba0bcb4651b6e2bab18c79974ccaf05757314d2bab095ec3809367c39867d7326c0f2275331a6bb9764082c6499ba0c22649d14d2e458c3988f1492eca509d06e9871e44eae614f1cd6326ca939c0fe1ece51522741f25a8409764d81ccb50298c9bfe399520731e44e976528698cb9060cf5dd5d0a518719764c529523954d05c8e634c9d2bcb7)
(br 80
(k 8 16 0x19e1c65f82a4af29e2fdbd0f921465c608e5179694c3ade1361c65f87182e5790b9604e523c19729e1148513a3340de518bc94f70c3980e19ce10334b95e4e52bd17058d4d2a46e8d18af14a13a5c9ca5b8c68a4ba66741c2548f90af39430e578c306e9f2655c108d31a4d59d075bd061c57952708e321465c32e5195e30c28d4f68ca70b90da4c4608d509326613a06f21436a9a33a5b5311ba5181324284d9266eb2a13a5c9c211e0b6946708da37415ec98a4ac6529c62b6374608c08b9ab2302a494a7298e17609314e548bb38458c9b0bb1632a40732a56326c4e4a50549ca272528176cb8a60bb65c6f14e7083ade858ca905a8a958c9b0c1294850a93ca2741343e8bbae66054d1fd3921756d2e4e7)
(br 188
(br 71
(k 7 10 0xb78f60d52bc698e53e41ca8b8e7304304ee9b51ea1a6395811771990c11a67cbae1aa72b3ac681aab18d34c4394f90c1292182b28dabe8bb86657756c7c8c15b41e26dd4f193071b26d1872b6ebb8db834df337ac9b2e0394f9182d1aee65d9d0a90c98da2ecc1594172ec8bb6054d)
(br 62
(k 6 9 0x215bd17736c29c639e209931ce30f10e71b45b54926aba83e5a31975c437a73a92b181b4e30648be29a369ea14e7c9a60b95a42e4548cb8a67c828ca933c2b46d0334af14e7c8cf354e5)
(k 8 14 0x34d4f69c3d4b70f505f9a619f2b415acf8e631eb294f2bce1067ca734ce345c0b1baed79b74bcb798e2c634c634f08c16dc1a658daf68cc783b8beb5e1a65fb32bb81dcb492626434c8d0bb04686d34ca938458c9b1812e663cb939c26c3546082d4609462e45d5b41eaad8f90d30f63e59d07c9aab691a172172ba85c8e71ca60a9a0c728c1b6639360d32343e48529ccd1641c6db86d9e13043344d84ccc9b2e578304578f519ae0b3eba8524b8b2eb185a81cc810e524c5ccb1936568394a72340f11e4368e51265683c4c12343703e59f18258cf50b51824d83e59707c96abb95e42b7a0355c917ebb9462ec0cf29c304c728c5db3e33e5dd930694de95a5f466aeeb1b4618f066b3ecb9261ea2bc7299526415ecb857aee519a61ca18e518995bc47)))
(br 71
(k 8 14 0x2de3e8b7b46be83d58d0a314e2dcbbb461e239da953c0bbb5a665cd1343eab633e3425f4b28ccb72bbada2de2fad18ae8baafacb8a68da8608d31976e4f51951f24689d63469c2cae1879d775bda3068ca31a6b4b2ebea9e17d2ca6042e5e513406d2a4e114a328d28d51f55b1172ee1b753cbb8ee16e45cbb9f2b6b8203941ce4c9a6c0a9e2ca56d975340729468b8b70d339d4f0cca625946958156c394385390e55d5495f5af0d30c139c7082b6cb83eec8548a48a92743e4b50d313a64873982d28664ada621772bd613540a9274e12ed9d)
(br 152
(k 8 13 0x31e18eb79ba2debe85f4c716e0bb5dc5ddf71dc15e69d8f29da30b89c21656b4ad0698fa1e2384ad5f409d45c3e9761ce2c6294b72a42b44c98e6eb5e0e12a45a8f11770f10e5f31b51814bc0f16bc395ddd904e9c239c78976ce87c83c4ceb0e1cec7ac60cd16a7caca0f163c3c4b29a166c34256afaa4ada31a18d2e5870b71ce10a34d775241cec7869aee2d21954e5c161d655cc0b9b0e63b3e14616e2fcd35dd5b0a30e134c384385831a6579771833520d379da336e1a6d394e08d334548579b61a67a96e1820c12a4d339d4f)
(k 8 12 0x2ec728af0e519e3b81dc8909d35434c152698bb3d4dd161394b715b0519e238d4d14a14a6e98e0d32e65d82c4c724c1ca3d8cf2e42ec7294a03998ecf9d726ce717730e2de2d2c38548beef8c394e0af214668a09492a42a4c70e530678b2e2ee28c5bcc38638beef8649830ac9ca39cb765c5305796363cc387c873a92d78a0969292cb81922f99334c604b0b0e53b4a06194e13a57ae60b4b82b9ab214e14e618af584d502642aaea274c7069ad2524a92ed9d)))))))
(br 176
(br 179
(k 7 13 0x3747c96930218f2c4790ab14e4e8265772ec374588b4959274c70ad39433e0fab1a821b6a7867ca7926564a733433ea68a6b0e19f17158dad0d0ac6a6a8206db26cf836d935dd170e317129ab18728c119ac1a9e5c8ba99f0cf860aeec9a2e1ce29a5399f060956b1b0e32667c33563504182335830cd58d4f29408f7cc73038c1599a4f8b4ade0cd27ca70e50649e20b9604b7856c18394b974c976ac12e6d85bc528b925ce558cc3)
(k 8 13 0x11766c394cd98635e2baf98d69992ba518665a10a373d9f60c1ca51851b3ed18ae8e3a2ec98bc8b705faba30d770b31d21c2bc8ce97929c2f2c38b730d2f5cc14175cc70e70c145d8f07496e0e75059f028c8bb8eb28c9a824db0e29a0e53846954d61c694a6aba0a368c5742ba51b0261d8345d7756c63426a4287393564c4d4f161c1ca31da7025c9d3a58f17918d3a5875041d25e4b9aee0dd70d8757402948f15d47ce51b6bb92e0cd2ba7296e61ac60c72648b85e4394b3504cd0729870e52dc2ccc75045e5172e43be1c6395af45c2d272872b5e3a54129445c2f2728d7b4e35635ed18d7ac6bb92e02e497354e52dcc35bc38434ce70b92925a4e507393e16e728728395772b466878a9a0e72c4394b73747d04d581534c691ed78a68ad07c8c161c34d5b70c69d6306d9e216e6695d60d790c18e115e2954d3ca0f1534ae8ca0bb8b72bd4d1f4294dd3a54f))
(br 186
(br 167
(br 184
(k 6 9 0x1ce5a83e4b50f53056f03d4852e46087aafa375810b48c10db2e54d3c42fab4836cf94c424c6d86cdc12e46ad6959ccd)
(k 8 14 0xe30698e52dd6f0569021ce729e20c153456a7214a0a5394b70b39f25399a3226b438da323e19abc8e9078b660cd25d6359c2b64e9390e533419a2686689c89ad68a527c59ca70609e273be62983c43945d2e42e42053123e568dd0bc9ca16a408b39f2668c18b4aee1f2c39790c18cd302728f147c374e902c64b9ca3e4cd59c530dbab636ed5861c59da153422ed1afae58b29632ced989a9a309ab2e61dd560c1b66693507c99aa0b9e2d259dbb07dd904e5b31925a8739821d21d2608b49b72de292c09ca5287293614e1c64b95e27232e295693341826d82625a992334e31ce29247c5a56739474c1a1c60be8ce618a094ab785a8739829c8644cbad21b6bc99af987395b2d236668c304856dc9c82d57d6043e48f8c096959c36d79335d91b4356b48b4afa15e0610f2bc87aad2668f10f52d29ca9a1792d2db96f594d5))
(br 177
(k 7 11 0x3a4db65c0c26e8d531c14aa081f4d530ce50e917923ecb83957723c1d23694a1d22e25c9ce5a80e5564ad2d432e2c54d15aa083549716736cc33c45c44c4bc8428bf18eb3a821f25a87c8cb87c96ed1986668b6831d710f11ca3e5951595e4b50d1af263c31c23c4b85c8a50ddf707c85c9ca4b8c714d67505930a4866ae2654565792d42f2ac9714cc2f2cb8395f32e25b8c707cadab3a8212e2dc374f919717159cdb30d6f)
(br 173
(k 6 9 0x2b2cf89b09b07298e39d9f1815dcb2b0e0e626cbc86682dce51ce4daca5a8c38b3b660737cc334d1898b0651aee26d17)
(k 8 15 0xdd2e2535691ab326ac8186665830e763d591692ca97ae618664c998caae61ea18e6688b986bc845c5a8cd5dc1f2448b51820c11aae09ca61acab78654c0ae60719727385389745d930b8a6630e5d8f10b8a66c084998706989314d4107292634d171352e29982ece70638a659827c5334c335170e526a5c53308c31c2ac47a2e0e91caa09714cde364c3e4eb87c8a6af2e084ead2169074428d33342829991f294326a0864d416d4326a094d5e45c5332e4736cc6cc326b4878b0e1ca1ea3e4729021cad08db5e54d0749761ca78866a6619a69824cf10a70e545c2e46696619a69ad2c9a8236a32636664c733d43261f25a5b3704cd5c59f1930c8869ad2c9a2e0a51912d221b2699aee19a23c78c25dd336612e0cd3c4172ec9caca8b78cd3e42b1f30b88673c4c0b6634eb98862de3025bcb50a099525cf119a06b561ca5ccc08a09713353330d67))))
(br 151
(k 8 12 0x394a3306b2861c2dcc35a40c79c216a7495e305a50e14e5655cc17334e1c23a45561c30ce50c3305655bc2ec60c394c71b705cb02728be93a1263423c4a761db31cc182bc86ace33068baee0f13e6398478ca94e1e21816cc654a0b067292ed5986b387283c4af61c5b8bc98e32220c19a72b4231e2c4679e2b38c8854aca5b41cab6a8216d1e4152988c123d7926416d5056716e16e549860748af1e2beb461d2c39410e31d2b883a4790c123d792d563)
(br 166
(br 179
(k 8 13 0xd31ba2b2568b4861c792ecb11690b89ba2c48d2a445c5a54f304132c98b4aba2b25a4c71ca169274504792ec1416d56909314f6846daf20995e4a0b3a549c213e29c34cc188bb260db27d8711703992653bb23c8634931b61a161c408db5a5ad049a821631f49719314161c34c25b3e1a134d4f27c53ca765c61ccf8732ee5d99a3425b4c88308f119f2ee60af21ca0ee69838dab60c5f415cd48bf5c45f56958d4f0c985e4f16cc931870e55e5a109d183326728b8ac66da820e538c6982ada11b6c9a2e5c8719930c12d2a7874853ad2c38b48b4b0ea094a0366ed9cade8b91cc33435e674a96f417e7880e319cdb334788864f83c47292e5cb561ca1ca2a5bd0a90a925cb958cc3)
(br 167
(k 8 12 0x39ce39b733e302cb84cc4c428ce91bcaf0b2a620af28c699d24f83951f04f84f8f2d9838c8513ee5af25384f8f99c62d2999ce0cd2d2998c32b60e530c69b5e5bb0e0a56ac32e2fd712da99861dab16d1975c5b91ab38c12e5c98611e17e23c7722e0cd2727c96e69b661ab23c1467489997e02728c4ccd323c771db1bd4ccd592e1d230c30e604f934cb768d770d2b7a0e97b418273972c387c91f35e2eebc83c471b6674b561875e55b0e91871cabcaba3525e56d03a5ab36c1d2398418728e6e19ab2dd6560c4c4748f785f5311832fa74b4e4b81b6c6855b0e30e69d7d0e960ca939c2a45958307a952be83a5835041b6578cd0e70b93a4a95c461d692dd63)
(k 8 14 0x32e6ac3959302fcb964d7d1813063822fdab6bcae82dc6cdf765c2bc33a388c097ed9b4635661d935a5790b897e17e6056964417e67432e2fdab6e5791a31937046e5ad5a56d028cb15f47045bad2594c88bcada9d86f58334e61c34c7285f83e94a36d691695b41d2578d3085070b2e39dbd1a63887294a18e5fab2bb856464d79394193395796f41a63955d186bb85a59d35e2ba5a57961d3b5cc0d339d791812822e6302728d3575970a31a6304604dba2e2f2aeaee3025e4179384a91bc1e27e5790791e2b6a821773525c8f913b2eebca2e0a91ca75ca519f2ee6d8675392f2d08698529ca5b932c3ab606b4a51ad2fd912ba0a5644c35dc564b682a5716441a3644970a92dcc315957416231d83505970d6b4a0c23043e5931e23225493230c6443a5650f95b5410e90e97b40b76cd411865cae228230d6961d63)))
(k 8 14 0x2b60409ce54ac62c6578528ae96e1ba16e4d85b95eb285797956499025c7d5f42dc12e5b8af5945755939424c5c8be94a548579665a8d585cd775742e5670b9057b1eb996f0e51821745a4f90b30b7394ab5dd594cc19d5a49d09b15eaea8213a0e966464dc133a1d263cc1993645591692faae80fb87a1c4b35e55d17d0c9afabcaca9d835ec185b8e763c0ee2fc5b8ae15e0e92bdbd07494acc8e616663aeeac861d650c1ad2166bbaba9dae604ea6a5cd590e107a9666983d4b361d5d061ae6b2ade0cd1625b8588de30eb28699652f216e1a6738638d5182b2b0e4c82dd5d0e75e4ac82dcd30e33344daca5a834d6f0719d933ab28cead231a2cd7961d4156c18225c68cd9ad257577071ade9a94153d39)))))))
(br 99
(br 151
(br 185
(k 6 9 0x2d6045af23c96b3541166183c85e5675ac5d9aa7882cd490b30b3214cd3b41324d81daa69161721724c936398c33840a16a5811612e45ad6918b1423025bcb3524e5)
(br 164
(k 7 12 0x675a32ca4fc3940cf6dd8b05fb6ebb823ce12f2cf82745285797e708539cac994626e3aecf864c730c59461da2659321c326684a519e57b6e0af64d7738c6bcbb8bc97767c0bb9af28dd30bb946d18d626c22c708a523db730d6b1ab2fa38ec58356478ed2f2c5be60b622c262438b5aee51814635a6e23cc368c6acba8e5072aca1ca3c6baad6718b364d6f)
(k 8 14 0x14a4fd615dc3856b0548cd38c7282a49d0a9334e158c2d62d6b885bd6d07890a305712e45aca90b5ae22e454b522d62e454b3219b326dc8ce82a4e38148f2d6bcace1a56b4ba83e93f13d23cb5ae22da1c2b897216b5c4a91b90cd7641af1aa56a623048f1770cf6756b5e5633d4070ad657ac21c21526a45dd790664b53245491e152664bc95a718132599ca3841926a4bc90a192116bc95a1662d652932719421ab34264ce50d5b6610ec99c649acec082d6c5a720c15ad790a93744e4548549ba13e6681cc5696a2a42d4cd09930cc938c2b41ec5995230c6e89f89f966669da19309958c3746f68413230cdd19a648cc8b484fca3704355993345a4dd5ac2ce9f8dd3b4e10bbb026a43056939565)))
(br 156
(br 183
(k 7 11 0x3b593564384a15cc175334e30d3385650c3036cad5d4f117d0a1274699c2a48568b916b354262708d52740c32b4cf0605c721c65cadaee282c59666989886a86a96e59b0e0ad0ed24415ab2902e09ad06e56b2b5495d40c32b45ac9d34c704d5304f5)
(br 187
(k 8 13 0xc09912e6a687099d1ce4d4a6aba0cb9eac587396e0ccb22738cb86a91e7a83844eb4a166cc8b75cdcf073b2262c17ece85cb7a382ccae6c9ab21c26745cd4d2c22ba6041dac9ae61da332ae9eaac8d18b71b32e6e7aca9b8c8831abab225e4e7135070b16644aeab2322769ea2d2a497354c346b285748f73c39c1a6d79790d32cced2dc0599da519ea5242baceb8e03591e699ceddab60d356cb085658b2b67a815a579e20af1a6ae8be93a708d78b0975294ed52462ccb8708bf326d1828c3d5af2b45f9a61c22bcc307d36668c2fccbb2671aca2f20ccaf27097e26638c10c999a6d7b0209b1aa708ed07ab8214ac58305f35e53719f65c4cc5d8d36bc34cbf5cd6b)
(k 8 14 0x306ba87dca305e4e71ad3d5750e75a4366bc98b5959361c0ed5e5490ba94630581181060ca30fc946c9b16db803d98b2bd9328ccf182d7a6e0e3182b296161c060b16ac826d8b78cf509b06985e54d38471bde578bc8385ad4c4c30669c23b433ce362d650bea620e15f4a517d15a67a92cbad60c1b6eb2870b021412ba5ad930524a35ac5ac4b67c2ea6059316628c9b65c6742f2a6aca2a65ad810519c239c9b1750c196e1d72a439de964d6571c28c2a6738a9b02b5b3ec3ab62ca2dc2f262dcf0cf6dd6b0dfab25ad931690c5b062dcc9ab215964d3719f56c30c62df33061360cf2ecc367d6b65c2cac98b49352ca5b8a68a51c1284c58e09994c56b61d73)))
(br 176
(k 8 12 0x30ead8bb96b0e10e12659d2bcb28b1860cc3ab658ce547c6344f9910e5059499395f90e54d5790b39ce1ca8f9725685388f98627e74c4fd9113f166728599ce578264bf06e932539c26a85791f16b52423e5c88f932c885ac9369c564a486e932b2826c698b3126b9864aca13623c5ccb3316a482cd6f34e8f9da0c89a758d3f059b5e2c63bb0e16323c3b5912cabb9ce5b85cc4d58124c136093184b936d1f059c6a926b98b8a3e2bcf1056972534b28b98b996564c21c618b5936c09262bce5059859a2e0c99662e89f264b939cc1)
(br 166
(br 188
(k 8 14 0x3d42ba579654dc1af76d872eea988f96511e18767cbbb02ad81ca57b3a1c2c0854acab5821434ca92e46683c88107915e549e212e21440830cd32a4ed061302047d5369c64d6526c594cd1e464c788731862ca5793208747c47c7b12e5c9ca568738ad96b3b44cc1723d8cf5cc61cbbab61812e467ad67296e0a118416b384b15a45a4590d18851842bcf12645dc284c30f12bc3d5a70e7056902254f51cc2ba7aaca0af254509c23c9aa1ce13639c26c9764c34e729713c41ce395810e53c43c42cab59360b59e2b98bb9ce5cbfa2e8152c09a60c9846438b595e738618e73b426cc08ba89925ce51710a115e729e2d785799704dab654d812acc1)
(br 180
(k 7 10 0x17754c47d6308f94a23e5cada05947d5ad730c88e1306aeace173244c89651643741ccb29663c9aa0a91745ccb393e2d6b2826ce509b14a2c8728728ba274b90a52a59130433a64d631635b42cc6bd770771526bd875ccb7)
(k 8 13 0x2ca4c413614a5988f14272b0219161c2c6c88b996e17e60ae213e59456dc10c3ab6c8b020dd3d42b6599da19a1ba7a8b195b3b4a3076ae209b37581305a92a45b458d9116d23e0b59ce7696eb88b695b0d3ad65b85488f9ca56b020e75c42a6b6b0214a3b42a658ce72b423eb196e1e219ab88b6b0218b2211f5b46055b11f2e611f2443bada1caad96e2622da56d812b4730b9aa62ea0a36bd8756c2b56727db916d0549ea1ce5b876982b88b595b16b2dc1ca2e982c0b525c8b99670b98c33541da4895a1da33a2e98216739c1daba8c9afab98f21715cc5cc732e5bd0be95d59c604cb99316eb993e19d5746756b19d2b6519c232656cb19771c173456dbf1730a517ebba662c62c66ec0bf2ad9d64d7745c58c122c1ace5cd5d64559)))
(k 8 14 0x1025c4179564b314e7284c8af39c5c46b4595991bd5c5692b21652b2e09995e4f50ad1792d269c5e4ac8be95b2f2b48e6159374e11691d317423c28559385e33d40b13a62cad23a63855909519a2ba429921791a44c9ce2d25744fc67ab257b3a1670cd56c2845686933c244dd5645dc988394610669423c99ebc839495057b1648ad2b28649710508a98d26795b5e415a1422b46933c384488358a1664dd5642624e86798729c5f84e8a7375695cc0ed6bc4890a1da0e5564ad3c4302264186568ed5e5af1220f15cc54c22c76cc359daf12218b4e2d274c4d473b3a15964c5a4142deae278ae60ceab29a873b3209b24ce505f5af59da76045d004d9dac992672b0218139476ae604990a699ea17208715e58c4309d6bc458d323ce72d45b459ced2de1cf664729e30729362e83b493146d7830c51b5ec096f1844283b5af2a5653056b)))))
(br 103
(br 91
(k 8 13 0x14e4299a26c0af26ccd0832e4a09b60b595e116b98668c158c8305792a518b302056b2ba669ba0bb85c90eb7a7232e5dd4d08f92a19725453af2ab84888b05bd974c43e92a0b5116d78d60bbade4a84a95a3b82ae4ab1653ad6699ea0af53434c2ec5183b9a648815e698ee54834c770a32bc8b5ac0cb84d34c518519164a84a8a3059481244589063e95eae82ec4a95a15e2c65747d0af2b4a9504e902445490eb28b28a947c142b183a483146408ab2942848f825d6320c47c29a0fab289e509462cc9b15d19a0aeaca74b0619a1973a55d58c2a4569a607a334a32bce5)
(br 81
(br 171
(k 8 15 0x8bb8e18625c3260ba2ed7874cb59869b8728d51933c4a707a96a35e04e9b9860204d31aab595d3d4728f129d8b05a8ad13618613b5e1c69b8c7857b261e2c594ebc832e4d8a73c45642bd3938c112ac9aa09b30c14956c875ac26c1ca568be8bb5e17d19d5641ca56b022fa9cad627230c5a8be97529d951395758b0579aa0cd15e7295a1ca4d82c4f50872bce306a8e51c6de94d09b0812bd9329d791f432662d5d08b06b1c65ab5e15e2d62d59305713661a6e2f20ce16ab18af38c30c4b936cb845864daf45c65c1ad9b0bcb1ec58ac96b0f962dc32c6618be32617c64c3042bb164385ac8b12a33626a2b98f64caf06f56b63c375c330ca72845f4a682bc87026daf21c8b5ac1624d82d66a8b11f44595eae9d218b0a764d5d0e965454c62ccbac60e529d935e51f)
(br 83
(k 7 13 0x25e578c999f05259767c5f0c9b6e4381f59326c2f25093126e0bc9422b83e5790a6af2f786a8d19836f43559362d370594f93553f6dc4e4ac87199f326ce8ae83098d6dcc9aca3263269ca92cb95e18619a2ca3495e03265795a409c23c5390f13058f5ac38e26c8fb3e63d53)
(br 155
(k 8 13 0x57857a72c98d198359464d6109caca5a8c59a339e618d187a88b95ec9ababb83d5932ba186b08c589c9860c35d4b0bee2fa3252f5956f1750cc8c14e46054d28426c2eace8fa284f556c5d421c394cd13630c4fc2d4e5061bfe1f862c470a921de31d330664c5b60418660cc988e0c130c272b613630d6563ca11750c33945d5390a53a5490459860b52043049562c056b1640aea3e82558b0c1316e0830c8b674a13d425460cf9bde0a4b7a6bda3306c58c08e331e6dd3f026d8b1f5930a490238c872bd6b)
(k 8 14 0xa487a95a09538caf65c1975acaf038d6b2bc6f57415e9c8608549c62fd6b2d42fcc30e31631635e45ad313842a6708cb871ad697a9216b17938e17d634bc30471a9a0cbafaba8bc82f25a53165d6303e5974c4255795dd6b354f51c732e13909517c675acaf064ac60e55943c4c10b298f15ebc9aab58608bcad654d390a995b5e42b27a85e56b5957715b6054d285170788a91ca2bdaf0292beb8e29a8f8faae82724087295a418979665a88f9864383785bdaf0c214c29ab18ad936cba8215326c5fa2e1634bc9c96a12f26c5f96f30c97))))
(br 96
(k 8 13 0x3d45c8b1936d392f0b195e26c5caae09539c1762a46509b0a1294f10a114ab68ba0af3a439c33942142b6857afa368438e50531067391ab584d827cb91062fc3d44759c3d439d630b934d310ab17e1793c49b09b14c1b42d66694d3c55312f2d614a136b5aa615a5356320ca145c54c1a6ab87c873ac2b98325a70f955d535e418c1ca2d85085d22c8307c90a19a328b90b939cd35aca702e45358c142b596354c55815e27d710da11a4a9e21812bce520c3d4d32d41b44589e92a0538955e5570a75acd30a10b3a5e1712845daae4f84bc21d6b2848b05ac35942469527885791f394c3)
(br 106
(br 181
(k 8 13 0x1ea4585d8368e51e205f20c3906d1ca3c46f22c952c42d46181d2ab8e72044a97656861830ce30e120c728619e2459420e734c326718738408b1172429a614217273b3e25859c26242b3e1ce17242b16698be05cace316ab9a60b52e48b21c6194e176176ac8acaba05091a1a622d4d21429ccd0ad2ec11674aba7087a82faccaf2ab815a359a6c78162408a717614e4590630c55cd35cd3904586b193285790f90cd2e5632ba0fa1ca5687cb3aac96a15775c438538a114d2ba4a8961760e72c62ee2d445ae62196120c272244ad12a29cd32043e43d9b7065d4d22c69a723165a462cc69775655d0ad2ec6f594af)
(br 172
(k 7 12 0xc1857ae64e40ad2d57565458419a5aaeabc85d822ca12d4322cd98b1bd2eeb995e0719732bc5c94e1ca3e4b50a707d2bc5091f0a715e59c254a123ecb8bb30d950578c316ad79770579c2a6815a5abc272449056aca1427085096a3c85a9e2bcaae15e39c55d3f0e52d4bc8598af18d1ba538b557593)
(k 8 12 0xaba2e0ab95e74969034d4d2cab98adaee9caba2ea2a6116b98a9a7214ebab4e0538f621cb31a6c98594831652cd2f04396712f5cc3356320c15e4a8a734d575e40af58c830af34c15e4a966142166ae850af245834d670b89a6ab94e15e0af18b29cd309c95e2eca697130d571bda11390a75cc2a6bc9022724dc29c45ae622e408a614e14e40b260c32721a60de61af2b285dd7954c35e3581bcc359d7155d8f0b89652c6ba87385e4f52054d05e4cd3d45ccb195e9785785d8e715e8b85796a2a653b261d216a1865c89514eb8862c738589165385685a9724b81c2578f215e728f12557955d7d)))
(br 86
(br 171
(k 7 11 0x564152bc95959415269a72272334548ac8205792b2b29ca4d82a4e91ea5d82842bdaf17c54c698ee59d171531060a91ca3e9c623e12235810a66b162f83946b2bcd329c2c63948307a94e5dcb180a72056b1ce3946b2bcd31772c62bce32d415e2a4e30aca3e0672a4a13845e4334548d62de334548fa1521523e95e0a915d1f394c3)
(k 8 12 0x85152578245491022a4bb1750a569c176394548a6c982ec549ce1ca0de54acab5a823560db5bcb08bbaa6d38b299514e1533851715b0f55bd4164c3a41ea668ce0db0e91e4bb5d42e630cbb0db1970d671b265788b8e72de0a775d9707717e30c65c3b9932bd7734d6b4e42a62b25d56345c3066da821532c68b8c328216345ca08f628217754d7919da715307aaee58c58caf45c29465cb39b6a0b2606194e6984d4790e70fe1dcd327e5d8e08594e91ea409350e9254af0af302334e50ce9ce0579a6bcae62624e4bcaca1a63949fb0254ad6a682ca3683d5670c9594b196a2bc324a938c2a49f830d730bb2ca5856b2bc2d45aca958ce10a92827482d6c09521935ad493952f))
(k 8 13 0x4585a85589b14d630b902e58d22d6b06d2925290616b0b514d6316314a419c22c65ac539ba1722d413e22cb53242a4538a496a528b18b196a326538af0a9179634b6916b59c60ab96225e1af2bd571f57d09b1ca56415eabafaa6814aba81dca934cbb064d795dcab841a6e2ae39d970a4a72224b2afa57814a4d85496207892a588a51b57d0789622a47282bca92542ec2e94aa686cc4389b2ec6dc34c34dcd524a93748b5ac10a5d8588429762a48b0b11761bc58c65d6b2ae4593608512ab58254d355c32eb595722c2d655d590b18d3204a9034c37aaebe82929cb2eb59623247d2bd5d05799319d065caf2a5655ac5d4a55343945886756b2a55d504e9))))))
(br 105
(br 171
(br 96
(k 7 13 0x23c17923c9f05ab164a8bc8321930f9604a709c94e6a8ac93a2b254c9e91e428bc8bc93d74cb59760ce14611ea9ad6549ea17900e7a8b7823dd34f4469760ca549860e925413245cdb0b71d24584f4b7254850a708b4e44497608f39c749525c85c8768f929ccd)
(br 110
(k 7 10 0x5ac6a8749465881492a41161f93a3b9c207e2c4d52ec3662a4ae81323b93a0ee489627486695a4f8574588489766a8186caab20c3564470c31ac5251f2b4a70ac87cb024c8574810773626656b274604a495216f1628f8ae9ca274c305848333a62cf908115d22559334b7)
(br 124
(k 8 11 0x6a85e4851223245a96e02656b2ec274b735464813a3b8b591a5b96a4781c2c08a919abc85d8af0428622448f3546041ad8b0b59061c353c6b5e41cc428bc9524796e5c8534a92722722d42a4b979419a5b8b89793548526a0b71393546b04689d2e48f6342fa478a31392f218b69462d9359c2fa4e91e6a9c216117929a518b7334e529c09d2c42542549d2d4e106057d14d0a95f56b1f423c9907d139274b52bc1cd0a95e47d5f45c4c0854af2a693d2e4e9)
(br 159
(k 8 13 0xcc9aa0cba925a8c90c92541927a94e19a5c96e181664654634b3ad6ac8674ca95b342b5a925685a8b5b263264285acb895eae8b593d1725d9d217205acb11923e95e2e4e916b0bb1bc2ec8b0b5ab2539aa1ea2c45d94f0739525642bd495ac4ecac862ca92b25256b29cad17c2b26a828c2d4953845ac32eb8aba579d20cc93b29ac0b0e1ca564a4ad6568da0c9b0eb28ae8674675a162d6b5642ea5b43167a96eb5a920e32e429c479aa1af19147cf52dc2bce95c489)
(k 8 13 0xa30bb354748749c50e92ec4e4564e95acaf0a7ad63b41765acaf3a4b70e907696a408ae9ca1da1da5b9524784ece905a8f519abc8a7866af2b283248f5acad016ec3a72b296b2255b0254e12e4162bc853ab210e0fa45caf0e529cb935414e6185e4a72c43d4728e12e4a30e51720af33a3e8bb96b23d390951ca16b39a419a1037b8657952bc8b5872af2ac95a15e15e54cbb05488b5aca79727482b5590b10793540f2e08e50cd2a4ad5e45c42b5810322479c2a982b4e115e3b976748da3225f408f23ee497215e74ae219d5cc5c45748b645592254d)))))
(br 156
(br 187
(br 115
(k 6 9 0xaf3a4479520b90a4ad6594ad2042eca94c416123cb90d09725498219724465c99065c9119da719764c244b70ed07164c644bcaa60b96ed5b0acb3654d3323cb3)
(k 8 15 0x2d62765181c2a4866acab58ee16a1c22d4910ed334618ce1313845c831a7c84c9125a8b91331330f4ba9667a8385490c31c29d85984a84cddd694c896a2ea609ea3391e0b5a627081b699b9e1594ccdd9461125ccd98170b51127ccd991e11e999875ac770e91464ec6ed4f0890cbb821c662dad33298ad63395e19b0c6ec82cd491ea4edad0cd9ea5249d91e07694d2fdad0bf60420454cb30f214f54d8128c4ec4ed6f0a98712eac5876b2a534c0b5647b761c21da9d86d8599da4282ca599da1729a9ead382a4594b33b416a7aaa60ed2fc2f26ed9b0b91f48f5bd931730a497e13a1492c47d3a47184a9ea988a486a9ea4487a982b590e05949d9222e4770b504ea662d63e8b53e415a37815c4786b2a47d05592a5a912579d21667682d48105748f2d44c4950d0ad62ec3b45a91e5491229a2a4c109118231a5a85a56b23cf90479da574b33d4b7))
(br 203
(k 7 11 0x15d064d3b13d730708e345c4785c8ed061aca2baac9ea5bade3262e69d94f56c23c4c4a70f51792faa4a9e08f2dc53c2f99329d8b0f50930f50a924c5f29cc31790e9224292664a787ab16408748f52546642c4892a53108f028d3129c479ea3a4f92bd6b)
(k 8 13 0xe36bd810c0926d3831ad38c6b369882e4a9304e75ac1f2a487ab4ec5839d730f9182b595b63c38c38c9f0ed07690a0b5b5ea79ead385249d9d2166334ed0bb3027ab8e5bade13b56c0bf21d6f19d1353fa2ad791f2a9839d4f14da702fc9921c08754cb339c56c35a43ade298bc83d4b30f53058b2e60a990ee38d0a76ad84ec8718b6b56f19d9303b5653229d82763d4b35741767ad935956f29e0b35945948729e1329dab65b81532cc873d4342ada763165bc5942653b56c5d54f6b470c578578c596f2b69db2631857862d531794ecb2b821ea9a8f209d98b64d530a926aa78a994f1934ed5b604a31610705b35d5730538b616e5d5730a73d40a9705312bd8b5ad87)))
(br 166
(br 91
(k 8 12 0x35ec8b4e5ad3f06bda7073b4ec8ac631a6056b53c3e46e8b48d62d26bc538549691ad9d1732b614f1acc15e45ccb282e6d49520bb1ddd73d473a6215e0b2a62488b90ae8a22ba4495e3b85c97e7484ed5b2cd8701d244847aca57ad615d604a0ab635e2ca386c0ab6a780fa668b8952574770ba9461ce6d9062ba2a48f58d9718107c9a32e224af21f2b482a4e70b4952cb981059b2e17e2cd8181c670595812d214f7dc5fae25484c8dd3942bc30c4c4d9a9e7a9f2dc8264e515d1327a90217e1c16bc7d1a35e40f53e5c14c439c172428c10c12a4f523d6b02a4772764884cca92e45749882656529e7c81f4a9224af3a577)
(br 81
(k 7 11 0x18d595cf26664d6b65c15d265630994ec54c9d93e1322ba3795e1721723b82bd6b38c5990e27e262b584ed7954ca761c05cad6a78af60458c5e54f5949da2e0a919c0e118676aca1862653b2fc5e4158ae87d0d51c24c9172141b63e8c3334af1912761c2c085e5815ac4ec2143d4a983c8f05956b3344eca9133605af0224a93d54f21d77)
(br 96
(k 7 11 0x2a44681eab390e29cb903d4ab6045487699a0a71561f22ac856045487c99ad38ce043966738a99da0b321c21cb92642a63394ec9829c93030d731aa2e4a73d412a2a4f50a92e4e75ac23415329d931970ab5dd81214276bb87694e5d8156bc9693d42b4b92a48f)
(br 86
(k 7 10 0x3021ce9883d411e399ca2f872912dc8bb96702bc9539c2c26056b1dcbb3a415e3c85dce56042049a87492a5d8254e10f20be5c90a102394cd5e459c2ec8f0b3af22c68bb261732f2605c117359d6b5642ca748322dcb0ea0839d6b06d86d53c1baa7b9a166c8b720b339ce9604302b588f0cd0e4334618a62a61dcbb066aa616b384771b439cb35e4a9)
(k 8 12 0x5310623c21cdd2ec9d02f88f21c15eb58ee0ee21c488af2fc0995dcaf2cca9064c3992232e1da73876b02548ce30239c604c38c08ee1527395eb59620b5922282265933023982549d2ec10e0ea1744e8438fa738be2cca92e40d48f2c3857b2eae8cb99a0b3966438a70bcaba14e668ced38634850b35742f25756715d34ebb976478428594bf19d2c55d0b996529c2e45395e668708ce9ce09129c458bc92a7a8589a7112384634cb8b4b0e0b8535cc32e5784896929d652ed6b08715e1652bd6b05acaf19c24c11e579b67382ecae97959c2b2bc8bcad6bb87c89d1ca1e448b0e439320b939c5acaf45c172b58728f909d065b116b2c256491061d6b2bc595755a4a764cd5)))))
(br 176
(k 8 15 0x2cced5dc2b428c214ad2fc0ee5685ac7716b5a49d2ec3b4116438e75acb13842ca1f2b5b0e16b57411e648fa15a4f4ae932bb95e0b31f24e98d27a5c814ec78c94ec2de518d2847ade14e66b4e16f45c53b26b2816d2e43113a335b10af18633599030d7722e578e71e5712b20cd3e43e59d0cd1862bd651872ce15ebbae61721652ec5139d6b35415a05ac7d1323995e5c9ca3b41723c8ae9227482bcb90b936c13a579d27c8334ed04e95e749121da3262fcad15b18d2dab797207d14e728649da669661261653e4cd374b705d9860b73a41932548504a8ba5d9ce5c82cced334c1)
(br 181
(br 96
(k 6 9 0xb95cc3a49317709521c19a1324e9f25384782e48517645862c9d25410623daf2a4b73d417625411ed79527a853c85176254174a92e4e7)
(br 116
(k 7 12 0xa905196a36afa04996e2c4a93740eebb9732740a9264bf1732741b6c0965152568b785bcb2b825d81f4810e72c4a95f49102ed49048932b2aee0264bf5257723c1761525f8ee16ab282a4bf5cc16ab2ace0b559416a2a4bf5cd8721c23c58856976739c20b7262739732e4132548b49796942b5812ba2e6c38a784ea62159056b991261c870aea7e3e433a4e8ad05a5775cd5d224b702a5952b45a53f39caf)
(k 8 12 0xbb1dcceaee172438668910bb1161224ab3a2ce30c4fd8b63ca70810a715d254851691020ee63c892745d425453cf95a4912dc3e4f185dd5927e4c59d31e578564b4a7e4c4e70335b10bb19a489f20cd6c4c916f3160c32fca31312bc334e094f0f399361c1ce2f99365cc7b1653ad22ee0dd65c33ae0aeec58382d2b16635675644c4334f95e5650dd1c933264cf90375972eee4837567665c11c11c162c3d429cf9091197274dd675690b39f22ce6eae217d0a7334f95e459ce487099a17959d934c573)))
(k 8 14 0x76922146181264912fc264af02e51f23c17e708ceb382fa5aa623041da9d8af2cc2cc17cab09d9224f8a62a65a45e4a0972479ce0b30be1da5f86d8a60af2cc3b45f28d8706e9c25cc23c931ceb38564b505f9b6564991dabb90e0304b51da2653b2445642b5412e42249f82645aaee4795e5b84e8dd04095a48816ac996f274204ad2e4214c08bb2bc59c29da708714e51853cf51ca5b88b8ad34e1ea5b85a5c12da51bda159394718999eae48478b72ec2cabc815939cb31f2ca9871595e4b50b8ace30e316bcaa653857a2ec988f898aca2b217959c5657723c53cb73d56f35575))))))
(br 113
(br 106
(k 7 11 0x29c9755c618b285d4b30db0b31f45acc35940b11f56b186ab90e0b3574594aba2e30c9709d0a13944fcb329ccd16b0649662d65085992606d384668eeb2853aae07b2cce72d4244b888b05e4b9214950cd394132bc8e91b414f2e47d11e1d21d2b885856b5a4510e91b53f02646d2e2bb81b48527245a623261865648f15d15d0e46d89355c9703c94664c25e37864d5d5dd3f2ccaf)
(br 100
(k 7 12 0x294a30cd0951525192e27e13f2a5b91354dc5a93e1ba2d69f94e1490ed11633461aca5485956f0c313f0a916ac09651cd670549ba4fd5727c4fc59d311322d6316ab9465385248b1633c614ed59570b894945cab90a16b29493059aee3b96a2c64fc598569c22d65295247a5e1492fa528989632ee12e0ad4fc5293e42825cb9149294932d4e9)
(br 97
(k 7 10 0x112292529ca0bea92bb96a15e0f55dcb54e42d42d4534e5604b781165ca9a788528b30a5534a91571ea0af534e14e4990b18cc8a959d311ba0af1cc59dab0af58d770b5a620e625e53dab5dd39072aca2842c6549ea2c61793956b2bd4d0a116b2bc3948f0af2942b2669ba1c14e430272ab232e5ac3946d5e54d55cad)
(k 8 15 0x64ce90729261795344482a4e92955728c25455ca314d27226a146a7aae5493e14631e14f535815ac26444aae578568284a905ad77264af3a43b453422cca95a36c850ed053a7ec086d074aca449422720ad5ad2f5241425496b0b2ac6978c388b4e4b50b18b0ad6c389fa6e16b14d2949916abb95e7080b2a62b5a92979ba5f85ad392d22f22f2598b08b5ad2d68da09f24d710728599121656908bb5e5e429ce51795755905986d89f55cc0ae22da729722d636cb18539ca29e1b6c8a7e54855d752c25e414e57849acab485989f2e42c67147109faca58d9d179534a94bc5dc7a8c0862d650b2d68cb96b574316b59521c11b57502d49f56c2d5776646713a14e2d6ae95e9c9460b34e438436dc106d8d21b63caf209f2ae448704a30a154d396646d0aca9a12e2bc528b155ce509303ead62cc4b8af36c1743749327ca92b4cd))))
(br 115
(br 106
(br 87
(k 8 12 0x2ee53c6b11e08f4e4458bb08c2b255c9c94229c11e4596a2ec6315709503e9b6428e52e42e46b0a11312e44591e1572eca71cc2b41ca3d9723262aeb98d617955ca713905cb3ec982d48558ca795723c93065d4d0ae9160e64ab3a63d6b029e5c9023d88f13f13953cb70e50f6204204458729720da608de0f6304b75ad8303a5a50e9574b7172b182729996e07093967d9703992a395775ac5ac60aaeb99060575333763d88f0b0b1613a4ec8f64d77099aee1c92faa68bbab24ed935ccb3)
(k 8 13 0xba9ea1591734e4ba9ea4581575e4585c90174a75e48bb264b97272822cb704e45f22cab1691715d45e5392cc0daba93914e2ac29a5ac9913d4e53121c254254972724885589c9664f42e84a91a5c9820ad22c2624594e0ad9169c9562721594e4ba9725996a05e5672eeb9ad60ee2d65641323695a29c8b16734e04ead2ba8a9a72c996616e2b2ab82d22fb5e1743bad64a9ea0955a45342d2704cc8da0ad382b29022556b4c45f4ac84196e9d92203a49d3748308b03b9163689f9025684fc8113122ca73842cc64cb581663c91acc8b20932cc6dae207d0aaba84b8f22661612b45856d5ad3f204304952e4bb))
(br 96
(k 7 14 0x4c84a8ca2e89104390627207b4cc4c8ba2f823c5307b11e4988304aaa64c94f023d9f29ea6a664f89982d9065b8c98872ee2a64c810e27d671ecbb15308764c432ccb909c95a16b29e58cfe886174a106d12a12e568299423289d09996b17c53c29a29a664f84c9612dcb914f26613227c4b9222c6b091e528568a117214f172998d614f266318b0926478bb93f2ccaf1990bb5644c4870bb244176b5891274dd)
(k 8 15 0x5480be75d5355c9b0ab8a61eca505287b166c9a6632655c20c3b9c219755c9b57410221ca904593a1162c45dc9d1dc1bc459427082a63995228422c9515320c0e6d99771dca503bae62caa9936b58c9933052a661533842a6708a56cc4389b22d6b159152a6808b11d591d213b13645942a9aae5685aca913309a83b93e266408f20ee548e65287cd7326cb7095058473059922c096e7282454d14d2b4136a08a0a9a136b584f8be282528a69667483c89d4e4a913908605ac5f11e3e89d3a47309882fa9a748a693123c931392ccaf05485995e07b20c3b830654d4d69c4fc59c7b64c5356b17c29ab39a704e8f6c99665c829ab38c3aa62f8a9b4e2ce4cc306b3a823d9570c386655359ccb8be1876cc54d771dd6b294e919305f5ac27eb590e2a655c1dd6b27e07b17c1ec871e4a503b85f1749c97216b17caf2b40a51cc770a520cb72ecdb)))
(br 116
(br 87
(k 8 15 0x16b4dc5ad8709b2dc674ba9930cb99d1ec11e43b261361ccb753435a568ce97935aa68ceabab5aee2e616e5ccc897509e9f2245935dc16e574b4aee58cc082fd7732613630e3996eb9a9a1774dc31a83c9b8bf5dd732f219d225975ac28cc095704aa9a2c628cad59458c5dcb198328d6b53c0e12ca63d6b2ec13ac7972a08c203b946c182ccbb09e90a0a35dc9d3255d028d4f2d65ca820ad5d45dcc081dcb75cd4d0bba6e65d6b4cc6f04e8e60bbad660c732661375ac5f1770e624c8f2ec26e3d84cd7723cab8ab8266bb8e63bad664823ca313710e49823cb709f1dc732e47d16317515764c5757756430e9e82cd770b34fc9895ab285dc4cd3f0b74c4ad1492c22c2ce87094f6349d1610e51469fabab5816b61c8704e8c62cd772fc0e62ae498c25d8c085d9223c4b953499)
(k 8 13 0x23e5497e1772ceb59762666083054f0bb1672fc5bad6488b1899a7e10a338374428f208f28d3f055c7323c2e6768a69312b4448a495720c55c8f21c9d2ece1042952324292399410a68f22740f23b84e96eb582dd1f5047d04eae655c32a16e51ad654d493b42dc16b5245b12621487264bb0a109d0a327a1645491e7698252807f21c4b9525f8368508855c45642157127412e488abac24785196353c16e25ca14ccc126c2b25b85dcb094d1dc54cc98a798728c870830ed0ee26ca32dd1f01dc7d28c534990a93b40e559c770b5a9a9b854cb5b0e3265ad6721c930b59da0b8b9a3285ad3f1f54d1672729e942c082662663d90ed3843b2614d284b705dd332fc734b75ad730a314f3e43b43c49929456454854ae253cc155cb9))
(br 156
(k 8 13 0x93264618b3165284af0b30a15ac0a12de9bb3a142b9a662aea782ca9e89d284c33042b2b99411860acae6998c326ccd0bcaae186b982b42ec995cc2942949f55d871495d426e2c243ae62f219d2953509b255573042babb94f177186524292568cd63d6b023c9964d572bcf1165055ca564c23ca481464b93642aeec582b45ca9a19aad8b0982bc830449ae619ab29492cced0ad13e0ce5f84e97215a6683c84793a5d830ca114a18f0c35dd6b4c44cc498126b597e5d85f9862e4990c317251817e61aee55c8f2bce1)
(br 171
(k 8 14 0x2b24d8bb09b2c6618ad8af0c322e4791f0c99f2bc9721592f20619f22448f6e42bc56c5290eb58b9a6e5081225848f45c23c284a508333420c6191a2e69b81747290623d6b21cb90bc8ca2e4244b091e15913d0dafe88615b5e45d1590cd5e5613c4146438cc84f84b9222c6b0ab2c58548728ca2e425c431992e2b0af27693660830c64472830d6529e7c95e5085d88f15e16f23c579ca5c9aa13230c2158b0a79aa13d13a61982508a788f053d6b604acb1615230428caf5e4b902a47330c5186e96318628d8b09b0c12e5793b42c64183b49b0cd58ca30af30ce52dc30c4c84c9022b62b2ea92a30e29a2c6e49955e4a904b93627e5dcaf17630d49064425d7945ccd0b091e53cc101dc7d28c1525191e2dc23c5195e5c88f8b711e2bcc33942a4528bb1532c2564146478a9a3ec584face1ca56c60af25c8304870a927c534bb91e619da054a9a618bb09f9524f84d95e0a52bc2a4b91862ec8f384ad)
(br 166
(br 178
(k 6 10 0x30224418672823e518ba24472952d48608c319a18619a3b84cac2728569c2bc86859d0b737470ad21ca166668284c328c53c2f2579320bb69c578a130cd50b19362bc378428af264284c3304f9)
(br 185
(k 7 11 0x17709f15e9b87c9b52661f2585791331773b5931610af39459cbc9dab590e322262262dc9721934cc1cace9675ad590bf16717e2ee57ad6142724b089f17ed385dc8764d792b419ac98b59862ec5f82f2bb8735acaf3546742e44daf2061ad6548bb28430e398c32bc09b1ccaf1a7099644a13940c8aee176cbab25091f0728f6305793b4b7)
(k 8 15 0xc89ca3840cd3e4728334e545cbc8d9abaac8c1ac29b89995d4fd770395915dc5a58732eb186083e43e5bd28473023cc1394890a33856b0b71713041822dd711ab392bc9521931860618ae56d795dc28c56d9361c8702ba40b06a795b2dce5054af2564e147c142578509760af284c311713727c5e4988194e527e5091f21c3343e47d2bcb905f9e22e426e7c96123c21d1f0acbc624425c234873e4a107c9e50ca5b54f2bcc114f2b629e56ce50c109f972304f9026972729420a32e430ce52bcb70e50e52643955901b95dcc38cd21d1f394b91871795aca92b581)))
(k 8 12 0x375650b92bc5e42bcb31727282647d17e2b4f10564a11cc2bd8f0af0b719d2f2569cab285b83e5652bd7303b4bf16eb9826d6514f22e5f8b39a729e594326b3ae64392619d6045f83b4bf45c53c664548e55942457321c14f2344e9f25b94214f10c10c489ca0cd4dc5b9f257982b585ac5fae65942cc2e4e50b334a64cf92bc10e3e42b2439dab9864d6b043ace1769bae611eb292619317161c1dac9aee43a3e2d64d445d7114f3e464c2d6449e215a4b8cd394af3040995cc8529214617228c9b2bc1492158b2f217226a5c4c147ced0166c9ade53c166b2b4e2cabba3e03e5812e4732bce52dd61)))))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 279 (0x40420008500000000000000000000000000000000, 0x20059642a00800000000000000000000000000000) :=
  (br 101
(br 171
(br 143
(k 5 8 0xe530d9b0a30688e564cb196e19328cb199e16325c5499904d8cf2a4e130d77)
(br 198
(k 7 11 0x1770b916aae8275c95c43e4da96d6045dcb8981071aeebf82de459eac8b5e0aeaeebf8575392b2c8b3a1826045657f1715cc3042a4ad08baee115bb34a275914342da434b9097972c08c99f233615e34c61ba62d6b987cb269c85add30eb64cb1ab2b385c9990ce96d3e58119d2ba6053903959d574caab250829afe9951632da644b9a5e34a63c2b54d66ce49720e51b92d56d0c78e72d472b027c83627cada2eae494b66531)
(br 203
(k 8 13 0x6f56b2feac8a69936042c6275bd326a4839d6316f30c66c5c56b53c3367383e46eb2a9783948b32628d6b5cc5f4aeb22d78b896b1753025c57d0b91d6ae82ea61993524c88604e7322a695d6bc274468c38c395d6056d13b5fd9d23c272c88604409ba7c82923c89d3759505d0409ba5b4f974c564564565fd1745ac30c8f3e42926e8f96559d16b0dd30e5745c56b5cc29e30cdd524534aeb22d79420cd8f96555905cd952d466c7189d94668b0212f32439cb95c50d0ec9f20cf0ee654dc992b88be95d4e4302caab217329e58ce725f05866ce99862d63ac5acc35ccc996369567)
(br 183
(k 7 15 0x6d8eb0db1d327cd79a5322bb86d86db561ea3acc10f93942fabb906c983184789713ebb92f0c9aee6d96b38c27c5ac1a2cd8689022d4b58b5b26bb96e39a4341924f91e9d9a65cc22e27cc79ab066c7113a63ce518f2764b89d8ce3f81f27296715c4ecfa8f919c630b508f2627296ee18bf8bb96b6bc2d6ce91e1f2302ce8a4b5e508304dd0d0b02ce8c7ada98b462721e239468d7560422ecd8d1aeec8829da32d6c7ba65ccc3)
(br 213
(k 8 13 0x1770ecac23e423d490584b8b9636d7768cd10d30c99465786981dd7f38d7745c674868cdab221abb82e6e49763c5750ba9763c4274549bab884e447a92644ce9675f59512f2ee2721ee8b89c9ce6988b8688f736ca304e4e726c9361c0e366cdb16d2fe5d4b89ce1c6bba9e29a1ce294a72fe3862a45c54b14d3c5af04e9b71b152c78aea0a9535710a72feb6a620e777c718cd8e353c3e57f0549ce294a72843725480b977db325c678ee98f2ea5385cd957643b1391396c4a78beb2a7184f98729e1396c4a79c627245ccf70d670b913e34629c68c344b91fc9717f52c5f53923cc3)
(k 7 11 0x1772e233aba829cf936218166ce4a2eb68be8c8aba5b42e4b6a620f52745fd4d2bad785654d0618a49a2bb8b6afe4687a93ace91e1b52da2b4b9069b5e3265fd614e4326caab230e5f458c619ba5b4f959c0af1caba9ba1ba6c4a7ada2720c0b0e4c9171866e838d170e319e61b3a2eeaeb5e15a0732bc5d8ae9ca2742bc4bc9b2a4dd654a1))))))
(br 181
(br 188
(k 8 14 0x16d1f42da399423025bc2e464c2e5811cc2e4bb39cb50d1068b621eac0b1a17236c385b10b1172c0a1a4286994f073b7207d36d9d58ca909d0cc9c2394ad1813266e56d1995f45f54f0c797364c2ea5c8c69a6c0ace32633ab7ac6988292b195207195e26cd11923d41492a5633848517d0a958c2ecceac2d1811a7396a2a4b90c30bbb3ab1ade6783e4db056952728ce8c9ada1a67a865d3b30c2344e97d08d5b4b939cc102b4e576c1a6305db2ec5cd390bb9ce3dc142569cadb834c60bc233a284e50bb3dd810c08e615a5484e86d2e22ecd305d9a60a9264e57cd93072b36182394f90c118653ce75d54d)
(br 183
(k 7 10 0xc08c086eac2d286eae20c314aa486945d94ab0b3a1ca2a49c8e099d1a52957715931a5f4f909d3048f0ceab23264e4675590e11b67cac28686755918153c3026e844d7506eb5ec0b3aa4942034cf96045f5b953c5c4c08ba8f98bb6757d52531)
(br 203
(k 7 13 0x1b139c71b6a695671675f4ba8382509675cd5d0ad1ba0c9b0eceada0f923d7d5245dc675932ea19eaea8219b5fc694214788ccb4a2ed9d0ccb5e1e2ce82ed997c434acc8cc9a5305c1284382ba839cbb6650d5cc17733cf132a19d6958d59d59017278a1a59d4d0428b99727394164c14d182788ed9930ddd70609e25c82c673a9a574856bd71)
(br 193
(k 7 12 0xb9604f9534ae8ce9710e56a4aeae62e66bcceac2c385c5631595cc6bc44c61a1ab0b1e19918eb985c5a56bc988a09596757f0d3b021936e469d816bd4f0e119536c2722ecf90789392bc63c6714e61836cf91af30c3775c3e43c55927217333ad991329e018c98609b62fe654e11ca1bb7a1b619d694c999e19538430e708be25e1c66795ed98608e344c3e43b9d732aa790a1b96f472831d130c9b72a7b9e3262623e5810bb5cdb32e567)
(k 8 12 0x284e73745f4f90a163c08f1b4214ee942d7aee29a64c534c9b1e33a5f4a0aeeb685c54d07c96e0ac942899cec7886836cbf285775cc0a114aa4aee534daafe2825641f2e099508d32a6985b4c11f25cb0218164c604dd159305dd19d2da5c43e41f2c390a2e43747c9a6c0b6ab381eec0a9e1595fd9d0a694f7045659d2845650d1771a961cbf8c397f58c6e4538d49c6a7a620bb0f12e5b90f56a46a433a435a531e3d4f960434e66cb95c404e9727a866d772b5c11733626e4c0b6a1ead4a720f92eed283959d66d5959d8d)))))
(br 176
(br 183
(br 93
(k 6 9 0x1c652871d773ac64cff1777ec5dcfd8f61d6067a1ae391f5dc29c5d4608f67fb962ee1ec8b8709593fc3245999e0e15dc758ff18c3ac3ad9d2dd8308b9823dd3b)
(k 8 15 0xdd0c70e52dc182898a529c2e54122ec9847d9b15964577030e5e5b930471cb18609862da5c8a52cda10599723fc45c394b72959305c96653c8faee0ff3444e46094a44c14a22c5198e1796843fc8bb265387091f0380c323d7719c1827f94e3f88b9a61cbe61915dcc988f8ac8f9435a11911916bc6459306d8bb986b198f0dd2cda181c58cd18e4b06322bb8ae8d1b5ad788b93b64c342e68dd11f5b4aebd62383fda714130ec786448f3026b5771fc4ecd3047cad2da6e5752f20dd45cc78bcb46c0821a608ae9ba9c9596460d0e51c63743365dcc314a0e566d137ac59c374a71fc69be63683acae99215a434e102ee75892e4864b624e8ce95d10d3e4564a48678c0aee649c65a830cc91727881e24689d6743e4bca1a374c16941a2305791b9324ae8052966a4b5e3c8c137571))
(br 179
(k 8 15 0x58d770b964c32a648c09f218718c1e2ca8f9b3ae78326ceb9e3723186eeb8758ce8e31b6eb87c871bae4697f1d91f2ca8654c995d182e78f715d58ccf2140c6f081d979caf60416679caf13ac9b9e1d675c3e48d32ac393e2ba5cb0604706ea721767c95e45d8717536e33a1ca2e5b961d9b0c3982574564574b93c5630a099556461cbf88b8c12ea67a720c143429cdd3e479456972c9b4231e2343057f0eb1c23264f99e16aca81cad8860b6ac9a9a193272f99a50c989f33cbb674604328d28fa6755d5e4342bc8758f961c1d63e5875d43c4182cdaf233663d876942944e86996a3c5950c1a9e1ce2ec78b0e1b564c304bb5e54d086b2a32a2e5b91953b65cca69f23425d4c19b129e9cb5a17764ca689c8f11391e229be60c15e4c3b4a0a52d42f23fc8513e67976ce8608bb39e14f25c61d391764f8d3375ab)
(k 8 14 0x384728f161c34e5386eb5e07caeeca86e98317f2ed87435ab14d1cebc830c7b8bb1af1ee2ed790728d33226959347c0eb66d990ae8da2edb7117322c9b06bb869447d936841af45d9360c39ca6af2bfa760c96c43759916a0c3977784491a12f2d885e58730485073afe306c38c191f5dc1b66887596e14a38cc70bc96a1795fc5311f61ce7215930a0aee2eec183457163c39cdc8bb886b1ea0b2610d63c4341b6d19956ac8faee0c1684d5afe0d11cebb9a733abcb4a4b85dcc3b42332c18d388f97333abbaf2ae85c82e4458c36bcdc98760c67456464a1ad587381922e4d1694c3aee8f9e2b18ae8d5bca0c96ac650bba9a0da5c5831f464ccd85c870992c18146e49925257747c6040e7215f364c6055d5e54f)))
(br 186
(br 177
(k 8 14 0x19226272c1a1791312f2d19ca3745e4c91b452571171167177524b898612f1a27bb46306a785b4e51a2a08d08a797f18e65d835e54b1493e6284394395f30449ca3745e4c91b4b88564a49f31b4b8892e48718dd02f26492e369d60b8992758ca9bafc8728638b77cc1793247292e31c6d1495c5c91e41d6648e50dd1ca509716c4564bc982b785c4b53461cebc8bca9e2f25b54103e4b72ee08f936689ce298d196f14125c6d2e22ee39c1cebcc1a2821ca39cb51b4b886205a99e36c970532e25b8688369712d4e7125c90d196a50599179305930a496a5342b25aa1a37218e39c53159284525711f4f1)
(br 179
(k 7 12 0x177605970cab221b137571177605ab16d16d2e264b721ba1e26483c5ab0f12e57106eafac0b521951e43242de6ad0d2d5b12822da1a6394dd604f903e83e9722d4f110d0693220a45a95a30ece98235214a284336d49623e8368368c128499375390c11f2154d38738b95cc8358f0b56540e563c3059b5cc3ada7674394c783cb2ac68326c68c9b4ecd8d58d0b02181714e0b26c7ada0678f26482e6324cf82cc153579)
(k 8 14 0xeb69cb9833abcb06cb83e464b06030ce529c63be61fe14e61942cdade34e19d68ca097966c5e5835fc22e33264c1a44cb3a99a92bba96b68568bb89d13174464a0d1b41772623eafa2742f27295a2626ebe60e52b47b4655cd374a10608da29a508a4a3e0e7282d387cb06bcada078a9a274b90bb9832de6e8bbb5e64ae2a78302739830619cec7ae635e1bace85dd9d63c63d730dd45c675410ce9b760c39cc1afe0e728439cbb63d7952c30c30d17195282bf866d955cc3e4342cd8f967472c63d93635795bd59)))
(br 156
(br 174
(k 7 12 0xb339c505770cf2bc39d872144e8c8833d9128427660d912ec6748d04584eda52665bc7f1f47348d2e461cb53c41791792c45089a1ea3690a04589a1ed9d274e11732de0c8962be8264a9695af0b10af17619ce993a17719c67952b385dcf69321736a4c88bb2c4b30bbb2e5bc564c8b061af5dda1284dd)
(k 8 15 0x368fa285af2f20c9aeea7917183372372ce85cb52c388b94f039daf0eed597f0e72e5876443743748d0db1c21f25bcdd6ac1c28b99e21a5c8674374c11a63dc675ab4cc18234cdd45c6454f5dc61c86839d3322ec68132e2869b520f970437b6af68c38d3774dd63d810c7b1a0cf6341af6ac1b58721422c5486d2b46743d86d2754d38436c31ec699d39c234674ad0bb99e869d660af20bbbae5fcd5a6614a2a44e86e9823851717f1a16ad870f10c39520c1b4a3ebae5fc67834ca90da152275a5176d59bad48ed8bb9d92fe1823566ebb69985ca9e1bad8b220b91b62e67595a0da274e15e57d59c22e619411955fc356ce98d0284b930605697255b2699b22bb82d59d18f02bc9f36d83030cb5675774cc0ab30ce709d0bb9fe60860b02644dd09d3851759c0c339d8f1cd30264436ee08a3356ceaee0e165d955cd59))
(br 151
(k 8 14 0x1766058703958169c605972e61861eed19411835e57f0d9a9210a2d4f71822f2c68bcb32bb8156719ee061b8a67471166728bc982b7a96b68605b10b6b020af45c75c604c8b56c39922de182c08608f130229ab8b0e1d9605952825cb7206c5ab3257d282197306c381a26e9523c5ab5c430c395170eb61d816a40b56c57d32a2dea083ac578e56541341ca53b721d65ab0ec09f20cda26428db9720ceb0e33a12ebeb56898478e712e172598c36cc7d46ada760ceb1b3067b02c182bc33df92a4c0ae6708578be98d29a29a74c5a9d61162bccf6ace35e5670152b3afa5b4d198617f5f4b6b0e16f63c6c5830b9685410d28f16a4306a58c1952b69735c4172d08679c238c69c6acceaee19d69c7392ee48bf82e5995dd4b1ab0345832eece90a1d91a2bbb46d28674e319d3856f5e563)
(br 172
(k 7 11 0x604c19930e7306322136ceaee33ac7ae60d28bbb2660ace8b85fc392ceae63c8276509cac08648c897278aba1723247283245ca964e814b6ac6993a7087ccad14272861977324790bb9920ad3248509d94272b022e63269d81ce4598d6dc39c5389964d670c79ce0eb39c8518f2e54b30579)
(br 188
(k 8 11 0xc38bbb5672461c644c3845d934ed770dbb720c12e466cbb90a1c977c6e5b72a5ab19b1b72858153c5fc19b5c47050d6ad7752d6d0a90852ec174b91871872140f2ce93a7081d64db360fa19ed899d5dcc919d06533a09a5cbb219d2742a48d284e55743842bc569922742b4509ca1760c3274e11ca10a6481724e9c239420467992fc8708e506db5633cc96c4790db0e56e46787291a1f21b6a586db6e1b6c38d30d3394af2a419e264ed9b72a439d4b1930db52d711420ff39cbb30567)
(k 7 11 0xd594f22e0a96a5870f9352c686ac30e60972dc853cc3952d4b221a130661860d4f0c1b0e5dcc36356311730eb6861d730cd98347d4f0c90c3ae6d4abac082bc7d11a073869b36a7b561af53cb3b0e58cdd1671ce66c1ce468f51ba60b7215d2144e8f514f3c40a958d4f22e66c16763cf107391a60986dc9a92e429e7251701f5b963c45de330c60ca581b6d5b62b3b363621332dc8b85c8a7b564d8cf7257732571)))))))))
(br 96
(br 156
(br 105
(k 8 12 0xbcaeaa98479795ac30c23ceb59c0cf5aced0ed1775e4eb1872ce49ae60bcadea9845d6f2d6ac8d5823cd09c535a76ade0ccb8a694ed5e5614ec2d64d8f910d1366e8478c3013e3284f95a42b164d9da3161945bc8f1d9191605a317753ceb55c2344e822cba9da0ca4e94e13a6741a9662f2156358b30f716b4cc8f0b591e0484cd670eb5e459b1e1863ac8b0910c31e45c8f98bb0a4372d58e6b1a5e4695d4ad39c20c5ac604c6ace998b58738b315327ced16731608f55c8330c13a738a993e1ce61a661676445ad5908f6040970c2cec88598b7a665ad5903b5676d4c8b0204e932a984e8bb59d7963c2cec68b5ab22ce16730c95332c08d08c394f18d59daf1675357922cf5)
(br 103
(k 7 10 0x2b250b1e186ab8db059cc3284e70f50b99771722ee4daae8686ad810deab2c885c9cf29a5658d22eb39da1da17f534569423021ea2b5c116160c7059759c2c2788db4356b0768d62e6868be9610f554cf4846852e882847a85c9ce0e70e5e9152b3b422c579)
(br 110
(k 8 12 0x4b8c30ab8ee24c9b16116b26c584af3dc177584498c0aae7694f3ac30e53dab3061915dd590599ea2b250ade13b43459ac20c360415e598c345c3023d86753c1660a76acc34bc3725987386736d930cd9a167d7f61d673fc2c2c8832ee2932348ab8af60413e518439b61ea2bceb62c2fa644348548b5bda5f58139c604af0619dd6d4535913d5671942b23d4c30bb1667b85f4b0a766d86447a84cc7b67cb5ace2b25082ea584ed67c5fcb08ce599ce4e8b3843859cff1b44a8b38f72bc564b38ceade13e7b942c09731591671eec09ea29e2d6b384cd6768422c619671672cd9739cc7)
(br 109
(k 8 14 0x174194ed19d0a11949d0a117f0ad2ece70619761ced0a2e16739cb9a6617939c348b3055c6b1949b0acb421cea695a7682b48f2ae2ae3b859cb308f1663564cd672b4e7025c30c3ace2ee6844d88b96f2cd610b0a762ce5843b8b39d6b9af22ee684284a784d94f2144a9f209b1bc59cc33ac2f2468348ca122598b9026c7b11a744513422ee3495a76b02868ce84785345c274c31812c21870285212611a5344e98617d55c4346345194d2b58153c2cec88534ad675331841b459cb0a1a2749929433a2ee26c5dd4f1d62ce7695ac08ce85dc4cd931a45ac2ec99b4e148b095918cad39c3464cd7f0bc96b5358703ada75e45e56b59d735d429a9991716b12a2945345d1532ae14d295731b45f42749314d2aea78a689d5acf9046af2759322ee55c1fc469262ae75842855d0d24c9b3b4bf)
(k 6 8 0xa10498472848b023d330d65686849d0692b2a69426182b434959284ab1610e98b55e499ace0f75e459d3354cb3)))))
(br 176
(br 188
(k 8 12 0x60421424c8f8e769c172b397327db51b104fab2325a5042b26dabfa08f8d217326c851946e41b64b8bb1a44295ae681a4d319e0af5dc264ed0bba762ce64c665775ccf936c2dc4eca309b6ac13b6ac8534c63c5dc7933ceb43461c36c5cce712e1b639cbb6dc2d653c23e39d6729eeab620e72b4d8853cad755b90eb0429b969cb99cedab261730db17337edb85cc8772d9b0c1ad6c7b8ac0a9a10d2bc2149b0af11a688c30b7b4211f435773dc057a1a468c336c13b6ac8534c2b459c3ca1a679d60d100a468ad3940db67c5a87f9a246863c8d0e21736042d4b9b263c8b5861bae6ac692b430c9d39d9d)
(k 8 13 0x16d11f12a5b48d02dc750cf235b52da7685d8535670309da8f8720a6b56738eb1a4ad02943699e788618cf3b46e83565343dd832b48f3ac3b429e3b59b061a9e1d630ced5ddab0dd04ecb73b4eb60dd932439c55c739e218139c728738d2568ce8b31766e8bf81869dade1cac1b3a1760e730c4716f176599ba8b86196f5ac1ab7e58b23e6841bae6aea0f0bfa7356f0bba9a6fc5ccbbb9ad59a10d5ace13e599bad28112b89933062de7e5916e46441a8ad21413e2e6d3bbac0b6a76ab210d18667860d732ae15e2e4b7ad62aea784d8b994a27609b43485234d105d89724c579866d8b69ca0d12344e84689d684e73e40bb9b69db0630e8f87683759d06e99286b0647c1ce7689d83acaf6758323ec98c230668c4343758345c2ae695f1073aaedc9813b4970ed157372d08374af04dc6316e6da76c191f2ed99))
(br 181
(br 188
(k 8 13 0x1772a630c7ab1e0c36e5810a9b86b981f2c096f152679ca2e62ee9d854da71ee1eee18b39160b72a6d38f763cf534c07c87ed394f1ee0869f2b393734a1ee4dd9b24c3dcaf60421a3dcf90362d2a1ab1aee9d8bb95304397230d671130b73e5a70b70853b50d5ccdb05b95636c16a53dc314f22cc318b1b615aba9a608d6744ec5ca9a0af2762e4ab64c6108b0a10b933cab05cb1e172ba82e57564cd29a60b964cdb2142e47c864d677a43d42ac2e98f2e44cc38869b1e22d1369ca795218632e63cba97204a8ba6984a8b3b8663cba972d38f72ece7)
(k 8 16 0xe712a2b411a6b4649e2b6815a73972beb7266418e29a6d83c45d3c260cb782133c31e569331ea698b6839d9335eda95216d54cc196f325b90e514f16d1743dc26ea797e1a25291a2de4cc2ec9506129434485434db14d0688b92358d39cf9039d8b54d9960430c39ca786e9b56bc1cedaace25e30cc908698618e0a130dbf3b41ec6188d08d3b4db1a62da6f42d4ed39cb96e41ce548cbaaeccae217162c18137455cc0b1ac58dc8dcbc20e72ed710c6b4e3dd8159db50604850892ed730851752ed9718b2feb7b8219e5ccbf8728789995fc8f0deb2e34a66d8d056b1a60db959c37a08b2ea5d8921ba64b2e1b66958d0f49ce316df86eaa6dc81ce2e8f72ed9980464c5d85d4d29b664c3dcbb65c2b44e8dd5bdc117533214a664bab4e2d414a2fc8d099b5e568dd3dd8167559))
(br 171
(k 8 15 0x5cc3c45cadadc84c97566465c1a15b5cf16d61c0ed33cf117d2a6479921d611a30c8b8c9a9e16d66ca69da6d830ced33c54c548e734cb96e406891e46b3a08f2341a246bf208d2e5b95b433c14a689b6869f22ee6fccb83b56d685996046d421a4bd916ac33d9708f99e23c21a7886d91e64830ced0c30b6ace21a469da6d8739a65cb7230205c9da8691f78c2e6e6a0110d604a58ee0869753b4cf0c33743b4d36bd995c46746e823daf2b4302b398b11f6fc08b30ce70c91532e4cf1b60bb91ed78bba3edfb2235e17f3226da3e1758058b734ed0b786191ec88bb8b797730d8b0699ce18d5c4c096f30d6745d59)
(br 151
(k 7 12 0xdd5f4b6858cb69ce5cb7216d58d9901dadc99952d6d0f90cf4345cd8b54c1ce33c22e67952325b91f2b3b020dd0e72e43ac6e992dc814b30cdd0b939d636657102e4a11ea192192baa295cccf0b6b023d42da7758133ceb01c4691522e4931ee05d4c36ac5c5932e6b396308b1f22a45caa66785596d11a3b4d139d79)
(br 172
(k 8 11 0x30217f635b517707397769cbfacec885fd7138211f5ccbbb22df8bf9750e991f5cd917341817046059d5dcc88b1afe0c9b227397f0ceb4a6457759d170c097e1ca5285dcd3b0237a17615ae996647d910639ce0bf5dcdb1a6ceae699864cc89af0af4dd77036d331332159306da6e1d52b4ce8c233a42b0213764c44c7cb4e5dae60db1ce1a72849708f3765fcbb6dc1b64f82bce745c4c8388bf29d9359c28c29d930eb1b618f64ce727c5fcf752d79)
(k 8 13 0x5b45f45f5632da5c85cd9117330e2a653cb909dae631ea9992b6b0214f0c2234e70d33d439c639ba16347c53cc3aceb680c0ada76b366d8b68a791a7397218f0c222e5198664ae21871876e4c18a7b2eb69f20dc92a738f50bb94669c7f430e76a1a1a6186394758e71e45c87599256aeaa98fc8db17f2ec1cedd97f52c39c33df30e7284dd854cbb17344da701d6dcaa644da723c67c30ccf5fdb70e70d31d6394990679ce8b87282accf39ca70bbae61726d42e4ad39c63cf53b59359c29e5b86db0e29ecf8b3851aa667cc39761ce31e31ebaaa633a6e56729edb834c7697f4ec63c66c9919b29d6705d93633d5329ec983826e58f2fea98e989b37219b1426d8ba3826e42ebca193705f553d81064c9f1ee739b905195e39d9d1976054b5b579)))))))
(br 91
(br 171
(br 105
(k 8 14 0x1526eb361a33820ed344a3172448549ba1da6782d4890b51da67b7e19edaaee0d12bc7a82bc688f22a47313a17e2ec53830c448f92ec5dccf1ad8b0930b96e42e4811772245b4f923c66c2a42048919ebba3e1c3374c989113a0f92e4851712da548bb4c5a102c218aeee48b09d5244564565dd31ec982b57d2e2548e59771771dc5dccf0549ba3e462ccf7b45cc565776942bc585dd31ec99761ba11e63c86aee336b9a72d584e41eecd93b0f75ddd90b90b923c539ce0a72e4acb027585fc8f0c8ab2bb83c83dd771398148f3ac6647aa624489885a8ed5dc5899e10a2a45d9392b210a1b95b5bb2b2c09f2c687a8470f52541e4c90b6a920bb90a708f52253102c4bb95216b1dc9d3842d64e9ea13a619ba2e60b55dc9d8c59937bc8f0e09af66cc582d57768cb9b027583acb10bf5dccf09d14f2d63b8302c6972428c786058b5acf53e56f)
(k 8 15 0xc919e758988e505799216b2ec5f93a394dd07097e3164c4c93ac1da6e8d111f0eb27c7c9726d85c4b5a5e0dd524b11911d90549dacc86e8ed525af5dc3ac2bcd105d49363cbb96a15eb59f2679460c91a733ceb05799e15217e2e4e536c8304e8bf37462c989921da3ac3ac09b284e11d63cb321d65782d4f9075a92549ca678664729062ee2349b36ca364c1362bd950af1360f962d8d5ac5fc5f91f5dc0b56ac575993847697639c146bb9d615d20c3e4a319915d1da3458d0529a2d5aee2ba09b2bcd166c4c44dccf176136cbad66dae609707096ac98294bf2a4cf0c58bb91e65cc905f96a679d60d2ab268873b162d6989b6b181ca5497747c1c23c87093a1123b47c95250815a728d60ad3847291e57831a6ac5d8d6578c79265ccb19d608f0d62edab09b11619b276478fe2ed9717f0bb29c5fc53b5627200c768728eb2e5975cc32e694971972a56339cc3))
(br 176
(br 143
(k 6 9 0x873956f0f758c1ca6d869cdb1ce59b260bc9cad397f0db306a78c7ac6a68b18e51ce0ce26cdb0409c21a27685c96669aee0e15dccf)
(br 188
(k 7 12 0x30619eb581a6679c21f26d86d96f2c675833ce11ca0cf4dceb24d730b300c921cd29326859b5bc34c11e698c926434da11b6bb9d69d82d42b48690a67815a4289d384db053d4d324324ad14f2ba5c9d61f21812e54d2ba7295e15a1ca5c8970b90b93943565c9b615a2e4d33ac58cb309d0c09a25a83456b6742e54d3e4e7)
(k 8 14 0x2ec2bc3265da76bb843464d8b39d4f1a52ba07bb4a575af2cc1876fd936741ce7b8a499ec5ac61a6166ed8c9b6268c136ce9930bb0d29373b5930c594630da34ed7717717733c3e4e719530e9bae613939c5ddaf17762d4f1af1af63c63d8b073aee316bf863ced33a62c856941b65793b1ce31630839ced33a62c8564d636ac5ac2ec768db1d6187674d7926b98728eb2e223c2d6df86e9761ca2d6394dd0cf1b6298b59763588f67420c3946d8a79d63588f62c8695e1660b55dd0d0bb9b6298bf977177674bb0db62d3b60c19e3b5931f20bf28c598d33ac122c585ad590e128d9d07595a3b45dd6d0eb0599d676b5e034ccf2b44e9c2ce90a1871663b4d6b5e34616b5dcd0b1e0db3ad87674775241a7394b30394b334c524db5dc34c3dc9d1ca6e8c98728619ba1866490e1da3624e86496ad284e8f72eceb4ed6f)))
(br 156
(k 7 11 0x2f25f5490d33d408713a6eaea2de62d7d2f21f23025d4dd53c2ea635c11976bc36c67af2a6ad62ee18f18b0cb8bf3859d5dd335cc65cd78cba1a2e660cc098d5fc1eac68ed18113a6eb16b5876861a7619d13a6e9420b934c34c9d3d56f56433a2542d44a99d3ac679c23166a45cd9d173173674990b9b3a5087057309b6749d16b060c6719ece8ee0d319cb58cf6bca9374384166698b599e5c87089916b2a4dd3d55d)
(br 166
(br 172
(k 7 14 0x3020ed64c384728cd8c0b26c8a66bb85d4bb3820e56755d0db1da1816ace11cabc8336cbaba0e560465d935e53b01363e4db1ce578e51a6bb8708e50c717730ce70384af1cae48bab026db2e1bd694c9b1e99ae618f3265d432eaeb3ab9ac632e33a60c725975cc6357f02e4c739c44cdb05c8c972432472b027c8324729f25dccf5e56b)
(k 8 13 0x6987aa2e306306c697553c0e119ca930d631b92ea5f4c18dcb1ab583b4c392f1834cd7311f0dca1a47dbf19321c1ced49b92854f035a4cae6d48ce8b9b5264aba2da1f2bf830e7c9b63dd8303954f4c41ca7cb3ac6ad6c0873834c76b260b3395335dc15225c5d193306394f904287c9cac9b82142dba9e0f503949b66cc1b0247d4f0e50cf2acd1836d3b60c1cecda66bb833caf1a6172c382659d3957357439c39c302709b63d8274764c98bb214266c09932a4d30b99812e4db3e41ca588579f25dccf5ad790509c20cf31c294e10c09a62ba1a62e90d2f27090a057b927093a5c88f8af0bc9d62ee4ccba9da4283acaf274c9061a3e2747a88f9da23e4cc374af06e95eec9920b59ba1ea2bcc94c453d1f0419da29e5ace76bda90b194f47c2d66e8768dd39daf6e45cc47cd5a9e5ad792a571))
(k 6 9 0x374a30c32f27387683859365cb799e073b160e12a59d5b4374738b7aea2e639d6d4c40739523258b6c4baae20ad38419e709ea5cc344e75e563)))))
(br 151
(br 86
(br 100
(k 7 11 0xb30081214af28ce116304349b28c793b4cf1810bc8d15dca690a1793849d022c853d43027a82d67bb02428e26384996a19e2c62c6fa8762c65195271824ccf0c1946578a997710e4dcc30baa921671e462d75604ed09891335e29ab0b02664146ab953525870f5292292ec8146459ea5248f19d2de59d970584a367452c534775b5815e4eb)
(br 104
(k 6 10 0x679611612de2dad08b08c9ade34658438d576859d07399e3e88f1a10bbadeb09532cd490a48548519c65782ac618f22a4e733c0a32bce305cc9b214e72cd79)
(br 110
(k 7 10 0x18e4c96166430eb38734af11767467567073b0e59ac22e662c599675f416b59caf0b339c59c4c859cc730ca15d53916b0bb0e8b3a18650aa665c3927459d1936e56f5d4342f686856f674342b7966b0861d9d0b317630d97057a2e3b5a15b549)
(k 8 13 0x2e6578ab13714e518509630449fe2942a4872bce302148f3b45a8bca921162640c24c96a579d60ab93e2a42a5770b1952a68b33b416a2da634a94c42f254a9a0833e22e4a929a738549490a939c4e44589f152579d670839cb90549261122ae5495ecc814b2bce35dc55cb096d2de75a92729860a48712c4f50b91952a6634d0858c831795d54d3b4e70618b352464cd59a11c4e531c282bc848a920af1acb905c96a10e30c519523dc5b430cb589210218d59c494e44485a9720488ca619525782d4b90739675e4a958ce1149122146524a90b3b022cebc8ab96d664790214815240922e44496a3382ce73a720c31d673af2063205491e575018e3c8a939d7958ced054d7d1862faca8385772a67696b52416d6059917d524a9394cf))))
(br 81
(br 103
(k 8 12 0x1920a73741f57d2c41e43b48b16d394a90ba9a21c68b94a1753b40c962db95b426c32e458bcac6708cb9773b5730eb09b62c26d0d0b11f43e464a62ab90a1572d4324bf0b519253830d570c3524dd24c5e4a9865d4b5b41da5bd6b0b7b4e3dd5360429c5359714d4dc2f2b1aeeb98538910c916d62c2fd772c67082eaa49da4d878986ab94213931c6e83888534429a2247910a6485f47110a2f2a69627a817cbf8a70e489129d9752c2f2d59735842da5081bac98a74dc7a8fa5e4b0ad60d1b3a9b85e5370c914b3e4bcaeebfac605ac5709c30c6765c62c5ad9318b73c64dbf04c56b74c214cab960577bdbf65ca755caf)
(k 8 14 0x598598aaa498e0a15e45b53114a262534bf3843b4538524c70a72bcc304c95e5f9ba0d103b8a129cdd2ec1baa987aac6639ee0a15ac58c578539ba5f829d6f35e17ebb8728b595e052896bb91315ef5856057932708a6962292528b196b0a93d41c239499152c085ad9316b5dd4981c471530bc9eab1b9e63855d3115716158d17181157584ed0b09ba4c4c186e9312aecbad62c61ea598baa9abc9920dd29429252aae14a2cc6e95e689c60b195e1daab8dd2fc3840872749f097254dd30c1b44e85b4be8da2740872cc6d1ba17e4eb0e4c8b684a93a5a82d48b0bf26e2386e92e21cc31610428f523d8b0f55e460465d492cced324eb))
(br 76
(k 8 14 0x2cc2de598a131c28458cab18715e2acbf3842de5985997e14b272579866e86e9790dd524d10344dd2cc5d9ee1992722faa49863446485785f857986ab86749d52416d604a498e32468b265285bc7698e344156362f9a92584b387aac6bb8768d10b911264b2659813a7098631c152cb85f46d7b45f5ab17264a620beace604cb8ed0a95e4c90a9b026384e5672ee45c6ad7915782c1c2578578a52a472b4627c394b930d4d0a58b396b4e45f8d12bc2de3854931c17e31cfa876549ba71858cc394914d2bc2bcdd2fc2bc2de438b93d41724985a8b32bce505a8bf2bce10578761ca449ba6182bc11e498af68cc306ad7552416645b02768b69a92c217d1b42dadc89b1f42cced60455ca9a92c38a481eea99667a85b5f52bd79324eb)
(br 66
(k 8 15 0x1491162bcbb1630b52bce314d1da7582acaf0578ab20ca997629421a458530af38c2da6ac8b17958ced2a4292458af1563ac1ab59ca997314ea69c211a534f52c45242a6598eb3e45e4e110d1495b4ed2d43e4bc9390f11c28696d0a595e1c245858c719e28ba9a5c99e05aaf20b1966769522e4e710d29a09d5e45c9ea0b32a4ed38c274a6821abc8f22e42bca933c524a5022d5339c1796ac835cc275492ec2c6418535531531cc1932723c99e41b9e2a64d9567098e0a96a4302739f21c61532cce75e45e433c64ce71f56d03e42a5792cce71790a5524e32340a92cd490a95e4ed344604ab82bcc382e5315e4b53ac2c22d65e57538c758da1c21972f271a2ea685d4a49c64e85e54d16616a2ec5f8a996675829ad591658c09b27c598fa0bf3ad6d5d4cf3b4c9)
(k 7 12 0x1572927583b4a916a7187885dced2d42965781a4a50b09da58a920a68fe739727282753129a29a738738af3ace130c0f21ea9c8c08599ea5485b44e94a1da59a9271815238a622a61da2389b53458ca58f71c6599ce638292528d58a4aee5346f0bb13a2d48938c2bc5245849315e5a810e4dc7916a3e8a98da274c305ab022a6a49da759922922925597508d065ce75d41da738e2c996615e3d43b5495dc0b52cce73e4d1)))))
(br 156
(br 86
(br 110
(k 8 13 0xb59ea2bcd2b025d5ed03c8912bcc886acaf584bab9a2aebe85d55304caeeac836cbf07394e5d8c761c564b08b093a2a51708b18e2ae14655c5f14e29abf8f20acafe4d93a61b3a18f604ba97d0c70c22ae1bce0b62ce8be8da1762342896f07ab62264d324461c69981187322be9520af2fc638c38998e0ad63097630e1ed39d753b430c7aade18e30c9f06d4ceb027a8b595e0c35bcd5aae6988e0c78c3b42152d2b021b9342e0aeaf68dc9a52eaa68c08ba8a94cc306578e745c19b584bab72c3b3a36268445ccf1836e445c99b22be8d6b3831c5489d3b459cb7a2e073ae6ac818e6ad491ceba96f54c67433eceab233aba97d59d33028cbfaeaa98c986846f5fd670baadeb0b0e59861c30da559c6758119d0b59736645ccc88da3222e65ad99245cd56413261826630d59162e69761225344e8a69cd1596747119726cc75d4a1)
(br 112
(k 8 13 0x2c217363c584acaee1eeb78d60c32bc2a4d359c58430c450ab97e2d85f90e4785c815e172428a9635670b90bb27454af23acd309f0698ba548578f63ac59c5acb3af23698630213ebc8bc9721421673dc7b24416717cd32a43dc1863484ec7b1864c95e3697ea685044c95e2e43dc244af2fca50578ae2042bc6d16a0a45aca9030c911792a4d3209172282248a92bc10a1265489134c186bf96b2bc4759c2a42a4ce8fe05e5fd2e48508108112491093292549a63dc14d5e56b1831835fc45d9303bb1ab5ace578d61ee05359d564490c32a4af284cf)
(k 8 12 0xe70b595249826c0e226d7513361d4d1670bb54cb339cc705d8c389d2a54d0504bb3323c82ce5d8f2ba9d66d86182a4c30bf91e0b15ad7926c44a9a1ce0bb54c9b2cc1ce588618f21ce1e44c8892d4634b996f07759ca93acd3059ce7292c08b3af2112244548b594910d55c796642e439c910759ce524670b38b396b5e4e72923caea1121463c8b38a6aae5484998617f2d655c790b9aae5aca926cd333c2a45342a4b31c66382ec44a9a152758ac84cce759cb334c1791e59918d1123026345acb3af23c831d81244d333c6b40c897959d4d34c29c34d670b38f2bc99e3583ac22d4d34c8f2e4f5)))
(br 81
(br 110
(k 7 12 0x4f8cf0548f61524f98e19e2665d85749f31c14e4985395e6182fc698c761c31c5d8cf57424c61cbb9572bcc31ad9d0b59762fc5842944c97e2d65d8c34ec60c266c0ad65d455d7324c29eb095e8686d8cf029cf72ec5f85d8bf1353b09d176152639ea18633c29eb0a1a18633c7d2bd8b15906bd770b6ba8f554c176bb9973b42eaa996161c1a69daba5985895d0db1fe618718cf15d3dcbb09904cb06132b784c842a98604e116f3fcc331ca1)
(k 8 13 0x524d599933c2cc30c5dceb0d4574891812f23e9a605390a05ad9329a3e94e5780b36755d234112c88fa5099e04da9a14e7589d966699da5882ea2ae579e21267699e2ee10a0b326c4d3b4d32d415743413221a52a9a4d855c8f166769b634cb9017ebb9875cd4d0d327431c33ca70b2c580bf5dd3b2e6ae813a239a6b5816a239da53465cce973574eb0a716212a548254a91accf5e419d5fc4ec35ec0ad6bca9a16210a5c8b509d957574a692a758524c72948f014f018c62c4cf0bc98e33a42861d7925425431d9d2754d284e1))
(br 71
(k 7 11 0x2ec294ff057a9a7189d87baa67582ccf11772d415ea6815e4a96a759c261809d284bb02ee9d9571b4af2fce105288d6ac2bac384695e9d857aae13a76809aab9d6294e12e4db0a905a8c32942e54d0bf8b959c26676aa6599ce1812e4db04eb3a604534534db294e131c04d2ecf90891d62ce5985d97f1f23ace12a42242cc224eb1347085dd3b16f166a98e11592fa664ba93304d634e73e4b50559660852ac244428ba2f246a9a13a3ace12e4d3)
(k 8 11 0x1571ea31c1767b8e30578d6758508a531c0da5789d1d6619c20c7186052a9a5797e708274e10552ea1665348685991a579e25c9b60b31163c83593b0e30db19d5713b0c09b6cfafe5acaf02346709db42459d61162cc2cc8996b1b408d60d9316b4cc9d2bc0d25249d1732bca92fc186bb85113e1da2bc2fece89f0d4bda36942c09730b3524c737416abb8588790e10bf3b4a916a7584ec5a859d811532eca93b4b30b53e431c57835854c9f1f4b10bb8ce14cb306394e11a13e3e9622bc11ab78c72cc91046ba65ac9d0ce9d32de6855d0e18f25ad7d062d6b4ccd583d5b52fa6756f604a9374d3))))
(br 86
(br 171
(br 172
(k 8 13 0x1cabb831a3ca1a6784891f374302645b509d2c6d28a69910c8aeeecb1a0c091e4348fb6a2c2d28c8b1adf8c69a10eb2141e4458679a64883acbbbb25ab9a7684f8c88cf30c5bcc8afe1a139c61aea0c59c634daf34a326c8aee8b8738db0d30f72ec1ee39cbb0bb34c91030c71b02ce9ca0b9b92ce93a6e88b8b7b1e061942d08d9b26738d799354ccf16f0e5192ce854d751535bc8f0ec9da8686055317366d673ad950bb9376745dd8b167634374a699365d6b)
(br 164
(k 8 11 0x19911f654ed0b799330e2ded7aeece85aca59c937435e61d771315aca585acdd0f7345c9675811951972de5091f1c51c9654dcbda1d616f6bc8fb9a768cb8b78528cf3445bcc9744dcb3aba85d98f0709861b61dcc966c18f7144c4ceba2d591f5dc1ab66db13321ab66d9d64c34461839471986dc83726d97e2962a4c366da15b42ead585f9af3260dd2742febb9c6d5830d771ca34e68b42ce833c5bc649d6d785bce56747d02959d0d10d1675a1072aead5aee0b798672854d8722454ca33ac8f06e9a614a1a230cdd36c654cf47d7d)
(k 8 13 0x5ccc6832ee4833ab7b92c89926657505dd913242967286c4b503bb3a3c992dc8152634e11bad88bbb3accada29a07699e375b53220c36856d73c394758dd61c5ace787a94d34cba810a699873ac678ed0769b626e4c4a698672b725c8be99d16d2e4764ce952cc834cb69777240c6758519ee13e1b69885399e698518989a65d5b95bc1626783459b36c36cc365cc960434c618b699d2241b6758cf1a123eb69720619d63dc33cd35dc19e69b720db5dd1f13b0cf186c7814ac99b6cd8694c7b8a32aec9995ddab32561)))
(br 172
(k 8 14 0xbc9c25c85dd793240ab5dc2e58f34c3b4cf0674575dc5ccc793e648694c97844902ec893840eb2bd77324634ce81eebb992bcb921910e35e4c9784610645770d32eab9a66192b58699dac08324a30d32e43242eca31612f25c8648384bb5fc2eca3784490c705d9867085e47b9b638c759923093a11e5e452c49063b3a2f24b863873b92c98c204ecc3264184b95e4674c18ceb1ab5b02728b082ec7296b67573064b1e0c99cea59375dc69c36c73b26b9873873b262ed6b5e40e75e4ed0a517728c6998e30c2f2c799d3241ca638c91442ea5e59331ae8bf21d62fe769b91b563c0d33b5b567cba9a1052ced5e58d78427672830ceb32431abc93b3b42eab9a660648e5326bcb8a1cace8dc99d6356b6047905dcbfa2e176b5b9a0d33dc9919d39428430d731815ace105dda5644755811733aa735753b491)
(br 188
(k 8 14 0x738790cf0bb0cf214549a65c86984c8310d31249d153023eba936638bb36c59c30ca9aea678c08bf8cf2ecd31e431c6d833c6dace5b5ab30e17f30c598cf0773acd32a4ed0991c92e46045d829d810c09ee3097e0617242da61e1d604b92145acd78770b59864e859cc319ed58604bf61c1777245dc775b419e1dd771ceb586d99359cd32a4e10998736046d8ed0772760c994625d612bceb05793e14f0f66d8698579b6b5b360db2667b8d30db1d657aee11631c3ac709ee175604d354c850eb12e1c63ad930b9acea593a15334c17754d6d6ac2745acd30a41da698e36bc13e3b41b4e134c28ceb1dca932460452cc31a61626382a67393634c12ed38f733c53ca59863c84984695e52c30e5dd8134c2bcc72641e452c4bb920f21a11e45d604b90c0b4e153296df8bb90e19e3bada0db47c738698ee18634daf59c0e7604c30e133d6b2a4e5)
(k 7 9 0x19730e1da61cb314f47d6d19108fada262b5b02066d8153d1f584644b6829e8fada5ad8108f9cab0b725c8ba96d3220f2dc861d730c311f54c2e6d59976e56d2d6c082bdc93561da8f830cc19d63c8c18b5ae67649d584c9))))
(br 188
(k 8 18 0x4a8709620ba9da6d8d32e41727686d8399c23ac9532415e19e7585f9c21533d4e3006f27c5f32e598498c78bef08920e11d65f8c215e34c37236ee2b3654d6d6046d0d32ea769921c217538cc90b334c324cf2c422e574248708f22ee45d8134c2bcbb861ce154c604f936cb92141da5c86d8e313b3acc916b14b142c78255770d364c284bb4ec36a29dcf086972d583c83c94e21a5cbf2b99c24e819e76833c853856d0cf22c0508da638eb3842ac7c9b6c3833c9d8b58a7aa663b4e27654d8722e1810ea1f4ed11a30219eb5c1616b07a63c6b0ea4aaee6995202cd5d34c6796211f0b10ea3b44ebf23c81e45d09a09ab6b025c81ac5c98e0f2679420b59262cc5f8ba033dbf0fec0aba19eb58ca29e0f430c650a12356d2a4e5)
(br 172
(k 7 11 0x4d9862641da574cf18e5085283b581284284e50bf1862665286387699e5092229607931c5f8122ce93261aba0f7244674792ec9d3741861865ad0d0c323c9d14a31a64448872b02509c21812ccd791f07a23e768cb8b9b525d4ce85759d6047903b4b32142fc5989b294f104d8c8bc2248645b51f96746119d1e49d32421a6182ad7738c2ae4f8e98c0b8247d7709314247cc31f26d83e48534cb9)
(br 176
(k 6 10 0xc09a623e2cce50c309b986498af3741ee9d8868b32bc1913dd817643ac57b520c32bc9db5647cc9034cd7a765991f2e433a0f75ad8160cf9)
(br 184
(k 7 9 0x186d784f9ba0b111f27cdd061a3e29ed79dad484e8e31a615e2e655c9f0d494247cc30a55dcdb2e422e678b58c8a2e6fc33c3d5170ae99edfb5258853c69a2e36d9b0eb0a934cc30c88b36bc988678db47c1753b461b5e4c43b4b999147dd95dcc9)
(k 8 14 0x1862e5c9644b9832ed89923e5751a905ca2e1773e45c986c688b8bb986beac617755c5ddb115745cc3ada35237231e6a5751b95f5971b96356b0b59a61d634c3b44f98e1a6186439a5244dd0a11da34c47cc33945ac61c29ed598737447ce55b415361cdd016b4ccd31b6bfb0e76861d5d2d6186b69cad49521c616d684709b61915dcab9a62d60728fe2af018af36c69adadc80f26d9da2d61dab69cad49721972fa5cd6d0a50a9ada714850be9a654b2216b3dcd590d1bace8ab8ceaba5add916b18f30e30ed591f18f0db66c61b2eb6b720e35b44ccf511f069aba7a8da2d65b4ed0eb11f3b47906dd6d6ac3ad872a5a932430eb9957055da365c55d875b41eec183959d6356b3e581)))))))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 279 (0x40020008500010000000000000000000000000000, 0x20459642a00800000000000000000000000000000) :=
  (br 182
(br 151
(br 188
(k 8 16 0x18f38cc19535a431c0e322c773ad870cf1d6b18688a68a6862e48648d16c4c09ee2d216b2e44c8c90811322e264886e4819e86972264648ee07b0b933c8b1325595e0eb214ce8ad0ad0f919d33d630a68da3e58719c60c6dcc3a9a18658c518b90ad1532c642ad236ea68f63e42345688113675818b55d0d0d658c8533c8b07f86f2341021bc8d53438c535bd2c62c63b86795642830d572c6382148772b4af2a466418e33839c7b22ca907685d97e325c90bb0ad324773ac664604b905794664862d631165499e132354f92d42b46a8c5b0e1692ec75983069192719ee15232438c618077043e58d0a68d23e46494657875855cc699e1967cad634563334714ce85950d3322e263c1968697155dc510d332cea6210d6e4142458dca1a428b88469a2388659673020868e2dcaaee2828c28cc916edb9a1674282b58b7354cf07396a2ec265c90b890a264773ac52c7b8418c3065cab52ca32bc28d8753479)
(br 180
(k 7 11 0x548c905499639cb71831aa714302c193b68416316363da1674584d0a1a30647b7e6887b8c7b2e2c26c458419a64b62dc8b3b8ac18618e31932c6ce8a596343419a294c92c6478176c79ce32d676851718f32e2ce2cedbb06c383166ccb70dcb4ac7b0619618f59ce765d41)
(br 164
(k 7 11 0x54856bda71466434256bda15a5bdc50c7b427b434254b8ae99421a12a4326b59ad3da5688b8d0ad6e2a620a968432661c4316b30e55b3206ead6152dc94b6840dd5acdc94b684ad7b43447281a2e495a54872ade1a53c22a56b65dc51651a51a572438d996856162c6843959311e05a98f6f48b1533dc64caf45c372728bb9ee15728cdc94b6841ca54999595a31a11995dcc78cbb366956b0b786e9975ace313116f5dcc361d9d)
(k 8 13 0x30d736c41e958ca96442ee6881e5a10af6b58b21ab086858b35a435810c087ab2236265d7362d710d0ae25845358116b2c229ac08c590d5c5730a6961714d085a8a95c5912e42b41cec582eace758c196716758d3f09fb4a52c60d675dc34234ab38b3b8a42ae20c79c659438d674fd810ce9b16b41e561086a7ec08c08b390a1bd32e6858b6c4b0ae26482a4e31ee1c69f8548d0942152b390d33c0739522e8d0ac2c586c47759ceb0b516b214395b10c21e5312e5b902858316b5cca997639c0f528d6b0bb0b528cb733c2c25f8cf066b1ea08c085bb7216a66b0e758458468b92bc284b39ca15e167634e520c2bcc38a69ca296c19461cd61d7305b8d12d6f19a158ccb3e46842d4990875dc31ecb9aa11231ee899767459cc5833c659f22e4d55c4c08b9866aee6342fe4c8e5089335a10694af5dc34ab293b1a539da162c1732ec324cd5dd9d58599))))
(br 106
(k 8 14 0x1a50d8ae25dad65844cc23eb88f23942d6584e52b405a87934d712045d724372b5814e4699a2d65ab621c9674d88d88d98b70b1b3ac7b92bf834a48b723262ee669a5099142c6b92326091234bb0cb335b15ad410be96b04699a1425ac12d8862ccd1572d5c95c40264cb1e48f04ecd323d8b6c5613e4342ab97d0bb0893356b0cd0da2bc22e66b420cd3e45cad616a16a3347ab62bfae21655ac478e718f4ec5ac63d651a531ebbb3a47d616641f25a8cd0b9262382a68334f90c99caa6b621ee2bc16a7c9315fc56c9885a9f2b5856a9ae48c20689561423b8d0b62142e4850aae0d1172358a15accf0b88e56c42845cb92a68f23424c42845c99e1a6394669f219e19a7cafe0f22eec98cd33619ad2ad6ccaf230e3e46748f0a09872bc61d8332e6856707295a1ca5caf21ce1ea53c51aee0f967541047b3a59c3e4c799d5e54d1792c69dafe14163cbb8bb91e2824ed8b58569)
(br 101
(br 176
(k 5 7 0x192428e508914a112618ab94e6680f2b494a1ba66499192868669411830d35dd4f14d61d1f)
(br 181
(k 8 14 0x2a5b1058ca96c5412e21836c4a08c39c121a59d817a46045c99d14128419ac79734c5c90af0648f25d8d88d88e26683623899a2e40d36955b059caf1a6d28b3b1ebb952a09710b39322ce785a104359b1f2e2ab6c0b7203d5675c5b10c398f56cb198167599063ca939c2ed771c93322a5a12ca38a052952468b18d2aca14acb99ace91e1b92ca3430095a1ca65dc50d0c422646855d674a15242aee28669b739266421434c5f2a59d1572cad8872839c989a606d2b4e57140f63325fa62ceab60e215e1527295a14158c2eec68559465790a6781a6469323940e24699a7c82eee4b1e19d725930abaeebe864ce518134d9b53579)
(br 171
(k 7 14 0x6987c95e388d0b620992e25241a62e8f93c20cf2bc69b92bcb8a33215e34d4906d97e5fd796743243329897968423cdb6c577066b3a59c33c334f95e57d19906dd775e4770729327caca0e772463cf91a10bbb42758362605b96846d9f2bca7606dae2604f91a118f0c8986bbb6e0e52642963389b30cdb5e54d)
(k 8 13 0x1770295715dc2845c51f53c6197230e1526c411266b92a0860d630cd725713027c8c782eca914abb839ccdafe26630d7752c63d6318f052952d28bb0b914e31c4cc73aee218528bb98f3ea224a917458c2eea08c37cc186b1b4a55a3e0af1a536d411861776ac186bba3ea791e34a1761b43fc5295e34a6da8236ec38bba9eb3ad213334c57850869869bd22e819e3797711c59cf4a623b95a3020ee4583b95e2ee6991a02c8ee1765c91a3c8c89b137a17617673bd21977cc1a62e8bb8ee5d87389dbe61ce5d9728681dc45b562ce5dcaf0bb0da69b8214b6c4296de8bbb56e4ae2428ce8d3ae23921ddc130e2660f96adc1146578d333423c59dc319d65c18f39c26577724302469f219a2a429d812aca139579))))
(br 91
(br 176
(k 8 12 0x344cd0e52640f2294cd3e42956919210e332d28b490a16b664bb0738db56d870d30995cce38215a510e5faee0bb4ecb2ade165334294990cd3e4b48c94343e434dd7149332d587c9ca068a76bbad247b3a0db4ec61ce385a84d8893357f2bc1f25a9ce2ee6e4724c91815245056921433414abb869a7e9d85c829c91302a490a0b9174e716419a578729323e4b48c9434172698c994a4fc758f901a2bbb565bcc1a76b491ec585347b0264e536c33c33448912699da2d25954f02bc8914a395695051f)
(k 8 12 0x23c3e5790c310a1f2d8ae210d6e40ee75af29d8f2971171324cc82b4eb0a933d791221327caca07c9ee2ec67b1638a6759716518663c685a515b1a12b67cb7619d3e5c9604435710bb0bb33c1f22eeff99a2eee487cb26698619ce988594cf05097d2d4669f2bcad61776c46b5810cd099aee42ae21a55dcb58c30a51771ce42ae20e71868f821573435812e40c08ba549ba141302db8af334f90548398a9284e50284650e51840de328611dc2e9525686050d1c95c40d31dceb0a09a667952428d88a915a66af22662ee6748f14f06994f21436c6719e5486686795272a3e276326302dba9ebc8266194a937429c1cea797242853d412950d5a54d))
(br 86
(k 8 12 0x34410a688a92e43027285953f2a5b90d0ad66045943251f5859902a5a16742957d05f577326ceaa62ee3da509311772faf9873b921a12846853165d6b524292e497d1810d18ee75a761c939c2a4e4aeeb58394b296b4c5b10cf0a93ac395a10c8952594b58e54c59d5e44c436847c98bd25481cee08e52c28f829ca59ca2d630ca94c4b9061cbb2a430cc08a086da6629d930bb9b629c2a472986152a0afe8f836ca90c3172728a08e56741525cb82478704728e08cb9836c4a95046dd871770619527a8e753d675a40cf2bc6997233419a4f8991b422c698578d37241a6518ee2ae30255c730d31ddc10679a615e0cf39cab9a6e4857855ccf34c777a4a91c90cd5a430d810cf0611021a5c92a436c990693025c8698438772a44c8c097207b8d2204a360c6749d965187604730d4e55e54d)
(k 7 9 0x33a2ee30d310a54342625284c577086b02a990a5c8b587aa821530482a4dd19a2e8549413d2469f21770bba66c39521776ac2a59d23c0cf29db719b14ecb85f8db186b985c95e86ad206995218e728da0ab2a48d1b11422e214136d0d2e433cc38679160ee2ac5c9a65490a0f9234394a133579))))))
(br 203
(br 151
(br 97
(k 7 11 0x11656899098aae3d45094e17647859cad2d65782e2579ba14e2dd690c914e2dd4d32c1675e42a5652b4176b582a4ad4c5690bb3744ec5e4658b48bac78b996ea69ce1ca28c0ce29ca317622d6b33c374a698f055c8f1a427ca13b423c519373242ae5bc8f2dceb)
(br 81
(k 8 12 0x3e415a1026695e3dc4599e5c56b17307595e14e65a9633a14e9887f8c92d647819e53a62b98b5b26a4ad207927e5382b46e868ae65d9ee040942434ed0ab17768da10a70f717cbb89b0cd1836dcc995eb599e19a33cc98c78479dac19d616b61c8b8a68dd19e539963561315dd3f07b0f72ad6f0a752c374c597708519a57ad671aca1362ec5e4ca86496b2bc4349b33c2d65799613b32c678b79710678c61969daf275b461da2d6868769d6c98b587699b27c62c7b38d57)
(br 65
(k 7 11 0x344738578a69166786887f98f5e4f70ccb6626403e45ad619a16411d67344cb0a599e2d216b374e705296b2bccf1792d27b9760b48cf5e56505e5b72ed6732c59ceb60c1672d6578e533c34473845c6895e679761da75b260af6ac3acd08ed2d2a587b8c9ad2b79570bc8ce8dd1dad58f216a62c7591616a4e85a8bc9771bc5c4ca94a57ace15e16933e55d9937a5d8344af18d6f415e449c1665935ace3)
(k 8 13 0x18d29c1ba988a13dc7383b8688ed26ccf1b331e5ac5243e4b38a12bca71692ce0f92bd793442ee2d88b1872ec3e4a695e3949932c0af6ac3dcbf87f8c91dabba7e1d6684768c952c37222dab30e1927badeb28538d88c7a82192bca960c959461cbca92b7ad20e92ecc98e0af21bab884c42a45799e458558af64c0c92256926215e6e976b2ad62d619933d790bc99e2f22945e4ed27ceb19b1935acaf0c0aca21a3ac116b599ebcb16ab822cc90d12d464c2199a14e39cbb0ab13f2ec2a45d932176d0aee13f19e08f64c338679165485a4853344b62c3164f85d96a0c927c990cb0ed33c8b3ac1967487a9796e4334b50d136e6049c86a8dd1a25d8de29a0cf5a54132a528374bb0a0952345935acaf59ce3))))
(br 156
(br 152
(k 8 12 0x66c73a9e0caafa31ed6a92bbad20e75f567030d732eee097d054acebca9a31e5ccc39ad1bd13313209934dcf37acdb820da839cad6ed4909d3d47058f6b5691995e41a618e38c3e4d31a779c9d0d306995a3886987f98e4eb760de8e222cad5e5491995cd7d5ac3347a9a502ec851526e8cd6c42fe28cdd19ad085e56b06e9ea7456f0e799330eb5830d875bdd75242ded08ff03fd8d3d40d366d8d5356b0c3b1a16aad82d66998f66d6f75c1eac38a685aca93d58d79417304c9ea69ad6c6acee08bc8e898f5bc2fa8b819ea697d2557959dd5018e369167a98f1871872655b11719361d676b565)
(br 71
(k 8 15 0xad149274e31ab64dc11810cb24cc18bb8b5b1a564e30bb19a0772ec5499631c6d56c19a1347a8268f522c30cc75740b94ecd320431c6192a19a31c699521961964998308b157274e309530c7b0e31570ee2bc3d4a932c668c716b1ce32cc31b54d0e702a46d53429a54883146468a699a6581262eca903d559634b5234534cd0b5ad22d6be85dd9d2d665559274d33e415e46814d9b0b518c2b4ac854a9a738ae85f5572debca766987b86996e14e9d99a0792543063393e22cc33ac13a7186041ab6a19a1359d32c0cea9a738a7a2e718a331ca5)
(br 80
(br 188
(k 7 10 0x4e85495ede822ca96ac1522bc4eb7a2ca5758717c15d2bc549963342cade98731c6d063ccd5ac152152ce95a1676855d0ce95a66aca0cd59d4106d3561c630c1935046d6f41feb3b5657a9a678ae8cd045aca9d86688b04599e30caf534eb)
(br 164
(k 5 7 0x254cf1bab58cc8bbb429d98103fc570e29b83756b3c22fed0b4a0dd694d099963d65)
(br 206
(k 7 11 0x59db11732cee089d94d60408d2bc5589d3e43e41469ba2e1f2122274dd4cc196738c30ad132125170cb09260d4159c39d736655905482dd87214dd0664a32a48d0458af2a4ad19915266aca0ccb6668493022cdd6645dc375bd29ae08c1977685590eb19e0cf1dcdd2dd5d)
(k 8 13 0x30231e2ba372665f35ac665595cc3025dce33260cb16abba66302a78332b591619e3acb50c70a332c995cdaf16b07594638c5ad3316abf8998b5199575733a41c66e8b287a98f5bc2e6ac8ca98d3721eed0acab599e3ad8b0cfad62d6b385693a15ade859d772e6d58266bb973173335cd1416f4caab22766645cdcd14d3d40718eeb5b8a08b565991870712b6bbb426eaba07bafe2b63aca368c37437a568c38b5b166eb4a3d45dd4d38c1bd62c8b0cd2bc16b59d776643742903c89363c22d6b1a428c5b8a695a549860cb28c1963dd6b7cca58c383dcc3976b5aceb9aca2ee186b29ed0a5acae681b5cd33430c9db1a1656ad4d605c1))))
(br 116
(k 8 12 0x9d574998eb05c87706e916418ab39c176a69c66a8a099905c9522ec8b09502ae4aa9abc8b38e75ac8b0b5bc62ee5ad930ad60d412bccf09b0579331ce3d8cf20c26c116cc9065d82a4dd0af05790626d9933ca30e70b933ce331c0a095252a9a0851bc458a914a368a793306522c06f194a92c42a4a53742ba31a54a821761145580a63b8f6294b74cc2dc2923289d9ba5d85283b9ba549164e9962766b46755d0951e42549109f0ad2bca902bc771361ce4193a7c816aaea7675820c2756b2dc2ee5f49d0b722c76a766e82554d14d15aa08bc94d1ba458316524a92b4ed33cd3)
(br 179
(br 44
(k 6 10 0x1b918d6d4bc82d6d2952295c10a51622a5ab0535b5234b91991992b2635b52f231a534ce9796ac5c8a68a68a532c538b905398e30cdd704990dd1c15e4d5)
(k 8 13 0x53429a6eb4a548b914a2ba1172bc594c71866e93207714e264dd3540a9594b4b7a16a1b4b4b5a5681866e8468549ba6583758f29a56aca2cac08534cb5a5b50711732c45281fe3e4a7534a90b508d0c318e6eb826ac9902e8ff2a4ad67415ab9869cad67433aa68658eb19eb2aba065794152a69ea0a96f4ad70415b079b70ad2a475b32bc84a834d1728216b34c3d5996d40af2a5995e4ad029c8513e5799630266417d664a967433c579d5332bcb561591aac9863d411b7534b995932d690dd14d1f25383748314e6a82646d0521fe2ec52b5e132294f908514a1ba5a4d78772742ba534350830ee6e952d2864c595b33fc8b87f8af63e0b32c1963ac6183fcbb186458da1733ac2d6679a6408618d30b599634c67b5e2663b834d651795060b2a4ad70447))
(k 7 13 0xa7234d314a0c338c0a334cb70a331c830690b7214a73747582fab591602e952ea87a88b5742144f88b1022a5c114104eaba1ab32ca922c7b1d52ba1bd32c1862895ae08daa68ae8be8d98811dad78504af1eeb4a965bc382665650639dd7cccfa92b599e29611a335dd11615a12ae4822ca915a3ba9a08128cc1a76758ab8d0aba1576ac334f77043b42dccd1570cb5953b077534eb16579))))))
(br 171
(br 181
(k 8 14 0x31a0ccaca1767399b374193694684c9b726bd65336678ce9f2c586bcc9b32655730ca99d62c62c65833d953a55d03e4b10f96e48f0f90cb374ca8cf3a57d52430e7c8c39a10c96e5654c42626786d98619e19ecd8534d339ccb1c11421b55353121a5b8418326374793e4af2626a8578cb069b2a2e4e716308b20ca48af33c6d9d2b883d58d0ca93ace81624e916be8658db4342bc22c668bb30c73daf0de952bea9a10d0cd395b13921a739daf0b71b61aa73ae6988d28a690d0c5a1b0c9f235e0e36dcc9b725f4d2aca07638c4d864db935e695630d530dbf33d79)
(br 157
(k 7 13 0x6d9bf0c8afaae861c0951ba74b22aeafa2ba0c34dca6bca0acb82508564a343416a758dd3a591594b7b020c21bf705c91870e51af34c9b60432c0ee3d44d9323b4d31865482bc39cc370cd9873b262f8618f634657468c3464fb7e2c668d651dc7947945f57f7443a5bf7246cc634eaac664daf3ac36c684186579b6658c59aa21a534e93e579)
(br 172
(k 8 13 0x654bc96e2f256aca19326c5e5636fc2645694d30c2dc394a31491a2df832c5b8ce991354a10b743474aba1915cc574b89817e46cdb711f1d2a48b7b16ca85b8c30e91a2df834cb70e52b41a64d8181324ad214af3443e4c36542e434cb714d30d5d36d9b0b18d16fc58d951c3366bc81364f9da15a689b60669421aab3b2a1813e40f25099e74c3e46054d6cd7930d8f032c4697f3746787585db261d664c930eb34c53465986d38618dd0e933c32ceb66d5d02bcdd574376d99736042e6d38ddb665db2a08b32c172568d51d2678e49813e429ae48ef8a6b82c0b4e0a6986e18758f96cd8f5e4e7)
(k 8 13 0x1f23a571061a6e32581098b2a21a7caf20648e96458103547495ed99a15c43a4b89a50e9324db66c0c086a99a61bf27c9991311f20cd3e4db18b14b6cc59dd314b68ccf5e58f1793361935e57d0c9b0e1eac0874ae20d7996758548e933c14b2150d3e5796cc66430ce98a5b66bcb1e738768c30674434b972430cf90ed3a5810b71da16e61ae20b18c2574768c35c429eec89f8f772581070cc33e57969cdb15d1f23a45e45e4992fa2e25e5a169ce70c09f23927686f50b9ab30c36e61ba61b62963921ca6fdaf7e4db85b9b661b6634219130cdb68d7963d4d))))
(br 166
(br 180
(br 188
(k 7 12 0x15a3d47386d97d31e6585b8675b331e65a1a16e15665a3e302674e91831833fc674deb1eb9873cc78c799e538578db28205695e32cdb4cc36c63986bb8bf8cb2fa684e752c39c356d99fe3222ba3663fc6dbaad8aeea78705bb3261d56f4ce9d21a16ec685933545cc5dd93069aef058c9b0665ace0db95217376cbb63c774d086d8e0b6edeaca37a724c986f5db63c6f5b76756b)
(br 200
(k 7 10 0xc36d5871b535a2ee658618b99462ee65a1a3a5330b39fe22c47ca553c5944cdbf39264c4ccbb303028c794f09b30c5dc4598f32c47c60c8b23c53c61ace186177172429814cd0d6c413a749670b99d259c8b0c1aca266b99674355d)
(br 206
(k 7 10 0x5b9368f87f85d9b647c1b6d99967482ee6da66a581b3764db5043a53358c2c636e58e092bc2c6a09b61b6704d0a1a0659b62bd410a3196999d2b589983fcc796b4cdb109b16e152324cb5742dd1f013a4db92136e0aba74ae619315e15a32cdb50437a3543fc6db82bbaba61d67)
(k 8 14 0x1332963aa5d84fd7f0b5aff009816942eca58c18b588fbd6bfb4aa08c39810c3996b3b6217d0811817e48305b8c230caf0ad36c2665ba1a1b175cbea3e30274aee0af29c5b85dd4b2d6658c084504eb4a6b4611ad504ad0ff18136c9f94b0d2acab591e1860c98ab2dd774cd1f0354ad53c3746b5410ad53c6f0b70c793aea9ad0ad605333a57f032cc74cc36c2ecff0db5ac11a5c986d885c84d96e1bd2e4cb5742ee1b64d96e09b2dcc347c3026b4612d61baae9d2b98c7864d7150435a695772faa78b9abab3b821ce2ee282bfaca1337041fe998c36c57306d90d35ebb8b287754f2d6e0afe478754d6aee1335dc30d832dc2eea79968f813ad28c24cc0c2755335cce914f28261c306a094f1b3306c3996193754e959db5))))
(br 188
(br 192
(k 6 11 0x7285dcd31cb02819ec1b7e1b633d9b0e5bbabb86796e0cdc1a19efc92a74b9e61c3dce090d0868638d37245dcc973c3e464b564285699a0b94dc38a634b952ce55641ab4dd7719332260d4f0c78f7356d89a152d65)
(br 84
(k 8 14 0x1c96ac0da7a81d24d82ddb13225ca1a17728c951eab9834c6d92a3d4435774ec5dc60cbbb626859d57432219375d771935fd3b1cd19368460c558c987b6bc3265b9f2d8a9e05198e678729563e54b5943fc34d770dbb0e34ec9b060cf0ce39daf1db36e3b95a0c6b264a8ad06792a2b59d3a56719d0e4b3aeb8bb99d66cbe83baedbe61ea1f233c7292ae4ae634635e5059d04590d6fc704869bf1ceeeae6cf86f5730e57744eccea821ca34d0d64d6b)
(br 216
(k 8 14 0x7b8d33e42ba698f72e45dc6a8a11f2265c90ad1a42ba998ae9320bb28cf90aebaa214254a12e49d0ae87b4cc7c99a2963945c44ed5d036d73575c90cb3927c8638ad1f32e2658d20a1574b8992428568b89923e4cd0c421a5c85c9ee15d3562ba7b972265c90ad1a46482ec73d4b326b387bad605f73d5d2742ba6482359d3e4cd0b584cacac985caba728c20e77cc17227446abade9870cd39411aae864d716ac334e51ec1763b9d61ca678574b91ab3245adc91d62d66796e0bb5ac64ca5aca19b5cc66d832ee1b63d8cf574a305c906186478334e532c3fc2ec8b31e2f84584996b30ccf35479)
(k 8 13 0x5c8b133a33a2558d1bd09db7a6759316761c4ec52d8f0a59caceb1a558668518cb0a31b467aba3b852c5dd5d6f4132868e52bace8ceb1ad782ced59874344ece50c38eeae8ae82ad93173575cd6443a2b88db89d0c7aced5b8215a674e563461063cb915ac699d19a31a6749d1730aeb3acf9ee6ac574e505ccdb90a334042b7a5cb82a5ab238233437ab999d64d6b010abbb7ab98bbb3aae8620285bd704b8ab21763342ec66b3e1bd0e2b999d64d6b05dd9d8040d53d5737055d1e5c9))))
(br 172
(k 7 11 0xf888564469499817f2755d3a5c115d2fed0b3a0c9aeee098d1732eec88d298d5c41935ddc131a684b88f2fc81c15dc3e472ae6ce97128418d5dc51ae2768c6872b3a0c19933e472b3a47ad63422fae0813686ae62e62c6e18e191e29658d0d5fd9d575c90cdae61d2bb8f92e221a5c4729da0e55dc16e3a5cf5cc3dc3947ba964fd7f57581)
(br 124
(k 7 13 0x5dd6318f2e661d6b0c7ac62ee5ccc3ad651b1a066a09675b106d4cead6d88989c17e4058d8f6755b5dc36ac7858d7f37e1aa67b3ab5b92c6a8213a3f2d88b5b920d32662d65390ac9830eb9ad6362b397636a3745948f0cb59ccd08f2ce0d32bc9988314e31a508b591e5b858d3128c1a5734dd1cd254e92a57104353334660cb703dd774cc5f54f56c1866cdd959581)
(k 8 12 0x594c88bb85aca361c22c4a90d645b113319628c6acd89ed2ec66ae201dac895286aca21ab8b0203d5cd4c486833d6318f68447d3306193a13e4295e5b8b1996b8828486886b220d35fd9d575811772d618f58d910bb086aba2ec9d10d0e753c63d6b036d734355d21413a9886194f47c6589894654ae218373421a6449508f21a42aba11e26686ab6c0972e482a4b5b1a13a60c35434c9d5fc704ae8aeafe1bd2a4c7ad6c6b922ce5dc575c9177095594a90a94c5910594ed2a45cc5d8634408c68ca578ae84ab4a12a7058d284694dabaa54b92b88ad836c6993f2555d0a92b606492a2b54f0a93b5657645942555d1770c89772555d0ab1831dd652a5f9604e9)))))
(br 181
(br 106
(k 8 13 0x284374334f962c664e956419a3a4cf05d9d26eae231a18b244d083755d37acc863c7258b375955643d459ccf1b1375710ad17d2ca6e4f50589ba09d204ad3a569704176578f70d29f2699e51c10669422b6478f2fc8214dd0ae90a334a10f909956c8f72437ad79a51737c41bd5cca3326e0b32199066b3244ab61d2678468cd2ca7ca820f962c5cc31d3315d2e6578678b715d39d8b3a5696743a46642ec66b5ab48d6ae219d2e64e8b499abea6239219ad8866b320e5184cca620f90f26348d15a14e284cd33c0cd5957d0cd15e58d9d5a579)
(br 116
(k 8 13 0x13b1b615d2ac38c5d8a0aba6d95e2ba38c2a4cb3fc2ecf399e0af34c2ba2825d95e6d8ff0a917634ccf59c4ec1563795ec382e41ba579766d8504af33d370274af01dd772764e8af2ecdb01e4549125589dade1652247c91e0b52ec0ca6e952419a61762bc524a90ed244cf02cacc94f06521ab4971374a90c994a282448b19331332bc4ccbb1ec9d32cb704197322c22c4e862c832bd33052ac60dd58c7f08316c3744356922c0ee5a48b0458b70ee4eb321fe6941262f877275872eccb058ad221a15b2a41624d8832ec9d3e4989a60d315ea08294bb10d2a48b33ce715d10a15e08b28d4910d172116deae64e8a48674e7a924e82d24ea92cc8a48daad835a5c4bea9217d5dd732753105a59d292ae8458378de858ad245aba428a49da6784cc5cca31ec6742bab4ae6525770499522ece7030952152328a496921565374c7)
(k 8 14 0xdc999594326fc8c6bc217633599564764266c3b3ab48664cdab215a63c1469985b8ad36d9d5a57f06db3a2d2654334264bb665592e2b98ad9b508504eafa4ca921f21e4d88549e130e09d335d93624282a5492b24cb82085132ada1a0eb8a32bc6dad21ca09d2ed990991b6a08d98c3b26b4ab61a73342f85dc891f202a92ce91e35e15a5499906bd7730eceaba332332aea8219d2746557314918d1e5e118d0ae8f227426d631caceb920ad3359956430e2c6ec90a2e6434e0b62b894207a98f665650ccb8231a64c6f599674784ccb4a3b20ff64d9d60d590372c390ae28868cf1bad8ae2b3856886ae60f5054956ce91a02a5a1266699632150d0156ce91a388b190a669f20f50856748d0e543403e38caf0c995e58ca90a9394ad33d79)))
(br 191
(k 8 13 0x39c58d7905dc896755d18f2f26d4ee8528da93a2b5ad2ba2961b638299aee2c6c7b3ab485e4a112a2d4324488578992a40af2a46f1792648543419214634c6f53c6c4c0949264dd05d8d31792a5411322d4ad171302524bc9dab28c096303e5b1764765812925e5654ec2ba578daac632a24834c9faba3b5811415a43b43ac7c8c20a13b5991415a49d0990bb18e769220e71f2698c72d5591691312f2be9710bcb9a0af5a59d1636340e95a59d575410d89410dd5c4f90f90f219e3e5b15e43fc19a47b4215a4c4bc8da13f23c988379d257ad2b28bca760c33446659115d06eabae69d232a1eaaeb820d106695e7ca821ba5a55d0b7963725956741422e42bcf972579564d5)
(k 8 15 0xff6ac9307f98e2dca31790bcaeed5827c5bb065dca32641465696a03fc8531c5b9460639564289105b95a5499e7685a4b718d2ceb88bc9b31675c4ff0b197939da71c505d9a632db316919e52834c8515a5742d2ce91f2745e5c5032cab2dc274c76ccdb15d0ad5947385a49d32cff1dabb86784e98e2c65b8ed0aeae25e4b4b6616e1522947699e0ad594ce9b6ebb06a08569ab0ad58c33aae9ab0c5b3aa0ad20ed4fd8119d1461f2d58b997933ae08a499d1732e21462e5774cc76b321776741995dd9d4cd692741f26a8c70d36043b4aeb325a81b65d84fd5d1ba63a6610d594ed2455916517d5743ad370d31b606eababb86e93e122589322f21e45e4a950434cb52dc574308d584e9724c8b539d3b)))))))
(br 210
(br 156
(br 78
(k 8 15 0x36c63a9a152b48f615298830ca13e422c0a42a5670d628432c6d56c34cf92627a8a486591602d46d6b53b2b2ad85ad8d53445cab9494c418ed08196478a12ec6d29a4c5cd0ae96756c989ea06381764f99631c5f5355d292ce89a0a950430c8b0a097635459c509960a09b65d8cb1b55b05d85f6341a42ed8d1b45acb4b5a2d22d22f8b582f86d5a5c12a54d0abaee2ce5a52f29a9895a1aa08f0553a45a9f24c4d316929223c2b6b98ada92b598e11e20c23ca11c619d2ce23cf9262699864a839cc30772c2152569760bb5742d64185f5172d63b9526586182a4ad0568c62dd370b726cbb1691835ac5a463c9d9495ada12fa16b63c3d5775658b05acaf30c0a92b4631a65dace3580e7106d78772a4cb0549495acc716915b18322d5d1da29a565332ece91690a4ad2bea6202ecc5aee5cdcd5642d6c69831c1534705591772921762a5c16855d284dd)
(br 84
(br 105
(k 7 11 0x3024292a3b40930d59d1ea09323c952342ceb28635670b298d1a5c13aaa68478e72b659c39d4103b90a9d839c77534eb1793ca282ad8bc8e95ac114504b5a9ab399e5688b865ace2ceec832c8d13b1675342b6eb86daceb290a5d8b48bbb7659d810125d7594176b28b212631ce90feaca2ca36c718c7705675acdd)
(br 69
(k 7 10 0x30c07b32cf50679464a91a3b42d29786558717e30d650204852fc61a9a0ca863176988a132c7b02090a262284cb1867595a2ca3a45085ace72ca1dd671673b21c62ce7fb021c6b597e1c66789d84ed8339c67830eb99ce398e32ecdd)
(k 8 12 0x1864aa9a3e452830c951b414e738e30e32fc27638c398ee0ee468735812ba429966e8b395d0da1ce988469f23ba165604b597e2ce1cc4cdaf0e31dccb3745ac32d6729419ebc8375495ac33ac086596b5f56702fa6757719d35ea595a678769bab284a870c5fad66eabacc8ce33a2942645b8c09311544c4852543d41312fc991733563e54d2ba4a8da12a12aa695d0c08bb14a6589893217e47b3a4684cce904bce32fc9901dc852ecb708505b976295310830eeb386d942659ba19630c4cc618618c6c08e70cf5ac4cc1bcc315c22e30d652d2186738b29692cec08a6ad6c78b58e098d0e333ca6aca19d37ae0ad2a0830c9132a0e3266e08b3b1a7f82d6999b62d6658eb204bf2b4af)))
(br 90
(k 8 13 0x33c2ce6799d2b419e4c4ad5f433d5d05699e76859ce49d60a133daf2622d6306b3876b1ead8c197319e1ce618f91671f22ce284cf6bc2ceb2a622e6adb56458595311f210228c4c4e31aa30c55059d654c435463ab645b0e0c70e330c6792a1860da67aba12a18633d9d2ba46859cff04c92a618b2a620a3204282ec8b92545adf305aca320420449172cc87058d2fa3699e5695e27633c768276479d6159674f92624684a82fabca764085e4ad8d60af2044aace679312b4d3)
(br 72
(k 8 13 0x31615e34d6760406d2bd675ac638c303692a16b1a6578999760a72b25d82fca30951d25784a8595c1164a75ad8b0698af16b2ed5d2c2b39ba6a8d585fab65346e86799d0bb59c36c5b8a697e479ee10217ea486d84ccdb5ac524bb04aace619ba3821b64086192aa68ac96b09212a204691416745ac8b8c1a82b38e933caf0748953741f31a5652b63a422e2ee769023625049559ccf34cad04c9462ac0e94ccdb1c6578504ce9670523a4af33c2ce3a43a46d06b116a495a1690c2a49ba5d86754d149374c72940da5685d836986316186bfb426c4dd06bcc5b42063ad645ab6595cd60416b2eec58176998d570466461aeeb9b9aac8375870c38da458375a11165d8cc9a130633aa682ec8b374af574a1)
(br 54
(k 8 13 0x17e142618508a531c1ba508a50a6942294c761c0ad17914a08f1a4ad1845342846335a1421c56b14a4c9465f855899142294c715d14a1795acda9672b41347a85357d2b4992ecf70988d2264508ad19e2ae59c1673fcad2fc2b4c33ac2ac3749914d1ba508a531c11a508a514d1ba1ee284770815a4ad2ec8b0bc9690e4748ae9791a44c436a7042386b59c989ba4c82547354d0b59463a4cf574634186b2b9a16b30c639320e21af5ac8b574dd28418e33c9529408b18cff1c629e504eb04793729a3089936c14d0ee5a48b3541fe459172fc16b4cd772ca504db2ec0db1412664f88eb3897826c7745d310a3284cb0a31673c638266593306a099e2d227c1a49508736c4c5e31491791a42f2309321422640f08f0a5c90dd584c32b4af)
(k 8 14 0x29c38c992fc1ba5b8204ad0b229c2346e9325f8569725181817a44d5343024a8b5a926e98e1023e42b5490b2a92ea8c70dd574bb0604e489aa687a91a17e31c5d9ba2b43b42b595075acec18d0856aca1d6b4b1615abcb7a0dd2fc6782b4cb1490b7254bf3ac38c4bd732edab22c2e42e4534990d2524bf06e9f25243e4f486ea927b86eaba2623d4568595493748b2ec1817a54d0aeafe1655adc11491dcb09ba63b0e0e90926786797212a17239a4085c92a26a9a2ba2645c99d0a48f914ace86a3d48d0b2b9a2944c8684bb0e222c4caba15d16b594a1524142b584cb024a9ba2d256468d6531a266a6828ca729e4cdad0a099e06114e3497e4a89d8de9ad5ac52c3756b595492b4af0b59ba0b3b020b259d6b3749913b19e12a26226a9a2ba6d47a91a5c8bb9692b2116b2833d653b45958d18d53453429c76acad689d89f28214d1a5d51316b49516b16b595492b4d3))))))
(br 151
(br 97
(k 6 11 0x5244e8a907389d5a426256a9215a54b1e02b4a939c44ad2165524435693742a42ecaf116152b1858ccd12ccf5ac5e4ed1311ba1526585249d116254274a93acb71491ea28429a549960af2dc2bc873acc9)
(br 81
(k 8 13 0x17130216b2feb8819d6357355ca6b021ba6744790d302b09f230233a354302569523024caca08b14e3447691221a4cac2cc8535710c5aca6e467599604674c590d10d1d9125b10cb16512599199605613245c46746858b584045952de83fd7f0dd5add92c2568b585ad8b30e5fda316b64d9d595490a70af14e6e85acdcade1a21a2428b188b2a56567432c1926894116ee38b58c88b760db70cb45d0d052ade2ca74d6b17f316b188bb261a2434c588bb22c191e063d635fd4122e98ad204e8d6ce90d043466ad6659f21962ae19b196648ff7bc8f0f713a5da6207b95a3b4691f21a23b4c914905795a6496a0538a15acaf2c6668569526785f8cb0ed3342a432476bde478c19762ca60d813ad79)
(br 113
(k 8 14 0x5e4cd0bf056952658c21965e48b05e5672a45d810a57ace58cbf2642ce5485497e09d27c5248b04297e549761491124f8b494d2a4cd29c2645496a1493742ce579494fc17967c690af2241ba42859d3f2b4a95a4d105a9a211627e689760a72bccb1490524dd2ec264c72444eb4216515e22e6e9762d2688538bb1d665b1e378cc96107b912b485d8c70bf2b45a4a499a15a18e8685244294e66b422cec1831ce96353f0224853341525685599a1c99e2e218b595490548d162c32d0d5a4dd5ac054a7e31c2a4cf604e9074b02132132abac2cc82a4cf5e4ed0b093216a1166785489d32ce90c599d585491171d21495ac890e929a54ad25283ac549160ab214f716b27458c4ebea0a6afe0a512dab2645344e90a14d2645348583c0a12750d7d4550bb16a16b5249d1bc1da5ac9d19a448c386057f2d2b585c44b0f6d587ab061ba2b4668428ad149264a90ad2d5654fcc9)
(br 177
(k 7 11 0x5a8c66696e1692146681ac2b8aa179264af0ad22ca913b0b52bcab9065f822c5a8ed15c15a5a8ed204cf0f505288960cb797e19a09926cc73dc344e706696e5ac152458d10ad2d45305acf91d2c688920ccf2ac3461524293219a2a4d105dcb75042a4d16ac2ee61d910d130e69d790282578ee428de863d692145759d830b39a23ac15a6888b04d9a222c532a4cf054ace0ad2a46696e16e20cc75bccb)
(br 185
(k 8 12 0x39a5249f89d0d10a929caf076a7e2ce4599e0dd29cc397939c29c5e4851492dc4c9ee2922924e8a4a7e14e5786a85b9872d66e9ce08162c5288b1327b8e611627434439c8b13ad584e8bc9ce33d9902b53129c6885baf27b906053976548c389d9524585d85b91615a6884c4ad29c176378e908b2fc8516709b29ccd2bc356578bb1161954c45094e4e85249d02d21a90ab3852a62284af0a905382eca9302c390a5785e4a9274990c70a72bc29a5695214e2d25d93a458e6067916b582a50d10d22cd120ccb)
(k 8 13 0x678eb16b0c694eb38e70d133c2ce679563acaf09d8b396b39cbb1d64e85a4a704c94e318b704c8c9594f70a71427385b813a4c98b29cf71ce558335650dd2ec4ec08b1ddb7316b297e758264bb1672a45a4b586548559caf08d2d208d43459cad2a48b1672d24e9960b39fe4edab073acecc87393a14e0dd59ce71370a559ccf2bc5a4f705797e31c15eb39ce0b5ace5799e2d27b9562f20569fe548bb93a11721445cbb19e57ace6581dab29695dc32c33c8b59ceb20d83))))))
(br 166
(br 84
(k 8 14 0xbeb620c35dcf4b22099a1abb9651652acd7b022ee13f5dc1a8955c42eec884aae25cb9226659412ac8858cb3b22f485fc58d776442558d7254103692a12af4ae216b19e754950ad3aa4c860d6b7342b4ed1912e62cad58369d561df9034c9515a73bd2c09d22ca59c15b7258d5042d66e8e692ab88ad86eb8212a2d66eb9a2b65ad9d604f90a7832d774cd7f36218f5cc574468a50e92757f19331e0b73d29995d5fcb39ba18f4cc09f8c2bba6627e275415fc16568d770b2aee39d7f53c685672b5c107f8c35dc196a0ace18359cb9b2612a0cb15a22bd23820bb4cca7baa5946108f90a754275c108f90a755e95057f6d4266c78574638e778c0cb30caf6dc2d6a08c336c73c605ab2c699afe356b3b3a1ce33a0b7435b15dc5dcb39861813fcbba9e2e65fc1ce9f96760d5d64569)
(br 72
(k 7 12 0x31e2babb86ac991dabf85689521a04a9ceb5bd2c0816b734a119a7a5813e41d2b9815a36ae619364440aeee080b773577674f91da382306604f95ac5ccd0833ab3b22c1abaac82ce204dd08f2ce4a86748f21a5184cdc1047ccf1bc4092a434ad1a41677a4950c30a72ec5dcd34340da4790d28c59cd502b4d3434b722463c8686a90d07398647afe59cf901f2ce9814cca78c21ba2755d3a569)
(br 102
(k 5 8 0x584b8b922e21c96755d56457436899902b481124e8539331464683625391a1ab3a16e13a538c3374f9)
(br 78
(k 8 13 0x578b718e748ac834ae2648f90578d201cec1b9ab896153cae90a5c85c88695e1722bd4b0f919209936cb92142e45ad7f17115ade85cca31612e4574b887ca82bfa7e2823b5ab2ec31aa0959784491c904a8f97258d0bb8bf977724e90e09ad3a53164430c658b71923f27cae22e22e23b460d5d6445ccadb92322f0ab2308b98bbb2239a6d46d54f5c447d611611832fa585d932421a59d71167584f96c41f21f257afe19163c31c08abb8f92dd7343433a0d31dcb719d31caf17732c644e73a40eca1a3a57f18f645330bbb26a787057716163c2ee2b5c119b6d46cc4a8f96757f505ab01cef4afe868c7aced08d585cc30daf1d2bf9676d46c4998b393b5759160c53c31d410c918634c63cbb2b41a6428618e61335fc31e99ae65d96e0bbafe998bfa8253ccb47d69)
(k 8 13 0xf28a795d7344d0bb8e7574a7a1ab89611d51616b4092b0827ebb9bab8b926483b4c71922ba5c84916733a308b88b8ad63b5815641aa4c8a08a09716c4c09421c916b6050d2e4f915d0f963c1924a8f95fc1335dc31ca3073a7e6441f299ae653cb72e419e578d30d314e1a65b9120d328253d770698ee7397256a1a01f2ceb56a08db94ebf8325653566054f23c18e5c8c90504af1a65c8c92dc4cc5b8bb9962fe18f382a0aee698bb2b51f036d936ac1ab2b5b560cae94f59d69)))))
(br 171
(br 181
(k 8 13 0x3a55d62cb98634e92e631ab3b6a3165bcc6b3a19a5bc62cce8e95741b956c8f0699ce3e4b79d2bea9219d56c674a1069ab6868618434f934cb70c38d356ccb1c107c9a6be9953a45cc6358b33aac8c58e9074b1669862ccf0679ce3e4d3186e99c3346f285645c9ce2ca33a7c996069aca738f93a567604074ace53d8d342e09b55c41aa39c9d1ee30217728ce0b323684e83549d6347a86187706d8c6518cd0a911e3548d674053b166996e0a921466996869f21652b46a86a8a48b1952569420d32b4b3a1a21a3b4e933d79)
(br 157
(k 6 10 0x2bac897d1992ba332b18d5b260f775cad861b56d196f1c9332bfac2165126d18152869da61cd308f199284c36042ee6d9a1065b423d861cbfaca5dc37e605590772c2b2bf21635dcb28c336c2b5a13ac21a334cb3e579)
(br 172
(k 8 13 0x15d0ed6ac3b5630ed092f086e8ad0ce9925785c8ad34c3b46115d1da24b920ad6746548b9ba3b5810678ed2dc6a87393f19905daee8f8a133cad2d4171635ab0ed58c9f86a8c917233a2848f8920b7b1606d5dc7caf24791f185c90d514912439c5e4c8aee3e46178433a8b99534247d9927422e57427579674584da8ae87ca2ece99635431eca97919945cad3342deae8ae9b512a674b7066d8b3226755d0e712aca9aa1da2ee8b8b78ed37a5f5952b491)
(br 178
(k 8 13 0x3e40cd3e57f6c5d93720e90cd3e5b119508699ad18448f71762d4112ce99ac3b32b08585b9332b883242b4cb19afc8c39930dbaee5a8648f9335b1064aee335990678c59a68683265ba1a658868b726419e8b8382febb2d78deb2a56819e568ed5dce92a57918b1b62e2cd8c598f13166ce319b14f2f2d59863361f2179354cf17d39cd319b196354c374c0dd2642f2d395a6d82a5b939c09924ce738c5e4658d530db30d3049b42658b897933c31a698635a124ce706e932176768579963324c469d792b4db64d6701ba6d97d705810c7b026ac7b9995843268b83e5935dd7952c3022a4302d3977764e905c4ed7f4ce95d6641525681b376474952fea1a0e933d5d0d99a77659d5e591)
(k 7 11 0x810a91326d8519926d5790d30d31bcd5069af21a6c0821a648db714b098168c1b6bc96164ccb0579f21796cd771491c45e4c3b6230e275610bc9f21f2388bcb622f2b096e06e96e7c8b9355710366ad91ea48bb8568da33c334f95e57d)))))
(br 176
(br 101
(k 8 13 0xd5847d772dc8b95e1ba698568b90c45cc7187c8621d63743ac6eb9e69847d3b0b7aeeb5ac61d61d26eb0ed884346b48695aa0822ebf8b7aee1d2435cf34cb1ad6b48b98e30ad099374d3069acad58b5b0ec084485289f1b614a5586d8528db13e14a558ceb38c70892dcd108d0b7224c30b5b0e34c3fcaf29ccd0759ce45c3a48f90d5dc18e368dd14a1886e85e53b3adb10e90813243ac528dd2645c88f912cc8b78bb9a111715ad6a7610d63c224db5040e722ce91734356b5a49d)
(br 106
(k 6 10 0x5a9d22e40893a47c93a3341ba7c862d883a4ce95a13223e4493a11266b321ba2ca2ba9d9121b90e72caccad67481ba68b3aac9222820dd122274e71795cd6b07cb3a2eeae9ad4ed69)
(br 91
(k 8 14 0x2e41ba648b91242e447cc906e8594d1764c90699ba7c8920ad2e4316c4276758f91ba1ba435e3086b5ad183b5595cd8110d10d141674ad09db16434dd5a419256829cf92946c447c34ca310d23e338688ed12599061ad62ba23e68a82b4912668a48ed04d0699a21c43533460456c7b19913b524eb0499926795a5a8292699121d22e4eb10d3743a45c8621921a623ebb9121794eceb1ba3e4112748ce9f22487c862d881a63ba761d24985c9ce1128f86199b04486730c731760083102b4810698ee4497611266892cc8574d08aeb5a9d8172699f230c34c619ceb5830c47c579a644a82b493a2b215a748b59590db3a41b674ab61d2b48f617e20c0e95fcb4ac6558bb0e928ca519e0d33162d2ce91e14167476a3e1da574e90579b603baeecc96934d0d22491)
(k 7 12 0x34cb58a51721722485c8ad0b91242e4316c4116b585ca82b480e734c9f9875ac8b0bf26476b020d316b1b4bf04c84090d3b4bb2b42d65d94a48813257aee1b61f2699721b52ce0c3ad6438c66d818cdaaee39c5ad6734cbb1692b20bb5cc73ad66393a14a7945ac7686d574244638c92740dacc9492b4b5))))
(br 181
(br 106
(k 7 11 0x35e5cc3e41f2b2bc22ca63da162d591731d2b883a5651670bb967665730cc9ba5758b5647243e5b15c42b45bcb29ba18b3d42b6be95a4781ce274812b4e95a5c1066b32332ae81f2c7b920cd3cabbb320f763ccc87ca6e1b733d6784418f245bd0adaeeccb82ac8998adb1e0bf62d6f0af5fc62c8f07384d274569d2b4b3a1f21ee0d112aec86d33c334335b13c27c8c215a27466b3219d2743e4cd5a579)
(br 101
(k 8 14 0xc796906eb021f21651cec0ab645b0e0dd61c1426eac66385259d0b399eae86387c849149149784c3b025083e58159cdd06886488eb38a49425695e1ce1562ec4988d3e44484c9ba69812612629cf934cc396314a868c09492d21872c6ce8ce9ea1a661cb1a1a4287c9324682c6b48b283e587604b89420f961cb8ace42834d812645dc5dc5296e2ca638b1824c8522ce73a4dd15b16333c1ba578d3069b025044759c33d0d0ccb0216333d79284ad2a42fe6f4cc9592e6225691990bb96ee78bb97617264c5cdcf31c0e24c8e90c99ce568da0a12dc8956c19d5a50d2942d21522b24298e21a284276c18cfa667497673816ead96f3a4868ac942cd859d595dcdd2741ba4e88d1422244343e5b10529f211a224d330e2eeb1b3a3884486e85d8bc946f095e1ba274449a6302525870c730e5dd63214152868bc95959c45ca12b4cd)
(br 78
(k 7 13 0x59d8322c5a45dc774cc07b2bd730af1732924387c85753331e4ecb9aee3b815e99afe23c5047c9771dcb72ecdb03d8bb8ee6d8e33241564ed771411735dc871411ba2927c96e0bb1b410a4a9f2739a61ba1331c615b255ad1ec0e256d9339d490e705b9ce6e826d330832ec4cc8695b36c7b5ccc7)
(k 8 15 0x39c3029b8e74fc524b886e87ca7e1ce45b02c38368324db1766e8e088112a524ad2bc2e408ab485a4452046484346f2e44c8c0b0e1796c43e58159c7706795a739a6173142868ed0af132284dd31c3ae664ad0ca9baae834cad5f43b431c39c529766e845839cbb2bc39cd32b559099aee08b2ece714ab4837445b0e1da3753f18e0c73742ecad2bc19e2dc7395a69b024881f2dcaca02ac08699635e431c22ce75a41321ecc706133c9514a2fa06f34d0d1b46045e5413b45943fc868c72ee26673ad209995e1f29f9b630e2ca9f9761f269b0208b39d713741412bc6e9760a09654fc579b65f858c594af504cf0a096e19e739a65695227e29256c2557d1b431ced02dc2e4e734d3f2b4b5))))
(br 191
(k 8 13 0x1c96747257108f93a21a3e59d0b18c2e48ce8bb15b39ca95e4574528ad034c9f8de868ad2a4112e083e4b7156196738c217631e698c71bc9d5a40ed15aa0bb21f2bc853cad5a43b58118f13218e4a84c84c92a6e8a7869932568bc9da548375c130229eb492215a5aaca1410d339d5b1792fab18bc94116a3b5654ec1febc8274cb1ceb484c8f912232c5a4bc9cebe8a7899ad2b883927c99918f5a59d31a1ea1d25a59d575410f90678f96c57902bcdd2541d2568dd15d6442bd9d2441025699ab4aca1b715e62d694ecd5)
(k 8 13 0x59c2b60e758c6172432c33d1f0ff16e73952bc95d0a52ba1671ce8695a1ce31e1850d2ba548e09ab0ce99647c531d935a39c675630e09ced58c24ead229e0ab31d630ed3225e5870ad0c21ba4c8bc9dad88a0ad215a06125456a821952b4990ad3b4a90992d24886385495a3b4b559431a4e8675d919d2ba73ac60e75dd3f0575770e759c39c6393a33ad5a66b481ac5c85c87a1843746d8f92ec2b6374bb27e63a663b415e284ff15d39cb566418e2b46ea6616f7045bc39d836455d0bbae6594ed2455915d2f25a4264558505af1565487596a1b64896e05a97e75a6e1762a43085d9ab1724c8b539d3b))))))))
(br 224
(br 156
(br 188
(br 103
(k 7 11 0x10a2ba334a10b92d40851acb916a0b522e668b2aba1732bd4d285cd0214a9172152a68cd0d5b50574851ac634ae96a284f50cd1520a09521b5bd0a953455cb3b1a578408b2859c693b42bc7394e153654b2a924285acb29025a82d48532a17215c772a4d30cd3dcad)
(br 117
(k 7 10 0x2a4768618a93343b430c5499a1da634c58a6b920852e45a8ee26bca11a3b41ee369a133416a368214b953434da1135cd0b90ca0e70da54834ca92354d04996a2e4ed0a704d9a6548b296a66b6a16734c3dc76b9a36a334136699521810c3144af1b54d0853022d425eecb2ac6839ca7116116a484289b0a72bc10a26c650ea459520c322c6d6f4ad)
(k 8 12 0x1a162dbd2ba1d1634574c68668caf282ca639421766587b97e0cb3346573463422dbd2b43b4634cd15d31a18d334274ed195e50cc8da332d08368ed0ed3346573432ac69bd0bf0c69526591631a7b95a3dab613313336caf0ad1767b80af1a4ad21466855c9d95a4e9a613a734142429eaae85ace30c327463c32c194832746bcaf6f418d22daf0478ca559a6548366d79736343566d8b29eecd8d5b2639a0a1214f557436c55c9d18d326de8634cd99619b2ee65b5ed59523d85482a5d12ec4580eed597631c9d0604e331c36cbf1c915661863d9f302f08e4859cff6bc2ce7f85f9b63bb560c32a41d2328f528422c6195ade95e19a274334264bf2b4f71b54d)))
(br 198
(br 174
(k 7 11 0x8713a3682eecd93aa68b29a17342e61ec850da142679ea1878441a6eb99b2055fc59ce78f75cd4d342ce8bb98b16b0d31dd670d52ce2ce218bb8e294229a7499f16b59c770a1725730bf9d73761ea714d09423a4b38eec385b8d0b860bfaca4984e8a12dcbb6bcdd)
(k 8 14 0xe754c718d30cb1ce9982746ac6579456a9e3b55b03b5ab0d36bd4f59d7717f31e0f759c0d32655b1b759d570ad0f759d8f66d6b06daee2ae59cc30205b159ced06d8d373c2bcf701f2c799b59db11dadead6b981ee71866dd336669aee0b59d71c5e70dd74468cd6b1ec38329cd15a6743dc578769a6d7815a988dd7442b46bcdd1f27ab0ebf86d85ade31b67f8eb17f0a96c48b8cdad62620d79527a9bac39c61ab3368b857b0e1ba5dd6b34c1991a6b5b361ba3e58730d6716b059cd31c5e70f907cb0e1563e56b22c61c3e56b70cf562c374d78375b15ac76861866d7730eb582b4e93b5f314d196a584bced0f918f6646f4dbb36b5aceb9aca0f56b43daad98b66c2ce548f96bc59c59cb99d603d5b95ad6764c0d7ace6e9521ba1ba459f269b9e0a510a334f93dc3b4b98bb853db954d6718b11759d656ad81))
(br 192
(k 8 14 0x6d8b49161162d20f4af1b471459db50999420a1774b50a119423c328328f216b2ca7c8b39d62cb6a1421b4ad6b462c36b9a66856c8b0eb34c295870f539acc9da1da2945ac564b5b6a14b63c196c7b0eb2ace15b18759d65284564564b5b8af685957f0f55cc2b299ab61655ac508bf95a7485ccd596f56416b6bde5296b2b16e69ba0328dd95a549a629ed58b28b29736aca11ab14f1daad91ea68a98ccab22d25cd4d1730e311723d691591335dd676ac069aeea69594cc3fc655592d55b09dab62b2b48e28c3ab64dd775bd9d)
(br 180
(k 8 12 0x1336ad671311ea6bcb383d5675bd8f16f16f1314cdaf15353c7941b4ad56c63c9795359d8709d0a499a0adad6a493b274650749b61b429c63ca6a664095a14d214b2b6a3d57f0f4b7a2763d55d05495a15a334dc93b29af48a688a5748f18f15d5649794d59da1061c610c39164895a0697a4cd061a7654c9d08f08f244196468cd29409b1ac478185333a4bb0b711e6193a7c83c891056d7f1ec38a749ba4eaba1ab59cb98b38dfb9e282deb1e29a33e6f4266a68f56acaf099a9a5049d0a69b668433c4cce975c5356734d7f14118f1bc2b4b714ac582dc489ba29432c478e93e5872a59d)
(br 178
(k 8 13 0xb78b78d7b56bf870d5d01ba7ab866981a6c7b36deade1673b5ab62c38c335310d79522fe56e110b5b1659c3b4776f47355d3740c3285cd19a7cb0e1a31fe0dd1dce36ac68d6f1491b61321b6509ee36e57aba2ae1ee34d6f63c31e45d6f1a11d63866eabac582a4ad19a1522ba488ff039d491dc2a4ae922eb8cd83b952b39ba1a131e669f2c3b3a3623ba6f56b056ace0f559de501a6b3a2e6ebba0cd854b66b395b7955d0509ba1412a4ad6f41f2375b90c352c19a71a6e1595757367577076b7a39e2fcc7b3a0dd5742b47c84687a9da6eb7ab586f56b19d5757362c2b40995241844c85d946548769d24881b4549420cb2a5670ad3a47709909919aae84cbba0ad3b5bd6bcdd0a919a7cb0ecc85a8244524b51d116f30eeb952ce91a36a0b21d65085a89ace99a17f316759da17319e3fc37a408e2f38c38c3afe5cdd117707f9423a4eb1ad4c58f2b595)
(k 8 12 0x39a0e7196ad8e6b16bb80d59c6f19535ddcd37abf8748ed05084e9d26ea66b9819b275ab5dc63c196c9aee5bd3322e0cb07cb9ad58114dd1f299aee04e9f2c78274f95dd736659d16f0a119a1961864e8cd3e456d995cd950725735641375ddc506d73454cdd56cca8bf82ec5faee6e861c32cff1331a65baee16e1766d9c90749b6cfae605b93a2a45ccdb5357f56c2ee9d87b9bd5656f6744ec1727a855d9b3756b056c6bd8b2ceb59bac389d8f51876742b65098b0b5b366bd67375776855d))))))
(br 166
(br 188
(br 124
(k 7 12 0x1ee1a40509b6e496e3549d19a0c9b9a634da93a0668e24ebc205788f21a429723341b65c93ad88c206a08f1ced582744cce76ad8f17f0e72d6c7b3e1ca085264d364c650c98b134c0cb204853aa4689d43411a699ea5482e6b58998b9b6e73b36042b7adb86ddbd5ac196db9cec785d836c5baeeb58db93339d935a41a646833c6595e3dc1a4548659626990a09a734e50b733581)
(br 85
(k 8 12 0x2e4af2341a6469520ad34ccd19b0ac9ce8f832c810bb43454b1e1521a65da764e85dd3b0a59cec7856aca15ac09ca30264cb5847d7f31e7b86057f2d69b8cf99359c1461a6274cb0f72b46902b4e5604990d32a47306394210d1a4b49620c732c9d0346d11f19f11f275bd1331333fc30ce72bc5946389d996266739ca1814cc17e40aa619a719ee3d80ad334d347c0a764d670d31ee5d8c98671967382bd9b05db7ab499f1bd1da29d935ad8f0cdaba18f5ad695945ac335e1036ad6698f70a915a284e5604cf)
(br 215
(k 8 15 0x38c15261863ce69b720c99916de830ce72bc39c2ee419da13354c9d84e8499527391615a619a604e916b88813dc09332ce7073926619ca0ad1a4748394ad0754652643493a32664427472b1afc81945f9321a42ece9784610c3061996a58da99a18f31af083b4b1724bb1e40c230cad0589963c81842ec8b274e95a43d4e6818669aae39c1e95ac0830ccb0cb2742b46595e09b1ea4c8c31da699523685dcbf1ee1936ac738f72ec67ce193330c193342ab93a15a274669ee71866c97830d73266bbb563220b72a4c36f416b30dbd0c993339cb911f4ece532c7b0b90e52a41aa2585c85c8f20af2b4a924cc302a4ad34c2b4e53b42dc2341a64d87195e4297210a7347a94205790a0ff32c8d194a922ccf)
(br 59
(br 192
(k 6 10 0x368c78c7b6e458669dd19b57486836d7316b38dcf099aee5cdab2bc63cd88b5b3e33e16b66d8f7dc19aae86d0b72a5770d1b22ab9a63dc0a32b5a30644995dcab9a615764432d9f5cce5)
(k 8 16 0x55ccb0a97f41e432ca96d41025787f8f74cc4cce188f2d65495a1ce2dc39c588be1b410d39cd30499f339ce50739061672aed5932684eb0da6583698e157684cf1a11d61b44586d82dccf1b6768a706d27445b5615206d2a48536269828c793dcbb0a9036996f2832c790d32a5b518f2662665495a66bb60612d25c83493a36208533c2846d6ac56cb597f67c67d8d1e40b705f63c651330b72bc3d0593b4850cb1d617c9d0b99d633c33ce70af55cad07f95e2ee55cd31b4a90cb1421a45485492f196f28754a96d42bc998a92b4cd7242841a48686d2742e62bc22d0d2e413a309321b566c1b6c799b434791532e61321e50d7a40796f440972b490a1967f4da8ad3340cb19e45b7a1961963685cccb19a7584999ed58b98a315732ce52a5b70ab90a10a5885dd3b2745fc6c59b34267dcd0b985b9cecda1a0da32266c853d55d))
(br 228
(br 20
(k 6 10 0x728269aa0c352c55d5d0c7061aee658ca18e1935c4cb0b9aba132c989ae681a5bd3aa868548c9baada93a19b3aada99a2ae184a58c09ca1ca204cd039dbf1d555c651d51846446d2a4ad)
(k 8 16 0x6986d0810da6a834c7a8da16b0c7b56ab95e0cf19433c690da6995a5486786d9d633663c1d6c7b7a4582d6cf8b5b36e6866d6b63463db51596ac132d1bc20ee8debb839ceb63dbd2bc0f2264b10da876b7a1a952057a1a758cf2e4204204b90b5b6a73433dab1a72d6de952569a6033c81134b9162172569ee4285b869996066dab754a96d41020a755caf2a4ad3346042a47b19e32c6a8cd0b117e2846d0e717216b60499073ab65aca92b4e510d10d0bb204ad0b221a604309320bb95e9d8cf056aee6d8679165c85d8eb36e15a3681ce56ad20812b4612bc31cb485d8c2748d581b423c936ace78c24c830830ae2574b92742b42c99a1421ee39cad0b21aa1ce568569d60ad0c3275771ecb90569d51842b581264e509d0de9426181949d1425d813e418659b64e87386d946428d52e422c2657d17d0a119629d8f1bc3ac369263b4b11e443))
(k 6 10 0x394ad0a595af086ad8f06ab662c4215b564c0b964c748cac68574284434cb1a4b1784790d519a0cd1e42906692f1942687295a34b621932bc395b71d20791b47296217711636c852e569))))))
(br 180
(k 8 15 0x23e0dd96b5dda36040c2d58d6899b5ec097d64c302cd86b58168c346dbb3a052caf1b6d68a58db67541074b02a7b561a630d1f0c30a921aa7b4202dd7726cb595e05696e57833a4eaee65a1a05c9b632c68cc996ebba3e1fe5ac5acb702249d15ace91f09d32d773a5335fc17ebb8354728a94cd8f15d16b07c96e4da66bf85fc5b86d834c450db2bcb718f32d774cd0d0638274569b61b665aee31e73a66748748245772dc1cebf8b730d1f5cc0e763d732fe0cb47c748568b70b732d0d5dc10d5cdb702dd0d4cd7730c5fd5d17f05f8a547d7753d911930db18f0c9b5a6757f504a7b5668567)
(br 172
(k 6 10 0xc0b22bb8c09912faad864d9d2fa6440cd1cd72474aeed5b02b98245911935f42feb98b995b5dd813b4326ce83dd5b6056b19d3226855d)
(k 8 12 0x5cc5ad8d0a794a2a447c342ae94f0c8b9a9989a2ba53d0d2141576ad0d0c332c2bc3b96e4eae21ca2945ac1bc3295256829eb895d134568aea1a42b022ba15a724a78a7ad615d7257f6344c4488595312a59115d0ed2ba1dabf94f1e418d3927545093a32820c6d9da322999ba54ae21723742ec5794a2d60650dae79a6055374528b584c8c21b4ad4fc1e4368ada6615aa7b565485aca5034ca9264ad0b594a2b5e90a50da15a06d2b4991da54bb248b027481521542759d1eab9b1a5f42ee0f70f75fd9d5ad8d5041671858d0bfa82356e685c8a798d274617241930dd2ec7921ab985ad8d59db10c7b6a5f437453cf5634a95c42cad18334698f756d330d68f70f5172c6ae619d724b298d5fc55c32c459ca3dd5b5ac1a64286d99a2b66ac509963a54f604f9))))
(br 151
(br 178
(k 8 14 0xad33a18f2d6ce891045b3a54a922d633aa49816641815accf5e406d1565d9aa0895a4d11691791e4cb06e8f2245a10fd8bf8d178dab0bbbc627e55b46066a6ebb85e5b7302b3b667f8b48a90b495a374bb0dd4dc2a4f506eb321ee74d6963cbcad61d21d2c0830eca952a4866859dab33d793b4e3026ced33c63c7f8bc9673b4eb0ff18b5ac3458f5a55305495a354354524b495ac781ce56ad22d26e84c8d512c0d22245495a37ad61790a9524ad3b43746584c9d65b9862de31c7b8cf0ed1ce618374a719e14e668c7a965bccb0375950e9665491e71871ad5ad8f5a42962dcb58ed33d792ed73)
(k 8 12 0x76876aee0f96b58f59c0b75cd571575ac2e67cacec68728b99e73e4bbadec085cc790cd6c4a482cec985ad8d5ccf9292062d8d5acf96c4850659f26a8428dd3a5710cb21a334654b3845aa66843546f4ad21a3323dccd5ac0bb5cc51aae5b8cc8749167699e02655331e2dd8d55c1933fd8d1dab39d6bc8b98b70a9b0e7f8528b71935c4a98ce8e2f38619536ec18159ccd37a0ad59dad63c61c372ce864cff19d5ac7f16edd859dad0d11ee61c32662d6b6e4d6b3ac7ade2922ce5fc7116b6ec5ac2ce61ba618759d9363da10215b53346f50d5e569))
(br 171
(br 86
(k 8 12 0x549d22ee2eecd8b7aa606993aad85896f3a56b5242facc8c79d218f37430cdb187295530adb323a53b01d2678dd62c68cc7ab6f28c6ace1b963435ee28ceb2a1d2beab6ddad6c085ccc9ad64ec5acc68ccafae28d505f4b29b6b584ca76368de98f2fa292498db1af3fa14b2a5bd0e9152beaca08b1dc2de458be932d7a7675818834d532d6594a90db2a63fab296b4341b6a98dcad6c685491f1d2be99ebc8434ce9222fa5c83756f19138a392ceaee8b8d082eedeb365cd9d5ac0dd1d6ce93221a5c8e96546ac869f93926043a4cf5e559)
(br 106
(k 6 10 0x1910f92f2b8b1a0d12e2564b515b1f24e8cd5f42745e58d09d5f4f50b38e95c431659c790d0aba08583446b2a48ab26e85ac574cf16b32a7c823eb9850b922bacc8f21672ec574af244dd5659d)
(br 116
(k 7 13 0x588588da0594dd2ec659522c45c90a15934c9d0be90d5ad4f15919d21aae88694a2b22a64183095323c2623097231a2fa135e536a112ce9a62d6332ac9964e85785797e3762740ca1cd8161c126204bf09d2dd6b34cdd2645642f25d8a95ac5645650d33aae8a50a9b0215321c54dbb57454c678b999604090a194a934d6b37454c5ac2fab59762b6ae82dd6b5bcd30e732c9d22c2f26755d1b51596749d15d2fcb5)
(br 91
(k 8 14 0x224c08bc85e50d5647909b85dd5d15c574244891f257ab2034c8f5accd13aa4b3a0af5c43e5796c4302634cd00a962d6b29c5951765447cd1374191564d1068d652a579434179635f91592f22f2f08f21723e4a4b0216b5e4524dd07caf24e952e28435710b2b02173435713e41f25944e952bcb620a93027c82eeaead6a486043e5c334c6f4d5b2623eb9ab2ce90a03e57921452a1a1722d630ca708932c9d15914a2920ae5295229211f605592145649d37499)
(k 8 13 0x4e9e11791797847914960414a15e6689d5643344ea92ce82bd710f95e5b10d10c0bbaca8cd1813222cabca1a1721735c4c09f22d6bcb1a179634635ab17961c2ee718bbb46f08b89592f22f2f08f20bcb1a575770f94ec64c2f2c6b9e61d6b2a429273cd330ec0b8a05cd8d30ec08d58af1b6b89f216533c334f95e5b10c09f22d6a485cdc9302acb3a428c686daba13abe83e5812f2b286e88f1932ba634beaf29d8a483d46d0dd28431a7cacec08be90d10d3e5795ac0b28f2579ba17939ceb17d0bc8ee302d7b8a3222e6ae96b6757756499)))))
(br 181
(br 101
(br 78
(k 7 10 0x3959d5641a12dea4afa9884c98d1595bca51711a117d5bd49199564dd0bbae65fc35486b421d216e3fd7f29eb785f5495e5690b70997842a42ee638a615245b7a1a15a5870bbb3237abc93b31e16eb9b9e22e22e6394633a1ca1caf49ce1ba674b998e35e53cb764d5b)
(k 8 15 0x29242b0e2ba1c616e9990a578568468f2698b49491337845c42bd691651652bd4961c2e23c94917722eb49a6668605490b299a14a4790d5a4e505db1a13b5fd6f0c3817c6d214e70892dd5b19d187524e3053b1a5bcc30ccb0219d525870e91696057f4cc0bb6842dd6f0e716ead9a60b7302bfa662d8698ae95e0ad34c4ccaf2145a4ae9813941a6ac8869315a40a62859d524cd1c5bb022c991652b4a908d23c1a64c8ac90a3723e4a959cf51591991d2595731ad2de594b8815e429ba334604ad284214e95240669425fa2e1a67b467d9339c34c10a5da1a1ca568cd2dd5b0c39b12ec2b2ed99a2e2c98c6b02b3b1e1935f48686699308522c2dec99ca1a659c34cc99ce0b1434c71b55b01521b4d093334c85434354cd3e415a5782de348a92b4e533d79))
(br 116
(br 105
(k 8 12 0x1521b6b283b44c97eb990a0dd36caf09306e95257ace2ca64cca8911491121166eaa611255b0e0bb1726d8449561da678b786eb3a1db21cddafe5cd870871265945495d05c99e3758159c7709306e9522e64e9b62ac2ca1622a5e721c2a57933cc70ae96f59429e49b4e1ba1321ba28ce7a924ec7719309d574af5dc5bcad80eee1bce63d6504e9ba3e54961cb701063788b2a50d0c98da10a33a724a908f16ac99f24e82041b4e49165d98105a8da33ca92b4e7)
(k 8 13 0xb728c15ec38ad8af4dc2745688b354bb0c7821d8754c8b05088a16e2058f0b72753302b5330ad2643625686e86eb1e419165d9aa738c385790e4dc176739aa718438285334fc1264c85dcb395a9995e0ad21c5b84ec9d0a92b4af2e41734fc851332bc26638c4795eb38578692ca54ca0b0e266133275bd0528f2275991bd332b38bf9672e6c38ee1654fc1da274e30af4cc4fcc3ae6bba6e0ad2bc2b4910a51e428c2bc5dc774cc9d2dcbb36c0ed1e59913713728d3f0a491613728c71a7e5482b54116722caf33c2b65a82896916a16a7346d5741336053f43422c6058719e2ca9f9da0af1464c85d9420a37f454c39cbb146dd9372a4dd17d39a1935f46536a0c3b2a5f55b3745a49884cce73759d04d8ff2ec4343755b36d73274c7))
(k 8 12 0xceb320c398f59c3e58b665650684adb32bea6218d5cc5cae21220e48f2316489baca8bf97315d7159917f4060bbb263cbf21a63945bdf305ccdd17dbd7242cebb8c797759464d5b6659d5642e6e49990ad1b4734699f22fa3341845c95a67af21ea1655f4ad0ae965664be8b2b426e86b4bb9875cc5bc36e5bcf929c2dcbf62c13379cc7b16bfb3a0b91ea3262e4ad5f57904eafa2ba7a80da44afa6f4ad0594890f73e58b6748f09d072aca448b94c569)))
(br 116
(br 191
(k 8 13 0x1951ab31ec6ab659cb882b463c9d6b42ee2b6c793acead204e91213ab4b3aae85dcc38a795e4fca316914624c3b4b795d6b4c8ae60a92b44fced38c6043883b43b4a921cc0aee0ed604a4ba20ad2a4c095d5e459c59cf69761dac0b1e69aca2f203093ab4a823023324e8912641815dcd309d31ced16aac86746e98e0cf2ce19ebb9da10e11eb386e98e1f2739321f25a9a62f22f2ca8ad873af2be8adab2cc8a48a48638e229275c31cff2fa43bce0549995f54904c9ba3b5817440db1dceb17d3e57961d530594dd6041d6beaf22f22945a49d10d15256a821760b72ecdb1770dd2dcd33b53b)
(k 8 14 0xcd85b8de9cec7ab659cb895d0c7b5a35661c39c8fb16cead20dd31c52447d671ce167112478bba922fa73be61773b5cf34c59c738768dd31c3745a8ed34c2ee438c71ce4eb5631e5dc6756766417e31c69c936041da5f82d4d321c5f46e98ea4831c530c71a6479cec3aa62f22bab485f45f57956c5bcbcaba4c86d8d33b53b05753f604b48ca99d03e4e707c976b9a66cc8c583e59d4cd6927467415a69b0218ecc96a2ba30276816e5d9b62b64fc274dd31d3324559))
(k 7 10 0xa09049c95c4f90ad1721ea3c8f90728f71cd1e55b7242e43d47917d0327cb62bc86e86e9322ba0af675c78244483166eb2a3262de5e5ab5f4344aeb3ae481baaeafa16f375957855905f450af2ad8a086eb2aac8564449ea6755d6644ecb29ad09d5f45f4ae9ea2ca1595bdbd06f162be95a2764c413abe95959cdd207099aee4ede70d11f27a8ad93119359d8f67569)))))))
(br 217
(br 151
(br 97
(k 7 13 0x548bca921527a831abc8caaca988dd1392f2a69421672b43756b2bc52458c1169c8bb3556b33c604bc861d6552431aca98f30e17ebb81e5990a961c45aca181325670a958ca10b72bceb0eb0a91ba32a375692b43743ac2e5691744cb1e2c615ab298d18d163174cf2d23756b1730ad4c4758dd2dce702a47f39c524a70549ce29c6f0539526480fe5a467952738668e50e51cca75ac23cc18a72dccb)
(br 113
(k 8 14 0x2a56319359c58d8d0a4ad62ee372ca84fdb533ac18ceb42b3b022c621a1b931e176bb9da1d8c998159c64d637d42aeb59672c634259d4d04399219633a655b759ceb16308b32418e45ad667bb62d62d6b1b1abc82f2c0ace2f2176c79530638af2a56339c22e2823b9951b760c6dd790bcb72d0ace17972466ac6658a99a10cab3abca92b485d82ceedaf245832ad086e95eb394e2f25a4d109f95a334b50cb18e4e4345810a68bcb4263d672ec6f05785794e5886e93216210a4c9ce1ec1764490e1a219a5385a97e1632a4cb1767f82f254a1a13218ec99393745e4cd12c31c9c98117637ad633206795274b0207a98b665b54e45340ad1fddb33d7905e47732ac3a92768c085d8668b4976f18860b5604668605ab09f1fca90549da29c5a9763b8605e30c0916d098b181265af32565)
(br 93
(k 8 12 0x21abc8b3b5618d5e43fc2a88966429dab2bc0c75e5672d6356b493a06057952d690caa7e5fcc58d3af2b28ce8e719559430ebc8c9605670a5aca5ac0bc95ec9b7a0af1cec99b76642d2a09951810a715429da70af1bd796ad6720d831670e7524578de99919e39c3b18d13131e5356570c292b29672d27f8bc84d8a739d8b0b718e2d25384e97939c1495e48b05caf2cc85257914e11a4ec5c932c399615a284b58990b2a62284a73dc730a69161575e4b493a16565433ccf94b5e5991a72d232aab9676ac284688abaf27b906b98b9862ca70c93456916b6343ac316c09691e40ed3a4cf22c31ec59eeb2818f204b59ee7c8648bf3ac1421da664e922ccf5e553)
(k 7 12 0xb18af32432633441ac62cea9859c4360cbf0b38b1883284ed039d792045c96a678b58b58db98159c4316b2ce538b58db98113933d6720c29c14e4e8fe22c668a49ca19e2ce5395e02bc43265830e5179524284af29c7306acc705ec18cf20d730e714114b19abcb560cd5e421b060a9344cf58ccb))))
(br 156
(br 188
(br 174
(k 7 12 0x4587b93b2a61a15946d56c3d4ad88b07a95b0c322c8f7bc3d4ad8ab9165d8618cd0e6b0e5d86d9a6e1845830c8f7bce187b9763d830c66b860a13d4bb1b54d0b4b621a6e6861869b864a82d4668ee342d7b3a7582bccb0bb11c39c134cb16e508b29533a4cf)
(br 204
(k 7 12 0xb385dd492aeb581dcd7ace05cd9d6ac5ddd71dc32cebb5e65565141116061942568e963d533ac19615abeace3022eeab8be866bba22d495ac1430481c6338d32b4a91d2b2869d8f1aa0ad3b4e954ccf026c2c4651952b5fd3b40b9996459521ea2b4ed6f463cabb1a3b65ccde9316755b)
(k 8 14 0x19d0c22825c9310cab7a0cb56dab1ec6f418d32c776ac6d0668c79a63b9953ac5944586686198f2b4af16734ccf0a090a11a2759d31a11e3a46a833cad069b7a634d521430c3d9312754d0da98154c4ed410a0afe32616724d9d54dd126231a2765059d15e0c320c654db15e22dbd0a6bfa1dccab563d8568cd15334c54daf32a758618c0ad654ccf2a5e90699aa0d0972698c71344685b87585c9a62685d05346f2e66995a428638da17353463c2354103acad32c67916de8368cf11615a3ac368cd08b33c770a999ecab5609b23c254e90ad4c426ceb0ad33cd32a5d5058b4215e33c2bcc31b44c49d1a11652a6e895234e5cc6545cdb5774cd0eb0e9116679da2ca09911a33565276ed9a76742d6988595db2e67585b8cb2623a4cf5f549)))
(br 152
(k 6 9 0xbf8cb59c18f6b5775a41991bb685495f432abe8a4b5ab4ad61736c45cd7d53465459d870635a117f35ad896934c3066dcb39f2342a483798d6b5875ad65)
(br 206
(k 8 11 0x18e6e87b8a71ba574b70bbad21592746396a03e49d5fd695041bad88b9b32ae9d22fa1f2574b48aeab6bf88b88b8d0aba3889ba820cb2d2a0865a2e528665411a15755b5dc8f0578539ee2fec1aca2b619930cd3aca342ae8ae98b2fec68604d09f230245c0cd29609505992baacaee16516568cc3159654aeae6508bf9ab1835cc2feed9a704e9f235660d995640db5fcc5b56b4a8231e2fa69d5306192a3e5594cc5dcb487c8d5bb669d7d0cf3321967cab28b8679731b15fcad9a10eb35e5cd8357567)
(k 8 11 0x31a16b1c5a15fc5fcc0ab60bbb46ad8c0ae629e1336844cd815fc605736bca10ae83b4db0b52bd655fc2a65ad8d5cce90634f95646855d019eb5b42604f526e63d6562c5ac698c0ab62ee61d650c0b46302b98d086b56b60416a78599342b2b5e508604bfad62d26055b3560b566415d2445ab32f89d1594e906546f34eb58b4b562763ca3ca379a75ada109b98f664665e11e56856562d491690dd0b29ba4c8634f92ca5a48f62c1ba5a431cab9375ad8b0b5ad2bf853434ccf3b45aae6748de862d6b28261c61da1594306d6ad20f9264668ed16b6b58159db5))))
(br 166
(br 116
(k 8 13 0x264c08254b7172ae9a615d5c433c33cd55e452d69033cb925452b02578354ab1812645084a97263833ca10b89426e8d517119d604b494a5d81d6bc8f25a432c7588f98e308b89790d68c25a5911792d2ceaba0cb3ac7bc4798ea585fd59141076afe1dab9ae2e48c882bac8bc2ac8116d598755cc9af230843579036d733b5711e4266c9ad25d93a33a2bac887659d15d645690868e6aba6b59109995e15a69b3ac092217705dafece84aaca0ad595316446343d2ed8ab9733aae4b6a0ca05d254b93b2595915c4644cead2036dc95c42e6dabaa1f2508ca19337aea863b3a8683d8da8a11b4ed00dab59626981b48f1655acc708b33c95036caf1165f8408eb0da698cf2b5791cd0c392a2b4c6af238a2a6f4861c6eb9aaeb221a66ad9d604a9)
(br 91
(k 8 13 0xb9b2209989f186cd8679af262bb952b882bac8b5e32286b021b11ed19e54b2210a33427c6193376d7115b376645810a795e302998266b88575916047727c4c4d7986e49920b5b1ab98c6a8214219a5fcb9a624357104a8b590a7650d0c1ad6ceb027c8c88a123e1cd604c8a1a2663421cac0abaceab20c3916c885ad7f674302342b2ad61654fd912e653d0d5a44343dc126db8152309ca4186ac72aee998ab8998ee0c0aee99956579960a11e4394b906193a394a90b97f42e47736c7b04f93229c4d9373ac36c1ec6a9261620f25c9062ca35429cb134ccf0cd072b1a069b26428cd0c5c90db872b2704863d572d6e4b6206dd776756b5a436eec8ab93723c33cbb0852e6594635575aca90b909539461c4ccdb19e1726990a335813e579)
(br 106
(k 7 13 0x131141098b9ab89f20d7967644ceaba33ab5ab233a28268453cc19a1645675a42ec2644d07caa64e8cd0574771932adcd31a13b3959d15d1f22ba2d6f4b4e2bac885ad9d635e10aeb9a1e12bc72b1ae482b5c909d1dc15a7286792a558729322e41725d85799e19a659f2d88c20af0b119c2acc705d8da33c7732c10a334cf2841ca269720cf2ac6192a3c87c87296b1760b132c790a71767c88e15e19d32c791723e48f5a579)
(br 86
(k 8 14 0x3622e6c888f90d6045942fe6dce488f2a5910d89526442d686bb2c09920e5634648b910d042a1a19a72862d882749505d93a868a584799a26452cb9394610c9075aa6f48754b94343b430c659322ae1ec7597272b0218155c6056b0990cb6dc9989b86daaee481b63d8cf394458679a6fe8ba3424dc5ac32c7b0da1da678ce1c633c876bc13e126369a61fe658b393b2a67582bca733c772a5790bb875b0e54854bd226661c7b833d7730e549ca3261ca32454996122684c1830caf1967286ab385fd9d1e91653957923c53c29edbace0bb36d8706795e59c6058721c32c9988309b18633caf29d0d5a42f27a49505dcbb5ac1e11849d5e50d08719e17966c8d1331dabb8c08af0b932cc339559)
(k 8 16 0x7c9521c6579326d83e4a10a96f409d5e4e52fed189f30c29eb88a09713027c969133564186a78a5bb26044cd6b5e43424585c9a11792bc172bc9b661aae1862f2674a914164c186bca960e318370d795756719c4cc322998c8a82429b10c8b92988a096b29e4786ac21a56ca976c4cdb7069a66c0bb25c45daf2116132b58bcaba53d570bf9734341732ecc1a761812bc669b6bcb0e1323345d82ed795745e42bac8b06dbace3b87f87f8e61524981bca92ce4c4394ab17f0ff2763b856d081f25d81dd791f254b0e2fe5acd309d95630ce52645ad330698de31e6183b9fe1c630ccf2bca70ac8acb0656c394c09652d25656b2ac5dc30e4285499a0a91b42e43b8f64eaf215d266bbab216729413a2950d2e459ca95a4db0cd09327429459c29d0d2a5693fcc7)))))
(br 171
(br 106
(k 6 10 0x5ad993422ba09133c6eb2a03a46d78c3a4af665716441d2b2a620cd33c7c83e498b6e1964c5b10318c31c6c5b92067b1a369317e4610d0ab633c5f4669f2cc8d085d8da36e0c354d1f1d2284cf1e579)
(br 101
(k 8 13 0x19b0578e2e29b11670f95e57d0d318608914a4f83384499a2ec8f38d770c8aee1ab3e419d59da139c6359b654ae815afa9ce5dc1ca738578e55dccf0ceb027caf2ac8ce98d08684299af382bcd318633dd35e413253cd356c56c4357917330f0c8bc9872e7039ce19e53cb398d18156d9b0bb19e2f271834ce356d775ac19156d810eb10d19a7caf29d8604f90aeaf2fa98d17956453c2b453c7732ac894b0bbb2227633d792bc1cac995d15d3023b8f90bc9ce5ad95265f905e57d7645fc5747caf2d882ba3c856952bcb3ad085b8728b5b464985485794e39ce30669f233aca986db82b5950679c6578569ca10a2b4cd36d65)
(br 116
(k 8 13 0x2b6399da264bf0ed2e40f924c992bc15336c4f97e0672b462ca4916678b50bf15d33caf38c6042fa648bf30e4c84fc8513aae85b8bf2d4eb0b58738ed16ac992609d5dc73810e458bcb324fccf5ad73179023c871da6d93a15d1f26791604599ebcb5613239c6db0ea984f8c90a50af15b262439326d9c65d83e5792760cf5e56b02a5713b42b4b50f92761995e45e58d5adc92ec2c41526790e11e5b8c88a9a920f92ed8b2d46643c8910be8da3e4bb0912141f2bc9524cb2606d2b46e8153374871926ed6b0ad5e48b024ceb2b4b50244ad33c19e4383bb7663cdd3b5810ceb1a56c3027582e48533d79574d3)
(br 91
(k 8 13 0x3343346358c4ec9303f9ca11f0f95e5595cc5946c456af219a322c9b3ab19b619e6ac578bf8eb19e19ec992604e9b60cf5e4f7565732ec27c31abc9f25f42bace8cd97727c2f24288b9952f2ce9f20a73ace75645e53b067b3a0c0b16ce98d18156c43466af27c8869310869f2bc9621f273ad615a0ad2ec3742a44f9da32a244ad0dd2659318b2f22f2e58f697d645817645fcc88758f95e5b10cc95d5659d594d311f0cd3e46e85da6223e23e23cbf9766d8988dd39c29c29d653acc3)
(k 8 12 0xd88ca9526e456c8fa9217d5dcc68a58869990f6a1a64b22b2856c5090d6ec675675ac06d992b2b229db021b62765ac6f43957d7646d19d1af3a26e58d1bd0e5675651c935e5cd6b4c419d655a71bd1735f48683bb621b6ceaa60ee342d7a76758dc8a5b5e5f4152de872a1a5f4ce8beb62a98c08ed86f19569ca91a732565054aca54c33aa48a92842a4ce98d4c430269a1ab599ebc832afea1a6f45e57d0b597f2e6da88fa9210d22eed8c590d655917b4654655ab17f322c68c08c09d6bcb8a3260eebb82eeb29a18449111718d5ad9916b32a5e58167559)))))
(br 181
(br 101
(k 8 13 0x7c9595e44cc186578e56dc39439469b4e5381bcdb1332dc3d4bcb6e306d398e1ca04c94975d5b34c5756339c1e35a4bb13373c4cce51312f269a2ebf85d8d6aca4cc4cc71afe306b9b0e07488f7dc5fb3a17614299b5e2c62ec37a5d8d319d58ce30d0a9299afe176b980855253310d292664e3176988564a4a6616e2bcbb3e42a45d99ebc8335cf0cca665cc9d1ca04d90a7385fc892dcd356d770bc9b72145c4306b1afa2f2c69522f22b42f2699636e45e5653354f1810dbafa326b2a622ca64c1ba648b91eac0b6a0394bbb26fc832577306ccab21a63d5816745f4b999d19d176335990e7b32db81a6869bd594ceb2621a675815e567)
(br 106
(k 7 9 0x1735c462cca84ecbf8dcaeec5b1aac8be8f52e61f25a5654c4332332aea823f22ee5fc316c9c52488c19088dea82bbb32ac82fcb9aee3422627a9635fd6967426233c718bb88534d9303dcd131a468b999d274569760d31f2665650f94ec30d7333579)
(br 93
(k 7 15 0x17334e31c62cb99ce1fe69c4fcc718d3760cf34d7939d7f039c1bace8b9b1a6048534c4ccb9a7e2665790e08516ab299215e1ce3e4679a6bc8698af17d1335a5490775cc9d5dc332b28332ac981262b2bce2e64e8ce8dab02dd8b985aaca64834ce70b29da6784e9f2bcace0c959460426264acac58b2afe192b98734d6b021ba3256552587)
(k 8 12 0x2e4284b704284e88716e30b261264cd810dd1952caa482fcdd13aceaba5786785795b0fe33c15ac097243833ca115e5b8418bf19356ca098e54833c8513a2d40af3fcbf0ed33ca90c0a662d260cad8f64c43b4cf31cab028422c772fc679520ad2fc22ccf2bc6042a5652a62624fce702bd6722ccf31ce30e32b6292169524c709939c850b91221f25a85889f8cf3b4568dd2158106e85b9f2498739c61776645e58d56c6785f4b9aee0cf2b4e77241ce718cf17956d930adb3e33ab383e5332b6dd867af2c09521813746046e8bbab60dd665655245a4266bb9ba33d9d574d3))))
(br 191
(br 106
(k 7 11 0x15e32c558638af067aee31cab15916a718ce86384c8a734c9d09315e14e699ba4282b25a4e532c29c5e51f2b66988b9c639b262b22b25a5911696743d4b28b4b3abcaba18d5e419e3e5790b5565cd0ad9ca5a4ac95a2b21ad395690af0b49a65385788932cf9674cd0b88813a45c4f90ae879214575c90f96c57915d15d78418f3451f3165e5c95645c41a2c7b2215b3d4c7b3a2b64ed795a4bb)
(k 8 14 0x2c60c7b922a50d1f2ad86b5675c439c63dad0ed93a2b59d5a46755d0a112a2d41a65480d32a5791bc5e4992150d02a43792634d4f1493024c9ba152152a78698912645a95a2e2604a481d9214a933d793b5650768612ecae87695d24409d435415a40855745a95e1323b45a9a6c0ab206f59416524cdb4dc2d4374ed0f60bb2a4b10b4952a096e0ad96a264d339d3b0c70136678ee59c33cc73b421c605670dd31c23c7c9ce4c84388f1d613a7c96a698bc839d7972433c36ca49c6c995d58c5e45e4bb0439d67193361d53))
(k 8 15 0xab0b92a42a565031cb921431ca902dcd32a4ad0b4b3aae85b9952a617963c9d97235a316cead24e831c85152152ae815e5f95256821cb916e35439c5b9960f64c423e5d8da6393a30a8221a5e4ad85780872bcdb59dab30eb48ceaba1762b6374c754c10ecc93f06745dc9f8c27393a63839d671691ab15a6346755d185772bd594cc58cae85e5634ec2c65dd412f2126c3aca33a244ccab21f2122b29591634ec2f28697d0d42b26d93b12dab04355b5e415a3026e9b61670dc428bc9022dc4346e86a73aca122acb2a09db626055d13b2b24e9720a92fc1d634d770b3b025258721c34ce709d17d1b46e98ea99320f62940552dc2146736c284e32fc21c5b95333c2dcbb067aee19e438ca8cf2dcd3056c932b2c0833d5352427e27e3d8992b242aca639da0e75643b439cad5943ad3b17d0a92b439c4b0e31d630b56056aca7f8569ceca8574ac9ce4ecb90bf061c9334c871ce09d1ecc754cb5)))))))
(br 156
(br 188
(br 174
(k 6 11 0x5946f2e61b62a67bc8f16570c2fc54dc31b55b069b861fe7387a95b0d318645866b864781c6f99931937bc8f386186738f631a39ad08daa68e68b29d22dc0a95959915334dc31a139ccf)
(br 204
(k 7 11 0x3b4668b5b1a0e31bcb985ad776347b039cc32ce978c68e299ab5a6231a06db3a634634af0408b6699525685a824c204d32b4a93b42b45085b8d55cc2b58d334cf0a919d634674675a7141634ad034c9304c9a63b96a15a549da30208f24c50b4e13b70d8d334eb)
(k 8 14 0x34c308668533b2b4823db12e40c35cc6d873b1e57839d8f675310cd1b62b64e8669412bc634998db59c2d6b9b6e3d8de8c78611d16ad8d1b460c3b5af15719a3b5953ac3b41ce5acad2bc0ba4a8ed22c0e72d64295a6999e1412142826989896a2344eb3a0a095e2d44699e11a75b1a0cf6fc6f4511aa25e0d237a5c95a0d36f4c69aa42831c5f0f64ea9a19d7441c8530d09a6ab818673a9a2d697a621a159c6056b0db55c5ad3108b0cb18e4eab65a47b08b15e2a669834cad1da335af32a7581d2a692a2e60de32a429a65699e54bd21812bc698282c18c7bde70c6060f5346f07a4b731e36d4d0db0da56ae60c99a67d54d1da0369561a62ea9a1a656833dab3b46f1c30db31e578c78ed22c31eb39a6b9952ea869839dd15ccd387359534e668de8699d61735ac4599e768266d0aee152235650eb19eed9a767549)))
(br 206
(br 185
(k 7 13 0x6993a2b2ec8a50c1986186398c76041cc63baa1860c32bc6984a8855341a66591a0c314e5b8cb3345706591a16e32ccd1cc16e698c3274f91670c7b62b283a5335a41866d9c5604a91653464cc54d8766434c6d822d5939c3326d95970d5d)
(k 8 14 0x56d831835dd61099aee1b661d83574266c7862d335dd690d1b0e1ea63d8b1c35fc6658359416e27569054cff16ebb98f56c30c62d690db0a69c67fb02d58c98a9b0e5fc34cb70cd22e264db59431c2eee99862ce56cd317f15772cadb46069ad2bba663782d5810658b711eb4862d697f4a904689d32d4916566437439ccf5745576c5a4282c1ace15aea82bca529a1964681c4ca91723ccd0c18b730c9d3e456cd597f0c31563d42849d04eb866d98b60c1b6c1a2e06594a39d774cd9918308f386c597f57559036cc32a660d651bd356574c0ace35634c998678a0b56c19535dda718118759c534fe95213356c37466aca58430654d8759cf91772c21873d470d8f59599061d672fe738c39671d15fdc35758d))
(br 152
(k 6 8 0x167067ad62d67cae6d88d686e8cd35ad8863cad65435a7185dd871ad5acd317f2ce61b42b28c38698c793a37853dad65569)
(br 218
(k 7 11 0xf91d626e2fea68c1be61c8534bf18e2d6658da55c1ad60cc69575845a4634534c6b5a302ccad6bf8998b50d33b5733a430669cacb422e630631eb9aca0eb19a091264dd774deab2cc80af2646d2ae6e8ed0759da31e4de0d6b58118f2d616b5ccc38b5b727c81b5b96b4ccb1ab382e6e6b321ea1dade86f5991d63e5950374f95ada1594b486e8cc9652e6e6b026358b)
(k 8 14 0x38c9b87c93a13a3289509d2b41777f4ed1955740b49a6bf97717760c6f18369dad0c3b7608534c5ab1e0d33e45acdd2758d3a40d3bca668d0863d65664dd774ae82eed585a58f60c6f34ed686ed8330e2cab9b1ab38684cabda1ba3e42763dcfe9f24e8342d89f2ddb1a1baaeb16177346ad8cc8b5987605730c3899aeead8ca8ae8aa2bac69595fc3ad731811535dc13a3694d0d33e44dceb5fc8f6bc2ee302b9b5617f605651610b516b2eedd89d31ebf8c7ae6c69d22ba3aa575a105ad5963c508f5664684549d5332c080f5565991bb60423ccd1bb1eac69a63563dcdb3e463cb9834cb9b1e5782bab5b42634c09ea18d2ba7a8b2b1e5089b9d2678c09732ca75b16e686057304eab66ac34c5534e2ca2e6c0942d7863c6f15d18f59599033cad59595076b56c09d21bd594c082b5fd2c2ca82d6b2b7a575a162d49)))))
(br 151
(br 102
(k 7 12 0x6914921410a2ae67b1616932c61ae62d20cb5a4d10b49c660ca70c930d614345940c9594850b2912634af62c2d461ae6988b882b5992a45c4675813245acd59710ad33ab2a92508594ab0c92d27186182d49f214eb0ce88966458cf90815a4cb59c2dc768ff13b2923167356307c8988c2e695e1f24ead61f261c5247c95ec08d10c096b33c6187c8c30f929ccb5cc32c6883c8f7605a70ed05396e3b4790428a94c432cf95ac3e58163579)
(br 165
(k 7 10 0x18b5a4664d6ae21175a5811770c5ad2c0830c86b16b8b422d25cc1965382bc55b8e316539ceb0b06074b06b0863cc35cc18133ced0c0b4664b16b28684e71a205f14e988f90e70e74c47c952868618685813254d0658d163c32cff10d10d60468992ce82a4cf3b579)
(br 84
(br 192
(k 6 9 0x1911c50857757939a0bca1a2b4cf1d6768e68b29676442bd79634734594b4b221161c61b4758f961c55caf5e54d06857955c5cd690c959d9d)
(br 201
(k 7 11 0xb58b593f13f13f1eca113f524bf1672d627e568b59325385e5530f559c9f04c94a1796356b2bc19e298d116a13f192344e3264ab05ad79063aca508538c73d44fd4938c29a2f242aca27ea499e518769c30af2946485a8ed33ceb)
(k 8 14 0x58ca6ae233ab4821a292ceb16b48a6ae2d58a68b1aee2a630cdf8a719d3726bc128b59a31fce361c33c6ac538cf32c61ae62d20e361c6756981433c610b18e378ca9856986d5b16b2862c58c3a573734295915c58d0658c374c71861a9a15a186a68da16332cf909d11614d22cf78f239ceb1a12824343a428c676641daa98a4ae645867467595684214748ad62d6333d790b194d5c462c65462d9d6ac645835a41ea734c5874957645716343b45c418b55ca726ef78f216e15330d8f39c0b72b4cf344262634ad1dab5af2e48322d78e91b919d665410674e361d4959429aa982a667b16ab8c1ace31a3e428ccf5ad7916b16b2ce718c597954c59c28d79167645835a5b7)))
(k 8 13 0x15e5e5572ce179316518c6bc668d6b38c5849f85a5615ac32c6ace307391675acec1831663ad21d6bcaa61460c92d41323c89131ce305096a16a649d61ea31c634af1650c69ce5a8c70b39c9634af2ac16b2bce30b198b2f2434af33c2e4264b28bca9a5794931ca30b519216a679d63082949f0b5b16538c693f2d42d2528c6ad65784c84c8a731c2b4b52ac0f22bce316313714e5799e0a499d1ec4f9c61a24dc5399e639463925a43b45a99216a3b4cf3ac8564c3b44685958b0f959ce505b8c927e2ce7595a1d259ced2d41dab38b3b561d2b2922186196518a695e0ed1ec3b4a531c31c61859d8332ce50a698e488142759da0773acad2d47302fd3f19e5a8bc89f9da2eea698e0e926e5294d2bc0bf634af0cf2d4639560f91cc718b4ae631ccb1490a167429276b1614933c7c833cf71577a47ca9abc85e4c7434a31531321492b4b51493b4eb21581))))
(br 116
(br 84
(br 181
(k 7 11 0x6798f594434aead20dd59498886ad2ca98d0655cd0e762cbfb9231629ae4b6a1ce64caeb061ba2e6e68b99c96d58d5c46d462dcd07cb06635bb26e535810579a62fc638b4863a9a3d8ad94d1b413334c65a1a0999a64ea9a7c85688b0c5a1a2b4ed33d79)
(k 8 13 0x1ce0ed69d6718f56cb886e59d5a46755d0a7b060ad36c7f8b89913b563033d952b476af21322d42dced63d650a10bf19e0a12fc3b4cf19d671ce11e6047f86e9da63aa61a632c2f2b2969065b06ae96e39c9ba76059d9370c73af25a4ae861ccab0219d744caaf20dd3b57154c2b6bc9694ec53c5249907f98f1bc4ca1a1fe36c6786d98f34cad1793b5655fc5dc76834ce719ec784c8ad0ad3b4db0604eb5e53b0528db2fc2ee7699ea9aae177634b481da5cdc96d5711b73f20ad50476b6a1b7765cd0bb84a8dd5c5c92844ccae8bb9e95059d6446d450823cea99d34c39c2f86d31c9d05881dceb2dcd3073a8215e4599e0930eef788f14f16e3fce731c950cf38606d2fc8f1ce56af233a18e1a656856916bc87f8db0911161a64a9baae81a62b579714c8a9e31a0db61c1b4d3644ed6054d))
(br 165
(k 5 10 0xc0a9a2141ec9d36c4dcc90ce979306ae99e29e5fc63d672ae6586594f067acea09d60eb324b5)
(br 174
(k 8 13 0x1aa62c4783b87a4a96e0cf254b90b71632c4910b916e5e42dd5b15903bafe224b70f49d0cf17e0e75acb10e717933cb92145ac6e93f0b9184156648b59622e56902c56b38c4dca30bcb1a6986eb0ec08302a692a03d254b70e70cf214b91e41462acd5149133564a116b2ca534b12441963d94d0dd2dc21ab99722d60b76741ed7939ca487a0a48b9162b48f637485274c706d86d11209307a184c737422c1e86e8b9184cf25425412a6e8c88da6a9220c9112b489b8bc8de22ccf0b5b061b158c9b8b59813256537485067533112b486346f0891e44cd690e70f62243d0b4b3a19d60d911915e4615342eedf8b5b1a1c336c65b066e93a578698a498e2b21a636b9a0e331c4ccd32542ca638638369a64a99d56cb5)
(br 192
(k 7 9 0x2bcbc83e4b59ba4c8ed0ed0ed31c911cd36a0af0926495a5a84c8b91221da5a8c20de16b6ec2e57922c59429257857916b5826e39d6b2bd4f3741bc2ae1ceb59a645819236b5a192675492d4ad05fc3ba7e33c6e9a621a1b623d3f19e374c73b485)
(k 8 15 0x2f268c1dab29595cc11623c65acec1821a63ad230e2d4738bc98ec6ad6062d691ec6e93a29e59cc39373ac5a8b58b396b60c2d5731c657afe0c6ad6578b555c3b40e734c5640126476b3216e1ce2ce29a66b482954d05b9b64e84a8450452bd33086af22f2e4999264768f20991da6392204d27c09a4f895274254ad2d41322e4c710d1aa374af0b90cb2dc0f25c8c90ac96b59c204b732caf028d69534ac96b029a6d8e74347b2e45246e96e08317c2b2658f65598e4e836cbf19e1690ed5649d31c9106493e18e4e8ed2d46104cbb26b4264eb1a61da5a8658d301ecbb98f504af36c184568ed33c34d530b91592bc5a8bc8f20d3564910d6a824cd6919d6704c9a62d4e70eb19e9b82e430a824cc4c82e2b595e6e81e44c461056461435691ec6e93a2927243c8913b4c721593)))))
(br 166
(br 106
(k 7 12 0x1610855c41b16756118f5c4f90bbb3a5ac35e59d91048b222fee4b3aaeab21335dc685870d093319c67afe0d0b0e5fd9d23c31ed0aceb482684c8f927466839dc91597e4326e68aebc239ae4b223c219a15e2647c93a395c96342d6428568f9335b11840ab31c6192a0af10a334cf28412a15e6787a234b91e423c7198f2d612a3c8ae8e52e45acf95a579)
(br 91
(k 8 15 0xb9b6210ac896110d13364c1ce30d9109d4c439c61b5e54ae22e62e21a6478a16bc0aeb9a2e9521e457485435811912c207b11e33d911915c4a917133460cd099133ac0899875864d71173605ad1335dc7b075ae226c9f186e49920cd0408cf2d6548cd5cd8d04a9b533ac6a82023ccd6c59d58431a76daf0c6a62668e498d64d7105485390a8699d604f91811ca302b8832228577675331811816bd6b19117f2eeceabaac8b884ed7f1335dc4cc3911ece85057f29e8f8c08699d90c730264c392e2428ceaba33a644a94356910d0649ee19239cc9873a665582755d152618284790a9177214508c18c1b025ac0f72410a5cac20852e47736c7b1831377bc17339486936c08e707393a604324b890a2e266ac208f26e5483c88f33426d811dceb039b0227460416b2e58134c850c3177102266b59a608f274db2a426ccd3e41ca2bd730eb1fe306bbab62eeab8c98af1fe5dd6b33d79)
(br 86
(br 172
(k 5 6 0x857a4951812d60618c24eaf28685dc50a665ac061604b95e4e5)
(br 180
(k 8 12 0x618619520a95e4b90e53dc60d671772ce342739c932616730d4b0b39526680cf2bdb72145e54b0cf2a45049999a1cbe606910252dad073a6636d9b1ad1b635ac8875d7767435ab58db66c1f06795e19e3254b3020a73246795219d3ee5499a1cbb20e76b4da8186578c88eebb8c897361c33c2a4c339d0d07bafe17f21a99aee3424cd876746dc302519733ac394a98548e521ab599ebcb7e19f334c9961045684c08434616446f46484ccd313a644a95e46d)
(k 8 12 0x2d6b9b6210ac888fac221ac082ee6dc47952c8866ac20d30bb9a63b9af2a5810a904958423e5aca921a6b581724c904299e30c6684297221a6482754b19ad884285c94b326ea81724295e86834e4799a2645c9ca30864873bd21d515e734d317286863c1b56b30c768116498db30c990eb0f65c9cac0839d3336e0e70db1ec36ccf39445823c73bb619e39d9334dfd1771ce56c19ec78e50e726ef4ad631e31e868c8bd2abb9208119a324679d616b0cf39ddb0e77241b467b02698ee15738c342ab9a61ce38c7b0c30c334c6d0ed33daf2a579)))
(br 188
(k 8 13 0xa5b6219e2fc30d4b0a733a66834cc90a130c2aee49b72fca9066bf2296575b106daae0bf395372a5c318c19e7a49521a15722c66d0d1312e2e486385099edb9522ae3246186499ea5855cb90c70a09b630cb94dc30c6794ef78698db15733c3369ba9664dc31e433426ecebde1ca1b670c850a7335b106d0c352c31c618e61a636c851e40db214b913b274668c20c95947a8bba76b486d8c70db276698f90773ac19c3c84a9a6369524782ae5c9b615e67831ebb9a61cae4833ce56dca90539f26686d463aee2769bb26b58468342ce8d0baa1e8731d52840f4869724a82fc639421320c31cca592a5c9ca2ae0d33d46d05398614e5f8bb9376ac3fc6d85f8c31fd871771af31aab9a64a829cc30a12fc8d2a42a42a63ac3d97228454baa0bb8da698478a136c2bc5dc6b14267aba0a72c466ca997286821a5c9a633cf921433c7f8c333581)
(k 7 12 0x2ee61d811c9061abaacb22061b02bb8e495931c724acb221925a431d411593b43fc8b18647b5e2fe31cc38b4b4229664d711371873e4ac861dcd061b5ed8bb20c931c53ac2c08c0854992302575591875a5914345740d317e22c855745ddd9604584c09f2306057bb2285774cd59099aee3424cd871a1266bf8638b9b0e8684ed7f23d696742e6b8991024866cbbbb229447952c88326e6b92b8992033d6b6c58d06db1a5fd713e531)))))
(br 171
(br 106
(k 6 10 0xe316a09dac2cc82fe5099e5dc33d9156433d795742babc85dd790bc99eacb3aa58bc8cc95a2b21793e4565ef23c179594b70f9565c3674cd)
(br 101
(k 7 13 0x6346adc318f067b1acdb46067b42cd8698c374d770cdb4658c648b18e88f515d5e5170c966c192e99635dda10cdb4658cdb20933219d644a5af2c7aca19a3e4679d31a658c2eebcae6ac8bb8bc9d324c346c08b187c96531ed1af2ada7618d2ca989491656d432a548db98143436ebb8dbae6c682e6adaee3e4cd5e56b)
(k 8 13 0x768a713a22c63439c8b2d45945ad731c6578a482a6478e73ac5ac36ca98c6ad67299e2d6e4833d6b0b5b46b29536dd792a41955641a4344b5952bca1a0db34e4eca9af217936c64aca0c8aee8b9952f2acb3a0b5952bc8b58bb96b22559634cd15308bb3a5e5590b09af5e56552c2a6594eb27e56c54c2a45d13f2b61750d1baf68c8863db92e45ad790c79e334ca9ab2c68ca834275af29d8bb8868eb5e454d955659d604302c596b18b6e42ba604bbb16c881ee6ac8f6bc47cd38604eb23d9111f62d9b03e56561c5c462d997fc4346788f9bac086e8b5ab633d5d18119a3e498986e18bc833cb10579a67c8c35c436e6046050d18f334f91816643027586d99ebcaca14f0cf146c59f210d33c62cd32c461ad6d185ad792e20cf36ddb0d89616d44c48f9ba0a9634ad0acaca1a2bbb3a66ac61f239ccd82fd795dc63433c434f95e56b5ccb7)))
(br 176
(br 106
(k 6 9 0x58c47c9d1c96342247cb3a0d359cdd057b3a12a4e8b39ba33a2d24e8578264d31acdd64c850ce89d664374cead2276bcaba169674375710ad1bab295952c30c5a8618b573433c448539f2ce8204892b4cd)
(br 101
(k 8 13 0xbf85915d0a53342d2668578a567414a668ca2d25688eb38b588b8b496b29d8f09da2ebf8665932d2b3a1a2b65a51f0b5b0e5dc5cc9d9655fc1ce758669f2bc855886969214a595d1772d666ace2d28f8294e5086ad210d2bdb72142bc72a961cbe613a13a3c83747960421a7289d52c374306b3963434604d30dd31c850b709d30c2f2b594e66860587064dad17c326d6bcabf8c682fa1abc8da84e94b19ad68c0b1a0b5b2660c5f3ca86ace2b269c565830e74ed1f14c296868434dd1e43745a44c8ad434850e5d916b0b499a574478332f999a5757909911e2babc8eebb852caf0af23c214a598d2babca2e1694348f82c55b5e4c718d14b179334aeb3218f594ac869ad6c0863d415a5671b42ce6e88b93a21a374504b5b9242860d0d2ce2ce75a9657443418f5acf92b2b397933571)
(k 8 14 0x4ca1a1a65680a326453a1a6e8f215a5a834cad0714349109d91f36c23c539a64e88f88fb6a43447c8683e13623e7688f848a1a0fb7e2f247c2450d14c2fe9d87398314e3dd6b62d8119d0a7274434dd11f21a35a3c8bc8bbb3adf8c885cb1a21ad6ae23422f22e58d33ac5b9221a5249106e98b34453ad223e3245a5790b4af2ec85a4c97cc28c2bc6d8a360c36d7307c18c418bc8b5b4619ec998328d8b6dc43447c8683e2923b426d0d11f09b4341f6fc2fe9d8b298d5ad8b60485061a1a10d3247caf219e8f856d770af18629d0d0cf1d6164594c91693027caf216333d1f0af1416741f2498af5e42c667a3e02b7e27624c578186b9a6e61c26e43447be6bbb3a15b2d2448a519e8f87c85393a2b57914c4343e5795c459435e2fc53ad6524302b5aca42830c6998319e3dd6b2bc5951f18311f34c7ba76c599a04e8c966460569434306504dfaeece84fd9916b276d08b4b06c58b48cf5e55d)))
(br 181
(br 106
(k 5 9 0x5fd9932aac8d0ae2d78b886855d0ad3355962c2d2c98b499a9882e2c6b2631a1422b5cd33579)
(k 8 15 0x234af1ca21a5749d0c71ca2924e95d3023983e5b5086a621a47caf2668c08d30f52a45cc9d14936e2e22caca95235e152ca942302b39ba18131c2cabc9528681955c4c69f226259c698a4b0edd8e235a5cc9d14f1775fd63086a623e5793340c0916d79492845650d0c0ab2b38b4a6207c9ea5489d0f933464cc0a1abcb8a428999c936e1673e4b487caf266841b025745742ceb8898ad22623e579334710b29b51f28693129e5cc6e4604f959c0532a50d0f933579215b105e58d2bc2f23c84e8869ca3084347939242b261311f26dc372ecb26bc84c47caf2c69521673e459cdd604374a4aba4c82dd5b0504a96f4cf04e845c538e672b260a0af22f2b2b7a634a91651122ca5499a9886dc33df35dc152b29815fc36ab48bbab2b988b85fdf33b25bab6868326988cf5e45645cd797cc5e42a6011b4152bc973179192b28c6b02ecace1ca181524851173341cec18c09792dca9284ad))
(k 7 14 0xf96742049d15937417318c9995e1a3274c7031d59674c695638c15e5a8c728c06eb3aacb922b233a5ab3219f675691cc2b2375c907c8469a2cead242b262b22b2c587f862cb3b06acb221655a40e49a26eb06635596743d4b2867b3abcaba33a54c5e415a374d16755952c5e4186acb9a2b25686b4c70b2ad219e29d59394244244b517329c14eac88932cf9674cd)))))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, true), (162, true), (119, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x40020008500800000000000000000000000000000, 0x59640a00000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, true), (162, true), (119, false), (161, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x60020008500000000000000000000000000000000, 0x59640a00800000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, true), (162, true), (119, false), (161, false), (133, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x4002000a500000000000000000000000000000000, 0x20059640a00800000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, true), (162, true), (119, false), (161, false), (133, false), (154, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x40420008500000000000000000000000000000000, 0x20059642a00800000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, true), (162, true), (119, false), (161, false), (133, false), (154, false), (112, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x40020008500010000000000000000000000000000, 0x20459642a00800000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed4)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1.result
