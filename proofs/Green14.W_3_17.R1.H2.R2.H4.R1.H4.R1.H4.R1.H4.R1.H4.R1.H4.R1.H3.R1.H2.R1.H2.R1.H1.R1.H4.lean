import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude 3 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 148524 leaves before up to seven automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 192 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4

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
-- Split cells in order of decreasing frequency. A short index
-- names the most common cells. The last 11 indices also take four
-- more bits. Soundness of the case split holds for every cell.
def choices : Nat := 0x1d0a83456240089830081c05008302008014030c87c2013110a0580607090460b027f4121af04cbd9fef884b92001e058b850fa0c9d8261a80c2e0e327737926f411035fa267c83df8f2150902b033da84e2ec1a0c1cc170d885ee1d518f9da9b6e159c4e816ba86c407a8a4882511bc5f61f1609c84e91c20dded272bcc74c275b505e3124335ae9f680cc76e06c8e5b0e35c975bad6339f47837281fd8e4e22b3094ca601259cc868b7db49e291c9b69a1a9509e5e5c384e6c955239769c2a9918a602692d5ca62cb1882b43a8acb4ad2f90c8c3d43199ce826aaf898a5299a5645b5b8fd667c5eac4ae583729186a83ba80d6ba3d2fd089d31988ca793791d966857a9d44985834d9e883f2d96a92609e1789062144b861561a8e870

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 117 i then Nat.add i (Nat.mul 11 (Nat.land (Nat.shiftRight a 8) 15)) else i
  Nat.land (Nat.shiftRight choices (Nat.mul j 9)) 511

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 117 (indexOf a) then 12 else 8)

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
    trail [3, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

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
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h code s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x62000208000000000000000000000000000000, 0x40000000000000000000000088000880008ca100000000000000000000000000000000) :=
  (br 187
(br 165
(br 131
(br 119
(k 6 9 0x7d0300fb13071508e6209b3e567d0304d36098e82289a7b8315b170715051f42fd3a38da1f4740e3f253af8817d3f15a5172560a604fc29a78ed)
(br 191
(k 6 9 0xc1070cc623a0cc762c28e1d5c44878b5c0a8e81ccdb5943ec148e81e542de7f43ee098390fbcd37879872b7771d013d9c1892b)
(k 8 12 0xae7fe12d853d4259a50c9b960a40a019fd1869612195d782a8b28d7c098a9fcd8518795f26bf052b82969c3cc3fad20f4ae5f1402d180f612b02a1f60547c57e6c0597d82c24da1b58faad8ae3ec7681f6a7086eed90861f71621af8298a0c584755e6b4495f48af449ac7e4038287e4d6895f0623aaf358321c93e1ef07ee59ff93d624ad3ec2921854ed95e8c772f861390f2baf2e49ea9b03ef2c2bdf067a5ac7d41302c0caf8af141c03ec3cbf4636443390f2baf15e34cc55e860a21ab8be0a584af1474432bc261f6a96bcd87)))
(br 121
(br 95
(k 8 15 0x44f180995a6c1e0798ebba2820cacc50dbc1a6547e0c52fb00f85ec031f5692b0fd1b40fef0a5451a180dae0f542b1a5ffc69d9007cb8a0fe81887e95bdb8e0e4c01b5927120ac3f469937fd02b690fd06b0f35f0c5a41f56dd50bf7a6993d91cb2634eae2af583f930f6c5933d03ea0fabbeab686d9d01f51f135af9463baa03fcf43a14856f601b147d57e4e0cfdc0302815c7bd7ef4d3b21ca3debf8b4e9f61597c15b44ffdce1b63b4a43c2921cd9ac0cb085f3a814292b31431dcd)
(k 8 13 0xbfb277538a3772b2a5ad120a301529f65c6f6d5702a008436d0fb1b4ac3f5bc0e81e62aa75f1973d450bf4654b5a244b00c13269983cbeeee349b76407e3fafa0617d4caf3fb4b831f50daae166de1fa055bc15975f13d45bb0d95fbd225b2450120415df0041f5c503cc1da3459304de680c18028ade7a518561fa11203b203f54c6b3fb831f54b5b15ed2570863147d48ad23f9308602de7a01903760867aa5bf03aee1eafb8021583816f01d153fd54be5))
(br 146
(k 6 11 0x3b0e258be2cdbf343eab60a705151d4f810f30742fd44bd87d4945b1f48637c2b0fd051f50869f0510c2e01c495bdc38f2034f6926c05c143c77330700a2a311d45)
(br 156
(k 7 12 0x150995e8605da2b12e61cb021e62522818430369075ca35862e612d6c177451b6a1dca3ac0879802a180e1c941304c1403188384b128a2181d12019ca8ebee53b944305830268e030b691f939502253940518c1b4829150c4740e8b2a23b794e53960e044a693f)
(k 7 11 0x869610e043cc4a27b4827e98f554c113051ada1cc554278c4543143131d4d8870fb26c87a610e1f63a434dd1833790332b0fb17130745066d22510c4390c7bc3cc157662c874369af172962be1dca27c0879894af2bc45a7dbdc395e1f5e51353da52419aa82609e081e7b25607e657b20ea5256550fb3044f7c198b8974309bb81987da182e27be04ddc3117cd074503)))))
(br 157
(br 173
(k 7 13 0x12c0352e3407f5820adeccc0cda1fa3ea0098197ce083639333f3691dd80da5c685f21fa002d21fa3ea05f27a5eac1235b0390fd1f503cc742b36806a9c1230da1d770032b13ab8681487e9c9ba1a6910c0fd8305b68191e49775c63a00d0f053ec139e80fd0b6d09f041c69a96deaaf1d1b7b872a41fd4c083f0fc96a40197ddbeee4ed21f8d3be019ec05239f2f94f)
(br 170
(k 8 12 0x13c0c011182f98ed0e4ffc630e8611db0e7247697c94827c898804144b0c2960657c7d6ec02b082f91ce68be3ea86b63343c1d00b96db625f095d14317c3f3918bb61d2f929256a5ee1ca909547a92440da447694972065f29f46032960be75c19b7bb0e41d2f95b0f63a5f876116f76028056c5b8797e1d0caca300c7c4770768b85f030be86b617a9dc51b5afc38fa848818047c78c17cc768133db491da5f267a8c02716910ed692f7b1034f27)
(br 174
(k 8 12 0x3687e80f77045ecbf463ea28dbc034fc2a3e2134b00a863043a3e213152f9118118997b8461fa04e1a0b87d845ec1c8f8afd18faad8be2a4947454bdd18255f03a1daf64e2f8747b10f842ba197c8af534610dc2be47690dec9c7c4d60e8c56536d887d411368861ec1231387011050111889829fdd880fa93831a913050cc0952244489e87887f23d2447c5e4049da4291a69a29a500b3f8ed31009e2d2b2839b2d28169c053f152f94f)
(k 7 14 0x5897c0d30e2ebe3ea01ae51da13e30d2ee0eb0d2be629e0e87bd1490746ca30f88030d00c3b45c1751816be1a43f5dc2f505ea0087d86cbec9af605c2c1a06872df25eea35f5b05c4336806d2219b403690f77197baa30f881a2ebf0e3ea031a3773909f18489dc3ccf702062d6060514e13038ed2f907b0ed2681dad61303694f272b))))
(br 173
(br 162
(br 207
(k 7 11 0x2dc083d430d12cb6609b61c6c06c1f4c30e089a28430d18376871b1b25ea3310c27824ba1c6d140c1d114be1d1fd0061b4d17c1df4369261c0741fb0fa79e12c746d84e404f64157221c7f7204a3f70eb9df8fb0e60a43894018063fb027f720383a3fa729da7d173766d2d9be9f2f84d391d09a3f604dcf67061d84be403873ae039e843a7d89b9e733ebe00fb4b614d1d19)
(br 231
(k 8 13 0xca28135dc3f40b3f1f51b516ec171a43cc00a2c68fd6c0340da51da018be5353c2bee4be44b0fe9a44d613911da5787196f0643cc38d2836d1a605dc34938625f22e61c6437a4138643f4391f50d24e136e4be53c069a49c27c95cc095367ee4be418be86d4303ba69ac27201768f8dc80e4d399f31aec396be1d19874fb0dd4fb0fb8feec3784d6f54b0fde3097030fd450640187eb48690b6d38c7403c1871b)
(k 8 12 0x248288a134633e04d177da40c09a3f7b20a018073f725f202da41be1606d30ee327c219cad966ca0100403871856da51404d149c8ed0073f725f29e5ea06e1c2f9e30be53c03007bedf60f31f9800b4b7d8da2e08393f09e1c0be6340f30fd27e30640c58406d26d131983c87edde0a2809a2828e37f5249140c8500ee4be53ddc069388ed491397b817b938643cc13c3928259fdd93e0fdd3e1a2eb62a7dc39c8fa839034bdc2f98d27e35f)))
(br 156
(br 176
(k 6 11 0xc112d3c0bb5ed140113c1cc10f1770675ca6004010b7b0013d0383c775aeeeca0287582530d0fb07b4f0b3f)
(br 120
(k 7 11 0x452789e22bd89e2786a988a52a783a27bb8688a0717b43c5861ea95ed97743ecc15d8f69e7e04d1add17bf185ee25450b60a015ca7ca84ba2b28962f72dc3fe2dd2c64cc0fce52cb32f71d0363ca78a5e0dd87e9e07e02f60021a7a529fe080d9ca58be4740287fdbe9e17ce0a7883d39304311d0d2f75b23)
(k 7 15 0x969e0c4f4c14b870465ea8703ec469e1627c8c2f53fe82dec19bca3b53cfc451141d0f71a53c21cd14b9f717ebdb6434a7bb8268b2a1156c1d87231f909e1f6438d29eee0756c1d87230d0748ed4f11da9e03c5dc661d0d01e266c307402f6ca1f62ec34f64b9980fbd90be6dc748c2c1a67f0c3ea13d3b4ffa3485bd83a1c9788329e2204bc54affa0eec85f2160e84fbbb330d233fdd)))
(br 160
(k 7 13 0x4b190be4c10e57c7d40343f52c00c7f46c3fe193f0645f3ba03f394b1903a72362a47760d8645f20c81fe9e58573fc12f9230d39b01138e4323eab61c8065f200deda40be4948c0864a46e305951d0465f29bc1014033f0eb3e6231910cc1148193afc38030eb04b0d0021abe066234d1c4f92b4cd713ad2f94f)
(k 8 13 0x12a543f0860bd20798225f5254fb5f09d821c9bfc191c9faf84fb3f3b8032192d27041c97b8727ebf761a41b7b490324a0d1f5a4218280fe9fb869fb3ce57e1c7d40a83cc344a198d80c0f3ba0f30d12af8c85b43af80a15c12f92309cb62180b2b822cc5576668a0e68e22150267f60d24aefbe8a29a3b43befa28181d60f112cc41ecf4189ea9bcb480125a98193803062331fbd916c8ed9f1700dcc1417eb0d6c1fada987ede6da52f94f55))))
(br 164
(br 203
(k 7 11 0x29dbe460fa800cfcc2f94fb8ed970fcd3dc0fab7f8a56ff9ff6f83ea93b24776044258282503afd0d096f2160faeca480081cb92e17d934921a9646258961352c34fec0798faabc648ed6583e2234d2480d015380a5901c322a0680e580f89f993ec06b2879cb91bfa81832cb87981fd974fb395fe5)
(k 8 12 0x2b0156c1eb4806fa08c7d5469dbca9ff0c5055b12c2303e52fb096b60af2c1f59be5390de51c3915ec461856cd76194f94e411cf414da4b7908c4b2287d446b66bb0ca637c7d48f94043c51cd88c028473447623a30dbd40ed0f30edeb9a1ecd3431edf43d6992e3903e5870f30052fb43bc8964a0090effa2183fa81015d8870e1a4b8769f872205edff481072cb2f8a1e7343cb7f84b2fb268f30effaf612dd4259cc19d27a1c80a7d86f28faaf822b6958a38711d88d9a9588e88ab10eb0e3aa2895b27923c113))
(k 8 12 0x1a3138330cd2e7dc22bdb7a8875381f219e686f2b0c0c82cfd2af7460082b8f880a7892a06603cb624abdd183e24f5f520bf9e0f701ee4b0f9a374cc8c0ea7dd2c19e58c573d1030cf4cc313e50d31d1f19b05fbd3486a440faa18be06d613274d04522365a41e044f46ce7b6918988a34d165427bd7914228186794cc199b5839e117070c4c1c00c88bd40ed03d17db480a2843190768694300a297abd8e30f30641da3eabe0c88ad23487b044c9c3e938028430501dca289b4827b9c135c9a1f403692f52737475ec348fa8616f51d5f6b2b)))))
(br 191
(br 165
(br 127
(k 7 11 0x59bd87c40500ad28e1c8dd2a0788bac05c30fb3d0f0f55a1f100d2403f21f62677da4140c4f0414c5803431f100a7a34a1c0c4d7c052d27abf360b31f15fbd00a1de020082e458f58bd4be0287b48180f1951a5160f895bd82601ca8acbd4030b8130700caa011ff951a4432a8ff958791da218865ee219f6872de3e200da44d7cf49c370e46eae01e560a4586a867210e044393373d1d)
(br 197
(br 182
(k 8 11 0x368b52f1130b72f12b1f103c3e20e45462276607985ba3c4fc6d44c3e2d203ed3b46159e79676e2dcac0dedcacbe5e23e2bda10c4c010aec85e25307ac3edd40bdc32ffa07d899f8878053f10f2be25e21f10a7379fd364795f12f19507cd0610fb2f107dedc1e18a1c2f7651541eb72b10e5e2be3e2952502181fad2eebda59a7cbdc941a77d2eee1f25a85ea560c29dad201ee56e0cb0d9d7c9f88c526c7dda49e53a5cfdccf1fd82f5b5979f2f117)
(br 176
(k 7 11 0xc043c7b17a83212b7b3ca6be01c86bea2fe783ecac7c42f100eccb5690436d2f110da4070a4bc6ccfcc03f7cfdc063c9481e87c61e4a45f432dc2f50f2b2eb1309b4f33cc583cee83ecadec1f74f1dd6a0fc5dcac3c5c6783e5d45d6250b3011eb1795)
(k 8 13 0x19e67bb8d32f10fb0ae563e216f178295490042967c5814ec9758d287251a734c443821f5664fcc4ce8cfeaf8e68decd0074b9e5d659869313510e1c947c57c03ed5a56617bad47dc3b97885f3f127cbc4eed22f8be5e3667e60995b5f279ff70c0f01423878ccaf9f880fb278f580605c10470302ec9e40f1995f0078236ad57cfdcbc7349508e1e21f11b4038f3cf5f2eb1317b419cd001072a8d4550f1598b9788555ed649280f5507aca62c0525ba187897589907cd135f9b)))
(br 87
(br 227
(k 7 11 0x79507e71ab5890e327891d4ad27954eb043bb2709e9c028cc681f700bb2feb121384e9eb0fb1705db21995b51f901c21dd9380b02ba8861a4f4049e341d2242c0a06e3d6291f697b9bc9ed4005a4727b4f16064864e0aa3e2eab70b8e98210c049cd95f892b)
(k 7 12 0x148981f887e6860da85eea60a8c40ef473f1131f71d05f15295b8308995e0c489501e6563e219e3e2576e0a43cc13b5254950f35a8ff879758d20fd04ed45f9904c3c7dc4a83ed863f11ff6bf193830bfadb85fcf19e565f27298f8815a3d64f278b09cacbac3762ed42701c1a83ee89dec0fb8eda87d84e17a8e959f88b96a0f43ec563d6029762a9e45843492bc10a66ab55f895ed))
(k 8 14 0x170a5d734740788b938d221dd8870f6a01c744f2a0282793c7681f76d43bb23b4870e560060ad2468ad27e300e06018f7d987e644a55165e6184ac862ed30e0a897b90864e2b8757116d20a17d0c032b6d0336a38e257ca78b3643256fb760c19eb13dfd77624308141f143005170f8838c8e81d17270191eb75891b5c6bb59b287d8014744f0e83a7da4e1f6006fa57028384e3a921a40453362e4c89c36ec81c4fc25d85807d838182c4c580d26a4a0e66031354392838869910e4a0e4e3e21a494693f129805693fb895f5ed9f))))
(br 173
(br 207
(br 162
(k 7 11 0x154955099221b984d103131f717c2237c0c265332218640c878e985e625130b51eb250fbef85db083c4bcc0fb0947ac7dcdcb5364190f12eb013770ef07ea7c9403ec4f047dcfc41c0778dccc03877a440411daaa0a370f156a7800d0dbd64427822e089666246aec3f45b1a8b6ae166aa6a060234d22ab823687dc07780923821e28e05f2323d61287e855352380b0403c74c1cc1913d831b)
(k 7 11 0x1857b43ee0e00229170d878aa83eeb3a901c0f58bd43c55aaa27d4928d30701de8e32c7c406658bc54a0c9b8f583d4803bc5cf40e1e20445c36ddacc6ed44383f6b495540f446b45f17c7ac1e641400f64360e07a3103828643c5542ed667b2e2184fdf010fe8c10d5b0efa905214c78d981ecd8b662522ee5c1de8e1e2137828e0af37be53291f71be8e57ad9915))
(br 87
(k 8 11 0xc304e5d60f31799c78614c36d21597592a2195f1bd87e809cbac7dd4c1f882bd314978f1bd9a8364fc4af044c97a8692bc11f701e959f897a800b7a95e08d8d95504e15ad14cc8139904dac0997a8d95975da860b64bdc7dc5e60bacace3357b02b1788799aaf8a61d4691b2b4c8f58a60add82256aa8ada53c2b366657c6c81d541b03bd0caf06d57b460a99c6be348476953043015d9a4adec3f43f306cbd4219ee082f3c153133c66901c5782031e79f690df8c05ece3019993fb3f35f8d0ea348d95a64697b01b999507a36565ea6c9327e6053b20eb72eb5f09eaaa11cffc434f52bc1b50f9)
(k 8 11 0x707b3d3700e1cac25001816f0adef8c008191da43b958bd5830e0a606660acccf4b56d0065783761e23e82b573d3496ada0d36a91a9069913d0009893ee803aef6566e3ee17a9c6b5df1665610cacf5bc6f07dd4ce346af8ad15159b2b7aed0ea863a8af6e320a95c0bb27e60adb47dc21e08bdadd93215ad21fa5e61521f61fa357b1761a4d4047ac02aa532d29e10d252256a9e0da812ec8386c9283e480e568a49c2b6d6ecadb315995f5ed9f)))
(br 164
(br 127
(k 8 12 0x1583cbe016f4056925d4a37cd414051c438947c405bd0c2fa11c7c4c5870bbc262cefcbd282ef436f82b48471f108ed6f72b7d1a414040c5683c661a07d48643818f8af92e0287780ab81e20c8d369108d4c040791c8c078086f5b53ddb97a8220691cda445c0797ab0c469103c7e62f12b59a4abe262dc7e20f92f501f252805bd4bd70c752391a44a35301ed3fd2b0324603877741d2701472565e25319b0e4abe3e216e5eac3119582dcbd5ecacbec69cf98269f31507e41f21d1f15b837231283bba1ec3e43a565f64887b6f70dd1cae7fdfd45f39333d)
(br 197
(k 7 12 0x3640aecc04bd43480b343c07918d97b03eda54c749101e05d6b21e57ba91b504a6ad9b291827ac3cbd4ac1758781e65eb36f62e1665e225650fcc250f36d299ae1767e65ea184bd56cbc46b8fa8bd4fc4034b65e602a6f63e21666f3d65368f25b69074d72f53f10bd4916d2eb10cad6f1a4b68f861768e0f36d2313)
(br 207
(k 8 13 0xdb5065630be8ae0210c0256d1086ea599583dad25831f107fb7615894b5bb372ec4b0e0083c3bc5c1e82cd41f8be87e7bf4e751770656662180ef56a1e88981d65dfd402ccc565d7be6a0c1df47130c1976f56984dd40b2383e306571a07402fea4385615cf5cb8b86d2eb13b51fd02e4a1b51eec2b0da8f761e5d8871f10992d68877d008570b21c16b6cc3f407b1a7f5832b07b6601f1a5d6bb0f6ce04b50ed1703a7a077d38deaea0641959004192ff0fabd81de8706563e221b440ef47135b)
(k 7 10 0x16a1d54c4522066d25ea0b3019769c35a958172b59856f6b5872d6ec0eda83d2cc06d4ac0fa9594d4e3e2014175e09a4aed44c5b97a8cd2bdd0f25ea91b503a2f16101c0a7534caf372402b0f37b692f10bcd4c7c57b415e985c01da5ead20d21fa8d2f57b2b1f10f95b))))
(br 166
(k 8 13 0x12b820f6543db78f880802d909f5c7b24426be56003ba91b50d2025304f55f2f13354cd47c4d6bda0565ea3e25481e543e56c6980b04054657c910a89411c141f74563d63e200783a60ac3c55a3d72a2397d82264633774271f133654153eab40acaa39221f11236648b4ca808f58a9012f509c1e248e686d47951a2062783460a36b27030d2227a03ddd7bcd0f47bcd0507b9703b3056ae4888c7ac0f5bc3c411cd7b1f1073050303c4462b88cbc46be6e18f5805033480f9af72a0200e1327a9e8a81f111b2dbd41d60893f4e69ea065983d6f0f101f340795015fe5)
(br 162
(br 176
(k 8 12 0xf0ba54009feacc0369086d30f8603c1ea18f897aa55ec1e828b9029e8a807cd69e83b43fa0b010be3ea1aed57b41f50f94f30036a00f1801b507cd9b7ad86b4f53745ea1e32966bb6d34b78d6954f301e62f11f8b28020fc43f6d5a70cdd4a8d20087e96dbc6497a8009f88f8eea553cdee8c6b0787ec3cca87c400cff43c7ec040781b48020431f103e43c4bd43f4dee00b79ebd8251bd47c4018758069ea0107dc1f1c32b494fbdbdc016f3d5fe5)
(k 8 13 0x4cbda488032f1d735dec3489e1d1807ca4a82393a066ed3864abd81f15f1a495b5255ecbe1f2b61a4cb82001cb032384f040132f75ae1f6a0f8b74184040ccfc9957ba300fbc303198f607c83ac1f786006feb86667a238d20630f4c3d76a3491d92f6020091c32018667a26bfca0c817920cc61cb03ef240c05820dcbbc0a077e0873ac9b81404bb2ec3f4971fd6d4700c4bef4c3d66e8e1be48c24319832307))
(k 7 12 0x51c8a5407c7747e4e521e8e55ec3583b2b460765796d41eb6583d6a31d0f8830bdd1ca819dd6599918b7188442a8e0af28570f5ef94252301e4607bdd1808f64ada8be6987cad92206903cb9133255ae1db5255ef94072025e2d7034e682acc316101957ba303b6a008027e2d3cb1284edb31843c9b1da32307c9))))))
(br 195
(br 127
(br 165
(k 8 12 0x15268b5803511e404691a8d2bf637d99e9384b00cd43d64808963a4e03dac2694e1e6e391d10cb303274ed04c3502c79c901270c26e219c8e87dc58375700c144fc5a58054d4bf6723a03f24008fdafdacc9cf654288b901a77ea86b0501c0813f1c0879813a7d9fd85135d507d604952c132f73e7a06a164e06d215dbc4ea887d41e610ee7552ce57c4b0186f9f00a034b812501f52703690040607f8c7155d9be04830aa1d60760dbb4fd41f55fd54b393f)
(br 181
(br 168
(br 107
(k 8 11 0x3a5cec80ab79e807737e0fdbc1d20acc087e0a8e89d7ba30e6308b919038300bdeccb81b3a302e60a1027e2a32197a3b2061ea137479a26e8c7d4d30789c7a21f5079af83d0f913b49f79620e69b23ea662b9bcc70e7b60a1ea01f5d9732ff13865b9e89bd36ae16569e8fd8013d0dc2c2c8180fdce85b08611dafb7f709c3a1ca7e56eaa9e20055d8b2e0f4fdc5f9fd805153f7bb0a51fb0ffa3eb02dde029fb8fe8c2016fc0c07bb7a8fc5471ee07b8fc546ddf1a07b8fc4bfa33ef737b0d)
(k 7 11 0xa50d06c8faa7eb9c34fc5bbf0661fa01e3faf6330fd960f1f5d14dcb8df06d187ec02de0016f0d065920e63b402ab2f462b554741d413d005cbd10b51f50fe9feb80fa83eadee1fa1987edf1f5835532f47640b2a8d6323653da5ed333ef07f406bd9a4d43901e397be67063d83e4cb1f5d1a303))
(br 164
(br 203
(k 7 12 0x469f696030391526a58e86e4b92e3eaa35707f1da4d0fc140c851665cd911edc341fc7eb44e52ef4050151c17dd481a0a394b00d2eda301bbfb206022968c3f619ec1ca78af681f183a303690645f608c7c41e13ec7d546ea1d5b8f20f0e9f4325f6065bdc8f3fefea16e1e62f32316e1aa7a34903e469868e80f3bfa3393d)
(k 8 12 0x1fb48461e3c91c3f503c4bd4f7460797b41fdabdec8971f50f4d4974b23010c24d2f5166de4b2500a96463a1aa5c9725c055c0111801b6b96023ebb20607d41f535231a6de3a7a2e34b64259bb4fd43f646118fc4116c81a1acb918fa82ccf4d65c308bec735fa1b46f628d3b40fcbbc0c444b8fa8d42fb4b2301fc1cf5b859206d20889b1f503f29da11afd2f6d1936467a5ea0d34eda50887c823da8faeb8191f5230f0f72e3db7f84ef974fb5f1f1))
(k 6 10 0x442b8fae885701a31f1345ac9a0442c2a0153dc1e9115ea407266c4709a1aae00f5730503d115cd1690d64e7a5ea24407a2275f99)))
(k 6 9 0x1bcae0080d078898aa59ccd8036b688264a3795c0614b363ea054fddaa22dbbc3fcb76ffa34b3999)))
(br 165
(k 7 11 0x691f8a2331798a36b17cbda356b9387fa587e0fc5e610dac4e1fe977605f6b430562b48a707ca8d7c09a1b580569014058b0fb014632a17ec3ed7c7e3b9ab616c969d618572a71d1984714906c23a1ff166e02c3f151764f1da5266ba40569474f)
(br 173
(k 8 14 0x963410c4383cb0ac0810e7cbf5db024a7e00da6a670604999f05135322a0e8410d498413d81332f8061547684d43059f3fbb304815f01fa1e9f8297e045ba0a150fd5a89f813f4bbb5b08b8ed2b91a0a2b414bf6ec1ec14d5044cd2a7cd70fda7c3f4086fef96ea16454e49f6108bc11e8f73b020f5104873e0a6a961e80a10d2cfa0a90cf4e43f410455722f9ec152c21a7c147ec1067a2a9610d0414e4d56f8c06c778c10495761a219382501d35e35b5dc082bd81e8288c3f496666e008ef9a45a8ac082ada380a1397b4474a11ad4f)
(k 7 12 0x6b077356c68c88778d4402a963eb760150cbb01e5eea3cd155b9b0bea22fa59922fcc896aa4602aa22707ba597c1a806d2822fa58fa8102dfe6696aa47762aaec25841b55fbb1ce3f5104df26a0ac5691f507e4053900b221f94b0dfee90f90faaf81468cd414569ae2b4e685f9918a151fb0757d478d6c11d385564a553ac51910a2ae43111fb04bbb5533371b))))
(br 173
(br 207
(k 7 10 0x5493426d492811075344c995f13483220a03a1fa058149939354b04b393507ead803dd3ec352c4f410ef1501b051530426d7610738987d97b43782860e837322204c7ac134f04f04077875861194b098430efd31d4d2b)
(br 189
(k 6 8 0x218778430d0d41ee1ea27b6a7d8bb2149eda13cae1d3ee7c27d9aad81ee09f6570e4a1f88f7d204aea56994fb354b)
(br 213
(k 7 10 0x1324fae37db4ac184d5b41589e080d0ac218e9ec09a8a927ac881650c74e4ac3f57b40d0561a15a7a8873a1fa9f6961529602afef2a13c8de8e80c8a8e8ccf40264305350f509eaa9430ef04f226f82017521de814f41)
(k 7 11 0xac1d04d611d2b2f50431d2bdd0ac0ec393ee7c1587c83a2eb27d9aad8510f706f5cf0f909eadda3312a7d8ea58a9135847403bf3d3c44f6e832a07504bf4b0ac01dca3b49cd4309587eeb85113015baa7dc3cf80569f63f73b0e961bcdd040f48252c2b79b8569904fb059f1fb2b410f04611fab75453ecace61c2182820829d44ede32228888e6c10bcc143d392b5b0fdc3))))
(br 181
(br 168
(k 8 13 0x2584887c8fda080bad147228229d8407b9feb6d4603f5852e1c09879857058295ec27fa05414c34ea35b07795e189625dd830a087ec380ed289eac302b601de2f12b1f55181387ead8965b2f13fd0856f95b01fa72185069e1dbb4fd4077c2804c3ac54ac52abd6ad856cb0150eb2b0f4b16c0387411fb0c287a325b6da80ef2b00ef2bbb0f92b427ada8618337a9c3e4ad6c15c9f5c3a04c54063983ac66c256962ee054e5d8a7618717e2a1de0591da2a0312c0a3161350f5415f)
(k 7 11 0x182410e81f10eb07db04da51b04074d52d7dacac075460543c107ddd02b09a2a3028173d2743410440f8b08e833433d28ca32f10c32a1f25f10c03e3b66a1cc3c1b091b695d78a3c315c8c112b5b4bd415c1044159386d1913155f99))
(k 7 9 0x10c437ed10c3ac1311da258c8a80c9e640164cde260289c051503ec0287a83b0f06c2623095a133a89d64f36087d93c76a888727d28861dea310ca20a2dd0c438fb4df3e18c1b09588621bf68861d609f1da06430fb27af))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x62000200000000000000000000000000000000, 0x40000000000000000000000000000000008ca108000000000000000000000000000000) :=
  (br 118
(br 127
(br 98
(br 115
(br 116
(k 8 13 0xfa2f421f5541aa780ffcacc81e568a3eaaae98c411f463cb996b11029cc8759529a281eb625ad65783c5516998d8b1af01eb2a228bccb1948a3198d84fb104a1fb170f1622ed607e9da16365a4c932524c87b1a882bb184899810b4d4873988b325e3aa009bd0b65e6445418d0243797bf12ee615cb66755dc2993a7de8a2eefc10f1d6e6dde439f7c98d8db99208730b02f6efc31b98c67e9d93810f507e299bb54154b4defe5c4ea2845bf1b0f51727)
(br 144
(k 8 12 0x115cd5455990a213731f6f43e8baa9380fbd3995a288781f90f5a5073d50d9f83d6f49c5901ea2e03d53dd06f42b114575ae62602f8e2893969560ffa2ae98e36aa0a0d98c0de82365d4507fc1ff270450f732963990636f4513cab6f81711aca2291144c1702e9ee298fcab6f4378bd293968f819aa8d8066fe702de159325de41971b4508b2e5ddf8cc156fe5c5c130f681392b9c18d62f51addc2e33456f2d37)
(k 7 10 0x11e0a0d8f8dc5cb4196301ea0a289b811a2c386f8f7da1552941546f26040b5bc6c6f6335082b27da1193021b026832e05f6c2bc90f50518c07b1a88515902f26dc02eff24bd2e42f6c15db817724159271f1509b2d87205c44d968e637875b196e13719903d4b2871b022c0b7b89b87f216e267387a1028875dc84563731359017635109c6f63710b1f29)))
(br 99
(br 183
(br 168
(k 8 11 0xdb99d81f421386c2c06cec32388787581905bd1763e190b150dc270ff87224cecdc3dcc270b010021e1381b4f75b898290ddbc3e49e638290d1b139d87b984f7a220987c407c938643dc0f88d948323587c1e24e9e07fcec17371c82b39178c86f377418573f205e6e65f6391f90040b170e61f217294f301e2662eb178a6d507a8b8ff868bd77418ee5d159f681eab51c8fc80a2ec0a8419831ff250f03)
(k 8 14 0x15e1bba0df75cca10b05613eac1e5a3fe0b43d42d1b0fe43e35efa03cb58c0fb958ae4f2d41031c41f7278e483e38878630ff87e414b203be5c36f414cbc4ec2d1f0b27071cf0c8280785b88b4c91c43acacec4c540395f0f1274106c4d82ed1b792f5271d4c61285c372a1e5a0824e0656861384ee203d479078d95a3e4e5a10524360832a2ed2783e4c9cac6f07fcec494ed13c9b2e8ac031ff3b3eb1743fea60983c3583c0cbb47d2087fc272b5fb06c1e7f32792220b43c319d8171ff31d780f059d9560f031f2700f8d7e697785aea411b29))
(br 179
(k 8 14 0x19378173e03bc3ac67260c833266f0ca5a9337858339337e48332657f54de3da0bf467aa0f5065bc96040a8a44c22288cd7b4190a2bebda7d60a72c164cb7afca4c231be7c0654d44ccfc409cbd532bf22655cfac030fa76a4c947108dbbc513303c6f710a6657c3cc3420c0e5c168180b030c80b03336520c3d4016f81006192b822df2e0080e9c6f0d1ed0229228cbed0ea264a648c3353931b02e1e12b6aca36051b51ed0e61e0b81c1cf7833832e8199ffe18d96a2e3d617bc7eeca144ce342cb40b8f680a1b3229f3428b9b7b8936530b82eba0710f11652302e4e1b29c93b)
(br 167
(br 203
(k 7 11 0xa25e73a6190a25e0bb5837175d0f15441114905524ee85ea3d7060b1267d61778f3020fd1d92a08a4c9c684ef8eb1ce35bc3403bc464c0464cf3071de03c513ff1eb37446c7581e7fe3d7060aa9da92161264c3bc3cf0c28878551eb03c26164987787992e3b175d1b)
(k 8 12 0x1e2aa07a9397822255184ea692064ea4aba045555f56378341bf0f3c7ac1de360daaca606d5653274301e5da14df49c4453296b030d5495d68c1c4bf5d4d6a6518da882a87fa87c31b0370ef0f343ae9280ff9dbbd58ee0f31bc5fa1d93ddc354c4c3743c4957b0343e0f577270d813393a4723e8682dec0f5013a48fff487eeca76ef564c8223eaaa48ee5f1076ee3e13bc34ee1ea4e155949d7b1b0fec53b29dae9286f0f59c80bbb00d2e6f0df063d637bbf49d93ee96a89ebe60272ef7b4ef6f0d5317))
(br 175
(k 8 13 0x2645d92389f55601eb2b323fe410332402e4938c93b0763f2c70513150d69b41430d7320de2830f028ffe481bc94111019bd05078710f0106f7a4f1d88807bac87883fe0a01a729ed60391f97f317d4068c3fe1e06a228c9c5d1b3541b3306c031dc9a3e424cbc47d971bd19c878ac8ea0471c7fc1b13a182853970989c01976540b1319ab00f1171b12a224f5a09a3bd5a6e8086405ae84a33a35102202db1ff0f55)
(k 8 12 0x733603cdbc64b79b93205f6c1fee94986702aa76ba05593178e49fa85c14c68290fd107261ea20d3a0fd9701a73271aaa6603c518cf242d4407e8b8011eb64881370b0699aab78d93e8d6a94607c7237a32e97bb35bdc408a0c330d1bc019fb9da0d74ac064ce040a8c8fdc0302a3266328bc183ea48ca32661676092be1243cc461ed092be1b3de0bb57492166636aa2481e0f977e68d6ea7d71ab)))))
(br 83
(br 111
(br 195
(k 7 13 0x3ee238871935fdfc9dc7167450460c03ad9c472420cbd41b511443c44111faf503ea21568c2886b24a46cc95d1ac06df8aad313a778b9680d3928c2ee99143c43ac2288e38523ee2f62063c24888d8296b2d01a2ec906c4544cc8b192de6c722c830eb3b03dc1fa451cf240183811105dee61375e60f7830101fb3a3798221fbb683a50d1fb)
(k 8 13 0x290bd444ac6c555d01b05c3ded547cc2546c0eb6b112d32407e8f8a4c0220302937b03e302cb1dedf600302f605a223e23f65d6022591f13b17670e3021c5dc713fd3f50223b0e25eac1810f1078e35a3f60ba1eaa431f304e2e52a881b51810164e145c57e449810f034079384c5d0da8c0ac83af180fd878aa8b938a2ba1445c6eb4b408964295f90d0a5831fb49a778b276088c9b75ed3257e4075888f8852110d0fe61e0794b8c0b3928af03622a2ce05cbaaa3e608f5d511715524288bd4514f71b0521de176b112d33))
(br 101
(br 132
(k 5 7 0x535587915c422aadc4672b04457e58796a481f33aaac1f93ab597a8f2398e63fe8d0d0f27)
(k 8 11 0xc8af6480a8992220687cc74c87a859110fa647e438d09c9481f91f0b29d60fc9ffd081ea107e56444048ac9fa1a0ffc24b23f22a2639c3c3fe0fbbb064b87da1eb24e0bfc05425226544562d568511b131322da107ec3f21a2885d6533b187a8788b982d14250968fdaf8e181b2519833151f41a0356ca1561a023e606d4222067028ac98f3a427ec18fd86a9aa81647c47b4138f8c1a778591f141b2899533c89963118b1028a08c187a80eb27e0c7ec3981fb1f9398f89e59c7b4419fd89d67de1fb650da5))
(k 7 14 0x7cd0247a98a6c614c554a126b0521557e4041de1e6b0b31e06c385db987aa1d1efa0343d4409f6c78080d5f90450e0fdf1d6877938408087a83bc6e844383bc0d7d52aa8b7550481a7d8f07d552ff274d41699868778a8c87c15b42aa150a61a2ad094ab806c7b8b240406c1fb06efcb57c70c0d670ef39)))
(br 75
(br 203
(k 7 11 0x1f783f25fd5a7c3419288f327020664e2831c5c55542a82c35920bddc0d44931047393c70be7c44143d415454861786c3595955144414028a8c87784086968833b978b731cbc364c2cdb851112f978d16eb99336c29088ff85217aaba8aaa32e0f98365a0b2171a3f72f0dbf2fc1788c98860890efc11930d0ef37)
(br 195
(k 7 11 0x48031fbcb8066a6e03f2e0a5bcc2d0b114bc34defc0902ea800b1fb2d0dbf37170172d0d1145a060a51fb9f1a86b271435027b19f032551fbbf1a8682ad085435259202c05e79147e49c1f95103050f5)
(k 8 14 0x4a82ae8135d0ef0ba1ea0be0aba1de5e215475135d770ea27710d95a0f2b43fc9eba2e0aa6a4f5d0d85535278b8f9808d889808869b855110517071155dd140187a8dc0f10ef75951dd460472ec48a262cab406c383bc5f868d43d4145c9c0f03d14ea512c4a201ba8980f5351b8bae8a20ef03bd4e0287a8b8d968376510e0baa18e0b0e0db1fb05870d03eb3ff04ba414d43d4a50dc3c191b84ab4430278e17c34bbc135103f9c44143bcbc1484c0f517030a71407a898aa0889895cc1dc11553ef452fdaa0b5dc3d434bc0f51fd8bf0f50d1705ab)))
(br 59
(br 179
(k 7 12 0x132be15c343529c3735940305e1a0baa16ee28a5b92b3848ae0d53ad1658852461baa148455f1c317003d50d678706535152f4145385866843bc1713e7d63996e7d6930d2f7b39421327d623161de2ca3c1ff2180fa9fc8661de1eb2d07ff24445887f81f62fb0ff9629938e597ec3ca62c73024bbc46af580bcd8fdc7d285f1a7930d653b)
(k 8 11 0x1284010d030be1b5518aca5a0c92a0d551f39704e17868ce05adea0eb670da5032f4670d0ce1a5e0a1206afc06df8b8224eb45942110dd50bd53dfb557c70c07c3429397123011d50d678700d2f13eb1988b15434163e65ef170174229d0c53160049c16a7948689f3eb09c521b1a45af7b3871594783fe430bbca62c29164e6aef750069e0f99c57ec330ffb3555bc45f70185a2a320bee064e290094a0b152ef0d653b))
(k 8 13 0x302ea848462d3b09c139904cb417e480093e5864b4033580627320580cbf61951530647cc3d40186d3e35093140d93051a509c040c2c03190f50e299067625897888ebf4349f03d79c230fd96e7ff0799071e9d61a3d619dc4b1144ccb42c0057ec7fc0d85ebf622461386ca724ed940d22c5f5886ea9921eac30348b06ea918b70d6787054230f35809c7cc23653508c3454640d01bb6931125c230d1505009118b0fe5262c4bc5942d1f5a4d9c29230d3b0ef))))))
(br 119
(br 99
(br 183
(k 8 13 0xf84e13dea9c0c0831fd2d331355633d5030a4428fb8922e07bcbf4cd8efa302f3a317addcb43baba1d47540cfc4290fec873eb0f781bd868051314820a69387f2272f05c5eea82f3e3de14e9b9e77810268f6a14bbd7ac24af98b8696832069b7ae52856d91ff0eb03542dfa1e058340b811f510325053420109c2caf4585a51250c85653a6a485629175347353a88785a5f133d261425a3fef2178a9eb8a1058ff9447c068f8d793819d829c65369402110216f54f060d2d4d0a3a75ec989ad33841a1f0ea207e754c928d3834be214cfe40695b264f5c0daf270339)
(br 175
(k 7 13 0x8ee060ef00202d74be1457c07c7b4bbc7eeee1a6b84cfea2e80a5e23fe491ef03d52a4a124c7bc1a261de4a016671a7617a00e2c1c4fdc0ef5de4e3452c98778024c823b6932bc7dd78703d539)
(k 8 13 0x248694e0d390c729396f03ed02c3fe07aa1e63b5d0a7653b0e40afcda703059d86bcd39650e5bc3eaf9806653b1f4e45dc6ac35e1835c3cf54d57727250032610e060193e1ea9c9aa1a072d7aa12b7a98499b14d32496b03fd1d83495dc20a7495ec018facd4c9c5c05ce2720ff87d7801bc84ddc06a980d037d1727ab00bd5031aaa601607aa4a3de20c019f9c6c280b22c83a70333653b5d2d)))
(br 115
(k 6 8 0x1be6fa29427f60883ee3034a0f798611b7782e3de8b0e2281ad480d15743e601803d53792ae46f992d09)
(br 83
(k 7 10 0x1cf0d2881710aa920fc8bf530d710902fccaa75a2f0e1e840ab8109a5197d01181a1011533a35c9c199d2d152ba3e61486411396702686d08c811673933045df0675eb39efc7bc2684509acb4116739c30ef)
(br 187
(k 7 11 0x17e0061ace335c6fd5c813142305c7cefc16b15fb594e6941cf08738a01b0c4606b3ab88a6a9680d392f6185e4667058706781251dd1417d818672519cbc14a1c50d091950e1535e46148f8580581b3994344d19ca429a515e524d19c9c0e2c1187cc235ef170a41f14d67a13b0d502eaa713905879d)
(k 8 13 0x390bdf8019686ea82c3822a90a1555d1f3029270d2d00b5208e0a26225e1de09a0604d03675f35fabd0801b3c0d28a1191cf42721de255742f88fac05f0a2d9574b41f32f049134d08856286042f3bb510ba1e2ea4a681b39d811294640697d48112f390ef9d330a90aba61f064d01ace1f357a1016d8b3c0d28112af386b2d2905f12d035560c0c28495340cc7c17430213b4c179a68984e5205cb40f8dda883ee9a06be6ce769d53)))))
(br 101
(br 83
(br 112
(br 164
(k 6 10 0x2c83d941b7b128cc0b82fa6ba198d968158de1a28cb5d022ba6f87ec7acd41e47ec379c110369de0d7b17436672e0d94a980360cb2ca1e2c87f06f6950bba6af33ab)
(k 8 13 0x54829450a5ffc3dac98104f4b0621ac814bff8f23dac9812a60ca959c30ae8615f86946715ece6641952b2138228e1ea62c8cc0693b3d58f8932755580eb3f07a80eb29595280eb0f5e71e423c21f871a21b24739fc90d52ae738e10f3f9548574a522a174b41394b380d533387da7ec619d587da1b0fb4649ff8759f6dd82ab11cae075a2811333391429777ff1e47b41f875e487c08520a774e70f0a4fb4bb53611830fc3f20365e3e4293ed5973))
(br 126
(k 7 12 0x322bd93ce5202b4eb29590a68413f46564544c568370f15aca26b2520790f2d4c94b24441e4794fd6d89ac8a9fc879144640ffe9d772431b894acd485ac902e1b3196948d731d692542b9af6106ba75d4b9ebc97059492b3ed041a6a495f38a2bef0f88d9633c8a8564d494fd19a5)
(k 8 13 0x327da16d78308b9699ca44f6b28fc99c30e38653e91685a71676303e9586c8d9488d8e1856938b832ba098bcc65091a25e22b291b252940c8bcc6cffcaf0f33176617316a39b28d94a3203c5236528cbffa7680446ca5cc7108d2f082c94b98291b611c4234a3e2ce06b240f7098ce533e64972568a694347ec6115232b239ce21a11a58353061d9c9384a56b0cb8653d929294731ae94a664af5293803e35cc541f9a5193243fe0c8241fae05ebc4eb6b29a963512ac2cc1855835322c132b455d1540cd2554698b938a892c2432d092c24367c1)))
(br 99
(br 183
(br 168
(k 8 13 0x6429d30a46c6d94879ae01088a4191ff0642229130190f5046365cdb290f7303ff06590a4291f0f04d5e360a982011aca64c9c18e156e9a321636df416050831b0f160ac8dd648d949821647f4c17687c53464170994c9c3dc176482c3e20338d854397985f0c5e19873d10cddc3d4058ff8020147f4ffe4eb734f38d0d05e160acbb5646459017b63fe29e04b2275c18fc8832f305daeed97ef3ed250f03)
(k 7 11 0x1c54c7f62d00c098a8028ff9f40c4724bc50972591513053422c8a9fc85a09dc45a521605ac61e4b4563fe4e1e4b59255d78aca4458b2af72585056934e9a063e1340cc90fe985a4da68d806a0d4e06fa1ff1358c9c4d324538e09f25e414969d4ac3c0400d353b40fcd0af03277dc1))
(br 93
(br 175
(k 7 10 0x6ac8e6008ff8b29fb920e7922caa8a80d5543db20c1ce5d645464329f788719d781b2e638d0a9633583e0c16a7ea5d655b0a1642816e60aae71b5617d9fb51a0363bee5ac365cc7fe3ef9f0524c1ac95903)
(k 8 11 0x1f5af50aa020faa8bd8cc2ecfd4bdc02e1fe16a23ea00954c907b8061ea266ba5780401155dc010aa67821600c1aed580781ae8020053e1d6060082ee687581bffec8e900e3bc5c1987c02f6361a0a5cc5900aac1855e087c4c850d94d440d924ffc0300a143ccc2778bbeec24da974a70a2e165a0ba0c2c818852d0b1f1062e579993792020b82e1e27c5ca4c90f719205cd9921e2c95306522f6a4081ee669f033062f68327feb70b0ff5320c999b2643dc0b0f5d5163))
(br 63
(br 179
(k 7 9 0x3247ca228af68b99f3fb01fc92e4d3f495a4c8bec831ffc3192b206d4553076a2e01e175e03d47249a1446d6a0947e61eba5a662ca5cc9a7032b24182e5c01f09ce9d44970b27ee8de1007c23f9a71fcd)
(br 187
(k 7 11 0x3f97eda7038b066ea19590330300e5df41719c582e17554cd6457e6bfec18b90fc8a40cb9150033ec1d388d033ecb80ec85500f5c1d6b2bb02d038397770e2261682f55233300f2dbb170b)
(k 8 13 0x4ddc36058061240c7ae9c0a6142eb401d3ac8b84a8081ea201edee14784e69e628c1879828ec82cfb4518385c31b154a700e0c24b7b9dd067e21265f2cffc55790024285cb85392a88187ae9982d7715a2e03fbe11fd4f8593fb97171f516e18b24b9060daf6d381f6a0bf69d745c59568363ea15a7da831b2d0922d32c7d413253f307fae8079b8b8939f6a0b29fa033f777850b39256819b5595523332f)))
(br 193
(k 7 10 0xa30a66ba18ea33ee25d9c6ac3669c3fc259f0ced407ee7fe1fe87c299ae806a74b8cc139480e7d4cb4c93242918ea42d550bc0e0c7bc1b00b0ffc1ab01381c1e081480d4c3fcf63e5b762bf0c7f65314407f6ec3fd4cb453639f5ef)
(k 7 12 0x38d584cb5a9aacb40abc3264996483870d0307b40d5596cb978d951004aa07a8ae8af2aaec2a8798064d76ac07a8b18aa2f3124018f8d9ff806557900f898595e5c1e615740c00a1d783f30064d0abac61e5a01fe9d6e62a8b784c717787f43435d488b0f0fb564facad65892773ff1ade4830bb06773f703ad067da1e5b0a2c82fb8b73164ff20896f08ee1b26027539e3f39f2f33)))))
(br 179
(br 43
(k 8 13 0x2307a82eb0d3ab38cc00ba9711312553924607b85a136487f87a8463248d943bc05941a7d918d80a91d487fe49997899e12c9321ea2cb341de0440c53a90f5c913407d7d49989a2767010b12f161b583cacb8a644c1e60d6517920f316e72645bc3864c932261c60f248f342c818520354ca8292d130bf243d401649344d2d330b75d4d2c4b40fb79d3e9e6830521e5be88069e7c200fd9651f70d71671f1625fa2d43ccc04ed5956209999788331f3e81de265fe40b0ef65e108503cd94b43c1bb1334362f0f70f5c305a6602c3c2f03ff343d4d54c110d91f70d0710fd9e11f6751)
(br 59
(k 7 13 0x4f83e3f21694402168ff0a2c28978b0c3e66f802564fadc3420b5241f173ecebde0599c11d481667518309c854985534043bc591647e51e029077bf6ab6948301a720c2c4ef4f8031eba759e10e616528fd829a50902cade103ce4ccd2c43cd7ae9c34049fb90629e0e4c0b14d68160182d7ed247c111521fe663248c1f30f71be7dae25fa35d9786b5172f8b65)
(br 67
(br 103
(k 5 6 0x192221c43ea60ca526ab4a919e941706a24c866fda256a479278301)
(br 93
(k 8 12 0x2989416b3d883fc99168b95a54c18992653e833f1530ff0663e61ee2a41fecac31321bb51327e21fea6618f98b978274eb31ce61e26ea457d489c3e0c2d1533792b200f2534040f0bf242903d75346b990270bcb0708f5b670da60620c9c2c3c0b292d1f08317b10660dbfcd88d71bb503dc03dce0ec40b94dacf6b28191307b86c99968780f87bf845ca70c4187f8b202478758c90f920c645c0b22e321e66a6088170f1f6751)
(k 7 12 0x116510080182d3cda3c23e0bca217e582d1f290b43d840bc7cc7ac2d0b1533792b201eb55115052a38603ed4cbc32f8307ceb41380822a23852416f08a8fb3800d4d7802268f9685aa4e48b43e65e064fb41ee32564590b0f513365)))
(k 8 13 0x5f84fd63ece19ec4068b823865e4999d86a203f69d62f1747783fc7c3d4b126c7cc07f8bec3fe2a064fc4bd4c379ac82f587fa9cf82a45ed41ff0651034040ff813f39645c3fd4c7e3bc3d4d4a92a48f0b02e0d4406d48ce9a021de2c8252fd0d83fc35cfc6d40f254642fdcbc3172f00d94b0dc8548483c656403af841b6a578ba4e0a8cc785de03d74643ec2d4429d3ac7fe1270c181ffa9c2c24068495e52c3726d8162a78426f0aeeb8c8e17179591f007ce11f85527081d3ae470c1858c979590165))))
(br 187
(br 59
(k 8 12 0x34bc4bcfac179199982619863e60bc67bc8cbc0f99782d1ef11cfaf78b9822bf847c16bc8f3821380b778cf3b968075e660b8494ed37cebc25fa2bcac296783e4b6c67c0b8f99c4bd9c4bac81ca7e8732eb23f28f00103a720d76166faec0085a7582f233bab8aadf05f1aea07ccbc665d678405febd6178481a5e945dcb83e520bbe954ee1066aaf253aee4c0c2c1e42c031a2911e74a93538193f5643416d38e216a370d5a1340d247c9709c0f049702d1ff27032f8b65)
(k 8 12 0x19c2cbc8074ed75799d1a2e4b43d70416d08197be105b4216832f7c22e8d00d72790f51f056ce003e155831dc342a87a8619f178f2f0bc8f5ef0359c05c78343d70400f8471a1052e2be62e4f853c20d670bbcf21ea3f0e007aaeaa8b207aae958b81395b38680f97df641b7206ac84ed4937d9a47b08f85b88fa8ee07a87983ed3ae764ee2ec7c2c5c171728d1f7af58175eeee00f040301b10d2d65))
(br 195
(br 93
(k 7 13 0x1541b0f10aaf216a38788e15255553404553384e032dc10360fb4a8fc84e6707d466361a0fa87ec671ea207f85aee33cfc45c0c9f886ccc0d89e0c648fc8361a3d72e0553f11bb50cddd9e4fd1921e6197d304e5ee5499894c93f113255a63c85a1eb2068fc5ac2ae593e1ec2065e0cc29b10ba88148fd8cd446cc91ff83d3264a6ae86101e4978098a45c92160643c298b032d1f)
(br 43
(k 7 11 0x5ee6a5e1ac3fc034bdc4c08c59b979682f75d00d97019230f0dacaa8b217f809c7c91ac9a8ba07fd7d86d7cf24bc3c9b21fed61dc3c3f1492f2d330e208b2436a2649787c80f1126864878f84544cc0494ed0f337701fb1750191f332e8333f1b10f2f32d67)
(k 8 12 0x37781f29ed1ef056b7d96cf80f96ff0d4bdc7ec3414ef85e1f20a77c3de9f1f5c3003f625ee358799fc969b6cb0d6271f39f04fe47d47ed7c42e8b43fc2d9f00d355501a6a2603fc49b51ef2d2f3f10d61109e481b2d52e1e5eaa01fb2360bdc3d741eea207e21ed65a661344d37eb24fd43e41471e3dd3e3847cdfa133f51f512e3d60b0611f0b1fb4f96803c4724bc648f8454407ddcbac07a697996998144a47ec519f1f527c5e1f20bccfc59e1623e523f606cf96867e49782a01e082f30dc951003b12f32d335f367)))
(br 175
(k 8 13 0xaa9f010cf3f4a1beaa323ad492417893ed74941d5548c5a3604c130f10aa46eade6098921e27fe35d55e4fcd6408a48493f3659e6a5ac509f79924a2dc7cc4f89e481a11b2aa8c8131f302207c4ffd94dcb45908adf252449126bf4493f302f5e2be49f7d4b0808d75546c04d847cd26b4af01f5d3703c40357a4e196800c470c3c41ba3c5d6bb2e18b8d76ff07785f3598d106593fb4bb291aa82261a8822ce04524ce3fe0899c012cd491e487f63845c00e5ddcb517df08f3ebec37c0c92ba065491ff1189e79f98060ef371f30f)
(k 8 13 0x16e01af07b857818782f5209a7e617651f5d00c0f0fb0401809923e9aba30584875e06f64b11646cacc927cf44ffc0c9587b8c91302b6086856325e603d64c3e24a061ea2ce0194fd07c4c43af1e40ec5ac370920f9f7b7b892eeca0f84c920f8bcf984d1fcb3c8418b87f88fd249f88be2653f3c30f989ee0ef02fce1283f10f3170365370f5d0830f3254bc5940fa8b2c1e6e098831f504c02512f1650af0f5137b11543e07a8e18d82ca88d82206e5d5e7df9603e4a9a6b1446cffcc1790ee288dcb85119e70fcc3fd124bcc7e76261925dc511b030f672d)))))))
(br 116
(br 99
(br 183
(br 181
(k 7 9 0x4e1f04f2602561d433863309c0457948f9681f50279237d8f599ae8a3412701a66429047c2ed1fc8096a695ed91a2b22fdc18788d1134d0d12f33303c44ed36c3c5bcc3e4dd0b29d6db0f1190f034246e8687ad92332951)
(br 211
(k 8 12 0x6424968192d138cf2d494d29da21951db2057a2075434048f7a069d5c0d204e62f0bd27542c0c95e9c3554464e4570d8736c4e4909aa232288b4cc6d94aaea214a1ea232490eb012168713bc343d40b07a809149689c1920c2d447bc678a4b44e05a8c08fcf80687a87c7b0dc7f666ba9a0feccc7d20939580f17eb85de631f7134405271a23ee07c8cddc3c21c3ddca40f0880b3043d6047c5f52b0f75193)
(br 121
(k 6 8 0xc84d13e0ed85a28878fa3fa57ed86b87a88ccb851678a21e5f602b0f775119870a3a617a481987b86632a21e3457d4265f10bca3aeaf2793)
(br 111
(k 7 10 0x5e8242f60cfe5b74e07dccc09ddd461f20599c68691a5eb7683ee7eb330482fa52f9868f68c9a70331f20c9778327ee168cd94196daf9c18e6af2e0bd5ef328caff23da23bd947d70c51138a21e1f2135242f02f8d0d510f3393)
(k 8 12 0x2889a920b47f4a21e05d71ee3ea17583e47f4772d2708da3870510f0f9558f681f72718c3c327fa1443c92124bbc3b96c694e2d5f31ed01ea326664290bc207c9c925de1f787a807a8ec81e02418d9f0a3a60b4a40096a68d96307c86c878d19dccd443c19a6a48be5f103e75c43a3e52ba252858f83d49cfcc74d595e03e5dc0b83dcd27a2a23445c9743bb9687a85117d1a1c004279743d5bb80c8fd5d19680f1fda88aba303c0f97772d338d7b0d)))))
(br 175
(k 8 13 0x1c23db2e9307b46b87c9aefd7267221d040461d3ecfdc0febdaf58683da854990605ce81f266e1fe64ce4a31267eeee0eeab2e721ad3cd060f73b9b846361a671a1fd802e5c23078c9ac851974987998d89316e18551f68bbe5c6b933337005cb60d565c1199c99cb28178875cf8d75135dfd43fe491ed0e23da0b47fcbc4667f60125debd61fbc386859db03377144fa2eab2e05c32cf2fb8733c21c669f67ee0faa1c66fd6ef2673aa1443ad26015ffe1c3ef1b0bf3e0b8fe81f2192a83fa870ff904fbcbdcd707c864d7555f58167de9e62fd588d930fe86b2fb87770d0f5)
(br 179
(k 8 13 0x2adc64d9466afa4f549364926161ea16866418921eb0c85cbb28162b8bec925de146bc0b333ed0cccd5f1ed0ce4f54936485a558fea4c2c3d6041c67cbf40a27eebe93cdd50bf3e2ec987a85ad38f6a7c5c0730f5119afea82d6519cf81eb27024981fbb28ce4c04058b8ce7cfec94575185a3f30b43ce340143ea83300ae62f6a275a7d2ebe1ea1a326bd3202f0c09b55100bc36510a05c0cbaf87a90a186be6be3da30e5d945c00d48b44d51331b)
(br 167
(k 8 13 0x12a3fa1e535609525c304cbc7540d773541eaa6ab0940d0f589216f60f87ac1a2485a980fe87a86bb8b9380647d8293560110d490f305cdcbd0731b863b8f8841d10ca4cb8f73ea66a92e6e32b540f0ccb9c80c99c6b54368dac128f780799cbc086601e66cb2e6eba0581a288587a8ca5d194256fd1fcbd8b81a6502dba1ea0a3b7b20bc302d743da4080b0f312aa21b1a05b28658302e140b0f3c30491eb555d97331b)
(k 7 12 0x6eba105b2a21702a9f599c2800aa99c087a8d8ee0f90fa8105b31aa236135becd98d03ce04d9375d33934f8375d0f62e1b31a4d51331b1fd0aa0b17c343d413b6a6bc232faa9986c8dd483f18104764ac4392a68438798f786c0583d40f38d00416cd3ecb879bd1fd3381555d0735e6b71ab)))))
(br 115
(k 8 13 0xbda10acc18b11415b984682660de7330235d5bd0501463dccc6c1fa1bfa50456b03edde36115addefc5f16f83df3e2e1aeac3802c9e0436a2065b216858d8510b8102ef3ef990138fe9f7ce96a28f8b2588fdb040990f811fd9703e63fa1ef93bd0228a044b47be7c14fa1ea0d48aba630d8bd512513f4a7d995c8482bdcdf97f0206ee64c0d5bcc7fe0499d2d13a2e144b4cc6c7efee65c36ef6657e650937)
(br 179
(k 7 10 0x2f2b8f6826af93ac924ace0163da1a05e3da1aae7d65002fa068ab0d1903fa36588685d28017d05ea60a6a012fa4fa4c14d47bc26858499387bbe81f7858d8970b810b19f190586d2c287a82f2309f051ef0f500d571ef170fa3de082759f8d0d6787)
(br 187
(k 8 11 0x5fb281f1fd13e5e28a0bee4faca125793e1a04ee782044be7c3d411a1acf3e19c370415ebdeab87183044bc2703d43705f61c2a9782460ea85a13d78bc382fc105f0d2f9f0f50aa5e034d67765094388d0cd94353e0ccac5e0689a665a3e1eb4b3a0037ed55705fc20f9de82855bf15e17010da52a40dc106ef4c1050ce3f4b0e13e1a5e034bd5c06d947c5e17b582f0d67a5091ed)
(br 195
(k 7 11 0x22d7dc1aae13ece144ce343694670477c2d154cd7c48d0d7d09a161447e41a8b7d00587808163f0209c2c6c17dcba4c07b9f8ac67c36943d41745a677e01fe6a20c443f7e2e0cc7f59e9c1a6e03fe5e1f35f91aa32de6091262fb5108aba36e54b704238451f93ef2f9f0f505e66bf0485f17da8a7c0fe968f87ad286a0bc2634a75086d8bb049de9e20583c5645e86844491f6bb9bf379d)
(k 8 13 0x178701686978982b2d510f502e0721e25fab0e0aa2e0fdae86d441127c346a0becde60b870be3f33e7de5e1ea0a0d4093b96b282e5645d61bfa717370ceae15436942aa486df42685835a7458016717c9be82ff2cc08359f6ec86527b9f69642c6c9f0da50f5294cabf0b34a07972ceca1a0bcd25261499d945d07cbc5c9596dfd39b8552f011472f0505e4fa29f7a042f24d653e1a6080bec7e43ed2a113506978287a82d165445f4a4b94e5e06564168f9443bb7f97b08192dbbbfb9379d33))))))
(br 110
(br 112
(k 6 9 0x63518d3f26822b188b0f5f90ef192bf264c09f84bb19343bc4d94b040bd5d79f86d4806d7938c752388a9c10d3fa11c5720deb342a59739)
(br 154
(k 6 10 0x921b8df1e3f1705e4ea201cd1b387956853402fae4f421f8292e722a610afab02edeb3455d1155e5135b8837855584fd0d3f2fa9)
(br 168
(br 179
(k 7 12 0xa10143bd0e8f1bc0247b754df420241f87e8953360a07e2a1e286a424649447c3d88f7802c334a1e293f04ac45084819a5509f92c08a55e85437d29f8c83fd14d8287e0a6a47ac43af8fc2e846c0a47bccf0e295943bc33cf8320a57e5e352ca1246b548d2643594d4b7cf8322987b8de5080b196f7ff0fbd3f0d)
(k 7 10 0x4a2e1902e390f0cb586bd715e253f0a6cc5c9c0cc3744b3034fc5c6c376483717037094fd71649f9780ef0d648372b01ee72be03bc35926630813ce29256f014a53732464fd9c1f947814c6b54fc970fc090eb9f0fdb7868b3190283f37db11ede14a5cfc345cb327cfc03ac367c3f6dee202e3c034362b2e293fc953))
(br 84
(k 8 12 0x2aa6429cb8f587e55c3b9cb306cfe5c7d467a315332c63195a0b9267db461527e71a370dcb836c67e5e598cad51364cfd7e077f381de5355833c69bc34338c8d9f8df672e32432a119c361c218285d1f9a90ef10c9a2689afdeb7a93f630f03bc193f17e5fd38342d6f370aa923ed3fa304d28556142d6f37e7165922a9c8861eb45026c6869f8866137154e52416a681de2853b47ac24a76d1aa8d85be497d4cb84d2d6333)
(k 7 12 0x996f358cc2ec60fc3fa1271346472ce1145c331663f7b0a54c5cb423ec443d8cab24bf4661f90f62450fc345d8c18d346472ce1e25cfcc200d3ff0f15b938143f37430fc31978b59dc631f8b86e3f33a9214548b98e1c7f3e1baac026a4358c0ccbed4a43373f652f)))))
(br 122
(k 7 11 0x1bc06b7d08225485eaa9788ce82855337d00b851553215436a5be84197d20c3de152112f9f1522f833a0a1ea13a4a15686642ad0844bc14240897b04548098201c36f0b4a92f15208c197b0674016f33061b782ea4058c3bc0443bcbc2f508161de0237a044befe5d420ef9d330454205e6608dfcb85e12a19d530c98b013e88b01a16f37)
(k 7 12 0x2b1b31878b373178b9680bd59785e178b8362f51a55503170d8d3ac92265519d7a33af81f87896986c6a21619d7c671f02ed2d0f131a8d2a68af07d76ac01706be1faf0161e1feba8b1851a500ba1832741a3f9f0507797d497a0ad647c16e9fa9a451342db31b1f06d2831cfaf855a12f0561)))))))
(br 131
(br 157
(br 175
(br 158
(k 7 10 0x35809bf32c7e090f55f13c5907e5dabd1f1095106c5f27032120f1b703f20a262a284dc37b70141f37284257709516107d7566ac8ea270981fc99ffa9c130ef04f37741405be8140d376121)
(br 179
(k 7 12 0x2309fe89319d05bf184e245ac4e9a5cc4897d3525432e35aa46669b04686298124753127e3357ccb954d84ab513e54ea9f91c4c394e0d37c8467e04e435a09bd02389a9830861e209febe435a6b650ef)
(k 8 12 0x9d1fe39882689194d42ea40b00f55f51056121851db95ea2c227fa1be889b706f52b7592a41901642a99b130ab3fa9898723022c3eee4fae0ab233f13114e3d727a9891af466bee85f6b27af06cd382c247c0b27806bb87a849f85da02f05b2260243d49febe5d61fafc9fe538153c0b286d40b14ed4344ff07aaf80b371f03ffaa06c48ee1ea7e121e2a2060d616266e89ebc0adb80ff5f5a89a7f81de0180742153f0af33770dd3e460dc66ee233f73fd02b6e1061e2ab3fa933c9f4c6e8988a4f825b89c0adb89c3400cffc4609433f7d8949)))
(br 191
(k 7 11 0xf50c4c09b09a286d6098078afc3a183293daddc0c9c04f257c2195b5a7f8265d1524ff01de2a26be1f6305c9c5f7089c66d3d499ae117dc2526b97c9c0dae6403bc542b43056a4667a13827a909c7acf5a606e1f64e0601456462782006126e3e21c8427c7bc240f61f64f162b87034f89)
(br 199
(br 111
(k 7 10 0x9cafc10f837e195a88d832424de3eee2887781f97175d10e9e8105d812b0a2562f40c7cfd4f607c232ef0f7ef80bbd0af9dc30a02b5f90f8f3819aa784828babb81f0fd3769fa8288f5ba88cff4b77b0d89)
(br 103
(k 7 11 0x9d7c13cad7457a4b257cd4270dda8de09dbd7d821761c5fc931813c1afd383a93af8a75f1b31da8f79788be57a270405afb04326dd445d2558cccaf5fbd0fa6a9e3def60130a4e02615be3610c0a0927012fac91ba7c32bd06549be1fe5f3d15313820ad742b894f23)
(k 8 12 0x9fe0f5089032258c7c139443f9203053041b2240d45f4242157c70c1f624d48c39c0df47bc55d789e9d3c5f0af095f773794e1ea2ec483793cf80a2b510064f8210c141a4495837a8878805af1bd47241f8d38baf8f7978889c102ebea20b827050a20abe9d6145f40493ab868bebf44958f7bd84f0ad440241ea77510f10baf988c2434583609c495805c687aaf82ce82b5d05e6417c6d562fbbdf89faa028bd780504cad3c2bc1892387)))
(br 179
(k 7 11 0xf53fca90169febe016247c24d522494fc084521e608e9c7f525ea0132a6b4d952bd99cd07fd2016cb363ea1fa65379a2ebf0e14a532e3109f6c4ff6de88d64ff0b06a9fe588e24dd0872ebc21a4a7f8272f709dfbd0613e882ca9575fbd37ca907f97c22434d4224d4cc1ffbedf24605b283f7db1f69ca919b6f54e90d3f3d0ef)
(k 8 12 0x5d7e6c04f0424cd129fc483f65d0019a84835ee24dcaf07ba74f035466c10c266cc31ac2baf7b11877852025f406a29ebe0778dc9f129fe0ad944d8ad2af67e44918688fd4a99f89230a9a313d78274fb74b54430d897bc10d17b03ea1e2d617af5f0fb8600c216240d7c70c42c49184813d781d38a56b0ac57e6b2bd81489cdabc2b8923870294d17042ae4981605bdea98c39f40ce7d74272b2a44f84c5c9ebc0775eb8d0bd5046bdee19f89033f4fab)))))
(br 177
(br 162
(br 183
(k 7 12 0x6218f8806621c406525b837077a4a6de9983f030947ee258b8c2fd2587032b2d1086bee81493880ef403bc7c50c067a1e0ec0d949f8758030f50e2775f23f200d36f442ba4ec547c0c61c0f710b04e0f0b290124a27c26e412c38254d1384c281a780787c928c230c380c3c421c3dcc04cc61c3bc094c61c07928ae9eeb22c81c2e880930db812291bc951)
(br 191
(k 6 11 0x7ac3c1564a1f63ebd03e37a5c9ea18d9bb0778a898260f01f0e864c819386c89afaac019987aa8077a1b581e0781e4ae635dc81e4f0ef0fb01e7a1f1b03d7264928c93d0ef1329)
(k 8 11 0x3ebb8fa667e1f4243ec69d832154cdf4fc8c9517e8beee44918c2890c32a8973112be1fb97b8704c6202313873e859483342929ab721aa7e85251aa1372eed9034f09eae218778893759013c7e859486ec2fa017676e09c3ad9a7b8594851090de4485a89bb0e4813932a3121215c26ec22efddc6193c4a783d3645da25545d42624dc0c279481de1ee2ed00c9c290a68c1fd16b11fa3a87d94e4805818063e9b1209ee52160a615845bb0e4813dc3ec2ca463a203dcc892f8a746f0a99254c273d9035187e3)))
(br 99
(br 175
(k 7 13 0xc288c80f512ed28c194387d98e1e49137104c5da16f4613a90f114752d792026324a054bbc38898ce5aa8590c20c2e4c6704255976504aa21ae6796ab2633855713327d8553eb539f8d146a255bb7d264035507fc13150a64aaa1d40c1ea0efa9c909)
(br 183
(k 7 12 0x1280b7d0ef00c03090124a0ef0b16e126b29c905bc692aac930ef0b2b5560bb5444edb70f2971064db030c616458183245e5d7dbfb93e00f553f0c529490c24998e2631193b43c2d94e9087d25de2e1456405e480bc73b3255cbbc299283ebda7df6e0124a9e1fb902485e4875809bddb0ef4d)
(k 8 14 0x1aa05f6ff81896a92802cbbe7c1387f9f897cc5c7b00b51179f32ccf5400c7bc3fcdf62640d927d615cfd47d351f67fc3aa77cf8b87a96e04ceabde2e8905de6600cbbe7f548eec09b02bde1fe5da241bc96045dec40a8eecccdc1700b03d5254f0bf120963421bdf4c38c925c16a30636e5dab7a0058759fd9fbea9e877b181f45d7d543ee5b88fa4497b89b96752309a3e5f03b48c27c7d2ef5f5526bdc391202e1c093a8129da069a0581492977819f55475714fab)))
(br 126
(k 8 12 0x228ad981c3b7970e4f85311b842b0b3953c25d8a9d8c230b8831134dad019b72513813d48b9536e5b97e483b9f00f0f119591381d8b976948179d87a8dc7fe292cd3f25441530a54f0b2aecec932a5bcb9970bb6539c4bbec21644c4f5233949d9b81e11867130f61075133ed28d3f6a40619c2e76372987710b068f18bcc6a25b8544f1352429520aa8db80a5f92028ce6e0497ff7764b3851a24df8c190c5fdc77c367258514a35670649c1915b718400ddd9cdc0ed31b94d04f4a0ad486e27039909)
(br 189
(k 8 14 0x3bc3c5a2578bf184e5b8122a00c2e3fe19278913c1b29d6030f168f18bc2404f0e1e2d10a45f8c172f3185a8d481a87a8480bbe8249dfbc318a82b4a1381a7b8150903bca43c15a99905c0fcb00f64922784fc3b9d580ef172f03bc9f558be1c94142493ac241de2a03ebdc393c5eac8a4eaa5480ef09155f49c2abe83d0ef1521de3f2122a04e3fe0576555f4212747e424141ea5c1eb6600776ae120943d4659f57aaa45702c9c38e3270ef0bc9)
(br 90
(k 8 13 0x77858494d050aa0a32d342c268589a0a67230ae0b2a228264145d14098270a9ace9da2288742a6b3ca86667239f0f1324e1c59ccc03bc2dc5321e7a07d0fb5500639c0c4d54b7c90b2502c4354c38c97709a305da10c3c44dc4a9c9750130bb764b3979525489a04a99525e6aea149c424918c9498779aa6b387da50240c166a6ea64f1e5abcbc403568e2532a4e18e9a50aa848285b94807125497e48670ef0530f3e0a634edc40794c1db2d58665e4aaa1aa2e1961c94bbc232746fc60261e9dacf0a0130f4ed670ef4d0b4f)
(br 198
(k 7 13 0x3387687a82a77b60301de2a077f081df5a03bf851dc4e302b7a01daa64e06471c206533201e2ce4e098cef4a2024d4ad054f4d13d5611c1f6625e10e1cb2048192854032293aa8079df08542af08aa0b5a02a3b8a7580f0240e64431456534612380efe10a94b88fc80ef3503bc433be165)
(br 207
(k 8 13 0x3310e9ace0779462e6703bccef4290451713078176ee29900ef7144858b3bb0243bc56a4f409dba640a8c81b85b0dbe4809a3325d6a407d898122a03bc4c9554bca9325c2ea1246a9ace28554bd2871d341414e4913522242e4aaa4e885a15e849433e0cf0a4a0efdf4d0b4f09a1de17c43bc2c178480644f25327a1de2a04d18123501f6e108a7249a1dece3f20bc9a2617e490e04d6ee24d0ba30186dc2cbf25d4610860bb77116e1de03bef43c374f4d6765)
(k 7 10 0x493c1de06bce120f5077829660c65351e109a300ef714c9e80ec4c2724bc540ef0e312c92f501204dd8fa1dfc6a202684037d4f2701245d3d5514326143771332f0a2fa25cbcdc15e1cbf868c145f7844506ee20de7724bc2dd4ab055174f452765))))))))
(br 132
(br 154
(k 8 13 0x2ac47a268e9d78b707d3f9077b643d6cfa35e11aac2e03bc8d5666aa361d8171512a060fc1de26464a04c8c06699642a07c43c557ce2fbaaa5e156260615059dd13059133f030b0673f3581a686e0ef0ab0dd1dd04cab033f00c2ce9a48b2ab130501dfced315551a20a087231bd167af0266e09c380fb13d11552426813a26e0657123380b22f7c142f3599cd78b006161afb0e054cf0a26cbccf3e05434579ff87d8aeacec2dd5ece09954bc8c3bc1792ea76719c7f48c67853771)
(br 175
(br 164
(k 7 11 0x19654fa3675c1f87fca9b25d66b8cb2a1e20607f6bae1b86f0a1fcf87c809c38ca763f9f4287f813dd13d58b88e558680a0ef5f3653a0283bcbce2dc40a82a279eb8d82ba60f8abc1f1130fbdd026360ae9ba81be9a7f85db120cd0f72ed65132523)
(k 8 11 0x4c133f1ae060985ee85b9e898a8ab49270bec0861d4e109fabd18ae077dbdd576b27af0ea11d38ea1a6e15c573d0347f48c5705c287795e11b4c4c2bcf95e5f7ae068ae9da2b9f5db84a7f822cbcc9df427052dc5da2757047a7a30274e15e9d948c750572fda7114fde8c0b850d370139b05daae0985db91877811c5b281332918fe8c61313a1fe11c4c8d96144e87f87e48d0d03e2c23898cf6e9b239f3b71))
(br 98
(k 7 9 0x477687ab89052d603c0c9c2bc386727031b44959b66f0ae1a1de448560ff0fd370a54eb902a630d3e8778c62fbedb84a7f9762f8809a2ddcf9d833bed38161c09c495c161de0580d3f7a33771)
(k 8 12 0x2ac0ef2313fd8c45f398c3703890ce7e28614dc1df5e0c6ce28d9ed52a33b88e2564e388d10515a7fd780327196066b2b318ce0b99cedc42ed5c253fe7c3c29c247e458ac17dd5aac382857d584e0eb3ab3c38a72deec253fc04dd857c4d5c3aabe8553eb0f78ce1f23187f806ebd9e4c16461170e562dd1c63294ff0af7d4ff55090ef1c429d5e1c29d5cfb0ebe3560ce557d870fd0fa0cf5ec26357871ce0aab868630b0f502e5c3be1402c3bcac55c4aa8af0ef4ff09bd0fa9fe5d848ce7e318572b67879f5f))))
(br 142
(br 160
(k 7 14 0x26c0bb79d46294f60803e4942f45441728d240c42c34e7877b05c3c2b248f815a496a2e17824ece3442e4e550170bd1511b0058b8684f0e3fe550a617691858abce3d62ae98161714564230254f23ab08d9e1c4e240523fa6ea6ab09d9dc433a76ad409f2c2c4ff5715ccef409836d47ea20a785c5311f63)
(br 164
(k 8 12 0xcef417c1231b0ddc406e66463652b4c609189c4a28331b09587c115efa8752a7c4d595e0fa0a755f8917c558b868055f7d9b4ff01ff2a4ac484589b507e625797d995dc14e24346bd2c58fdf46ba7f84b12448d3a118cac38266be982609eb8263d64a1ae264add0fb592307e230fd145433e1884fda1014c4ff2c07f5eaea207d8230d028ff4cc77408ced4231d37527d9625e7c1582310fa4fdd31465c5fe7a527170fc4e1894a9fba61967c27853840da58708c3bf9c03bcc6542887884fae615084ed33117374d3753397712f)
(br 168
(k 8 15 0x5795e2bef46b0b2771013b52f0359caf7d19c2f05f2f3393c287c814ed47ac1ee4e1fe0277b2f09d9e1c9f462e01403e47ff4d9ebd3fce719ebcaf375ac9dc6940fe08ad5e0aebc0bd1576119c03bc7f43fc19f443e614338050eb2563094ff0bc670f905e3fa1fe19e1e8dc4c43709f8ce202eea1ee9fe07827d787c87f462e1f83bc0b30be8178ba2ce21e7cd9078488725077afd87e0ef3b0c56f50b02f7403cbf61e8c0967d16329)
(k 7 10 0x4d3fcaf15c57371d80f2ed0bb77101f5e57db84cac18d7c2cd1673740d1318cd81367af0c25187d783adeb757c3105895bd2d42f74bca30f277121017d36718cced603d9c3f33d788a5f9b07c670f277129))))
(br 152
(br 179
(k 7 11 0x1dee2016121de9fe21e9433c19f8178702f0f06760e2cf0ebf3e00cfdc879f13fc24388243bc2c7628d56e22f93e07784d392a2b320ed941de9fe8a7a0581766c50ce09db05914c45582c05a7fcfb281210a2fd0fbb8b291b3805b2b88955999873b1f38d0a13ee1e7c870778486b870243bd7ec170243bc1704b39d84cee83f2fda3870259c090efd151)
(br 183
(k 8 12 0xbe0f09c96889e00d3f4400d141e121ed1e4958316483fe2e9e018bd47c0ff8f89a9e5be49593814c2d3f266c0302e9e27d8a7f8d71ae85bae62e53c0cc3935e09e07561f68c9dc40851f173b613586e21d673404abf4e1fb876104a0b3f6290ec914fa2c90b370f05da9e24383b1fd321c9584c9139643e143e467d399ed3214be1e6794c850779f58de48763082c1f1f9f40e9c1dfa2121a23d643826146c71317443c3f17a351)
(k 8 11 0xdc0bcca7cd84fb785d3c9c176682cbe08c26ea3a94e2f469e07d2b17abb85e8c9d14669fd4a30fdf45d3c03e2f0e1f4fd3e8c13ccc0c1e575f5603cac077e888c2eaa2acab5f1995813327a07e0f56685c0c27323e048666e1b84e0780cae1402f0cff46f077af84a8f8d446c0ac0cfa0a77b7d2b0ff0fd38c370f9850ac2b03688480129e0756575e145dcabb103bd7c30be8b10ff03d7f24013729e517d18972313d032b6b4ff)))
(br 162
(br 124
(k 7 12 0x439ac19212a3c63361eac6c3b06c91bfa89827825f871723d982466a12119b82fb048c4c855187e301f03d7009c123134589093aeb71923ed6035b91fd706e3e2712514ff192d60063fae0dcbd8723138935c188fdbd781601abc3c43b1ff83c0f09c95167)
(br 120
(k 6 9 0x7938025448a17922abe8d9ce3d046b27113890ab0b03e7c2fc8c42c0efbd09270121dc29f40f103bc24077848786e880b09c95167)
(br 116
(k 8 15 0x4b64ea1b27c366090a394f89ab0c10919e7dac00d7f7b9091f026160fb0dc264b821f81fc092858abb901a3a9fbdc85da5de4a99094f894d03ea7dc2827c3a7dcf831b94c8c15ca64999f75f90f4c53ecd75ed0989004d7e6e53213128a0c18713dd3df626aca7428bdb46ab0873ff27d58bb5f443f18e3e1a31f6ae7c2b896140353cc69c06a7b85f74f79f71a382bda2798dc84b39380f50b07d4fb8510e9f73e0750f36f54fb134bbc02d7e53ec5dfb203d6bee0dd1990989035bec2853a79297a27e8cc8487ba7f837a73e8fb0a0d90f0d0ba313c43a79293fd473e1284b0aa7096751)
(k 6 10 0x9d9d12490d113823393dd4ea2b22883d61389558a2147457dcd6cf0e09c260f67710138904ecf0e09b8a781304c242787ba7f8d61cc34fa3fe1367d15113c4fab5531))))
(br 122
(k 8 12 0xcf232f0bb74ff004d942edcbc2154f6e5e6ee20ecbc19ebc19c8cecbe9c8906e46930dd4cbc2edf25843e8becb34a00ef6f15f04c34bcc40bc34c4590465e6a0ed0d72f3703250b2243b01871d706c3e203c7d75c8e840307d57c04ebaac0ef03be4c8c34c4bdd4a10065ea10bd429d72a0248d56be0aaa14b36ce01de47138213fc03d69247cea3679b02e253d342283bd8c0138ba5d73ff0274a3f204984c4bc6b9787a03891925e07a466f124a161921229d2a8ba1372fa3a9)
(k 7 11 0x33984af0bb4c36e68a6d6e42e2056dd3fc1f87d420dbd5a6af89875f03f232155f0f13820627f5e4ff1cea1314c74d5e04f0f160d27cfc0e253c329a6653f7103f9f9e121c033fa5890d7d314bb21f79669ee81f15f27172f55))))))))
(br 119
(br 163
(br 162
(k 8 13 0x6ee1f40dad25342c4170f036704f7ab030b103ab0faf0d1006bee21333120a73979a5157262ac3ec3f27a06d65207a1305127626e012ee1e53d88196839a5264c4264fc137a5d8244f3858b058afac68832664a4cf8414909a7036b1ec6e0197d401b58270c6b3d990791ff09de85f090300e952624449901e5a2e7d0f4293907a1ef32220bb453a087a5b6207a3f25da025267e6169e8687b38099927c13863d0f70351)
(br 183
(br 167
(k 7 13 0xd368a8822ddc7b8268f844fe4251bb797583f26845241f9fc87829cb0527e7f2761480c9614030f809031e888923bab12401f0a76812e10288ab803129083d030f04524fc35dc2890800c9546174c8b9e2682ed1f0155ba60f41ea7687c8683d0eb1f9287a889a922e2d79cd6af14fce3d358882e14f1a0f036b2900c0187b69c3405818f83ee10ec1403a71151b1)
(k 7 10 0x89b87c57a497a22435a00d14a2af2902101d70226e1f02622435a344d61e2fa294bfd82283c075c1f13622435a01e3e5daaf290f9042139b027b81d894892b121afab043920068a220be068a52d6098dc1f899c8012dea3ee4a05b9ec44c866c14e07a36204c44a703d35141))
(br 190
(k 7 12 0xb44cc4239c806c48bcb66405e362890d2da105a8a1f593067204cc80aa83e0f05a16929a0bd04133109faab0156aa813050828a492f0053987f388a27368e220aa12390f8b37317d5666240b03ce5aca42684500d588ac31a61a22998923d6a65aaa0168f5a9aaa29b222c243664a6240b944b4825e07aca28230c82ab00db5332db1296b03)
(br 106
(k 8 14 0xd911470af1f2acfc845790a48af2ac5c05d7e890869f40f44a1eea22a9962736235a0466c894d8991211d8e2336920c434098690934239e8a7471311cb084921544caa9445cc405a490869f45103124132f00dac477426c44111a62336aa8a1444d90944345c064488ede223e58889813212680ff9ee391c0f47fc89e7530900e7c4526d4b49b6e9922609a881089cd806136b1141)
(br 99
(k 8 13 0x2bc26809f4e4018e4a45e14b58786c8faa6d653322b4452417d68a45a568a4292ef4ed05a1600ebd360207b95ade2139a00eac9256978bed63fe55827362f4121012a70a2521a62a50a40c410521e30614a681560c3625375672046b49b411482f4db980f4c6b0f3212dc6b078adc7f46b55e68522d510f042ad1ff135f4214149024520b968be8333ba0bcd40497818132144807f8988924beb45204c5c024ad2ef11498904cbcb40484e24512f4125)
(k 7 12 0x268aa019784aac112ac043705e079e125a1440c0921410226e088f87a435a290820d0a62cdc0f559165a5114818a64da291b620d46f1609212ae1b6a1af84568758687e435adefc4293ff04e6e2c3ec288483bd7c846490912523e014abdac587da1f66e178196e9b0f21de0dd5e2c04ab86da91617d389b8bcf1f68293b9f0fb1374e2884af90852511f250b))))))
(br 187
(br 99
(br 121
(k 8 11 0x12607b755277a0637844ba988681aa785290408269da625a42108ec2ae99894e384213f4168ff8b86885270b4861c5531d7a8222635a16855cd29c7fc5c290f6bc311fd2bc29086bc3ac3d0dcd0f452eae21488809d9e4e2c216be4ef419dd60e9c4182767a75f32054e83d50d03011030a2f59e4c43a0ea849b9927aa06c71349243a4c9ef4fdc5eaaec8d5030f46dea81c5b1caf11b2649ea81dec180f60c9de625521d2606be61fa8033eb87d50d7d)
(br 101
(k 8 13 0x1890d638429f20c44bace858294497bc3ad3b8f02018065de1ff3e815be818032d2131cfea1687948075cf8184eb9f639fca68cf290fa2e1f7035f3670c414d097787f201806165de3fe016064eea106064efa0061afda05d685785cf8360ebbc13aa4a97f5290269779fbc181af9c484181c5873670524a7eead15e7f63cb38521dd7ac0cb6042d96140ffb64bde2e0084e52ce20c05969c07ff06fa064fa14c43e81c583860c0c069c19cb4871c1f6bc2261dd4fa523860c0e7c730736f15d006f25a3fe00dcdd67403ad3f0e7daaf0fa4a5207b83e0eb2503850b8d)
(br 81
(k 8 12 0x2ef13e3fa1d607ec181f93de92a41f4fe57ad3e1f91fb83e9fc81d616bd603acfee7cbbc0e147d01ff0f3533d96952032a483038515217881c18a92bc0cbbd5c262457057128f69778181fd2ef3f901931009fc8a3090081d38233f305a064b0acebe607d772d1f4031f23e952025df0227580fda324c7c8025de12de0fa1f274d09cac00ddc4aaa5e0624e061f54c483e0bea5fa4a1f43cd4c21018212efcd3ebd8b8ce0421e6be6002be6de3e9faa7782fd2f74610a7ee06cd3e806320c852421fd83da9d5eb032ef772dd5)
(k 8 13 0x6165de0140601bf5832033f710a061617a070a1da0b803db14c290aea68d7364934f87685216ba89032b006ee0142687924d5cd032ef3e8fa32ba0030b2efa989550260377032ef0a09ddc3cc1dc0c43aa2e5a042d603fe2eee4e5a54816d51693c480ceb9359c0554cd8006fea7d771727065857707c24eb818bb396818d0816064e20d489a334b5bc4032ef0a4138581a08fc492813819583e3f71be0c1f03fb3e9d030b890ce42338183e33908fe8111f19c873410a9cfac21138798ff9f4b409c447d524dabc846b5781f76727e240b1faa9c659f172703417b81))))
(br 115
(k 7 10 0x9d899f0bd032b0584822211582dbc2a5bd049f6f902b5d13b79283696b7d180b6f27c0b6f253fbb107b576041bf7765091c2061124e077205b9c382b05b780b6f251dc10bb84817276f0fd3fb1122261cdebe38638b28176f1f33ef4517a561f5724fc2195ad12163e84e13bd82709879bfdaf59861f31f5ec3e83b4264e1e61fa4481f1727256f81)
(br 83
(k 8 12 0xa10f65a354b456ce627d1c31a7b17c70d141a2680d9f1043f49c29e11598e0c9067cc4e40277e7d60fb2f087a5094829a1253fb04eb27a11f4bbc2b0fa869604753e8f23e19006a4792b9f4023f209e84fa012ef0d0907c08dd802bb04a2d081607e978411188068604a113e7ffe122a0cc422b8809cd38a541508a1291f10804f09081589988567a224c542523e8a0114527a10441493a28f84e427f61589c292d03a948922f541c3271ecae24290a5d457a3d394a56e267396d)
(br 75
(br 101
(k 8 13 0x850140a6c4ae14bdc0540af78b8561deb4753fdc085b2802e15745d5ef1700b3fb74ae8b594429fb85a00cffc9a56fd639d54162b4ed05a0a0b1ff0ac9a1271c5e33557589250eae21c6942e858199806018fe806068aa8a4085b7884e3fa3fe007160d55b111c643cd2816d88581b285203fb621606bde2f4e05816ba11e2d8e0a55f161f1582f030b5e422bab88985bb8038b1346203a70aaf23ab881f2d04b16ba06166618e7ee0f3ce573f0e14a94071610a9d61e47fcea7ff16428292d791f0b898d)
(k 7 12 0x598873ad05d5082752b49c2733dac41892b3105531ad053902d38b5abccc09c7c27193100c639e888061e88af98112d20df828b847a50526611e95422e627202c2d284162f7e1342f54141387f47fd621903b4192d04e1fd1ff0065b621917bf0325baa621b4e08e0ac73d226842bb911c47a708313421c4a6e40a71d5aee5f97e7eb9f8987396d))
(br 67
(br 101
(k 8 14 0x3e67fb05a264a0e72b05b282765c32d0650b158991c6803a7006ba4600e9c00cad755e16ca660135d139581f32b5eb2f709c9458c598a7d6052a6bd61b4e22c270b0295d2b13af597b845ae9583857af7c293fb13b6b5745a164a018060f300d3b42e9d945c249d42c56299385615856ba233eb01f03f5b5de9de16a64a0ae2d86128ac8e362433cfa19e9d71fb625606388060b458163e5a42058273ff05f38e2263ea9c0d0fbce0d772b124a616069a2c47cb17082c844e0ea56d3588f8b12b277f51c4b12d0f2967)
(k 8 13 0x8410dca8415b384581b3cf9fdd894239d7faa00e35c33f16720859c3287cc9c44de88c031f329594ac0fd006579e1096b39cc3814b3d086507ccbbc0bd7bf5c7e6f40c272f5c3121380307ddcb44ece0c40c39c7e4c58a3f124b0204edde7f20b03e74604ea65a1f377d527cbe616ea8ee4a0ae7eadde0fb81697781bbaf58420581b2846a302c7dd7ccfcd9c2309c1e49d7ac3cc0b57ac2c954c248fb9dc4a10856067e6cf121a120c47c14b3d095e04e3f4aa11709c366940caf16d0d8b3c08058f864c4588fcc940b0c40c3e59c0304b2b543443a84d962d28b85a6608819a34d6739a7))
(br 101
(k 7 9 0xca328799fec650fac0d5389250a501c5af8834c3002063e61d41a16e2cb4e1e4071600e2c4a70871a501c59789f585602f840b199de2cb5963402e5a01034d03e5a42138b17082c844e5ea09daeeb12d0f2967)
(k 8 12 0xd521a9a1609c0411050b5620086b388e32d1c14179984e2e037f4200c2c31c443408a3d082808c0d097e33bf6ab434058a7a0025e23e60be1ac4a10b562ce0047cc01d8b3c693e006f57c6fe040139a50421a5e9c93f42102b171c0d0b8729c00ef4039f284fac07c8e277e049405e0a2601b5bb847128a02cfbc5e059778cf4e08803089692a9c5e0a2a42d4221c51531210b38086848439f7d885e803336ad39789f7942a32249c56dde8a5394e7a5fd08bd0fd87396d)))))))
(br 183
(br 99
(br 211
(br 167
(br 193
(k 7 11 0x3788c08053d01ea803d5125355a0f8ca07031d6017543bcad03c248fe5340cff6146501b024f806870d1ef16a1d6148491ff6981eb87d963ac0bb47f29a06289355a530a7e200f541de09a425203851ed)
(k 8 13 0x3d0f10351751266e016066894c69d83de5fa35c0c1d8f94979835e3acff59a124ff4d3cd2f52997786403e5bc4853b1168a8bb878160165deee1da0c47cfad12909f1f18c28316b918f883ebd50363ac1f12f47c630a9d627690aeecf4903931bd0779f4f1a069a107aa723f321cbf407ca40903851b9ae28ec807581c290b8e6f4d81772140fd42d386d851ef10a1fa7200bb40c269baf1a4601852033709fd703658581b541))
(br 157
(k 7 11 0x6e07a2199944d345e14a22920db178918fb8990cd83e04f1c030949891bcc906f4e0b031f0bb4c9018990a88058fc0817810ed0065d65a87de0417697c3ee5d66a1220784a7048f89b8428f9b87c872870070a00cd4bac241ac29bc480f9768f881a89c28fb80300cde043b8ff72dae7de85173f127)
(k 7 14 0x6897c3d9209ca534030c83d120643c9cac4d0a47d032b026c2a7c0cac1be051a09428794a887c82b892300c520282f8d09c915b6e1707dd4a504ca43cac098c819130a5bc42950eb909aa42de81d6319f0309f2ef8701f03638526b81cf97983e0aef40cfce142e3de428240081d39b93e0fee7c13c785002074e760b8373f385354d5d)))
(br 235
(k 7 13 0x79480ef1f52b0172707948171d939587c8564609d34269ec3ee4e020423de28ea8684e28879b94806408ea86a8878d64d0c939f7a349facb2ba3089491dc9cfbc278d00c9f7b7c0819e1205bc1768329fa02f872ddd7bc2404b54fbc090ef7b353846a2883e2170fb93c09474e6e214de1fa005be045e9f7851d3cd1441f7276fd53941)
(br 175
(k 4 6 0x1266ebae2144dc493bc914ec33741)
(k 8 17 0x1441adf64d341f7d305a7200cb4dc3ee0b4442d4d3f34917477034bccb43c2e9d89214bf597e42b05d47845d9337c30854a0307df4c16908032b16888032d4d491745a1e01e7e65a03ee63460ca7e8212d0339022925f90137a3e22f5f08a75d0ba06295197987dc293840d06340f2bf2c9fa207845d0a4bce4f5d7bc08934fb40f297eb37c300c1cd280f4ca328edc409facdc5c9c2e8b40c2d290f0f90030b969c81d96818a400c4e0f2d2f35ef37536ed134f62e8758d0f91d4758dc3d30ba2e8725b1b86144723b8d0f90fcd1044600f29210c87c86857d6918425a07b166f9341390ef))))
(br 83
(br 211
(k 8 13 0x3ea2158522b0f0a5349c2688624069b47d4426948ac9dfec3d1484336158091f29510f9134122689a430a10c3811219b0a5378b2c7c4249bad02685891f71f46a291f43b4c9134d271927215c4484c91f5141044324a8822242368f829870535a3244d3614dd740329a21089768a223865340ba68221e4e3d60234aa20793e9f38f2212881bc0a9c3c44f407908441f6884409ddf9c82929a26268dc136d435164226824da371f292d)
(br 195
(k 6 9 0x39a54587281134c4034203e5d70a0ff186a069087dec5d90a2848a2144e2530a144d607dc9d36168c1c69e2c3eba03c11770bc08a72f301aeea30b975c2808bb85e0411a7bb2d37)
(k 8 12 0x7c2420908112d0c87c3596909f78439a048644107bcb4843bd1438818c3d6805468c510f43bd0410a37340da1e5d7470a0ef2d390a2822d09a1fa28a09465b1a208bb1b9a0561fb46268163e4395ae84e2eb1464e2e83c62b74cad0b4445d4d491741c9c25d7465a1e0a4fda5e6017c63eba0127853722c16c0aee8419268bba1291c55a28a090b6841034b4846fa1504e43bce357852af851c6e2144bac3f408a8c2d1895850930a3bb8f1ae8223583dbb449a778134ef3f5b7697982253979dd81e24d18d6738a2523d0f712eb2d3733)))
(br 67
(br 195
(k 8 11 0xa25226d1974175c096af7834568f81a311169a0a62c3ebde6f72044dca312ac42d395f309b461bae872b12d5efa1011ad0235abde6e81a5a7026c1ae81260506163e112d7eb04a26979ae824aec0ed40340e0d765e6269296af99d83f90f24801272d4270842c0fd032f35f303c421fd50d05ebd603f62ca70758881614f38fbf58148d72daf1629f5c1d635111745a3ebde6e1475d5a289480758887dfac29d57fb0c34d2f35d0939ec30443e2724a683f1770f2d2509)
(k 8 10 0x1274b1a0b4fed9404a5acb721a064437206a52060066a5243160e577c235a16d06a9a03dfab62368953f3253505207f09686908218b08fc342721de2bcac2b230ff426b7d9284d459584d9f0b3f35d0d601a69ff8d60fe103c6b2103c25494d0b2d3b0e2030f9482ee4d7852e22d516d65a4201a1ee207e48820ee343cb16b0a6ec0d44030bcc3c0dc765e65a5d490033f35d254da7))
(k 6 10 0x172dbb002af986d180052fd5f3170d252da714e2eb03d0f95a8bcd7cca15efbb2d3b0bc28dd9125e1a5d8025e6e0ffb342dbb4504e3e614a68296a975835fec0d0065de9a752d2509))))
(br 167
(br 99
(br 195
(k 8 12 0xa2261b120e43fe3da6a8f59aa4200d7ccde1a2e37800939c8baf6875891ac086b4d61e6ea1895a3e4e2e006725ef176aaf6c28890bea9aa084030b007aa3da1fd170f381b309cba13975bc09ba8852f79dae83e35606cc1f3701456c28faccbdc9c5c364de23fe7d9904c490923fe5de13be84ea23d607fc9c2c5c248685c2143acad9d0d2f72751d63fbc29bbac49293e1c8722ebde03c45fa77016243410e7a8c2fd1739d52f)
(br 203
(k 7 12 0x428b832370e31a24cbdb86b585390681e09a48bb58a22ae99423588a4c48034957844d70c81cc6b887aa80e635c43c18e2226ee4aa25e09f70a0f34905121d51705c14e5878511309f70a9201ff0b3e1ae1607aa2e4a3de0037b1a00cbc01c6c2d39b800c3cac03258502c5600d245113258d3b5d)
(br 211
(br 177
(k 8 13 0x9c59bc0189805d5170eb0f10a40a1904c871c2240dd47744a4805bf5eaa7c5ecc2939a84135df540f5ea8b81eb822034480c81a8eb80194c48890351750229a2f03f3426afa8bc03cd2ef00dd41102c0d444c0167e2fd7aa02901ba9788bf4bbc213d8bf54407fc2accfc67c5c7bc35e35dc65091bc2f4e6e02c4c18ea2271aee31e353e135d616240438f3bd20032ef5f332a682f529ad85173b)
(k 7 13 0xee2635c6e0d7727010484bd4ea46108ad214c9f8da8984292356cc43a880b81419d17d49a0ad2b0b875101e3aa2b6f4160fb7c0a09aefaee12502056fd598d76512532d75f33f1b527170292ef20cc9244902292248f6da811492317890378d09d185513232f))
(k 6 11 0x3340273f1d57b178102b614bde76ba068adb585598767b3baf79bc0fc6d4343bc9c5c3e408a483344e641788a4c49181c4878dcd6b39a3c3))))
(br 115
(k 8 13 0x8e24055d09d0f35d0b9382f16f0a1113eb7a1e4d3e0164baa05b781de2b27c15b4feec400ef403d509147270e43d8844de80581deeaa7c2408784240ef932267e1c947bc6aa983e2b6f8100b9581aa8a42ad18aa1607d112555050bb4e948195ae84585908220b360f8a40300c145622d60133214852d60889b7962950444c3bcbc4414a81f38706fbf43ad4bccbc4a6d6ee00cbc4719d29c480ef9d172745)
(br 83
(br 211
(k 7 12 0x4d1f2495856368f78dc2b155170c2a8482d4dd4110276aea15a6e234e027164217360f78dceaa705814c39f4dcad7475092dfa5f5176c48494d07eb45c0fab41e3124083cb50fd68b8750049d3117ad29425bd4f4009cc0fc8bd29e85d95156247d568bf3e9826aaca8377b17a3254fa7903c444e988734e0ef1729114058f7a743e61de5294a2985059b8093d158a10979311327)
(k 8 14 0x132ea155d4372b4589029391b958b129751dd9a66a280c78c3cc24da3de0a78421a73929ca57ed215d4de8dac1bd186e56ba0ea4ab7f9c94e8d03c756b8537a306ed65ed15ed61df620d6be235c691b125d629c3d67a1c94812261de8a0e5fe46b02dd4b11315a266b452f104d0208a36c4179b5a28019300604dddc2ed07e68a52088986f1a02cdc568885e6528a1fb13c64e06813f18687985d68a508296ba3004fa009ff8fa1fa4e214342cdc8122ce438c5844de9d4c03e6eba0a4dc1622ce46f4ed7460a54e1b85b5ba8088a5ac1149372b33))
(br 195
(br 67
(k 7 10 0x5df8348b0d60627e104e522ed7d40c2cb504aebc21389227b50535a4a17127607c9413879868160a24a1a1ce3de4a39c7cdefc9ddc211242c0346e1fb6a35988ea28806ea4a3e4f1212568721c8defccc5d0bf740e47e4d50d311dba86bd703bad6b312717a7)
(k 8 12 0x53d0a1c70505dd80b0680185dadd97bc5c0b0683db5bb893b0bc37bb002de8f782f0503cc9c178297e86d184e1782bbea83e0fd03d272f04e1a4a160466409889782c48483eb8b0177631c160a272517868529c978721e98e238582868bdf80b0c711053d0dd5a701e82888b8639e82c1427179881789cc4154f71c272385828bdf83d058284e63aa1a40816a30b981172f780b0dbf0fdbb0bc52ed81a030b17a73714e2f1034f7609fa4945db7c8bdc4a748bb11b1a75ef17016dfe25893b9d))
(br 203
(k 8 11 0x1bb6855890a43b036b750dc038b1ac5224a6dc9580d370e2c12ed1247121135789215c689a4a0676161168d372f02681959d81f991a568c492b375d1620606e16929a291c56a8b216ba700656050f781ef068287797e810570ada05869b81de0bcdfe1debd62261405ae87792804694065716136142f713c85e17afb47acde60f928185c69d82322cdc1a5e13406564a806566eba00cec1a00e54248195c2832212f16ba79d)
(br 173
(k 7 10 0x8201975d40b9dc08173a9dd68131d6343e560b93a690e18eaa5f51eb294aba7ce088164e068c71711553d018119521d4404654fcd1401f1bb8110f10ecc5749f0c45de3fe1b8ef9c8741231305)
(k 8 11 0x148069a6b98e92aaba0063f2ee4e05e07ae05b4406eaa221c145d1b754bf401b689a04fce510b8d3b07c5615af780a5fe951aa164f0eee0a3c62897bb811608289ec40510e0a3de21eb4494d017ce0a76ba1de260435b4e01db5a42162a8130eb31d54441405aab543be907618d6c287e4d50b7703c2acf8552b3547c2c3c4076b847c2b31adb12700bbf3fb36cdc08f480bad2b59614e9014fdc113fb31c113fb0f30ef3b5d17)))))))
(br 175
(br 99
(k 7 11 0xa915f539a11aaa2abc81abc3c37092a4a9cd07283d546878268c3a9d85187c8ce34dc08828350ef055033fb1f48b8f735d509255d00a090131254b34a9018481754d4946e00e2d8ecd31c14d67282124131388a0872294bea53172755ad)
(k 8 12 0x1b8ad3b0ecdcad07797e104843bcfcc56a7d9d81dc5c6afcdcd5d44756d38ad3a87cc0d0f8f79d824bffaa51b4e0ba4ef8b8d3b069b85808b58220a820eb421e28416a41e95414451c11ad13e0a29c0b8705410175211022aa1e1439352208882a38920ba8a275511ad259d0033b83048d509a301e0228dc593421ae163fe09b5f36a428d1554451c1468a1e9388aad686e0f4ed760f285520f72444a2aa8882a38224ec4556b6743b1dd124a11d5b4e28c2423ab69c5c23ab69ccefc4789378553))
(k 8 13 0x429b87b9ac1043bd149c1b8b89aea2709a6e56ba1049c2328d3421ad208b80170e9a265fa00f138985c3bb8018295a9eeaa0bf4492b1300b37a7a34d175d0824e15a1f61fa04c85045c133e924550562642d1a68bb2575bc9408d4621b7170ac23108badc3dcd600cac2b2ff00e542b0ef0ac1de13634824ade06d352b4de9e8c0774a1eaa29c0d34ae1574cc519382ea926a3ab54c378b84e8a02c120779961c02898950f3273fb2503e5462a85c87018992d88df12b54711fdb7978871210d61752ee17455db3))))))
(br 115
(br 167
(br 98
(br 111
(k 7 11 0x1ac48483f03fe5c5c2c0b15a3c4e8539d1f25cfc2c0d445102c0c7d18f320ef1eb01de7ea23e8df1e4f42aa0124e1385c58120b1f00ef0b9717afb267e424b8de2387154bb3785be8ba508660952e671216eae21732e162e674240ca404f1c140ef0288a5703bd54ac6c09e5b587e22976fdb7e2ab791e1de25c3f4fa8f172711)
(br 71
(br 99
(k 6 12 0x9f18f0200e042c0b555ef0ab1f203ac2c5500c2c5cbbc1b02e3e40b930061610ba86c942105a3e45dcc0d97887b4297710ccea82e634ff1f4c7108676c3bc3e8a8171f2920c0f30b0389)
(k 8 12 0x903750032ef254c8988f6f4b8b8de2e878423186c95cc0f06cc72b321bdcc6f0f04f42aa2ef62a89fe1fa285640b031f43bd3bc210aa3b89a26661c0889877af783e2111444211151332524d97555be47508b8773250b91e970b27fa7b0931db664fac8c0b1080c4cb779b61904e2eaaf645970161f43ce4d3bc7d81114cc551549c0bbe85bdb7a985223c540b630172e2fb60173f2e27e6425646f09f3c4fde83ad1456b1c1554440bcf9b4b909039d))
(br 61
(k 7 11 0x25c0843fc3d674216f03d40f59d1f49f1585445bcfbc970738d4987b43d6741086cf6252ef12ef7320557b977ef03d4ffdccfcfac3987a87e7ea0482e00c3f5165c030f50ff08aa6085be767c1cefdc43990ed8732109d9e3e31e64557305110240defa4289f45ca1378033ea987ada8f64ff022a67b6f0fd047263e82e5de05d3fc1eae6b97b3fbb)
(br 181
(k 8 12 0x13a1502ca4bd110d5252ef04e64841114864bd212ff00b291f01fa7e0b217301feac583d4facbfbb43818160a884238e0a00bb60171c44937d0ef006167d026171f31fafc8fa3e203bc8e4eec97142de4a6a83b40bbd9b6fc37df97798efd7323781da7ee67d67f607a8c71ed3eb3543bc055a105c79331cfd60ef1f5cf561c971438e14d78cc81eae60efbb6ef07cfa0f98233a3f20fd0222ff21508223e2a00c3f246018f8581f57e6ec0b9d032b3ef)
(k 8 12 0x5e83f0efd503bcdb3a9f07d03f47b41de0b27a104485bc089082a0b1f07e50e7d0a82e8407c3d76c07a8f68274971c3d64d3e2207ac38293e046743bc9f1588f4fce8a8fa16de7f76202a2603bc5456ba9b232ed4c210091f772843bc9c7cc25dbe41de2257c6ec8c065bdec2702cf8b2116d1b6ec110ef9d01f6b211f33fb04f9fe82e3fe4113230065600cac3c2b990a5d57403c2e1311059b045ac018f980288ed80ed1ff3a81ce8061153273ef45)))))
(br 116
(br 92
(k 8 14 0x175d3191c5805cbbdecd44a7e0ac5c1f8b97782f0a26a8c1b550211f78ddfe5bcc2a8aa2ebea3d6b9af5012a486d34fc4ccef412a98af35938af7b1b06c64fc270255d0f2746cffe9da138bed3ebf201b177b3f25cdf84ad44a1528666cc4aa89206cad7ac8904cbbc9449b94d2e42689270a328d3b46cfc0dafc95a8e085886e754427705249cb90ffdc32e06b0ff858d27fa2424dc755781cf75ecba361ce1c893525511121749273f1f)
(br 97
(k 7 11 0x1b43e088db891f133aa0fc687e88b2f103e8aee0fc49a9386d8b5e97a4a3ba2489274bad562f1d91dc5eec97de24961460c5832b222636f664bd4ea8c9372562e81924eca147b17888b357799d506c3d4634ff08cee06d47642509614494183893f)
(k 8 12 0x5625e0cfc1643fba245eda24fc7c8b2249c892b037127eda20481353f01fc6ed87c47b43d4368fe8cea0f993cb89725e0cfc3e2249c39a29587ee7eda523f20147bca6449182327f9a9f857225b49c4589fef66a253f290b2da3f2f5ffc3f03b5ec6db113a2389450fc36cea2d7a972594ed5f9112df22646adb3a2c52e87051ef0253f76c83b4d4ff842cb69895cf84936cd6427e125340569fa7ff124f820d64e22036e63994c39593e2927f9fa881ea4f8553eb358b6d7d)))
(br 104
(k 6 10 0x110232e0778d828d6af2104532270d6662729534aa32da0e6fef5e0895e7e361c5d405afcd48725588b90e1fa083bc6c142f33186f4a9471f62d6106e6f60126a3de3fb51b1951)
(k 8 13 0x2e0574a9a3e1545cb16b3187e0f8fdec6d4451004a2f0a7e330bbd01b3f0b51210270b4d0a216420a016420a0b3b61cd74db1bd1291b6e607a84a2f0a03d61ca42cfc7c3b461044140fc5cbbd0a420441430cb9b805cb9b8594d18c44143ef404562251703c089ff83ef46c14a106c8f63a51918c220942e3c42859cd3e7e4221ebc1b2902e5c97bd24d1e3f66ea20ad840a2e5349955a1c157))))
(br 159
(k 7 13 0x9702ab80a09032b056ee08a3f2561ea0144c54ad2121c21f1c156f8f5d00d06a4108b2030fb118581605d0aa40ef2c9bc563d5a0195878410f51422a2b1421de64bb938a52e87791e019587a84103973ef452e409c96fc13928f687a82af4bd84103459781084dc3fcf4211f4822b151423f22b311f40db42b0768ba2edb91ec927108716f43816ba41a93d024270b031f)
(br 179
(br 95
(k 6 9 0x146a21f2908cbe8202ecbc2225c42d1411f082c7e1183ea7b17b10895f1c311a29f780f6ff343d0ef449180b208c82114cc8324e7aca1727ee89934f8cd5dd53f35)
(br 103
(k 6 9 0xdb05de95c20d483214d481ace858fda881241086b6f4c402e84121bc9c35a98f2909937792a2899451440599253fb01f320482ea4d574276840b051b14226139484489a935413d)
(k 8 11 0x1f04859fd8030f57080f92ad5bc25090b81264172075cc8f9e8a948054ffad0dbc21523e7a2a820540acce1e681ea2e00c2c148f8aa7fb2a284d3f3e89971b2b35121200b9f1f3f369480d97c8927f8f9f89f3f6d234101204a988f6f04cea89b48a208367e13fd0420cbde9133ebe224a419416d2331053092947912ba09fe7e2f61be6512a6265bc17c957624414ff9d45052114104ff3f72267ca401a7fa0cb84210858a9411509099cd6526754414ff2a49529893f233d35)))
(k 7 12 0x10b783d3787e8559f99a6c8c1f4feac7d6ec1be05ac1de1e61aed6c40435eb77b171f456be07d5fad2131042520233246827a0121e712066a014c45514852427a15aec4135030299e94ba820eb93e221e948195b581ed6828da43368a2881f8904935416b0307e44ba948452908a08892908f456b112b3d37))))
(br 111
(br 163
(br 98
(br 99
(k 7 10 0x125021629c98dd569791244c987e919271e6d82e14a9e78177a9c085821ad224a42f19d125ee44999fb91835a9c0852cfdb0585b8bfa4350312826a16e7b8117192521ee4099505bc2499811496781149232f0bc8913155240f24b5a98a202336461366a5e25153130842b97790445245c094bb4932987bbb3c1101e1d6575117672d)
(br 162
(k 6 14 0x10f5ba1833819681e02287d84bac499ebacbdc1687a646b01f3136a2333a287e912b74723c5ade521262407e488a0f290b13365136b1101208ac63c3dc0f6751)
(br 106
(k 6 10 0x552850c058682682ad2190812554b71c0f01fa250f733a8a6eb455430590f113248559b0f4711)
(k 8 13 0x8903290031ff11a2a1848a24494a0817a240554cf58a88a4b40b445bc16b7afc82d6f530cf112d932b411292bc8c09b2dbc2945412c47fa088a72c3bb5a285251cf2d356705b02971c4245703f64eec93350b4512f70cd7ac430fd164866a1c4a41791a3d0dd41aac8033b810778249674248861fa8f331244309209a826492d08c824d96a28290d24c3ac23016700c198181eb2712906a1a9347a1ba859351cce20b5363f6df592f64c0fdac9a8691e03564b4ec96340a47d04248687cb4830a63429818f6f0b))))
(br 116
(br 183
(k 6 10 0x179aafc85ea605e6abf217a9bfd86a455ed118355141057948f96256a21f2125d44d011241d9ad885c3c0902c340b352bcaf46afab0c92763e0eec5860682b352573512d)
(k 8 14 0xa21ee1f4129e63e81143c4d53ee7d65309832f19efa4105eda86d6118a205a1e4524bb978680316288a47c19c48aa512f250b1ac0f7448bcd435a18a4cc6b0a6123ea9c132e3e9d97968d6008bcd435a199e5833890a65a16614126a5e4a7e0cc291f8900f732496905ac1da9c433310ccf2335850866a1222a08551eb1575ca25a5eea00405e1a887b8214cd25b402268a47e241051445732241145496d0f8090f7516b2b))
(br 110
(k 7 11 0x1265c2dd0d26bc16cb80f724a1d7878471eb57867119710c168787faedd210897d91e4502e42112d652f0521ee07b8a45a05c7ee8068887b958112106388bb85cb43d9d4443044b4ce05b8e08a3cb828ce1798112d33492b6d)
(k 8 12 0x2c82b712c8565fbce164065c0b66cca421f05a2e7151130af2404cb42484cb42c942d1f80217ba47ab40b9796baaa80b00908c3ba092425ace0b7330f612baf06388b3878ce19e9d3b433c2f0b696e03d9e07d896b38086105c485ace3e525795e1e0228b361582316a499c48c243676d02a8f5cdba82c444b43d9c0422ba8ea023a875b7492dc67d70f61047a485c98926a86114d4ce09924049a87555970f05112f47))))
(br 175
(br 99
(br 101
(k 8 12 0x2a8aa8608866375a2c952554315e6665ad850045900d481f2ea093038724c2a81c299c68872fd19b2928e217616a392ceba00b938715f0a9d4999c685987128277dd85976835933658f04a0853cc01830175a1f6ac8af4ef1fbc1c28210b6587f601a77badd99b28b2bb8900081c18789ac1087c035a058789dad07c7f8a7575b79a7401ba87a798492108c19980082e5d5e1281eb827431084524270ce3bc0ff43c84bbc255113778d2d)
(k 8 12 0x425a4b994cea94103633930a7ad870161e26b56c9a7e9262f443c3930684143196b69e1ebc56dea84172eae0b30e2254c5d610eb27ee336535390b51a168778680f94102ac199c683bcb40360d3b1a7ee064225a0b3e83eaa88d6805fae5c0842c02ba05804b410b880ef2d2a88d681155124bb112d43933d016af5bb8fb0f1a09d832d3e81ed83018d9711a1607891a1e02226a4aa8726002672612706fb0f4e194b45286882ce1fbb0d947b465350903))
(br 75
(br 211
(k 8 14 0x49690419d39920b2874cd40b308279c1685805b268f8d0b776105a892fb32848175a26760829273a25c50c3b02c0ef24d6357eee0ef24e266c239c14451c211130e860250c71ad272b441ed98ead2c86c69b68356877952121602c7ec0b499926a63c3c6828b1c3634cc169522ef418d29426246388817b6bf024343bc14f453b288c0d2d00b892d0905506ca995dc590ee34cc5484c4a197ee1538550fb0b4703)
(k 8 12 0x2ecf4060127a0a0268cd420ba89d468a00c9cb6340b0451c479a83e41dd396ee8550f91245397e83ba70f9d32d7523c1d8f8d4b49c5c08a38510f1358864705dd01f2d2f30448612ea1ad0c9e242a8591c0450c3f51e2ca38433b1651e9c8f18442512d0598f43144b4f40f9681843e7470bdd31c38aaaa40d430b0325a4303011bfa10e21eaf0644c151e8c2a968171e5685b8586a19e8461e844468606023b76112e0a239228c6c116e803d708b88782d1eb4555477533))
(br 67
(br 203
(k 8 11 0x2e9efc0ef93184da0610ffa1a722db6fc0b0ef3523c1a672ec1a1608f477f4eae37c33a1c9dd86a10d1b26161a0ba9515c1646ca509768f161fbfa7030710fe103f1b26034fbc3ed4f3003af72d830051c5a9683f97eb0fe53bc8d941181e5b1a41c580196c68f83ff2d0ee07da9fd83dc8d942f742389b9ca10301f8d08d944c1f328862d8d030b04c8f3031c4b52d04c8d969c418778078a7d9a646aac908cb634d5d443023924613b4bac495ed1fe83ec93f35d673b)
(k 7 10 0x142ae53818a75729c0efc7614e077e1ac9c04c689c030b893b2d034031380fb3818584800cb49c168933c69d8f68a328efcce12508340ff0b6fccf4e22efcce5fc48481811a7796808d3ec27b52d898d3b35))
(k 8 13 0x11470fd023125b26056dddfd19e81663414f5045da3536028592758fe63576177e7a5a1a0051c548451c14470057602e2e34b4755f8eb12046359d04f65c0b25c2e8902efee6a27113766e9dc23898d0b2d3b086470867aae0a08e062651648599e7f92282d252a68c2c110501a862d5693856ed80cae4e2b69486472b82801cbbfc8a25a177eee0867a08a3828718b3045a1a17123243e4497f91be825d6710d3415eb0d6709))))
(br 167
(br 99
(br 211
(br 98
(k 7 13 0xd47581644c98bd0162f3abde0062e773f70581659836535041938b8360587883ccd7c421c18018f949869fab7802eca7eeb26a00f731103c060c0063e4fd435be3ae041ce74ec0b01ee2df023790e1cc7b50ecedde07c59cff4338dbd8ce1b330d0010f1750043e330f01173ad028dc9c683f73501ee2db3e81b010d930ef)
(k 7 12 0xb510860b810aa196f3144ffd642745c9eb53f40bb28015505d76a14d43387836ca1d42c7c2171c3ad4e0252760129fa295160ab90a007c6c2b3d3c380b02cce3dc4af788b4182e3ad9604d400b280b654493b5db020580634834489d016ba1e671a04c3f71707e61e66ba1b07c413e16765853b03))
(br 103
(k 5 8 0x97336080fff1c465ef47d03db6110d65da0e652de6eafb260b8834ef330d3d)
(br 79
(k 7 11 0x3eaa2ce03d9cf4de4481f103274f45c170f4dde7fa3b85ded9cecc11e849af79e9a82e05de9de01827516fb5ef177b04913af78b87f9d8f6dea605b057a1c5464c063781b111f46b112f35c8217d39933d00b1798d9ff8373a1a80c3c9d32c6c030fc100c163e02dcc9db93d3b33)
(k 7 12 0x11217076a6170ff073033b036760e67606fd7125e97a0d5387b40caf004ee00c1819dc69983b0319d7bc0fe40d0e3b6715e164ffd3a067666cabda1958257deab8a68900f1ed04835bbca743b2b381e41d38343da3533030031b3300605bf599c480d53338638fa7b81e02671a106375ee14e7da420b00167038333653b6ed85))))
(br 83
(br 211
(br 98
(k 7 12 0x2e040b8d04e8d408d81610e04998de70c8868292068763f61382e045d3c405c9d0c1c8b87d01755502783528fd97e72b2294864e0090d4a560a4bbc068bd285c0878828baae856360d8a22981670a2ea144446c02c3cc19cbf72d3bc763f6391541dc7ec3ce7ccb59b07f2e045c9eb405819c687ed64ad740ba778520088c0b383e10d1ebf2010f1270f)
(k 7 11 0x10b7ea7e71969fa308c886078c8193ed002567feabce339542ced94a60aaa7e9360fe727d315a9fae731d544c0458ece1e164fe42b611f0a72ed2ff0471c176f395808617ff0f681ed1fb277c2a9db4a4ec0b2f4da7fe36cd8da608bcd969fba6368ba158bcc6d468c2b022ce1b651c41b116d295707d61057ce1343c102c11a10a4ec041a8a4ed428b6d47))
(br 203
(k 7 10 0x4404fa19d0c11010ef1f422da088acca15e0886e1294ac0d0bbd0b28b67044b256daae155d421843e13efcb1cfc2350f03f8e013051cffd9c24a3892970c8491b551eb06c8e2621d7959d8551724807788878221ac4604ffd9c8128efcb27d0031a1a162885dac87a18a435a4836670f112b3d)
(k 8 12 0xfb615c619c4507d9e34bac1f8571853c697581b3bd8a8e14512bc647bc61e30e0f66b28df8a25256fa08e7fecb2768872ada33a3c871e958872a1e4a87a5782108fa48578146a143b0ef05eaae3d07e9384e0128d380a46d5d4402009e95888bb3d1766706b020f803c71abb273d6ed0cf02a70a36b2f128d9e34510f83d0f979c7b805cf4d43e4e07cbcca30eb2eb3975ddbd81151027cb064d74c260f949d9c66701e0bdd841c0e5f19a938e30d0b3d1fb53)))
(br 75
(br 203
(k 7 10 0x18e7510c438506844ac713043412e0898a22baf0b02b5d1646f04a16d4714fb629db50c6d4702bb9bd17257820a4a3723e16064481ded60450d1e08a38250efc7050521a01fa3e2862959018c72c51c6c44ac0a5640957dd440dcc5da8dc88fdb0ef0b3d)
(k 8 14 0x2140c9c27ba649e343b14e1febe607ef8c138181fa7b777e2e23809e35d9e827bb7b8902a9e80e8c0bb127065741048c4c870282d7403c574ab2a4eee01b09b2a89d8144146c44f43bc15414550b3d0a21f08b2c6089918758d165d888dd4118aec4a2aa3610cf40581762cb1f7507b2b0b552702b017828f4f7e8718e1fe0589c0b511eb29dae8b9260481b093f7409fa8951b0174d3b8106c25ec1dc281fa5eb096d8925))
(br 67
(br 203
(k 8 12 0x53d083bc356d05295df9b6ec32dc80b1eda50d2340b02f5c9faca35284ca8b0a55f72f42c3cdc2577f4e062f64c0b006178205de868b96549d3ab83608c6d940fb5962231b03e7fe0f250b007625528806d6018bcd9712ea02f040205c2601806be2afa75d15e1f681d38db284907ae80f511b8d065ce1a8fa80b3ff06c8c0e24ac358186aaf2bcfbf2c02f31b033ef4d230a2ea499261e2591b34436496b04c4907adb43e069a7fe07c2c058779a8130be7001e10f8c6800f0ac9634e0b7eb030f673b)
(k 7 11 0x581257051e1458f94a0b458fd9dafc9c01a9efc5c07dd4469a8163e4e7606a1257273f58900635091c2fd633cbce34ec0903e120d024091ed1ab7681982ae7ea03e520a5dc4a2f38d3b1fb67))
(k 7 11 0x19cec0049c3fcce022ee1e28b599cb86b0049c7ec209bb4fd40b1fb6703cd6661b1a0cf171a09060da88e5fb131a04811c14f62634fd414b1d64ebf17017e879ec6b38fd86929120794413e7ad7045c23b98e411e847a2edda7ea138177e088ead627170ff09d7e1d4f4756b0f4bdebf27171447a059db38fd81e3900505979b98e634059edf83d758900d2f3736733bb)))))
(br 83
(k 8 14 0x3e23cf4021f6ed0827a3f60864e0f3d192560209cce763d1f00fd0f3d1927a0215b0a76083c6427a3e3f60021fe30fd015df9e877c7bd8923247ac1f16008fb6e1810c6827438123c3cf4082e3278132634f4043d1f0f50a0fa0a3cff409d0c4202d745d0fd0f3d00d0fd209e80856c29d8ad213d1f1fb0678d3d47bd871951c59db4948f0008b95c78575b8ae922f475e4787c4787c2e8ca14a87d9c26be8b761c92b5d33)
(k 7 11 0x229757e06cc95d3d0ef02195ae9e87c5c0ff02f774601b583d8b1644d032b5d006561477e2e15876021ee67af06d4f712c685502d34aefc6d570ee5d6079f983bced7614cc4111f762085d1abf0d1fb027bb04ee31aee170ff19819868121f613ca9e87e7409c0c76021f8553)))))
(br 103
(br 163
(br 136
(k 7 10 0xad35afbd02c1e6484ab404ad0718f0b5115f5a0276025055a058255a026203cb418d3d65acaa22b5cc85436d07bc578f787ab421f38bb55e8b090157067bb2904eb40b02ca4351bc350c241f9a9f43f0d02a1a12ad1440d0fcbdc7da06d08982a080f09a481a11512d3d)
(br 121
(k 6 10 0x8e218670d2496837868ac79e8a547294c443208aa5a7a02b1e7a52a387c1862677087a2898958627ed61881ac5b6a3a6855313682dc72bde816e381b1e2a433d05)
(k 8 13 0x47418883595889e81147178aa0882c974357bd05573112195db4154350c5515154d60498f1e1e227a03cf43d4317c069e9b66c5f2f5511c39cb95db407abde8866b1ff80ff1335b98672d02b12cee3c7879e88a28287a2a88e1e1edd86212ea1e8a83f013582dbd090550109570a28212a463f2d0f02256d6044525b760c454118aaf89bc310aa2abf26a127a1a0f6ec01056148521e5515013f9093b00759e899545431ef55c553d110599)))
(br 167
(br 179
(br 101
(k 7 11 0x4e2213906091b04e261fe176514a322e93811671fb04f4a0663c2c27130173a058799b2a883f602e6b4ef6725d4eca3da0cc0a8681adf2264607b381085c58090f30d658d07ee3da06c684a1728846250f65178221fe045ac0cee89544ce74f451146b4120cd346d3205c351e07fc3ce643952701)
(k 8 13 0x178570f45ec43c034f72c0dab411e4e1ebf2adcb3d6f0023de310d4f413c58621e8789f8d85d083149e883d151a37a471e88ed8861601e233f0223dadde36338fc3425d0db46887de8f7ab8281fdeed83fbd008586601311aca20697e406d7d6824055c7d04e6af202d443e406b7b8fb41119cfe4c3f0b274339ac5835333f1269de1adf9601f261aae7a420780f3d03c3f6bbd211ae5733295b5340bee816479f8ce81bdd07fae2ed0b092948f0b0f5119))
(br 99
(k 8 11 0x844a6a058d82e110732eaa1c4e432a20c836120dce81b971a9783219cbcc6ccef40262014191ef250446c0bc672f7a4b82f32021aae33897673901e46171b12ece01f9e1e607918de1810c77a482f4923079824d7e72c844ef190d005db3c836742eaa8a443963619c3c21492f98671b1574c929fa149572ce4cc0d02179350296f1db39264357e41b0c80d2f50353bce60c0349c8449869cd68c7111ab8fb618f127ee930d05253d)
(br 203
(br 75
(k 7 10 0x35d4513295f06155e4227a1570415089ea49d82f551ac4423b44461a1e87a8e223610c227a2187a228e920a5e86d8586b430d4ed11844f4841c5460c0e3062ea21ade9891c0571c710b553d19)
(k 7 12 0x1da7780dba82c1d8fd8a879872e20bfc64737ebe21c8cbbd310e55c0156a0cec0cb58220bcc5ec46cbc4490e6fc4aba8762a1e61cb8e18f782b5d085ac7cc1d83b118f74ef03b770761e36f21d88975826929d91672e2238572111c653bc761ace33906621459c2e28888d6f202ed2b0bc1493b0c431350629a143828e86ce0ae9a362a7202c57655100af48407aa9342b511985))
(br 211
(br 75
(k 8 13 0x1143cc10642977064bf43d74362a8aa11555bd4f455d32f01fe0051fb0f15d0f3d00a7ada0150c1b4dc10eaba1d8f249e7772f13013055695a1fe028b10f1270655a23c7ec15743cf4ad10c142e9387ed37045c016fcf4498293212044147ec3d6d2f50ec4d2ef1379f047904c4622089dc469213b897c48099a6360a19312940d1738842227a0ad17270ff1c4bc2906c4c113d653b51)
(k 7 11 0xb86c0f78de180d5eb0f4bde06af59db38ba1747bf0c0f1f303d0d210c81a72ce2847bdaa9319c341efa7479fe9fa843df9c91676046847220f84ec4ae083627512f11ef0261e3e60ec3c439ad32c529a508e4006342983e13b002761a1ece3f619ce42b196d))
(k 6 10 0x3da11c82b0f4543d4a00a19d813d0f1801213047b428a6aa9c0f03d16bd46c8f23c54bd2b393f51aa0a3629aada7a105e95dfaf887bce46b385146bb13b1fb0ad3da10f43f28b396d)))))
(br 179
(k 8 14 0x1744125574cc57012ae049db281dc7906a60cbcad01419358d002c85526b1a4aceae86f211d81a0a86120261ede0150f6f5da9005a10ad48d64e871e0980a865b92a4e420465ea3622816450eb0844fb66a5384610c68286d4a09e8350915d048eda648953684a2c410d04e7b1ede3260c6a13d088b3d1890858ad01ace1242ae035931e4a823a9c90909c154d19c24afad853b01)
(k 7 12 0x5e1783e42b878506c5e123680c8982eaa5ee0f901f2a0783cc5d14f574091042b5d0acfec411b1d91e1e7a20a3c3f67b010828a209746db45d0f61fb5d03f6ba1e7a4787ec1c47e41b928f7b0108f0a0fc84b692b785e4116e7a0fb02c9525051921f9231515ae815e4876e24102a7b1ebade19ebc339082695de8c8ed74830ecfccad252f8533))))
(br 99
(br 167
(br 101
(br 92
(br 79
(k 8 11 0x66aa4d288d6ab7b05f0a4dbc87a3215e530a14bc8f90a0baea5fc241a983d6779030f00c0f8f47d53c43d0197a81fe17abda984d1707a4d2f5770a63fe7d0ff4ff09a5ea5d1547a2a8fa8aa060ff899f981301e080f15109e9f899a48e1385ec5c1733d9c793ebbd581733dbee7c27797bc1ea2e1fe33a242ef6a64e68a14ba338bc426042df666ba9da1cc5c512f5590601ce99f0842a48aa4d2333931b)
(br 67
(br 63
(k 8 13 0x935ae624cf836499d134099b60697af30f1266c5207a8fee3f33a4581e81056b451837322d1d73e1277451251245675ffd3b428ed87dae64e93b0220674db738310fb6b2fd603d5cc5eb9d2760410ce85eb0f573837ff0f303ccf275deac73006673f02590aa5a87ac4a5da19d703c560de4018c89a9204d9c26a7e80ccc6c190f793cc29ad051db213ed1f05eb1fd1f68fe60c149fcd6842018dafe1)
(br 71
(k 6 10 0x2501fe9f170833f717339280f533c87da7ee3c8f799af989d645999ff41ef83096bdc07a9948132511e64a4e17a4cd83fa45a779ff87a8288f878a6176907364d2518c3cc841f494ff)
(k 8 12 0x3de4fabbcfde244f9ffd8e3de1ea18e4aa24e9782551224be0c04cbddd12932743d47ccf0a6240a4953ad9e7e341b158810f50369ef1aa203e34bc5598e1e421c302663670938095a2758420f03fc67571a054beb67429c708421086ac14b7887c6a0414b77806b7847c0302fbacf270789a4919c2e4e27fa3ac3e7f4033393fc559392624fce7c29b582157b879e43f79d330fe45c1713ae7c79333853ebe605e61e9d71ace0bb0c923f90a2063312078af21494ff831fd)))
(br 43
(k 8 13 0xfbc801c7997829e113fe75e60cab2bc31d78f906061e27012bce179385f4275cf9073a064ea4c35cc24c519f832ef03cb20a75e0de40844cbec0bb494bed444e81e085587ab798629d73ee70e24c3ed790651e6010532613fc8c672ef3c2b202af32e13fde67410977852f209e5c07860c2ed0cc337f90cc64e107992851191447fc252ed3f1084ab3ee0613956cd3ff6309c3652439560ceae3c5bcc870a64cfe4335e11e2de670928183f91297944842f15137365)
(k 7 11 0x27c974fc48021eb5607a7f80bbefec9d2fb277af784e8baf7c7592831879908213d0fa4a7f9a84ea7793a5f61986c9d1e5c21b2eb7d8bc75928421344d099fe9545d253fc4ef4b8029a1eb852e920f62f3e9d2fbab65))))
(br 132
(br 136
(k 6 10 0xa75d8ce318bc282e538031319c68ae030f52fb0dd6b032bd5d94bc01d780867af10265748b81ece4e18f1c2f1c8fc8dd2fb7d6b3d)
(k 8 14 0x1645218c44bb79092ea63593d01ece0bb181b5d46d9c2cb28b93f124a1d46c1757bafa863490ff07fe0a59dd3303067030f224053385ea62e4e1640c052c9ea494e8d1b6145e363a82e19c5c0c3c8901eaa62e4e01ea252fb3297912dac1055427a9217b4433c2d0aac6e7bc7b4708e7163fa0b801ab178ff8ab1ff3f727142429fe9778c1ab178ff817b9c68ab1ffe91b615ffc284bbd3b455b69567a2f1ff3f749770bc2f8d01fd770f51705eab891d2022e4e0ba243e9bcc0f053e469762e2cba43fbbb893d4902e5e234f402460f6ec3d8d7b1b0d))
(br 116
(br 112
(k 7 12 0x6b9a9cf405533aeb4f303af469f843c93874bb86a9e36ac075f0a9c10d3878a71ed10d5c08079e954079e9e49c0793d7cb82f39d795e7d1f4f5969e0c5c8697d4aa9a1a9dc3cba98cee3da3a5d54e1a01ea27a798359)
(k 7 13 0x19ae973127ee3d60d01ea3b20bbe0c5db7e87b43953c1b686581167a4e95594c7d7767a0782e2c9bbcff4170ff83165940ff1651abea197870c7c0b2dfa3f97eb2f9b38ee9fe277c4b6c29321087f9b40bb5a8813d59ff9347c1562d422e30e2cfe47a1f3e521361576288a2fffb21ce354e1a199445dd39e908273ff1cc6b2927fa890a2329cffc214ff2f07f7a7653d837d))
(br 164
(k 7 10 0x144288dbe8fa1446ca5642cc78429fc8694e5926c1be8a809cf53f53f5a3bc7824b789e9063d1903203ad64f47add71e841e74c6a9783029738351156270c8663706da62071972fd30bcbb320abd779891e55655bb87a05981353d251eb17271ec465d0408f59a8beb82925511b01)
(br 76
(k 8 13 0x1820b93756021ac6417275100b83da5e3573de0bbb93a64a41380818cc45dad7ae5e2b45d4484ad08512bb8baac041904e7a021ac9c05dbccbcc7fe3662a20d12531a88d851175593a64a499264c44aa8a64a40bd68c6d64e221895c5751008111f91325de03d64c6a652fb7d3d21dd00d3d270644e2a110c73214c5c12a8bb938022ac0594da36521e108435aaf2b4ee6386884f428cf9b4c40443c0fc9087f9e80fd96d01e4e1b512913)
(k 8 13 0x231c84fb55eae0025da227a2bcdfa0ad65c39602db18e02ae20e841f95926404f4a43d1883b879e9440ff4f8f94898608bd682f568c757961f72cffc31d5cd808571507c1a0ac198a68591f06d321641755bec191a1a4e02521ac6c9235cc8b24e2218c5c318b808329a14e01633d1127c9f2be1684b22e86c276707aaf1eb6cb1809493635dac93960a63fe29b18b9387a011aca59c29b58d6ce18c5c9ebd41e8a59c67272f709c7a2a421e01b42592903e6222034c48f3d150138b926bcbcaf10bb65cc5b1ca47cc73d21133f9))))))
(br 116
(br 71
(br 163
(k 6 9 0x3c5e491c20f30f13524ff407b47da6ce2fcf19c07b381fec6e636a4e88b26bcc82e1eaa0755355d305e7ee1786cc8aa05dec4a770cd3a1a83114989)
(br 211
(br 173
(k 7 12 0x48124f8129f5ef02eba670491b3fd17e91ea8f5885d5773f713aaed07989daed231e616040f3090b1549d052c81f144bc3ac2f9d090d036aa0f4a40d095112a3629ba89f530f42c5c9c4e9e42f09274983)
(k 8 12 0x1fa3d211660c24a0c3321093ae3dace5f6144ba03d459cc69d6305640ae60bb4ccd3176b3a48094919fa42f7ac83d6176f443d345241fe8b87acb1d633848921253f433a09768f63ac512fd522c33bca7e883e1458cef25da41edc28580bb3e9d603cbf46692ce9a03e25e123381e2ba1ea232004ea513e8b8d5070858bc0c75bd88c6c7d165941ea0905df07aa02c0b65810b3060c85eac7580f54f8b81ea07ab7c99c2ae85a8487a8f241bfa8e41387d52f55))
(k 8 13 0x467fa338c82e675ed85144233fd0c978f604e022edda1c807938b83fc3ce1405189173f17bbb147aa9d1c97a985d6501e409ba7ee36f65dd503ff461b046ddd51fb9c97892d70361a4f9f68bbd3f49f27c7bc0f307687e84186c7987f759973f72f681967036aa2ca4c4d7daf98163b97a421fbc77816bf2d61dcfcc1b07da9de3f73f36ed4d1429de8b59d501e1e61b0f5852040b50af985e875dc8e7542685878855ed21472bf23da9883431f13ff1aa86f205cce5d0f20c7a6d1b29bb33)))
(br 121
(k 7 12 0x12fb003a2193f9106867ddba705e44a7fa988901ab01b83550cb2835c4f071203d2195f404ff6f7d7837d510cf0633c120ce141e890712023fb2e084c10fee882eaa6a807eb547ac6daf061186c4a184d230d58306c49ff81ac6e0d44a5f61c27fb68a26d948fc86b596897a59db06d550c0d851a73d55011ed)
(br 181
(br 95
(k 7 10 0x2ec3d54e5d87e8da0fd1aa0fd3553ce3734d52fc329c0bd5028a2354fdc42866a85ac9281fa4b9561eb0a07add956448791eb433e912428f585e1eab77813f45f6f7aa7ee07f5ec3d41183f634891fceabe8128897bab2fb8d0b0d)
(br 47
(k 7 11 0x8e24852173cd723670233779fec28236ef1543e27fa0f852a2f7765a978b8238d0bb190a890136523cdc31ec06bdc48df66799eca6d8528c359eac8d11807ac2b380d311eb19c678924ec81ea0d0b4fd2ec7f60d9d0a38dcd25cc10d538276b3b75bee06ac06a19f4b90bbb7b33)
(k 7 11 0x1563387ced9540e10d0b335f3bb09576176171eebe6539bbc25815eb2142ec7ac4a17021e73424fed9403cdeeac468bef440d552049d850bc7adb312662af550a559f4162b83b4165f602c65bc63455c68160f302dfac1db0a7f6041338dcd4280f37b02f0eae05965c2502b8d3323156d12343e76c32ce0169e78613754120248e34945e08f54127f60f39a3f20f502f1ebc3d56ef651ed)))
(br 81
(br 47
(k 8 14 0x6746124ce24ab1241275d9e242ff41aae8c1483f5d3aee671a3ba7f8a62708c2753891571a7ea3fd0634ff810d6494ff07a893130a12624ab638d330f30bc6609de41fcbb84d58049114ed6ee8d5d1800d5f4aec5c35cbbeadd2bb895f31762e2997b8138bdde8866ee1245c498906da484bbb386317026249eac3d419da80f1f983fe5fb5601e69267ab33a304f34197a986b93879d5c480114800d29fc85fb61217ced5bbc6835b9954173b9789f1149dd03e9256002aed177674ff7b)
(k 7 15 0x33890498d3377972267c19cf8a6ab2ae0419d5cfc4800d58ce05e1e23f27d00d5c6cbbbbd8ae710bddc40826267c9418ccc7b44ff22614cd558abafb112039a671b2e1e62f98127ea0b83cc7ea2b978f683043f5ed0c40c48552fb831ccab3ff570197e92ad464ff1fa97ceec7487a8893d3e86f31ed0bd50292fb4b9127f2fa04a0fd5bd8a25e5f6160990fd89259f8d87))
(br 61
(br 211
(k 6 9 0x2a87ae0db237c833bf583a704ffb56319e669f671ed00f53187f8f6f483edeed82e8bc29827f616033b20ed03c2f5c076c58490b02d763ac3ac1914bae630b1f9f65)
(k 8 13 0x7aaec6ab1ed0fa078099cb8558fc83d47b453119fa807a8f6a987ff48173fb032c613d5cbb281499c280b1fec48baab539570a671a28863291f4ff0ebb677108e1576d8f68e11eb0c8587a813ebd584ff5585b1b28fe97632af59d2bb3f50893d4ff12456273fc9127f224cad5833c6e68d16333a7f8aa7f91fc9072b56ca08582bf21fb84857f09cd5c278901e9970d1634ff5586333a7faacfac173e81ea3773e01ed603c9fe3ff73630444293ba13422925605c3c1f60a4b397618c5c7789ab271fd7b))
(k 7 12 0x1aa36f48591642f54633f584b28121da0491a660eb1f5cf843858661da21cfc4418fe99d7dc284bc69980cd1c6b1e68c60fa4a7f849631add408a49581f492240f7701e2ef7ae29c7f54c9eac53b2804abd38570b04a9d947b417d81fa666a8758d51931a70b905a69f68339493fd3433c298c27447131d5b2cf81ea01ea1ee683112520f859f0aa57433e829679fa787251ef))))))
(br 104
(br 71
(br 163
(k 5 8 0x2617aa80b67319122609e98f8260f3129083fe14ee954448bc8c2f531399)
(k 8 13 0x5d9a118467e233af6c28bc05e75ec154343d60ff908bb768358b83fc3ce14155bacfd57b2f530bf2de0c92a790057481231bd5037aa5e15426919e53cc641933836a7797a7efaa46370a66216b40a03d0d2789378646f11252fde3ff73dd09c791ff0845126e889dfb44ced84dd71914c3fe9d277efbd1b63e13944642c2893851ea97eb8992f0f2a64eea1996a6caea88daa996368bc3f9a1093bc2caf9812debf202c841f29d505c10878bcb7882b590e50b0e2f56412f35deea198bd040fe88cf96c6024144e6c8f8c70d39511325))
(br 95
(k 8 11 0xe9156530a3e224bca20532614cfb9ba427c2ca6147c940fc28892fc302f0b568f8149407c5e1e87c96375456978736f305926523f0adde4985f4e1bb47c0f52f36c28f78d932290e6ce420ca889f731f008d5bbc68a37b118277bab02c9754bc341b09c5e2e28b3885668d9bc23890859f0c1091e7ea2628a7e8552fb0844cf489041aa878a88d94928aa0fcf785e1ad911e3e2f21ab39)
(br 47
(k 8 12 0x7ab9af47e1419c0484632bf4c3cd5938f80211ae72e1395e42076885fb6f4db1ac440b796f1f0f3811572e14aa23fa655938c7321a35e3e14cbc318fd59380f3565f1b2e3202f8953d70bcaa2f32f62895e31cc80813892658c216b2ac9c7c3cc3453998416f33c9441e42ccc7e341fe9b43e404dbb59f0c3ed1091206a68f99c28a2048bdc7da1ea2170e24bc07e79666ce008674f718f747deeac6c1083ce98a5560e9c7d970ab060530666a21f31cd1af010d39)
(br 55
(k 7 13 0x1f6f064df0624c7c3b42caf64c2f58dec098fb6b79280845cfd43cc0665e0c1da13fe4c943fc211bc34c44d3597ef1ff87fdcc2709dfb6f47dee040290f3538951c99560045dbb4fd426405bc0197044a21f132de4cc980ee80193378270197bd2abd827ad07c04157124ff3f707abdcb978681ec48684ff0d3ccb8176ed3682e677b6f39)
(k 8 14 0xffb9954df060ed1aae65920e9c630871c10b9d3cf821290844dbc9407a33060990c989fe33971440fd59389ff32217b03f069f258122417d5bb8320bc5e6468c4956ee08e24ab7705f322fbae6578171f270022f3219a51564eaaf61edcc6651008428b84cfe40173012de97a51f0f30033204e247c3d6a825bc0505e6473210c6e6a51f9f250d1540fc4864330643c5565c0d19c665e6069ff81f9951183ece7f210a3f5a266bd28a20155931563de03d7b2519c686b78d8fa3760c42b20ab7b291ccf624340aa0356f60b87f9aa5f2e1fe82ef66d6f39)))))
(br 110
(br 81
(k 7 12 0x3386bb56fd3075c19cbc6aebc28dd8d9a255305345ecb8f4441f90638d1fdbd1e8d8a5c10e6a24114b821fc9eaf9bd811ad21e593ec64e0a02d444287cf98e218fd40eb29af012bd8e01398731fca4a182cf48414ee81b4d010632527c021398dfedec5c3d8203c4402088497cc83185a881e2f9f01e9a1ff8ade80b213d19)
(k 8 13 0x31e34122ff399080507b5ddb221d5429f582111e91564e02227ab1ed07682871151901da0a016c62a321778bca203c5dac7630121251ef03d050c8f683b43180956113d210422207687ff4811bd0c8c63180908fe863ed804318ba890b281458c3fc7d60a318c92855809081da01f5ec73a45c57a1a49e90ed80a0027f21e1ea19088bdc08164b82f4387047641da0aa100b6551073435ded8870e7a01211b))
(br 98
(br 106
(k 7 12 0x3238a8e38076acc78991301dadb264345c4ba65d524e2ab8e2a1fc9b77a4227ef40d87e53e0de3c4898186a2361fb5a28e3aa88808411bd0e436b2261ce1c224f97260179d27cf02a211303c9f2f6c20a481a36036749e243a938116f11778599775495543)
(k 7 14 0x1b09483277f4aecd45681f9591eb1ed05437bca1d0e0ce4110c83993a182caa8a84e861a7217680a4fac6b9e4a37b2c346b19dd144321a8dd193ff27bd17a1adbcdcc9d0c512046abb270b217d154550f0c61e2a84a81351b26cb23a4d5e49e843eb2e4c13ee90dbc1642155d20d554de2e1a0d434751eb590670f10ab06cb262244ef5583357d3901))
(k 4 7 0xa55501f4a0b4d10801efdf7a55db050ed))))))
(br 175
(k 8 12 0x10499311e48624a081841e918808eea19040dec7900d0c1190d6819aba4a08821f507d48923630c4157750c82066af61a0faccc018410d573eb0af0a41e9630030840309006121aaec67d73e318f40f219040c7b44115a3e21311040cd49434c09ac9fb9aa08461452e24899aa09e88941033915e1fd232c83c5db0d1ee3ea5d9998c1253f4ccc7af1e2bc251304a2618eeb980ff130b21ad3b)
(br 183
(k 7 11 0x17d356e04d066c41511041481612bda149185ea82c63e062e62b9f9cd8875e20a888272006535e5682482a23fa60a55c00a758181d94ad43ee5f63235587863411043b2f56d2ac3c411f49)
(k 8 12 0x4483ea48f64cfc6ac3429cf8a63fa8f03e3fb5601fdd1ff3ed58687a00b0ff2b0f703357b0a61fe2bc7e3c1f53c4212f54907d59d9123edb87f4ab44998224ce4c1f1fd7b0d03d9b448fa9126676010a19e8214303495f0867a008b8433d084c57e6c3d0264a3e00d7e64431d8d94303498919202ca44da6990095f3f72b744810b21311346890a08254903c1e75e8603f5c0fccfdfa43fb855f290309a1fe0fd681f0ff293b633523))))
(br 179
(k 7 10 0x7bc0b0d5708621878123ec6d38688ae9043b6450b46494d4f4269686735093eb683be12ac2c09425ec1a539db784dad478b84d0904e165184968049890936b59c7c1b009357504c2c4aa193b54bf44107b83fc3d428c86b4868f172f)
(br 187
(k 7 13 0x294579599d2aae0421a868f085940286ce9bc0343f50d1e478726ffc36500a1b3a6f0f02e721fe7a1d856ce13654036500cacbd41feda2a44e309583b212d0b031e11ef134790983fece4e5a04d842f59c0d34ac241889867af2126d68a90b04c9a563784c9e3c7c17eca99c51928133a19e8c46d1bb8f786886218f68173f123f3c7bce402e143d42e07c7bccf85673b2f)
(k 7 10 0x6aba2e84e5ec90195d2f132fd04e049a9e87c276481936e543e1e2058ff4659ad1918997bb81b1f1707c1fe3053825ef8c7c7bc0ad21e1538fc29d80d3d08404c7ee14edb404ef61a0124ef63de620279ca7133b1f256f))))))))))
(br 103
(br 163
(br 136
(br 183
(br 167
(br 119
(k 7 12 0x850447bc088229ef7e8a3b02224c7f8fcc4aae129f8110f9f50d771a24a088237e8b9e48876220ec463dc0987ac5eaf21887ec3d05e588df8498b488df1ef1d88c280f57c67d71c53abd686d887a01a02c7e10f5963b110501f129254d08bdf53d88228a1f8d1b19f50dad17)
(k 7 11 0x769f89b6a26918b837571ff147f0768abb81b918b83b157703b5140abb8154d568b928291707680bb10162aeefe1f7a05c1cd608d14ad171d02e0eac4ef3f78e0f10f3d33c05568b81bbf822aeee1e0adb5651fe8b9282362a20745c01c227fa0383ddd116577678481e114440f6ef3fd0340de1034dc499883d0757113f50500b868e9455c0e8b9f4af113dad01))
(br 157
(k 7 10 0x1a48a0145c65df37001576368857633f14305407715a4c4ae00517a7370ed2440255c0bc211074fd9114c527924288fa87da86e1b8792447e8bac5e60e27c8a28fb8279f89141ca362262b81d770fba78ca0087695c0ebbb140eb48fba7878021260a02620ed2b8d2394fd30fe5da00a024f0f90447d74427b8deb6a5f83ee5d65fa1f54f13b19b)
(br 97
(k 7 12 0x38eab8777a6d1c40e133dc5063571d324c70b1c20eff7a0582f9e70be58d5db4098383a867a2a2bc44520ae3ff0a3a3bb3c3b8bc7659fc2110715e226783feae0e1f215c4457290444571077fb4f0867e603ee77379f8ec86807cf13c764ec6e4d8279f8868ec6fb21e0750c07cf03ac60ea88384fddcc37f09ff8fb83ec8cfdd9b2526c01c147bf843b374501)
(br 87
(k 7 11 0x1341b8b3c2ae0e430d60ef44ffc4da7290767f8501f23fa6e0e15c311fda7adc52b40daaec67f9b268766d1e8983842b6ab83a7a862a3643c07cd8624d8883fa6e0e12abef7e70c98f44557430507f24510d635e9b3115fb24357ad01)
(k 8 11 0xad10c15ad074a2148398d34940715e175b623b8dc152b405bcad9b0a534861e02f91d43390763f20ebe87b5b8a0768446f8f6f087a03b42c75f445ad0f417c8e85a18a9361d0d42c3d0e82c3c678e82c760a0f4749b0bad0100b0f037d957ad31415494d1d15acf26e28862b7a1b3be8a6c878154505136620edad011fd0268fe8170f2f92f7318e8152f918de8bf576d03a57ad018523)))))
(br 134
(br 112
(br 106
(k 7 11 0x7722057630f9b410a21e454896807a1e722fda488bb4434fa2f4313f991791d08a1da05e445f7b03b654ae0481d6627f2e136c62e18af83d31451102e4a978e85fe47bd83d91cf091e7bf9545093e78f0f73707)
(k 7 12 0x1f103a3fedd4f3244521dd908fd63089684db1d7b140ed08b24bbe3c40597f8f426c3ad8c22c92ef04462f3875bf6a798c9af62ec8785f07d8379fcad8780ea7c526c50add7b163c63d411628f55e088a2578ffb9bf6a799c21f69f176424351361629c92dc3febd13d6944f51ec8be84de385845912d110e67a0bfdfd58b1ea25f17643725f140faf017d147bc6f6a35d93ff07de5edd9b7c707b3))
(br 98
(k 7 12 0xd31076a5892076b1848b3370dc3b4076a49dc0ed4f30b0dc310dcfb5bdc374f32cdbd6c034bdc0ed3ed3789a59aa6287d83b4241c4b062b64b18c27141306307bf2cca8fb2366520771472027142a261155c3b504133b831d3c4745ed43e9b8234b392d40f07150fc0fe55c169e646228fa6eef669202714230fc3cc6e0fa466a07fdaa2d99667322034494f302e84376fb5b12d)
(br 91
(k 7 10 0x22df42f948923b4a960bf0a5206a5989c8633ca58179cc3ac138b4b0706f87fc292cbe4454897d6ca41326c3c950502f1d9b5941c50db4b1de28db37b981ac3b5243ac2df40ed02f64738758fe4590b1d39c590b07058f)
(br 84
(k 7 13 0x1da12644dc17d8c91234d076a58d915076848497d1c8974b17cc45b6f825f6cc8b076be28b372778d15b4d04b0f3850ecdc95179cbece28490ed02d34541c0c51ded6590c534e47db300f912f9026ed87c889abeb78a5222f1425c1c3b8bb21258c3b5041d1aec41f117681f11d453143e442c9c8fb6615492d)
(k 8 13 0x1344a2ac605ddc0ab1a46c4b417d5dace715d67141c168a80983cd8171f9cd96ac8c50726d0424bb96879ac162c6ae5a01eeaed60b55f141d441766f1e0768decc2c26a5ace94590b63f69a00ebe18f748e6ecc071242ca49185f2be161daae2d8af4a6da5c06cdabac85b4de7c5134179b05bc67192a8a1fe8904d661066c3c9b4d17b501e5a1341e54a21642c0e20879166ddc1304c0f2d4903b630269eeb5450ff4481e2f36465980b350900e0ff8c6bf6464a16a961a350f34d5f151d65)))))
(br 120
(br 158
(k 7 10 0x17801630066f5c07684d8c5e0144e6d043d07a1231cd86db1dca68589a076936f47fc049363efb2076deee89e1e9fc849b93c85898e86d5717c4ab12cc4f4dd9db0de4f1bb7917bce00ab8280257cbe43b45b058965b3ed133d07)
(br 110
(k 7 10 0xf893c66cb43c0a2c6bf6e7730442f7403ec90c439b08336074f31c43038280e882198c26dc6383c5b6c60b09b8ee6a205a9626b187e010ed2ef00f2f737b1a889702876811492d3d071ff0b21e895630f3719fc8782697c97f87bc2ce725c4de2b2ac8c63657c3cd442d3d3656e31d8e6f841c3f91babe492ff1c2020a3d431d)
(br 98
(k 7 13 0x2845a4309e0d218fc81153b71c863f20b2f71625a4a84b78db4b36cdbcb5aad90c1742116d49e25916c15667da0e2608d6c826f082c60278f42258283876802b7eda805b9350f2050d4b2da180ab305943b93503b71c241f87e1f602594173fb501eca07b1c66b50d23492d1d)
(k 8 13 0xad650120a0216de8ad0f31e4050d01016f462d6b2a5802b6c8c8a7f612b6a8a3de18eb2cabd38d44d43b451027744938879c20e329c4a1034091ef0ebb5134f0ad9b07dacbd9516536847eddc8224fd6d9b65ea1363d271cf29e5c9725ca497f81361dabf5ab949013addd1466f676c05f65632513288260be9a4aa3b22c97226938e2cbc8e863cd8994431d94751fa1328ee852b28ea7ec56cd8987d5f51252f4517d164463f2f89f1f7279cb2ed0b))))
(br 106
(br 211
(k 7 11 0x2f87a1e0e03b47c40dad10c627a3a0226cc91d11430e844d7c1d3c17cffc3d0f0717a7386bf687fc2371d0109010c3474048d3a961143f17944740409b0c7bc7e9e5a02c74762187405c9839880b3d8e92c1d1644ceda41c3ce038768f78fc741f326cdea5fe0c41e54933f134f8f)
(br 225
(k 8 14 0x1b69706a5e28971ed216837cb43b4963b660120f1d4b00dbf247a48a3a638b7a1b81f82cb65b2e2fd6f7eccf45703b40d570f488b60f68d42c2586abaf8ae91037dbf74e3c4df1f7313847a2f25d6d5c1d14254dcc47a1ab9c966f8e70d03acfc074eb353137c310d3d5eb06a960fb774f417ff4837d3245177cc5bf418af8589b6e92e0e8a37d0c16d0efc3cc4ba1a6c3c355c740422ef95e130d007bf9cfe41d61b1e718e28a123a23d2404af809e74922c5c340c43ae3c068d57c2446b40937c5c1f89889be35c94103f0d1ef2d4f)
(br 204
(k 8 12 0x2404014b06993010ed07bc093f4f00e9e03b40ed2f73ed01f46f5cf920771ed247a78538234ef350ed5f1266ff5eb13cbde3c7425a7e4858370729c599f6b7b83ed015997b82d4f1e40566ee3a058165ee0b53c2db33ed133d00ebd56fd98068798ee285b3a52f15a42d92eccf44897cf8c91117098e36eb43ac8b1f9937f64888afc82c4d3c0f74e44e71bb85a61b21b120f8af84ac886f187991e8a3a026207e1da7a738960c63ec241c169e012e23a0be1fe22877663c43ee0f070157)
(br 99
(k 4 6 0xff8081d013d1a43b4015703fd1e094f)
(br 71
(k 5 7 0x22c2d3e92ecc4bc50823e69e0f4dc1e9fa8823def603a447cc044f41c3d912301)
(br 85
(k 5 7 0x31c522c2f9094f063c22ff2442d3f10ffea9c67f21b9143db1df01)
(br 239
(k 7 10 0x3ff3f507ea7f23fa930d01abe25e97c80b8f69df1a412c30be48c20a28f9ea8968f9d12c09e16d80eb0fe4bbc7f4188f4bfc7ffd21a4787f57f7623cdc3b2ed157c4371b48cbe44505cbbc0b8f69dfaff37d3a5d97c83dbb0f674dc05f7c076bd90f5504964ec7b480f7122622b87afa808071f34f0d6f9)
(k 8 12 0x2feec1d9fdafe74011696d1f262780231c79d8b65f2169bef8930af7e935f52d8082f8f25a7869b65134a4c112487f3c247edef8968f9d07fe1205d3e3c961a0581d6623841d22c5244c4fe447ef8d3aa12cfac3de1a0375406af87a91fc2dee07a1b2603f877ce108eaa799f684507244755e13d144627361271e4b034f47408b848fdbdf23e74712186d7bb89de0d17c4fb18f00d5f015700eb0b137f3001933191d17fb5eb))))))))
(br 99
(k 8 13 0x6e0a4053c373786e499ce79661685aee6f011d279e872690e4f445ca98fc20e9e80847ea8345c6b1057cdae2f1aded7d3cc40e824094f0d1bab8377d116029e2cdf41d078235ab3013d0e48b0124d3fe4d1c9163fe048e5053c20afc9e856c2a7805a4c439824094f0d1babe58022d15a026201a3b5a09570c62d1eaba3c3b42b57d3ec4d0631de2fc284f55f3fb938f05cb4510e757075f094f25)
(k 8 12 0x2b4a5f43d5701a0441b5b8e17c3424c409574f0b65231c745b290b5ac15d6ca5357e42bbe96d643b0e6592d3d07da3f20b4fb694d173571371627e8698d68621e87d83ac27142bec87a1e8787b1e212488c45145ab83a14c89ed68080f711bea2c2f945941bbe9eab8044dcf55cd5499b5f6cc0dfc35f18b31023c217cc5aba783489bc8c40b292d21dafb1e2883c3d090d40e288f5c4b711b3076b4041e968375932f84073d5703de62046142147bc278404b28be62d5d3c1ed2582ed117931e25de45ec8783b5a023c3b23d3262c24040397f9c41e3ea682465598f250b))))))
(br 166
(br 120
(br 164
(k 8 13 0x1ea2859c75f6c806e38e57f5c0443ddc2e278753d2f50220a1fe07d52447130fb12d9b01d5666c075c2f98812af8684948465b120986247d904c5909cdeb80447ad15dc0d2249444eb9d91969781ee07b82f9c71cafe780c72d7f3c090f7045492d1ba8b367a7e20b402b267afdc02a78078401594b25495e732ec422cdba9eb7a82d1717a241887d87b97e82296a4817c97b914257ca4471e8be2557d14147b2f90ed11c18afde9ce50a3b6812075b9c8e0a9e3f985f0eb02487d97bb2cbbc8fdf593fd255d44f113c57c2d0fb13d1307)
(br 152
(k 7 11 0x3d05ea5a9204afee81a04af89c483d3987a1e122b8c45f2289dec8b41cdfbc255a26c600f6d43d144c07df1d6a1ec72a07ba881ee45490ae1e1331cc73643c60c1444c36b4c41160cbe43b44f1a84f134513c8a5f2094bdc449ebd83d4513094312ba2892c77bd90d095f07)
(br 122
(k 6 9 0x9e4a9e9885f630f889e67afca967441c0bbd64ec2c97f88f59a100ffdf593b03ac14f417c97e24deda29c141621f60e9d65f0de12bb8fa14f13)
(k 8 13 0xb4452243427ec9ac8b3593c8b29e2318fc82389c72d0e2de560b7be1a63d982ddf32e6c14c503e28a3b49d08cb9323cee6c516f590761d606b7848389851c71477431e58dfae16f55e80ed5f3180ed5f23d8cbdd440349fb42960ed4f072b407f5141c6389178dea37a0143c407016fddfd4791eb144076fd5f51e4478382e598e794fd4f03ac121584ab7a8b7967da0e0a7a26620b4a3ba16878b216ee863515b878022fd1366f55f4b07692a17c8d9c77b516307d157))))
(br 144
(k 7 11 0x12cc51e014b41fc292cc53c18ef414590577a0a722dcac8b2589b5f09188977a0a9eae2b8f43d0f4253c4570b4f43caf488ae2d63ad0459b9a917c262ea0896ed3f7ba9895c16b19e9f96e5605aaa7a1d41c39a2c88075faf0955f728c8e88be7555311360e4d879368a0480fb29b5f570501)
(br 122
(k 7 10 0x18afc852010eb0021200aca7883d38d64043c0905a7ab21781cc407846be0e5201c3d0f8307a0e1218c2d459103c1c459f69bc5beaab2026a1a57c9e1a65f3447acc564114dc241c0417cffe24a4ac18bc9642f9ff859913457e6c5f03acac3d27c794e0759ff83d0eb0f14eb310712a5f691e4f49e3693c47ac9e8460f583ba8d207e564f496845f07e5e41f959015505)
(k 8 13 0xd1513106e7e5204c13292a88a5f073100fb689a2260e62560b2261bd44c09a7e98386925553105c53443b168fca407b82d4dbf68b964fa0aaa00a7f23e9eaac88080be21a9e960a0287e054fad00eb590280ba207a7ef170fb80fc9f69ff8170d836ed01f1e907c60dbb744141cc40400f71a2fdebe960a0e029683f4fad310fc13c4b565d49b1ba620ed0f66c1c2c4c5d4b4140554508d576597500435afa79f827988b427120e4e34fa56b2b2979))))
(br 131
(br 120
(br 196
(br 172
(k 8 12 0x43635f04c0489af8826563c32f7194bc0bad7c2f83fcbac5f1487cdaada2863f481eb18fc8769a286820861b063450c1daca960a52e354956bce6a834f4fac03fe9c97b5450ac3dc7bc2407f87b98c7f74934e74307f4269c634f688a22b187d88a2690d8c3aed56dec0f714962175b00ebc3013cb7fd255f30d1f6253fd8fb84b38261d5640edc71d0ff3d61f1178479518d64760c0eb18a40b136d0c69a345fd0c285bf6545de590ed0165eea131c0ba2277a0e83b052c89826866fa843b4318e8b29b13093d23)
(k 7 11 0x888e1d7110c0ed7fd1fb07b361110dc5ec550eeb82604d15a286c607a8611dc44c74a20f48e260ed0267a074bd1d0edd6423cd9bc41a386f0d3d43a50ac1193c7b368e01d67a2607e41d6593d431d0519d36510e34fb5b0da3ee1232a58526d2fd8131f71d23634d))
(br 186
(k 8 13 0x1343154220ac4c7c4140f4a50c435915415d41eac8955c84ec83b4550aab29e211d8c3c50ca59bb700507564f40e83dd7c7f458317b2ae1d90902e2307dc3420f083fe7abe3b3601ecf58fb8e9f6b9c08f06be96aa86148f407b06591f7651d106657b0b2bd65235f0ed03d231f70f43c44f12a3d5721202ee41e8fb81d69fb8f66074233911e3d53b45fb1195056415812227a0a260e12d8c636d2781ee07bef80991865230d1f7631d4d)
(br 216
(k 8 14 0x1c9e47034b605b6f11307593d0740acf4241e8751d0edc430744c15858093d43b7b9528711d4d09a3a3d9c45e059f58a16d2e12848fb8fe1e28ebf0639d54de3e85b69665901db06594b02646a7041b7e87fa2daad92a0d41e24a115bc169e6be127a0e5fe2dc119263ee8e0e09507474f12f8302c4d476d31420c7dc1c9a8e9ee62a8aa13bf246216dbd4896347075f01c07551d0dfbceda00fce129e0561d1f1130be23eb0903adfa3b5b073d05)
(br 211
(k 8 14 0x399beda029e86d075282f9183818838586f07b90f18310d64234d16401da3a460e3ee08c2d353cc049dcafc1838fb89e514d73087065908d368614069f582fd51342f3fb0d2301d634d1357ec15ba93c43ee4d73654b0a4b215db837dcaf845830f1071b49e9a10d656e06b72be219b4113d0f10718d353cc2b2c8576e31c1d3c407b57c1c7dc4f4d18e0e10abe0e3ee28a6a7980e369186d235f113cfae7bdcc188691e841abe8262b111bfce29fa6fc275a38aa1cd1c4c447b46735070509)
(k 8 13 0x1589e21b3813b72ddcc43055f9b09a8e5ba1b182daf8be4b0f709ab55b637b066c613ed9e6aa75f231a2850f911b3838119071ea3ef070f102f838fb86366b6041adc7aaf8384da81d63041c7a84af83b3852590c76a67b707f430f1086b601d67d65b5f09b5097095f67074f30acb218f1c2b59b75984f7501216b97b306be5ab693c1c7ddcc132c8ce04dadb87d0f10259d6a0f422a8e6261f110d2a2b08ba87a25c757a239e8768be111a2be1d4ed1930618de9367b3d6c605b7ef16cbccc6f43eb2fe7ac221048c0ff5b5fb3d13070545)))))
(br 122
(br 160
(k 7 11 0xfe96b232c3ac143f9b85a94621654a36d0a6e1646ca0590f6727de28ce1d0b2fe1f502e1f2ce3a5ecce0a1eb60aded2da45a9b6ceb66d98c2b016c63b1212318319285ba8ac735083d76218c8d2411ea886ea1ecf0ada3380b2b4fb09167a1094f)
(br 132
(k 7 11 0x36889be159b92c42c587a6e1886abd6892aa5baac82d9ffb38d544a5bfd28096d0dc2f9789c48cd40c60d2c6fc20f4db06074dd64275b684b382c8e86559894b0127a6efe04463060dcf564ac1c03988e10925d6c3184978889605a9d26b6d20b32208c3fc1f7c01cc5bf4742d875c482cf41cc1622120e61f9b5115b6d05)
(k 8 12 0xfe5ff06107977e16cf43ac1420c7ddcc3d2782959422474c1f60f18320c2450b3d69c24f3485b0eb3d054eb15a31350768da3492807b10d20e4a620a458b64f04db685d5541144d8c17dd54e2b5901eff4b225697d2259188123691b38591d9bcf5fc1ca4730242c371a5d564bb0f42427dd8da12e60dc2c63060980b3d3759070c6138507b424371b48c5ba7112aa1883f0809e79c5b49e16ea007c2f084a7b3d686e2325831690620e891d82cf436e9cbfb5736d5b33c02cbff6435cf5f1cc760b3d02b83f3f09d3429e026bf3ce17cc72ae60b6d090511)))
(br 132
(k 6 11 0x560f7a6f904f412a7da02e8b18052f9fc83de8f55c2b0ac1641ee5fa51d13625fd2c1a86ae54a458077f3d13d4ad6419c1f66a5fea16b311f42da5de9b4593d0539)
(k 8 12 0x4f513113d4a2893cb2169a2f4ac0395d982695c289a57838175a129e220260ee60aa461120ee6566731350c40fc988ac31231fd122528215ccf4a290cfa6bd36da47a62b74e03f9a709a89541327587e41cc417142b0c6962b4d0c5662204b8ee287d284d5702804abb18b63d45026e66f04afd988816cf57b6603ed3ac5b0dc52ff0b78a5e8127b66e616c3ac6e1ba758b6391105310706b258566b8531390b72211807de8f646d5143163b3062d6188389131878913187b484b0f1d4dc5297f))))
(br 121
(br 196
(br 120
(k 7 10 0x1bf6d5452054b0159dacb282197d283a73a1acc185e0de3f74a68ac83debf84b9b1640a5a2f52c0b5fd9d6d355c01e3e84de096aa0de3d20a260f3601ddb2a82a4846b21631e66b307ef1c1cb4071484c0793026b2de03835050d026eae7591d433d)
(k 8 11 0xe0a01de28392e9534bd029362b22d288826daad86383892c72cb5deab807ba4b586f5f070dc5b234a52fe028fe4f015b41304c5ace169640eff4a9a01dfca42d828674d1b52e5b057301684374186ed2b2228e011836f2592e115e82bf8591d0443f8eacc18070fa99e146f9cdbd26b2d20adbdb51ca107580a23d143adc449a280a3a41b78680a258b64b6fd1d136268f9307ed8e351f98e4b7f6f593d43))
(br 186
(k 8 12 0xd65a520154a9a1594a386b1314ad66e35889331143fcf4b5fc4b028269b7900f364d570ce9a2d85b6d73508281a9b97aca38884f50506ba57f0352f5bf84d6fd1d2ade82a594a1d60c7f6959164ce0e95a68b66d05472dc1f8379986bf94b58d61952cd46f1bd2dfc6d3f5917edfa06c98dfa3caa98e552844e4d6414f50c21c197ade479d8591d083362f1e49a3b0602dea58c72d028da9aae11e0ab3072cdbc04c1447a2d983cd809e38383f07b30b63e25516c7e8f07052d0078cd86f0f107130b40eaab231c5e83e59644c3bbc942c7075505433d15)
(br 206
(br 106
(k 6 9 0x11e0e7a790a1479e83a3988da25a78880698e58bc2381a623e238a68e9b424c368407580fd283cb310aa1d61063ccb6c716c3da3f3f793593d43)
(br 160
(k 5 10 0x750c0e350132548af874754f53995a39221d28825868670a1ee16ded7c8f17697f)
(k 8 14 0x3d4310d42f22387e7f8f51fede9448f181d7d215a53dc15af8863a07fe863a1fc8a7aa847c411d0d9c291128e86ff6e088a208c8875822e65505642b49890649b4a38e2233d437511c8f117689b4aa1a79bf86d1e88e6f31ebf7b9b1cc531469474f30d2ff8f1ea0e03d73077f0e60e8e2f8aa5e86ea2a83d8917a188742f29e2238440f41dfcf247310517f073c9fc8f34a3c91cde6239fe0c0bdd4d4f50c470bc6d1eb288388e23a1bac7a88ee11f886ff421e2b201eaca5b1cc43da57fb3)))
(br 191
(k 8 15 0x7a877221bca94bfc21db9e684189fd3cc2d4f5026ff421364b1e0acd4ce836e244cc5e2a8467738a18eba87f0bd1c7ac0be3c5a4a6708e822d3511c296f30b7474383043077f0a9ea7988e8310c2a7a1f65fe1d821898a9ed0878ac801cf4a422fe14a3abd3102db50701e84f456cc6706222348f50cac17a62828f111dc0f6d41e552218af9487a01fe221e8397fa84c50dfdac7f239542d0380f9c796cf44c547f17816c1dfd06f4da4f1112e6d4706e1a5f14e93b7a623f782b965f8b72601ab2826a7ea0a8465b591ed3d4305)
(k 8 13 0x1fdd428ba9347f6b0467e6d971828986f078ac87f4f54d37c145c230df6e3aa789347f6b730d65635935fd3d425ea82af80f63dbc9e1a04dfc26dbbff8267e3be13c357c1bc1c4c21898feead603414ff225b6a0fe576e2de3d58e2f8788cb13078828472d07b80d4b11afa68391e5f00e0a02ba96cd9280725bf89a8e1f4962c8151d7c442a84cf41ee11afa18099ecd8135cdfef409829e838a9a82fb7828bfa687cad88c13c3eb37a2364144d0407a0a0e4d2f50ae2b15512d67)))))
(br 111
(br 191
(br 132
(br 125
(k 6 9 0x9cc923d7f11e621e808288f029edf800c8a0803ff7c8e74b4274f42c0b1eb20b524a72f8918051d917d)
(k 8 13 0x7f1d3103fbb80a5ef3abd62d81a7eb6a0fe4a1a3b8bdc4b3b2635b84590b02306fede7a244aa338e82883d16384881f465c147acad0b37e1c23fa93bf519dbf4b72e0ba60440f0632e0c3c1207dcb914f50111f47c41f972200ffcb3533b76893cb0f88fb83cb82bf95a498284675708ac93051d0466a055503a875a4c1c14049260a0e3ee39c1c221efe7a020aca7024d4168ecbbaac81a9ec185eb20d5b4591d1f70f5420f5bd643c1c08a5db497691be1ab7e5c5b17dc1d73a6993113d0547))
(br 144
(k 8 13 0xb072d87d3500ff6bdfb52d3d1a402d260e0a7b1e571fc7f8329cb64ba0a3da415ac80587883e0c03ec3c4ad641d5a16cd227583ae764c14f402e0c1c1285d684ab9da8d415b51c02891050147ae5c41b7c83324df5973bf0b4d4174c91293101e5a245044d9f69beb25a3d62b5cc91038295a590b20e0ba64d85e6ce3d72e01e5ace528e01e5a6a246b42c564887c4550f20ce649a39541c14f411ed49b67c18792226deca7cf063272a0e0a005cb2d910cb3d079bb37f01)
(br 134
(k 7 12 0x158f897fbe8579205e5fe1f78303a5fe736b0f6cc2dde9a45b24e3cf4140d00db55b478b79e1e035e75f12ff0f46a1f3e90925cde1bd2eb625c3ac47b7df9eda81e9fb9183d912d049ad98ce03ecfe40d3d2ff0b6690d47bd9965383e21882f2cbfc0ffe991cf0e75b0c6f6fc62f386ca82808386b12474a50fbd01c1e47b5b486bc90bfc6b07f88e1ee60e7a07bce350903d9107b30129)
(k 7 12 0x5216e9c0a02aa83133d394e28626e83ecf43168823df593eaa8028768f56407c4d4f5f6440405014bc416900ab223c143acf40b0593d130f685d55406a1205d3046ea69874231eb6725c233d2b59910ce1d607ac3ac3c385c63d41ffb383d6ea1d612075828628f7a3d4df058f116c123ee1d66caa1eb20e0201ee20e02ed0f233591004ac07838da012d672947))))
(br 196
(br 122
(k 8 14 0x465eea3881fd3dc8f6ce2ca33b690ad23891ed3429a2b4f46734ac9484897b81fd0f9676901493075b39e8fe04f6cae55052f110a105711a20a221e80883b59dbe841c3ff37e83a1adb91f361602cf5bd650c0b59e44e30bc2967852305b6791170bc0b077a42fcf014ff2a62acc8e48ce5519e6c1587b99dec0902e782a82dfa16547533b14aab20e1fcbc2d02c8fde596b78172ed2c4b4ec3f9d167110665e0d4242f723677101)
(k 8 15 0x4f505ace7a570113b154e2113d0102d4a1157ad0352d825c402a75a6c1c740b0b47ea3f9302c7edf1e5707a0e11e3a7ab21da860b81e83a187680e0f50c163c5294e28af0f91d837a19e8e9c251d100f96f05c883a0760ccc048ee79783e207c4bdf4405178cb09da1ade3060682c14f4745c0b87c8237708c7dc741d07eeebf65ace2c6bc8f330f70719e562919e2e6733c3dc1f241ec982d676f0b15fb673b11017f))
(k 7 12 0x290f44402cb4f43d8f0f572a5297f01616c99061facb79e85a690b20a3a1adf40e85ac9e876a183d7523c676d1c416f39f5948f6905aceda169a1e9b4b252058cc02c141fe014b4cc1cf402d8a25b4171680a75332f1110a0bccd66dc3d0aeda154d4f6ec55591643c4353f8fb838831d19db53427a8232e1f474d5b42a87c444f43369054347)))
(br 106
(br 191
(br 144
(br 167
(k 7 11 0x4f17a8017f2f2f11fd4e13e445ea5e236ced884f1fc26de2fde3f8032f9601c05644f17a8bcbc436b2cbd41ef0ff034bd6ed40667b2a1663b3d0ff19a48381fe1fc3fc04576d9b16a6d4703c06448c3f80832e440e3d60f013f50263d1ff3fe827963b4f67)
(br 117
(k 6 9 0x867f61a2183d3be99d026b21ea1ef84626c867b3a11d7f97b813b267a861cd7c4c1c0f64d0ce3364a07a87a03de1d610c7be0cfec4fe9310d00eb2d88cf44c010fe93cc43d43dfb5)
(k 8 11 0x7b2b46d2b4f6cc6f8fec1eaf89aa18d33f83cd8088ebd37c7d602c766a10e3e4bd6f107dcbaf8808fe918130718cfe189e808d21ed1a64c0eb398c4ed1c3d0767a0fbb4a381063d6fe0e860fb83eebf3602ce1e95c1e988a807fc1e6d5c2ff01febe269df310107bc4b8c404d23fa1fd8f6a3daad8671e9b51c03fc1c6d2333a3ef8af161068e2ca54041c2b8d28e0fb20ce8f2a260479d350748e79880f58956ed317f0702f75911b40eb3d07474341)))
(br 132
(k 8 11 0x626913a69590340f5b7edad0926627b1e0971f10eb3c98942da0b60e6226e8462f2478d564f424d6de4fa4996d1eb2d28e09d66a18edfa6ada8e0397c45e1d0260e038ede98870cbdeab89b750ea3a3e22c875597955027363881f34ed631d0f0c4311d03c5540f10b28e6a24e85361a1a81ff3a0f25c3c4fbc4c1cf45424407c5bf7440f88fb9fc83cbbf83e20f03b741f349cd8591d4881dfc3768381a5b79553d1c3360b23e3c62d8f259750347c65e449725f44755925de5541bf3d6be2353386addb2e0e620c63a0f43e6caa1a37c1d60d97075701)
(br 164
(k 7 10 0xd38a79164fa07684736f2020466a8e12a3f28f473105adda136463fe89ad0b3228e02ea0048e120048cb4942d12e0e2da701e0d2d3505ab211d380723357509e260ed01b1e093d007235f1026769c01e74245a0380ebf68923352f7013070912b3a232d2515)
(br 120
(k 8 12 0x2d973991e3984a782ccd878123e20ffc17efacba8479b0f03fe3a3e21d67a013423b7a0d47a570ed0c4e73f10c7240021f2af361e98b1f08629b0c5bd4090e804593d0ed0469d603ee547b1ec68e1682ff49643d579b630f462d90671d0d2d6f50ae02bd1e876cb9b61fbc1f92f331bd11e19c7bd7e35093111f428e9e19c1e3fe26cfb57b3da2758befb6bd2ccfb53b417987fd633da08cbdcce9da3e2388fb4de20b25d62f3cb158bdd3b43ec388b61d7361ff89d61d68e0363cb55b3ed9eb3d1307)
(k 8 12 0x3b47f7ed0b42d0f34a95ab32e16ab4ffc626c62f22d8c5651c0b6ff6634e2cb8094f5e9e48f7f1307b425b13c7a56104fe5c24f0b61d67a2db4a758930f51e93e3d1c0768e25e9bb654c65c338b6f616ac86fda86ab81a0343dcc0d6f1346f6565dfc188f8b640ed01d6b6625e60c4dfb55b7ef063c218ad56cffc5b0c5fbc03b5bc4232d87daf8acffc7dc7f3f785b0eb3ff0f3845ee159a42eb1ef6732c9de3843ad3ac312b356ed470107)))))
(br 120
(k 8 11 0x254258eaa8ab92154744e9aafa39b60772407554b09a96093b0441da01d3ed4f34b4d0fe50d5ef405b7fb7622a9a95db4c92688e0e39c1cb12d551b392db01f33b1de711f428e269e26c8e03b5363fe16a6f9c741c0fe50c1d0f08dd66c0487d8bf366e9971f6860eaa11c869e20db0d1da11551c470e90e6c3c2b07fc741d431f10cc2308c343cc2571c7fc94db32d549f621c47c4095fb3b07133d)
(k 8 13 0x4a75023db11e3ad21c41c5a9e23d3cda690b474d07a16570d20382cf5fe3c0b00eb090d12ef416ae9e25644e10b624ae0e0fb76c2a96b7cf44d6903de1fe03eda7d083b2d19d364d695916c3696afb83489b7a95cb3be1e95c242c1543c2fdf0a841cf45393d78416ed83fe853c03de1fe5b627b04f2db10f6122d35956d73471101d4f507bc2c0b690272649d89a4550d15e1d9305956840d058a16e83aa889ec782202c2dbfb1011790b356d0163fb154790b35a13d00b113ff24c5b0ba10b7be9359694743)))
(k 8 15 0x164f5e41e8885a529e075a14f4d0fe2cc79e93ca40b6b2fe7a0120e1641dfc567b1e5708f2ff0b19e853c451c2d00f362d5904c2ca3cdd687789090b9ad2c91823f7dbc5642c9188a0f5b361dd6417ec4c8eb4b4b90903ee253ffef8231f7634d1d11db22d1fe6c0f983b6427683cd8b4634d1d83172123c9646fad2e4244c318ea6829db0535af205dc8ad5b2b52d5cb6f42f4ac1697f88a3c2c4785809070ba24ce53729e075ae45503c1c1d1d41cbfd6416dbd6412262c8742c8981e28a0f363c858a591ac97b459332d3d15)))))))
(br 183
(br 131
(br 177
(br 162
(k 8 11 0x8656934455c9e0278987888280a5913c4f0f13113c441c07cb994c36904d069e6d4d47038a6898320e638a1a7b21b071256e1283848e204cbcc1c3c510331ea3328db81c3d0f56e320771c7a2604dd46c3d64098f88866483a467113750866889ac8262209b8878460769286c1bc3062265e60e0a05e61f2e09a882487b84c526638dfdce3971dbd25c33490265e60e128cdc5b4b90a4089289e382629bd4f4d15)
(br 160
(k 8 14 0xf6823bf7aae02c85919bb280e0f6932407eda76843bf0fe5f70fc85a876c8db51c6b9984a3a5e814fe9da14b1fada1fca55b7a4608bbd7f2995c512e8608cff4770de2bf633239718c0f53fd170f02cd92f15136cb2354ccbc40932e6a1247ad7b4b1311d1247e6148d999181727098b12f33242fc63a01d0cce54249987446f47117888e42858b1df0d8fc86a7e4663964ae19cbcab68a895d111c38a39a8f594a1a858fa8c34930c3c18a465ee330f3f3018afa8a8486187466225fe8e4a266291c3f15294f)
(k 7 11 0x1305471108b0482a79082d9d436420fc8c1c241f83ac826024fc1c1457240132fd071f94aa2f142921805d901e0a26228e0382616430bf407026dfe1e0283dbddbc47e41989ca805130c9f80513111571)))
(br 97
(br 120
(k 8 12 0x5f0f41a3f290740f1028028fcf09e8830d4707c91824660c48c6862903ca2270962474cf0136dcf1b03b7a2b82db49e4a02c971dbd215b49e3ee0e9a04c137fb06bab049a324237e0d03ef6e0f7fb3057b49cc95108e5f978afb825bf07a8e1abea0351d2e8a07dc42e7cfbafc8255f6781e591f74ed17e0a27317fb0c73ef3d2793cda26080f7f3444d7e3e4d30267a7de8304f447e41317e4131f1472ef23072b)
(k 6 10 0x67839593444c9074ae0263f707251398a690a7813edc0a2392046243d2c844829e93c444f31072b0860ac100e07c8a2e843522c6d8395c285b682ff2b92a24a1074f4d47))
(br 87
(br 227
(k 7 12 0xa94a880288a382f8db34b205150718ab2539204be8a8e291c1c522b837c5de7a0a83074711112220620a60aca383a1806c8c1c6989c1c3c40d8387c180e1e8786486b201c7a973eb12e0e4606c9ca20d83df828a958c9b103a2e1e2c4148db7f83b7441ee00edb5170f01b3ea0edb11d0707fd12c43dc1d4408cf60eff122b87f0715274d)
(br 207
(br 154
(k 6 8 0x260f62448da39ce4d2c8fa4d6d0163f6cb2c8289305394302ca3a18383dd30743dc47f4d15)
(k 8 13 0x14cda24210f4076d88e8391b5f150715b6e89015833697a8d14304c543ccd2bc2636be0e56038be04c7dc0e171d4501d07cd0be982fd2282f3590f4144c1c1be2a39b56ff05516374550c6e3ee3a1ee238806cbdf17441c0feafc1ce207831076ed3f50e21e7fa31a246f8a9fe85d223f60fe81a0a8759fa87f6df01da6e150eb0fec156efc73fd00f3b7f318fdc181da0a5b5070fc50099083d8838da8471f76f1589d8c61a1e0529da0e18ed66d245594740b0c60715db2c4b1c71a20e891b1eb25c9263d88e831d886dfac328e90adde3f71f70f6d4d))
(k 8 12 0x237e56ae108ad5a1fb87a3eb011e94f571054339084711089afe538a01d0f2fb8a186d4d293240fe3049596f688980a268681aa20784d1f71d719703c4d891388958a802888a72460c4958290220a0eaca1ba95b6e5b802a18fb8e87b8889690e3162b6d60a6a3849850a7240a73e14ac6795b88148ff81dc4052b02a56da0ac1472c5692f500ed15071580450c2907451f704e7e22ee233dec2931a4817152700d177f03ef36c7629a3a3f8712b214710539430fe9a0d147074326958ae08175701b1157390589ff99e6ea50714c88af14b51f84d852b15515ed)))
(br 207
(br 67
(br 160
(k 8 13 0x78fbef8632504c3f37eb0fcc25ced425ee3efbe05d1c05a3898a4dc3c75c40b0f5863472187b042487d51c529e13d52e7f31a38c64f54ba188649291d9b2c4608ea7fa1ee31d89280f291707fa66c11b04f47a10492915b906e3186c1bcf6d4703cc7293184f4713150b4ef2c44a0678b9e36032663604c54b1c527e7979bf59a20ae1ec6da09a787fa18c3ed45e609ee9da7fa2f3251d1f70711c470f582f35ab28e88f8205e68e269e4a11db447c11b89)
(k 7 11 0x8e03c1ca724070fc452632501c01d1cbc03a3832861e2179f9ac803a39bd6e983202a323abe210c263a21da81d430b28e263efbe03a862947370f711a61f77507abd122389e624303da61315072b))
(br 47
(k 8 12 0x42070551c0560c1ca7242280e0ff4dda0f9ba70629f4eb40397e98c470c80b47130550f7c6e1ee2448adb7af11c4f3111d0c132fc823d3e984c141102d1e0c541cac18a5211c7dc47cd630f7110c3d62387b049e09eb228e08a18869207c80868ecb6a3eec61e3b3611c6e240b02782058e88e7ea1828e17b63986696c436ccdb413c11b0523a2389a48069da96f4098d85e9c5762c38e2570b0f074d)
(k 7 9 0xa6fb6a19c831c1c953409d682a784203c4f13c7e534855a538a00a0efa1483a1e8787a0a0742c973d5943713053609e3982fe059b46383a794816869a078440f13013774d893247de64a7992e13d1072b15)))
(k 6 10 0xa94a88470f01c52b39206c1db603878155134c1b0cd7d5b61e20f075910eb4acc93044e5110c8e3d7ce139fae5c430e60e36b046c0345c1c3d1dfc0bda86c4e0362b2a9107294d)))))
(br 179
(br 127
(k 7 9 0xbd430b12dbd05a1e7a2a01e7a2a15d0c07cde49c5141479087260a289d86f4301a696f7f0172d9503ee1e17913b0104301d101e03362769dab9381ea1ab88703407acb4d2a6e28035343c26969dde85a7a0b81f6a3f511519)
(br 167
(br 201
(k 7 10 0x1ac6283ea1da348c540fa96c3ba521010f3f32b427a8933e76a110ae3a469a0023f24211d362c218c8aea521230422a074cc04440093ca879282a2d4ec0426e28546400f6acb8a062220dad010071d06f5071d0db503b8eb511152117)
(k 8 12 0x1fcc743c8c119f986800484744e1e11cd4210d4d25003a20c9769ac2492ba8064548e66ea066ea7e61a836a3a84f72eb02a324ef230f0ea0ca4ef8d230f3f33b35c210cba88e1b5bcae01238f780b1e8a8048e6a1e064dad11248c4ed334d31411b7792a6611b68a81dcfa9080879f992ae8b51903c511474c1e3200939d83d288a87602006b7c681a0a7a1a8ae1b5a020353b41d28da80217a8bb47444548415192517))
(k 7 11 0x211242ea68ca385d4d0ba18a0b485083899e8aeda438a0072102a28ed6c12411501f79716d1cba0e578ba2e828ba120e03a2c347841ed52336421751409104157d40fb8382284daa56dc8b488795f5950f434d88b434d2701)))
(br 99
(br 119
(k 8 13 0x729ce124a2a0247a2a16b9c9da0245a4a3fef224c7bc209759a8130916868280ed7969271c86ae38e7851ef104126a09a7e30a130d15190467e610428a0af59ec24bac1f71348c660fea143e4340064c33a75d10baa82d2105a6c7313900742919740a7342a0e13920620a4fee141c8c18c280e22120c73102bf786affade204c3c75d75340a7445da134d034ba1e0f7541a2e06bfe80d770be584d29d72d2521)
(br 127
(k 7 12 0x2cc9837a778758fb266e24c444e498d808051b064340693bc33139324cdde0b4653be5ce45424d0e5c378680ae71342c26bea18d34b2604e9afa5e822860b2e6e0f41e875878b5e4c051fb81d62307cc9cb81a10ae6166f02c9806a6b985a0687c8cc3c0b2e364b80d376f27017f049cb8d8a90c428d8346409a1b7a5224885290b52d684d7d433757)
(br 167
(k 8 12 0x15c7b457650ca2f4e03ddc36086367a47266e49a5c0c8327e6661a119b450c2926329b4fec8f0c02c99262150c2842498292742460638f7a2779e86998d82e608ccda362b8f4140768e8db0edbd01ab27a42134d4231b192515037869e8d81a01b267a1a247266265ab8d8282911138111ed328340f933d05c49b7981432c8e4d34123605c1c06b78887bf9b9261b1dc3407c30feea0f2505c0e9e8363786ab87bf783af0988930d5703406d6a779ee587f09d7210124cde03cfa5eac8acb849c7b92646174325c973f724d3bc54f49310cfd44bde843933d333139)
(k 4 6 0x10c8224cc402cfde5c5d933d01))))
(br 91
(br 127
(br 203
(k 7 14 0x14e9de1bb28325f137ea8219b9e81b044dc1d1e4c269e53c0227781e2f1651bc8fbe23c99bc77819df07602367d600eb22c8844dd4e009d8f683239d501bc68bc47dcef2e294ddbcaf6d89b2e6f471d8a20ca7eabd3f7cbac371d81baf0dc1d1c269c8653e14010653c004de5c03cdc05bdfc0dd7819a51481b3720934441343cdc4d1b0107470d)
(k 8 14 0x111ed053ecb86f1be96164dfc1788a39b8194d08a6e538a1fc7ade0ed0c9c379f887d46c0d82b241bac87a0a56714501045a38889892274d0ca782947d8504da56f0d937f038c98f68e2de228e6e14e2836270ec7d42b1c64c053b450ec134ddfe4c593d6f011e414ae739072ea6a38053c940651d3c12e0dc9bea68931758353415fc2286c64cd81c3c451cdc7381903c741e95340d9b94e293607a0a0e49806a4ded2a0e8e0450b260fe85fede1afe1e6e08b2401f245676b201f453449e88c90745051b0370513d468af687583c40d1b4d7f27010f9))
(k 8 13 0x64811f247b43e56c1c4ce5574820f69140ccad3421c502133951580ae8016f01e0e2eb01e0e2e8a178420c6141a720e66823e607ab4294d09a42270ac6438e9b6422e9978832272b0e2422711c3019df12a430a7e6663563dc1da086342779ac77ef9aa294af7cfac0111bbf7a1377c17eef876838b8459f5d3a4c2541ce67d614c387a2fd4fa8561da2fbf3fe0ecfec10a7e8a77e149574930009e87881380c598e58429fa1e8a7177c07680ed2eb42a77ea87ff263ea34db1ed0f41da5d604fb6422e14c2efe189de1ed1f46f3eb39c1da3dfaa1c8677c218533414f))
(br 83
(br 203
(br 127
(k 7 12 0x590d0101501850a22a17f9649a021a0560e3798fcc1e4d2d15493b086ae1681eac95a88a8c88e570071f906968a9c85200643c1d36f47b4afe0499683889ea382bbd6085d6418e5277e7a8616803c4b564294d4701a9afe3602b8d1ebf8387f1e968933db101c0a51cfe3d0f92d1b110f0137)
(k 8 13 0x32a2b42ae9040d1c842ca844857458914840441d1ce5053c4d0feb20211d641303ca8a800e3d61e4574d649a0236763693c4d151904400e7a22918d116b40407befec40f7c9a9d141a9e4204f5111b312b40eb883a221e7a1341c1e86d621e22fe0bcc1c9a124110f073d1169adac101c03ac84f3734d1b162221758bcdc43c051cdc179839bee20d0f56a13d1d343d210f2da01f7c796db5438b13c9a07a0f8e2a2c41c03cfcec5e50e54430bd79313510c8e797f91392d))
(br 219
(br 119
(k 6 9 0x5a42025e415190b4847bc1c23de12f2150c848afc9bf5a22ca5acb41c47e5223de12428a15a47cf2d022ae1341d1d0411e539)
(br 127
(k 7 14 0xe256111f13c8a804ec6f9759b83bbd10cf400f8f90fca7796cbd1ef3b2b1500f41d0cac1ae4cf446fcdc25cac116fc6c44dc05ec29454026b03f27a01833b015879e8a9c8933d0094a435701e028e6e3f65f)
(k 7 12 0xa82b150f3d368363b04e3ca16547e51691212bc2b5b2090a0789cad74dc04508121e4a43cec540f7909be6e048df290f3b0125c93110117f1506c37d8d879e81e9bdf86e078d97580a280200a2808c9809b9aa10cdc2b7e72dda06d0e3ded50de4d4e7fa7ea5a8388094b04bcc0d9c872079d8a87637012502a76089bbb8fd826a38d86445a39b867bfa187a1f915396d2d)))
(br 167
(br 119
(k 5 9 0x1ae097909a2a320f7a2c31c3d14639e9fd815131ef110240f03cbaf8409150d2108e622139)
(br 105
(k 5 9 0xf22eb391422a0f22a320a9c8fc83c8a8c8dd3be5437008476fa19cc5875151b87543392b)
(k 8 12 0x931fd820531bbe7a8e6e0877c1e8eb044d07cfa9d8a89a270f44e765380f06c6ef80d8d933703d11090f6b484040c88454025f834e45fd380f119307a021ea3869b81bc988e1f687bd1a03c9bf868082b8f78bd39fe9fa8a2084e55c26bf82f5c4a6b55c21d88432fd71391fc07839eb051cdc608339ab210d681ebbd179945829a4a84287e47c43fd1d3b1c95842221e2a03cf4363b0e28e7f08b6f10f49afa8470f1f10560d31c443cf40443cf6b4dc1e8683d8d1100d173dad21011fb)))
(k 8 13 0x2ad301a02cf0dbf8010dcac1505c047ed7c574010adb4243900bd6a69084235855d03e6f20ac54640d1937e11068f782baf5a1c324555efc7bc1a3f242129e01a2a794f09a02362184ef17a3def61fb493041f9571e982f24e2a2681f7072c9346c04ec512781e97f83d593b2b151901fb3b01b7e7a2a7237c7bd262fcac075c988f7e22499fe9fa800958fe237e2eb7b31c03404f4139e87b9a528043dfe0c49bfa682957ad1fb37e5))))
(br 119
(k 7 11 0x2d0b5351c1344c2c540ec0f4f3105de2f642b4fed7482261d9244a9a15a1efb1d512607f0948684d679f69c4ecb4846b2884a50a3a6922e1209080da1151904d4723134b44d086ed04208895a43c22b62c7f63f3209a94a11e539)
(br 127
(k 6 11 0x1a5069b8721cf7e160d374703426b2a54a52b069b8a20b65c54e55c472b80781c5e51596509a93820679c1b9783150e14d7f0e72b590fe1e4f54d1b013b)
(k 8 13 0x51f24ba0072401d1c3dc48c210e41cb1af057bd394101ade8a8c8566eba3e600a5c1643c6c508d8a858433915a721cc1a88ad350a92e0c8f3062ce89a9cde8b22101310790b1515e3602760383d821cb68041100f23396f701e1ed7f0369a070ec22de629154f33ed01d8780908dddc03d443ff4d054213ff4fd0e65c7d46baf14e8ab8323902f307269b8e60c58a18a161a680ea1151b1ce09b6134d4642fc6a9a1626d09b8e5b4b102c65a6964dc03b7564974d3b1b01472d))))))))
(br 173
(br 167
(br 203
(br 146
(k 6 10 0x1f80c6fdfdbf0c12cfb49e6837f231344e9e90d983a8280e6201dfc0a42978a00a8665d3014bcda8e04f123791c2d371755502e0b82ec88544118b8d31d714d15)
(br 136
(k 7 12 0xb3b503b37b53504a259da784766160f78068ea7ce83d9d0032e6f660a124deae1252cca9d01b494b231d150d6428b23f9058b23f95f74b1d00e59c55165274fa0b06baa1186a59e80d590590d4b150932223b316646737a017f)
(k 8 14 0x25474ea07f22eb8635c747f9123002aaa1da39e9fe345d25054d67414468ba4a8e0c100c68951c3c4d6de1d41eccdd1401b3a8e2211c1c3aa1aa8a8754715b3a0ff8aaea962a7601ef402c3c41c04494f4151cdc371f82a0fedfedebd6055be34219e897437f3fc30bd077f0150cb31f8a919ca48079502ab205490921e60ddfc1cbfb7872977e1e5d40ff3a0a0f2a0e5640a92dfebd60a8141ea39b8156f398d2140e4a4077f95043290a5fce5243ccfc45134d3508477f05410fe0a01dfd7ecff65460882c1590fc153c436a38788a115b349231b)))
(br 211
(br 99
(k 7 9 0x2691acc190b0342ede2f4a20d809fe800ca9a979889de014e567aa0141b011c9a868ba124011b9517691c99e81ead537800918d8bb49326ae0a81a0682939aa42b5429093fb05fe461b32394f)
(br 75
(k 8 11 0xc858fd9b5fc1b06c32da0969a323a01684864dc11542541f9c44bd1c03bf81fb144bcc4420a288c452578a0bc44512b07ada0de0944550964705bf2f950ad4fbe08bd15dc110fec119f76d5d166014f5b4bd43290864742582e080ff53c46d24bc8c54058283d056d09cc705908160598e7ee7a0bbe0ef7e0a0441754a1df1ef11412cfdce7bf05230d1e4214d02c0bc70524e635a6398e7a4b053b4f)
(br 115
(k 6 11 0x76db57f00a9eb69a83e8fd9a8fedf20026afeda03db16febe3aa06a02623fab96a2c8be27f317fb779fe8015779a8fd82ada7a4fdf23)
(k 8 12 0xdf00123ca8db68720e4762b5a1b46c729abe205636720ef04a16d1525479131257421454f1ef1824680ef85ab76869fa802590368e9ada6e0831562a3fc6ed4490ef45c6ba3881ea920272f950e5447bc064ac79951ef75e30192b1dbaae85e15008e4134e40a560bdbfc4d029fecaea8de18179d9a83ea7a8377a9baa0ac3fe4a977898159503c49e152ef03c5c2fa921a0e40b4d086720867fb2a360baa4c9fc4d1503d154908e7ac113050d5f10423a0aa6442260eed44f0f1490393fd951b65234b))))
(br 219
(k 8 12 0x8ef125322f233b355c62484937feaaf592f1a4672144ad9e25704052f2303d405005bbc6539d5065cf12b822f23d56ff5eb21439657187f0a9791c68c1470be5c65cf25c8ed46c08f4237b5cf0646e358910f37509c7e648879899c80f31fb1b0de378c608108f78e44d3c278989e525eebd616ce40216ce7049f1a09e5d6279f98f58d6024fd49e7e6cd0446cbd6d515bc05e991313d24e48c1b22a9228eb879862850044ef6d0f3cf003ae10dfc931507f59410195231b3f)
(br 115
(k 8 12 0x9e2c3ec57c6085241f5170bd46d372da2da837710dd15dc248043a2e3f8509e9aef86b8d9fc99fe8019725982ae05cdc8a1b3d3f5132071500b357d0e5640c858332e0efeda0b8e53c8c01e60737450dc371d288bda817455d0840a80fa6211d3905d143fc992a3fbdf095077f6d1b230f90da6a183a62f545b5114ba07ecda8b6ab6229c4ef3a183a6260aa485e60093c5c1703daa2860ef9fe8057f6d1b232eb)
(k 6 10 0x2e01e548c6c374c82e2875d2a46360248a5c62052372a7a72719c6b60d78e74057652417a49d86093f4c2b991305ebf60f1493906ae59fe857ce19951b234b)))))
(br 175
(br 107
(br 120
(br 70
(k 7 12 0x392649d4ef3b2365046723b1f901d6a2a99b52461a0163f265bf0077b0fe48efc35cc3503d52f2a4b86a5f0be46a47aa9d64e8fc84e87da7d823dd08c3c46c7bcd0d310a23fe08f5d54b720876a46417c839e40386af21ea16c159a1b5206b8a18230d2fc230db517b7e0d250c72a5f05f2aa0752e118951e545ebe3a98fb5f707bcca03defc1ef5eb0ddd01a4a357109)
(k 8 13 0x10c33118c8a5232de6879315cc6c11eb8cac80388e577497712fcbf8d5aad8285ecc98d68662de6838eb8cac84bb89ec7bcb55b050c6b63fc0d47bc43019a94f11529e31f6bee714ef952745f2129caf82f78dec7bc4af197e74b63893a065c4d53bc4335f34051b1fb1ae27ea788d9af9b7e461b4207a81284cc843050653f75f9284d4864340d64a6409a9046b2327602404124a995230d3d1b012463d01ab2ca5f28e0994759650e44b8f7a7414c41d35c130eb5c8d6464472fb84fba06566a4e28617c8234fd46ad44a1a0be423ecb8ea63ed7dc0be47e47bc462f494377425710977))
(k 8 13 0x2f92a8441b38a1a380403e298a016500c98884971674d4219c95a024e87d654e9c8073fdb2809a938a9791084e245e46c042c072620f920661b6a112765505fc0442403cc98bc8841108b1e83bc98811550c47a19a90f411afd9a8ea623a99b8a19c8510eb324c898398882438a17c70c06e548d0feaf86918bfb5036356c046081c1ed4f12ad0942863644add555482d91a1a7a1d60f7ba710d83070bf9201bbb1a25551f13542d9e87589d0f536c970eb07bd3b7e1b069e2620c6a403656a5223602114705))
(k 8 13 0x1043f809f8823fc3023598500227abd6463da8e3f092501e211c7d4fe9f623853304c92d6898663f23039313341073af58685491bc9327ee6a4a129e06d47b53711c6e9f60a14f143150ae3d058390d655a3f93d8a3b80b4383151fc1a8d5aa38fe8ff0a4639c4408d83523a08a7af60378427422548c4a91afb8be4c91ee9160c1c546787f0d45b5044a9b53722c22d506bd81f592ea8dd150d23470903d4651bef8ca3f3300f6e4922831c6caf1bd821b64bac8a2199a4bb84310ee842fe0b29e3a6b709b5c218681adfbb0643c40a09491523412f9))
(br 179
(br 115
(k 8 12 0x199325d049e851217f0545b010a5525ea4c8b6ddebe8a0cd3ec01410827a20bf9fd882dde0da3f28b5b07d4fc4165b5082da1fc04bd408482a907950425292660842c21072680082908ca312dcf456a4748c6c2eb7a8bab20257c17c95157674153f9f8311b4944d05211525f5e9880d83e481b07a900e5eb32114bd466827a2a2686436a690bf919a820b2e185f2f71be3ee37c742e5fcd22daad816db484141947535fc5e9897a03934e2da161c6dcba41026b295073d15232f9)
(br 120
(k 8 12 0x1059a2080f12f717cd36f1b55b59096f65b4d032b24d049b51d410be5ee0fb9ed9a7e2f87ded56c3f07ded4827e27fe0165ee7e1ec75047b4b0225f2f7114bf6a07dcbdd9a7eb7962081f72f70bf9a7e104149b6ab736188f5aa1ef618be2fe6835257b3f17c7eb61201c9a01ce2a91f71525dad74d651d16e826ba697c6ce49ae9a26b28ede80fbd49c40497aa0db80ea1d4838072f5993d00d8483e488f3216d5c650b4d6d23)
(k 6 10 0xa90470a9ada1614a590c4bfd423a9a13d44291d0a6b6bf83de2304d4eb0897b82205c7536d56c1412c645b569885dbd36908281ec7485040ea38461b194230dcd4b4d7fc5)))
(br 191
(br 134
(k 5 9 0x5471080e2a0443989d7cc46c8959abe04e08a839598a608a8425ee0b715c1238d41)
(br 188
(k 6 9 0x60958155f1b46d2f8a93dfec2417abfda0817c34682797c1d54564aba3044a8e21958d56d6093c143d058bd44107df7c129e5f1523)
(k 8 13 0x8610cbd582b62180e2b15090444e118de342f51992ae86e7b2470cb723084211dc9d7acbdc7b0842a471a8204e429ec50274a8aded040abd8dd745d6e899152b238d02ab609b50241515d3d74942b26c542b0acba2a5da0ad0d8a548a8c8070906f1a0f892ae88661af58f71a824e7a3d61b5741072c54412b7b02f3076c8c10f11b2b230608d918860710cac43038a97582ac90440e561f2b615803d4a3a645426d4051dcac054f411c3c454fac8c6e1204486561b828df23155d25d3)))
(br 211
(k 7 9 0x1aa2a12159fc6d1337cdf4fb0905c05edbaae847090ad2c752faeaf8e18121b62c432b5d372dd3210c263a1aa5e63aba9a238b213c243456a41104c0b5e8867ea3b92c26beadb1d4d2b23)
(br 71
(k 7 10 0xba222093c2bc50745d64fb35c3a96256dc191d410da5d6ba2af63700d151fc0d155f71fcd30743cc557d415e2805a68e8aedaf88417f09a225610c54432b3f51ae2a20bf8434f3265dcad7d4a903aff23b62a474560aa1ee9f8843c11fa80a86e0afa81236afb8262b2cdfc13155f52b4112bdb6f92eb23)
(k 8 11 0xd0777c8c37cf5826d473703d473d9b8a91d488575e10cac2a2646bd62084d475d0bac0b87cafad8ba5f0cc197f066bc75ec1d11c0ca68ebf85610bfd78159907981a1593c7acbe54e097583f559089f88991b7c86d3ff049041599ae8432b6289601bbb7e122a02a1a82057352c368a93c247bc04a39bbd821959fc2576930260997b8b2bee0eed8a8bd112189ebee074476cac1d01f69e7e3bbbe3f97a2f599a09bf3d150d238d)))))))
(br 158
(br 159
(br 136
(br 172
(k 8 12 0x1661feb606e1ff661234c78d62ce148c37d9ad80557e51ade9e61b4c78b80972a4e5ea7a6d045dfb3011b0269e3d23cbdc4e07c80fbb122e1ba811636cc048f0099bf81171da41422808169f664aba0f59ab233dd412aeb3c4c2e0a0d879780d9e9b6cc1e85824049e85e049e91b28da25824f47e4540ee2cded31e07681625b9d984a1f72d83fc0ff4b97514246f9da5c755d050163)
(k 7 10 0x1361e0a1a66d3c07cd808960ec8b4f05692f04e9e0d662154f8f1d55e15efe1f36459380eb92a056cc4f008492b7a3fe0088c68b889e3c755b95fa2274f73444e3fe1608b0b754f0bc0bc2c953c143d02c9b1f923478a8982613e6c5e160166c0126c7e48d1e2a0c4bd44b2f75a95d))
(br 120
(br 162
(k 5 7 0x1c8960a2dc6c3a8982833b7028cae8f20f466dc9c1b1668a0a3907)
(br 117
(k 6 11 0x3b5916f522283c182e93ba942395c84d84ea47566dc171bd141cf450b7a7805e6cf6a40405d0a76c64b2f)
(br 207
(k 7 10 0x1c80e014cebae7419007093d15c760352c6398260a0d477c207ececbc6a4b73c8146472961652c2ca5d08e42adb9e4642f101c74074f06a122ca59e8124b9a8b74762b98b34203529d602c0463259a8aa0bcd6dc5518c966af2321c4125b81c5a97c2acb18190bc46d652cec25cd8bc59cd8734b1b073965)
(k 7 11 0x26c2f0bc7ff944dd48964e3a1c87a79a926c960a0e2388e02574f4d40582aae9e9abc8c83d0f566dc2c9e8383da9013b12ce4e5198261d95c1d8c0907aa5828094b04547077304b351d5b805a59abc8c80380eb3ca0fb84b1807594b3b01d594b39650fb))))
(br 112
(k 7 10 0x4b5518d1414630de6a0b4b08b0b2aa582836d24e025bcba04a2c1ac58581be56f4b0768094b076a7d48285641225828394205551b0240dc1f280795395a4960b528e0bc6c599cc1e3182a2845b30b21e7622828d8380d83ad2c07578158cec15a28073d1b6f277f)
(k 7 10 0x271cb20e82baa383d12da40f4ad66dc0da5896d20a8e1a4960a00a1a9672f20ba4e9e390633482a280a368e09cbdfc1cc400fb2f1d597501e3a0a315741a574f49e160969e014949b358f5d03b41e85e4690d21ef2ff0758386d8c6541e8422f748325b716e5fe71791a431929b40a5fe57070b47a9))))
(br 175
(br 131
(k 8 11 0x25904116160a429ec526c3204632b2054b2e40a12119f413c86ecb2160987eb2032b21ff6e088284ae813591241959b704c141e8983d13cd06542b20c8290a080aa12544b36d3c423cd730479a05878a7e8d87a1edd8960b3608cf4131f8284838a82375548a17f0242c7f3aac8e10903e20eb70849183a89b999612ba0a220980caac1996dc06cb2094f108ccb9ae60e07e48c04ecaa81c7311051547)
(br 107
(br 181
(k 7 12 0x7d6d70c0f6ff03179109c80b8a470aa0707bc8080ed64079418884bfc00918f682d7b80ed640794c303147c3af51ca46660a7eabea062f22139284638a4712a0e1959a43762753ac3f208c740ecab204662730d0515db051038280e2b6a0082c2f84723758d08ed4141d48e3407b515cd06cb182b7f86be17d047d44a87223c6baad4140d15236ff5b)
(k 8 15 0xa82b4254a38c5a12a51c1109e0a43b31623854508a84c9c07f975b20201d94008461a3cb2d75a798be3d02c184db22a004ca38868aa3d4848b22a82806a78290806a78282a87b84c3bb28e2547b060341f60e25e0c9fb20a2b5203a0a2a13273103fc039c9fc1c8f79bb20abe0680a0f04c1f520ff98d24ec4f39230aa2a6684c02c57657ea42ed17c14840936415241cdbfd7c3c966c0a833a91d7119439e303b35b52d594429de199821194131d1551c54ec8c3fc0ca7e676660cc3ec1d97e918265595255d19))
(br 127
(k 8 13 0x156e8e590123908bce34859b828691a5d564370f494c605b482a388876370dca91744619979ba8a97ed5bb1cea9e213aa43c46d64046c608d8e0c6cec0da3d4849a3b48fcdc3c0456c3de36458479337691fcfc140454a7e9533619008f1a463603cdb19d85d135488eea066463d4f1b71959079190755906de4a91ed233b63090121f93d05e9d9a9521a4606cf45a86cb897df3b5b16c7b40660d3676038051c7bd8c4f3f0515)
(k 7 12 0x18a1420b522c814451c08a62fe189651e3c47002a1005651cd41da38582ff3b7f853300aba97004fe2ea38f6b481764dfe3c3d02dfc04fc0b0a88f0e31e7e2762ea28e40ca391e1e22c05ef98c78292ce8085777c1425094bc47bc2e998967405c7a0a62191431e4713c36902e999a9f98e4048382104c1d7e3c117271e0a095d253f4f))))
(br 179
(br 115
(br 131
(k 6 10 0x1216c5116160075f732705be80e1196d7414843eed9148b0db36fa16fe2d83a193d2f43225c8cb63a9616c8c3548d3f46d73650b15)
(br 71
(k 7 12 0x16976fde80b5ef6f80809498e81216038c9e8425486d73212a46d21cb0b03da9150f48474210a8cb7c8479742a010b002163e8ea58091d3d2104616c502c546594024f4c58a5e821090163cf4962a0bfc2c621165fe160aff3a08474320047a42621f7adc19aebf780b21cb7f3f)
(k 8 11 0x2a41c8c2e0f6a4198583e426afda3c474857437c1242ca066d56c0f3ef0096521084325fa5d6dcd4202801d90ba7a2642193ef16a3a7f60e4e80202c68053d00daad83d730853d594086d44bb9c6adb77807ad85ed4ba7f7368a0a6bc21002f69ee138780280908a6a66c3657d2c38d6ed401486a5ec7452a21be7b420c45414322d56c8a4a82dcaa8e18d602ec8651fb849ffaf97b8251fb8492e96f6054bfc0eca97cbdc6d9b0023d25a12321071b)))
(br 127
(k 7 15 0x11c4d15004049e8a938138380eb223a6808a207a1f907d8b2036ab62d654b3861991838a8d9d812a360e26de8e8f41f8da88a82d41c08da88c3e6d140466ca21e15d1c1c6c041407e9aa22a3228802f201c1f6846ae1f36028e01d642383c184a8d83a880507057b5179b0115a9)
(k 8 13 0xbd04b655114e0e04b9814f4840eb682ea7b9c471856d0b548a415c710b6d4d016da5d016dbb20a228e16da55217a3b4d7f29c508e32b74d82eacdba883f5d027b8672e46bb7a3a1cd1ce1174cc1197b5c6ba3a16da514d01dbb604859b28a2680b4702c18e83b2ba582c15dcc6c1da095f3140a3b7a268b60a0120a1da2fcd935ec1703fd7f35445f0273423858360db98255c8c1b456d05bb516f7c6c16fa60c17d6fa4166ca76d95c3b45b093d0715)))
(br 191
(k 8 12 0x742782ae9c40a8381644c157554cc27ae800a39bb88d60f0591b3b07f1b0f37010e53f0c3901f341e6b05674004af0cba6e66de07137472900d9b82a3888710f18636375922c7f3705016929c14cd81ed4150557c2429055541fecc845f150be2a520e4600982a79081fe27d89cc5f1b0b6be122a0e8201d1c01df5fd8a26c151c36ac9be090500a3a3de0121e20e26c1c7bdecbb1d40fbe462b1a109d4150dc4f2fd9b768be1e20e4aba02a520a9fb8e811d381e14d387b6aff63ab611d1a25755d712f9)
(k 7 11 0x544d440e82a564e11c44435e028829a17d7a8242a23662805b6a6a386e5f10f4be21f20556c6e5d60a4dccdbe409a2fd235f12f10a26e5d60568e158a8f78dcccd4a900b4d470169a2b151ef11c05a68a8fadec0a9583a9a4623884de342906c44c31ba884f0b0661d1ffbd4d255d)))))
(br 168
(br 167
(br 136
(br 99
(k 7 9 0xea0dc1c1371330e24aba1ae4b6a1f64ca18504c227d0f3c31b0021eb503cc00878d998ba03c54027a07ab92b183a4f0dd5c2bc3e46c6e13c147a4aba03b474378d8355c9f6a09e1a1f218e9e1a0f5257717)
(br 179
(k 7 11 0x547f0ade8b115c145c040221e023df8601211068df180fd8151fb0d0f313d46ed45c0ff16bc62f72f12d407ec3ced4351e2f62b608858c78a8fd8058882b142a7b3a0d817017ae172f17d8f04e2e09162b670e187808192bda84d37f97f96a2ff07ac95dff14048090f32ff5fda859b18f1565)
(k 8 16 0x100644220fd82a9e008470c8f3703ec226287ec0982a7c7ce9284f3f888017f0a978805eb4eed47f058ad2505c058bb7b93ced4fb40a89bb978b28156f90227da778d0eed70c7f37022be20a8047bc01376f00b4f478283d0738e285674cc12bbb0c3605d881602c0b270eba879be8eecf01f863623cfe154ef4291e27620e3742c017f078250b005fcbb42622960261ece928287aea5886c070afbe2e5e20daddaa440b90f623f71e37ec4df098b22e5e25b07a0b059d0270f0ffbe2eee0598e0b7fb13711b3)))
(br 146
(k 7 11 0x7ecb1efa575084783eb91e372d8b988914d02763e0dfc912b4d0742e0a620ba2e5631f2d2e28b31718c3c730c62fb20b83f9d9630f0505c0947fc5c745a9745c6c2ddaa3c1b3f634d15)
(br 121
(k 6 9 0x31b32b8de00e3786520b84bb107317f05e528e8b8b3172703f25070fc5c6c10a660f64cfc6c1f0c15d642da586e89662e259872a8f07b103d27e305e198ee98b33d27177115)
(br 176
(k 7 10 0x2f4141d9666e2e0e3713d1c6e20aea5995e5a82b18b80d68fa110596f01a107422318082bf87d07e1e027a0be08c34e9292cc676318ac319788c6b6318c7633b1e031e33ef2c56d2c25d8ce86836631745797173f0515)
(k 8 13 0x599e9220257ad0910107027b6378095c45fcb30b33d619b8b24d3958c3d03d95832c8fd89ae5336f3b1a23de2bd987a7e0a02004fc3f02ebad3cc33c7bc7e03062476c05e180f6f059f80d083305c23676207883787808380be511c3377f0c76a3184d011983ca8179d899958c12dda9a213078c33307683ca809b53fa109d4bdb2744bb50d158c6079897db175d12fba13b53f05151b)))))
(br 175
(k 8 12 0x6287f853312602313fb487f2a8fe16027e0c82adf1886408c792ce819216903271089f983211064260e4a393f4f0131509214135a1fd5b8a1c4127d3f155d007afe783a097c83262c385fad54b1817decb7ae5d1509eb5c40aa1e0a00b9cd82462222f8fe1ee6281b5f0cabe0de1014c4998f1513074b036020d90c7320e1f4a338a7f07177026844c574c8ab5336139546c631915e5)
(br 179
(br 127
(k 7 11 0x15c148527a360a13d291b7f0115cfe5080d57a519c517c0c8687bc19652f10641b32afe180db2865cc3f051360abd0fd8c74d0c75fd9990cb286ab8de0706e840a193d036190cc3de0cb297881d6b76a198023de00b28664ef005970cb72a0198f3058f7832ca5e201ff62ba0eb5b8f3b15)
(br 115
(k 8 12 0xb832c99f993ed7402a4d1e4792825b287adabd8b64b2544f1e5ee23dfc9ee478ca640a83d157f98fa93fbb117412398158f19064fec0ff1539abe12f601ff1f620b3631e5ee0623f63fb37c78a90ff097b9d00b638a989fcfcd40157dc6cd0bd4e30b52bd83f02908962b523a17c1f2b64a97d2c07a2abeb79a05c3e4650febfaa974b1324a12f60e50948d9aa12d5a2985c303b50a1fded74b10543d52d9412fd2bf163bf960a273f96256afb7c97b80e37c16b41729b55b2f9)
(k 7 14 0xe42038887e114d548ca062fdb5ab6188841406a585907297fc509658adda8120387ed7a3eb3db0cbd42a778340f72c73b5952e542901c0a03b70c5d5b0f2f70293641d3ec070ff328356f34990091d3d15e640929077b5f1f4295b132be1f53441d837b093540ed831e9324d1f524c1dae92f75d3f15)))
(k 7 13 0x2ba2054c45c110290f90492c8204815db853eb2f102e112f10acbad6ed4410ae1239087140b8a9f5978822b6be149070c6c2b0864448bfc380c6cdfcc3c5870fe2bc50aace886e0a8f43de7b1bc686e6ad502a1da1ea2e1864b664f115d))))
(br 178
(br 179
(br 114
(k 6 8 0x17cbe407434be369a1364d2f97f295483d2d0b41f34a83ae26aea1523a9ea31051b45f211e660e3e60e80d65572d7f21)
(k 8 13 0x10af443045071f316909e803414138fc8de1a76867a03e663d48680f2707e41ba20a07586f1f30d3b43bde50ec867d05e622a685e418d48640c82d2c22979882a1c18f6014845285a1803be9090dfc7cc2a54af27613415ff95a41f32c4b4276c4b452a97904e1901fe4ee3ca0ed964e078c968b7190c4161882d482297a8fb938f9a19ec7809c3b44ba58283fd50fc74095f31bd3685204f6aa1028f983807270906baa96274b7625a7a420262288828be41c47908f9811b12d05f21bd05f34a056d4d7fb3))
(br 167
(br 203
(br 136
(k 7 11 0x18a62b7b82e714f33b81ca5be95c2bbfe28e80b9708b313525cfc79093223fa57f390fc1ea12c143f3197b30620a7fc5bd006a5bf8fce44bc50172e058d6740deaa4cfeccf40d092963fcb0fc1e63b1c87a0b29eff6c7740b08ab15f9a16283f2f101f84c44b05754f)
(k 8 13 0x1ebf81e9b8059bce82bfa2848d8bf8d83d7f190fa0b805b1071b2f465fd3414a92fe6e06f3d79e512a0ff6c796f911b7f03f5ebc8a53d116f5fd26d4e4a4005dea7516cc140b189f48f0583dc705d985fedf626efe2207fe7605e50fa166f1d97aae498110f14b78290d9d3d0f41261e786367e850ed3707a1ea28287a0b2a14f3399eb78293d490df17dcbbd26de7a1e6e12e0c0d508050706989e8cc7862189f80cde98814f29b8fcf5bc3d0c87a6a1d86414197f00db11f3e54b3943))
(br 219
(k 6 11 0x1dde87ed5c125141e7ac11fdb4e408a3f5433fd3d8f0774558bc88a0587b1a0fb1214f073c61083d82360570290bfaa781e6bd13c84221f62961b41e6cf1b3f)
(k 8 15 0x7d46c07f81a654f09e32028cafe423b9b6209dd41fec109c11b10d8e9629fc6019b509d4f5eb13cfc5dc3407cc3deee1e1e7c61b2eb4b00897a9e8bac40441472fe7fa5883e7c602e6eee8a7ea0439b6208f18088edeb04489b8c72da76346b621f305bdfb1b53d450ff042720f9d8b8c1f3454f3141d305346d2903bc61b16a3a8a02db41445fc3f0451f3b5088fc6e888fc741c87d45c37e30ff3d2c5c609e3421f7c7bed5153c84bc403c7bf8c2e04408879eb04dbc6084f45cdc3fd368d82f721042fe0ddfcd5741b4dc444f21b5452ebb3)))
(br 175
(k 7 10 0x993f825eb9381fda63ccc5d0cc723fc7a4a58f9819c7898479b998eb890876199b84b7109c7ce3c12c65c41d99871334b1f3394302bda4163c8425ab95e1d05c2771193909616579881d713d8f43019a784f34d0a5b8899ae1f32779a9)
(br 159
(k 8 12 0x21d10f707286a787b975821879e81ee1c87f874bc78c03afe0e363793c5c3690f18fea904bad8fc41cbb1a1b41ed48516cc7f0ba7a6d1753c84570436609d0e3c47a1879e9b44790a7b7805212183b0f700e4e03878d9e93d2c12de4e5430872a228386256fe721a22e0f705d6a8a5ea0960a4212cfe1643964f50c3e3ca9014fe438a23c96429ed3864795e7f208284f4dcae87ca037433d6f0a53b431c4053b3f90b4c78b854c78b8ac3dc1e9fc7f6915c7a2886087151efe0653794432b5d33)
(k 6 10 0x13208958dfc527866df203ab38a278f79ec159e9bc686e6aba1fd05322195847bfa0a640dcf50cada415dbc7d60e5fe75041ba1959980890cac2195c6ae80f4c5fc394307412f945)))))
(br 179
(br 115
(k 8 11 0x26d3f4be431c2cb26a962a03a9a0165eed14d057f0140e8b63fa62268597c8ade8388a85817c8a8142cdefeda1bc9c7e388b4071697b85b07074b68414028387cc03ff2c3a425afe10842ff8a4c805969097b83201d6c16427da01c85bc99264bdc2d6f2a66cd465838960e8411d075b0b4936f8b41cfbcbdc63afbb866c144112cc7954ef02c969d6499f8db0fc3af1c379fd9be3f35598fa1153d)
(br 120
(br 98
(br 106
(k 7 14 0x10d521d754c8955b17e64b12d0f98381d83cc80ff3b0e96808c365a76bf5b0b4fc4cad97c9aa967da5ee05aaf11d4b01f3450717fb60781dbf4756c2f90c81e071dc7a103e60e388ea076fd1d1c5324c969da385b034b23f2761937c1a6f91c4fac2f918b1c1d6b69d01da76ac8fc8b31e3e6bee09ee5eaea23cc88a0e5e201d61e0743e19b)
(k 7 13 0x4237de40b4bdc8e9b23654e8423e66a05a5df4a0666f1c343cb8853322c46c665a7610819654e81d63e66a07e43e637dc87581b2d793b0338e37dc868481a389db9401b4286e2992f90df076d4d4b53b1f92843b1f9007d4cd9a88e04a59db2918771e3e624c750348476840dba932924cb7c0f491ed0cdbc06f7c1a6f9231e48e9b65264b11b5b8d3b2d59))
(br 105
(k 5 8 0x1bc0e29a32052303a0a5a8e508332e0cf3859710b33ee0e2470a595f54d0b2f9)
(k 8 12 0x7a085f20e134be43e6e20580f334903c9f6d7eac98e0ed0b2f276160b36ab10b7f212d01c711d00f9a1e42c41194f18ff002f7cb4ede4e5208cb7b81f33bad0be0be48dc42c1d8584ab44ca581687f9187cc0c91b89daccd8730b0b4e34aad04eb3b0b090e20ffcbfe64ec5f238a6465651cbc99266840ca69c53202a640f713be505ea5e2650147119346741b23a325e23f26884ca597bb44ed948c7cc0367e0d09049c71d4da1003ca8e988280aa11980a491d0addb2905879d968b205015c42fa08a66419198712f7014fb43fa11d4d2f9bd)))
(br 114
(k 7 12 0x5482d1d11e0f1f3693685a16b7ba84f4844d084b4a907b5a0463e67a315b0490bad394209a969ea07cd7e464846da5989b4a9bd050590f48423312f9070d79b0bc1c847cc1e90968ba2d4d7f01969a1264a409ab2329647a9e5)
(k 8 13 0xe83e6d21d9e82697cb48f7842f97f1523a52832b2d21d9ef288aa90174231430b4440c8f796c5b2f97280de71f3690501da11c42d344d4c8d111052d00b4f74d022eae25f2da1d80cf29d8bd0ca92a4bd1c10c43053b3ff281601ed90387585b27a875a19d8430eb7f05087cea5471f3690c44cf2876112d7907cd1c0641c1bc3c49dc79426d64590b1641e0b52190149c7cc272d433d8f))))
(br 175
(br 122
(br 131
(k 7 12 0x2a9fc1541c24542538904120a022ea05022122a9e38845b41157c1ce25e23de09915598520974154e2b22a0541c22ff696ca2a4ee12411c574dc0541d040353c322b32016e62a045d42ab20571034e35205915198d064597500a220dc2acab33fe0169c162ef197342c8a8c81659758d7f50b23207f737744a046542fd7175c75523)
(br 107
(k 7 11 0x86110440eb31cb39ed4fe013435211e505de7604871231f8868ed3c540507b81e155e44a8283e68d811e525c4fd5053902c9fde780a965973dde1472899591565233bc3064056910c32a93f31542d49016a4ec07bf823ca13c3ad3a0a7215405c1231b330365a0b25de19278acc82a5f1752a02b34d2be0e2f8883206c35fd4069ea741965c7235525)
(k 8 13 0x2b53c5664045cc13ca08e55d411838caa80e231f3015770dca8157704574058fb02aee7fbce2eba9687f0ac6a9c490f983b1502e354e469e25388b790ee963437369529ebf21e02d751c444dd947ab21cd6886538e2a707a9a8752dbf6d0551b0d4768a5a07ec343da05df811c70442e4cdcf40a871452488b984116a2aa4c53c143c9f986c7f06c553c4655956808edca8412d493887c2998e5850463411ad01b11395c63d41118ed828860363da49a2f2aaac9ca257957e411ad0923e6e5590226e209890c14cc1f307f83e62eb5d07ce3c11e52569)))
(br 96
(k 8 13 0x1fc7a862a53de47fc507e8f4313de403b43793d4b09f0a13c471355a91a5998aa31c2c96e25f22b7607f249ea19e4e40fcf50c259ebcc7806a59ab94ff8a01938caa7793ac1a961f8be48f06a59e8aac8258fc56f4da30c54929fbc81abca759c45f21c71cf27e2a9e1202a9f8e0b073a7e382cb4121e80bdf054353f94948f082429ed2039938f1b9e863839288409794f3f0b2825f20aa1a7a21b48755539084ab8a36c1c3906b881cedea8b61a7a2a4780447bc94d42411838e2660388c5f9d250d4f4b05)
(br 213
(br 120
(k 8 12 0x124498f119689e169d8760ecb53f9dbe7fa07cc1dd423190324a08c7cc5a4f3b05af2068142f33b4907a8a210b4ec720f3a6604f1fef3b34b494727e1e83d27918681f3cf01e2aef0d126748cec2ace87cc0d0f99e9c952190642d0d0b4ecfcc0c878f40f9e7b29c99805892b2cb0a4b9ce180ce389d5939551241da4806908ef6dfef9d9a5a4a960050ba338e46b211554c9be32a580aaeab232052343712f9)
(k 8 15 0x68ccd23f3d430389187cc32551da5a19ca3f8fee5435f91fce54359a51b696ad3102f94172806c581b3b7a96860a720d216964e9a40b4b43061ef87ccec434b690518811790593f53700a5a4a1db4837933f13a7613a767ea66c312a5a19ec783e622c2c8f17c88b0d4b3b0d386330925a4b3a0a0cc0d4b71006a582909681ff3d28c555e53c1a514145906917cd68298aa9ca1882d4803aca598e5f95284b2d597f02d2517c92d3c12c1c7cce241690521c5))
(br 174
(k 8 13 0x1e86a6e04135233f31ca780c9e93c8cd216a7e39e0710f5f7708a80a38b84553c8cec00e7a3e79e5f0327a4f23394b05573c7d8552fd7502b32550f72302319550f986e1d53c84b57405bfd87fd7c1b8b4f41788a81518cc8b5e53cfc157957c62aa87cd75a4990aabe152be2b3daca0797e7413c3de6403476ca2a4f551691a592871432092c9e086b7141e8432fd67d2918416512c827b7625828410709152f9)
(br 239
(k 7 11 0x56a5a187f4b10d7e4b34a569885b4b0be4da219e9f82886084ad2743a51882d9ea5807ccec3ad0da4163c1e838444b07ccec14156b6744cd6814fde53c01f36905073115adda73f81f3690521c512c3d2f90ff3438bfa9d5320ebc8794bcd049e11912f144b790fcde23b069ea78ac89e2f905f9759eada5828999d1f9321f34bad15)
(br 252
(k 7 13 0xbe43cf0a788a8863f90b143c312a47f21c5025e29320eba8c9186b8ca5bcb280e8cbaa66f41e5952f34790e2ea990e296f2329e22ab213cc421c507cd322b5a3953c0341d686c509c322b7a019233b35097548b0d4f4b015554c9197438b048d2c2c83a097c80f2861f3df3b25c786212f2c853c0cc3e60e7121c56905)
(k 7 12 0x10c9659a50f35a62011389da5a1828569da180cf7cec96d20a31022f209e355a2582a19ec78222591e760a05a95762ad681606b0d2c7e0af29e15ad20a555481c4645b2598b48290e28712f9066921992de53c4175e4e2ea1e52f341e42c4119650f2337a249bc4760d3d4f1590f49e2f900f7a0bad6cf52c142e968923e699ad15)))))))
(br 167
(br 203
(br 181
(k 8 13 0x470a8883688e0aeb222b7909e26f23a7684d853fd490dc754b0e6cc75134ebba7da314c105ddd107a9220bf8799175a101bf1d60a6a01b260a3b8d9d3d06f978829a8a135856d472313c45603ec3c4942b02211c2cdedfefe0170cacbbc72d086d4759828fe6fbe7fa0dedfe1bef88e3fafe3051cad3b46fb03f6fb17590436622328fde73574794883c8a9dca844088ec089798e956f4729664b3a7b420a1234d9d055059d3d0c305bf09a6b0ada8e284259d6d1e425aa89da3a2b7a21e0e881d8ade9b423a6af882a3de16455673a182b24d47376fb1)
(br 136
(k 7 10 0x3fe28960ed0f276022ef8e1da162c5ddfc540702f3b10700e5df3f27616a4a7507452d42e1bed6c44f1078e2ea9dadd718e9e87edd1620e917513a4a3ed01a96c509674bfce23f0518e3ed0442c1c3f31cf43b0b1d154f)
(k 8 12 0x3c9ef21e89a9e8e26af47a13b5345f517993b43c742d4bcc5c1edad8838a89a039caa7cea3888d159284f450ce9b51d0c26aa89e07a97b7620e077ce9e0383cf47454775a82a5e205d6561e158b87702e5e28e2a3a9105e6ea3b9283cea282922088e8128788eb5b3ab3071c42e4a9d6c42851d342b110eede08d78a18e87f4d10d6421a3b8ae878164947e07b79ea1859850110bdf27680725b16d04a0a7a8e926e0eb63221c51cf20ea8e7fb14d03e2ea588787e2e860fef43f3d345945474118eae2278f98b88ee50aacc2a9e9a37a4f4b0317f376fb10739)))
(br 211
(br 177
(k 7 14 0x4f791e45423b68d87a054ad3c93a7ce836135fe5252cec3510e3f64fd509e2a0a8f98df1523b313cfc0762a1f7a3a9e80ed0f0151ff58879d4f443c11fb00f11476d0542c43c44fec3c8a9ce22769f3a0a30534921833a8e0da6fdf8fb23cdf6237baa1ac9b803c9ee46111d4bcc74f41f97a84782eda484d0511016458fc25d41483ac3c43fc70f794f21)
(br 181
(k 7 12 0xb355378156f7f02cde8e3784ed091cff41410eda1c2111b302c156f023667a0865e20a6f476d2f5014028aa7880a08e84689182b77e6805154d02a9a3f608f3421090fc146f8a886cc051fb3d344120aa6b2886028a8433d05872defe1e414de8eda3a2680b11fb599d470543c1)
(br 201
(k 8 13 0x1e2a0443ff2c9917a8221eaa0443db44cd6831de456642cc5c1e16429ee394f608550769e81a9e1829ee0a02a9ef322790d69346897b8ff40fb4abb8425fa1f3a0f41ea1afc9643c6d4d6f0058f59e908054f2743e67a2a0842dfecc1c110b30fcb3d36b04078880b9de7414841dd681f99d25828aa7938474d0890c26ce84d9d1704d2b17d656741443374916659d0918059d17fa780d1b83b154b59652108f4a4ef10a1ebbd2797abe20ab29195a370842a476601dfc4d476f391d)
(br 193
(k 7 11 0x7c5cf1f64e9fead40ffcc84f1eb1f123490b32f53d0429ee394f1f313c3049fbf1f66093a9e608f29e5de00a573bbe7faee4e00aea8a08d1427b91aa8783fc45c10c79d050239d05e700d213fcd0dea1fcfada82f7b323754f9b03fcd9b01b8f59fea48cd9b2109b21df9f916692015cf1f6cd9b4577084213518b5c0c4e7541a7e26cf4394fb3230433d0ff415b30545055244f391f31d)
(k 7 10 0x43bf1f602b663ca797784f79599bf7cff5dc1fe9d48c10cdd2442ee3a0f6875df2309b75239d02a4a839325e23de01cff47cc5683cff4dc24938bea0e0385f5073fddf1820f0788380ad683afaf3ce87f070224e0bea920fbe7facdb37745)))))
(br 219
(k 7 9 0x9e39e302a4608d9a1e7a21b145547c11b0762a154761e7a394e5ad04417553ec41b45ee0b3267a6da1231b3f0079bbb8da37c603cf5822b51db410bba7a282f309227c39f9837a72f32fd06c2107cd0fb16f)
(br 115
(k 8 15 0x154391d4b150361e450586239028ebfde962450462e1be2a465bb16ef08b1e1ddfca1156ef3fd0dc23390d78c05442075ed8e9577c371ac9d8926771048d6a8a1fe7a00e721571cb60a2a0152e4f5db05bfb680a8e48ec402c14840515454f0744507f82e071d050ebc23f114153c2103a7a620fc8405b68882bf80a210423aff8a0746a07564c707a111422ef8e8281fe727a0164205454f152f102deda282c14054f62822489082e316f1826e210b0070ff1743cf40588b6b0515fc0da59b41b05b3916c16356a35453d0b5df454f152eb)
(k 6 12 0x547a651d10f048c6c01c1d65cd0340d9f7a6e341b35233d007991ce6a7d8839162f24e9e08ec4028848c6c778c0f58246360d877cb3d6081a394fe32eb4b)))))
(br 159
(br 203
(k 7 11 0x24959d63c49e51702103d0c3421db17af09e422c4e493ca17a82a0aeda95263c3909e730a460f407a1b4c78420ee5e65612a8e6243690541450700ac78b8e8158f2283b885612b7f82a214f709a079b7feda55240564aedcea2828459f310c3cdc4abf90839c4c53684bc50191d2b15bd08e6a37258e2de7a23c142681d1cac47e569595d)
(br 211
(k 8 13 0x9e03d9bb81d00f6646ee120fb8074f00e7b6603b4bbc789e02a4703a7874bde142780f1d699b09e6f1507e5003d0c75a66c03d0da41e3c5c08d5411dbcff4233f1072f508c26f2821ca9fe84838e8d827b7facc8c62878429f2a09a2a9e13c848743698f21c15ed98b0e5ea34826e8acb79530e3a0788422e254841d0e9e5fa0ab8a150543ef40aeda1cca079fa9e90eda117d29515ed88e2382ab4ec10839fda78da0db46c79a8aa7b784f8f10f1e8603a1f144d135651da4bdc4381c7ac3a10c330e43ba8420f07770bdc1d2ff01d3dc865917455d)
(br 219
(k 7 10 0x1b0fcd62235d045075d23c45079ae8b826aeb8845470450eb0521071eb4f05d871b0de2ef6f8d838071b2eb68ba454f06c0e05d74108b8382ab4174d692f513cfe3fe28453d1753c5415a3c55bcc5036562a2e815070a107236ff1b3d0b1155d4f4b1b71e7f01ee028f5763d0c10ae87f2107c5690f)
(k 7 13 0x1c0387a651d1b2371803918d9a403e69c6cd3d34878929e5d60b81fdbc41c7de2f7508d918360ec6f184f7700eee1f991c6817230f63ed5140aac9fc1b04f0e71453697a841454f007151b1fc0b3be7a2798828aa28e978823153f81b230430e8a115bbc0aef9fe8ba3f61e7a2288a7ada4f2ebb3))))
(br 191
(br 131
(br 157
(k 7 11 0x150235943afcc80a2b19e5e2be1788bac8c59d88b35b32af886460280d655f07a2a0f454ac8d7acbdc4f13f34cd175af81e8a8281fe1e20f23a70068aaf97b843b1370df620fb85d79ebe5e21e8fb4c50a821b1315fc3d153ed2f70174403eecadf0eb3d47238d07)
(k 7 12 0x10e0d1bf157fb075f093142a60a384ed5f9906facb68a91d548c0fbb36d4152382a8603cbcc0f2cdd4fcc47372d40a9789f9ef8e82a238ac2a3fa5b0723710df757101fe0e1651c86ea3b8795808d642f3117505d61fe2f3072b02385e29eeee016dbbe46ea7e6079798178bb93be5c5dc6340a87383c7d80e320aaa08e22ea024661fe2f3072b255d))
(k 7 12 0x5f3d0278a829584f19555d10c06eb205233d0327a4f5d5509e320f414ac360f5641e8a82a0839982a456746eba1522aba15574dccc054ac15555d0720e2771c36f05637f1443e293e746eaaba1de743637d5456059df0549a393e746eba6611c140f46e865602895820945d64e8ba3ac90d55740867f20aba3143c43050771c369))
(k 4 6 0xd396293ebc08d78d15f991b))))))))))))
(br 98
(br 163
(br 131
(br 132
(br 121
(k 7 12 0x19fa46703b8ff459cf2f0157c7405894b233500eb3d58164bee9cfdd3e46da0ea2411c481aacbf8b22a3a5e96ca1c626b2164d4596fd892940ebfac97d8077fdb01c837d29d65b40aed8261fc3ec4eb1eb2fb59055b)
(k 8 11 0x1212ee42085eec14dc3706eb36e29c56da448b28a6e0e2dc75126da5053839887582f4b1bac809977c483c3986e5f120e220a8e0029787f87eaac1f4769cdbb95b6d00743cbd969425674bc152c7d05e1e4adbb18820bfcc5fc02dc80da72fb014c47422965b4620bc3ac144c1c245410515a432d3815b405906e4dc02f77459de900b5f760d61d600a1d6bf97b60b0d6072f893502c592b370903))
(br 136
(br 125
(k 5 8 0xb39d33966676502f8391ab8820b760230b0fd258380b5a4137)
(br 188
(k 7 11 0xadc50182c01eb71406ce0a40ea5b305bb3538383a1a2dacc1d4b59c57f01f9024075b6f165df82507114f018289e0513ecc4cd99f682c826f0c63a1721f6be67172de32a07a543f4de0eab0915)
(k 8 12 0x48a0ab43fc89aca4038a86a060183a4a838abf68a5151040d3d4452e59f54538181ab18e82db19fd7c459507150fb0909e3a022b69e0a59bf8720496d3d9c3916d3c03050e45b4f670b766ff9e1c8b69e00eb69e0a16ecc72fe1f6623383a7f244fe246e45ecedeafda2daed665e60bc3f49666047ba6608acc140b83bfafa8170516d9c5b049220a0441dfdfb45e65d92c6f3687e99e7816d3c1c3a0a05b1707b37f0fb37)))
(br 120
(br 188
(k 8 14 0xc24119b46212046dc13b6fc493fb875a283d9e38075bf56cdf66338d437d9ad9662ef07580cfac2564208583eb107dad8461587d894244115db8091eb148be83321bcb3455b04823091bd6c5b00ebb35bcb0c4acbec3ec22d9a489e450cb5bcd20af8be64060f7208dc41d62cd6cc403adb7806cc97f96426944b03a41c709ec916a1fe8a0eb64c9051f7c01d6d3c0300cfdc7ac01c3f40387e97d817074f5b453107683a0707dc1d038461fa08a3b7a97f8220380e1fa4703cf01c228382f072f70fd03c13efc237a0e8f2aab0905)
(k 8 13 0x5b801e4ca8381fd7ecbfc0a295bd40c1d1403ad141c3c2b1481e642b14856318edb80f722a481d62dd985bb50b77366bee034e70ebe917ff083d57c450f8874e71158c52bf20395070fb132a219fa40e9199cd4016e5328ab60e075456e4aa643313e0cbaca5c50099de90a56d141f3c11e96dc893141d235b074bc092da789de902fbb5b95b45070fb310ce03dd8487684103c76dc13cc7c57c749d95d8c07980a8e3fec903dfd140f009450db505cdd03eeb76a71450fb18efe632308c04928fb86323455f1d079b))
(br 116
(k 7 11 0x1405ab9147031cf09ba83717358bd4504370e43ec59025ac0f71643d68b326200913735cb5a64441dc25640f705512b1724881e62b33b5e7849b619dad3cc4b90161ee5cb3849b948a23e98832d9a299c3b4b901b4a1fa4b83504dc094bbc14355906e16672906e991787ba884f33f49124f35310907)
(br 144
(k 7 11 0xb3e8ac2d98cab456b2901646370b62eb745070992b1339f5a5783848079bb3572cc52812ce622bc4c15662bc14deb47c33964164164a5dea701f72a4887b983ab4241ce6c4d220bbc2fbd0adcc4c3717c88f89222adce6c3c4b9b86e5e849286e0981fe8a5e613cbac1645257313c31170c4bce9c4b9ba7c914b1cccf0f092f070547)
(k 8 13 0x2b04be908cd4e42fb0910fb2fb0912fb0fb20e6ad8dc04ce8dc0de1f772b7b55b45b37f2940bfc3ec740f8de96c3ac14591cc4f22cc848a74f2c88a2da7875829594a18c3ed122da78294a4885b4f1eb0e54e1f60a1d69d68e16d4e0bc50275a411f14e3a2089f5a3e16c6e3afe62a20dc2c37670b21bd7637ad898de94730e8070fb16d15bcc6cca5c57f314412d8b2c9093719eb203a26b25616e26b2fe5cb6c09db86eeab217663e09e62723e8fa6219cdd64241313e9c4b7fa54729))))))
(br 111
(br 134
(br 136
(k 8 13 0x1f6b6490d0530d5b01a0212e231f741663c8be8925b84b49396b04b03dc3fdcdf644492ccb6091d71290df970680966fa0cc3dc59cb8b83edac8a284a809a8921712624cc4acba291827b8e515f46f00a830f0d010f90fd02e3a106039e0fb3f503ec17013516602de1f4e4418880a2ad839efd14042409999dd9e1a656242443ddc03ec3496c43dd2c1c1253ac8d160e43c1bdbc5a617fe580a2c8804e28381f5b0483e1693b6224cbb1490078d050c74ed1d0f170d0d61635e382f66167972202220486b6f30028a1707b37d2d)
(br 196
(k 8 14 0x520b64f1a143170a40ec918fbbef0cb1d430eb01170d16c5f72b0c72ed013594e4808b234a725224d142379d6c8f5985ff06df7e294a5dd331147cd8e0924c1407edbc4c703abee3f67da07ccfc45b8de97b1f817d8f5a289da3a87061a07db1431d063f7828ecf5a7680fbc926ccf3d607ba8a79805418693ac5b16cb8a2034de5df231f961d6020e0edcd665e90c2d03b9847b9839365a2e01c871e12a0e8a8e5e0a0487e940a65322676f0078d333b122332ef10d9295c70d25f693053a59e438309db229bb3450111)
(br 186
(k 6 10 0xe83ee3e20e00ed1a6447c76c168435a2db801fe2b9997fe59cb586b39a50d639430fdc948734721889b9b70a456d6168058f16ecd14228289505472f04e9cd2c163c8fb3330711)
(br 191
(br 144
(k 7 11 0x16b9b581adf4cdcc1c03ecbfc3c506b307d676e0df6b1ed7720fd29226b1cd7225dcd7266489272a8f2f070502df49fa8b71a0e03e3a60f9a0b67ea1265a1a32f7d06b71a69070502d8283c88e67bb7b301)
(k 8 13 0xfe6cdf40e47c4af245cad9ba918f3eadca52e53cc39051eb1f459b7c796c3ec4787d88f0fb0d0b7d28dcd01f63e6068fd5ce6a120e71ede2e4bfd6c6f63be803f63dbc8f5b0fb0ebb30b77e2d8e447ad87d8759ba03ace47ac24dbc53ac935f70f60fba79afbd7ccf9817fb48e82d8d330cdcb0c77634d2f61f61a0a020e16e1e21a00be9c469b98b91f70fb5b807ddc97f817f869c82988b10d0fd9bd1a1bc3ec6f469fcc1d2ff0d1f70d4240eb03d6dfa0fe4bfe4c3414041d0c096380400c88b90ff6bc92dc0f805d4075d9db8eb880223ccc1fee601d766020097f82d3307fb9a798b30117f8950ff730fb0729))
(k 6 9 0x935b32cae1a0b41dbc63d984b0d0500a0ea201d1707b300dcb0705010c70ea1a3a875808382a1e9829111f)))))
(br 162
(br 132
(br 191
(k 8 15 0x5e95d82448a0813cebe200800efcb834b4914104c696a1044c1da40c44c1c56b7a9c492070d0180e2201d040f2d8ff15a620101c44bdcfb4004141c3a291ac0c9d349bec077b012ca355d897e93f502e1f24b87fc69a6d44116b397b8930737d807e101e5429497b00ed0d910b203919fb02e1a1aac80d9403e1b50440103676f70fd00286808383ac8ac802b7711d83073070502410416765d651c070b272b601d9d04112d0e4e7698f6f)
(k 6 10 0x140203ac836b78380ec4e35885a1fe469a40a1a63c0772661d4906b220759e4648d89c78c2d5796e3a2e1c4745ace05e44110083802b7af0f70f))
(br 144
(k 6 12 0x1986c7c69320ab32940b02accfb5bdc264b524bdcb36f03cce07db808020e64100a283800a2838782a3932078bdc951270c0f670fd6b03)
(k 8 12 0x29ca386703c6bcc0b07e8ec0b6f591f03a02ed83ab23e62a20bb64434e28c41ae28c48c2dd6514c50fc91144887df80bc55907470106f71b90126a0b52446599a87e8b638c7b7ac8751cac8051ca4078ae5148f330784ea28d4247ac8f310121ee025c81a848ee65723d6239889973024b21a032219cb4990ce5a7de5ee449ac1d644043d321ac3ec00c4ee8014507c897b81f6dd002674507c8b7b87e8028e523383dc0253c3dc2787be199c3f4264fb4120043d321fa1ee0243df0ccedee03e40f8f0f701f21ef86672f75103)))
(br 106
(br 144
(br 183
(k 5 7 0x165a57d685f60b0be4d1c748388a5f60b16c5b260207c8120e009022e5a2284c6269414f)
(br 218
(k 6 13 0x164e6032203dc1c047bb969f89bd41d247fd5caa01c3dc4349af01e8626005a75a0816e6921bf65c369fa9a8732f00c9a283811a28f885e0ef2e1d600998bc931eb450705e412fb0f9147)
(k 8 12 0x37cb5253208d0d778f2f10484154bfd248a860586bc94100b17afad1f15e1ee039555f2202085324c8b83e441787966422616e44266056c7329dd9680e5f146aecbb599b6be24c806356efc369181744efa04b4d400f06aa02078024a9783a3cba28070b2084391578aa57071701c071703fe8a5e417b05c2789a08fb86b2d08e2e2f07225056401c7fd5e6526d407000878020f3f7a7360f701a3fec92a822a09cc1d1d241f00f9fb9b016924507471325)))
(br 136
(k 7 13 0x1f1d6493a2092c0ff9bc5ed3a9d72a05be75f10b5e77ef6f14e8b6bdcb1d9107bf08620838b62f221071c967e2e42e5aad2459248a4a08fed8076444ec6902d35e21da820171db56fd0f9acc3e5de5d87ee5641ad682f490177e81172d0b6fda354105c0587edc8960f92b82c0b9692c75043b4097965e04dc83805e5a485cb53caf01c3dd22074afbca8398895074eb1d010d)
(k 8 13 0x74868b9c404310c72401f63d6910eb4eb0b61d616c3ad3ad1e620e23e841d623e84039212e8423265bc6451eb2aa8e04f0d38d6988f85b0bfa57639070af0f4904c1c2d9ca3c7c76c24dd21ac7075880e555223e21a7116c394eb478cb390d074531154e22d815515bf60c0f0bfc0fbee9d55416c68ea2c9868e934a2abc23d6c4dc686a28e87583808aa1543acdba61187c5366b13a5a0091aa91a9d4b83b4588f8972337523912ed1a9d1a81a6d4ecb97605f63a5de419d105a43b41d141a41cea1f6172691778e9541c7ac44b6c4c7c52436c1d36260351eb2507cc5cbbc72011d0f5943)))
(br 183
(br 167
(k 7 12 0xe4b2a0ea99a64901e2925da03e20e7e603d680e1e20347c5ad14024bbc943f5282cc687584a08220f5838118dc7010f7700e3a91e99761c9bbc030eb3ac0a2e7846dfadaec0088b78018de100fb7dc8759d403c6808586f1f12286725683c04d6c4085440eb20f11141d0390d68720443ae94510741c1dc7010f17)
(br 157
(k 8 15 0x1f2de00fc37e174f022de386fc5d69e278252eb6f3fd00135369a5bc03f02de289a97582108b7dfa79f883e40443e6c5c510511f6f0b0025fa6b625da0588ede03c923ee0e43acad27b8e4bf6c53c4c21026420e03ca6422e491d00652111a4d61f484220481e580203ab2031a045dc21bb8bb4858668f5d880f58994cbdc432eb668fb8015f51bc010dcd21bb9ac88bea2181d07836473411074bcc1da015f57719a3d76208722111eb08c9da1e1d1f70745)
(br 97
(k 7 11 0x7b8780200f081e0ff087c9fa811808fb81f07f84fd4b700c69dafd14579481c650e2cf653f534bfe8ee1a5df359e1f203972078094f0871690b4f05ee25ed0023ee22af688a465d613d242187b8782191a05dc0391e78019107887c7dd15fec5b804a4e1072dcea0887581d0f07dd14048e347345b9c736ef00dd40ee983a1e0fba28080201804bfc4509b3dc41f7430eb5f135)
(k 8 11 0x34c1ddc1e28a00807cd4d90ddc43170f0027fe00634008eb84fd43e4108e8b1b9009fe802b1cf00e92136023a1e5ee6a01bd2020e4026abe209b1f797018d450978d1fa87c8cd0023a3ef7fa0fb97b8be39e6a15a2ebea136785cd68e8721e0e25c066d143f48c1c906021f269034291f3f507302de0bac41e3f51240f0f94f11c11016f02e3a07026463ee81453ff0021e0021e1f29e40b7842b703aee4668fd87dc05142c392057b409b451f7018d23355b))))
(br 99
(br 211
(k 6 9 0x1069d0d7481f350b28601cc8ad291f81b90833119c982ca5a4c1a6bd202006818f4f6908359082b292074343d0c0d5063ab22dc3b061a932139)
(br 190
(k 5 7 0x1641e494302949b90b42f0f010300b0df02938f53291f)
(k 8 13 0x293300c860e92568176818522322021e00ff9111010a47c07320021e2edcf03c4b3ea4998039980ef6961ee244d44899918af4948a08867d2d17122660765c0f3932780628be9a81d35230fd044fa964882e3a8210d241a24504a2b235a44446b48be96a990803b3059491ce1a590f433916f320e99e5e08ebd6e2e4787b878084b046726b9e2541f9e09827a6490ff05a1e4977330392f7178812eb01fa8177144cc35ed2c3dc4f1189e822d17102960e968031187e904594b9503a5bc2075041d2d515321dd)))
(br 190
(br 92
(k 6 10 0x9213dc756ee252164e649b943082b206a824e97ac848a234976699307ecc912882ca79c88fce94dc8180d911235a1633e60fb6e83835599103451228e01cbc2ed91030f01)
(k 8 12 0xaa0720e52013160e028e1f04ab594dc841e901fb83c1c6869a4040c3780ec40248d941d1bd3a0e01dc43ac071e24ee409010e5bc0243eeaa031a105bc1dad21a8a0e80c01070f4303885331d16448d647ca41f3117218c1897910681bce2a8760d64e50c1681c1c4a716e62447ee4a4b30a4a73ab21206078137e07fe120e1d622c1c22e485c4519876ffc0f5a298a1e1e722b21f554179107d68229bc56644164120e8a0f1d08c698b29e68a0eaa862349d61a16cb89d613ae45147ee4f509030135))
(br 211
(k 8 13 0x85652c34013503ea5ad02d510d07c751eb33a26d0422cd95a3a5ade0443f5a12c341f498ec973a6fa58103b405fe5a773a01e3c5905deb37e932d258683edf4a126226a47845bc0f076b434063424a580201d6ca1e603afc80d3f703594757c4d44b1b77e5e2789296ca07d140eb3b0225fe574fdf003ce38c58012ef03c3f5a1d66b1a05e5a14a297f9c496045ccb90eb1bee6b90fb359d0912c41092429609d642961f61a229245103908881208475047c0bd0edc03078f69)
(k 7 10 0x2b4446b0309e76e05201cb03070a40bb47e44441d4880d6a284311052060e21dba48021f218a551041bfa559244040c3c16b59640fa77b49276612c512d1112f66460bcb47ccc2d348411f590ed01cd64f701c5c032c896d25e0edb87d96e1d0121))))))))
(br 119
(br 136
(br 183
(k 8 12 0x3480838a418e787129532c431cf0f95b192712933c13710701f79501c3b734388ea980e251c40e8b9effa1c4070edcd0973c3e42467d78cf070792474b113ab114119100f7e3a2280efde1da0fc95623176c0604c77b7d81f7070f363225d600f62b77e26821bc763f770bb411277a2e78011ed0571ed0da7004d3b67d4341c39795bb108b004447b41112ad5969c1d578220eb61c872be612e5902f63b3f172d)
(br 120
(k 7 10 0x2f134103b4116fc130d71091d0441d0fb0bf920befda1e602ef70207fdec34bd4743b40905816ffe05d08be559bec53c4092512c208fb9732a125ee260e059a7bd88983831d3b4c71fdb3c80f31df385ea131ff0d491d2d)
(br 106
(br 218
(k 7 9 0x142b603404791e4352c3b4070095a5e83ad8a11d2b444035e6857a0e96620b67fb6062b722f20082c071fd8ec09b7981e056c441f8082c832ba5849c098ad86968072501abb2d8ff946e4110100c89114109)
(k 7 11 0x1a1da96378ae4021224446b41f7048588fbc8988df690ed4108b220fc4c07889c892203c5d2dea3f136f17ef3d96801f8f96bf7a9898e8090b5ecfac131f30be1da313f072500d5b1d83a13e90b66b1f9088f61abee5a027aa8201093243f1d01a9de0ef080d3ed5f37ef07e0ef61044cc93c8e8fb8769223c8e31e63a1e4741d48bf7b788c7072940e3af61044c791d1f731dd))
(k 8 12 0xad0ff0441fa488081b8e5a6395a02820341e2c72d45807044fb6b4c56c314761886c798e13162c087d8c53503dcae1a021229906ad3ed00cbfc049fd81ed090d570236622d2de41d0102576692f435d5c5c7981b02060391606168881d2d03da12a61aafba1601c3ecad25876882ab1305cb4ab10556262ad4dbc410ed0532262bf61682d6b01eddecb33514ee6762ade406739e0f2a6de2b8769c2623a07406af83a581883af8bd041d249692811312cc2c3cc5817d97e44da4c56cb94b0b40e45819e4ab1101cb3f))))
(br 116
(br 167
(k 7 10 0xec4887587d143917b02122e6048b393fd50d6053c8f6867e10fcec0f6f0a2c173f390104d38a6650672aec4069c01091ed0ab01e9004ee3da7e1a1e445096501a06af88ed66160953144053c97c43c405d8d78b9091f67bb)
(br 97
(k 7 11 0x67c881f12ff07ccce1fa264c89900c8869c333888069287b8d31fea21fa0021ea211772b0ce8a17292be35a287d8d68933e7801911d624d6a6520b97fd772f108a1fa264582a9e61ed143f664114beddc45cf570753519c3f44c1d4d4013abfee794a1f61345711142287997d84c6d8693cc3da299a495f0fd0560e67a41c0a54c4f70fb4900e0ff1f3001dd079a941ded14070fab)
(k 7 11 0x63222903b41c91063226b2901345351166a7ea7348387f8816a9f81f83876b4c7922130f252012454c2716538fc4880d5f1b12280b49887d00c88452fb0983876d5872a70fc4c9fe79881fb98fc82c4c051813f17690ed41)))
(br 126
(k 7 12 0xa04c16b456dc8264c8ff82ed9c42e4f37a3c85a96dc2942d8b82c78b771091d32402ae475c4ac13c475e4b44c541ccc6e4b34c80bb3addb2480544e2665c409c90ad0b6d16d5a62f2523591c0c645e4a402c89ac16c14c412c080a6a139e82016be02e7848d6623580b22a60910ff55b9ee99c39c88289d693235d982b4a52bc88e4cd78737ef13052d11)
(br 166
(k 8 13 0xaa91010d3e81c2f4b6620a1c8ac5396cc4143ac15988a5c4fa8e00eb099f94212b96b6264705310702d3f0106eaf838b4fcc55404d7c20d2e24d6a67e52f20aaddc701ee62d27e07f5aaa0a04ab429c883dcfc16c882d91af05ff360716aa828b7a503958080bee3fe925a03cd82ab88813edc44e248203d2458a480797a88a28bc2789d45c0f597ab7516255479132d04c38849d82484aa84c34a42f9bd5142d2901da1ee12937ba8aaa024f2764a92abee0ed17d2a8a0a0fb99abeb10d130715)
(br 121
(k 5 9 0x14aa3a9481d43ac043c0043ae9cce2bab0c4141c0fb027f5625828559f814c5543f2979)
(br 106
(br 186
(k 7 12 0xf36016fde18e4bd2df6f117a3fe0bcb072d0165a137902de97b0338f69141c4c20de9bee6122de303ce5b2a4d8b1cb2dab471126c1c4743c1d1f11308f3663a24b43aaa0172fd1d9b18e224702f5771ff738e8c7a73caa9691ec70bd474aa1da0508f6caef809715f72eb255143f0ed130715)
(k 8 12 0x696de40ea1f6e2b616de45b0eb47384075ada3808380c776ade55455b89e41f1c90b5920b7a5e5540b61f63a622d08e1edd9b095679ba1f6b66211e54b5bd41da01f6e22b02ee396b61f30b59c4c1c5419c1c414702c074773130b60eab9b29c6fd3a996a3b6729c00b1e9d4fa453a999eec132d77d6cb400265af896a98d69c03a3835a432c4c1c32c1e9c5e8e1546707af138bc8c707015b3111))
(k 5 9 0xa50672d1106b4b55b987e261d43c4b4a5e416ddae416e3f7e940bdc43ed4ab90915)))))))
(br 99
(br 167
(br 121
(k 8 13 0x40919a9bc530f314c1e63a04c133b334748c2a884faeac511f403cc85f64c91244876f2c2f48aa8fa791d530ff1acf24c83c19cd40cf33df061e54cd3671eb03c01ba806a7332255848879be86b35033ca990e7866ab618061574c1399790541994a0a4a98074907ac1a260380fa72247121d20a3da6f13bcd43285479e99737801553502a0a033c8f68013df48db2a828f69bc05350d9ef354010143f4d4052c9d886790d40e0c551248c3aac9e54c7b4748f689de6a6f0d1eb0ecb31d2117)
(br 101
(k 6 9 0x24894445de63c5dbcae45da4ae53f43507a8bd05478ff48a80b7902ee40a06538d40f5e902f7531f4cc855b2c68abdd00f3c6717e92101)
(br 81
(k 6 12 0x5c843e10811490980b8bc66269221908e80f7b1985f32aa0a2a01e0e5148e58530f3355d2ee288b8e8c73202015762e005de7e42f0baa8835d8012fe9358903)
(br 71
(k 7 11 0x554f50fae44205549438131fa41449828ea2a82ea8833e9e75484040431de044faa7263beab778113ea98ff41fe016223e2133810f307455084745c108eb1bdd983199a483c1f91f67fc69a9da81e3ecc8ff81e16094bcce5f79e17aa81d42c7c05dc814bc03c4a6e40ab333498903)
(k 8 12 0x532ea81d610e3f48551520c44224fae5c2a82878180b111f055209f45d24c7321dcfa1da2482dcb828f2963a2a4c85ecc2bcf819080601dc877930507f801828f697806ca019260a80c3d63da01c1892ee0a7d64a166431a1e5bb459a987faf89121700691015663daa61fe0b807060b87682e164f23aa642f7d200e9c299083ea4908b8637b99b32640acb8ee3da2e0a7d601ae45721650f381)))))
(br 175
(k 8 10 0x844819aa0802cd4029a9f7a0818981556cc80201e0fd22a7336084e405935cf2141030426a691c80c58590701de4244266a82061f00ecf2447404104d4099aa58e9c9082fc9803120e7a52c0fec140402a59c9a83cc98806898a81149030af0d571ba1a3a0d504579f03013351d15210467d633006fde4fd16d647b41648d9403c1f3c1a4491ada581e4fd1542aa7897d84b0fd0820a4b9b1359353943)
(br 183
(k 7 11 0x26c64612a0e1363411047c218186f950466b9e48a980eee82fbd55b3543010f85b6f10c437fd01c86460ea09a9ce98721fe8bdc3ea00b19183da1cb7d5869e9074d4016f01da4207681b1a08784310c1454435c81da430557063430f0349)
(br 87
(k 8 13 0xa6b322f2860f0f8260f31c6ac1a86a1e79e24c04c41d1c8550d7c1bc743cd4c8417c3cd2cc60aa7e802009a80296638b0691fb8082fe590d99a9881ee5302979815f6f99086720c73c26e673c722ce043cd7c3953053b38105de9fd52ce04fec3daff26a4c8ec4cbc8a86229908084dacabcafdb17c751286729602b3336109884286c64674801111663e5218ca4afab218b2644262108cf2acd82f5e8939431f5)
(br 79
(k 6 8 0xed03b434761e4552c4580e24bda18193629bdd99a829948182181cf87f912461e4552c0f2bc664b49ab1f5)
(k 8 15 0xaa21431540a62218168224505e4225250ee4318890fcc0a0a7d0c140c14d5456afc4cc83a4231876420beaa2fc4988ab3733d2020fdc3f79fcf198629f20b18075f03183afcc98a6ca6f63a64c0fc494e049b18936c6209dd361d530fd0f3b30562911631072fbcf0e83ae90638e0e87e9367600a778fb039e7ee0852c074310e4c087021887eacc8a6c2c87838817701eee0e9bdb00733279e188bd42610d9a135902a58d3310150cfdc757c0cca644084bfcc4079bbc880f439b1d530065ba1e9852434901c5f29998939))))))
(br 115
(br 71
(br 207
(br 97
(k 6 8 0x2a8a82605888f85c838a822a0c881dd4751143f491772b030040e808a803a7985b6383017f21)
(k 8 14 0x1125a02087fac96a2ef85a748b43cc0b5be220a1696484068a1fa0c67c4dcff4b7c3f30828a1fe05d3bdec0073fa8a2f3e5b3a3d8e5be3d87e8990f33d8e4b4fac210e41fa1ccf9489da018ff9d4b4448a8914ef03415326c7237c4d360e870975ee9d41f3d142900626573e4da082a4c81863ccdfce8b1991c9f596b680b554566418af8a62d7b02c31d50f3210a44215394b0428a3907e82b4200145051cefcd83e1503e9b50d881fe4dc68cf07fc8a6cbad1448808544273be004144880854e4db215f72d0b2111f00efe43160082b3221315b))
(br 87
(k 7 10 0x77c410220e550131450458a38a840a2b321bc040adbe0401c1f7363f3be2a7236ef4164c942eab2648e4264b44d64540a94822875a9a084548e785cb4447c01028091d044b45409b19ad220480291275988e804ed43fd141c911f4e402c3ed24f653172d7f21)
(k 8 12 0x12ca4b141530727b3281d219d0153929124754d2c4c9fed9415ccce8074843f54c151080c0eafaf5ce8798632915875ec278c0857c14bb8f8e2bda1200e0601c048425ec67bd9360ff9f04c8758a8f8842b030920ce89f0ff01fe521d09006d63ac8a0a9a296205c3ac6f60842e10ac80c2f6ee8bdc1d142647fc08a4a0a282a0a8030ff9f97177b0163e4b2fdb6c6742107982a9210888b2228884e99c481cb8060f3075ec242c8798e411108e4cc6b7b6f532d)))
(br 191
(br 225
(br 87
(k 8 12 0x5a0a20dbe4cc0828df15390eb0727ee0287e83a3fd0e43ff7f6c0f95822088ba6c084fed677c2131059f10240bf83a2a4203af7c169758fd863290891edf153fb1f007017f01e0e2a1be0e2bb627f7d64e5bc0c7011d1500f6e0b4fbc7f602fe421085a2a0a9bc112d3ef02c42110245a2a7f63e264c42b8089f07b6f1073f1e92d004010ffdf26407f8380989f78070dfa033e62003bf3e7b2d3fb05bf)
(k 7 14 0x22a6de024df00fd0ffdf4fc7b83900e0a9da630ff4faf8cb9181690bf92e0a168aa9f48046e5325aa64f8a10751debe2531ff3acb91dd8bb0704a8083ab4572e1fe15b7656f4cb91802109d42cad0502691032b9f00215ccf4848df1e3e607f89b9f230721f6f005a63c5b94856065b87f0fb0121015132b990965))
(br 57
(k 8 13 0x88401031d32e074843e329cb78211d0620a39148461056d7c4c060f962a00183070303e6c60083909322ff022df02318f80907030ca5b6f3915097349f78f980bcfb48032fd24c82a83761220731168887d6c1774165bd6c16888a47c2d8041c0080e82b6220a18e0e9ee4b8b8e432838082d2ef00efae6390b67d088380e581329488b45b5b8047463c7f81245ad87985a226f9a65c1f7485fc16ca40afe478015516c4c145b391502d230263ae2523e0ca1f30b910770f1f3118381ba8019887d8061da01c0c038fbb7d9c40aadaf85d60397b9189891772d2b)
(br 43
(k 8 12 0x9f039d13f3a1ea0454dbc0a80d040a80d057cc7cc3781502bd9fd81241699d0561f2090549103411f30750308968891541530573e01848df8137d3e732e47d20573e0923006260ed41650de2ef17e0e020e8a8812305cb7748411008969f69fd8fbefc0aa54fedbc7c4d8a843b69f021db2c96905bce4e91aadf3fb0562b021d64ded813af7cfed6421db9f0313ed4d9fd83f3230043fc0107b150741313efbf055b)
(k 7 10 0x10b79f788f050073a5604a4cde2bd2108fec8f693a803132b1bd362aca0031caf8cbaec8c084fbdbc0198805910110f48f982083feac7f61215cf8211f33db7b2d7f865090099de908595a404f488f1f787a81f3fb09655ddf9766900cd24e9d21ea6905dd0ca3e2988c694eb4e81ba818818385a03290895cf816a7a8a8ad4c948fe223e0f99942d15025fc8465396f6f9))))
(br 121
(k 7 11 0x8f156f131bc4b918214901a9f481ed97162146fc5dedbcfacb46d07b65c7f691f3015532d12cde1f67c0867c8c5c4fac9f54c8108e7c10ed965bec4b634db0a65b2636dfc2a96005fcc9156f0fd37c36c8c108e8b96cf82bba4b516fe2c4b4552c05c778c01c576c1fb592d6fb55b)
(br 91
(k 5 8 0x41b514c3f40f9126325da8faad80e0276a0f62098b8550310d584255531f3)
(br 201
(k 8 10 0x258f98fe1ff54bec310433e5a0a0912d596f1f5b0de2643d4facb44b1f305a16b78defa42b7021183e211f3044924887b0f50d6f6de224200bcb116f1f2d3ef0071331ad8c63e60a8492f5990d6223e05e7c910f5212d0318fdfad86f07d6cb5b40547ed6c208b47c2d216fdf0de3e031585a0b5bc7dfc0877c62b60b3e7f60173d9f58e9bf00c7b54cb43d4210759f56c088f8532d216f81b5)
(k 7 10 0x5cb44407176821e0608811b74904451170450429e38234b6e1e3e0de5a0177e5a044b5bd6c5c290e8540ef1bfdb9083e030beaa2a2b99042de0ff6e4299092744890b7831ce94defa424485fc2e18dee64facb407ece83d456f4cb8ab216f1f300b49816de223e2d6fc378bbc3eaff6e99215b0f3))))))
(br 107
(br 136
(k 8 15 0x34bfcd4110b43516ca088223f63eddd01034245e4221ea15d0d6c0b55c44621a020a0caf702038b434082c6231d0737ed0f303b3a260eb38a1a84cde03c583a231787ccc40e8290d5749039f40707ec5358e5c8bc969c85b0f36480ea51105b2218ad83bab0f57903a4ef0ed01d5c1da50740e2ff0b67c73061a02fe01c4c5583ed95320f98083e6821200e1b761f30ed0b1078adc1c4c0c7bafda6a5d820d3bcfda1e613891e58cd48c3e87998f8c2c9e6540786a4978ea180880d0f316445fc1d2416af3620e2601e46a63b81e466e81e79771dcddb5410d491d2d15)
(br 166
(k 7 11 0x760e021d9485f070048d551cd45795c042aa4406b417cea02aaf20c41ca103ec621d623c1c46b218bcaaa3828020135f89294701ee022256136760e03cc65a5da38c2404b196948f20b4bf61ade08cbc230467fbce630ac0f9abf12012b23dac506a121a76261666c23290627519e46265e09c483dc1c2316231231301e07b1492d5515)
(br 121
(br 196
(k 6 10 0x560502d6f0e9a81d710382d6f6d83e63ab2560e82a18070100e5a5213cc3fd2ef3a8e83a921bc7ac020e86fe038075f72d00fb61ceb3aa5b1c434750c2d6f15)
(k 8 13 0x15e49b55918a76ab60aa07ab8d5a8f986b12396557509da8910703466f31a5a245e479078c1811af9e486ea4d85a8b077f0aac80397da1b58b20aed80eaa0a9d829a8051429f053107155e40702ff8f3593501cac2c9551df620c72cb2ea0a860d48c3e6511560e020b36ee2296ac2c4bec3c42fb45baac8141d0dff4c03299c4bf96948aa1aca41d592b0896b29067121d597f01d6b6a105430265504c1e6c2248cd45e418aa1359154156d0ca5638260cc341d640d052d1549))
(k 7 11 0x1685bc8165e445fd1c154b40b6347ec2335bb7902fdb78cdb2855bc9996d28a839888b63c8bcb7420342b92d89685eb622871e1e479594302f072ede604795505a63733b114710c074788aa1e5a03a0811749680711090750cbc2aa788b41d01a462d5543791505))))
(k 7 12 0x7714fb0056c0101d5821c52647d2101016c6133d33e9745116b22122c047b40107f8ac0947dd8cce00a283904d40c241044c8606218aa1d8d26c29d9514076341c7b50eac154d62d64043508a0d6b9f007456b4101ba63300e568a3ebab3139132022844c0c251e5654201284023da0043da8a0639438f)))))))
(br 183
(br 131
(br 162
(br 121
(k 7 9 0xa8e0e0d8c40c00e7ef46abc71bc05199f01c3203ac320a26b62a07acfdd224390eb21f96c9c22ad8a8296e5f87e4072fb2700fb6031500eb72fb06c4d65b41c40f466a1a68c03e5d58d53f723873143)
(k 8 11 0xc150183ab415c4a070e0064b7e179c69bb98ae15e1c0c18baa7d3808a39b8629e165744e04b064e0e2b6e121b90c076a769a40c4f824d4544721c0dcc05b0eb0747110228e86048a2de2138c5ecb2060123da9e419a8452f35b15a7050a4223a4dd0c13608711375062ba1893db80a2e9380513012dda2555938f885b27310715027db5f90fc0ed690b03b67c3501a6a87310903b9))
(br 165
(k 8 17 0x1f80dd3cc1c8c1f1a43ea87ec1a8186f8a5de21b15cc04e1f14314f69026da334a48606c527d390810e7c8e03652db68a70ce2c398a0b3355652474f174b66f4a278dc0b075681b8388a381521c7e48cbe1791c450c14192ac4c4f0c8dcab06a338a155b075684f310efd26e52059655f6d01a1dc82ac4cae42322982af845ea420e32fa47568b68b2ac1e0be8d569eabe368d40627ee3b9b0e5b234339)
(k 7 11 0x9c075ba1804818380300dcc03a7090370f016a7110bb581d294a880aa30847405289ad6e06e060284d3c2c4f5cadc2485740b0130d0bc7e49c2f92a88480300e0c246f09d9ab60184dc817e6fa56c120a2a0dc0c0f2f681b15cd34ad9722b868e63f2121ac19dd024bd55c1b031bbe908380ab68e60607edc27df83e37d7acfdc532ef8d7337090370703b929c9)))
(br 99
(br 167
(br 211
(br 187
(k 7 11 0xfc20e888160d02c6aa7a1c34bf624570c84e1f2360bb53c429a78a63a0853dccdbec213eb43e7832c68192f509f49d8657f9064191580300f0a76b7d9f59c6046597a83bba0080cbb46600703aa9e1aee0399e4e0383a0eb788ff803ce41042ae1080a77a7881d2101f342706a08079fb7de10012ed290629f5d3072f507b66a799604005bdecd54f0d1117)
(br 196
(k 8 11 0xc032b868e46e0044400c08011d111ff0011d83230163edee5fa00c3d67fd8300165e50b1e402a721007aa351b89f050dd961d01812fd0ec6e5e6ba075949e7b09f1f502d7d43e5bfc0ea7b8bd4f61f50749f3159447d43e5bec31ab89f1f50f904e0a0bea1e24e03960dc9ee5da21c788e97e81bc08086e074de7ef1c0500c043d402c681bca3e7fa2e01303795907603d605cc0c7337e5035411f906a2a0c81a18374139e38374100de413e07541eae7ca0a03d434174bbe34ec0f10188b4ed2081d6935137810177)
(k 8 13 0x71b05ea0e422e03817a808390ba8037913e7703b900e3602c5c9c04289d47fc01dd001217507830f100397d84c7ac1321310a819071d57405c4899824a92a5f613074f103102860363484dc038d83c8b87893c49c05644a8d8a24f8ba37012181e277e5271709b15108982603517509e265a81db583076ca8dd21278c78d4f93d3c417ab3c84004bec74764f1eb6ed170646d9c53ac4fa1217507050429e0e61a4202000b778f686a4e340110c1701270447e04dc10e1fa93370087507312139ad)))
(br 187
(br 121
(k 5 7 0xc9f58b9039ef2701c34cf9109e620782e034f0121)
(br 101
(k 6 8 0xcc01c1f266df636138664f6fb0f2427d79e0140c33b90bb0b0379040be9397a80bb8290f03fe9e24e3289e26697ac087b2f5e92117)
(k 8 14 0x66ee07d4459a13cff2ee0f9413e8b8079bec3e45c6ae6819332fda303d0ebb199aa9eee1a61f21f54fe810e6e997e8b8e95f3136af1a07fcbc40853bd3dc44bf474af989faaffb466e8070faa78803009381e3ff8401a768a401014031fe4f2e148ac291382a0122432060e9da5ea0387c030f00d24572e40c9c45ddec0666c032ed02f54f77b6687d53b68c07c9e5da04c1e9da6702ee7e61a00c023eb004060043e59e7d702df61e40e1c1907c85da0189ee1f54ed333f3007cb7ba30d1b)))
(br 127
(k 8 15 0xe7b01c3e006b20b8283a0c070d1460f2273a61ac4419e3e206d652518163eb37d8ee1a660e9228c1c33d4c37a35ed6b0ad1f07aa989e01635ec278c69d8e41ed370f917270a6333344687fd4619332f303d5d22e7e21bc321be05dcccfcc340305c04e43c805dc3da98110f107a87c3e45cec19808e40d0347ee02392f32081f0f917370f33c1bc7c5ec5c00c98816f1e45ea17680c9c77a1f0c08b797e41147f83f4016f9303b81013eb24c3da28858bb039107e872798303b0f016f8ef00ac9c69bdec078bb41e27e6006445da00e45d4790f6fb0f902a0193073038d1ed2f30d331b)
(br 79
(k 7 11 0x3927678d803918dca81f2301f21230dc739fa6118dba8698d918f2ee1e005037b1b8e49c00dec6e0a390f1ec72076828d8b81c8fc98d41c8b9d806391f4dcfd53e07828828780a4e2ef6a6022361da0936f31b06c7ee4dc638f2860a2a27e9c1dcf828364f514dc82041a167e66a03c2cede40c0d1424603911f43b03213933)
(k 8 12 0x24d948d0e37860b8730e0d9fe8170f02e42729e00c3c078210f177b0d000b2878b9db180f3b1d5a60f3901c81b29180c819cc38de1c6e69460b87c8f6a606bcf2ed06e8d970c391b407868030743417ab7d9d8032ed3f10f177b6303b4303003e0cec8c6c040300c6c43c89cb690e637bc3cd091231b12236ea1187851408d8e4271d8e401ed95c6dbbc4ed01e3f1d3517b1705c721d8e5bbc03d445ded4c001753f52309323016ef1b01b0f233b146d61b28c231b0f39c36ede9)))))
(br 119
(k 8 14 0xdc0c1b8794a880f010041c5219e0853c5c22e0e1f2b600f9cd0f0641f721031cd210c9fb92839180e0641f34d6055d001d45cc0c4c159b0cf2e4826019c8622980908a613490a6d22f0d717ca4e37801c6b99bc4c5d370f0056f101463963b213e8cb8802928bad20e411010fcd37004253100e4a6f9e018980a1da018c95802c68768320ed07dbc943797583200b79282100b1ee1f8a248c2f9a4baa6a0bacfc41dad240a4c016f0640201a888734e4009c80fbed98e2ed200494012eb6f813741)
(br 127
(br 116
(br 146
(k 5 7 0x33a30372607b68c7c56443bcd089303c6c1c2a01e20e1ea392066260f512b)
(br 132
(k 6 8 0x1ed150e43727960daba086b270ec3b773f704e0f67c981e333b9106cd2029f68d61a4ec14fbc0bb4d58693b771ed2b)
(k 8 12 0x33cb28c3e40f10fb9e0f921d4a54419b5852ea17e41c336bb92b0609f7982ee1ea2559561ea4e09c5d0ff87a8a98ea078160e820ee44ac039f64c04492672616570669e608c19de48db98f20b1cc27593b0791f715303b770460cbc0e00959c73c0b00f1fe0fd02c333b83c903d6b203c4bec04ac6e2c2065c01938d00326be649893c365051b900c9af98fa800c09965c00e48110fd2b036df60063435464ccc24f6f042346c661ec1732c80e2887926e60d011ed37)))
(k 8 13 0x21c9cac01cad0c6315b24645401f5a1603dc5640557863ac8dee61d6e7511727605c9b8888f88101f21d609c3ac1e5d0441ed964ad0cdcb9508e26e1bd687c01fa66c1f6f0c8a8051ed093270507005db438f695a1ab86f370a80e862180ebc921849a89d906419f6a4dbc44dc3c64cd80f5734d89b0eb377f14c0f075066de4791e41c56864e0881b8595c7b41383b7a08077f0882286561380f137089e64400b261f3461bdfe541c3c82ed3b110f90fc91b01))
(k 6 11 0x465d1f4021813f7072303a7ef465d01c90020e0031a7ef46004cc018d5d7100412c0800c68687c8f6817ec0af785d6ff26a8741))))
(br 91
(br 119
(br 83
(k 6 10 0x342c8e7d041190730fd7d0493bc8a52953bc7e4123e04909895a08878e40a3ab1f3530a3ab1f3285066de49c3c83734c90341d1171532101)
(br 73
(k 7 12 0x2440e568a04ea2821da01c9c8a2778c50fd1ed0f2390700f8a1f1adda0496cfd44ce50b12f141df394641da66026423e60392703130c958110189864119b41ab07ddf2758228be687eae8060066f379407ddca4f92294bbc0256108f98480313314315eb870fa0ed2eb4ef0058a7d006bd60bf45c1f72eb8d8bdf4125017272900fb938e8480322c047ff9435b7d83fe2ebb9228c9c27211f353)
(br 43
(br 227
(k 6 12 0x10e008894a010305e07c91d40e5601ea22f03e4872172b00f46126020e8ae26f9a0213ed07c907c06561da00ea20603f20e8242320c8fa01279b)
(br 211
(k 7 11 0x56038ac9c33224aeac5383f77c06e261ee1fb1de098210f722e69f581fb0e1bed145d74458bf66c4def8768e1075c093bc00c3ac4c3f4238384e02158181da424d8dea731311df2eb0119b0641388cd9f881f70745df1718a370fd8741)
(br 187
(k 7 12 0x90117ed075975ef83e73616c846400958768eeb1127167e207e84820ed9e4840903df00522119b08242322c4ac3b5bb4030f87113211220ed0995d88b12b03e6f3361045d63ee51e1899384121192f10ccb12fd0c5dc279b08242320ed1625fa10842327e20641c5221a3cd8eb)
(k 7 11 0x518823341e8f4c20876841211906e0e2f132700f4604c7c574194145104170fae8410304e82fde1da1040c41211901fae207dc1c1f4607eab471088ac3d744cfd40185d0f465d0910395a2817a337cd0063b809587688b09cbcc7279070ba8aea3c8e7ca28d1879715d0f1303951031048465bb40cb88321fa5d7280e0141c4c07194133))))
(br 23
(br 165
(k 7 10 0x183a287c803d187c80d1ff83d5805174bc41c028387ca2807a308101074537cd0055dc30e52fdd3ab1300c4232084fe4210b2adca060069dca09978c582e84c84fe4049881ca8ba09728f8049f88dc3c5d07c938bab7451153)
(k 7 12 0x2e4e1740f0544076c0803f24e620e3ccdc0819254c41c09c3e64407c9388cdef8b84eb0fdefa4e1d042c434578c41c5c3e43b87c848190300f290e26e0404f221f337be2e8201c2295df499270e2577c5d7724ad0ba4a569f6b7b8170f91997b80507470070f901eaec4074528c5e2251743e4df340101a02061da18844253a802e3f705444e1e08d5818985103192b))
(k 6 8 0x2f53013075befae90471188ec310d09f7eac0347b4531f880d27250fd5eb04203491040eb1f710ede67f23c8ec0d1f74eb27df09)))))
(br 159
(br 116
(k 7 13 0x1aa0b946e45848663ec38de4c2947b4341054c2104b964e7e272998f69b8580f31c38199c8dc1c37274100f25375d00f275d399e4218781c040346a9743b7eb6c9d0425140f885e63222ad0c825d2119007889405141c8755801cb0ba1e28a4a4e0568a0727024844c0124277161380322fa862c8825d21196500f450c8f682e92a2864d5ca22d7427e53b0f5)
(k 7 14 0x5941558b2ab8d390828d3921c179121cac48f2b79ba18ba20b7882373924412a1e8a3b1307c5210ba9f0f2ba3cd28f6a5c9c413901d60e97370792f51743c9c13869b807e63604265c488847d0fc81d61ea4e126a5f61ba44559c8382187a283db5653271d03409c347b4dc2c036ac9c530561ea5294a621a4e1207580729a08277fe50d376f1f4558d8635b2c9f50d940eb0f53b01))
(br 127
(br 112
(k 7 10 0x2180d1b22818560b260f21eab276f056861bcac6cec1d0365327453246f0f100686538d0f5588e0364e5d64e426e34dfa01e1f3363a52858680d0b970cc0165de9de277a6c5f777810d5f331c18f921e1f21b1b260681a01b271a1e594ef01e20f0d1c50c2ff11816f37)
(br 116
(k 8 14 0xcc1d44346dcc1b8b219720663eeffe8d733709df3e1cc98863733318a50d869264ef409b8f6806a77883026e204de340dc987a87ced807586c7b4340685c86af98fa8a267267094a1a14a1f21b1a4b89466ca3da6e160dc331b410e4222904c03e4dbdc6c9cac3a83c3ac3c878fb8a2982195cc87c20661487c9f5c081b3eb1ed09de3da9f8d00f711ed09c4c36cb16298732b648d90c3d4ec199c86e1b8f5ac8f342122360f922b01b9107066260f2b5119)
(k 6 12 0x1bdc4388e2b23e520748ae206e94ac971c64d1c52a4c930e72e20c0b7875a88b70f9711f1109707410a64507c9b8833db20d64ad0cdc0682c3a3e190070d3729c5)))
(k 7 10 0x71b13944012d8240f70796c123a0023da8721d7cc3e68c03ca87d772407cad803e5dc7b60425c4068758a30d5f317cc7d416aa67e2299b6c901d187c97583f12247d4946f81d71ade61f21a3da6f812df258741))))
(br 83
(br 119
(k 8 13 0x1762069c05e44896904e21c45af2a51519294a56d0b6451fda06940d1144a6a3d8790d258109311f012e6a129ec47f62944604090d14ab62f53d4e1a509310f3020e303c6a60b12d810dab007112d588d42d81a71e5023507e434240441106c412bc9fd84a6ada4214a0757210843f2c72ad1cc4c903502b6027200725ad5d8b6571c47e04842ec2d20c088ab820c0888fd285b21392b422c1a423888c185ef11ad1fb05a1aad0b48223023e81e220b4baccc03c58ac26cbfd040f2d11258d0137)
(br 127
(br 111
(br 203
(k 6 9 0xb92d29490a253920e68e522c9a68301b023ee037843dfc0401e5b7f225f95a18383e00802a3922182762cf01e02365609e68a21a4839ace71020db1010f2d11)
(br 195
(k 7 10 0xa22f22102b2523e56828d28758a2021e220f97e0e6de61d60780c088b76807808881e088b9680783c43ad8e220bbcde6223ee20080ff8780888398758880d71a51f517b03e520e61d609dacb405b7b94ade6e23e2201e5a07b888a18a141878873408715b83110f011fb)
(k 8 12 0x1103cbac0604477c9883b9004fb46b2ef1067de00c6c98a2737e0fa564303c440605ec00df926170027241c9df9f787201dfc2203020053bc834985943009cdf813c18ffc06063bd9421ed9f4359d8860880c09759062e089cc110114a0e72008be2e600c1c9df8fd97e106ca1a2779067bbf933ef17e7ea2fe4dec5fc98b21acb1de63a940252bf68860384e1e2044ec0d2f7df8780c18bf9329436b47ec52bf85929088f82286158831fb0d2180e0788d8c71d0f11018125)))
(k 7 13 0x432947c509f78361c078868b22cc080f2e2a720bbc341587587ca45cde8560e2a39cac4e7d172561d68676036045f836046ca500f91537f0b52a917912302861e644255ec669de0e4084503d41dec3da01cad22384b4330711818ef6fb01c1e22294c3c2df4ac8b8b203acab7ff1fb830d1b3b0cbc2591c4b20d5b043815f964810d070bf331bc9973901))
(k 8 13 0x411f210825de3007412505ce3c63f613b3409c1d049634046b007cb0181204e4519c80f070103e1e05ce4172280b7680887808fd82ef6a600e1e0228c1ce4ce34528f8e435dc8867267761647c21139640698e23066fa3ad643c0d6fd68080d89c3c40bf5362e4f5a03996638e888780c086387d28270f100d4d938bd685607c98e3a221e031a158021a01ee20701bf15a02438139252d37)))
(br 59
(br 179
(k 6 10 0x5b8a04818030d27c00f1604030d251c514241716c2e2a5bab82e4bbc8185a022d80c02bde055640246879093ef1622c8b96a7980f1fe96a38e12d8303653be5)
(br 195
(k 8 12 0x9c1145e6416b0bcc021e1961a7ea004347ec5e3400c681e1216a17e8bc686b778010054a7de23ac2efcc700c6868fd92801b583e1e5e65a80f979ad5bb4fd43f68217bb2d0123e601e023a0faee48b6097116aa37f90030884807a799084a221b6a7e20421b920bb46c443e504bc2d05a0b760f3765a7617957020dc16ed6c3504a5a1a04a5b02459d8a30fd0bd56b6014bcd560bf45c94b4357cc5a96a8ce216974942ea88012ac1434b6c471094b516fe9c1c57bc3c92168a376519783cbb968eee3561a66aec0308979b85acd5da28271f305ebb9224817e88bb8782fd77ab2d25094f)
(br 119
(k 7 11 0x3579400dfaed6c064be61f2cd170339a2497ed1d38560843c3b938289801772d0144210818c84817a077eca1208f7c386ff3c2f4f020187dc2e2b0242e0283e12ee5a1a4a0018107004356c6a828427df0e0c8220a01822035f3006fe042d628220a010da7b102107394678f884818f9832567100619bcb7d80d257704e5e2078943e45c2f11220e170f9b12d3b)
(k 7 11 0x30680c8694e2d1b0327c5e01781c59f5c08061a4a07d57c6c24098564e2a0140e2a2c76d0d5c06968f2360227cfac19168682b1686c6848e7cfaf78579f88cc7cc3ff39829932ef00959c437d92962cf2f12d65033be5))))
(k 5 8 0x2d21c506a5d601c34940c4986824b705af206013b02457009dad801b77a28ae030d87e5))))))
(br 173
(br 131
(br 175
(br 157
(k 7 10 0x269221cde54c621cdc0bae5414ff3c029f99822c88186f9210cfc4325ce835b7aa29ba4bb845dd03749432a464048390f6e1ba4e7cabd8218f58861c0500b2a2a12018260a10f2a6204f040e06727e461f821154b096720fc14b54b1502a1221a7cfc0eec4b07e0a026d477954b1500a122472c467e066a1f812ea053753)
(k 8 12 0xa06ea79a051d0fc6e0e0dae28653086628ffd699223b88e8660e9f60c88771430f99f05b8ae496f523a2551445371939e4aa2bd80abd9f580637454079f3abe0e123888f5a02ac7520145443920173c6656a9b88e92a07412f671cf19809cf13a620fea4e287babe0e960848e009151b952f83e4826b71962e5f0983b883184a3804a38a83cc96e2674d822a0a84b16f06122a86474f101c7e038ae6d4918018e4fc211fee863b7018d3c48f4d0c1c54030393d484b3db28ad0fb0c84cfc54a7d869eea18641d6e0bf74c4c8c25f498f764f5371ab))
(br 191
(br 162
(k 7 12 0x8e1bbf81046c75131eb07dac8262e704661f60489e1f6620e025ac049b8380955e18d8095eb0d2127ea71c38993819323a83e27f307ac8e644c03ee5466365c85d1f15f1307150dce64104e820a04c1c18c38dc0ee43113f0e5b6d39430373992837320ab911)
(br 157
(k 8 12 0x1d24393da4749b8fe2cf74ee035dc7dc9d9411c386fd21a4ee035dc7dc9c2acabd6138a61a1f1760ad9899180600c9c2c018f582c8b7c97b8b32f112674213a8bb0927029b96627ce80f927375d00a6ef62cfa46ea62cc0bba153f91c68065b278772787014dc0dd757ac548f8134fbf2f30dc152f52a47c134f0f30dc5ea1f04d3ddc243f413c587c1310c26ee108376f527c329ca86e872325)
(k 7 12 0x22ba0d8be420957c362a0e017055b015b71f7234309eb42705ea1f27755d0437fb7ab13c5bcb13d1c5bcd16cdc028185423394306e661caf8c9825f13077108f6e55acc074f2dc4907372501c864e0380e1701edcbbc5ba18860f722b5204c5413c849eb42308d3c15c104626be0e01c54038a9363d603275d99)))
(br 199
(br 71
(k 7 11 0x5685b8a8164392084944e0c6976e2b523a16e121f60ba986416456dcd7520a87fd5203995d0262a4304609cc9d4233ef2f7132121fa2e41189cc84bb8180481cc889589e01424094b150dc3a9b88c0a9faa984818055b3941)
(br 211
(k 7 13 0x4e812de0fd42efbf8d05bbd84c6868ba0d258106342dcff6348dec236d5eb2045ef219648c1647e3434fd42674b36f37006a2208a35a1080cffc56ac84103090fd27104ad20a882802b98eab204e649c0c86112b87)
(br 43
(k 6 8 0xa62a1f45415cc8155341030913ada37cdf246129e2cc9c567b056073a26483ba089591c3843a51bebb665d829824e97984e7fb704eba2b990842101e24e5debb03410937)
(k 8 12 0x1767d6044acb3577dd918090d1777cdc6f4e8126e27420819ff9388601372d6138fff042709cc819586e10c0e74161d7ac64ba809c14f71745c0507b27bf7484a089f0504d5b660657cea0ac0c4c26648707ed6ce5be4871b82cdbd49045da593c54fe0dc5c220327a51b4962daecdc01cc9061c144f13cbcc054740fb5dc9b70262aad1d40187893ae80681a887303112b9906e7ea0547437b77b324bb034f410901523bb00195af8e188e1c3f908562a435b390fd))))
(br 187
(k 7 12 0x8206123b0a9398d07ea5886050140c54a59c9f8172f7152721fa1c9f8821c97b8091508552721fa0145454a19c9f91ad838ad82822561c9f810b890414112b2302b4339628090fb0142b5f60a181bdc38b73e91c2387d81fad82f2cea260ee20444c1d4544ee47256254850403858b70bdd04109032700e1220d281609b915a94f)
(k 8 12 0x4113265d465eeaf85c17697c2f9b0e0fc12063692c03aa48203cc92848a8362eb684101e645426cc4c8fb97c5da108b5b717c1c56cd6c0be0e0617c1ecc161c8c4cd68a91f70eae2726983febda2e3a1c9236635bda08994b2cc09a08134199150904a727e08b24090e4be7df9a1083515a9b35b0151ffa90d9522e00cfd66821045666ec8c0faed7b40fd25974cc0748c28c0ae8b8275d9914505ecdc990247409c4666b4129c5d4028029f785eae48b8a983628110921995d4f53)))))
(br 167
(br 99
(br 115
(k 6 9 0x6e844e8397239297f016b243d68b3323e0b272fe02205d481028e41cc10e41f6c11c9ac832fa2a0084b3e408fdddc7d25c053f06205053e7d06c06449f0fdc535ef350b03)
(br 121
(br 180
(k 5 7 0xea37872f198951b32cbc8c20dd8494fb16401cb2fd2f53)
(br 81
(k 7 11 0x27f4ff494128395453561b801551497f84b4fbbb330038bcc377692660512ff3fd4fe928b89217da5d540ffca83d5bd805282372a2eccd241c0ff5cefe62ff0bd04944c8c1b9fa8060d4c50c094a43acbfc294112eef540a8826201cb0be642f09505763d603cd5452094a4094a6043cc5e682bbafd8d53)
(k 7 11 0x14c6ad09787e66a8b92813234114d9a2512a234f310fab425f9e0a802a4a18576d0e01555e45333dd39a21c142189802378d5925059434f305487425e3d63da0577400938532724948190cab12e061e20e24fdd375249984943e18daa8a21a9fbc9cab288ab0129dd218a617dd5aabfe800938354b98948190c006e266ea1b551eb83)))
(br 112
(k 7 11 0x2e1ec5c790f22ef637532f038d6a9ba91a412b453cf208f595a162e4a02e1a779b29d581aca97aac35030282e3a9452a3a9452b5da4a082f223952f55c08172f119ed860ba549557d2361768279ef0bc4a3d62e0f2aa07057599)
(k 8 11 0xff4d5826554270296b219a6a97760f95b329e1240f5a4a446d0c12b54d42c331add8181f4f0a806f481b76761640dbb33350293bbb9f09f650945de6b020cc36763c9add8581dc80352c0d1bab8265b638f88a78576929065e6a5b01ab71a2a9060986a1dd843172ac7eeee18f024a2d9d8f683f921ed9021d70604dfb52e5b6386f48a86a08c346a5d95cf80d87e93a77d2044361c9d35430305))))
(br 115
(br 225
(k 8 14 0x95d407a928b812eebaa542e364083ea171b04accc387881c17acd8aa0795170079569ba86c6e8f8b87c8071eb05f741b0a4dea2e5ea7e205f4c2acc8522e5ea5d68ab6055039aa486d1b4fad5de6a264a21c940e04f71eb3f100e8f1568f5975ad8ba2816f7d2e922e148410107951b230176ef970338b0f8fbc5e044fb782a173e80e049f3525019df97981e64aea8aa60022e00a9cb80856c5cfec2100cb8bf450924401950bb769fa8379fac083e07dbcbfd77be7fa002294fd00e2f9600efb78038b8ff814a48842c02eb2e660f8bf35036d37)
(br 211
(k 7 13 0xab006ea438bae8351ca1c5c438192aaa4a83bab88420481803950705cb23a85d64fbabfb81ae8149587c369fe85cbdc3bb6a29ab8ce90e03b6b8c6636ae800ef814bf87cce05bc1237cfd609756d713700fc800dfb89c9f580105b88218b7d351f7b78fd8de9e0b88ae23ef1c42fd09359f530844389924a41b0063f2048accaa8171fe2d2415950723)
(br 71
(k 7 13 0x9a74bac5e3c613ecdccc0f312e16cbae043cc5c99228df8c1b8b99ae838cbc40733459d0e3c62f138cccdddc2440f2a362446f8c070f8265ea1d171143889f1840ad9fe8b67ea9f173f1136262440f2a364a8ff42f500f2adf60ad6cff45d14bac01e5492364b8b999180f3970232fd390013e97bd3b7e13d4853bdbc0fea8058beadfa056c3cc7ed3e17b5d40f3173353)
(br 43
(k 8 13 0x170247df3a5b38c8c00cfbcb63f600cfbccd4c3ef274e997439180f97980cfbd4c1187ac8427c562a2c809fd817233ef050533204226ba2e3eb68a1fa9067fa331b02eb64381fcbadbbf547d8101c29038bcfad9183eb6f00a48cfec176f1593ecfada99c805c8c38f188e042e5c00cb96c005fc56465e20fcd14df170f9023df096ed3f51c643919789be930f93fd0ac059f605befe3f982e010b973337)
(k 7 11 0x3789d1fb1c53d6c0a8ac8c0056c142aa67207c4e07f7d02ba2e255d4ba660de4abfbba99a99b81bdd918ee1759d207fa265d6b62e4607c4465e6a6354ac1316cbac8c1667d6d4ce425c5c3e4ee53376f92f7)))))
(br 107
(br 211
(br 121
(k 6 10 0x21f19b806838d8365da19a48420d00f1dd2fd65ab7b0cbaa108e306de4f856cb0f862778ea5e62fd13c3cc18938bc62c2f30fb0bae554c0983807951b23)
(k 8 13 0x2888110b02a64298880a624ef2034148408828f2072a8a46d328e0381afeb9264522109c5019aba526499650346db29827d7020ed57a5e43c8a2ab1fb0d2159007aa9c082491862a61b1a088070f5819d3ef01117dc7e54c01cc43ac873b020681ea2186a9c69a81ea5f81b5fa7891cef482822750141c0741044ea072ef06c0d050c804d4c347485e414c353c110397a92a0d9197cc848a82ac74440e4219e0b75710632af24e01e32a0e791b01))
(br 71
(k 7 14 0x2e453177a648203a86a9a4a659b761d55426b2f2118e3751d664bc43acc9329e2a61206e549d376998ea992f105e3e2e33aa9828a80e990757953271e46c04330cdec0a4be2372a17684e3ac17a49980e132f1231a62aa4524cc4602eb2779e32fd1f40f14915522f39e106fa79e30f35339)
(br 225
(k 7 13 0x926f86124bc8c190d7761b97a49983ea7b581e63775084124144eff25b5d822272ec84327e21a16cbac462ee3bc34ec409777e0289e3434dcbd4c125bb862ed005072eb95cf0192eb95231b)
(br 57
(k 8 12 0x21239322a07905271e48421994f0f3014ddc9d3de4108654c084cd244e9f65e0272f2f3531e47977ab7b049332f313de453990f30d0090f1e30112f2f68758c54c5d97999b95648a98272ad08ff4a210f106f1bdd70f8c37e1d581f5bccf8719799f58684f796f53310bb43050b2cabb150de6e1247ac52ca10c7ac5376fe66720a20f2aab072926601c00e725e7762f4933230dc5b0510ebf09c505b8159028796509151224e2b02b6ed21cfd59754656f0b21759fab778873f53f75b39c31b)
(k 8 13 0x45a985db28a999c83aa98788022a63dabdf761fb333b0a6b6156220224aac54844cad8643c8081ea2a421e62db142d828a8d8221b4c82109c5066921b1e46411979e4842317894e64540ab1d1153214c808680882a384e0204414178e8642ac35e524cc32e192a46362a760e65e27ee0025e2dde19df8688e0880c08120bcc3c47f02998697aecdc0bac438756099180110bfa98461bc1af2a662021b296f570f3c95231b043bd0a67de370d050461a6514c47762a14c346e4f83594152b8425f60a8f58bd4929bb7f33398d)))))
(br 111
(br 83
(k 6 11 0x71bf164940f30b877333507ca50b02e560b4f10e40ba501c0394b2dfc22021e24b0214a1e20201ccb7f0880813a280eea03061c866162942d3c43952878ac92c68390f11ab1c3933bb)
(k 8 12 0xbcc47bf2d66c163434004163475093f50121a9e4a006a1ba9c9988e9f760422669c88285bd313916b209c278d4f30d171760d2c90a488621710944e04b2dfc5dac88e01cb07fe641444bc2940ea8f7e1a0a5f1a016341fb76014124fe30d4120163e9e235d2806120451c1634bc030148dbed3363dda98b201147bf0d05294470581006119914a3e421090e7eea54f10bc1f8700cd4fcc70839c332210f109259d))
(k 8 12 0xb61e632bb82d9c87e8b63b8d03e12870250eca4b860e43f4455dda81e663ad514116f81607f2d320a1a4a12045fdcbb17da808afa9fde3bc090d253b530006fd663df828fd92b6a04250d00b05530c705bb091452f12f0060a79ab8d18e0a00e9404c471c163405b1c160494ee742fc24528fb69aa090123eda7f68a7194c1fab1f40ad29085b311f09810620fbd4e0424346d16c9cc32b396f)))))
(br 175
(br 107
(br 122
(k 7 12 0xd886490dbf83cd4808e91b4c89507a9311320e55284d26ef3d48f881b05f0d993107219540104e86ca8398d487d8441403462260681a620f32176f2860902494760150c13ac95942436a42a6072409bb005230d5b1b15)
(br 120
(k 8 12 0x16f41606425c420c26dc0354c2706a42cca82d8d97ccd67ba8233b86898298818c3ec3461e9ba869918d8779f2b0604a1f6130d04ceddc241c016546c29da8a67e1520a332b42152a76a1e6a4618d83cac180da92a4c454ca8cbba081d8343aea4393105f79550a559b701f36ef352335608c395f79038325bb05240edbb18951d13838ab13138494f101f3576e32f352032ee831f9848133a8fc97c5b0d0504b4a13ab7143)
(k 8 12 0x29b888254c41e6429888a6624e09eac8352f2116f2162772441069b8290806828ab315509c27ab03d4bc8a614cd49c8404d221fafbcaa859790b2f20a1e79c0bba06a3fef24f520747c5ba3cba8be4ee286023351b8398855caa09084686fe721082cff8a1c50c039890dfc07245e40725649087507990fc0758d0c16a429a552282548e854b1ca9182de188c141c6c106fe559208b0eb0684a18135ae2329ec7607f2a4a6a0bd5550c61ca8d83aab53792701)))
(br 111
(k 8 11 0x1760884952115b050aa46860484392196b609050842ea47445129d411c472c2dc6aed6415040aaa9470fd230110fd050e806863aa0a984602d6447177a041504315fe47b407219a80e438709259d01ee02bf5e484f535b152a6120f6b7d022c80eb01057eb05d86b60cd778d4561806eea551494241c4b82804a98f686a1d05a403dc041c17683c4b2020041c3f48c430d60400803ba472e118464a530d413f)
(k 7 12 0xaa03d4b3c24228ec15520e74c8ae2262a428e5828ec8a0eab494254c2db3cc40fd2081170c4777059500a8ee35626539d071abc31564e2d8280b9a6208add30dd5c6ac4c090247412d4d5a9b4882530027316034fcc011fbaac1341252b40dab1ab9e134139313f)))
(br 179
(br 191
(k 6 9 0x21026165bbf948822644ca4ff4070465d15990ea525d7100c2dc6c8c0454a98fa08f585ba0d48991f07c2cfe26e6454a4bd46e92b5299075f)
(k 8 13 0x1185d217f0ba4b021b0a4a65d132964c8496e8220952070fde6413413f13ec2fcce6a5801ea4ff42cb717c1c54249403a6401a93f07365d536a59521201d6e668236466a0fab8c14c5d5fcd0840a471a0840a476a152bf267e043ab1610988fb022a54cbe208fab8ce323bf350f303cc2f8c9899d56f899718135cd69052a6106d47d5c6549520a1047f745bd485ea829915231b5b06aca8420a46dde6900c17cbfc856c0a3f3587))
(br 174
(k 6 8 0x2a05491c83db4888117913abda1f55f0040343f5a5e5ed549c11805a5af89e208dec9d5f4b5fb0eb79a9)
(k 8 12 0x2b3b05f27a9390272b12c08ec0709c4ae6138a92ef15b7007677215e42e203ac1c0752021f6120ac4b020ff542b6f3900e8a2100fbb539a1387517ba28010521710f60e1f15403074502e9da00be93958060049c2a0f521f6621d4a46e8e90808bca480fae5988fde9d0947ea27d8fae5afb0479075879d3317b27550929e20e5c4f3ba249280103045afdaf87587de49ea54c0eab76e87db890aa4550f89c11958051501cadc5146b3743ef352fea09c6b56a29588e79358f36f525ea041b32703c113))))))
(br 158
(br 159
(br 172
(br 179
(k 6 10 0xf61f65f6622e2840a02028a8d83b1bde40405152704509258084a82b4a38eab315a90d4091ed4380907a9db481ea2b8bd9818178a81e059fb4bd4ba029612b9a0217b321)
(br 193
(k 7 11 0xdc029b83703e52502137cd7286ee5331ca59cd0fb8f21e4ade06d545187a282f1165bcdc10ae89998955f512a5d6594f1074ea052ce682f5131f704c3c95a401e6e0545010e4547080803fd165c3f44f5d0b04e7dca06036b6652306cb72a8b21b3)
(k 8 12 0x2643d1bb8e5373303fd46d2013373377021bf3708f7e336fcdc3e68d2c0cec421a3b701f603e567374c37a3750330ccff42c76096553c844d7405eaf6b3a30263ee078bd68f0c13b4bd68c2f595250e525952ed662ccbd70c59b94125ea4b465e2de1ca7297892caac43d4146023db660bc4c05e1f21b7ed5a34b074790f0152f525130f21e1da36fcd1b07b2cc75bcbc44f08f04a792b78950ff0980ff5f5256903c15b95b8377d479c8691b86925090fb0127e79e9b01b3770250ff2e9bcdc13693345)))
(br 162
(k 6 11 0x2a383a815551c0401f6602360040117002b2ca0f519b486b5927c06ce440f359381801b705982965d44c1f0cdbae8b9b72715)
(br 177
(k 8 13 0x64423fe0040f90db8ff80587a87d895b31b032716647baae42f0963f2ea0a2a1d56f660f9285e960bc0c37598f85908984e1380c889e226c7c42cc3ec2edc941f103c87d858542f4f1590d24a6309b7a300757d494256207df1db9382f513015b91ff0c612bf058082ed151d0fb00c13d2cfcc694f179271a607a87ca597bad480bd18951c488d87c404258d8256917790b38f008a8196979b755)
(br 182
(k 7 11 0x3c03d4c9e440da3c41417a8dba81183ed646edc392440a02f2aa025c887dacba96e13b58f91ea417899e42c8045f52006a49c0da58369f32309e3d55d40e49b4f14b590ca96121c819008fed143604f7c3272b2b9b3b715)
(k 8 12 0x17a7454978ec1b554b0632f06d540c0c9d5721363e23f20a26014bc36aa2a1e49c7915007baa98bcc64e023ffca0bde4033c87834d497803b93c93ba82b6e05eaa0bd55d4144b79470320daaac83497bb93875275b8af280f6900f17abb93d9827b3cf06f22468dea42748e78a99b03c5e24e8ade04f7e3da0681a6f1a284fec1a0fd9bb781bdbcd807b481f66ee4e8a0ea4f679e1609c274b2157036eab716e2cba8da3806cbea52c13a980fa913cd86da5e404ba8376669035501a3)))))
(br 175
(br 107
(br 93
(k 7 9 0x64197704c3b0cf484a331b0655f77090702a210b0255c15194102a326b0545f2190900401750ecb6066ffa4540c8af282ae821690098ad608f22620a019657b252980acab2b8ca6ff2032ca4a5377091d)
(br 203
(k 8 15 0x2b762383f8108f6c55642aa393a9e0fd3aba008848c6c2a9a93d4dcc07e9e42f217ca9872bb468015d651b8b2a4915eb2a554029080b529e6200a9e42c50552844eede4a97196eba075e479e51359154260a2a321fb87ec470b21d68b771fc080451c16067447bb20401369a8437651809bb83811711d41f64097e84226ee3a06ed2fd5eb77a30f0ec0a1ee03c0442461b1a1087386879540d0b102460d3b0165021590b28e832b829020eb4180868af760a14f05479dbf37)
(br 213
(br 53
(k 7 12 0x193507e83e4192f9001e113d1c340497581ee4a6adf20be754e53509e8e1abe2460334672c30399b0d0492b2805604945f3d20c8be41500d2fd07c82a7929fdce8fe0289d054f0ea1eaa8e0d4e484dc0338e6b462f9018c0868e87f9d07fc0f1d0d0f90242fd0da33753)
(br 63
(k 7 10 0x109189b1d0cd1821396ed0762619c30b21a10b341ebf6027c60f5fb0eb1468f11d054640791da8791301e3a0483c4cbf40f0f75fb35084109b8656400cd8643c138e032b22a1466e1e27010f125)
(k 8 13 0x811466e530fd6903f69f53bbb0a32eb2057c48c0ed1d61eea32eb0211d0843dd46bde4a6e02fd370903a5fa76bdea66a10846ff60745fa0f709b311da337250327e5493c48e46334741d0f075d40f0f717ae8cdc3e40120f25351d03583e04dc74bf403c7fc0f1d370f90dda6a1baf5a3e8d4c349b054640cd1bfd8390668cfc1317e8be108be472263ea0cd1919758064e68c03c7439132fd022e2dba35f12303a6251cd8aa0e67f60a9e260a8cce80a9c8be66c15190841519313f250ba3113c30bf4552a71e8c472f953d5)))
(br 223
(k 8 14 0x1299476a6e1648ca35303dc53a37b8d4386811e8decba6e28dbb51d62f90b21fb1c868027b2c8492832c64607546b2054147ec2f911ea4254cd44703454396f911cdc0d8aa9dd8190d0040d47829b85da3434546d6c299d494254fc94a602a47133fd01d8c8c6c0d865040cb1838321768daeaf8366b0267e491026369fa54848549aed988e83616de6a5543c814395b1519a3d50756ed1f918425f2146f61328e6ea4048a8d8658c026b209791503dc7203e6ea455548d8083783212565)
(k 7 10 0xa8cd1847130ce18762389947361c6b22a32c607d8d58e618195fb235aa788bab50645d5fb5a9ab1c24190333f78e5fb5a8780cac8a82a9b8789c043c49403c95ca47230325f2e30be54c02952123a12a6bb6014548f02264aba4d813ed988e831a91caa82139167147901423355ed18879130f11519a3d5)))))
(br 131
(k 7 13 0x880a2a1206500eed3c41e201b5dc8060a160195c150f50ea0604c1455dc25741b908df15028370327908582791b549d0f51515ccf66ea82fb4f30f503090716e01838480913cbbcd227a8c3c44151c07e0eaf720506c1b838480b752441ee4090503037054f0ae3f27d1167e370b032141)
(br 127
(br 112
(k 6 10 0x9b0f69361b93811a7886e1e2ca03b83650f11707a8d807a8db9902398b0518133370f3f22c6e0d8369e2458dc3c56424d1634141b1e62c14cce343365370f69)
(br 116
(k 8 13 0x451da98470e04b280d9197bc2e2cb29d8247b46b1b80f509051646e04412190f505251642887a972320a01d2eb26e673a016444a8d8641c5c833060e055106c2635972bee6e4e028886e1a9dc8b4e99c688b0ce2ea832371db2acb480e01c6414d61d2d51f90c828051b0142e99ac8c9f681d94c15cc05193ef2f7059731b164dc01ccd64653cc0363db033a9f03f302119fa8fae4c37204be2321b8d27c0f69b86e345c190db2833ab0612414790f298b3165c964dc552c805131500f113075119773f)
(k 6 10 0xb05370121a5dd640d21d6eeb2d605829b8f83327564dc114bbe74d22f4dc03d67504c6e61e0a8e0493f3182cd80fc743f22655051900f51282ce85fa1ed630915)))
(br 111
(br 99
(k 7 9 0x23cbb02498468f2ec0aeccc4f23c021f20064c3fc808f691f0e40803269eee4780fd9728c343b9301338d035811026a877700780c09a9270f9a4a0041fa0e0043f68c015d03b0f018f3365)
(k 8 14 0x28b20151c23acdfbb8482ec08b85b0485df85d1701a1f220a281b8e22c24d5dc2ccb834ce34044711e0a098d08e0a2e21c244788f0d8d0500c25dc9447dc8552e952110fd470631b1e0a673a23cba5308e6f80ada1c5d4f0f90828a105154c2083e122ec9a28030947c38ba9e4a00803c203d3c2c010241dfc313d8433a43ac8287cbb800f914abb87c83a8c3f51e5d338d0cc5d17482165fac247b47f87256569))
(k 7 12 0x2474255d1141069d148f3b331aa0a4b3a4788aba408ba4a0c4140c74c14967413c30bb3a2ead91e5dc317075128986674ce342e9296c2e89e194f55a40ee4d3a47904bad226cec5c209c91e5d3b338d0b68f2e9f983341390628245c19161e4a03a4aeeffa014967417c9504176a4339b066b4fdd53f)))))
(br 179
(br 127
(k 7 12 0x2b9d87c1aecc7c8e220195159b73c80a0e2a01e6c05eaf21f364e0153dc07a81eae60a399d87802e1f623b12fb03dfcec0f53982838d80811c2c5c839db98983b046cd3b01d5c3ed9424079489ca20ff0d2a1d83d6c41c6c07e4a1707511903)
(br 115
(br 95
(k 6 10 0x71192fd1d43f039740492c1c95cca33a8060f7200c1d073414a88fe109f6b1410ad975868a043c297dd17aa3c4037f37b0717)
(k 8 13 0xcda9e6812a1ebe3869d0717174e228d6aa23606c2c3a5d8101903cfb5bc5d0f513ef7362e0bad26f0700336042beb46b5077bcd456517432056dc740087e4125b98075f55784e68ccb74d8b9a90624b0121071d0310310838c918dd5a8386b9b532745d14d4719bfc3d40336ea3c615c336e0cb29197e85214ba92a910706d522bc3c310c63c47f5fb07210101f3617c8641d073410a882151052d60087cd82a032cb1e6420be454431f20ce283e680f9b15ca4575d1f5244ba28c3ec22148320f6a5d9b45175b))
(k 6 10 0xa720ac8a816060555c5710737541ea120240245ea0eb6ae2ac502c0ee402baa466a870e907155b05)))
(br 131
(k 8 13 0x148d8d6ba28c3ea0e9b8d857bb1b817754f07db707d4e641092109eea0b1e2108436e1e2baa20848e5b8dd2c7407890823b3078ba817b3b704552d6ba5c884a5c40144d4401b584210b795ebc00c57952fa090a88d8046e5ac15b72b1cc12055640aacd9db80606c46cc0adb90424841705c84037505515de31ac299b2d40643c5c66462d81ea12be0e2e5ac2a036522f938185f091500b2a5f21074105c8a8a5d4116b2b02a7b0957cbc42ccdc3fc5c0dc3c494cc1d7404d74371d21078425d1722a211d7501f6ce8ddcb3171db77145)
(br 191
(k 7 12 0x3009386e19070111d5306f7f010cd3dcb3b530c14e199c88380eb30d65eaf6066061980c88d65eb8619919580dc45ec4766075bd9aa736360380e3e203938488daa84a9b9983808aa19838a8d622ba0549c0107dc740fb8ea983b376e0a474298e87e68151d044111d004f24e1e0783e3c879387d5307ecc76dddc370226ec36f0020792cdb49363726f549b9fb31771)
(k 7 13 0x753dd22004443c1bc057ec078cc0f27010f901f26682064ccb727ba45be8c3aa2005bc372dcbc5b66600a2a7e111d1662e5996e1e2db409991aa8d8225b89b1b01510cd26c3c4043a4fc05e46d6eaaba0599a8a2de176e4a358743c2949006e65981f279d9db9ac3c879adbfdbc1a6decc3ee07de43cd6ee13cfc1baf9b481e5ed351e40a3e13e7e2d237b3172771))))))
(br 168
(br 167
(br 99
(br 193
(br 136
(k 7 10 0xb7bd9983a3f115cde1e0eccd3e37340e41e9c6e2c81b73a70035a731d613eb44f6f034de34940127863ce81e5d65811029d0f9274ce34dcbc8d17786c0bd46cfe40d9788386a4f257313a03f4ffd3abe72e6f6615c59ab8fcd6839b35b0814f1f14e9e0a39abe38176879fc8344f0301e9)
(br 181
(k 6 10 0x2a87855038e97a80f10f90f58b61db2a0a55c0f30030daf333fd2bc14c18f582f3cabba07d2a2f3154152f53f13ff054069ea6e94da80283054063d6206cc3b42504c0f10f330b5d)
(k 8 14 0x1d003752f0ecf787ac1d2cc3931ad03b5a4a3e2980b7b1994dac0040ded8c0504aee0b0768180301375d0f102154d481373f17b31803c43e540521eb775ec00aa8ea076a008060180c18ddad0d9ef03b037560ab47ac00c07742c37bd84fad0781e00d6bd83cc340500634ddb50ff9d95a59204be672c69fb9bbb87c80f9fd2b41ef6569c20287b53055a3d60ffad42c0f107801af9438036b5aee4a07add40e6cc8f35db3c15d40ffa6d2a0a1e058c4ae0780d6a7680375166021e0782eb53cc010780b01adc13741bbf8031eb39cf6b5327)))
(br 203
(k 7 11 0x1eb09b89787c6b09e721ce98942ed13c4cdcbc711283cdd48403d182781b5a98c8ba0d1741a1e22e8798d6034bcc5e0180c8889862f070392f6b09575c401e6df6e25d2517b187805e6dfca1e7ba1fcd7d55e0fb0f004017f1c8063d60ed9503c4a92879ae80721f06632f6502f8ef0f0751eb83006418d0b006723780c887980f0b63e5c31b)
(br 93
(k 5 7 0x1d803755d00b5d0f632541e07c1843e1e792a4b9a360bd8c3583cfb42f770353)
(br 83
(k 6 11 0xf7175021005c4bf43d8c2f125495cd251b01cea87983734439ce1800e68db180ecd0131ed3df346c2ab8baac801750725e2375a6197431e186eba5fa770f25a30bdad61c97b44a5fa7753)
(k 8 12 0x25c25933706d18359b87f81a25015220789dacdcbd4c065c43c1087ae875c3cf30ca725a301e1bcf0018cb18d871c339a300cb887b18210f5d18746951b25cd00f8992d1bbb280c8326a109fd87aeb3c251d40c929aae9ec129ce1d181e61c827819c979b583c631c494725ea606f3c065ed8c0e61c6f0e8c0dbd8c60e61c6f0c7507b41935084fec3d7497340078636ea12b3e5400e0f339c30e455257175003250f3166393ff4ebd84b8637460e5d40f309e0672d61297a99788129a8368c255377d5)))))
(br 115
(br 111
(k 8 13 0x410093ac8112eb38859a8003961ea6232e24dcc830e07c89491a310403eec443fd4c91e3bf00bbf0fd9a8169d0441b2f3008e6365c05888bcd7239016e1b903ee69ee39bfbb330066a5f301606058fdf88107ed02bde0ffc9e69bdf0460634d409d4c357b110447c1f8fbf5b11e47dfefc393a00decac3e0055410bf89c74440312a197b2b0f81e273b83a27530b70205cebd88c6802059583a222d8b9270c8742c7efe5c5c02f5a4e221be40bd8d8880800858890822085cdf40c83989220eb38922fa1ec6c4405fc02e95c47302f5a6b0b111f6f)
(br 195
(k 7 12 0x34c951f101f14ed35da8f5938b8c6138bec030fd2be4cf3ef8d170f082d60c8195f3066365c1f1084302de2e6a1c7541213c85bc1d1d42b4fbdbc5c9e0408ea824408b83e191fb6f3525002dac7c42de226302119b547810d0ed93e35591f06b11211ac7dbc0fdf821b5478323e7de1ea2f620d65fa330d65fadee206a3f2b2002d2c6cfacad89f596f1739)
(br 87
(k 8 12 0x143e00f7f13c689f6a22422e2082123c219f19177b3501cc6314642fe7c3f1319f7a06d4843785843c21d44c747c5ec40fa7b8221544414518890808a37b3783d5043505ef1a35b108f33ff14c692b7f6a1aac440c683d6d4ff40f92c85e63fdb12fc10efb789643f597b83ea3fd3ef63b53f5040da908fc8325609c844470ee98e870f1f7b171b1c4a52c41ce2de629be46cfac98a2377d66c42c8fca3dc403f5fac6c3f11d7b1739)
(br 75
(k 7 12 0x7d8c07c3d45f6c0cdac2e3e22318bcc6fb9208108e8f8b817191080c94fec378b80f67de3e2edee5b1052b78b874c63e0325810952ebf17eda97330e2631f6f0162ccfc6805d8816f63ede2e6a01f2662e09437c11933ef257287a816108223f8ede4b33b1082661fc96543799d180f91f90582f5973f101d1f6fc7177b1b)
(k 8 11 0xde020d5bc5ec46a807a16f010cc5c6c018de0203b9ba8b26f0086f6d1bccdcc6c2c83f77fbed506baa14a423f7bede2e4a06e1c1b03378de13efe1c5c155d68c0c87f9bc109658b7f0e2ee2006ea1e2070bd89c80c818032500c04720e3601e5466008243987d50320edf462ed066362947f221315cc945701630f01bbbbf02a3639748c55535971aa72358702a721c90906214ef0423ef1b0f56f177b)))))
(br 107
(k 8 11 0x39fc91110cbca50e280400d080083999bbf803b41a0b2a0e2a3614bca035c406b4008ebf80171318a938020ae0e020cc740d7961d60ede62fe0661ee20cc341c54e41c5ac0e72c503c54643e85859073ebf801631d4260e0258c518483da8fc946533b8010b02802039cbf87d8dd59078851e68db1858898267df96518483da868fa27005fc4f0082c880982a781d0b011121)
(br 111
(br 83
(k 7 11 0x23c671875ad1ca361e20e46dae8cbc41ff8c010ff2c8bb82eb71b885c8fb5888217503af6fe1887c9c00cb81f277b0021a3f7ca2ea6084041f00c083e2159174ee07c9ca500ae8b8781b5706c0e4fd47c54a00f4ed0d270eb1701294e20d88862a5171fad250ac22210e5fc1cb58568d9adcd72223941a0ba502c845c7c07c88ad250110f7fe51b0133)
(k 8 12 0x4adf3f8a56b1f0d61e20bdac7e34bb01e1609e63e16e21fc3c44bccc3f89c444d9286b7e09c3c119b8d0d1706b2f1f0165e06085d43581ff2f78f11f2701fbf0d4bf28b81e01ba82f0181c4c3aee0e53f740b280ffb8c2c7eefca503a3e0b1a1a0171b4a762e4a0c7172b2ec3f60940dcc0f518264a5e174a0223e168f0501f251dc080c85d181b0b2987edddc8079ac447c05eef7e1a9703e5339d))
(br 119
(k 7 10 0x9401d39984aa70954e07aa1776a252f79d812c08ec440f30058b7e0081600bf78ec157cc369c5c0e50f30da72ec5eea73b171021e05c7eb49b26cbc40389bb90e31d7bcc78d3b1705250060186d394e0be049417494772fa502c2f77058d3b339d06406dc9034a3e358fed020d016220d01210d6ae01396f)
(k 7 12 0x3b0bc0c9d8ba982ec387017b16187a82400998078d88ced4ad2f1173b6528c03634ec5d860942430c3ccc01004076201da8b9db28f6819358f8538135e21e204c1879ac0c0640d47e416a6ee1ea0614c11019287ac78280ed28f8643587a8cc03849281e2ce80787581c54fa10ebe3860fa94c115650e43b7703f1e16319ac354d5c3b01d19b294e3c071539016f))))))
(br 175
(br 127
(k 8 15 0x25df83504cc2e1e2ad02b320d8071599e99b3141f8287e650b8cc3c1f829f780a0f77034d8234368c3fe0884f3f4e81c78811994f1050e34a11ad17404cbf5c4c63fe1ea601e06dfe03504cc56aa8b8db981f150184a4dd18159b652fd00c25cebfc87a8088282b329614c0da5dc24089c4941a822964a1a8936903e3da00c7b4fc3dca61f208a5c68110021a1e2977eee00d54cc69077e9199965c0101e3fe063da7e2e6e01e21e0e3e8a85abb81c4c6a85da47f460fc1d8c0c035519)
(br 107
(k 7 10 0x1fc2a26444040a994137704ccdc499115d04e228215d8c572640444a332818ba93bb86e66e35a2f9a67f0f7132016a4566c028a89b1557d308457d30786dfcc519a331402f0a3c0531151307)
(br 131
(k 7 11 0x1f370c8bb40187d8661ff0f13713e8119909164720543703a5028581ea120e09c13a9abcc84ee35a042fa0485dadf604868581b84e08120a1e21dc2429b98c4fcbf372eb030cb6a5f01e164f130741)
(br 111
(k 8 16 0x174774107c331100f95b2717ad027ad1717401c783e01c7c6809352b4030987657725122ba0fd6a3cce741751e1f34628d7428c961c5192a784e2e87b818e3da12415eb0d2b47c01c3c7d187cbb847bbd181f055d338d0412e8f68fe930c9561c941c5de8cba66cad251803815d0bb022e2794651ae87c801971c64c0685d553eb01005fe47b4934f0e61ddc1a6b63c008013f77177a301493015d338d05d7f91ed1aa1d86518420759547693015d33653f)
(k 7 11 0x569741d9988f055692ce9465d0baa3250064b3a09e18190f9173144781ef93a6219338d0a30923e7494095744f0c5d53d569072014bdc6219330e48149b4bbc68478292801a30065d6874139d53f)))))
(br 179
(br 127
(k 7 10 0xcd0f07c0b84c3cd64e1ad3dc33316b4941f018036b57628b92a01a543c40b02dbc3c046ca4658195c150be2bd33614d97b614c0cec1fa9abb98033b26d5c2403ca4041c3974b6607fe955c7c0f8758078314c243455bc21c3ec1c078e380fc70eb3e8faba2a03c7e4fa1fbf992aba03d5c0f3f07031999)
(k 8 13 0x1d0184852b8e9f140385d339ae3155b0334e033155e1c267342404a0c42e623c56a5bc389985e7424def342ea60cac40c9282eb78b939fe045889864d40ea5a8c6d94572e857172906c3517c81f2bb7d886fb1130c97e85d9902bd8b7a984c36522fc60d80f5493dc6c040717bb742f90d948b8322b864fc570c828291b05236de191599cd5b0325fa05362b60c8fa832a906ca5ec5c00f2e640dad829fc1735494a31b3fcd87b3))
(br 131
(k 8 14 0x636524c81927175d0360617410d2b31703a3605c75c7356c0822e3f6331b0a55a05c456c96e200f0b171f5d370de04847542cca7545d753c1710452b797882082a8c56b637cd0ac1610c88661e6fa0489909290dd040c2940ca4032b110a414ad87ca8c0f9ba08b8d81be595c370b2eb0ea5202a0802d2c381ea07321e200dcc5b84806365606e8c4f06ca6ae4f32220de940dc6d041427ab6641b29b3175de3)
(k 8 12 0x4a064540caaac82afa0f8886e03d4ec32373f2647337a8fc87fc27e085ce80c858323ffaa17d8323fe1ea0b80c878b9a882671ad206ba2b5541bcfc543cc0a5bfc3d4411040d3f39330307d40741dcd1f37074a30ee680b7806154071cfe662200307c49c669e61f252410d3c734cfc5557437a3c4529ee56aa8e8b8d81207ecbdcb30441a977eee4c873d209c2c5dcb09d55cc62accd49613aa138b327e9056a7693aab986a6e2e26694021ac9dfc06cc91ec703d7eca35b8789c8a80eba51cc0758ff876957dc730de94342dc7494b9270b1f6f71)))))
(br 159
(br 136
(k 8 13 0x168172d8d10c0b8683e5827968982d4fa704fab2f0383fe5309a9c55a78030fb4587ecc5cb42f744883ecc60e1a69c0fb0b1ff058a7da80ff8187f87d83c13cc5e644b4643905a9c2e879797680e038694f2f3a71560e7218c0f85d9968b83887dd582eba5e26ea2e8391f9068b3171c8f8163300bb3171c8f898160fb1662e3e1e1f4e40cc652de644b45898c59bb86e2e8a1fe244b48a0bb1878394b0e4dccc1dfc4b0071601ca87f8772f5178390ff17817eec6978c587eac6e8bc62c63b518e541c1c97a93c770793cdd2f18b1bed4791f2d27)
(br 132
(br 111
(k 6 9 0x11e188b8278f07b788f0bc5e21a4785e2f10dbf7737a589d1c635dcde09826621687dadc5d4c079785da39676e43ec6fa10e4c47db733)
(k 8 13 0x5c863b7172963b27e525cb66ac38ab1707755a41cb56320f233064ecd65245b6190eea8311d1c4641c474367bd226607881d792f0f24e01a1e2321fa01a321e233c741e36ac298e8ec0fb14c9c65c5dd2ce4508c8de4e009270d1ab1c380cafbdb9645301fe3db5614de50eee14c7b63cc0f55f7270732fb9384e3f21d6593b1e4b2a1079c30f52705690ec3c9d48d6305a91c542315b8c8f21cba9563217b1879bf100b793ef43e181ede152b99563187bb2b493a5c785913812c63da9d04ec70e0f2726213b294231062931de581f12f145270f56903))
(br 156
(k 6 9 0xb213874b3416304e5584ea6123a04dd575c47c5d176805bba78331e0652cab4f2963d04076d088b4a0e4ef204e26d25d1a4790908a2e43eeac9c2c1c755087ac3e22addcb30f5274103)
(k 8 12 0x2ac9c72f205fe733711e1f60a8a0b377450ff2ac749dfc15cc80a321677e0f5e5a100a4c9ffa94c4158563365690aecd647ac729ca3f22cc9e2b2165a066e68a2ac7c663747c1e33cb592b0fb014278332d0b774647e7947c40df28bd1eb0cc3ecc60c5e50fb3308a66771eb135904c1f62cd147acb32cefc1ebcb423e86c2cc3ecad14c41c0bc7b40963e534957664394d3a0e6ac4121c2516cc72a74d35600e12414504eaecd94728994c87115a6ac0ad0514412db38d7708ac64ef281ed498ef2c0f314ddd15a4114ae642b41b30f52703))))
(br 167
(br 136
(br 115
(k 8 15 0x8b7892113ef066a68a374445ea331b1bc7f26e03fe3fdb3e8fa22fe07fd768c5316ec49c1f73c7ac044ff49c1c5b16ed51633ba0d5bcb607a859b15bb5045199aba8fa160d46e1fe0f278b06e8f5adaca1c7c5887a80ede01df56c447ec6e80c4ef0fc858114fd04ea716de6e91eb03ed163203feba49a30160587f8238e1e6d8ffbf8a6b1273f92ef05ea09bfcf484f058981ff0ff273f90a7ba8b1900f58b08d883b98b8260f83ea64e14cbd49e7f3202e66a60f83eebc22c40ff538b0f93853bf14c3ec38e38f807fd8c39f645fc408b819b79b88067d53d53f39)
(k 8 12 0x722486449752f0331a06978b85e8d0bc3f60c81fcbe307cbe345c718b832752f339d2ed4a38d4c7f33396f16d62c3017dfd3998b617d38ba98051716de42c4766386d38ba981e42e34ec06ee9d69cce7409d570e0d570e4ea04938134e62de9e027790b0276a86bc82a780b273795375350fb62298fc85ab28bc6c4a61a0bca533cb917f394b0dc0334f8e0a9e19819430bcf216b2274bc488cbc8280d1da1829810685276fb4e062ac67c383ce8f0c2edeccc33c3490fa6601d5b884f3109f46cf2f113dbc01dd998dd7d1753393f))
(br 144
(br 116
(k 6 12 0x7e729720a794ff4fcec5c9f85207abc1053c47e4fa4e03f940f2729db1cd7217679e033b19de5082a6176164ee51985cdcdf0dec676cd1458e194ce59d1f96245b34f)
(br 111
(k 7 10 0xb3177a7680bb32cc5c6f2598e0bb3b9b1037a2d9b9be866a50bc3f7721f876892271793a2e0cdbc4e998bd89f43f41e5431bc1db30dea639d986389de9ccbbd3b417f76ef666382713c72ee42dbec46e858740bec16ee6fb327411f)
(k 8 14 0xa379dbc80a86016c6760ed9432b18f69633b4a3e02867c9828798d411a2ec6f2767e09d0c29ac458a09f73c3a4ef29601e53321bc7ec5885878826624e3694c1ca5e3aa17ab19ce8dade029f8fa785c866820f9e16c1d149139859ba05c7ac3cdd0743cd42bf3c9e1d2ef0758c274104f9e1d350f30912f13eb09d221c3977216a60167de1ea05b7ced8962276c73c411d1b01348d8ce8cdb52ead9624153451fb3)))
(br 152
(br 116
(k 7 11 0xae30c75534f12e1b3ce198f947b409e940bb94f13c373309f62a7cb3a0bb62c2ed91244532fb14d14372985ba814c5d332a3f214ddc6a2985c59383745488a6414c8fc8532ed8be506eae5ca78179d1ba295d98b33505363e501e3eaea3fd3b2e55c3355877273e9041983d525d54f3cb303c566334905c9c17994f3f)
(k 8 13 0x276ed87e7ef276de92b720dc73cb8a0b10724dc9b812e95241fb6091072fba56f0a5916283922fb9e1eca7668a62819f2b7895bd52d9a2ab9cbf8b93b0a6826e172926f1e06799a49bb7819a4c89f81a5907883f33678ecde929672864c80331bc3916d1239e627e03e441ca661b62de4a81f2203e476c21c18e5bf916fcf1da59c8e50e6de4f421f94a1e27612ccc3f31394f79))
(br 132
(k 8 13 0x6531bc9d8f6a740c6309ced5c6f03ed646fa1274de4f1e01795360c8e905351724e771e0ec141e06564188c82ae6742709cec0593e783191078cbc8186603064c40c54c9e7bc12665337907e180f335391393f005a10ee1787a8293827795c8cc794227014efdc4f2de37bfe93c184e71a8d62de1c67bc74178938c8683209ac827420fc1e607193191394b0162e44dbc078e8652efc03f4cc5cdd2f04ee674031dcde263e20ba3c1f999bce41fc1a77968437dc8de72621c6de0e3c6b1b917bba58389cb78cb9d5a972a53117532737)
(br 116
(br 176
(k 7 13 0x9f3a328f3869d2c42e17894ddc53d885ce5779d4fab03b6505c7b4ff58c0ba78ff42f5580b753ea9e79f8a62987a882ee3e8b807c59759163f770fdb7e1707ab549d3fd1faa2ed8e2b12e54c7fa07e33b6253450b03d42e5c979820bb8fc82c3c376a83d4255cb10a68aee174fb3)
(k 7 11 0x66568a059768649d016327e0cd98f58794f12ccea2cf28f5d082bb30fa327e620ea8a4f12849e2321ff4fd3e82f13c333ab3e50e53b27956321e67e3f23e20eb22320ff96746065243c8ffd8f2d08911908b226202f7f2999f87ff6693423d67284c0cba9883fe3045cf3cb421f60f29de5ab0823f366376ac19a33f1f107))
(k 6 10 0x28330d489f82453c4911f1a32c5d46403eeaec52a4e9ef20175b45b3156deb31f9c85d60cf3c3a47a2d99b9560dcce3c0bee83ed620fc3fe6c3391b3197f))))))
(br 175
(k 8 11 0x19e51b84463a9009e52700d04ab10443099b8125f25d6042867e2f91731d4d784e258532708f2d187e09c3fd465f26304e3e09cdcf31e053dd17274f11ad0227e00c47941f11082f5211a35d991a5565494c663a1471ad2ba012ee33c745d4c4f303cfdc54d1ae8a98350c7999b842113eab43728ce50cbe447bc84404e321ab501e3a1f6ee016261da9016ca370f8f434b07fc3e0e98d3214cdc9c4418ed4bf61e03af3aa12de4cf9d0eb02768d52d4ddd7ec630f12743e571)
(br 179
(k 7 12 0xa90f8524c90e2810a1c3895a94ca2818178fd0182eb9070a9172a73454e6c3cd8fe1ba36be0bbdc39141d045bf1b882741148520a7361dc645a399b3052be04e86191bb9ac3052067f331b5f070666c2954d5cf2116cc440d938a40e6437acc062206f8f79274371e5)
(br 131
(k 8 13 0x1f4292097664030b31dcd5b12c5c86a5e8c5499ae9b93dc42d8a3cb2be1ac4ac0065211b95b9585732bbc605ea08b7b368cbe561dc14866bda2f32f700cde13a3b92b01e05a30a4ae65740a40e8c4e0657727032b007e6cd6cc5fc86053872210d957c0c1d0514044b79a13af814a8c270e5b22e6e1958086665213b904edcad740b89e074605d7c9c439b04527938195a08060a317b3084e7356c51ab85da4dd1bd8dd1d51e6c3828c5c856c00c3ec4c2c117d4f71ab)
(k 8 13 0xc5d144cac2c68c0bd89381804ddc2e4e065654cda08310c5d4b7348e68ea4518b82c0ebc8490b882e02f52f1619861ea2f6613abdb72148b998d8de088a4bb67320d9bc0670c6e076606f664e06f6606221386ede33432b064361b95dbc15dbf0cc59d33019c31b81d983a0813430dc4408a52825d039901e07754379cafd93a180305cdc0b8eb4821afd9aacdf49c45c54c098092c81833034f73140cc0d0dfd6e472365671abe5)))))))))))
(br 93
(br 163
(br 131
(br 87
(k 8 12 0xf687e37e635f02a221f618fa80f3195066906d3eaf78a84e6af86541e6b54d20c9731f15097b3536c62114c454ae1b657bf5f04718d5cfd6140a83ecaf0f95fbfe302be6d8dfa2b6d38cf0fc6fc20ee883a22087813dd68ccb1af87d40e87c8961e6171b496c7c62b83e9cc54240255efe9c6f1fb6d0be0e05dbc123a3eb48da0a94826565d7668b6a01f362cf85134decf17054ae1227a863c3d3228df6217bcd5d385cf6d67)
(br 79
(k 7 12 0x9027241aa642439cf81d608ed8be6a12f65a8114c849788058884bd8f78133a8e1327d73e014bc114bf3e0af60990eb9f051ef17bc0b3a120627c249f0063e9f097b03b402b5fb59f00c7c24bc44f87687f72f0fe233e3080c7c25ec7bccaae27c9f6f92f70167d07414cb3e41b5b3)
(br 71
(k 8 12 0xdb9a120167c5902a580fb6c894bdc24fac1b7340d0a2079a7e2120474b15090971a27d2c2414fadec9f3692c07c7f58cee02af622495fe4fac1a0292c3cd7c267400c030ff6a82cf8ea4e8c467ce888284721b68145431224fac0143fd9e8e779d22416f6061233c2cc09a6d4695f3db2804c14becbac1759dc7b467bd9dc7f426752cbc088112ef20dcd4f962fb183097f90ddd9eda368a80b251ff57c2187b82c6dd17707fb0725cf030967)
(k 7 12 0x3842b0a01b849f27c0c3110c0e74140f6a3a745424144cf110900f74cf1500a8397ba6c67889d42a8e12be10c0c9604812bd65ee08606131aef3a3494e3bb4d58294d0c30a1f258b3eacec30d9f3eae086eecf030d9c30f69abc28453b81b484b38fe853ab876a7c03fdb5fecee7bab2084b0b12c54bc33db614a52c42f8a0075f62cf6dab6765))))
(br 107
(br 136
(br 134
(k 7 12 0x1340f301d5f365ec3ce36042c88212be1a22504151d35000d8c6d58790f3530db7ed8d1071b02691aaf9563ea006348301e6bf6b0235e35b07603fcbdc07f83cf4635a6ac7cc7b08903533504977e30021e6049a8fbd4c342b994341107826a2013efb12d)
(br 120
(k 7 14 0x1f31682d5105aa3621b71ea20bf260c0b4743cd940b594741d5116c83bf2f4f10cbb61942e0f2dec678bacbcfc2d32432df8e97dac08ab8d0f98e91758c30ae65e0082fe9052d3b0079c68957e24730879aca5e004fac0923bc60ed5bbac594b4340072d3d459db00f14f21e47592030535)
(br 106
(k 7 12 0x17a62a08d2f2010f66a1d97586b7e0ec7f4536a9a869782d17a485ee31d01adfe6ad95e5ebe2d8bd6401e66a5aa66dade2da822d4e340edfb4fa4bc145fb45f63a4f89969281d07bbd8415f9d1aca2a600972011f1004261dad10524b491006d7a09e42c436bc0636ac910f71f30be22106349fb58f5b0ae22044b7a441869a40dd33a494c49d0d20203350d2df6bfe98b2fcb)
(k 7 12 0x4b4c70b7965fe36b9c683fa41ad85f0f365009570fb43ec2d3365b5810041f973459d8530f98fe8005eead625a5a8d6518de30b4bd94345e9f584026a0ec58968e3772f8b261dd6d9786b2841edb080497fb2916a6026a4a005dc77dd0d54c195640cad012f3f))))
(br 166
(k 8 12 0x7cc0c0a4251c678a64a0f3090308e1e1484871a397d8bf12b2026a089dd1d808011f7b7b8d925298090d7b4f30013b8500435dc0cbcfc244d4ea254705504f76b7144a97c1d1cc4488698c2f894ea0e8e2445f07557901023af99eee0e5e166f4532c8a6625e4880968182fab85b5f31010b40c441444bb83dc1af187cc5b62044879b4c698a6a6200f640313e35f2b0329297c082b92848557b02594bc31809686817f48282a97cd8c65a0276062af7b9b680e177aac1848472f0beab063a4c418e884dcef414167441c072908e0e7955013515)
(br 116
(k 8 12 0x6829deaf9b4d427d94ccc7cc5c9a9b4b41acd46b3fb900eb2b90905a6a0b5cc1216c20380fd21505f67e9d11052f05f3b84868b202c25840a31809a8637322c128210eaccf072346b2207bb1808f98cf03ce454c9d2980356ee5a0588e0e1a594550ca6975db35590b5c20485b09c245858fc04275dcb43f068ecd23fa3b98af6691df48732fb05bc21f3076feea61d6298a6ef16091772d2fb9d35052f0f001cd0d13f220f70a397b6028e602166a13a0a7615c05027d65c8550b1d80b2841d502dcc68a882ae40b48809a96868955a63463351f3b1)
(k 7 10 0x593ae9250221d473505b4302d8684178e8ac1811732f8345504584d67c5b07f434111058473150563453e935bd0c25e1f3691e40bdcc151c05fd37a0a2a0bdcc1f337899345587f94c0aa9bb81e6db12d613b))))
(br 115
(br 116
(k 7 12 0x121f30d591012d0b40fc7f4b47c1f30059f878fe9442ac24163fa3e5af70207f43de5a27c83760f8516b14e447bcb6d6c49f0091fd2a808f9b4853e95d8fe156527c0f99593e096f91fd6903b49d2d3ef013d2002fe2b1fd0ff013d28200881531fd1ec02c8a99f796c68a60afa4cb3e4f9a25fbbb28484fa64fbc9fe91789ec7bc01532db545)
(k 8 11 0xb40e0085bbd00cb88a287e1025b4ade00ab111810b1f3240f9b9be85b81295165c08d286380a2a04d2fade0fa8ae6026d5623de1f634379f68bfed47f02164207cb4d200e021208f657f217d002420a8a1da0225a3e07d6c1f2d0225a9910810a496b246302ec65a223ef70207cc5afe1f0c65a0a0c69b1f55b718925b6b623f8531f06301e905053491f02b7c9f780380bf8563e004845b11058d0b60e1f1585b0b47c0242fe004841be1ef5b019b1105b54557))
(br 99
(br 167
(br 101
(k 7 10 0x183e5727c7d811249fb76e903b908f2f5e87c7f43ea7c0e344f81dd8018bc7f48286f3ff085ccca15a623de4ef328731ccffc217edab0e6ef5a4d1fd85003539900c0182ee8ce524218e227f22c8ce1fd3188de899e7031fe901)
(br 81
(k 7 12 0xa9931012de05f2c84528b8224a03fb960a420145e64c40400cc8355dc6f177b07981e63fa21f480908161bcfac170798fed28fab8d17b1986a4a1eeace97f92a8a200af63fa03a22e000eb83f3f23faaed1671781fdab1799bb8049a8497b1fd1f8903)
(k 8 11 0x10b266f00403b45c855c04cf81b28213101442ae0f6819f58990501fd090f288e90f687f43c040c07b40c2431052440ff63011f0f300f83cc7f4c63c195ec841bc1e625a5111f571941e607cfac1e63da2894a3e2f43e0fbffec82c19cbed457a42f63fa0702067cb21017111f19c7f242620233d9c0547f912554f312746d4677700581333b83e0107f9aa8133530f31541da008582e5fb19f3c67d1217b0335)))
(br 175
(k 8 12 0x4d8085790b9a2e3c2082a3c1e55a07353180a3e6402417d9f585f7d2826a048fe808771e3e620fe805634f8739f5848f6a04942181fd0999010f8686276ae0fe8941fd690ccc6760483b9d998d94f3638fd7002850fb67c6909c7c588f054c9886a07b66499beb4f33b848395e1a8d2010d424cf9f4fb478781157002ee9ae7d3ee25250c0cc3477124ee6603d7f3cd4fcc33ebd126a637b0094f33b8f68265102d9e89c935254103)
(k 7 13 0x3b4733b8f07c1a3b5703d8fed5d781fe4787baadad120614a82034854a123e10494420f8ae0a922a52877222b8ec3c20b1928096f012df963a4355c08bcb2f7691fd00a8209351298956764202348cf3533d3cc256797f441fd0d30a6aee24af684869329f8834afb3cbdc3ea3fb5607727ecfe8a2f7a2d21ed02796668f65efa26a06b430f5f63410367)))
(k 7 11 0x1fd0070eb7d6f218f0849901310fa420148404156e6fe421090a1097baf587b803bf908bc79d88f0700f8bfbb8e8cc7f0ff9109a0a9200eaa0b328e0860a2a8338d0f704505430ff9f00a02af597b853db8d1fd8f06a022f03c451fd0bd0a6aee2288e86ab3f88a561fe121580ccac3dd3ee7c53459363c33ab3b03)))))
(br 173
(br 131
(br 175
(br 120
(k 7 12 0x2ec3e4470c352869f61f83f43a9ab08606a501381353182a09020c86d940ced594658d0e6cb02c26a87f02007732fb0fe0e04d4152c304354c12c35dc2381807035eb2f701405318d9d0775ef9d4f8e702630e625af5bb869f86213fceae1df040cfcfac03eb8f50f7cf8bef9d5c3f95e8ae052fb2fe7c0eec12f2474175e78386204cbad7e6305413509)
(k 8 11 0x20c382804a99a8a664ee87365250b009357b01d66aa60a96c21852cce195b42c4313a0e624eb2445760a8e042614b350630e45896e6c2160c52c2741d2cd4670c634311fb8705c50c40a64f3297ae2aa18618727d805439f00f7cd67afa5867d9037748a00a9f66a4a19e143f2eb0fcae473ebcf09070f6950947ebe024fd4d540fc249ea6ac45bd8f65306aa722308a60b6a9606a7d6f627dad41605530906b02bb0a28b18e58288bd50c4ffc0b4fe5d2840d7b85e7aaa61aaa65d60d77093f4103))
(br 183
(k 8 12 0x3956360244a1b075107428ec94d6eba0aec2321b094241f2433f4d8421e9812361141c5b1b2f37301798389ae80703090c33e09730510300eda26c30a4a085214d7040c241a8a80c1418e984d8a1741d0aae02544730d4275c0d8764188611ebe73f8120ed5898a8189a8481dc95833f141cc7b2b72ddec5c81938cf0913deac6c3681f7f7056a21f73030900e0bf5b40eac6d5d6508503ab0ae055f15d87254d)
(br 191
(k 7 10 0xbaa617482a6df205357082ee0782131a2fc14c0f063bc26d402c95042b57305f45d11b578a7602217983a6495743d879856ef56daca07d642220b180e2b20bf9322aec90c02557041c0acc8fe13d92bb55b056636110407ef9d842c159044c1714176fa56459cc2d854a10704140c5d08207821fb387)
(br 199
(k 8 12 0xdbe453b309f27cfadecc9535727c4fa9882f782071a429be17db6fc240bafd9ad8b35b086073a709ec003cb2bb302af8e18268fd8282e8fd8281ce929665993825b990584ac10d2d7cb35d1ef09f051ef7b1741882e2cec6c38122f116d7c0e82bd81d057385fcb8353005d50acfa16cac4425b432502e64f56103de9ea1883de34838105014252c544f8280ada2886d27ab9b08a60f76a841c1810513b8372960153ea2158a683820af9d3a3e0f69a864e8059d772b04d3eb4eec9b332bada12060282dea82ae5b40adcd84145745f2b730509aea2bb94bc535)
(k 6 8 0x412f8635fab0d45f85d64fa4cb1daa982897d2c2541cd03acac326ce60953ec1e63f6be234e6414fb083ba25cd7bab87)))))
(br 115
(br 167
(k 8 12 0xc5cbf47ec0f8b99a980333748a63fa7e0c11fb19a99758021f25d5c1f198fc0c5ed44cbb93a3e608ae3f1a0163e067e1b23ea610eae3e2f6a3de006665d00d4cfbc030025e2534b3eb096033ef0a2329d601803272f12b21c6d031f00cfc7bc941f0190e9d25087252f10da073aee0b90e0f307f84bc414ab85ea0f300e5d7c2feb76a1483e7d7f0011fb198fe8aa1f00df8252eb07df1a25bf0d65d635855c12f312dfdacf81a9a280fc39788511f5129f83de3f097026fb00f978c38f7c77b779fe82557a9f596c1ed409f9fa8850302c963de5b6d1b)
(k 5 8 0xbee35a896d22b8dada1c5d17a8d9075f056645714c0ea40578d291fc34145))
(br 107
(br 175
(br 120
(br 81
(k 7 12 0x3fd9d252d6051a0a1254c240902f30bcd1c6c37d9f791d56f6a71a05484a38da9da80a1cc0604638eee702127e3fa0149d70629b545fc184eeb6cd40ff64b9a7e6198334bc18668eff76a1321b27f3814eba909257738c16bbd58362d257b65)
(k 8 13 0x40a983ec329287ad3ea195e76c195dc9479b581950d440a98a6650fb30ca72a36df60883c8fca9da8bd2fbb75942fd0191ed1f9e9152e6165841232cb024a0120e0a6b36a088321324bfbbba08ee3dda96929a8c95314cca1f61071b8620c6a3d6f61294ed6546efc111927e03f813ef6f7238d801813b1fd2356c29ea8a61f90884853d59f508305d5db2d85f030089681f8429bbb98297d992020b29de7f07026a5d62d77404bd809a9b56507e5f250127dea103b526b8cc1bd9a854bcc68a7d276238176c1bdb280eeec19f80a659a895865395094dd53b51b63))
(br 99
(k 7 10 0x156ca0bee06e421c363502e9051026a1053cd56c60dc287717ea047f434240f2764e03cc8c979a95f50e9d51b0b2770a156f23fa1bba1c316063ef01a061ee2641552458184862326a42c64f481b73708347f4913503798101)
(br 106
(br 225
(k 6 10 0x128661a06c5a0d87ccabd8f7863e903da811b5f1079958ef4b8f7e1881cf0649eabeb60275f5790103465f0a5c3ac4f583152feef2c22086ae92d03037221eefc36aa07597e63e9a94753)
(k 8 13 0x277743ec6c7f5d20220d7767ca89c4388883870ddd1a4408daf890e3df860238d84ef61a1d604f0203163fa152f206d3ef2d8d7fd2a60363f24c8887b81273ca600e1ca97d3ac3111cb5b8d14ca910e5b744ab75ec20cc45a188ee5a9b089531bd9969d0f65a417f75303048875e5952277f71e57d54c04d4030fc8a61a13a5f692224e92a0360c12c2034ebd80d0918413069d01ac20bf52a5a41037f7084c2015f553351862fd3253ed8c0f65a0601350068b5381bfe9062cacf88300c7ec35ec7bc068fd80d1fbc59d8725))
(k 8 12 0x84214c8083220ed4eeca5b06d4d842092825049feed4eeca9d0824a5a8da981804bd8f7a7403ac8077b092502d4f10935a9806b2928ad79530127064534c80803e48cb081a088799508a2dbe70d3a14494411b53030a6d20957dd9372458ab79532d8093f09521aecaf22c8bd6d93e0865db7909030b5c31554c6c090b4ec3620d8ee643ba43804bd8f79cea66a012822d4965256100d5f12d4853254881af86ca53dd85094dd5381b51b01f6c5c081835537927010b))))
(br 112
(k 6 8 0x965425b51b2ad32104fe48428bd8d86812ca84b6a6684b2aabc31b072ad32223f81429bacc83aa788ea9aa63d8ec530dab2712a4a4abd812b7cf49163ef244169e6ab65c31b03)
(k 8 13 0x429a8128fd8a8e98a15510fe8e4c8343f06a4851255583844541ab987ac2106d041ed86369a6293ccee424aa229956f604e643cc1f7e18de0818481905524fbc212381a2a2ef0422a4903a08e842038a8757307ef643ef04a081a880d238a8fa253a4bcc0c270269253034103f2063a8acce08280a1a87de0efd227494fbdcc3f02a75e18fe1913986363e2a21387c4277300abee938207720af041d60828661d609d8913502216050a8e81d098282216a2420767de429a9b4cc3a320559425950078220a8895c10072aa24b8601e6a3862eb0fa8491d25704955125b51b61)))
(br 112
(k 8 12 0x558798d4033b0bce6915280c34044ffc350684a89280600c94d4608b8ae0a026ac0c342f1a69b14d582e3ff6597c69562fe90533e2f853b27005170d2b8530d0300b9ff97c68177d3ac282fe7165d7a4ee641d80e143392b0fa43382e5eab810ce1bd21f4ee172c03145962f00eae041dd6c28050d12e1aae089d80a07d27fe1ee040bb76b0d57d20cd9d870a520fae041ad5091b)
(k 7 13 0x4a1c3694810480d09570e93531176e9354b9d828a80fe9ff8a5bbc4298812bb9ad571abb730d03e291fd811027614ec81b85079c881ad27050d3e1b7227a982867d01b1b3e0a1561e70202f2fd7bab05e0f317ed5af586a7c092671f0d25350903)))))
(br 158
(br 159
(br 91
(br 116
(k 7 10 0x12207939580ff090986c1d140041574a6029ca029f797b9168f01f17caee2ca3898ba2e97b8c27de2741d1c6cec070bc245d1141c4ca611de402128380f72e1894ac17ac89d746d54012ac8987da440510955232aba5e1646c755d2b19)
(k 7 11 0x4e3fa13a284e04b9b780819616282d875bf836c20276548058f210e555a91bc5355270764efe029fc840454f28ac54f28adbc0d8fa94c2416506e7e52f158cb0a580eb0501f143c8485f65d0503b1f90561013100a01c168554154146c040983924e5508551d17828d96e1cb2a0287d89805e5912f0147da179a8da96aa32c200f4231cb1280501e5a947))
(br 107
(k 7 13 0xe0d0cc3ed2b620756ed7f97281583b6dc04baec43503b6c78c07335d1ac2b0ac2b6ff9f0f1c7523a03c49cea138ac3c043dc30ec9c6f24697a837a7af963ccda38cd5ca5ea0fabd808a63a01f63aa60bd4ac7d5bfc3447d4a6e3010aa5e6e31d2f11b0ee07b98decd41a07b8d953773b01d0f9e33647d41f56ff1b2f)
(k 7 11 0x2b9fc5379280305017e59e4c41d858c0d8f7801929ace806fa0193347019a847351ef02a032f9d0500c58cd808c2164bc0c08eb2c636030a31c1e5483e0c1b61016f3be500ed012507d48725170530103810121fe479f7801808020184bb83a2e1fe5d8d00903010e92a28da00a421da7f22c1ccbd5bbc730fb2b03011bb3)))
(br 131
(br 175
(k 8 12 0x12c0b3e976e612220a73896e615c442584318a9168e308147f7028a95c243d86135530ff14ddd2c74308c81b672f83fc9f70a0566c47199f25823abb08540bc57c3fd9e06120e00c977200c26160a84f71b0b730976d0b0a6250b0aa58cb08030b00c16308552c308f88541b1147730962161013354b15190694b038b0501632c44151c3f32c14d95494c2c0c612491c2bb08c80e08e58973a0a2a12ba00caa2e609254b0b024158418c6a0a12026e6c205017061fd094b150438bef3c167ee61baee431604cfc8a29858615157090341)
(br 183
(k 7 10 0xc2870238b82b486171c6a161c36949220e186173c61238a400c7f5a41c5d7b67c02961cf5ed6d03b4360a5473c2b5ed0296102a887cf1836a9d8715a56c11c06da5785348aeb63082f6e7c2b8c5431a38280cd4241345719610aeee130a03e120a1855d945707ec161c9400c24d46d5b00c856187e30220a05256c38a03695d)
(br 179
(k 6 10 0xd46d850d526308cb4841b5b3006618d05ecc0bd98fac3826ae904140157535842ea881f5d578c2a3960541461511d35085aff03a0a6aba3080aaf5e5b8bf45717515be31ac090745)
(k 8 13 0x275e09cee12a3c6138196117ecc120e8a07d6c1d198151d0036b2f12b27005bd0fa08062f72caec2575e20841533500a02afceb0e1c150dfb50257d84ad6c411719a8f185315cbc4245faf85f290bb7c9874e075ff4295ed2ec1d2fc3e6ccbc42f6ab68a3600f84829a809033fbb15c27c241634850fd812df2b613494288182810635341456c30e1b6e41344e2a036d00d2c2404e882a3a00d440b01a6e5829af18e3348ae00c14aedf3765ee006120a59c3966cb1a03a36fa3b03e0a0263e2112b618725455d))))
(br 127
(br 175
(br 107
(k 8 11 0x533b8b04bb8051501a485303271ec19caa454c3305fa1f691535d0cca6ef5201dc0b7ada85daf64a187b23ea01bb2c24a365ccdda18c8e02030f30a9b7f90601ac895d90394cbae601c5998d83a83d67145c83ef9c075900789bb82a88182982adc7e45c8f89721f7ce0cd94329994d1c3301e1f61f1538314ddd65842a84c41b705313417559106b24ae296a954f5611d409da809bfbda86902132e9fa98a620da80d531ff95051519)
(br 116
(k 8 15 0xed95865a83fd4c03fd4d3cc8e3de0e659331cc8e77533b850ba6a5301a4a3ef0249e6479f174365323c224a5f60b3a3e926550d8241646ca67da770c31b299f68a6ee8b164a9441f949a7d64641473138a68ff07b8a629ec87fcf88b07593b690071b1f9c9a1c408da2c320a6b0176b3e4c1636e602ce58db3e4e0463698b054069a4cd2eb2323c8141519049f7b7b92600869a473359d20a7649853190d00f1b93693ed00a32093ef2f7003879020a36e633c7f4240773854b2329e6011331650b0e771629848408b30a7666144147f4598719773f)
(k 6 11 0xfa06c175b0554cd403fed4d47bc0d47fc64b24b8a84674d20a8e074da9a8f7897733f15478476c8787e5d038639fc18f247594fd079598534ef8d8319f82559691b18c9153a99b013b)))
(br 179
(br 168
(k 7 10 0x73010042c7dfc0514c2b5213454652c07c733f0515064df1e06ebc046c5cd5202f647f1c26c187f3360a0276364a6364d0581e320c83f4d0b3ef364d90b03c645307ee616269d8073f193ef2f700e323646c9a3646c9a16078c9f689a1b236e629dcc242c4d3b09bb207193ef4f303)
(k 8 14 0x1b487524033482a611d190147e18407b2308b2064a763e00c7c1d9fc14049c014023fb201d8094e1ca802d9b11baf032060d98a13cd340c6412c65841b06cec671903693302f624501206ce1658402e199c0da4308280b8a115621d876652f722e1f488ece077a1e1140cb113a687617ada8feb59502c473bb11b010376a0053ac009dad80a2b623a0e0443c4711c2c12a580a762a3a09145470511ea40703c9c014545ea41953dcb23fb51b3b019b))
(br 183
(br 116
(k 8 16 0x27dcc9f4f3238a2ee766627c090cc1d147f40b3be0cc7bb7d828998c8682c98662986d3cc2cc59bf268e26b7ca627773b6909a3e26a884d490730b1fd1cc2ed4d931b0511b934f8c9982987b8d31f5003979b98682ed736fb331b03e379f264589ae6160381ea2324382c0780a9ae67617aba9a02ae54464fbdbdc359f681993c5640a03878db981fcb67877d217685da16199db3dcd3412268070f751194f30cc4e09b3c3256348041c269d82edd90b9d7256c83805730f1951773f)
(k 6 11 0x18a02c0f6f1f0291c15ec3b24d1f01f3645135bc9c01d64cc0747b89c399fa9be8a3359690e61f2038d15f51bee05ccccfc186e7061e23a6852af616f1b3b01))
(br 191
(k 6 10 0x327032fa00eccd20a0e13766f603c954880838309db78036604e02033b692bc3166020e8cd554c6c0040ecc004d414133b09c1d8baa8df330703695d)
(k 8 13 0x764ed2a6d5220ec3c5ca92f1019b05da0d488f27e023480187883cfc07644b1f8eaa8d90bdcd43f1f51f68181d2f71b2c23f2215a4851fb254d90f31cf848d977b0d004fd2c019d8b803410e831c34dec29603d933511b152020040c613b09edc9100c027e36aa12c5400c6c1b658c99de83f083966606d20aa7b0e9788911ee072ccc6c0ab020587fa582938083324c640c00b082a06763e9a01552194b03e2a12c2c04eccb0c84d0b066e42713a3f60181050e64dcb0ca7989a5ee7de1372caa193ed03515d)))))
(br 115
(k 5 9 0x5d810376a02951b50b8df1ad8411f50bc3808bd8b8ba950ca5b01170745)
(br 177
(k 7 10 0x53092c81804e30a23fea6490c8537f908e621f9a998d828013500957d906ccd940481804fc00bfc8265d604df80c9aa06ffa4618705250d41918614ec3f1b16c093ef1d8120ecbac14d4bdc3b0cc6d3c40ed3eabee0ff855f8015902c1fe81091fe4196ddf8325d60a6a4a2a0d807bbb9bfe140f737f853352fdbf00b1ef61872575)
(k 8 12 0x15e90862c62032c26a1507619a907e44e8fcdf8a6350d550882a385f250f61ee18dec5703c64957fa417e9281f22a58e4a1eeee1232f6430b7f928cc6c1cb50672ea60f70ca4a3a53a65257b1220a2446584d6a61fe255ec24ec95213e325024929aa7d9994ddc74189080118828a6423fa02a0a3627014c21521db00b16095722c1249138459f4e66a0fd86a7d84aa6421c66aa6187644adfe331b0b0050f0380b22062f8135f4882b0861b702f94e35e5642fa55cc9529acb0853bd0513151941))))))
(br 168
(br 131
(br 175
(k 6 10 0x9005d09a8480a6296c2208260e2a06832ca30c385cc60c832260f8a0482f8487b84c1c2b84a64610127de0244ddc15557407f9602b7b9dc4dccdb310a7964f309e841377094103)
(br 183
(k 7 11 0x2534a51f01da072b6103e01cacc407050932830bee898c04c2838fe8291f01cad6c5415c380fd881fbb503ff63221f175ed9f053a2631798c7b203b4a5221f38d0a561f201ef0a0e290a47ce34295af6ad82c82984ad7714874f8cf8553877d30dec9c6cf077db05959287729859828500a3fa03edb9e8ec9a8481288858a43a86cd14d250aec205d92b5d03)
(br 199
(k 8 13 0xa636027c1744240e35745d2580612063d1030900ed0540a5824fadec0cf2fb73058153834574140c267401f0ff344bf5741b4103090c615048875e8a0818284eb73106e702d56105f6061296a66a06ed441a70050ed5d0ba9a311ef7b12c8507ec7cd15f15dc300582ae8184106dbe311fb0ae14946a2081882a75aec6e2cec3843e2829848509a3f68563b303e3f63085e14850a58ecdbe402875a0daa0147c542ea041714d430e885c8709cfa0fe8856b3117f915a290f9208b8d8171d05ca58ed4045fe4acc641a75b)
(k 7 10 0xb315c0517593e8093f035d2cc412cc5d64fa1041d1041e66ecce8ac852fa379ab603e0a99ad0540b5ad9948c2b326c7dec5a70af5a99050b3170714bf8be1f15cd2141702d94b766096340edb37b0fc59b2a9dec1969f147deb35b006ad993087f65b34bcd8763))))
(br 127
(br 116
(br 167
(br 200
(k 7 12 0x12fa008287d612c80404be8020a3e200e1c680287ae80200828daa8c5595c882b9051517296268281b4b4ecf98c1028369a7e0dd9afc2682ce9798a42e92825b7d928d84803ccbfdb67e3e0adb2978a2bcaf9f55f70efa6af811223262d7b4c3fcb3db050f73)
(br 146
(k 7 9 0xa960369a7eb35f9798b105cfc5ac6b5d05c6e740c55d4d253beb8ee5da123869407e4bfe949f053ef0d6b2157858b4a27e9417053ef2f729405ac8ab4bc207e5f6e60b9f782a7990a0fe9491052f02eba2c43e6443f6773770f)
(k 7 15 0xda51f98b4233bb93a1ed1b861503cbd7dc2f0913b621b0bfc3f1f6291e0a1ee6178027d274149c270673a293ed508d84b9db100ac605da5fec5a50292296bee09364d936414fbc5ee70b148f054f302e5daeee61e7fa0d91f733f3e803423381e4eee1f21604bb10fc6ee4a452c28a5855f7749a63ef3a4e93f77050f3b05cba0ee2e0a4e6c8978a051b55)))
(br 179
(k 7 11 0xc8fbcb9178481e2e464fbc194f30668407e33860a0119a3676e3cc22126287e0a1ee7a3320bb402b98792808ae97c3f64629281cb1d9094122987f84a1eedff3e0d165e283867c5d72500ac8be17c3402dbdc24fbda21e24889e60943df4435fb4fd3426715721207fb372c51b29)
(br 183
(k 7 12 0xf8fd53e3ea0360f90b06f2c9f27cac66941b16534dfc13b3300f9a5db0c84f30cb4494a60f909b96193e8320a672606cfd4d91dd7dc7d46ca69bf826676138271f5314d3ec133064121f23fad20c832ee1f883276344bfcd11f1b9103c874092819733b0667da2bdcf446c2c0d8a40da69281a5dc247f4bac7d42692c38d11b048730f190f9013298784dd11b73077d94d19330d3f)
(br 175
(k 7 12 0xa4e550760a0797b98a0173a4b2505770d20a3bdf13184e6309f689ddfa11b0a6162aa798974206d82ce9a816964a4f312e85fe41307c82c2592aabb8480a1300b9f787eefb20aaa17c15421fbb9723ed0bad3ccbb43f0f79919)
(k 8 14 0x9f2c3204ee796190ec0b091220f3cb730167e32dee0761ee6268c97b9f78264bb72caae62a8c9f68314155f7cb0f74d154244d19a10bdc0797b87d45c155a4bdc5f848fa87e965fa03dec7bb133d15d1b23ea2707b86155170a4cc07bb7f882196c998661e60c8b9f684e1871556840f90fa80f5d0ff64bdc3643cc0e67d68d0d4b0f97b016ba6fec97b82586a0b5c0f16fec8fab7f80f91f80a96820febe68cb5d0d61682d933d11b)))))
(br 107
(k 8 13 0x401331b1847e47e0ab06013092e290e65efa62f8fa8a83a41cd05402cb852e60266361a0546c037a27e2b3603ba2361eefa3e81c225e0fa1e63e875b08544abd80f87420381fb999e882802e88a9382a325a073190b14803acb2d4e280a5cc6dfc04290a65352c209c6d6a0670c148d8331b0d5395007e68695297074525fcb868da98190d655f02f8c86e38db19053f1563)
(k 8 13 0x4f836958f1405063197d02d98038398f7a14958c642c538a378140537938d1731cdbc31b986c0143d8c225a163e02fe0d963193f01e6fa2a8de6f32f34d86fdb0f171783e02a7f20b1f3f2d1362d00a2a322e14a3e61652d80b1f21454fd740a8b8de0645e7b5941bdfe57b46f175bb107c6100b322abe23f8643c399a87bc1f3f0b53638f01155578d8224d1385236ce029110a5846c3ede0a444089fc8b2163e7e5a0146c61028b83626f045d647f7d5339c2d26c88308f94ec80a0c70f8518f0abee4fd2d1f0b63013b)))
(br 115
(br 167
(br 181
(k 8 12 0x9f613ecfbc94ce74129fa81da667e38db417a8b80768bb779fe8871f5128813ea7a8b9fa9f82b8bb7682bcb8b9fa9b56ed401f36acd057e11f158bb7788703b4fd45cff4dab607fa4ada1299ced88220fb668031f0881da7e662d9026f73f0d60612b18feb817ab1bfc82dbfeda8062eb7f9cf00c11633f9281dac70034ed737f33950b60a4ef1fc055b4e8fc8fea1018e997051107f054ed184745700e04571efe11f01fd0b0321fa4bb0ed3f177b)
(br 201
(k 8 13 0x420b0652c0fa98216f5b5714d3a0625896b612df4c61481a9da8f601855030cb352cfac9403e2eb6c65302b8f8bb183ea6df23d808864a51f7b1763198c60f8ba9c6809c7d40fdfbd8b80a8c94a3e2ec6b62b87ca57d03e2ec6a76a0e608c990bf94c08a5ce929f782201657178f057177b1121054648703054110500b2b8bc7813cb3d889080a8bbf8c8918ff05685a2076a04e0ea5c783a22f623c03114b9d251ef)
(k 7 10 0xc600c5c01ae82ec61e3e06f0f35875fc5c84531bc6f57016e605afb818b9389631818ae0c69ea3da062e8f64e1966a59f58962ece807ec7e43e4e06a67de087277b1701f0300c322e4ea60223e217f0220a214b0559d0f683f3e7de87035d1ef25)))
(k 6 10 0x1859fe0402ab9fc05ca4bf25c0da8de26daf1d883fe6a5b485682ab815cd4b1b5b1ec2d56dec5c5b2143e44b3ef1b87))
(br 167
(br 107
(br 136
(k 7 12 0x12ac4611b18447eb94c5cbfba879be8764881eca320cb3c0d9299ea65ee13d7a461730163661f194c25bdcfbcb90082533d3ccbb41e5d67da179ac0556417c882afb8155904a1e60bd20978ca6121eee062d41307e18d91a48e18098ac792d88387f0f04a163f005fcbb418f3a4a05611311)
(br 146
(k 5 9 0x2c9cc0c018d86cb18a84a2f030f04aba2ef02eb630f35b98065ea60a1347e20903b9)
(br 116
(k 8 12 0x3b5f76b03c4043b9ab441655304d6ae121d4d6a60a02816055cce83985902afc630c28d655e94f51d4023ab094d888215b984f5c301276e40b02dbdc242bdc8eac27da2e6768418a124b6a3f01f64ab19d04b2af7a2360595dd223c2caee95902c9eae620825772f11a6a04ba31b0e33cbc0730cd1531331929f7b98c6d904b9e12bb97f482802b186d5c46875b9dcc06f64eeafd20206f0cba34574cf0fc8fd4dbfc31929eca612ae8a69e61789684bf4344978c255377090f)
(k 6 9 0x9eaad0107d730b0a8ad8400bf8b2129f5b0c9de04868ad08551501c956361009954eb012c23f20da10638a06808954eb16c7e584749f8ae882801a1007d6b18080f63150527))))
(br 116
(k 7 11 0x95ae05a980a0b3a4043cb92905d338aa192fd25350909eab23e9767d6ef07f6041f4f86d281e026d8ed3a4f514dc9f686cab878369d27a8a6e4e94e93d41edce3c2443ffa4043c14672e83cc068f68ce6a4a034671ed251b09d10cc6700f171fd81618cdec170f301429b9033abf487809d80974c0a1c00879d8054f50043c6709352577)
(k 8 12 0x1b21022160c6bea2f0da51f07d1dc34255c571880d093e876828a818ba4143a45dfc8494164223e05dfc85ec195c2223e4b020731f310535021af3a4d4140bdd823d372771e3a55c25c36b43662045bc04c28581b319d2059ff8a45c34226202c4404858091fda50d571f011e93344b1ade2bc240283f4ab9080b0fad3f4625e02f5a5e1f10c68c73f90589a2702c7d3f4058f98c280514e380dad2700eae421fe93b01)))
(k 7 14 0x13262191861c310fd1fae026150e21cfc3ec318f48ae81bcb078dbcb3104f223b9f84a080f73fc9729e61ad08c5090cbbeb843828c8ea07b9949425740282c13bbed95c25043c43b8367e014d4544aba0870b4f506f2dccdb3101b6a0d9f86d02859a84a097581800a12064e8217689e6444610af5b32c60657c1886c0c3dc0cc6c2d8206494ee0147e0615c3991307)))))
(br 115
(br 167
(br 181
(k 7 11 0x32c5c0f98b9fa83e67fa1073411047843f4ed177b08474050031fd5d3f33bd00f0415e3411b5870fd4b6718cd74037b6f75683f1033a2f63ea0fd47d4cb7b0fef65d62e00deccd247c330031f3cd12ebfcbdc16f34bac032f1b56d)
(br 191
(k 7 12 0x15fa43fa07c5cdf2b62981e6cd07c5d6c7713f3a06bd616c5dbe4fbc01f5b1739bfd29f41f1589eb03275707c03efeb62e42608182c686d02ebb43978afa80bbf998673da923de02eb2f33349530220447cfc45c5fbf86cc3e75d89621f172f15bb51fcc13047c41f4903e5)
(k 8 13 0x4414ae058319f878fe81deb040b01692063e01197050155c1fa48ae1ed19a7e3fa1e077ac102149570880949031f0871fa114844c20dadeee6609b47c4e3298cc1fdce09b40b1f49031ef0f3304571f02f4a064142c064b07d5e34a51240c97ca03f4ade03e2f3eae0f8768da9603a5fa17ab2981f17636f91c35a4392dec17318177b07ec1fbfcd2f15b3043ea76a0ae2e420922e420a2b8fc680fd2bf805bd4be53ef0423a01e0842045240ccc033e806ae108879f03058d0060a4be51efb1)))
(k 8 14 0x3fb871619034509a0649548034d530092b03455d01d2bb90829a9953034e1958c31f9903451b02f82f9ab6872f7ab17eb66517dbe4568d45015dc904bdca6b62997ac7d42b46f19146c5eb46ae97c8191705f2060e43b94119b06d0e0695fc31be517d141d0417d379ab61047de362f9870c5411b315a795340450e820a3648a07cb32c63087d217f08a56065789c4591026065622cf8614b019e50522da2194b03690f016c21f485fc490452b2f7730854b1b22c681b6819611d1f3))
(br 127
(br 116
(br 175
(k 7 11 0x9d822e43e342270325f63d7a904c910150c3c21d78d23b13a901f7961de7938a9951ae1f9130ee1a862e477af521f633ee45db22323e64880c74adee77d9118b1dd9e45092e48a333214a1e7604e0a339d45032cf7b0a70a02879d813d2891ab1dd4c167516fcc077ab059d45bf2d)
(br 186
(k 7 10 0xc7321d81fe17b12d18d7c3f1652c319dd2c633f5f172216e62d2c2b169f99de8997ff1b612430d19ca6630f18c32455f022c5ef86c1cd10cfbe8a5666d232e64452b03f5339d2d0c73255958b4ec678657e65a0c89eabd0d0b64534fc7c345644e564d04d0b5fb04e179e5c907449d452dc1)
(br 65
(k 8 17 0x853303fd8c319f854838acfccef4132ca61c2b1d289a035354c4d633f1f09ace41c103e9a318c61e01b0d67319f6aacaba74699c582bc36f857168a268c8914318c4d338b1221b138821e87a209e2c6195a1a293226998c8281ff86a188b822289a3266fa164344f54d244630d432fc4ffe2acce462c268d8050f0da1e89320ce0e669a327e4c89a0f9dca663dc3cd594c451b0f98798995385265b245633b69)
(k 8 13 0x132588f98a6b107f8a658998b969320520f16677a3447cd320ee94bd44fd289a5de172083e62295bc99b484e87e1e5a2e41c110a3ef228853b2f70ee843c1346cfc428da582d3f0152c3c0d9fa14cef425e043ed1b02d331b9da505b0a762e4b49a7e3e0b4ec3cac85a4b05014cef441c10242d26a66947c299998c2b45103b6961162c45a59f08a0db395a64eda6370c27aa0819415f0cc8a3bbd2647c1901f5399e903bbd4b0fa054d228644d339723e676d21d655c3803fc667c4d3b69a56ef07c1fd92088a0b4143c3f320677a0e17aa61e1f99798d1f1))))
(k 7 13 0x54948070500f2372325485f9f178cce952178cc380da5009ab6c63de20ce8582bf80fe4139ffed875b4836d8e7e143ffedb4d2a1831d2ccbc8168c82d630f0b4be7d822186419a52bc5316d2c20de5ac2a9092c69a3e771e00b63411b1484da14c80b79a94bc5))
(br 131
(k 8 14 0x4d13417ba7538cac2298ccf3ec10f89a26ee99c56c2ae296acba850847d65e158bc2e86d359d940adf5b46317a59a8c6158fa82b0ad74823f68538d560c414fed2856f92f70562caef18696d633538c2fe6b18c226b1876d380fd8a6831072b675b2654e108287f4fd07cc694410ac4d161587682bab3185db1674d6187c50017061d15040be1d04c1db09d8217a0ab867c1d1af1826387718ab048386d0fe8aeb3a689f112085e7edd1049e643f0161c9d6186dd15de313a12651049f0587451b2055cae84f566083ce319f0b864e450cd7fbd13509672b03)
(br 159
(br 107
(br 71
(k 7 11 0x2197a7c147f3e8794305692a42f3a8d2797f21c52f4678db68db793444d0eb368db798d1f108b1fd8ef2f5b98a62fd19a4b483f37533c9cbc0c34c780dc8b6af4691dcbc17741f997ba80f7032b61)
(br 43
(k 7 10 0x218ea7c142c82b4c79522f4f2fe438a1b5e46d865e5a4bd1b5fc38dcd861e56120810ebdb691a67c140c3981873030bc64730bc8433ba16178398fc8fd8d11f94aa3d8f741886e582813032b61)
(k 8 13 0x1841a4cd240d73030d31e47938c2369a40caf840d1085e7303614158deab08242c0347d6d23da1a4347bc34c58d31e00e64347ec1401995a40300cfefee194b273610b1a41cec44c34147ec1cc871406878cc0c3481869032b7f701a2b61e10243b610b8503990bfe2817cf82824095cc28398759e47f53e3fc28737f6569030b16e8fda4417ee86858140cd340cad85be4bdc3b068c51788db480630f08120bc342f7515b0858178fdce86961d5052f7034761b142c5830ff0a7d665696ff5eb)))
(k 8 13 0x23c028183fc54e28855eb46c78e867819d97d584582ee99c6154e28859f015b40ff2f0301e71b1ec60846a2281a2b1fd1a849886a05085fcec7d37805170921ee579fc5c528bb7faf587d1160a664261353b8f0d49a194582376d0c321d68b0552845c513f1a49050561d618c7f437a23ba297a91e028c97848451fd0647b42453dc4eab1fd7d07f46a12da37c9f66615be8b993174cc1e1a917c2052f4305c07d2af582f8b358f3b0369))
(br 107
(k 8 13 0xd0430b1972138281d4d7807bae8181405dd13cc886210bc7fb91633ec1058f00a438a1d4bc0442c57271cdfdec398e373356d60879841c103eb35736d1b090d5822fb905d3ef2eb7180895cfbc68b1f487de8277b03d3a765e09ae636491c6925327c1050301273030bc846d1906c3b10adae62f0b0db722f3575044213b14c7487f9dac67c1f908de83f3820a0a5240a60857c30f032b612d)
(k 7 10 0x2f46c06908f83e0fab83efe029a83e3507e043cc1f10ee4430f829dc7829849d2bb050bb9f05126e4cef4345cc6c55c69cc9c2768a4e083204e6836b906c270c06d295612294b2137e6923e03d3fa0a08774cf277b2f03))))))))))
(br 88
(br 163
(br 111
(br 162
(br 126
(k 8 12 0x23863923d66a0251c2e18e4f3813a52b82662a21223bce0e86323a61a62e62269a1881dc8e48913b1d15d92244ec747af9c3b2b8675109e7932263a61d95a6218b789b0889224b52400c887712488b43b894f3239188f04812ce3a11c4b89491e328481a7da1280991db0b42c08d06451409890fd2392211f1b22bea42e191e92764889d09732e4449f584a49a972034fac515f9092f903)
(br 168
(k 6 9 0xb601cc9ae2bad878b7612f90f701981878df323097c87be18261a207225a2f696c6f8f2b401f085b8131350040f1e30e4039b1a961ef6267b4c1681d88d7030f67)
(br 182
(k 7 11 0x3c2485a68922f90b771453116e1205474303e24717d8265f21f60be48c2fa612e44461705729450bb88962080423809f9ad87c4412f98f505c04966b68a67712fb0f0525f20663e312963d8131f1231142ee211c4dae5a11ed44f30f588e3e247231ea07c4bcc6603e32372470fb2fb4961)
(br 112
(k 7 11 0x36b9623d60f6732400c3f446881b4c1e0180f89aafaa38f5a2b38c3d3018bea22e988f1d7cb4701ece2dd8e487b838997b08a3d6eb1203de644ba38b9074c8185a233b4504701da9664183f45b1a468a66014c2624712c476f11c0ec53203e3a261310078fd350d56c2f60cd5ce3e28e03451eb03e222da84b733307c75d1c8b030f91)
(k 7 12 0x17b5450ff971252c0b40ec4031acb5140300e14894b04a17892d49bd07cc0308a12d7477521496663f02406095252da43c04c1c30ad5625235c3f5a206d62fec42d97cda831610191c8a2827a98a1b14314bec3ec91d302c70979aba4b0841610be4240c7ac03ec1cd607c48e45140327ab38780187e8b5148522885254989336d)))))
(br 183
(br 167
(br 201
(k 6 10 0x6ea04ed1f1d307122014c41d1435031eb011343b3fd1247ac7c570d40c6391c942ed013b0f00c220edbcc2e031f51)
(k 8 13 0x3aa7a60f8109f9838e928231d0bb47c12a887f4c1768f8231f111c1da4a3a9201a0e0f88f5808d63e34c3e20e3a8a019cc4f72988ecb044bb4bac057305276126953d47f0a4a0121d68e030fc3b5041768fcdcc2edc30bb48e3e2021eee01f1bce4c4077fa601f1277838f58087c071d45cf0060e0d3610e1d3611eb074508e0e9b0f010f8128797681f5718e9a884d4709412584ec7af9c30a4cb88e495682b83da9f8843472b43f1f1318dd314e6a23dd8427e00e1a03cbf69c943f1f18d0ed1d17))
(br 157
(k 7 11 0x8e0ba21d07524571dd2e3ba607431d38d1a436c69a42e1f2e0a2bea9bd101e1da3a7ea1f2012065da2889824bbac4bb42c01a8e88fa3f468c448b0a38e9a81f5703c1841c75243b4078381f228ede03c3a3ee00c7ddc08a54111eb010463ee1e4a8e8381da16ebea5b0a135471f10111c060ed1f1eb00ed1f9b987c5dc3c171d9145)
(br 97
(k 7 11 0x6983c4f708e3b1f698470f70f0f93f50ca0f8f783e018d3b4503a1d6172ee523e0105eb014504691efa5c043c911f4704a1eecf7382fd75308fce831f103350131fe907024a5e344a5c20be146abd60747c4d7507c3ae05dc1788f4c17c292e781d251f72f9)
(br 87
(k 7 10 0xc36787dc1171d707dc741443e525f207eca416de33f4d3ea17cc09aaf68004bf59f1a767f900098802763ef1a8a07dc75865f2460743c07b878071f140a28f5848e8a06c4a40041ec4430758045c4d8b87631cf6ff01f317503fcebf0eb81d30f9)
(k 8 13 0x41c7c51414a881c941105e1f1ee2eb2eefc114c4060e289486bb823b7e9e79a611c7ac0098e9802060e698e8b94e3b00f70f2929f4dbc369499fa65f30a0ec1d9fe8013b2f7350051d31004ed16343107c1f2fb25c743b4767ea538a71d3514e3a1dd84be34be41d0a73fd1f15a8d0103b48475141f111c743c108ecd81e2291c1a9fa8768be4741c3f51a99e5f25e1fa14e0e9d962ff27fa0e924009d8797b9a81e07dc1c69c6b88e83bcf2f2f98523)))))
(br 190
(br 106
(k 6 10 0x1f10c3b43482d0d2c075685e01d0eddf1aa280a19a6288e8f988860826a3d6220265b259788de88f0ed69022cbef97a9df2203d68b2ea71101026224d1f47)
(br 92
(k 8 13 0x1d3154425b89440745efee2ef6b0741d17c894714329787d1c3ecbe40d76a6662a881811c0cb644d63f620525db220010fd91231563c004a644b4cc2080dbd416a9899785bb7a8768610fb131aca47401b1cbb4036b01c0391c520c5f61f1d91e1f09471eb4508e1c7226b4102d5347f197818483a0b5adcc1d2500c774b7385da4b8318a3ada5ec20235f7c70187cbb40ea5e283e970183e128e021e0b7614b3300db41872d1d925e0cb91db291f49)
(br 71
(br 112
(k 7 12 0x17a7ad1fba60f8e988449fb92d540c0f984c45503cb8b192738bbd8e527630a5912065da2a92c638a045d3c7baa822c897be9cbec8b0fb79892e0fb4becde0bed63dc2d33a7a1061456fd1ae1e6fa2aa8613eb0388f5a29faef97d8483ed6f935fbcc2a703f65f60fa681eb95c7833b47)
(k 7 12 0x72c208e72962983c920f584cd600d3de46c4b4cc430e4396f10686316c216c5fe23d0a28c21f7a0e5859474044c4248884a38860f891645a397d922553167dcd711e4486a6218f8c1848188e1891c4704684633a6291f9cbec4b07e809714703a7f34b7765076462d0238d3b5b25c1b09780f6b018078aa20be4b77211c914494818485c94b09d8b647311f))
(k 8 12 0x6b430c47c9713d4977d36ee43b447a87e2c16a2b59880d4797681ed62aa4a5b091225a485117dcb589612c34062c0c091d8132a04918451d024766da597c7818b08e8066100cc37fe5e0480c58763e8e2192ea103e660b6fcbcc51c0321dc85e17cb82fdb4b8181ee5f21787c1f17819d84806216fcdf16c525c19df9bc1f5f9be3cd2e6225d34ec3b07edbe851c069c45a5ab449430041da0a72cd6623e478013b07696802b94b033f))))
(br 106
(br 218
(k 8 12 0xfddc796d5c0dfa1d71a0200d38911f37c056cc411ef42d1f310472d98df97c898228e81f5b05f74e069fc80e997a1f1331274178887e9d1cd40106fa2809881be8a221d6028e1fa00944ae03c02228e5a02c990131003220088a3a0cb8a701091450680587fc6d38087e8211f0080b2ef00b4c79a21304c24908e9a8d191122423a2e006440107454108f7a1232fbe350100b21268ea447cb43b42109d91471771e425e4b862570dbd264812f03f4db0f983ae04bbda40f1620e1ee1d014b)
(br 204
(k 6 11 0xf85810474879c3489882011d0b0ed082085a402163a21aab252c4bb7f348251084877a115051e6d200e8ba61d0104c3a3e62368443ead57)
(k 8 14 0x7de983ca807a18ae4707d39b3580083a2b4417d6aab2469d38237a6906b4e078469187e8b5165c040134c447d1e443687d5c08de9a43e8e926281147bd0821da4b693682b644451c7c4c0f0041c0f0028b5aaa122623e9a238be400875a59726900876a188f0ed2b9ce0fef8aee781348965de5e0fd397a1fb903eed307a76922dea38c3b525048474a7009c6988685a1eb0048fa62389d3df81f1f8288e9690434c4178887d1cd41fa8069c1b69da1a6d51476545734a483a6c3b418b025ebd9d004341fc87e8490f181694b25)))
(br 99
(k 7 11 0x34c559503a1da17a58043b1f224991f032ed0061e4c83dccf07b9790b580e90be87c890f81a4806292a8740768e89602003ce63a89d8f85e065da02c74861f0765e06924a0742c021f02f413525818018f87899530fa6a4b2f216b0624223cd21aa0988f844a09a8892ef20a581c5816430f82f3fd3482f35410349cb)
(br 92
(br 211
(k 8 16 0x34874075b6741d65230265e1d0bc8c0be4758469030fb0d0c23a3f8a01d2d4280cec040f8183e6a128e3495a0234806025de009a714036291cbda0b47ec17b080cbbc8fc26bb482e0bbb8c2e23aca0ec5f24b854e863c680868022f0433622eb8eb29180bf1c3d84060e8960f72f218f0c2422203dd4429b71842f0f5f383b4523a3e5da0034b07330df1e12e3da425b08184bbcdee5aee7b0c28b6b1e07ec352ef6103f6c28e1f6238172d44b091b28e896030891d01b291845b44323807db2c75929613610260e065e0847409b0809ee8e90912538e471f49)
(k 7 12 0xf2c4ad4507b78801a283e44c90e87db2830978051407b875843c3464c88747f140ea295a2e1095a8a5e3146f97fb6d8e3f22388e8797681f2ff6285307c3edcc7f72f21006a21699d8992178187b58e161086259983b5871c0685f1e421787585f4478c2ca5e6d5704c076afa84f1c0eddb1f49))
(k 6 10 0x63e0755cbbc56abed8060f9fdc0ed2ef574903e625701b5831011096218a08f802071600c5b078ab4c42b484c475bf43101aa94a09db16cfa0957c5)))))))
(br 131
(br 87
(br 97
(k 4 6 0x611ff3c9a3eae2f95c10584457f2b31b3)
(br 105
(k 7 12 0x158fd91aacbe1569f61fe0399123ab22e7827d91b3c7ac18918ec493e05a2c39432ccc4fdd7c3f408e243f42cc8e24fec31d9ba67c669bc550a1882a5718e89bfa6fed418d34638a02c4c569c14e629ef8a02c4c54e73967)
(k 7 13 0x7c5d342a0f83e620c6474e23b3a6ab811d3435439f050ff3e28a6ab9c88e0aa693e86134547ec5f0f1188ab0fa8a3c6f6230c57618918079a19ce6af87e838c9f7123a07302866327d80e62e7d07039ebe46254463a5101599811170272bf9a6a00ef1f4cf81d3fb10736058c1ce6afdaa58308ecf83167e2d2c4c5703935d501de37f9f4b4d07415b08e6417f5131b3)))
(br 79
(k 6 9 0x4491ab9d8d26fb30076af8898b7b9fe3013678cd0cbd940c2861fa5f3a03b5729ee44db80a7d08e3b173e0781dabe1129ee923b7a23a2c02818540547432f234b)
(br 71
(k 8 13 0x4131349cacc36c1a06621228818d0c353e3a5117bbd8ee0a23abe5ef3a33c0d7733d7c074e5fc2af68617d82a9f17d848139e03e204f085f6624abe262543fc81175e799ee21575c3aee873a5e18c3c3e812c3123093dc4d239842a4ab7631d0721a22c0ed1fb4286de81da0e50c1da1a08ede20d07056dc1599098308e861cb7e845e79cc49540ec5872860762f3c120ed2fb9f5f11d1631434819d311243a9840a3a8e8611cbec1583092f234b)
(k 8 12 0x316902a86da08f0a03bf818ae9d150901dad236acc7bc062bd61fe9f6d1b42674022c2018628e0a23bf8c709154b9d2f08600c624d21c287c82fc2a7badeadb4031b41474f3e155c259fa41840656da09fdf2301ff626f91d5b689825eac55b50c1da3f8da35fa40ebfc5a5898156d11c160754a8efe154b432f00fc2e7b684327d346289ef8133f7cd0267ee0fcf8618b21e9ac73db48c0753486136dab6765))))
(br 107
(br 166
(br 120
(k 6 10 0x7cceca207ccedb46b9780a76060bced1c0925f9b6d05a0e022da8e88723283e6dfebd60ac3c060a65fafbb1a0b59494bb55c17e242ed7498e125fae2f8bc1c4dd8a24d72f2d55)
(k 8 13 0x2ed0d70155791e4078b030ab160b5545ef21485b07488b6aa028e05f5517c5e782f07130bd4c2f2d033502f397922d5a1afce3b55790108b835f00aec18c5813dbd72f14c3b2f3a8c667a24925e4a5a067e0c6445141026a204cbc65af40246beab5a08a7c3aaa97847688ecab22025a0897a8b19e5e621dcbcb40c4ef1a63d1c1c14c52240c07489ec04e304c3dc3ce35108c03e8adb3c2900c8c03e3135f2b))
(br 136
(br 134
(k 7 12 0x71f31ac4907bd02d2ef2502d8b0a95c1ce40f9b1a08784f7224941dc626c6b29208820f9a4d8720e46b6be0b9b1632d51005a78976816260f9b1ac0b1f5ad24b407af924658780a92260e5e5584d0f35f00ff278b77443cd4c1cad83e83af8262ef0c5f624156335231a21c91c4826496328f1855b2944929ee71da8463c8a9254cb40794c0d1ca3d24b48f312f1d)
(br 120
(k 7 13 0xb4bb4176cd85daa23153cc0d76d26b40e494bb41785a8216938e6e8b441076c69ee26cb4be9e2264da1bc8eb28a228818f22fc90c70a268dd3749624c66bc63cad861d101e92b503d4f9c790b2d01fd201f9c165a432f1d835e863b10deca5b392ac92793b6d)
(k 8 11 0x124e69ee016b2c7bea4a082ed0fb018aec78f2f194bb7d10c0de40f21a0602ef7d491d610e6432f8f6525016315283cc1897d8622d0f3cb811d85e0a5f4179a98ee84f57d02fb2f3531cb390865e0765f9f16116765e4a077165f96067e08104d7d6e3c219a818813a67c0f989b4c7886065de5e15e2c04c1f14c41da820b73f020ec354958cfaf72c06a3a5bd24b720944c0197891310ce3c767c21818b61f38f697905)))
(br 121
(br 196
(k 8 12 0x911fd7dc86178fea606cf8ff0a01cec58cf1a43f409cd97bd5886910f71fc2aa607ec3fcfe793e1fea64f857033f86d8969f5877669239f562450f8c08e22ff161248e3a865e33c8c91b12d6538407593bccb7a1693bc08e02bd0eb5ef73e13b01fe5a0290cbcfc3a82f75114711c04245cc5edbcf01c5e7655038b350a4ae43309163343b238b3510ce60a0385a2f91c895a380e63da771ab55715051d18327c7acdf603a6b16a98f5b243cc2fcd8bc07b13a85715e2e7c2f3b2ef230bd6210e7c020701cbcbbca25d622d5c5f6f0d7f5b)
(br 201
(k 6 11 0x1220215cfe1aa202b363d691652d01c7cc03544b4be01e6be91192bed64d8ffa2a39a19f36be4603544b6356c244b6f41d644b41ee02244b5443594605c60eb239edb235f35)
(br 186
(k 7 12 0x268e31d3eb1f3224e31d06189235f35d169b05fe3a865e6a38c740ec4d12465e04cae1d079a248d7d6c0f9999c63a5f15c431d2f3fb01d5f65122ca86de09a7d63e62f874890e979a8e31d03a1fe892f5b5301d53b50309b47ad94cc1f10798745ea6094bf466308e8d72fd2f2389074912f0ff2d)
(k 8 12 0x3fa7cda219fc0a5e03ac6d58f8954740748f8c0ffab1443aa65a7d6219121da25bddcc3e21690cbc00c8cbcfc28f183a5a018b747432f7f087c62d2b650a28d1f107e8b012886dc88beb1246bee6552dc0e33c7cc8b069c54c3b01d239e46ea188bec020a1550c030aaf2865f60199e87c200cbec4cfcbcd4010fb5b68e30804489c4bcbe8e6a21852a550bc9f84721cf88e020a03dcf60251047565af18e81b68f239e46be560080501730144c002bee5d79e17918389b4a029f4db69437f5b))))
(br 116
(br 201
(k 7 11 0x340b1fb59a689d0b13dcd1008029ee250713bd21da7db1919a848a9da8a66b7603cd5b99983dac26858769f6c63e608eea2636a483d6125942d8c124a5a256028d714510b6b0927600aa851750b00469c688e6aea06da82828b9e78d60fd12b912d)
(k 8 12 0x38c1fe0b4185ccec83761285a826b7a1047cda4cc27b853078c4929ab8d7c028438310c7ac2e441ac490c335091c4c1304aca32bb88cccb41cbc493581f33f3079b1849750b34d4f33ab185ad6e631868b1919a8b4944586805876e6c6466a016440d4fcdcd8c7cc1dc898cb4045f298af1618c7cc24079a454cb50403c5807e9e3b66a8208e6a3e26907154a7ae1205a1835a99a8aad3772d2f0f))
(k 7 11 0x8e01db024086c7acc3c8be046a8f3e128344735bd07cc5ed23f80997888a5e40f0bcd4112b3f839978882a385a368a6e6090b01b594ce25625a56c20772d796502d1d0726c04c3fc8cee5aca5e5b85a5f7a528552d796d153b)))))
(br 99
(br 116
(br 167
(k 7 10 0x288162e265ed7ae04550d0340e73f6c2f553eb01205f5cfec9472ca3da0e4eeaa0e4be240de935d965c0f80916265e57d7ae1f6503f0a8f07c2eecec4907e43c05908fe050f510aa861ac931212384792fb41a4859781797d85f12123582949790b1f1161fd30ac7ed2ed0f18c552f990135)
(k 8 12 0x33d0506015f0cc2e268ea414926475490f308b9301395f91099835f00826f3958a4823f1210d2424a1de87c26c980b18762087cd423d4d56d6891f5bb004e69f883eca3da048837d6208f85f2303c430fbc981fa283d2c60920e4a24af68650f0957c8c1307dcef2609858920077fddb431482c3f4504d59c0918c633b8f11e666b8f684985049aa18aa04e5814920e17c3eb33933a47b4024bec12bf8e64f3c4320c242c14c241343498935412f))
(br 101
(k 7 11 0x505efa085f4b41ef853103eb639d6c1454050b60efe1cdfc3c059682913af9c0531134627f323a60feb6e94d37878f8299a9bb4b45201ffd25a48ad98cc8080b96b28211247f211565348de3f76108e93fb03de05bc02a7f6cb1a08cfee140508c7e058c812d5b8f)
(k 8 13 0xb32100b424d6cc02160ac05bc7c07e4cb4ca350430780969940500a86074fdc3c04d65c1680b79c80d4174c02b76aaab437b464435475add55e4044216e04de01a5bd25b0b5bc9308bd53ed0f788b851e63ce4d7ac02c964c918f33f735011f07b293f8cf2f0be0c020a48c7e4c17c18065cb45f91681d70a0d05a0f7c2af7c9821669680173231338e5e1fa03e7d238503ebe6734cbd0402f1eb7941212d8117a1f2507d792f1542f43830f8932b01a5a0a03a60048caa1697cc9fb9a9c98807e04b63c26484091f35b30ed)))
(br 115
(k 8 13 0x292e1aad8912a82cc922721a66a56c2213108a6305a232e0a0f95ab81af0cf8353a46bc20a020c4e9054500b91414f8f9b4897010596a0b47bd14733eda03e3de002d257d234b2a28d4240c25c0403531075b0106282d2228a22862d20043c8a12061a6940c61e026a6902b012945091f062b669014fa5de0a29ee1453dc24bf685c1d3ccd6fae64202b3135970d45ade08a3bbe37c17596cfda8a59f8d575b397f)
(k 7 10 0x391be3c03a3e6b8a6d0fe208fa9167c9f117be826a72620860a6f8f1f422cf817f9587f80e3f341353139470c400eab160b1e6d08a229f5cf800ebd6fe8a7d63da0af14d4240c0cd96ac8b9f0482280b778c27ea355b074561be53bc7f63f9be7a4bdc31a68ffd2bd618c3a070b158450500145077fe9258f3b))))))
(br 173
(br 131
(br 175
(br 157
(k 7 10 0xa67d6621940c3102e2c3843d28190eae120d6b94fd2947e4430b1aabd6e91a84819f8336503ac1c0819f809350659427a8240cfc499d77049cf9571bd87e1f8a8816fb20434b5bfbb0262a39d3d413090335534b02988ed41fb763f81184610fd0fe0c8e05b8c7553027ba3f23770d1845aa983e3b9a9381a163f030937)
(br 187
(k 7 12 0x33f1a6eef60a918033f32dec27d9291ca82ed23047cb310308f4d7c3f0979609e90fc35c3eda6469776a600617ba27124194f106694262b521b59409864ffe7cc0abd296a6258c84c439880e32133ff0a6977f9635d5426311523aaaa58c90e29a5a1a7a82597e896861965027d87ea9a58067f761ff41fb9a4fb872371)
(br 207
(k 7 11 0x30eb84c740a87ddb8098286e8e1f60c45c31d709e982609e63d60f1cbd7190704204455852c30dba381b8248e372a0f921f8048390d84544721e7c11d4e44d313066552c155462ee8067e218ad4807050133b8ca7881c09471599)
(k 8 11 0x18a2762c865ed9f04886c523a5805bf10d0a09e7154222194dc52c3e471238373311c3e61402b42da873e078aa5321214c3c42213d481153022ea0c93bbcc83a9b998271153714bd71842e2dc558c04b1802cdcced4e3772454d2f241fbf8660f98519edb3e13e5e64aa7aa773c30d49981ba7de5861e91b979a9a5b88e98a11cffc1f979f38db7fa61fbf837330070e02c0cdc3e614238c8c76d439f0cc3aa573cf65f9d07ba5847dd0150543e74c37ddb54500d47dd1928f2a4a00d22c90066a3eb2eb95cf0907))))
(br 183
(br 160
(k 7 12 0x11ce4077b074035b8f9388e351b433ab6511ca262e089823072191cb9090306091e8838233687c7da6f3160ee472563d6360a807e170c240c09350ec295fc060f89d582f3c55d6d6501889d6e280b2b2181c385d0f5f388e23ae8244c5d2191c1f09033725)
(k 8 13 0x2507014d749475d4130beda876e2f68e42181928191eb10c0c265e60870e370f92edf821e58be321f25d3ff214c12f92918387f25086fe0349043072500edd2f8e9cadf4eadc41d2e803371446c17dd584641f24018490e370506dd3070245e65d136118400dd428818384819e983956559189b092c281983a289c11898d851d30da7b800d45d40e121ba1c143048c4d8495cc0de26c26e016da278a218656d13150fc9f87304240ee49f328c2b600ead7c10f4dd4740f951392b))
(br 191
(k 8 14 0x24db811a1db8460ee208c1cbb32155d403072d46525b927cb6720a8130903992b166d2348ab0fd4fb6b28dccc2b2d404f2d5255734f71c8b39d274470e1b57594941c098a8b6c97fb700e322ea98462732be4c952164ca3ab401332262a04ee584ac5b16c2404819ba08f84e0aaa9520279d1c2b26455574c0721bf90e0ae1c24208830e16208361ed043ec24acdc0c4cae424b32cd4d040ddff424820e07d9dc0ad94970eac024ca06da00d06ccb50aecc4125372313c1)
(br 199
(br 71
(k 8 12 0xc4ad6ecc62a887c0f8ba3de1cad9758733a0b0e03e0662121884c2b208c23d706208617b2b5110f0404a08126f3f101a160ac0c16131a3e333703dc6e9d1322195c18d799064ae7d7c6aaf58737e2187591134adbc4c58b082c208cc4e4360c62a68154d4f50944632184251847acfb44e33933e3a2dc723ad706522018fc8457401976a081501a6813995f007324d7b062091ef4ebb95a881d2f9dcac0dc0ddc04c3ed2206a6820e84a992b23c14b)
(br 111
(k 7 11 0x1b77c2bbf030127ea6d1337c07cfd6750a1212e741b615843e12bde03aebc205034b3092bbf0170ade4a00c4115c1a884347018412b61c10141faf39fac247c2ff7c245d0064b7eb0b138c2570ada1fa07d740fb048c8207dba8da0d088ba411f250b001ae80b0341091f272ec1420b0841d709074996ef074bcc268fb043ec8c43308a21f035d2b8d)
(br 95
(k 8 11 0xdf06d2b0300a573abd618a564602b189d2b276fc0dbe403007c24e209584b5f00d747bc309581f03628f7bd93e0ae7db4993eb230820a1581cec6805062a215b6e982b31028980a3095a59c820a682839612bc51044305ba8824305174824e27c13323597ca27256061fa0240bbe04cae149f8d009c291959770c4b2b45de13d938615d185ec59a698a2646567d614aa226858af142686c621f2b039d25)
(k 7 11 0x5f868fac1cb267c465fce8c1991ca987ea58b35306d2b31059198c2b8485766599cbf806e09923eae028ae3a2ba89c85fc2e282b0997983f6e99150fede56f39cb68268a986dc158a91e64309581e65f1798195f0ac748dbcc239d394b0fd5b))))
(br 179
(k 7 12 0x3f2dcbe134956e3a962ac3edba0fb9ba7e27fe0a87dc41dd1a8829659876fe353ff156977f96598da2a124ca144d2f8b771268ed58821067dbfc5b8e9a85ba68edad991ad8cb052af7417c1c9a9f609250bf961c5d43eda60bee82085b28827e4b9a076156e411b4b71f251f8da1f052387)
(br 187
(k 7 12 0x352c0321fb3e96be598cb4d19a9a56963a082067f8214c097f2f712c721fa016da2a7e1b44c960e47420d98e5fcbdc6d1c872961fa1aada1ca58a9f91ad83744dc47409025bd421e58240d7c2b18402aa8ac0c2dd2d5456dea15e9af96615b7a857a63889a56263a628d12fd0c525a9130bc123072c5d306218e68e8431aebe3256c2c54b10d821f037b87)
(k 7 10 0xbe0f96b81fd107f2cf6823fb743f9bccd396091f70963f63a85da74c74129f982cd304952c06c752ecc090741d9f2fd9ad83f8b97c07c5245c2aa58d99de87e4bc1bb230b91d5daf68b920c18ba41511723a0ea0e0841cd1740d41251f7b182bdbb3337)))))))
(br 115
(br 167
(br 203
(k 6 8 0xda3914ed47e1b464030fc7bc9420ca89692367d61f814ea9f8184215cb8067e620e67c06c8ca69dfaa966a1b6fd2e5717201970337)
(br 168
(k 6 8 0x1587f8c179cba99b9c60bcc7ec1ef2dcfa99c92a09bb8952f15a8b93ea63a884018f78dc7d7494971f8ff4973f513dc3ea256d1b)
(br 154
(k 5 8 0x4d1f7f0369a105241c1d5741f953150eb7241492702c0b2ef08a1332058093545015503)
(k 8 13 0x3aaa984621380e72fe1b87c43aca8ac0aaa062846c723105b23397f06b918d914fc42325116ec3904983231b3eb25cdc0db41277437a689bf8320c8a8ea0642dad240c308a55cdd2e89aa6057a626e2237f05219359ba3ae995b98562a3a8db3e298a4232b091d42d240dfd402ca55c3f1bcfac235b7f3541f849aa7c0cff47cb91849461d327e5c084fd53f2eae01a95eba44658442620c80719109281092cf9a86d231b01510929181548cfa99ca5839070643e0b6478a729a1c94abd0e67c7e4a51f217f1d))))
(k 7 11 0x2e865fc3552d6c1f871b3350ed2194b602052fefea105fd94b6871f15299075f4502641f757c531f75b0fc410fcd756c7d40f9494c9927495778c16c1d7d14208d806330104a0ebe09a12fe3e5b8154d2501c134d0b6624ba91b1d2335))
(br 111
(br 175
(br 107
(k 8 14 0xcb080c6be1801ebe1cab280716718e24a5a99861cb04a986840e59ddbb40d85082ee0b56f73f98f596b892862ced798132d0e9c7aefee309160612a66a29b8c493300fb615970ca63635cee1b5202d60c2b099a4ee817696a89c419b0a48e3854e85daca460e85a1fa3140d3cc0cd8525dc34325dd2444942c550083284a7a88300c08d7a917ad4c262c0464acb0372067e628019108a38075a3c68684308a38532308c3dc06044b8351c08a38e2865f6245ce8e02720a274d63521008537fb288a6ea0bb46d0495071c786117a69e26b53d70327)
(k 8 12 0x7c43312382a4d4241c0b2d0308e1fa04a0ff08185968033b1a8063ff00e35c923670752d1f50ec0c2e14cc018b42400c2cb4119980f818596c69d8230d116120608ed42304a7d9d9a83e0fa090c096e4121643030269705479d18413b4f9c0b972d0150425c2c24104465c151c00f088e260176a05c696cb82d61009a9d8f6a99ce0391c47091dc05c305e68f700b1a675f30d53419708a07e92a0c3b480b404ec623e1690c8b0105a3e3509033f))
(br 211
(br 67
(k 7 13 0x5809843a9fbc7fc69d8761f98036a1a96009f80346cad2c4725b79fa80911a58750748c511b4b8d37c4b4d8a604df3f56f3fd077820ca88923a0fc1a978e00207821d00786a236016bf2de3eca186fc7606efc240fae6fe743ff03ec216deda0e8b5074902eba561254a06013f013d4ed8526d5d4490bb53411d7d40eb0daa48382f34d16a9a3e20ecbdac2923789ea3fb3b3f3756733)
(k 8 13 0x1a965f83f46a0adcf8dbc7ee1f807ca61e6bd61fa23dfb7c75800a75b28037738206973a1ddbe4473f500d2b05a5b2b7825b78de06a59fe9fa8296192dbc1f9d7b08edecb1d60d4fc4b9d0fc1f0fc3cf0c5fb087d3ac3900aa982184a47d25bebb604510f83611d347dcc1f8fcc8960201b73510ea5f181a808aaa206c7e616491d4baed09001353b1fa8620943ce90e7e2385723c081bbe239fa9fe8170d0ec009d9a8f59821f00e98991f0094bd80117983101cbd300e625266de06830c18c200e16c212ca5de109c8e8c20db990472a230e082775014b8d))
(br 79
(k 6 8 0x3a950fa81d1b237183e4490644b3f53daf54461034fd4058bbde0a9842108bcdcc3042d845c124ad2c12747044bbd03b900a86612b84bbd473933)
(br 199
(k 7 12 0x3f0260831291f850fd37c52959fac688d9d00f38129634adbccc0147cdda7eaa64081a09006053ac085458302e6304fd42700f31bb91ca882f31bc1c30570a39330fd304b653199a8ee608748c6b9faa9804a0a8b070c01338d4b)
(k 8 12 0x951b07c8752f30ba9824daba8496b1a676ea5e61bc34753b1f8b8492b07d4492f3671b330d702887e81b2e7e1a5875510247d4c490d5d4812f583f46a561241c0ecbcd25d451125d41d979a68767e636ce66bda3a836ce0edbbc871de19f8146540481925d70f3c2b234b0bcc0b02cd30049c5e34ec013f0964e7eaa60f8174902e4636561241c28e880e9236ce248964f30d8290349b900c36020969d61a3b2175336ed85)))))
(br 107
(br 175
(br 71
(br 195
(br 80
(k 6 11 0x27d7cc068540d27d54f502a5a0bef1e71b6a102036b160015ef6f7d53f015251313ca8992a9c88bc83f793087e0615090041d004fc130b25084210fd419929e7ba07e9dc3f831523)
(k 8 13 0x1fc98ad2010eb082c30603456fc418a80b836f32301b0612048617d054158a24406fcc5090c2320082922134ce29187587ebf00c24009f91c1809150325a3deb81811df989cced7981fd7bcfc0462c799843100b14c27da54a798c3429de1fc8c5ef1f693cc54954beddde4313fe287931018b10c1445d6ef7e62c59d5f52a4514caa479270106d843d8264a5a245e504792d6fc0fdede6ec9f941d7032b42708ea47433d7b5bdc4fb83026f21fe5bba08489193d427794fb08b5fb18b7b9229e648c197e969c81dbb8fc8134301e2e232090d1f84e7311157f7))
(br 211
(k 8 13 0x5f7fd070e9042d0478c0483af80a6eb6c5655ec5a839040cf1b0995070372a820346c5da5af60132ed4902613bb6a02775dc18a7ee120ebeff6ca0e81c710f23f2439517c1c0c06d08245420bd92a3620a7d9cce8620497bcca2a24895792d0ca120e06049c479d517d7bc04fc5f0c3c25ef2ed1d28b050345654038184ef834fafc567403968c513124bb4a9e30b02416b99f6805f0a78a642fde3830dd1ed0916bb8ab2886418099c832127eeca2a0f2aa864a838185da0751f7ce6395013f23)
(k 7 12 0x1225b9e1f9197683fb7a8f29e2125ecb69d2d13b961f8483e780ca788a9fc8e54410b63ac2d5b1045a3dfc607e729f60c87e3b390bf4139104fcf3c1272cfccb5dc651fda87f6ed0cddd393f4284421434fc40727d8c29236548bde9d8eb204793f72778169fe9fbb285abde7e729e2466601f60746f75ef8c662a44f3afb2fd0d74f171d4a65ec6e8e31d15a91b2363)))
(br 63
(br 211
(k 7 12 0x278a4da892ee0a8118c85857340aca80db519a4968fd99e3495676121e4e4b455976b8c5bbcaa48c645103356e2015195554d5afafd88e5f05affadd7505a420e88c64bb6d4493b9c4cc3ac238244c119c96804ca813022a1f823ab153919c7003e59feb3e544a9684f195830278316cab7be1813dd015414f1085833f7fd95b50049fe807d3831595231b)
(br 203
(k 6 7 0xa93b1c4e50c1c6fb42339cf190936a086d4fcc76392d0b40e1687e862c296a7980728a081f81c296c18489684f115a949231b)
(br 219
(k 8 11 0xa94316807b9fef5d562600fd8531ebaf8135632d2156cf0b775d4265248cbb43ac6307e5fa54da91eb9d823196384c919fe691a409f97b58f9e08d565fa4897b58f9e5a7238d041fc8e541c2448e54b4698fab8ca94c91eb80e62922725a3167f57e1cb684617ae1fa52b1411da8167e3f9f6831af6eb855d7230fd0118a32ea42f5c913842cb40d3ccd703e3ae3ea03e7807152641555d7230813fd8d0d7233fd0fde3831b)
(k 7 11 0xeee9fe8dbdf184c848684c875976b5ca9b53b0d7b5a91b2308cee0f10eef60f2328b393f0a9238d0ee727ebf65ed0eb02a3205466340c9c9fe380b57ac1fa3f7b1f502ba60fd0e4fddca923d7ab))))
(br 87
(br 99
(k 5 7 0x3223396f310c3dc549906d32de603476398d0f701)
(br 57
(k 7 11 0x310053ac058b0467ee0657f345a13afc27006ff2c55235313e3213b7983dc00833c2518d5ddf9f88685f5316aa67e26b9ba7e25e61887bb484e050279511c0a75805818b193c635c01bfcb531062a461a36042ae0127032ae47050a822150322a16bfd799189d623b990c058b9d39)
(k 8 16 0x5efe900d4708ce4140d151fb03f61b7e02a3f676810763f6815f30233b1fb4f8621fb20c7bc47020547ed7cdbcc2108bcb0a60a4702360057cd761fb0dbfb50020080e6454cb4ab5d69e6ab044554ada88611dd470513232ab0ed1c543b324e5fc1d88e1aa6088035d60ac1811050aa386ea7d8fcf0d9f579610801912aaac1147050723f21115236f3084471b22c4580b7baac8e1b7e2545d79e33c3e57c0d8a9fc1b3f5558361f2461ae733e0c4360a691cc081847b4d79f4fb233bc30f78d)))
(br 55
(k 8 13 0x853ac035f0fccf80a0fcc40c0c88786c663b88aea8312adff497b51873c3f418e7e840898e7f847bc73818541fb3a1330601633f02b42638c7840ac18f7823013f4f80a1f83f83310331c56749604d50548c026f43f54c159d04eb23006467e65b0c15cd0461fa3f2f353d56ef014c23558c547bc25d76df61fa1ef1061500919f8912fb0fe0c83470acec08d8e19f1168e1fa38405b40c8191c709c31a06047851f0c7bc70a38470516b0297e14ef03613c6809ae8e1faa6d200dc592458284fb69194cc931a5c7bc540ab06f32e177aef206013f3b)
(br 79
(k 8 13 0xdadde168a98fd709f881f24a998d868bdeb51fc77158d3b0e216c6bf8226d9b7962a3883f5fdbb4e43906c118d8a8bf6ed2fc3e4e43f67417e9c97bc08627eaf99fab778f682a3b1fb0cc231798ddf868813cafc0c05470477f77914206470548e360a80ae1473f1bf0db50236f33c9d870a39d87f2322de4e53bc07b4142b7a2fb11dbccab0a91c471b11cfc48b119cdf8ab030a9ae8e13bda4fc472f21b1a1847b45f6690055e50d16be70209fa3f62a1af62f45411aaa38d854a48447771cb17cc5697d855771fb5fb0b43c5aef20a9fc8ce43f54c3b0d81a3b0d8184fd1e43f48b4ef8d393f)
(k 5 9 0x4e050fd39039f0c832579d5393f09f2503628f23ca745f8470dd7840a3f391ef))))))
(br 168
(k 7 12 0x1d47553052ebc6094a61d48f18a6e304c95340e01a4b8aea424881c64004140192a9ba82502ba80335c1e3270025edd71758bbd71f51baea315947f2a4a0579b9e01b766607885d69e20033eb8d2ebe125957b1c612bab28396bb28079f19cc38788256f92761c41878805b15bc45fe9e60cc1879b2818259507c31b)
(br 154
(k 7 11 0x7902856c23a84c278baaa89d3307030ec2a2e82575b5031d4e3150755ed530335270eaaa270270f103139900c461a213e73aaa81c2b61023991a206f2aa2a920e801034d00cfe0e18b86066113951b)
(br 182
(k 7 11 0x8d840216a1314020a363c8822a4e02b142b610756113bc8a8c8250280eff8a2487e4073749dab5490d156922208e7c23657915210ca664a80e213310c564d8a886adec1b1ba1eb108d929188612a684a11f18f5a44e308d22beebd215339)
(k 8 14 0x718755d250f299155089ea91217140ff55e5bbc0c6c1502d84ec12e1809e0d22cb87c62484a2ed3bcfc6c8ce42b3aa64176bfd90461f18e212bca9ba9384a0079d75a798f30606cb8606b1d79a66e18c32a46360346e959049eac16cbc44c9a91ba4069fd5eb8688bae0cd5c51043496546dec04192ec850feec64ecbb1b0fc0f348b29c81a3b0268f5885fefc01a1e692fe3f29390ea7235dadec3b3843a8fa875531fe5a788ea8e72920fd2407c4bcd248c6eec610a85514eff2c1b23149c9ade891652441768ec730365951b0133)))))
(br 116
(k 8 12 0x3666cd004125e035deac330f8559fd858db2820de42403020086f481b50de4030a418347eb85e902c3324417fbc858d8023f0aca014064cd3f5e50c790bbb3b144488d8a47e412273aa5ec1430ec2e1c21434162e2f05e920bc8c4cce04b043e010bb4bc7ac04b2b5417a4bb80217944247ae0c7b12404bfd97ea86804c75b28bc2c94009fb8170202e04124fdc7ac171d64a02e0448bcea9797b7600a2c124fdca4bdf06124a47555019a1759179853335)
(k 8 12 0x1fc7f0502f065fbcd6f43e0a61c6a0750c7ae0c17c187c850cc94792f350d05e8722620d8e4bb03414ec542af740e4e2847ac6c1f6f05872034acf22045e1bd32e0281f292b01bd2f32617836660f88b93418561a724a6a6204ef2aa26c1b65bcaae985ef3fb93f55405ba9f47ac4d9e53f42b3c98e99a936639e53f42b1f5e4c4172e17681f270bb48dbcc999b155e79c122ea3d67b79293b01))))))
(br 158
(br 159
(br 91
(br 63
(k 7 10 0xfe2e8bc0c940b084a37b2ee69461de6946de5e2c6019b48f22c8e06760e5843b03c5eaa0696260c73c9ff352c040bc2f1554b0e58b833bcd0ec3b2567031b0fe03361b417d18ad2d840cd74ecda198c61e2f4b0319)
(br 83
(k 6 9 0x15207ecc1f8f2117447070c48e0da595b08279108e9fa7d0966f86138623f471a04f462b7923b98f2475501)
(k 8 15 0x45a38843b0dcc58401d145f60b971fcda2df39d808384df2c2c45f2974ec0f0d94d149119030060a8710e1fa43cf93f4643ae988e5970b3970ff2e8251400f14247b4228483f28f533523c00d74030fd25098701e0eb8a98a65e96ee0ac95ca03c1c2f530058e8cb105fa7860d4240387255d671b40f729855538b03c551787b9b85e2f30bc3c2e81985e4652c15a58d407bc3dd3a1fa05f021ee966e62671a159fc05308051c7911c033615802610b1748e0dbcaab9863a3668a6ee1210856c2329604a7c4b5b09de9639350e407c58731d5)))
(br 107
(br 203
(k 7 11 0x19a0ed09b18e509d61192bb70437e9d075d01da96b7101e79cc353bb46065d5068c9a9f987735329d81d13013151d193901da9cb07471a30f0343dc6d5ef0323a0647419a3e120c2c0de5bf372f)
(br 83
(k 6 10 0x5b9e40ad08f24e1e40f522cc558fb40e68b3a3719788dbd8082b611e404ee0f236039a1e06c3e4a601f76e1847c46c3e4a6e32f1152039a01e1ee1f253771d)
(k 8 12 0x55790d4bc0497de8398d8dd6db41b8783da1f5868aa0fdafb824d4b63602d6ea4043907f93602178832c63a03226ea4321246c65e1b46d5b048d8022f05e332f861a21d8f58d80854918d8e9788010f06391d4808381b23023071ba32f63cd650c63a2e81b465e0081cb68aa02361e318e801d8c8c6c470a9357b023ed91838db1d197e6ea80dc32c21c8adf8f31a032c215b7bd015a92f1651d01d79270ea4e1ee28c0e75a91d49d740404c1ee465d61b8090d1c8bb01eedfe1b466f1a1f20098da337532f77)))
(br 115
(k 6 10 0x560ac0305179f03907f9880c1c3783c6cadb415b09fc114ac2406c5cae5c0c0409ae8025d270321b2702606ba563e2b80b15b0988cd1b0ed1d)
(k 8 13 0x470fcc371a00c94363dac78a07dbc0fdf80ca9018686d8d5c2400cd802ce0660c19470066d949b02f830300af780cc191c0c02ca3da064cc0306c040c99af9b39360966c5c038184c17818c99b2c2849150f82a1eb13b9d2eae154753619cf68e2b1b016f3b001024be8d1c1551c04740907c2f09bf0b8352f6b8759c04f9c5d033b02a989ad3af78626d8d03f7622df403011f7969efcce14bf0257ea607c945c4b80c2dca02a399ce83eaa81d84e5bd368c23e0c47ca147016f370625606535c51bbb8482b1f03e6e4ade2dd7404818389b178f6387))))
(br 131
(br 175
(br 157
(k 7 10 0x2b986540898ca58ae122a032ca9611e5409c6bb994dc329bd38960f9b8cc0ca590e28f08a3771d37650b032a7a84c652c55840911c096fd454986b1f903ab8370f1034d43e3307e6a87d5087e137650b03)
(br 172
(k 6 9 0x11dbe0a8978a4727e98a7ddf1b00b61c503b656147370ce5f470908417f841a8cc3ec2e8c25b297491232fba83709676119)
(br 177
(k 7 12 0xc54f50fb1b77c4c184ccbb49fa36ef8d98a321081993d43ec0d87d91b28de64f51f613706ec2fa4702a3212a8d941dc580a9a9fd86392cab8cc7a3e9191b4236f30d6fca365377707e3607fa980c8a909a8611b650619d1d92a8cdccd2c5735806ea2b9ac037503e3589818c26f1a0a81f151912c4c6f7eee074190f100dd44c61b76709)
(k 8 14 0x15cea121b82888961aafc576715c44258415434339b8883711b70912c32370512c1201f1915b9467ea138d5f86804d1d382c444b653761230dc370dc7ae5c15630541093d4dd868c28d84dd1c0ceea221f08f4605afddc0788b3b09b95233b098d5c241d5948c36118d535421b55eb236508c13b5bfa30c2150542c651842a30854d40adab2bfb898c84185b09b9985fb084832898a80f59aba8262a3285b08c80260fb33650b6137774b1d))))
(br 183
(br 172
(k 7 13 0x470dd94740dcfde8c175b04a883ae16d0db4e36918369f89b86e461b4dc3e43f436d384c6e6817982b985b04af99e3b722388e2387ed19720ea7b8a21fb2f8b81d4f70745e8d6c139a14852a2148eaf6f486e17c3f48c2bc3cf974289b8492801c38255c027843c2b5101723678264ac23a6e0c839c73f3064bcc1993b4fadc2360b673c2dda0c8d11eb198daf6b6c2861c50c5870b0369)
(k 7 11 0xa8a40e98b0a69314944c1f035d18404c745bb08f85ae84d3947314b7079b94b880dcbcc7fe30a7a8583212ba0db8ac252a200575131508a025473dd41a75c9c2f6e7c8b5818190f06613eeda3ea336e3a89ae81d37069a30f1b6b19e6e078983b3eb03f84c5691b51612b))
(br 179
(k 7 11 0xb8cd7412918230fd508c870fd2e56f342cd7b5d4cdc42903c2f9a0b8523ea14e6c385b99a582f0e6a829b3175be35117c5ce68854b59998e8231b4beb3bf1fd423d1a7b905943b598be6ad8192fd03b45c4606584060c832278b9b0e16c2f8d8da32cb9a174507)
(br 191
(k 7 9 0x4d844e027623a027357c660e082bed60ccac0ac8c4c75541d17646660486541cd19af838d807d84d843589bb8d666560feca3733075d0ac30b14a4cd03ed3b41e06e7eeef6e2cf3c5e8c7405e6263a1f175d71)
(k 8 15 0xea2a0dd860c8c755417208820bad8fa8051fb199ba88d8b31704f87ed98fc5eecb70ccb60fdda69181fa88b84ba6d1999bae8b31d0c29612d663a47761663b9ab605d84258ede84b1d2ea887cddc404a88c2045fd45e79a3307456172705b2f9b584ac28d6f0ca60b6da56de03a1f2a3a71c8438f796ed4be1fb41bfcd30ccc4117511b2f5220301b8f8cedc646d0526e6636c20122b7a0f8184f229a05d4d6e4d00c9a15c7c2b6e1202c0c14032102a5da1b85714368b737331b2b61515de3)))))
(br 127
(br 175
(br 203
(br 111
(k 7 12 0x1840c92e0d6f7064696f70fd00d19650761f6190eb0490b659d77019816583614b006b2a5b0ab8554b0ec5ba483d9425be896761ac24b8963a1d9188a387e09f71a1a96176972c254b5ae8ea11ced848c75069814bc50ec419ddf68966a32470703)
(k 8 14 0x3b02ef473b0fc1454aaa5869429def89805a5c3c814fb4798393033f09ea795d10a8e46761f93b7e07e70246ca963c8f3062148c0e8e3c9f8473b1e4fc0411a778fd7e11b2a5a7e8690f30a3c81c19def8d952258889e21d8360e3d61d87c62a0c8e0e361f60716204721b0ba46c7fa0c6c72073029fa0b7ef02c3f2d3267e10aee03f30a9e306186151c795d244bea07c083819d80e879d40f8a5e9a434c8846911f101d46fb49d299a80d5f5046cb0236061d80da9c69943584174ef6c1fe03b52558303f3231b6581154b19))
(br 183
(k 6 11 0x1d80819954880f9951b0ec7c0da40793f50f93b010320321f23da87770660c3c445808f8078f687d493873ed07d48d87831b033f)
(br 193
(k 6 9 0x43bd81befbbaf983b1b12a360f86678dc06c0e1f0c0d9dd36761daf787c9f81f21b82307f9f88233f18d349d9aa98438f7876b68a03c6546d865363)
(br 213
(k 7 13 0x4381cd18c8d21296c307c459b12c4b151140c6443ce8147e0c9a52c4c9451a59154c1ba292746c300643c43e061f23da873f28c1203c3dd466e03c8c1b86d187cb0d2c0261e5ee3a00d6ed1d0743e409a34b370246fb6945538d01c8c8fc834068c86a6f7a1b80a5df84bc31463da349a8e315dc61e2b53728d020ec126dc097e9b9a8610d2bd61a0e8265fa0f78137c74b2565)
(k 7 11 0x26c74bc30068e370eda4018f69f9c611878ad4191c5026e51ad4ba23093501a6e19c74b25012e8ea48c645491cdb182589918a600633a6548e80a254652c4c9574233181f8f87d89b0c87887c8c9425bd8954e8c3fcfd5)))))
(br 183
(br 99
(k 7 11 0xb3784e638584f22070ac3e7927880a22370f3b01007931d8d80e3203d6320ed20d81dc5bb8190783d70f21f93bbd0f03c45838d8080a35c1c1e32a21c5e4d60177dec5e5c991676194d1f03)
(k 8 13 0xf1bbf5a7cfd4ec0571b03a73e9b80600dacac01071fc1b1723206378306419df2991a6eeea276670a0451ed03c509a3eae03eae3df0e00c05014d14c9a018304c1f00452030f71006320e8e00cd9db182b08e9a3a791e48ea67601a3e123909c610058f9c5ea9cb8611f293b5715c010a47c308c2924a3a1dca418474443edda0a47bc6100c0bd8735133533b376f0140f680cdc79c509438733c839b7987e65c834ebe1066ca01ccc3eee478b03013efc9a683ca77b996c85931b013b69))
(br 179
(k 8 13 0x6f124d20102a323a04edc57098199db281928fae84a8233bb11b00c966b9f83f034898a1f81aeb48c998ae11c6c04588c928320ce183246820cac4488ce18b878a99503352460ec6c33623a0e09c08c3cec7d341342cae1e1dd506bb489aca1e0607d4803ced35947f34a9004ae3edee25498ad20b87ac6685c14173b0f0100e360a82aa4323b3616e3e5da0f84d03c3f55c0f140740534732687e815179b052a42bdb8a8d725066170f7070664a170f031951)
(br 191
(k 7 12 0xc00f0c5c1377271663a1a414cc1c005eecc01d2b86537b14c3e298e978b7830dee5eccd22e03b91c31183998d82e1becdec531d0036959c88f80391076d62609801b49d8daa89dc300876d20e66ba4d8569bb70b37704c5c9c7c29bba6c3c092cd5c52131d71)
(br 165
(k 6 10 0x6a068fd41fe694b01a96024dcfd4049b87fdfbb8691fa8fa8d446868fd41d69013eb87b997ea5ea83b270fa82717b9d9fa8b3051d9a8b800852009aafd81fae764e07456a404c01a9173b1f6f)
(k 8 13 0xaa9a28300a8a5800aa8a31f900435452dec1d0f603360eaa85180aa9443ca583b550169cd074a2144551d2f76ed0c2514b01a963b016901e20f313eb82380aad18a2551d7b2f16f0de762cc7f2e04701d709475bcedec3f004eda45c658f5806bdebf07ebde25df808fa2dcbc404d346008fc40fba31d00a821552c740cb7ba0cdf46a26636196270107991690e837bd8cc7c437bd8cc3c4046c5480dbaa81f0063e5fbaa0324a3a098fb78320bb4f76fb2f72dc0f34f7a30740191cb1b334d25c0ca58b74b2fdd51366a2e0cb784b12f3be741ee0c29ee011bcb33515d))))))
(br 175
(br 107
(br 203
(br 111
(k 7 12 0x2a8d40a07b813750d83dc8c3adfda8ea13770703e2c21853d423b2899a92208a98924a3e892c3ba163f0028e21051d03b47859027e4aba368032ec6d8561e11f81a05ed3fb770d850b6500b0d35047c23f04c23910134fb0d71af30f070af986a991657034fd46b7f3cb0780d5f31a91b7985d65d1187bc68aa19004bb46b0f083f60a5d80b1f200f1819778d0bbfa3)
(k 8 10 0x767f68b0da462d4e4fec6436918d8d2518da980d1903100bcea9f85d20472ee1bbf9d13f16549899a03d1d3ec640badbec7e70236462d6340cd185d8d3b0f20f4ef28f55a4fc42eb7d823edeaa7d8da99a847551d807161960e1d2300c01bfa8dcc7f8b5d1b0231d1503f3a32304739a3b528d773425506d4130547482ee1189438f09cd183f255d3fb28c5dc300ac0c19fe815833f3231b1965))
(br 213
(br 63
(k 7 12 0x261cb8c64d317e80e8a8cafd86e0a8c87884e05d482a3269809c09197eda813792381de3195fb0eb0173601581232fd518c8478b2a4433619cd076066dd48be0748cbf54632122e8e35fb1d047021ee0c85fa1e3466e6a0866c3f059b80b6119c725)
(br 53
(k 6 10 0x13a81e90550f70668dec0f719a09a333412f63de02c323f6e99d25019c7a3533500f914e8ed4010eb11c611931e10041408b68042c0cc5a3c0d03c3dc4fd8e8668c94049fd483b5a3533537)
(k 8 12 0x10a3de29dd8233b12f49465197588c0621a3a2fd0358f464aa66a01a3a0bf61a3a464a2e9020d12ee203d3ec345bbfc83c8d4c74bf403c748c078ea987c835091543a1a16ade64617ecd8254c5b84d5435192eb0721a0f0621fa0e86b798910d9b31c243e68c5d09c1e1f26e91f465d6078fd7464a1ee6e5d80657e8dec0cd19184609d5433467e6ac32987103ae25fa065c68d020338f463dfd204d04ba5307bc298e868027e5fa0623a19075ec7bc110671d4c013fa33525d5)))
(br 223
(br 63
(k 7 12 0x7bb768fc8c09d4811bdd18c94602b2e1307231b630545f0233fd5f1743c56b02dd0eb08ca35d047193f35f17ed4d410cd87e0b37184671c3f01c4a83a78f08ea4a88e8cdc264a98a09a35d1b25)
(k 8 11 0x530c68e04d8c748c0660d36130958d046e8bf63fd32cfcc8d8c1d7c0d9182ae98da98460265fa466a87255d03618ed87eaa1f8c9a8118de58231b550e4656c064d4a91b23063ba03c6c1d35237b6300476ded8c06bd9a8f78fc94108d8911b7f53740c9a92922378ea7461b80a820711e0aba039840895c151c1b15bd06eb6da74a1c06bd9c20c88ec75de461d494dc0d579832feea66b0611862dfa074a9a3e1028362aaa2dab8b6370b01bf))
(k 7 11 0xc84a98928e8a6032e2810f7f48013f35255d0488c9f98b61a460e48cbac3887d80cb8f48db3f35232503e2f62553a338c1901d677d2065ec76124608cdf0ca31f691ca90ecd4c502c3ac55058ecd4dc3ecb51251c4c5d0bab50eb174e237353ed016c21583185c215471928ca30f9b2565))))
(k 8 15 0x2c2428d9d055c33ae9d8c22fddc110f9059c0d0b090bb41110547009e153df9c204858f6804d1c685c5ad1b39a8474680301673b006761600a8432b0a38fa0123dfd383091a9cc447c18034fd60d1d8402765ef08f4f7e6a670a238126a23df8ba02a38b90e2fcc41204a3e1ddc9401ee497186fcc42c3a984c4110547339d39c18a3eda160620837da0a2a980a02d1c3f4ce5c8f28d8601fdf0365250b87690624210f1a623e00e3da01706ca6a1201033f))
(k 8 15 0x9601e148114f7a3511c28f1a30a83e6ad828b2dc9044117871b00217cd1aa7d665876928cea0043e6c349baf6ca0150405015b071221e03ab76a0456ccaf7362e8a39a0c5b00a03aa18ae6150965cd09a46660fb8bbc6de084c466c7b552c3119c9801d500e4666718b8214d014c40716d443f50610cde6858fe25f1b7e58718ad488421311d0cbaa9f01510a8a58e9043db4e1c1d2307190077f0929801315b1740ead974117b9b17453563)))))
(br 167
(br 107
(br 203
(br 196
(k 7 11 0xac651b00b918d372449548c7f9c81bd10880a210162a32c69ee05da4a8cb891f62c612a32c6ba4a1a2f6c31b410549507d818033f7ed14c530e5aa7e6a00e74a7ca0025da6b030c8e595cc3b06f0c0df2806d0df9ace872a60634f11bc31c5748f12bbb2afb85da0087888f0b2eb1dc44cb67832c7770700c0b6171372f)
(br 152
(k 4 4 0x3a9ac6b3914203951b)
(k 8 13 0x3446c42016c642322086f0ed89c83f87eb4414d1031b33c3a420a9cc1b251ac951b391c206152f190aa03bf8d817be97698a03c7844c5657f211fd8a268a8ce5df807250fed505005b9cf98fc4945e0636128151d1768598afe0142c0c84c506c913f1030553dc1d0392a364a01f142a3f8fc40cbc66740ccf82f5982f5d088fdcedf842396f2cca1831d54f54810680fd88908654c7f7610484190081a9d2506d06fc0a9d864429290485bcfac19064737e30b79b84a1aec4e46b018612ed111ac5ec64224534d632718ea2b87981826956312a4a75d11b654f5)))
(br 83
(k 7 10 0xd65371390634d15190c65da6b0e4648415246840d8a9c864c3044e6b91cbd80af492b290e68321ac4435d18390bb891610a89115b09b9234234704d64e1fdace4421080b4d15192f1)
(br 213
(k 8 12 0x53270c978a4038c8822f219b00c71a09085e321201909979b97586597eb8050bc3c4dc4c940fcde152f8605d61a3f60987f98e250225fa6e5ea61e1fc14c10a6cf2fd6b1aec405208bc0bb43c44c943c0c6b24562534100cbc8417e28252f04a5edfa0633aa058542b0f10825da1d60ce3851b589c5f2a2bd7019070bdacdd76bb11ae8c1acdc9d63c65e2019a323f2cbf5c3a314842b60818992b28c23591e0be473c25d12a878182a178feba217acc6bd10b2a81938014472f6c176afd8d79616038e908154f712891032f19bf)
(br 73
(br 233
(k 7 12 0x75fc1412e795405208957b2f18aeac15085db064a1e0e61772158092283620619e065e00c158b72314164d82d8a090863250120772087147b254940cbc640badc54c8717595c0f550a6d69119a31accd7180c3cc6b488788192507b139)
(k 8 12 0x36032067e4a1bec6fb1325b101b2eb043ba17e9b1d18ba1b0bae5bf032e9a30db18f78a32165257b05691b12c48415646c4e41cc380a0e4aa8d8c2b8ffa4ca0637860256ef0d6733e35bda9e7875255d0fe0a609ac0c6592908644f51d4d73673461fc14c5058254105210838a2b35818e6b91904e3d6210ada2550cc89cd88011f519494cf00cfcc51758bea4b2a32c57ae41ee8a15f5094bae5404873979a6592e8d1bd8bfcd0e61ccb8618c0123ff2efc52b60672d94259db11b2f1))
(br 63
(br 233
(k 6 9 0xbb5edb10ea6a279eb819830f108f196203cd1ffae7da3882f191f10678448f1879c1e18ae17908e3b9178cb180d33caa6a62eb8185672162c65da15dff14849503cbb43a03a169a21d71925)
(k 8 13 0x2fd751b8c6cba10865ec688d8158d86d88750900c3d62ba0d819035d3f00e3a0cb181eba0af5d2a36f64a0d195251b0cbd11ba3033463478c520e849a2263468c63e3cb09e6678398cfb451f2b8e0c128183273a37e376a0c807992818dae8296b0981a078f187f15872336a1cd1dddf84201f5c672ec4bc41ce38c63602c6c423932c657e41c873970e21c0c1519bf1f10063239e1c3))
(k 6 12 0x518da3612ae80d1fb36d88950abbb463606b2ab11a27241a31b2f131808849a81b1d0d257b3eb012c1b95ec340e63c18c686836cf0668c25ecd47bc23c2c8415195b))))))
(br 115
(br 83
(k 6 10 0x158e584c40da5c527f6390d65205cb9bab8429d00cb990be8947d4e8d9fd84790be9a8da31397f)
(br 73
(k 7 12 0x175700c7e4a3368cda018fac0285368fc947bc0c9f98197d02b98333f0ba3de53438167ee64a03eb762062b63f626d6c7ee6f62e0741d7f1f01809a8175b00c4ba1c5e14689788cc3f5198bb992e2b8bc47bc0b3f2d80ae87e2d81210ad97d8163ee60a1a31ef971f8aeb602f63609cd7462d8fc5c5bb103f19176d18322e0c45c74109f96c6dec035339)
(br 193
(k 7 12 0x2d874aa6a43a3c3f423cde1f7c70bd8621fb58adcf81fadf07c7218816189ad88e4bdc290622fde17b00a35b11ece56e1e7c4e8281f107883e2dfa1a99bd8d802720c71c021f859bcbc681fa1880a1ef014d6c4733e09c74aa1906a1f00bd8d8029f3931c3e0137975f3019315b03def6391bcb8721abd96c10cf87c6295a3cc47bc8f3787bf)
(k 7 12 0x6c1cd1b8ac4a31c26b0e977b06ce2b128d625887f9b4bc40c61c6dec7bc03d88b17b1b5b05d93871fdac487094f6126a0531f030904ea60bad068e5cdc0d63e066e00d1e1137e303583b47c3fcdd4c1bc3803256db1bf7713eda0066a1fa933f00b17980482390518cb926004de5cfe346d031951b97bf33))))
(br 99
(br 116
(k 7 13 0x4aca13d5d41e3e1db5c20c77c2bde12b29a97783fb66d8ec17ecbfdfd725c9bcc7c2dac04c6d34012ce3fa60cd9c5c85e18dba867276b02cdb1f016ca9ea1e56058091bb90331b0b4f503b5a20083cecd103d3cc4fda527a858fe080f06e77951e010501c0ecce143f20cf843ede61e0dddc2f3339d0b9d7176ce85e179987858ee3b97f82fd7176c18d63eb90919)
(k 7 11 0xa05e6a1a1f3100b0ed0177276016b4c47cdc00b2ef2ed35be81da0a420917505359885e1083c2f910eb05f227f25c859d8fc78396d0768c18f25c14ec5430435bc09078581f2b029881634c9c0bcb02c3dbcc02ab49e6c01f8e3e5da2b293b01))
(br 111
(br 83
(k 7 11 0x39d723e14b084f5d30aca404ec1587d2b1b6109c5fe19123a220e344a2e563e6203c7c42108a6332fd9731dca088879ca52972c56e59ffa6d3f74c871ac361e60d6365d60b3106c946b5305c0f670d9acce8c6b2957)
(br 75
(k 6 9 0x60164ee503bf0140613988b80cae8bc0c3044c0ddcbf0d4160586818ad1f47c38b9280a02858c20177f0a3e62478158cdfa8573ca0551717dfd287317df85db7f297b90b0333)
(k 8 12 0x5f8680d172f2c411170ed7bd7f760521a0bc340e941205c94138b979dc680f8112fdf273b06b271fb28cbc3409bf07c0f9d8760f9f89ff8133b0f4dc683f7e2e5f83e760247c06c6afcc41f573f501f290bce34ec7ed9c3695c1db76031277c88ad7bcd40300cac02f8c9a069de0163606cb7f4e0160bddd5e94631a1a1cf9c060bcc9ea9fa1ca5e3fce03fca6f30f0365003ce131b63ee1030ae2f3d31a8a51f004261fce7281b799ced1057d31f3ed3ff8d3b3385)))
(k 7 12 0x1f47d33853781f578f00f8f6b1860b98fb7ab835497167419c947b58c0c241ae28174947bd5dbc19d5c7bd8e1c0bdcbc0c9f88066b0cc68b9620bcfb382fb8f81833868dfe1068781b79832773ff338502e6b0cb29220d6662903658505c0bb3af78aeca3da0bccc1900c7ac0cd8994ce064d54c2c5e358c0a8f8c72901052630d576f3b)))))
(br 131
(br 183
(br 177
(k 6 9 0x1606110d1190914c43878c86137ad71314a47c6102ba23447d4ee5e6e66280ccb089a6130706e122682e8b98688184986149415b72b)
(br 197
(k 7 14 0x643c1b87e98a1b87ec69a50a0643c4b16b10a732f327b8e72d6c2f3094d0541b0481e08398a2726b06b401ed622c20c216d6061b83761a70be2949aa3f32c226583813a2048341b84c2d3979815d10ae120d3161e9c03c36ae130a9ee0adb87e006d5856d650c457ad4fc3885575b392b)
(k 8 12 0x10e7dcb1ff838af5a29335c615867c75e6b8e9cbcd6e023c656720768e474e787ac1da5e6033a20e2b34c2bb11d3ff01c392b0f714ec20da9c2f8a52bdab61583ac129cad5c2b3447cdc129581803290543449eaea4a0656bda33d820e0f80ca412976803770f04dcf2506e4ae612d3e895bfd8482b5b6140309e93443905958a40315831c5ad14c28573e098704ac1022c25233c66c256160d32b616f0d3612b8d7d07c420a53d4293300c539ec30a0a47c24dc076b4eb4190df443a0e27eb9cfe560ad8417c5295b0f9)))
(br 175
(k 8 13 0xe22a030033f775f832cb6a31406ee6338ca819775f00c129b865941900aaa1913770c2e2660980787892aa80981e232ef463583ccdc42c617d00c032fd065dc25741906664172e97c3dc00a1f6afa67f0978a33460c8240643d825ee16260e0155c26188e49c6106e2f8aab5a0dc43b98ddbcc12160df6c2ed0fcab8d6165d63080b61870240b830dc67938af8212ee061e215f4c1b7f03f2f70b130741)
(br 199
(br 177
(k 7 12 0x24b31233346b6bb0363f67331674b70e049966310e3fa29a628c97e88757146d62695d98418721c0edb31104a99208fe897eb782ed2eb065962ed1d47527bc289b33461e22683b444bb13b0a1b4191ef2f161805039d7387051c28945d71a3e6fa2ee1033a96104f69d4bbb06f255b959b9980edbb29441058702c811f3717)
(k 7 14 0x16d2c6107db361cc4030916c20ce96d870e1221f2411044d470e2b56c13a20e80b04b09588b78b6530240895ad887571ba0b782ddaa086e5b1fb3680aade8afdfe684bbb6199827ad148521f2a30bf8a0147cdd045c6c14f5466960bc3932518bf59baa175b63))
(k 8 11 0x1045d5b9043b175ef0d1413bb352efc208d87ebbaa0d9c4bb348bb662e0b9c420e8874391fb348de6ad807c14de2b56c822e3f651998d8665b25b8805bb05d7b47e102162e3eba6e1745c14d199451d9df9468eb3fad38190714cc9ba3741d5a1fe59d18be682e92994bf419067a4ad0ed17033d2174945e3aa2e8b8fa8a30ca964ae6018ad0fd2de2d3806c55698a533207f8ad14e889ab51da317cd8763))))
(br 127
(br 183
(br 116
(k 7 11 0x1d9fa80faf99d8fa807e9efcdc34477252b0f06e561ee76670a048ba76c61b8640ce2819c5bebd706e09c502b7e80a21f2c19838643c521784e28d82f09064ec7da41905da0b4d025fc19bedd7065bf40cca6e45601fc29a3207828d81b6b09a7626e89589e61d977e08026d11ed252b4d191f3f)
(k 7 12 0x4d0dc982c396f3f017f1ce2a18437f3d287e163e6e0e81f2ed0b0e602d79a683dd36fe1594809d80ed8a3e7ea034ec7d406437a2760f9b99c281f2503e3de0f6868481926e3434ed8c2b0dc7c370c83ac371f299758c23d6032562d8f9d8dc7b41b8f85830bf6a94240c9987414cf8cd4cec1f370d6f57))
(br 179
(k 8 12 0x139a1adbc7c6b2709c2b833b9036b05c678a36520ca4a1e04abe0a653785f0700e8ccb1d331b002fe52ab80c7cc501865df81e4f31f685e28260f154f70b52fd0eccc2ee680f4b339ed650aedf8629c5fad5174cc0cfc940cb6a3f4b1507d5edc65343441c9d61fc500b1f8f009d80e0d03365075f18a36c20596e322a960cc34050118a1a3b6518a36c20ec6c43df83d3435b7848f86bdb8f8078af83e28cab82f00858a435dc8ba5fad50903a9)
(br 175
(k 8 13 0xeda4018f69f89f04df834e2964a2e84e064144d7c4d86494a7460066840c4c957400c4d3619250111f10229e24a96a7465fbaa4388725019a30f98d0763525656906412373f064018cf4813a900c64240368c1ee5d60683dc3e4028d41e2d70dbf0708789ab5c09c08371c9594dd2c270986a0c95336094ba353770641d8f6a1c018c8dd7cc3e45504caa17687c9d9f81f2270766a26a62e0780f3b0ef7c4c04b0fd8d7305628d9520898a06aa6e0186b03a91933)
(br 165
(k 6 10 0x1d9a827e34b0240d1fa83fd2efddc012d26a0601e6135227094721c9fa812d2ee03a729a2e89dccbf52f546907c8767ea1d9a8b80231c552cc15681e078682c7d5c277f6f)
(k 8 15 0x1d489400d2d5cde7217c7d400d830f1a3031463f25d86e88d11f91a3461af603e7457d2c68b586468b5815d119cd6f1043ff378977e1e61677e5e62920818441ad3eca407c53edad040aa7b8ee899862eb8180cf165ecd5c293b171b2ec1b970091f5024d40ca92dc6418af702045eefc1e64a2eb2fd082bf078240f352f540c8798446bd100f831acd217a2112fd66b7801637960f4f7153960f41d11040ccc0160aaa0606e3d60f85b7ab8de0fa9bc1d3f13ff02c3c0b9b3b175d)))))
(br 175
(br 107
(br 203
(k 7 12 0x6efd4dcc1c9f94c6419354fc1c8c839310e466fe7415462193928c6f2cd70c87811732a4c4327e2a66a00f14361c6d40781ae81c65941961e34607a902e859f881845541ac0ea4322e84ed2fd0770d8d4fba30f7137)
(br 213
(k 8 14 0x10e0268c1ee049759a88587c304bd27e1c495760268cd54ccf0224a35f8cff407cf1302609ad6b9392e6b84c34cb0321a1f20657ec1e25d6478ae22de61e478466c196284d180e3f0ff41f201975c78443dcdc87001d1afbd8075f32c33467e6a033461543346f6064fec127e6a0326a1efa3e9256180c825966b4628cd4e54f540a35f0243ddec090659a097b25351ef01925350193907cf11e4bd33a6aa040cb2e8cd40c9a9ca980e00f040a190d00e3c0082889bdf827370c815071743c45fd7130570732c3c71437c105fa3d7192565)
(k 8 14 0xc4c957441cf01a9f92ae9ae064958dec1c47c5ec389a92a9d19c628d2ad77b106d4c50cae928065bdf5cfb46b8cc1e1b298653011a3530d438072e8980c8fe483cb7b1363f900f2decfc1ce5a99a82f838466d6e8cbac5f0640dab866668d8c5d03dd6a2aaeb7d817684af8d70f71568dec34146260e3f5f00d8aba317540b097b870121ee6781ee3e2698f700b0f1d703c3e1819065ee8c196b8334752c6ca1557448aeb5d467da6bd08419a94c6f465d600aaa3619016c30e2ab5c19a11fe0c0c3c417690a64442be99824d87b1bc1cb0cd181619130705419a963bfcd)))
(k 7 11 0xba08ab837c7c1a16120600efc8d09c5c11018ed9c7b467b39a853dfab81f5d00a3c0c02cbec2e85efb2813ad2ec69d99c285f99988ba090ce3c0e745f34680378b220bb5047c7b42c0c0b065df0b030cc3b4823ee47c027610e3f1a624780047b4675f23f1a5c8251e5f687033f))
(k 7 12 0x51ad5620c8bf4064a160c812b51b58bf9fd80c98b786529e6848055d09b1e2a0069a1965a34b350522e3f8d4148d6c4362fc6188190b0995fd54b064c5ec07ea5832010c667542ed205c5799073749a3a291bcd5b16c521952dcc65b90b805ae4a3997b07eca4b9a354fc5cd41be8cfac317352c0ba565698763))))))))
(br 83
(br 163
(br 111
(br 134
(br 112
(k 7 10 0x26acc3387cc290b1e0a50f911359c44b3072d26d220bfd4e7e1e0fc961f060b85b62528f81f205d9cb43d3403a28fa5a8fb3730a58eb4d03c1d879fac2863875a4d343b831fb1727d3f517f6e3e8ebd8912b1fbb35b23c96108217103c18fb82ffbf31f2463c8888b711a505ff22457db305ca5b12951e2d1f4d02e5a31c44c707a50ce4fb5b479d811534b0f8d)
(k 8 13 0x24b59ca58a524934e412605f6ccb405de1fb14c296c96734a1e22a1496085f63c48a2a142935a252c01c85f63ccc25d287b48239acbec5fe8a23cb62f924dc8db0fa54305b38a2926e54a520b8be4528b87a688f0b05fec707311c6948f5e91ecafa423a284e4110b594842451e3a42fa11f627262a2238339487cc2822526e4a56c189081485b895e2911b98f052ad869081ec34174ab9214907f257058d78f4a245340b6bb9112d1f))
(br 162
(br 124
(k 7 12 0x7cb6415715e131f31016998787cec2d8f98ed8a20f32dc528afa258afa60577d0f7512f90025a8a35878880f0f733829456b11445298902cb92fb738831f3106272032392578bfc1f6009b74c512f9004668a10514010f70b878382544a584a890b968206e43b63cb944a5b494a690f1623d61699b68c74f7738a49a2b8b91f1e7149363d4292697d8e80b571f49)
(k 7 11 0x929a19d44da049ad07afbd2a78895e31599343394879235a02134c44d0ce58afd6c3e2da2160cec3c051c0ed0761f9203af60095f4ace1aa248844e99886924e29a05b246747b8948f972a50ad45310143))
(br 183
(br 167
(k 8 13 0x52a794a4d6892c24a0bad0a222107e57111f00d57210523b491fb903e92488383e22c201a57a7b9f690c0f8509a4a0f8d1108e1e0e02ee0a4840123801211c9880f0ba608b31bf0720445173c308356a30ca89a291f4911c1ab51865418a9c161f3220e52ae400b799d83b01351723e4f008589e27dfd388d8828976826a4928ea5cbf4003ce763a3103ac28e3d60629e0e01b3f6aea256916c23ba6308e418d69081f61b10423e4f49af17)
(br 157
(k 6 10 0x22ad01044523e02e074524dc81d217d0ed00f8ee5c5856a79087f640f5a2b5988114f06d61296b1b463ca8453c1c184bb4443ea2ae02e8a0f9100161390747)
(k 8 12 0xbb40f471844a839087c4db11932207b83879480e0baf3648e19f5ae2171d0175f567b082f5b5e0c28f16148ff080f568bac4ad2b53f3e9f4c2508e224587f840797f90c2ddc42e9e782191f9c7ad5e0788ec3a62e1fa2c41a578b8fd8767eb851443f0224c1fabf850bf469c887b8013b1f71fb04f49b91cc0bfe8290f70d91d0021f61af17d308e2e8a15f2a57c883d89722c484c21a388010f004841e2c3fc214b1a81450c3221fb10b0f95b)))
(br 190
(k 8 12 0x6b393101314dc988f822d097f9c41cd34c542728e08834d34c47d5a4883c3e148897697f84d5988e3803f2e472408988f83b5b161c2729a4ab88912a87e4841a726c4591351147010623b07699a240768eccd4c5327d845b129af6ad81d999b5252c229891c7d531ac0791b12d1124fb852d83b403c590a8fa13ea3916b11b4be447809b5143e620680f620f00ed26d494be10a2fa2588b2408e3a2cfb47d0238e04e451c5dc2c5af79167db9e2e5ad8e08a3a1851ad1926651070b4bf42d2c41c4c2e5aec42e72ccd240f751292ff0b61)
(br 99
(k 7 10 0xf9c80ba796842394ba51354e169269e07b8b496f71a0217b4249087286f600c787b8108fdc804821f42ef3ea4bd968b80200c78fa1d3583e925a2ba3c3900a5bd8fa8eb25843723953a7a9e58930107c258887e96042da701f4d313925)
(k 8 13 0xf70027d5310c021ee2b45c528f587b87cc294a2947cc504390fb22025a2188b450ae0ec90f22c0e977b1d0c6d2ff2ba4b08ae12cbfce2578b028876b4896cafa278062c3ec27988d2fb1e528d66200c5896fa28ab88908571104694af2bcd622c9311f0046149294c901125862c611c461492ef184bfc8e1c461492ef184025fe1a02d93076480c587d813210b5140b4d26644b6b093d244444c29045a3e03f730208e5fe439b08e5fe0e71698f250b))))))
(br 131
(br 119
(k 7 11 0xa52951c0a38e534a0a7245fc488848ab694a00f9e522afa0ab692bc26b4441362c67693900ecf4a0ac1c70c7c87bc44251c14859560884b390809addc8295bb308fce0394848a9885601db29b6715df8b6559021ee68b3848825b18e9e2224442b07c3091eb0ad112bd3e71b2ce2baf57)
(k 8 13 0x5eafcc8495c1cbf59c4264257efdb4b51ec820fdab03e1e63fb24227d3887d0fd0f3810827e20f307cdfafd99661f58db3a6a02abeda05c30bf587c3cd7ecc6d3501f3662ce44b31fe83a1f2be2bf6ab7c618416d84ad1c09328120fa8909bfb55b156d29cf6650fe72095b57009319d01fb5641650fa2e0eb881e63f975af856cd02a7fd90f92f680e0395975daadd9a28b617cd48a12559c801cffd6e94c948834e173edc1d8467c2afc1f18f497e6a1210b4ab617c1c245427aa18714d308620e8e72da1fe941fc743f5652ad9d821d7cf9aa395b6d0440d1f41a3fb3e6d095767))
(br 136
(br 99
(br 119
(k 7 11 0x8484086eba58dd818f7b0f73e1ce92f65a410f7aa818f170342ef06870e9989cee986177bd8016f117780768ffbb9f9868967397560e80ea59abd8c909cd8511f71d0f30960d004d5ec35d68b40fb8ffb1c743cc25989cee8721ff0aed65de15c45472c0e8d31d4b47cd83a5a4aa60a404168ff43fe0d57490d4010d004e74c1ed0a47bc6a0265fa0e1acda080d035bc79c0d292d2567)
(k 7 11 0x7f1d3d879b3eaca60036a4a01e666055370212c5435eddeac358799ed4c011037214809d802620347c3dd580ab8b9686d076841a50e64a0d091f570e407fdeebd5cab04bf805df1ae65eb567631dfc761e0c5047f1ab3417652d250167))
(br 119
(br 120
(k 6 10 0xcb288794b0bb794b0b13294a21b4de39a1e44c7fca2161e52cdbce3a25e48092502604090d0f5803c7dc81a121da00eb2ff0d094b57)
(k 8 12 0x3106a631629515b41452c04c701a971662092121a384263c510352c455c4952912da35988f804b9ab4042922cf2266208f534b3fb022123de0bf532ff090d57250b1054a148f34a389e42c7c110af8b3cafcd095e12020e74201c7473530d09044da01c07251ef408248758781c342784384243410524247c2216408e69d5c130272a110716811e700fc2a5290b44d14112adbcc7e61f1027720105903c2b7621160f2a1f0b6f32226d04d48ba720c4109e1d33167))
(br 107
(k 7 13 0xd40bd8815b0097b5a86ac59429be984026bc60d63f6a62d8cccb6203405ecb458b183ed1e3e62980458b1b291e5a4a18d56f60727b53350a2e6496501d811ad994a7255957b253015be311e660f00f56023e65981da50394af2722adcc58c898d56b6025afe318f7560797b9529c4858b2868f66ac61b61ac6a3c62896acf1e48fcb0f8945dc74b48f1f315)
(k 7 10 0x55824fe569d817abebfc781f37d00f02ae1ac451662150711d0b78e08d7809885b110e8715b2900b8fc08896d287b2d0a65b6a1bf8e028a32815651d28c083da996811015b350cade6092f6ca0e1f3697d7fb3))))
(br 126
(br 115
(k 5 8 0x35a28885a953c5ee48444d388b641163025a234afe0af11a57f57)
(k 8 13 0x758d34311fdcd5b220218c0406809d94a3180ab801312bcc87f034ec0400b1abe9809034c47618dfc3c41250104de17302b0d0f1280804bd93eb61b4aaece0910f11011731e046bc3c95a23d22f45e34a404ec2bc44f23cb84932ff0d011c988e60d9810697788d289a6301ece631101572d3f00acc82c148ab9848579688d2ab81ad0b98221613684e4bb16e7daa70b091290b11013c70b15791e4234ada24439cac2b1e277202b0ac789dced802624a665c5921335a260e804c942da6241c987630b2252f2058e6725684a9973090a5e4afa511314f))
(br 121
(br 119
(k 7 10 0x1583f8359e38622ae4c58af53b384b8b38694ad5c149ae940e653027e384a4813fa54b0d656156993f4b5512cd60e1586387ed5a64fca4c5e46d187166236803e9d5934c59c30e2cc403c4ca44b125b43ff5b4da52b47)
(k 8 13 0x19c65875d59342441a0e5a1e020b404ecab20cfe794c969886495b0845c7150c45b11572f44ea298871ab0021fa41450a41d62288ad8b695fecc298155f9914c6b48af87888daf20021ebf9209224df9c6e40d0343f408b989129497f074569516ca03cdfc2a03b021e6be14605c404522c90f302b66c9717eb036043f46ab7c607e92ab7b0350ec4a49e54c055947f0ff237a1e48a15b52415790917fb3303494b67b07b12d4b))
(k 8 12 0xe71ffc78fc1e454cc1d530543fab29bb81561079b6c4610ac547cd2c279f8b32b1f888279495c3c2becabc2d87b9584acc279f8aeb4040feb4041f5a54252034fc09b49598a7bc8914f0485eafdd2e540401a709ed2011495a380d571d8013b2d0fa9eb660043404cd53d418ca404378c011f30b3b16d0096a581da2d114a42389859899758f68be4789a283b41c552583b415a15c4f2269ea1f8277215c7d2ed2ef0132d0fa9253125fe2283dc075f2b090d4f1599))))))
(br 158
(br 159
(br 112
(br 181
(k 6 11 0x1660fba30f2108f4615a948cd831977a380f30d18c24a6e690c76119af61d952bd1a59162bb307007b9bf9220f1f2b0698f93f83ee5e296f24e0ad8409d2ea5e42bd091691a94755)
(k 8 12 0x3084a83abf1c4ac8bf87804b383c04b383cadfc29b8d2c31a6c0f53096979272bc09c3dc7503b1a5bc8372dd2c174620cef951c470243b0fb1f92e4f31e2b520c651bb8a6ce4e1e0c752e203cac9c03e8c9ebedc7c0acd80f9b138cf5fae0c602e2c3ec098f0f9b1382587b86cbfe5b187d7d18a9b33a85db6eba338a38fd9146175d01efe2bd1b199ebc34a0c7dc4b0f18c25e40f0fc827634b8b0721))
(k 8 11 0x8e14696f3435211cf20e622a5cc4fb90551954a5bc8a89e07abc3ed2a15c3adc98a795e27cdec85bd780bb7271fa38f0cc8f09d5c2a9e166da310b2cc247d7433166ae1e0ab68752288f3ed172559cc4675792d5d3c1c8402e6e676e07cc44f98c88128e81ee663215e8c263f6eba146d2662a45c7413199523a064cedd742b0785e2da34ad4790fb16e6e563a36aa2a45cda549988f312dd5c7c2b0faf15c961e5b6840e8d83cdc151884b12c2476e40a9d8355ea42576409692f51a4cc70895d96d570f210761))
(br 179
(k 8 13 0x5f3a9fc213fbd8421ec852c0b90bf9a82a3630c7f18bdb4c38271fd8d8273fbd8138bbdadc085d7d0f8422908474026257916654e998a712966bc6079ac0100242eae20657c0cafe187f6508432b6f60e0781e7da0083ab65d07402f7362e3f8fefea1497a97e251409372c2153b598b93eb083cc18e944552c0b01f734d1517a3615e36176a9a8d48641da4abc0d1d8162909511f615700fdcc2a3697525783387c08971b8f506ab8f831c3df1a5b0fd92689c1705c790f53a9061af07fd21ee6308a80f13343c470783152111fb32c08b5af615b1b3b01e5)
(br 183
(br 119
(k 7 11 0x12290241fc90858f91c214be42455b45c8abe82107106443984807090251cd74c252e84282260d20e435e0f8b6091e572c73ed1ad3e5b07f3178f2642526210801c54038f790928487683e0584173a71042484a55c0f2384082685e49caf239c805bd3cd3f078307838868fc9ea1f979092101)
(br 131
(k 7 11 0xa416247a6858406ae69a0fc9084803af83656fac22a239c81f6d18a4296d29e842b0292b51731b46d8501e8e9df48516c3ed851db9613707f8e23c296cba090e4c2090e41447ee1cdac27da0570ec23907c1fcb03ee7ae137f4601ffaf6bff97e46d86bcb91f8e99f090ed57)
(k 7 14 0x288887c8e0e95e28dc9db087d1cc4e0f26c1e721483c7cfdfc5ebc8290f03c180737610c3ce6989c370fc38d07f811f707c90607ec90237861e6053e63875a4479bd30a9ad82707308a8792711c858107f2ef071e43e0c34d7b08d87ee139733b010268a21e7e3e0200873970e676529a2a0f851b9370937dee703ea252af3b6157)))
(br 131
(k 8 12 0x90befb66055f53c085f6cd724497584dc288091f5eab8c21fb0a346666e18412a247016c256da3613d5c23855b47b03b4bc55c2413ecacdd842b0f80b156d03b55c1844544153095bed9ae815b0d995c05b089f726e1f6cc730febb6e122e8d3112895b0b6c4f180ad182a5234bf93df42cd6cbc5865f3885610bfc48213097781509056cc1561735d6d01d210fd9ae40ac2d6d1215a081f0b15aeb09b8b30b5e87c616d1b79c07208c2ba71bf5745)
(k 8 13 0x1fa3054741d2f1047370e61e7623d480cd8fabd3483f4b07ac7b0f31f887e111d18764ec055461057612ffd90440ae762ec3b38e19511b1520203c46cc200586dd540adc81da043c41fb3c70100bcb92c6ced854461002cd198799d89c478fc5464008bacfc008a9d8fa6ae86e008549c0fc0456a4279f82a5483a1e02763ee20041c184ecdc610fab8fa15734ff20f300f07c329c1984ec046c150743ec21d80ae8f23e9060f3b017145)))))
(br 167
(br 111
(br 126
(k 8 13 0xd7726207595e62021880bb903c189fcc19820f0eb011ad5a569d81387f3abd5e94345c136e4c4c263802d3df0c05e092c28e694250164a3f6139264b0ab3b90f101fb665281ae6a30d3312bad2517870c4021acc442010b04a16e51f99ca69b3b980befae81ece05c2dae8d5b4ae215c620b86c2cb9db0ceaf8fb22943c5287c694a2e5da3389c6114a635a375e172fe16316b11)
(k 8 13 0x59852bb728110c8597a4366073e342b5934e40e5cdac914d0641eccc5fc0f0fbcab30b01ca4b33114a6b0a59c3c290e856ce578b9381a06817a56505ef79566375a31c4f4a1387eecc4423ce5940e858351e3f02c63abd9e94453c855c0b03c4d2ccc46c4418ae43ac318315e31831707f5ee2112bc293b18bed681d65b00f9629932440f0601cc427b9085f6cc0758807930440ee6369a284443dfc045715c57b187022165721304879515ebf27abe81e440bc3831d307982ff31bf02ca5f4ac2934c5233d78d9292b57111b13d496158a56711570f61))
(br 107
(k 8 13 0x395843e8060c5282494346319a276454013f922c204b821a2b423f8540204a1a02078a9d93860d68a81fefc7f0d7b03d0a3fdfe18d8ff620e0044efe38c4c3a0f138ab89c88101ecc073931047ecb1a68a8c96630e5a6c610f313dc02f5c645da4a478fc8f15d93594a2bec8c70eb010542ed4292b640d016fe1d60266005ec3f80aee6878f638c04bc43f331b63074519fab9fc6bab8c83803d5c04fc0e8c65da9a07358580f017f1121)
(br 119
(k 7 11 0x4e4320bb41f8bd7808298798e8645da022ce3fe1f8bb403b38cf3e985da1fb032ce0cb59f68b16703cdad3f68c5283dc422588bd7ab908e60d6e61226dc9881c896e4c4251724a3de0d0c431a5390f1870c41ef05ba5b339870358595e2772621a2e52818b984ae4e3810f3068a5c7729cb8857095986ba3578fecaf81a5111f)
(br 115
(k 7 10 0x5b1f0088f84809721507ec0bb9bd8177b532d90bebf831a681b7311e16914d05c1dfc64c74382ee20dbd91ea672621383f6509fdd88e4931fd8e5ec3f9084e81251fc7f319f78fe6381b109ce54c390171b2bd914a0fd271f5fc84138b8639f1fd8c60fc6c0d89aa811b0b5b57)
(br 99
(k 8 14 0x620e4c4540421d7722a02485f40f9c98c782b0dd25d92ff1f02236025815d0f01e2e1a712bc447c7d2e81e222ef03f1c0d81a1f9b5e42079d3020709bdd8371397f3341b1a95a9fa03c9cabce6398e9862c6376b40d034fe43ebc8100f0eb1f832beb4a4ec0400858021a01b5a02760042c3ff2868010d3b270c8e604ae2e6122076404b798690487024560b0d73a508d0fd901fb20b7103cee0b0630fcd31c976444c104934096345c3615b395ec61e1a023e3e8ff3e00ecb731e0bbe947c08d78941103f4801e2ec6f79a6380d7be9258d012157)
(k 7 11 0xc1a109ee454ec1fcb9c184547ca4ec048f0d806c3858546473012b3b8806eca6b1b984861252870e1c7c174babc524787d8c0ba5c078fbffe984e52ee0a864151fd902f5a26ab46c3213ae947c34ec618bac7b405cedc50fb21ae852e870d3957))))))
(br 179
(br 127
(k 8 13 0x2a12372c71fa10322afa763fd98269f8f810263c19fc9847ca764ec046104efac704f75f1fa68fb32322a960668413ece9b0e3e012db3f1f0174261865092f1198f9f78d80b30865cc27cfd1e091ed0642e8443a689a99090c30e361861c30e6848798f8f780dd6d08070b1902cb629d08e71e05848d9250d9010b0eb6d9f8fc0873a11cc541f6107e94c70b63f4a03ed6197f3338c35ebee3d6178a6432308b74a3fb27616a57978949d86ba12729406f64bfc56644382409652d812a6c3525786187134fdccafa514a5de0bfdb7b2e6123e2947c02cbbc0b734d15190d57)
(k 7 11 0xf9fc5f28c993106442fef66a0b93dd46151b00feb73e2f62f61fdf43ebfe187f3eb0fefacaf6d30e1ec2c2a0842c7d7f2d9fd817784fa167f735683e1906b7b17271f4f6feb7020ca160202e3c5415310717d217f35e3))
(br 183
(br 119
(k 7 11 0xe4a52f900fad2697c863879b8be694a10ae94e444270b80ed2b34be856e99c88808af71094129f9b231e94bb445040736405c55c84388c83fa5006e9e68564a0e125f22a5c873958789c463a088d2829716d084e53f90e5a11703dc5cc60848842c1b9583c42272b8d2ab83984d6858c88b9c6e471a5311f)
(k 8 13 0xa5847d7f18403f44e23fce18461173880f3f9111f2901b11134347c1b3b16c07fc460cec0c78ef0f8311137021a7e721f5cc7d8d01e22af137043ac1c41b027e7d9316d7203c44810d3f83377f0114c3f1b0d129158d9d94a0521f5a7e30959b95a1d8a9c8644d07e0202705cc6187d10c153359843461871714a4a1769b3a6295187b88fab8ad310e40bfc3de560e12016560e07e95c5b4543055f5b4a1594e5fe14622522b4f704c6229444a73c05ade0b09b80e2eab411074d0e5c415044e40f1b3460f707612b572f9))
(br 131
(k 8 14 0x95f0fdab808b88fd95a415fb30af5a71017b68f655c44157d5d4f0711fa51743f67bb3174088d9747ecf6c26e05d5c0ad6c6e28d626e572f1688be2f0e0c26e5202d5cac440ad84dc2a0af5c1599b37d1b04f5a15c250e308896669b0be9580943ab8dd0624a506366a515d840fd9816c3a23093f662f0e59a444f1f92cc20cdcbfd84adf40f848ae13d2a78570b3f84f323f9487f572bb3115de3)
(k 7 12 0x10607d5f6409a5e226c78a8cbe84f1f115d002961cd1af6ae35852f6309acbdccc6b0ce6946246fc190dd1122bfcb0487981ee660afb3a6a3002aa0ca6e8825868016f33fcb04879978be8027f11004fe1f83fb6184612ffd90c9ac355c5c6c992a4953b98e5e2963063cec54149d8f8a568cc89c99076a44e2a026a4c7a53045235d1858fab86085b4c7c6b277f71)))))))
(br 78
(br 163
(br 131
(br 183
(br 187
(k 6 9 0x68b647dc1d770745c210866c2feb8144321af09e2e0fa609a1f2cf070982601d3cf65fa6887cd7d88139b2c47217070f)
(br 207
(k 7 13 0x30ab8481f5704d1f57091fd017a382848399f33e14610a84b69a8a53b10a23c582bbe269b19e0e634d6d650145f090c28e19e9aca07df647c55b45f66b3ccfc3395b0263089ea3d60f6d0f94a0fe96ee407f4b7723ee13434b62e3f609aca2ecfa719e7161851d024ca0783e59f0a5eff6228eada308e852af1f0c3ae212f8d37)
(br 227
(k 7 12 0xe900c7f469043373e069a4253c07c5e9ca50d11a74bb86849b85709006dbd200cbd3c27868ac1d1f00d0eba50a426340f713461512ed3f1370a29a1bd6d894a03c180e121bb0e983f84ab9b4a50490d2a6e1f0a1c73c0441c14c22e3657c529b8b879ae17f341c278bcda2829af288af4f86862432b15f96cf5f07b15b)
(k 8 12 0x1d80e8fa685316da66b3c3722dc8074dee524bcc219599e3a7220e94430533c098ee6a289ee9084dd240fbe68636dd50e34a054f50fd911c2a3902e3e6e063291fb16d5ed5b33c1f7b933cbca503886319dd5c3c7749d903e6e2b8dfa417e14370d07319a928072481f1f70f8512e185eb6d27b485e344c63ee68bb831e18fb9dd240a9cc1a631f745d90071484e153c03b68162a027b25fe9f4f3503f0a01c3dc34dc95fecc306ea24a15c341b97f90caf0aeecf5ed09))))
(br 120
(br 87
(k 7 11 0xe9e18d3c5b69c05083369e1141cc6db6a17a8bb43f6830077d094f0d13409070621208e0a1306be5584dd94cb194aab23cd8263181e264618a283b6813074f11031e6a8a580eda31e94477374cd8394b18c63236d4d21b284d09c4966294e7b24109631f)
(k 8 14 0x936ce804a59f58124b8434b093eb7b0221208a5ce81f09012bebd4b02c96850492e093eb02675b48cd44503e12f613d4ae123b1ef224b3459d017365992c744b4e813071112d3bef43e47760866a074d5ec2406a5e2ee03a0a6af6123de01412bd10e0d2c4b10ada0f90c24d40f84ddb7c8575d8224335093eb23021eb86583cdaf8872af600c143ed3ac11a38095508e46260e22074247e74bc0906a1abd849f5814cf687d451167b6d414a286a1eef6c3091ef4f12efa3b01a85b98fdd0a460fb368b56da099a5bb2318443a52f4b65))
(br 134
(k 6 11 0x3d0c0e5e03f6956ce52c268483b452ad9cab84d0bee42fa54b030061fb9529b86b062d6562234874892b4d10862735c9040257d7a62bb0c62118af8623ab646528c514173707b3)
(br 162
(k 8 11 0xfa15d844402a5818029ca18099ca2b0944742182ab6bc431141316d2c1d37b932504c90fab8c314539610dc2787bf180287e8f73e1fe345eeac828a06d60b6629e30843af007a2264600cc53d7c214cca26e01a787b8314700a18cba38f588631d310c0518b0898b93713cc40d141c16c151c31030ea349987c0d340e41d1c69031106e310708a1f31104df5c471b40da603d66eea1d254d1146d02cdcbdc1dab17d1c4d8425af837711d4389)
(br 190
(k 8 14 0x59d2f4b31390a42937598f90a4b02f9b1126d344b05eda3670d3c441c24722193bc3e0465f552f09e1d604cbcbfc5547e84f1e6c130628b4203c3d6278e0e220a8e0fad6e64d12c8207b30866e01cbc0ed5f7d124d25f01cbd2ee47d0451c0bc8d2d0c140c89224449bc2928452f708b136a12c6b293701c3b6a00e9a92b1355ed0a53f2db1ac14b58072fbbf39f3279e58050fb1d7f501d073725b903a0f9119b8b823e32288b6d10d160ab67206213476d0cf712fce862679dc248d2cd7087aeee25b88431f1026e21f6d723372f61)
(br 106
(br 225
(k 7 11 0x26c0f13112245eaa31a689b11d926c1fe1791a19662bc853c08a46d91311554451eb415e1e2fe8a490944118189a082f0f22524369181b91c481195552f130da108c6553ac01898fc966228a0451d660e56d14090f797af838094f024bc615d9140490a78125ef613c247bc30a5cda093505e97764602e9a09611b6728610914c56c711b506710c76e55161f371d)
(br 211
(k 6 10 0x1ce12d20480922cbf7327f4d2e74bfa404811092f7b102960902212408252cbe7410c7f60ed9f4b0555f470923350260e1ec24fad3c0738812716dcaa2c511f37)
(k 8 16 0xc221d0806a20255c064216ef45b4f310961da4d1a50c2587689686be9de18423d097a836c914c41efc03b086287b62181843a115425978b69e0e6201a8af811efdb60f4205e0f0603de988356d10c1f6491d4d234eb006265510c611d4d8b08e9a3e26c2f4d91937b28e0af395b5f2bef4d2862bd3c17aaa3d6862188875eae2f42f1eb5f70bc7b4bd18ec831130e65d151c1c4418b08124218a180321cb9b6036910d7d3bc27c2183ec037f563d788c31e6f6d27d61ef1854eb63f230886e2c910c0e2c0255c1d5a0c4e50c44ad1fdd)))
(k 7 11 0x12c4b2f0094eb0a59193c1848db43097a5b282ed2f0371c12d94341f9da52748225c083e0f86c2dc83e2786849b815a42b6629e11662421f3701c86ae3e86b7d215281807c1f0d7357091ce9e01cdc0e9407568ad8f3172b401ec83b9906cc6b0a25da224de1494039b8b831b316d2c8937410ca9608ccc0bb5bd4265fe8b0fb372f610bdd)))))))
(br 111
(br 116
(br 183
(k 7 10 0x56a22281ee1e0e29c1b260069d72762c5a47f4007643d3e1411404228087838af851a9791821a2b580fd103c9e262781f31f70f4507058858f976a8a089e1b6ed844f3e84f36c285d285d85892d69f7201a85770f012d)
(br 178
(k 7 9 0x33490f7214965cc781a4b1aa0a994a05a5e42161090e9f74168bd84145cec40712a9e529372ea0420f6928839622e54d44b5fc28be8d7335891482c21443dc2087d8927de5ee0fda50458f9307dcc1f49b92b)
(br 175
(k 7 9 0xa149071442483bba869432d241c2483d2857cceb917360c51146946cc788bdd3fa7890dd8109442e945111d54971f8a2758510a76169fd3c186baac59ae55478d010f1242ed0260e924a16b5c49077561)
(k 8 13 0x11c51278b8d12b23a284222db49e0ae3f23333481e9e2e169a4599a42db4570fba7a283a483e2082ce2c047ae642903d60200e9a68fba8611cd0ada69331774a0fe043ef729e184a47d26241f03ebc0075d86560e1cd8656a203cac008d386560e02d8656a21fe158d42b4f0a256158399824cfddccc079993f0c0ad3f0c1c2b510ff01e56589980e9e1f30a5c8041a4cc0415bd95c933f4f070e6b12b518f09764a0c06bc1289b969203ed25dc81b10735d5e2b514b0f7))))
(br 102
(br 99
(k 7 10 0x52896869917afe9224c742e6703fc310fb4787b8090f76885e249f88e9a80ed49924742e05c74017b671fcbcb42f00edee195fc3ec463fa1780ed931d87f85e470a1da4e3c3754c747f492d3321)
(br 117
(k 6 10 0xb9184308fea16e4161a309144223c18bca24fbb0ec9e1d93dc4ae12061db11442165fe1da4f0614938c080ff7e2a6925fe390fd4b69)
(br 162
(k 6 8 0x109b4ba61aca51492fe4706d4b348318397d303107d307681d3ed2394a28bd12da4cc4d1d4961)
(k 8 15 0xd20842f740751d8486ea218164b3312474a20480bf857490844b616d08614b0a28c2920fe0e92423a30884bc17f9d8091803bb87f0701cbd5c4309cd887f076704b61398fd042e227ab8312139dd6f10fe0e185c5247bb109e0ece3095e3f42bcfea02e257062c273babee10697a6008031a6945014850c18b084225b0b288612f4d84bc52a9cbfc398505fe631a024600252077f15c020ed2103b4aec20963ba60743b4840100634d28a876a03b584529c805fc05588840545430fb0d))))
(br 158
(br 136
(k 7 12 0x9e0a7f21e188995e0bc7c02fe165782f5e3c5703b4278289c780474dd229b2ce36774ff12af185aca402984c41787ab857978784c0298eea7a081fbfb1cec090267f20a9e167b38eaf4a8018d1078f0a1a01504fc398b00a0216c153c278297c7988522f36867294f5707)
(k 7 12 0xec3f61eaf01decb38795838080956e161e9a189c8620a03dc7a838481514674a8fe1d8e212461d8a77309956516ece758b17a0e561e028e01e02523e12c3c17490a5145b9147407e9495b583a94a28572949890261e4108e1e131d6dc74bc50a38c469b105609b3a395c3c25c0414ae47831132b47450761))
(br 165
(br 67
(k 7 10 0xa69a30b4c7d321487c9e0e90c0bf8c2d852c29218332905e1696c2ae284fdd06024d55e308985a38788e0f91ca4a106652ae15a5b0a48350cc33a70ccfc7f4c4330671d1f1fd570ce3e57809d829531782957dd19e120f9674f21)
(br 107
(k 6 9 0x5434c8d6008d4615f501a035a3a185af8c2389802baa186b0b611d2f0f08e5200d0fb5ed3335cbdc60763c1d0d536149)
(br 117
(k 7 9 0x176bf23899986b1fd021098d4fe31723a1fd01ddd214f0dd213743c923a66a65d843020d04f6981235021a3fa52804ec4f068990f95bbf171a4035767ea5c97ae7474bdc3b2516c1a4f0347fbb062024f5bbfb545)
(br 97
(k 7 11 0x72b4501052163e03e0f87c9fa8da148fa2df8184a5dc7c7f55c0bd852419c04013ba0cfd4bdc17d9fba0c0165abc2f130b350f18473c7e83ac04df075b6cd46100edfa17d41e3f4070eb01974547016a51f06b1a538f783e1d637e343404ec1f0023a3643e016729214f)
(k 8 11 0x3f0110d5c9d18e06809f9a9882b0e87c8308e81d24cc158743e423a499c08fea61269f8c23878a50f0ae420ee951594109891e0c746102cc77723948f87e470667e620681a3fa70d4079307595a7f0d8d3b01231fd0fe02311876c1141c3e6fc17c0932ff219c85321f20ff063a33808ceda8a4630887a202a38fe02a3c7a84f0f0a46d0f91fd3cc01d145bf2b1840130a79807219b1fe0c0106adac28f165c845d13100eb1ffb778fe3f6771a690d5b)))))
(br 172
(br 81
(k 7 11 0x22895c703dcad5e1e02fe07f8f510127e9eae16c1cb3c28fd3cc43f88b1fe698c18240a0242188627208a0a6202862884200802cb9165bd3018d45310970020ba6f61ee03dc3c57492f4b61)
(br 53
(k 8 12 0xdbb6af17a013110d5c140242c3c57494700490ab809d947670025b317f086ae50a38bd10c065c2d74c268ab6620b2a1fcbfc8e5cca8014b02c12ae05a391b284193d6a75a105dd827aba28ae1ee1207e22e0f78d114229880daadc780e6347f20b310b60919e153d5c842db695d844a92401309cba87207c6b3a39fe2c27b64162633c4d9c498909a1e30a88fe47010f7086625716609017f452b)
(br 67
(k 7 12 0x1a5351c4b6100f77f1a4da8e9a0c5423d634bbb0e98ae15e5e0f733bf808aec21423b013f74182d8bfc073cae168e1e0698b47d0a3942570ad2d85253203b7f0f012bc63b3caa3c010064c7316209f9883b653691e3f4f5721)
(k 8 12 0x23a0cc70c4140b02a3de897050e51c043f97791caf12e9613c702d1c8d9430a0c612f00a429e2386247cb018d1fd2cd3162b91c259fc8d3ce93050728e25a1ba802317f8f0578087925fc860a47657bf808671fd3113d5c84fc4711d8405016542582c78c31647887a69918525ffddc07a1ec8c230a4858c2a106f54761d10a14761d71844713311848e528a328d316049f87f1fd1d8af054f8f21db))))
(br 186
(k 7 14 0x11d34470f94813e3c3d5c1315e7e163e420bc24028e883122f4702b2ff0b4b076b08474d0ada147172163e520ad3f92f752882163e0fd3c3e0b1042925339fc3c2916eeab9088ba10768892b4b02cb62584abb0c28b91f07e940827e163e2782803aa51fd73a76ac4821d61e149625a39e9477755c8417ab8d72f4b610d)
(br 81
(k 8 14 0xb4f2157005214328813214f310620f51610c47e2a8ce5a05b997f8510f7f15e1e426103b4832bc3d2cd30951d052109b3f70165e3514c50c0400b4eb6623b0431fd3116d5c5b3ba51843143b902c19c7d5e940fd81f1fb2797596a663fa008e4d4c400ca95cee140610b1f5fabd2815d447e943f97f809d8aa1560cbca225d4a869915f5a424b9c8089a510585787ca8ee872261582d16c23e631a1b63e2731cf1e0a1da4f6900f2f73d8cc7f433908d5047f004014d1f218674ed208261d51212d3f17)
(k 6 8 0x470f0fa684547076b0869d33451469284bc3d0c0fad9040fc4cc40fafad194168769fa1807cc3ebcbc0289cd8fe051d8f21))))))))
(br 99
(br 166
(br 116
(k 7 12 0x4b22c19ebe0e630027ee148060e262c1caf8b302afc480ac6626a460863c295300783004873ca6045ac2989d98b09f055f358418157d2c831200abe0e2b0f7312bc536b0ed4f0692f71318a2c8f1d40f254bd7027160a3b2cf57829883978290fa4866ebc4b3cbcc60bf5c4f17a48b8d60999efa752f532d)
(k 7 11 0x94f4fd55024a4af0fb825662a82988052f15e0f7054f598760bd1a4b090d015707d555f06252c75a0e74fa500aa80200a583b4076af8d6a69e52f20ac4ca50ae31ddaf110c6622b8786226523e09e6257070629e2605216d7ab857e8af98838ad3113cb0c6520aec6539613dd21))
(br 136
(br 211
(k 7 11 0x1d8087324b18183da00ed34a081b1b28104fc4c40449119a282066ace00d051e32e2c3c018d40403414782ab4bc014055c010fee7c0dd21d804171fd8ed5cd914e1e9206ca03a62020ce9bb268a4819a968c93128824878e95a02a089cd91e7302606298b0148262098297fd670c5ce1ee120e01e3a2e0ef9c065e6b81dc2bb95a2ecacd672d4f)
(br 183
(k 7 13 0x7d5c648281aae9e02d3c5e0600b9686d28f8528e8fea4c499f89a80aae3b010c54a1689809010e70120848295cc716c139ae7209883a7851050ee2c2d06805313ba709e82d20627831d70f88861e3060c47f403458c53eace74c00ed41c9054f0ec0416b193cdb0ed0169f0093c2449125ec3b43476ae31aac03c5a0801772d030f)
(br 218
(br 221
(k 7 11 0x3075f00d8c530d57c004c4aebec62f8d4b317c058c8d6c13033290317f5cd135f0123129ab0708fcd132982756d60a6ab29090d65262248768ea780ae821e9356075ec15d04faf6922e289ac7d1d532d)
(br 186
(k 6 7 0x2ac575b0ec575b00e066a4600626e60195e2cbc1dc7acc07068ed5cb4291695a079495a57948fea7680a1481b480ed171a806d239414f)
(br 196
(k 6 10 0xd5b1810c058d6c7d429c82f75e6b15e0241090060e1cb5c5a7831bd8b944a65a2b8ee0d31e20e7e61040dec01398b2f)
(k 8 12 0x300cfe40d57ac00bd85e723fa623a0be6a7e6018066a0d7b00ce64c313483f973b31e41222cd4c4042f030b0e6318f008d70397819d8032ef2085785b9b4829070c44c07030066a1e42c06d23b9ff7f502c8b3b0067f226dfbc2da634031a834af02fae261d69b50040145ad9ca78763f301ee3eb7615e021dab05d8cb40704c7c406cfa164c034d9e407af734f0231d172f80289cd85a0e218720f5f56004c4761dabb1ad9ae47dd80731052fd3))))
(br 204
(k 8 14 0xd60f75587603a6c568080d8cd48c15c26bec64d81d311d95d8c8c68b5aac1d95d7eda2c63eab618886ae1890d7ec13cf00ad3311d2f05cbf6cf18c74044faae03002066a0b86bd8c61e6009db7e80e1d01e63ad60ea499817490743cc4cb41d0b83b562887b82896e983107248eb7e82973458410700e0a3a6b31330a43fa23d7f3403690bd07241d1f980a760280d241d37880a7618ebe980eaf85dbc4761f70f3134f)
(k 7 11 0x83b416e889fd1db030b73e0f307c2d010d5717c068b85a03cc4c75bc5fbc6c8743dec57b4ab48205c4c747dd3c1d2f80f31f88f6d5807fb8d581e6bec60c61eb601f1e5780add58a47d40087d4009db1ad966030c412026a46479ac47dde988f8b0f2f05c318783a6303dec5e6c030e818dee041a1eae9203a004d57cdfbd3a1e6390fb9e1d7b532d7f)))))
(br 186
(k 7 12 0x414b73a7829fc02a782953cb4a4e5e4a51b4ae52016d92bcb77405134f01402e041a134aae223e1ac44208881991ed29ed652a61ac446b5c84fa7b4d29480583d089835a08884f6b29538b027dcb5948768f23e9725f62bc3ecabd7e71d6841c17dc86b31906041b4a05110daa707eede41d6acd69f722053e94a4b4230523ece3385c630ff2d4d03)
(br 126
(k 7 10 0x531730c44c06988ae9a2bcc49e004355c4694791449a02062b4a43fc7ed282d290b5340bb42ed6f7cf1151dd02d114f0a29f1e260634a0151067012d4d0325004ab8080206a2024632d0129004d60a4069ee62b8496e01b5c588832d5d6c2b91b3b18658bb386717632d4d0f)
(k 8 12 0x820d29eae601fd7b9f8127caa0bbe7d3da62e940685618e3765ccb4674d218632d0a25da2b4d21bf85e690633f32aa69ac58091609f86573e1045f16579026a0fc845fbdcd2c2b146be3c1458c63e92d19d34358b0100465b587599600e89a8dd01af430504f31073c8021309a020e20d2c634afe074052f1fc052c06a1a0a02089f60cc50c5783e2298922c1d3c36c496851830a25a0a03d5b380b69d160e0a5e060150c0c75bd10ecb86388b99d80bf80a338cfd29a0ec0427b5a7a808bf7a59a21a9db2c0415cc17e782d67d1430432fcf04bc9074f8b030f39)))))
(br 107
(br 166
(k 8 11 0xf2922d54f25c93f479731881eb2fc48bc05f9f43960f16060122903dcc444045294bc8075f50b5245f28b9819582bc3ac0e55310ab16095711002aaf2044515309b98af07954462cd12a856a245a5c1cc40c141bf4141cc70be0e0a2ed570c40c01adfa0a626b99f5a35cec9e2fc4eca7a89813c4d7c1ee0e188258c00b98c4c70989290f3ae1960a6215c14241c4dd8a24d72f2d5515)
(br 121
(br 186
(k 7 10 0x11c493d3600a2623160f9a684f458984f5f17c566c5f4d3fb09e13c462c4c02b98566c9bd207534ea1a44452fe5e8aa980ea9da811b28a87f829530a4368f59cc2b5f761238907606610761f7a02a6a76da4fb12d)
(br 201
(k 7 12 0xcf054d1439b0689ae783843cf0279e6b3646e33348b068adecca5b4f057e6b48f987faf5bab0af0d2784fab578f9c685609ebea56d615a881cd43dc0444e6c1304dd45b7f6b5300f5e891aac1c13c344e6c2781803131a23e25b753fcf781f103d96b2d)
(br 196
(k 7 11 0x557c09889781ac0c3fc2981e7afb968071f31694a29444fac03de34ec3ad6c07454157dc5be94d0d25f64f28417c14065d5c1481c54158509ea608c4cbc449734819db993a3487f74417b45c47f071d12e0a32d2eda186d8e87f1d6d83a187f5b039ac648f584cbc4403b9805072f038b)
(k 7 12 0x1f10c3c712be03916690bf9eb61fa348af2eb6cadc6d581f35f50be5d60d5b0f700cc20ef560e29c485f1a5953b127e6e605f6c2fa3080ad83a16c48f881f3068a1cf23612f7529410edc3c60c34802b61fa0021d61f35b8dab2dc0f66224695f5730f8801115b4d7f0ec13cfac353b420752f07032189e231605f976a0f9c6cb84f00888072d1f535840767c029ea47435b05))))
(br 116
(br 201
(k 7 12 0x5600800e5d582d782697286055fd73cd57c8b09316ca9e069e47cc046fea953349156ca0ea3d64b3a23132d0719e5a16a481a066faa60696b7784f2d491a4690d73b5104797f1e414795cdf789a0796a49aa6d0bdf7276e66a348a52d6517a5aa63c8f9c6b580b4fb74b8c1357d4043b4fb1f30ec398fb4aeab650b2d63)
(k 8 11 0x16b191609aaa15052ef1a434ddd297a4f0573d900e5f58b0b41fc2e95943e60f9a9b9a080bfc2dcd174a1690d160a5e2184d1f322c9ebe0e5787b832a68b42d4eb5f503b35230b5943e6e6c61aeab162d219780895110a83a94a784f116b044bd4c35888ddbb5ca94a4a1088989e2f35a9c58344af678c3e60704bc61f3634d04f99b294ed44f02cd41527414ec3fc1d44aa69e07ac8cbc08c1e2c3d918aaa6bee27822fdee6671230876661db68b9651ad4d3c072f772d49))
(k 7 12 0x1e4458a65a529e50a380eb1ab98632d0bbdce943197a5deca122a02436d1c4cab425ca6b080ed5f0b69f1e16d3c3454470f68612f9f13b2a23a9824074d0479d3ef2e4d4410f11cbcb6f4d24f8e61a11dcd6cad1921e55d9534f1105))))
(br 115
(br 91
(k 6 8 0xb7d042174a1f5143b441003160ed4500043eac1d347cc0c7d006ea0195809be27a80e2c210ed054f)
(k 8 14 0xc2573e16808017f2109f2328804d6649d0e80195afcf8220195de916019580a298857c7035229581cf8df07ccfbc044c41c7bd1401c44c4630335010504fdaa7ad282a7d22c153c2fc736f74dd292e0b1a1c83939b7ba6e949705b55700701110a82057c17cd48a0e0222278a82cc8736b458020a09307c7017f21315b0089155c7bc05ab811570f3811a8f802150d4d97300bf9084805888f804b296cd4541168a6a424e815b935393102d3ef451173e720084507230ae7c1891a083e8e616df2469d2d35036d))
(br 119
(br 91
(k 7 11 0x110b1f23ca60a59c03ca764ae2c0c2b238163e0a51f160676156064f58b39d5f3622d7e68456cd9d82be2d9c8424041aca5360ed791565de35944021da06fa108834e6dd295e7388e57808b88e7395efde03a7d336108fe4214f504cabce0ae7c0390c789fd901038b0214f56dd78026a2a826766bdc70c1110e9f38480601aa820e48783f96f103b1ead208fbb2c4c4103210ed05)
(br 101
(br 67
(k 7 10 0x3e0f9f68b71f2ff1123f3e0040c6388908123e0180410ad98d3ee8021f22c0cac14cc807394702d2949790f849b922ce40dd409cc8121087e7fdfd4048b59413386265eb71a1e66443be049732a4dd588f9b04b8a48a803d58b5fd41e2aec4030f390c47c090263b8ea76d589455bb8780c4a4bd6ac010fc96cb6c4842d3e8772d034967)
(br 51
(k 7 11 0x46384e7d1fbe03fcad418bcf92a1a006f2cf7600a7e82bc46f4141482e347203be5a15a952d20e7c4181c0dc82e79e7cb7020a05e7ce4c46703e97d8083954d4010063d41a7d2900a421fe7022bde95132225fe6e8237a0085b88a82eb5ef13201112ff042012eb9f08b1a1ba7e2a6453501a3fb7767710eb09)
(br 59
(k 6 11 0x48f31c4f7c4ad594a0ea228e0a015b2363dcc0cf3e3cadd2c68039f2dd3c58aa053ca88a38293f44cc30859ebc5580948c36529976a767032d)
(k 8 12 0x650df67bbab1fd47807ed9dceec31a75b0ca2214cbad7bc2a9758bd2eb5ef95196ac2111c65a704c55cc65bd0cace409a875b88480b968248b3567029ab091173e45d5a3c5da9dec011fcb2d9cb45c45826ac090bc7b8b28490f75582ddd15a282d49158573f8622f74576226c13abb16701594a2bd89b8104d1413052f3025b621e6063570229d4a633e0260f624d87c9fd8af07cbd99f3c03c5143e47d19da7ce33948496fd1f72ebdec1e4a5bf407d9ca72c2a13b12d172940289b988f1604454052109715b8d))))
(br 97
(br 136
(k 7 12 0xae1a1888a8115ea21aaece15026a6bb2d9a66a0a2b841bf3284157bb670dd3383a0894fec16e415b07e4ca8aceae05810040a6b1a004d48b18817addcfc59c47ca7eb9f755c340b55d9ca2189a8512ff458692c286fb9d9cc4c718e639fc878af5f0883b38329cefd14c7250b570af0e8782db3e9838082b8397587f22dbf41051ef)
(k 7 10 0x1a86a7ea738f79ceae2239c7bc3501c7bc3435111503de01472a8262a8a27a87bc6a0f78682ae8a84355c07b88d68044bbcbb47d0894b1e929ea39e3c220a17f857053f50b5d1570a5c47bc345664c903ae2c91307544352b8c4a432c08e61a029a80552c080a6b1a294961441b995c7387847d913051ef111f))
(br 105
(k 8 13 0x38513e2607b4b66408968f80b7300b13419b0cf0a624203f7233d2c282adcd9c3cb38fc280b1ab614a2101b3c2dd9fdd89d2bb2ec2d5b3ef1fd8315b37780a7f71a13ece46add280a0b0e3be9b006ce5b4a7de3fb1ed4510b7608616e408cd93e5b086362c14d400656419f8b066af8b538e9a2b3c462d6c3cada847b445818038b0f08b03751585aced6149165b2b01dd42167ab8539)
(k 8 11 0x838539003010d0501a006bdf020d8531b90021fa0354cb5760e68e0a045141a39011ed0062120cce72622bd7e556030b420f82da104e6c8437e35946f120853be3da8a10814061098c0802008f680200afc8ab31818539a5042088f87202044b4e6af4a27e9cc73397d1cf4a27ab98e78d8b050d5021aa9cfd426c0e23a6738731115138d05622838295e026ed680d0515990af110444c154a3e07dc4c578381d0eb0389e5881a71927383c682ee8058100bce41450b42ec901d61a8b07b16721315b)))))
(k 6 10 0x72020fe578290c780eb0926809d8616d00804b0a48c24345054735c558b1b4ab3b082da559db98981ca49591e36d5b1802ead1e1e760ceadb41d3403c22a08fe8010f9f058f4303)))))))
(br 159
(br 203
(br 107
(k 7 11 0x39780e39b105b85a84dd84009b818782a0769426ec292015d97101f7ce152f1caa32fb761061e52dd74bd54647185bc69f8b8c3ec46ba0743c0fb6b710731651868165bc5c6815196516f463f300401653b0ea621939230c262518f59476f2a003166e1f9800c5c69bda85737e30333e1bab8611d713f122c2ae5390fb2fa9)
(k 7 13 0xc88b5f3172060165853b0db3a18872da7285d0e5839f1c8b81af9906ca770a9e178610b1851dcb3a7280201f2d39465d4e8fb4e50dddf800dc9f69c67003165edabde00463163685c6c29b8c22dc6461135d5182eb6a393f54479d803a30c28e035d6d6511e6e01845c790a7828371fd00d2e1fda31842f035d6d8d69))
(br 183
(k 6 10 0x5f46d70e9b82f0104e026e3da054ec038763056a30f012fe470704f070121000ca8384501b747610029d93d7494a608bae27128d865941081e8a19a335c1b275d8d0369)
(br 193
(k 7 11 0x21c4f0f9b8020e40cfa016502c010663df44f0640c16340113c147d00b28c230be90e2ea782c692b489b54836abb203e6f5c394dea4099b8bd8423cdd8554754c3b01476d2019bf1f0ec602101310e53d6c08415aa9ed20140c10806020aae15e4eb45908098cb86105839f4312b03e42618f87b3)
(br 73
(k 8 11 0xc20a1c80a393da46912827b9c09a7644bc09a410988976ef571b011cd9855191c62b91aed485e15bc81d079505e62152ff18e02ae549c8da58096dc754c00495a4008bd4bad2c12c09a6cd74348047ac108397a87504b460e08dc6dea4758c2591b3c005a4957408ea58c4b465e5fa04f0513c0495a45d1782f31076e1a5800b4d184b8134ae8b725c04fc45f8492a2d98b31d0d296e22f5377)
(br 63
(k 7 11 0x3dc0125690647f60ed1c6ba0049c3dcbc52c12e04d2bb661385707210ec3b12abd4843b20e81276260540352219b0d2da27365ad6e28d84bc658c010049a80b4928e35d07b8320bc64fec1db8696204d2ba2fc2516cddc0f69d80bae2026a4a0ec0c07b880b1b483934be8d2da0fe93c26cc3c8181b46cbc47c584b9e70120dd78d4806ae39010bca907154bcd)
(k 8 14 0x3598c1f3d8b6da37661c80da918554bc2bbd278b35b024726ada2d83655156a6bc4a9571c80a58377180137a30024e0ac9c0e3e21fc3fdad16cc38b084e3094c743755284461f94583464bc04a75de8a69e5484f2e03ca65e1a02960261c4b824dd4c228083aa2809889e27ae97e22c065d14241bae9161ecc6100cb09bc380319970dc2cbd7a4f04e1605e1b521201902729fe9d6a4792dd3b4ea4f2e02960875d8f85845472780848390049e3df4470640c14278323f2e7030e45327014b698d77))))))
(br 131
(br 183
(k 8 12 0x1861c6c1da03b46bb98581db3f727e06017b2a70300e2a125082f0b1519e364d036100e1481d8456e47d158a16147396d08e121f40ee41f0123ed7486bd83ed073287c579e03db44703ca59428be8687c56e250cab09b80307374ad9080c1ce40f0541c2403f6614377d0aca73d87ecfb4c61581c3885d9214945e2da1cfc43743c684b0ab92e7d03f22a027b273178fb09f5740c8fc8fc155b1ce2a3f090700ed9f030398703c7d4037551612b02a0e0fa68179a9a4240f4f114705)
(br 175
(br 172
(k 6 9 0x54d086982a79080297b91dcc47028d8dc0c024bff648e1ce123f20a2a1b463a5a7e8d82587dae8da4b5f19025af8f788e242411e8654059094594510d3761)
(k 8 12 0xa92a15e35dd12c2108aac2fa036bbdfa268402898a91222c296019c77713b461533610d9615118555f40842a2772037b2a21c4dc4d842c150540fca98e1b8fdfb0bb84ae83f21f03f342aa079421dcbb98099d48c73d9550479a11bb8784888348fc8f8807829d5540dc76fc4e841b44dcc014af1aee890911614700a2a5082a0a8ca583f20a00577095f099b244828da8b080b8b3e87eae0ca16c26e458758e1f8614f104f674c7e4037d052141))
(br 179
(k 8 14 0x1ecc36972614bcd0077d6d0481d110e2162a9767b259a087e0b96507cd44a59280e91c142423ecb6851331720608c7586252f8c6d003c4807a3cdd96d65450294b610a97a28fa44bb36d0c2472595c308552ecf3594151f88dc6144b3638ed1e6ea811838a8234d0be460ec313b2084c2ae0ad9a081859422fb662eb6194bf49528e6823d9208ca4b12112121907ca31d4d61570c3b22bb281f232db5410beb2e68dd3ab0c489f573e8bd983e9492c839a1468c145342cbf75426ab8b828838d8254b4d890387)
(br 191
(k 7 11 0xc20740932afe685c660e0c387651545f07bfcd0b8159183998d841770c25632c57b21b928399859a7838bae8097368c7430a8c5205e632376102898eba8291d01f97409bae8bb880a29ae90e3741021370b09e6efb3ee01446411b2e4ddbd41f454842fbeb082b112a81c174c077f89)
(k 8 13 0xaa2e12efc2e2cc5d6c7d455230821fb17199b8d80f471486e3adc89637250466614e6ec8522e3ae227851b5859a342cdd376482661f835b35b167761f6cd6c8c554f014c26e2eba11f64821facc9617ecd6c0d97c3b7b76460c23ef62e97296666e698d67d034f8904d5e02a342e4e0a6a203ebc5a87ecbe82a37f9a330416151171b01985a689f720a30eae4f05035483ab6829491f06e661b8b8ea680ea0bb8cc371751615d08420a68054121dd54826ae8aecc4bb91169615c3828181512aa2eaba1d544ac12a4a9aa94b1d6189e3)))))
(br 127
(br 183
(br 99
(k 7 12 0xa422019bf9d8e43ee68b1b878080a0db58a29a1e43cd60c828360087d740d977a8a680f2fb088d6525114534fb5bdc01ee636009b865441cef4640f0eb0047c07838da6a7989ad30251baea6a48537301e2c01370f03c0782a883e07014e6a29a32ee03e2caf2917a290bd75c6c2f507ad3acbf6320e0146c0f371ba5fb01e369d60e32a21ae0e366b81ca21e2f41c2ed51194d8303)
(k 7 12 0x6d342ba88bc3c3e40300302fd69e76035726e0a81e024fa2c3ffa700f07720676670a025651ef1f0281629a3e196103e9a06af0e12e16dffd2efd63da2a5700873574f80707f64029a9e626a383da00c6812a6b8b2c1819db18b99f04c254d710444d8b3904d39037d1165126818284ab0a380cdc0506c394d3b0169))
(br 179
(br 193
(k 6 9 0x57b30c2af0e0021ef835ef14c666f50048b059f0046ca881c16540382abc69d8011f15ea407786531b730ec7da838b033f)
(br 203
(k 7 12 0x2cc6c0aa58c84b231f581f51536ff08b194b0471a653b9f0329600a0c960083306ca0bd3482ec9e40c031a772a02c3286c5a5801653b5715c0f54876651b01004005372d3f4268d9a4039446dfbdcc348ed94693ed02c77071601fae0e17a4aba9a268057ed0f5119033f)
(k 8 12 0x2a3212ac20087ab8f9663f60127d65b1a8123de1e6450ff15c2a0ec3c079d8983b0f4d0300c264d0029a761855c247c5700c4c0780cdd48ae4d012aec2178a85e26a8818c879011440055cfc011a9d8781800ab81626ab819f802763e018964a7907e28e195e463603520741c4d5119cd65011b0c7dd461e0603c94f201a90a2ba32089621f87827987a6ab8180aa5858749b57a918417a58a85e5103192fdd5)))
(br 175
(br 203
(k 7 12 0x6f20067e6e020960f9f809bc18ae110186e14e2c6e961b83f167e021e08b58574788387c4690fdcc0f195101f10f5deae6a437070dd54044b15096019fb980716220a0d372472b9b857730cad2321ce5fe570d374b61)
(br 193
(k 7 10 0x1b86eee07d80add006361f6f61d8ddde34098f88360e0021e6b3b3e8370c8f795e1f20bb3860066c39cf1b8118b1b80a378602803050ddce510f8d0f93f0c2ba3083f642604e3c73c130611eb010f1d53)
(k 8 11 0x7b88d2f0c1ab48fc018043c196102a4612964a118727ec300182aeb4802078819f804d4865752c9428d2dec04e3c4141e4aa7aa0d41879c0f0137022c215094b2512e53004dc195484a5df811090e4fd8612c3c1ff4b7c141509250754607883a1e5ee28da5154f54df07b86e8ac30370f010a21d61f033f28c3f090c3ce5103dc04dc078e8370da307b87cb0d2c0e87c8008e86eda9a34b0043a30db87c9b8716945538d77)))
(br 191
(k 7 10 0x387251982ce805011c41f23de5b0e2026e4a9c70c1c5770ca6388715d0bd46f0c5c550ec1cce34008380382caae80ae3aad2018320307002f6039990e00c165c5c6c011983746cb8b8fa0d266060baaba0bd45d361d71b3)
(k 8 12 0x3d8015500544bd1d32e02f6960150406984bdf646c9f87f0abde2552efc4b17f846ae3640c798d3f553303c010155c010f3083206a21f81fa819f9daa8b8d92e0fc511a5352c655218434a5a68c81f51a92fdd503e265ec8d8c36e15c03469f8daa80f58c2552f723f68f646401a0adc6d34cc00d48260fd4985443f0ec3b3f1b0caa8bae812365ac005fdd67523a034dc0d4b15296137eee069094ba907eae3e03dac0f54358743c308ea487e0d634375f33ba91771)))))
(br 175
(br 107
(br 173
(k 6 11 0x24adc552a43761b7d90936e27095611b51410444e0a986a4746c8f64183f6d46601b9c9da02b189e21561231b950c3ba18461cddd3101f80854246131cbd9138cbd9195f07)
(br 203
(k 7 11 0x1cb08329a9d8764edfb553ca61b461575f50615d65811b7300a5cd081855a9238aa060201524462c00a4a394f1841fafd92916726b5213ed4cdb23184db051fd1b310628e01ee45118828180bbb28414541c9187e41a5c82a16cac23201c0c2aa38070f0301069b6d1caa3c00e5afc342ed2779c0b01656137)
(br 213
(br 63
(k 6 10 0x1db98998e3201e0e1ee6e69819092fd0c24580878018ba90f10bf40084984070e87afd86dd484806018b0f10eb22c320062c339a30804dc066e584270109350443701c725)
(br 53
(k 7 13 0x48cafd18aa1ee6af60f7b34e45bd1830a38668c8c0300c5a3cdc4e9c818e9ba8613103c5d4613d8c33b6f463089caf0f0f7370f90df0c0522c054c05048875500c61370b2743f28b19830aa6a020e6748b00b2a391301474bf49d0f94f25)
(k 8 13 0x7e9be48c5d9c9f946184950102da6043b352787b9b809351181a7e0291e0d611ce1a8b0137250bb3b1c9be48c191c9f80f6101a004253f68edca3750c3524a8787b9b87c85787eb485d0f797006170c0745faa335250c23a184743e40965d19ba98011240cfcd2046be3ea08e326ab7a37b0b94f3105464e5865300a0c4660c03d209c72620ce3a780e5d298a60140c39013f2fd0641f8cc7883f197fda33525d5)))
(br 223
(k 8 12 0x4c9453a90530fb4a818ad8091d4872c719a301f55d012ae39aad1d480615195f0015d51033461da918e8e7900aa8be00b7a830091d1838d8018b0c3420137005b51528c795d550c7a3a117cc41ca23214c94012b8b5a3953706e83b1af83dc2f824da6b46f75227585b616d064618fb0bfdd303060b64bbdaaf498eae023661801a92339bf00f0e0f701eedda08804fc8c055ec260acdd482a320a9520236c63082fd1b0d78b7404425876c1187b823195f2e8ba071b812565)
(k 7 10 0x148c251d04752054410525195d0945505464d4065ed8ca6bda0f10060a011c98d18472300316308c8d3d22a415197b096300b01370026f0603b4737010f13e32069bb08d96301c3dd460c7a95fb0ff2300352bab5092565)))))
(br 119
(k 8 11 0x76020e85d673b1a6124a00824dc790761e021b83c4d772670a014dc6d23cdc02a3a3ceccc039d807060f23c1496742123c0c0337027b9037d1134204e3c3f961a09091e060a13d46a03052bc2405a4004274c41014124a01484459080af7862010badff400624972c014fdd535063aa57be85e4310e9747c4c06e1e820dc141c86bc34c6802850c67c8b8f0703f9a54b591e0aba06754fde0c8725f311a54e6f964fd41033f)
(k 8 12 0x140f3087b40139f1a897f909cb567449f89a84781dc88e01925f42bdd8342d842393f476e202670a02404af987c8828b1a238b88f120261c185940504c6c3bb813124a1851c3b8f339d0016d50a3882105128aa6339707cfe0c23f71e070ed2007c081f5e0e02fe2a4047c1d80926872b91e76bde0f691f0e0ec051e671a1d8021ec315c013b3365210ccd2289040e03be833658fb904e7faf45807af027813fd78cb818b0f183095cb8b0f01033f)))
(br 179
(br 71
(k 8 13 0x8703296120a2ba22c072c2c3a388cea84611b98160311432e623c647ef640b00a623a4501019d920c394c6d07e1c9646085b43e4100e6271015bbf0020042c7dfc960c86d3ed388fc2c0d9734014b916654ea582f8c80590867657ec1ce2466615262161d0b6623203a017b9b451703e2fb88027eb61f8bab63ea2ef184a83afa2821d91fedc8a05ef2a0eb70070f333411b17c21054c4154b1d252389)
(k 7 13 0x4e8832fd4484c08191744b8c07f76248c12ebe2e3f9d404847f1fcd15221cd0310513ab8bbd8152307d45ca30f7462e023020a839a36448014bcd695b0822e08e2441176ef00424b9a6a8bbdbeb2b4c3857650021ee212e0201406fd6c030055d941c4ad7c80eadda80200c5845ee6c5c4117a825002422ebd9075f8945))
(br 91
(k 6 10 0x3e790881d6871246183af56c148409c241c0dcbbca4270ed0f0127cfd6730dc0ed9f8d124516f7145d4064170c9d6730735ae83213ac9c05510ed03e4e3f374103)
(br 99
(k 8 12 0x1237410ee0e006320e461c8dd06340701dec085440ec3410514103975c75828a081816cec3e441c321078dd30b65d6209f7803a0e18170c83dd440e1f31a1f9a53842019f019730703de1a5d3ef01cbac238d0903de12330495ef00e467eb0240b547bcfc400c0a9c0876473072eb093ef35412008060b023929cde350494410a40f232e8e44137c30d64e01f39e420e0f898d6060dca437030f6ed01e521dc3e4018c918380937412eb063021f71e4021e00821009f89a8421f29092585)
(k 6 9 0x1280b76ba18879b122d4272da5781e461acfcd74ec2107883c2107883c8c015d3700f3f107d2f3d77fb0903c3e46b5d5385)))))))))
(br 131
(br 106
(br 157
(k 7 10 0x8e23b188fc62385845278bc9c3327a683f2298aef47ea2065081f09bb0a2724b5b0742eada8c3b092e2785d512b1847c2407d60ee6099120e125e7e2a2582a2791843a5b0854134f951f905e060bc4cba9f1617824064f3f21)
(br 122
(k 7 9 0x2f52ca701845a45e8897a4a01e97bd112f07cbd16c7c6d4f274bc45cc242685e0d5cc3ccd222da161145eaa369549a3f226c887f4d1f1b4048f897803f2cbc24db4612dcc0781fb61f2f092311a1)
(br 162
(k 6 10 0x6c6d0ce1e4e1cccc094f19c361e220d812cea2062b9c70e36887c50492c7c79c04b6888331b03b412cea2c207681c960cad83625699cc1db90915)
(k 8 13 0x4c54bc15b90871f961012972f154b38c21dcf8d44bb330bd3f152f0bd151440c510887d8764670478c3e007b3969ee6278c23b720d911cb03023969d152f0907fa3fb13f7c443e438fec322e4389e2e0862c6d185442681a788ec97789f7200622a21f0da069ee6628a24588819785ae85118ec40b978668aba1356c0bc9574265428d6c2f9b18c5f2a2db38989e2f5d231f9033ad9cb081609039100eb39ba5e122a0d2ce2eb3d46232f09033f07))))
(br 110
(k 7 13 0x508031457a9617661ae2a0ec701633c289e230fa09ff88b03017c663006feece7fab32ef02a3e2ea7b9a68489622c2ecc13d7e49a834e3388a0eb3cf85b156d082069e124212c749e0f102c7f7639db40381a784822c9d3c0dac20a78163a9b720adb42b870872db6958da1f15091b46da37390e09031b463654b0b61)
(br 107
(k 7 11 0x1b67f0a2090b0241948ecc12429ea2a012423fa6a7a85f72550125de2ff05fe429ea5edc8581815730244bdc65342ee7141f52278c7127f918b9e32b0a819bd18db46534873c56d0652551a68c632f67da2d97f81d23710b61)
(k 8 15 0x120bc260c3e0229e1209e5de129a1053c1643160cd9f260bd06244d4f05e9e12174d24fd3999869674f024bc2ee4fc2e53d45471856e426a7e90b16278d5cecc8733b0838d353d42ffb91509a9e07dcd3dc1a7c69a5de1347dcf645e0612ba00c24030c2ca3087e48c6191c50b07001d7e8a13722a02dac0cb903a5b8f8a8a38a030b612b0870b02a463ac62cdc45d331c7341189a7fa29722e45427ab981848062e4369b8ac2ce52268161583839aef1916ce9a12067b735a11a426b3b296c73350b61476d))))
(br 127
(br 183
(k 7 12 0x1f7251ed051440c3ef06c3b18323881804010327206fa0451c2f0301951038715e088bb2a9f33034f05690041453464134a4947d5c0353c140287a980064c96040451a7f29ed20d6229e731604a3da1612ab82e8ff924953c2422c1ce21e09ed2ba920d3163e4e9a33cc61c99838545cb5c73b4a4ccc1d44d7126660f8fba8d440f98c3fb33255d4d19033f)
(br 179
(k 8 15 0x21d01a5cc25c423618fb89b461e061e5a4a61307de6ea4308547400d3575446418475342215c149c078483f65009443887d87a68269184d238307ee2dee1ebf60983c47a6d89fe81225279812005943ce0426b886ac55c0c0bc5417848191c2c25a38e85d252c54d36af521471457471cc8e9a610bc542f01c120f5103192fd0c3450554845c30994c0c438290eae322e07fb29a459344b22cfc92b10b1629aae061784ea404d815d033f0d2061357a0a869f68611353de444d232ff0355c153f0b4b1933)
(br 175
(k 8 13 0x46000a7e7919c9fb0c83006013f0f06fc3aeb4832961d57401ae899f8282591d18ae11032962a0fc4c0d7424941f835af6d1a5bd803790ba961f8ba971e20a0f255311645879c8278613cfc54c5c12346329f6348480668d3ec87cf393f09627860fc3c13f7da413c4d3ec4f43f49f832960a2581305111c6494b151142e43c52c7e2606124a0e81d8f10503a9e0ea587a8c154271e20a0f10743cbdc04b4a2a9bb8066900b4b09e727e53057300a0607e060a220e43c3f05018b03f050f880aa206151933)
(k 8 12 0xfaa4279f89e514b1900ca959986dcd602aa20aa78c87e3e9a5fa0c953360fd5c0182a7a88b854b9865441a52c7e329a6607d55c07b587e1f9a5dc3f1727030121a3f50f2121e49dcda404ed21ee602c0d34bf52dc4005a41c2526ecc03b48e601b3cd04f1305b01059bb3170e60cb48299ae829b496f66ee0c30f662ee28a024942593b378c079a5a98ae4b03e1219610121902a787c5402ba2cc016905171f3))))
(br 159
(br 107
(k 8 13 0x47a90bc668d8c4f1d54752195d14752910743901551e463d1828462a00485fc1c01d8c8c2aa38239183b1d19781500975958d80f35308c056a44e6386008bd4bad74349a8042c42d5227072f516f52191d63152465d0a9097b29d19797e869079a984e13cc70c5d6ba2997bb82a39548842f530ba2f21054071467e65e0b52620ed0d6e21435221050a978c9982a3907ddae07214ff)
(k 8 12 0x8a8509530e43e1ba675b048390a7f83905034a9c563870c38a25c8a048580bf86d05007a105a9014e7058123fa0c824d5b5842f79c24049ab680a381311e260e1aae90845849163ea6aaf014f0c2308a3613ed356d1e40905c50350eb1ff9c240401c7dd6c530fb848216b02835053301495753c0fb93ee7ce4c5a42dc7ea462150321607d5c2a312b6107c9e0faca469503e2c1c1f8f2101ba3027051f970ac255c25c1484c41b0ed13d41b0f687d4270d8fee886204cba281f210b7f01b3))
(br 163
(br 119
(br 136
(k 7 12 0xe8b60e1e61101e6a6078310eb0730b169e2048c4bd41894a6c459483879af9f81ef31258131d30c1c140e697b622f2ca57c0703aa65fdb9b01f965e7e4a16cc4149a42f41313f0f28b12c3de3fc7310a55c2c04e6d04c32788be5f60e0bba044245e14d2dba2089cd8f200edcb5f0f30982838a80fbb480eff61236431028983812b344d7c13119b4167)
(k 8 13 0x55098a81051e0223a6088122a268a02812c141c3f29791a51cc48b026bae9c888b3f0f11013909ad220c588222dcc1c9a0593d42472ca433afb8a4262c0422c45044d07050f0a4056e333296bb90d9411588829352434a0a3c15c88be0e3294cbedc6338075f0fd1309450da771051f07160f30605911a4723497d83867414792dacc6c40c6b112153384a6807de44a4c5e411051f))
(br 107
(k 8 12 0xea98a19f5e9182a30dc906ec735b0e68e152f0449aaf918af5f2bf180d4450424bce3b10c69a5d8bc2f572a84878181db944826c3cc3c0acd83a3a9fea25348d7d6dc60aabf3615414c4bce42993602d3c5fc00984c72c4d1b4c7757c3eab65883ecd8a8befe1c87e8395f3f5b00f22aca1e63ac65eb4431c04fc2c02a7e1e60e631d5f0440a8e879c49a91803afcd88f05312f21)
(k 8 12 0x1d7b1f090fac9f6d0023e009084919aaec0fd0147f31355b02402c6ab80b6be0efe42393102b01090021246068a004e4010f85811bf9e4d40105e6a4a3e075d25e0080b01635b0827200ab60e026a4262003ce00948f92e0d079894855c19e1ebe0e00e1e6bf220259616c624c4aec04e98634167c9840b192aec0f350b0955d9c19f16312100a1265c58783849afb181109928e47b4129fbf3c498935412f033f)))
(br 119
(br 183
(br 99
(k 8 14 0x29c32981f78687e70a0622fb0eb0be0cbd48b1122e15a4940f89a064a214957c6997a86a3de3ee5d61201985071797583442e18bace40263ee12099f88383f124a4600ae6811c9284d29098e606d203ee73a6c30bf4df62fb064bd4051088806264b9a1a8194fd0267e23eed2055442f30704e52138184c01b48061ed1fac0bb9363ee7fa04c1c133fecd82ed099758263523772fd09a3e6c81c49284a08170feccc0bbda9b4807cd02903b900a68070072cd414348fcc7d442eb9f8835232fd09255d)
(k 8 12 0xe5b4094a4ba12017545ccfa5e64a130aa617c291f7c304e3ee451dc27228fbbfe852224fae7c7d2705e5fe007127d73e009f49dff494240bc140440e7c72fa5d6699f61437c0d340b8fc49c3b70c0500e1f726988162c0184814470e44cc71426a38111f7045340df49504053644ed33119830e2cc4fa9a0063ea2fd3eb12a3ea22c7d4fce14c5870908a0627c0dffc1494268bdbec0317535d69))
(k 8 12 0x2308c5b69014e57c2257c1cd21180982e7a09c9f809904fce402898cd5f1745cc5a70c4b4e91e393f049353f0aae85d731a62c209c914c70c174d4fcc4b0960e413f39233305fbb21d175ba2769175154c18842a696458bb96006a4310c83a7e9f82fa09f8962e52d8600e998c187880381916027e1e0ba6a479040da431092ba2e81e58073a7e00b9d137307eba5f19011750733a26ee0ff6cbeaba4eba4a63fd66a257cc52c143ba581a465487747d90e8028f97eaea982a010652c2fa081cba061e6a4321f4fd3f0925))
(br 115
(br 71
(k 8 12 0x39bee68fc518e64b9a177b0245d045e58581865ed940743cd2d4f8c1ff35eca68a0645d06f8e243da88611f5cc8764039a96036525d1f5033c65fa115743632c7d54c5c0bd21d95f06545cc1160e0a42039a62002ba070500780af85f34891f503101cd45217f5b01ecb0b1b464152623ee0e0cb88e8191297781927bb6b9871037aef622c0c3c1b27b8ff2c2c5d084c47407340073407407343cc210c9f98955fb1b0700f0f3cd7133022a7b83ed21d9075b8798be058426202d3bcca963a4a01db41517a8cc04251d1b8923)
(k 7 14 0x12e090fec07e84c08da0945650519080dfa5c0f4d8ba2401404c4fec1700a0fd21bd3680b2b98e5f64f521022ae0a0200a02624b3fb1b408828084be6d1ab92dbbc6c004148c28b987f2108c277b228280c6800858fe81f68580a58629f170fd00200abcb9fc083ea01fafd69331076802979ad2b61cc6c66be813beb2bd87d1712cbbc7d73c36987))
(br 173
(k 6 11 0x5449095cb1b910504905a9d904bd4a4414c4028a8c81154952464a13aa54c24747700090d47053fd1b23950d91eb3372cc432be0e0372bc6c33b822215341)
(br 213
(k 7 11 0x32d467e04c7d4638cd1919a8054fed9464cd867e60babe3ea04719355fa361bd8621f85465861a63fa620a8fc64cce4a32e4d2010aa620a8cc187880173084643c419c9963f1a6aa1d310c9a8ba1d0747e5fa0788197331a3e90505402bd4398eca328027e0674c260ab1474bf413ec36a43f19a3350925)
(br 203
(k 6 9 0x154a605311d4d1974d4c43900a1a355338805231f9a44aba325d9943fb980619bb0c4157d43907e0a2bb61948cc31d48cfcc009184ac1e68554fd0c87883f35055d6fb811b)
(br 233
(k 7 10 0x39078260a46128e819357194c0f10033fa90547e32120bffa43f3505255d06402929c9521d2a8a1030a8c9a816e4632f6c608e6af6a6bda08c2412918c878847a90583a82d489d54271d047dbcd35823350908ea12d8758727f3e9051931a3)
(k 8 14 0x750144c9415c240c188595c842e8595c5d55a90c796751748e4a32be154240ab361e4a720766c62423d98e620c4120a8e17d44398ed92ae84ea40500a1e225c14c4288788ba6a3fe060287fc54056f4d20a8e3919a324426070e8be4a9282ab7de9a9ae813c3128fc4132384f1950763230bac2392aba4af601c643a4380c8282c7e522dda009f98d6c5f74a8fc03c1928473fe83b1ed9184705245fd447c753a31b))))))))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x80060001200400000000000000000000000000000, 0x40000000000000000000000000000000028ca100000000000000000000000000000000) :=
  (br 116
(br 131
(br 111
(k 7 11 0xbbe76b9c69c7ab9127429724c3d7527cdd93a0bd24ce9f21201e9c24937834f7213e604f5948c4edc80be4c2eec41879d3d0805d0cf85e7527cdd81ad095e2f9d4f9094eb2ec5391dcb2ca84997be8c193048f4e1177aecc15cc9928581209b925de9217b58f5d43415ef7ce9ec10d1070f0d1a76b013cf129e345fdc9fb83723d2b)
(k 8 13 0x68f467a110a9fbb03fa65a727eed3c3d4d71761e2f9f1e83f2158694e4f98b13e6853c242154ebfae29d7ca417fca62c3d45f0d6be52d209bcd83359a8ab2fb499d49f2156bfaececa14e666765067d1a76b06bdd2114c1b49c9761a307421263eed652d29e17810c59ab3821e74f8843169f20675f350f3a7097d1054e49ac833c29285d3434dd8931f90d62d644282e2d343d427cd534e4bb17aa70f0460eb355daf9089f115de8d3c18b4d0905))
(br 110
(br 99
(br 157
(k 6 9 0xab491484090a48385f4517ebc676b06b6744b9cd84293a242829b5298674f228fbc0aac24cfb6c2407897d87fc07de7e514bc449a3e49e6af5ffb56bd7)
(br 179
(k 7 11 0x5f6a3fa002e7d32e0fdd3be7c2ff81a371a8ef0010d1b8fb8022f1b3f7930bfe5de1487a1e2149ffb993f73020d67f32f0d4082f0d1ed0bfee9e51b4b65c12978d1bd00824e8e75afff297a6f261681e6e0b53c53f20759b92902bff3f0a034bec02068f6a5c6d9f09)
(k 8 13 0x1e6cabf5c17abc7d512920bffa26d87d588a6da4cd85ffab03d15acd12683c24f284796bfe374bec9a0224bf88d803dbb111f55544a49ba0faf2ef4ed37429252acafd7d31b295550041c35ca8d69e7ae8a2bcd7ba35eb8d86bb641d1465eb8d81b558a6bc3cbbc6719c3cc6755878d6331ac045e01d37c2fe28a3583cfe25781ed60257978d8fee685f17dae4ad606b5f338f78799366b178686b7f33701e35e5de0dd9cd63fa1e0fff5cd7a105ed636dacbcc078d7d590807edcd88a48920147f40503cf63be6c00eb85e4d80c778022f1fd6b451ff)))
(br 111
(k 7 13 0x5792616e16709707214f9024293de5017dca48f4bcc07b394b283dbd0f43d61e85d085daf42dc2ce4f92bc7bca9d6085ac35dc8f4bcc05d7972d652cb2a035949e92858d6091276a5780fb96b293de50d29c04a9d253e4440a7d193331353ee4da3d2b)
(k 8 13 0xbbc149302b688a4b8d8fe34203acbec37940113b4e114a4221ce2c111f901bb3d14e29e7d2777160ac9f3772eda1fc4415ff17fc7de06e7acfe25ff1fd2d14e023e70a27c27cd88f69682ffb5a0a9ca78167e9001456b001af2ef3d0fe23fa9213e3ea08a297789f3ce19dfc4023faab761eadd622eec15a2c850db922c08ee9ba5a0047b79434f442aff824c2f28689fb6b0f43eb27c92acf3f75f03434e13e60427cafc82f0b531b2aa2fe1bb00d1ed1279aca27eaf887f6ac57977893ce1fd0accf3f66d2d20d387a9760af9c1e63de02549e70f581154162b728680229c0453e8bf687981ef2be345094f)))
(br 152
(br 178
(k 8 11 0x8a24cfdcabe7280bd73f5ff0de6fa9e7fe0797c2f9ff281ff07ab5d7fc1ece35c95253f06e7bca1e24a92a9acb0f7953b76c03cf54e0c6bffcb266e1e87a13dbcf843d374507b4e1a39e2fee07fe54b5d76f31ec9aff84f8fe9b73f3c217d7b47203ac7fc0eb399f905a1a1ea2a7687981fd5fc99b879fdc83d299997c2feb94ccbe3ea7d88b94f737ba7c4199fae43f7d730199fb9eb9ea281975f31a2fb733f0732742b90fc4a678bfa4b4eb93d0f11)
(k 7 12 0x17f624d905df1679cb630be1f8782c8ac609eda37352fe88a7f12ea5c83c4b923baa680f5b47ac3f334517c6c5c9e80b3d1b0f2b0fe2ea453645fd9506d4f3f8d88790dcf53c3f7f14575890bfe1e2d905ae55f751b5501fc59c7dd569ee3743dd561e36225432f34fd7f7405a7b9cba23f88f43ff0bdd0f16c8d9b6058789083d0f10633f0b1b6977ed3ddd0faf))
(br 159
(k 7 14 0x8bbbe5105a402caa1bcab23582caa0bdfc482d3427282ad39aa7803d7f4becaad2e514f2edd60d61e74e9e7a348a745278a153c240435f942193004d34eaf09bca394cd3b5ac34673589e57f2ebcf885513cbc4465f66e8fe7ae0269a68862df47f1082bfad203d794dd6691eb082d242179bacfe22ab4a6828e53d03fe843941cf4a1af4eb0255e72a75267a1a275803723d2b37)
(br 173
(br 111
(k 7 12 0x15cbb6808cb9ea84973f83034da419642f6b0662691c98d9fc283f830ad3e1342c3406e74b4168d919fe0c087ee198da7c1f75a856f6037265fd33854f87c8368bdc6cd43764cbfa3666158fe7c2fe8360f47dd253b4248fb8451f72f98dc9e089f25e7ee46274da9e24d09d1fcb9e8b596dd85e0b0453e420e08bd494f14cbcfc08a7c89257ce06ee44f94cd4be742b6d09)
(br 99
(br 191
(k 7 11 0x20cb29fb3507ab5c1b4d46e97c9a0817f49a96aace43f8c980ad0745ec9e5f04c3d6a11cd421aace881f7b5d77f1e981274d16ba489d3525fa5546b2384cbc243549a744087f4bfa35e91d408868fe97f6740cc7deacfe326df64fa847f2beb2ffa43f70dc9a763fc9f6dbb)
(k 7 12 0x825e1b70b162ae0c353c4b8ea6b06179e434b4033b53f30d0126a817b13acbd3f93ffd705a5fd4f3016c0a757ec7f26b2ab208cab2d01b069f0205a67a2d76ba105e9ee17b588a487ee0fe31601932f5b6141281127827f11b4d4dd2fe9989336918fadd8409fece8fe2da5a3a81325db0465a11c2afe8119ddd2f1b))
(k 6 9 0x508a9d6056d0169aafbe85d9fc674143d425e14726a0d89f27eb4ed13e57e52776dadd6036044f93e8491622d09769f22b6d4f)))
(br 187
(br 89
(k 8 14 0x6d5d85fd167af0ea677d08a56114bedb74edadd6126656eb2ec3d4f44e9c828dd60d6220d391ed001af830be720d4917c55011b14e72bfecafbca3583dc0097b5dc53e6825ec1c039980f7cbd70d9fc80ff771ad36dfa0f501fe231addf2f5fa407a7c85ff689547b49f3d207836bfe3face1069f3023693e61424a7bdb65527cc19169c1ca7ca9d944f91169c7f40d17fe7bc425503d3e44f945e92d1e417fc7fcccc62ff8fe82c0cf4c1e72008d8c6bff27961061a1e008d8a77d31affe88837d1f524bfe4183dc9d0ce4c346d5419bb85ff1f506c7dc8cd16b8d7010702ed73d03d4066ccb1b7b45e53f)
(br 68
(k 8 13 0xff869e8134164dbac9ed20391ed7de503ac029e120cf26dd613e6ec332ffd3a7b68e91f507b95e6fd4f929dd2329bba21ca7c9681eed1e50a7e929d972c81539ea297d94e9f12485ad604f5c227bb62bcb41096e887a8a2294e5ee1275c37ba07ff941ff45cbdb2bd3e6fc60a7c89f3163f8ce8d1c127c4cccb5ffa71fd13e42ffb58bff5e0923fb96363ea0bfed1e91ed0bfe213f897b8d61ff17fe047d47f410d7a7cb3868809fc46c6bd7afff286be5b58260fbebcd8cbd71f4cc1d164c1ae7a8a65a4cd84535cf72c5649070926fd2f9dccccbd76b4f3f)
(k 8 12 0x7f105f941cf2849a46eb6d021af115ac7fc3d751fc4d21fc434d2163fa18c7bd22d0d63fe75e51ed16465bda7c5a41b01a751b1f506c03bc82372fe634afda2dd86b1ff05f6fe2ebcb267e0d63d36d38697b29a7c92ace9e539060f501e520c799d02fb0d2f9c18a78329e747b413e9e0c53f2ce94e81bbbf3d06b668fa8019b4527c88aeb7624a6cd64f935cc19b115ac6935a06bf2d3c0dabe045ff6b67933fa1)))
(br 96
(br 201
(k 7 12 0x45b383afe8829f2d2428041ea9c043d410b06032e21674346b2bc6597d82dae7c44f905df06166997da489f20b3da75fde501a9f49b489f20f50bb2d0d46b1ede53da7011ad4e53b39769f2da9e688f4aa1eb0f4af55830bbc7a550ce3192c2c9859724b801e99f831770b2617f615b44f84f94ed49ddaf885fd6d85234eb24d8655177367a31822b39dcbfe6d243d6b1137)
(br 99
(k 8 12 0x1ac22aa98cd607d7ca95e57f29fc41b579180b1560d3bc55e90e5b4b59c06ba28af223807f88d1745e64c1311c3cbc3aa3aa80f1eb1763f283113d9b0ea632297f48c3a98e0468c2afe968af4f715f026b0f1ff022d11ff3185dc9a7ccc360793c49a31e89a92826a76b49cac79602e157f43fd2405f16794d1e4d67fe1e2579ac6b7ef0f5de89e03fdae4ee47508a5e0e45f7067a5e2117a4da0bcbc60cbb70b4d2e0beed0afef276b362c88e9a7555d7)
(k 6 9 0xd9b1aebfa0b2f0249b0ff20a7cb481a6949b9c6b27c88b096701114049ab38ce9f2da9e3079c0209df069d9707f407fdad15a25f60b0d5fde5)))
(k 8 13 0x2082d350b53e213e6143fabb004d62df427cdd81b850b4d34e6adadd65381a0f507b43e407af494e1ed03d7a4bec06b7583d64d1403c583d53e4044e8b81aef6164c3d9d0f510a1a5ec9a2cc19d39050040080f5930062d4e34499274e72be20062dbacd403d38833eb3914f3e200a9e2dbac7b449003169f2a700d5f107a9997fe4e15f7944d2ff9a402359261afa3943403407964c08f2ce9e801bb348bd11a76d37))))))))
(br 131
(br 103
(br 97
(k 8 13 0x5e86a9e1a9e87a4f39d7a4f06a1d60a869e8fb80a3079c7a2a39c3cc0a8759eb049effe73af41bc3c3ac1a7a4f5f903786d7a433a78e74f0340bdf0fc9e9f589e1b99dffc33cf88c6567d6bda1597a0a025e75eb7ce18fac553b40d0fe41fd27f39fa819f9d3c1dbe7843dc4f3e83417e0df45e9fc84fe71ec18389e739a80de78313cfe5ffd3b41eb58e71e86cd89e099e83916fd62f41d6c94eb45860cdabf9c7a1affe1e6069f7869c738fc83415579ceaa15c8c131f906cfbafc9ce739cfbb4e1e828aa3d2b8aa768573f90580e7d304aeaf0de7e12f)
(br 157
(k 8 12 0xdc984f05ee97827c9a2816752f09f2602f74bdbfd7ac6f93bc0b9309f263ee0a97af5837868fb8f65e278363ea2f936f92f709e1eb18238130cbf602dbadec6323935f1f7017ba11ba979a87d81178c11364c989e68c1814c9c189f023eead75063e7d15b9586885c187a1ec1a047dcbd2b85e16c22a1a64c165737cf416d424d257c360a72cd1e10ac7deac2af048c498a9d57e6cc92f016fa04eadbacddc96b092be2f57f8c07daf87897a1e878c19ac570507a7)
(br 67
(k 8 13 0x3ee07bf18931b1f50630b5eb02f5f13253eb24ce22f24f0c0b1bf6bcf3da3de03ee255f2f72278c348d8fab7581a6e056bc02d7da99caf3387d5be4338a55e1ee09ecace3ea9de02bce1a97e90ea0f7671166ebafc1348ce9f2602aaf5e25517be0de72f0f900bc11f527b4ff6bd624f0c15a79861f75f712f73049e25d7c7dcaf7167ab0694bc9a395c57151a48b4f01eb7aae5612ee234c9b58d2c62d77c37932f0b0ff033d7816c7263ee055bc16e2058340b832f0ae0b1241abe06ccc7d53bc25198df06ab82c3dc42b82f7cbef4e739d5449898592e0b47c123)
(br 187
(k 8 13 0x7ab758afe71e95e9fa1a2782a9da695f124c23df38434fdc06bd81f5df0f435bac3847d77c3d0d3f700b1f59ed5f11268a066561af6035edc5fed7ac0340daff233d81bd20d2df27ef263ea0681e9fb8689f26df23ee0fdc4f07f9cef8571e8a86805a780aaf8bf58fdcf77c1e9fb86af58279cef8352f5fee25ee74a4cfa2f8fb85faf716703da7eb286815a7ba9540b0fb6eb02c7a49a781f7efb75816cad27ee278cb82330e6e76eb3e841afb795cc34f7ff4ed1f42fa7ba89e3ee1e6408face07f93bd0239d3fa5baccad2be2058afe73301bce0b01bce1e3369067afe7c1056e20d4f1fda7)
(k 6 9 0x5711726167381964c4df42f0404c5624161bab9e81ba729d5e0b0cee257d3ab87809aaf395c06b16cb26165e19c50b3d7f39428e0bc11fd23)))))
(br 111
(br 162
(k 6 8 0xc70b7a1615e141ec10530a414fb9092c939c1d3c241339ae4b2290591eb57c18dd606bff813598f9db73d)
(br 117
(k 6 9 0xdb63608296b3d224134f97dd80f60ce8259d2f59784858b76083de2316e473a5e129f202e041205dd817bb9705)
(br 81
(k 6 10 0x5289e1214bc2305f64ed463179184fdb1e87d8aa29c3cc0997f0a4ed4608bc3acaa4604cbc7a1f64a161480bc3edfddac4f04e3858120b3d75)
(br 198
(k 7 12 0xbd850b2f6e414ed93e9d6eb3d29c0948c5391c7dafb9ac210702d8e168453879b8526148f5d4e1013c20530b4209a70f90bc2cd0d391b395e2cae4472cd088a213d074f906eb9d2fb2687a852112776a717a9f5785a12c82a7585202c2283a7cc082f4f9bb3d65)
(k 8 14 0x358bc3d7505e414f911c7a16925385e17c287c86307a17ba4f99f0ff71026098759570409f0827265e468bff4e06e9c1783cd87a0f33445ebf21bae9d77269271b50c73ec104cbc093d25052ec7a1e878aa5eea0f41c249e9a21edbcda280f5b36dc0b13c1890b70916e5f909bb492f4f905ff934fc28afc12bcaf3fd5ff214be9cd15393e4d1c10d4bc259c2e70433a7c9ec083d02e7d3e6ec0b017ae29038132f257d304572fb9a76523)))))
(br 106
(k 7 12 0xd54e0f9c293a4e87afd69dae1bb2edb610744d4632a8b226165b9eb487d2c9a9c89dbb08eafbb9709d2efbb13e4fbd9f587b3a5e1e82c7cda63c2f538d409854f40573eb252f9d02cd58c3ac0b134a5a1472b8a14727d5c1c4e8595d8e1417da20faf21155376c477d09)
(br 102
(k 8 14 0x214d44f9bb8b1726a27cb284fa2b2d3809f2dde27caf891af9a996149f127c45ffd36f105483e12ae4cbfeee5c14d38553acf88cabe16d21662c165953e4f41ae2cd4046be3568a2f8ea46cecb2e7217eac824fdd814d2c0a4c19e8453069de0d2be7c44f98b694f04f91efbb02a7ea0f79c55834f9539a89f29e07ae73553ba8154d4bf9c449aaecf4543405df066ace04a6a6ba7b387b9c34e19ebd3e67c46b9782f85039690f7179ab3a9c0f6dcbcb7af4f98b09)
(k 7 11 0x1e8a8ca16e8e925e9f20c64a9ab70329e869643cbb49131485867a11e87b1e2153f760a85f0a15e65152fbb8f01ee4f9ab13e5049fbb00d1fdab20d3a787a8af1fd15e2a1d65d9d2bb0f0ce3fa3eb13e675765f3e01d3e44da494e69f083f385f4f91580fa61429f29da3eb49af4f13e4157ed02bd24f0eb3d0957)))))
(br 110
(br 136
(br 99
(br 152
(k 5 6 0x2feb5e8868ce04bae1e2d792459348bb703dcb0faf03bc67b76b63)
(k 8 12 0x40db82d0d6b1f501a1de45ab63085c7010d65a115ff0dc0efab1b433c0aff8fab1e882f632ff8413d26daebfe5e64d9ac6b5ff0820e6b3d7f30dd230ff83ff72c66e87fdac2487b4463239b11ed6077b1eb8fae48634901de1ec089212ab63b7031c99f98bc1403af1cfb5266c0f75584507bdf8fe83382bf98bcd0422e3a5c5d9799eafe98e0072ead8c1f4c2f0386ec617ff5c5ff0b46f440f3072f301c1a6c8b4ce63834bfe9fb7560927fe3d61683bc3c4008acd9b62489b5fd7b0d2ffeb86763b701b4f11b69db96671fd31db6bfa63d11f5af))
(br 103
(k 7 11 0xff8b4fe2663f88fe82273868084f850f724c9214cc370eb250b1ce1ea739cd031607a8dc2c11a70120e24f2c7f16f8508f0b381fce387e5b41f93d0518e1a0bff9db4160fb47e4113707f29e61a7abfa001630db726c6307d11ae7b92102be1b6d53ac5b838fcd88c9d11b068cdaddfb404b73d0daf15)
(k 8 14 0x1141a120343d40da15fd0e10709bb2042d048027a1a0d7a21a4de4829cfac2f53277b84343d7742c64b68afc90887a8090f50b15e57e184f082240c28bfe3fa046c4bfe034ece0122fd3b7049204f44407a879cae98381ea01c3d6c6bd3e42ecfe21a7a046141a2143fb034f4201b4efe229c343d112d2087aafea78af0b0a79ed1fd02c0b850eb0914e9ed1fd214ce8402a551e11a12f022129e2bcbb054eb0050153ae86165405116d014050fe5bd5fb401cb6045fd17f5fb6ecbcc5fd02e7c112d333d37)))
(br 111
(br 161
(k 8 11 0x1b0b69c1b1253b4bbc6b4105b0ac6142234e37585eb711bb0363ee68b1c289b960a092a70a03422374e06cda53851ac2f349a7cb02f8fbb0341b11a701b7a1ae1a5b4a0469e84bd0693bcfe16d57f4975d93e36b289f0b9528444933f850fc68979c2b241feac64ca6234ece248c7ae2482f2f3d7651430a6325dbae5437b1c7829c91a2c97f31aca58cfcb703dc63b7b103dcc602e8ca81791a6a4831ca87b8bcd324b842f8f07f4e1157c4618d1b93b5d70de5)
(br 196
(br 99
(k 5 7 0x1765f640cf8f417ded86bbf630bbc2dbd97284f5fcc6b1ac5de639f067636b3d29)
(br 60
(k 6 9 0x3947fc1ef297ddb8359ef2948525fd0283db77387a53cb6a07b6efe639ef47a0db116e7a52464f85bf2949ec783d04a7c97f43d0511)
(k 8 12 0x16e142bfa07d30c76e3fe26f4cc7a2fe668a4c63c32beb4728ff9ed8856a118d34d33188afd8c64fa4cfcc5cb5e18b7e53d2901fb632debec403e9926c6fe60b69c6b094f0b7d32dd8dfcce74bd8812533e0c6227b1435e3f7626990ae5637f30ac7cc1484a7814b598d3dc13e4bed8c637f31725cfe65794dbcfcf68fe84eafe834b40a434b435cb8a42bb19fa73443dc90f54bb60a6944d149696e296b0de5037a2d3193424a85b18d1b1af1b4a614e70be3c17f38f41b977f302bafbd1e8f987a6badebec46b29bb33)))
(br 186
(k 8 13 0x56d044bc08bf79ac4f96e97c7835bffa7694c854a9261a11df2e57e42fecea9c3bc0167c3fcaa2840511bb333d08c5bafb81de42a75ca80ef5fd03bc14440ef429599b68a1951587a229f6202805110eb0c66ba0bb9f9b46b0fc253c08edc221d66b8d76e7e5e1ac0e284174e148f0b46c2f5758b87deecce242eef694bb47a97a0a0897fd09762857f6b53f44f17b4c156ec3c40b612e5347af9c168778276d3cf905b65c1ca1a5da84fed4324bed437647ae0fc3c45fdbb02888d602c482759bce75ca0ba655b73d2f3)
(k 8 12 0xc608e14d1b1af2dc31ebadc3fc29dd8b4b7e5333d05fd953ffa768bfabf242c9b69ae951f834dd5d8c6fe77e35d8e4cbc01edf4c4f90128e5b82a7580f2a0a6dcac156f41572a1116d01c0900f02bf3fd306eb7307ee67e6d6529e0396fa65b86b1ff11f4f5d8cbc00efcbd307110a11ff6b290bec0bd437947ee6a1d700517db7580a223fe5094812508dd6114f3044bd49d7298e3f9bf54ed05d3b73d45))))
(br 106
(br 161
(k 6 11 0x42976bfbca2ee2cbb0f56eb0aa220bd545bca96f365bb7580b6d5166c445b8fa837560b744bcd247f53b4e50a70d2dd141067b7d3006c2c9f280ffb7e9d1633f)
(br 181
(k 6 11 0x1bac18d4e5f7a7f10f6ecfc13b2f7a3d5fd0f4240854ed3320cb98ef4b73d3fe5045c9d7a5c8b24f1d8cdd6116d2bc4dab049b763056bc8597d1bd0229bb73d0ef)
(br 191
(k 7 11 0x23d241c3847e41f443683888178fe904fcb55e87797bcb6e0161d66d0ef00f5bf3964ef4da72cf9fb1853bf987d4be7e29cbe333f03ff7ff0d07ff8e221df7a077b6cb807783888dd6069bacfe49d728bc0f3d6394349f6eb1ebb70441760eb1f9110ef12e1a113f0227edd76e3fe00f2e2a11553d)
(k 8 12 0x1ca05a5c3bce50443bcf407aa7797dfc4bd1faa241107fedc552f32ec1df122a8aa3ea5d83be24fecf4942a81df1203dc3fcfe25e67a02ef3f1f50f0fc077b181df5e1f7a01c5407787581eadd76e077889e80e3d056bdfc5ecaf10a1debe12f6fca088779e829cfc56bdfc43ce0408a2c1e8887ab75b9425e2db49717e977eb0f30232ebf37a1bac54227a1df6225f940ef0fd4c37eafd2e7f277a2778e5a10ad7bf881de0bbf96842f5277a5c540ef113d0d))))
(br 161
(k 8 12 0x25c5db75a9c2ada3759af9264840a2b75849d1c91fd4ed05fbc9d75b835afde482a93a28206b85408faaaf440bd6043d6e3383daca58cfc23f945ea2dfc42ef0b3f4902fd3b384da75fd4f04f5debb5863d74d214c65fd0f3fc905adb92515927e234206b7f10934e5abfa9e168aa4a07e58af2d1560faf35e58fe98c2f16ba25a820a65a2f855d9d302bfa7e498b1494f08a9307bb7c7857c2d0afe83635e885ae8a2cd9569215524bbc0f3a4d11f78103ea3fa1ac936b2636c618ed43ee6b413fe50d)
(k 5 9 0x2f850f6743413ca0fe30a3f8b38af5fd53824bc7f41eafcbbc291fdbb15e3d0de53f)))))
(br 122
(br 121
(br 103
(k 6 11 0x39e2c024fd45a7a1781e2cd450a0c12de9725c7387c5893e737d0f08097d1ce124d8b3567007b70d4462cac295bc43c55934fe4378e39ffa4849a78f4096d6fa13f073839705)
(k 8 12 0x17a7c8ab4f96d07ccce50a7cbeb481f3672853e44f96914e0e8904f9ab8bc7148de0499e9c7384a7cd0b6a78d7db0de4d04c484fa1291bc3d6531c3f9a724c77bf6f4fab6d0ce7f24bc48a72fb297d17fc7a29c3fa50f496cb8d414fc3d05a0b2e64a5407af444b360711a10f9875158d9484b88828229f22f4247a560137b3a60925b62df4d160cfe2425e0cfc3f73d08595ba7c8fcf41ea74118397058f37))
(br 111
(br 186
(k 8 12 0x15e850bfa4b82b687780fb6d411d4bc154fe4f40ef1047daa73650d78ea5f1e02b336925db41c0cd2a9d6650b2f07a9373cd9ce08a4a7f22d3d0701f21634dd493254527c97c797984d0778580fc90bff266d85a12dcf45ddb8dba2688c76e9d72a1665c3d0ef2b14f2e0ef06d2d97051040ef671597f42ae3829e80a0ff0ea6aa700e5a0a8a03be14a72283bcb57f6844427415a404654fe45a7b1f6217f40a2249b68089eb983fd336c282d3d0ef330534f1091047dd3c11077d33f3b72f89)
(br 196
(k 7 14 0x24db6843bc112f01e9287b8380f494fcd166c07dd14949f25f1e318bc0b24a7b362dcf58c02494ea1fb4502663253a8593e4be3c0b0da0466cce1b933f3618bc113da10ef7f318c4e83bc2c0ef192bfadb429d603bcb64c5b95ec205a75b1afa80447acb46c5093a169d6c7865d9760ef2d3db107193037267e664e1d0859b73d29)
(br 161
(k 5 8 0xd98c31d8a3c4d84c63b7b105b511f379605b2e16d0889842d2967)
(br 181
(k 7 10 0x5e931bac1417e4afe85ece016b26ebb70166ebb74eb950556d179a99c2c5b4d4169d5b65c7a0a01fe66d21653dc93b73d07bae50a266c24e86145b62dabfa22285a47a179822f9d0b64e24527e5b81105132b)
(k 8 12 0x2f36d0761182271217f82c36db82871c101a8288d0b69f9a758b78900b7a0e2de240882cd8d26d2783b7b808d0898a4054481369d083db86d9b0ef3f3931b45b96e7e7362dccc1f4c52418d2dac6e61620e971eb1820a53866ea6f560d0898a5543ac498c13dc975e6c03c72f5c58aec1de6604ec43fc440143bc83623d60e0ad640fe47efa615a3e75640ff8896414fcc38c49b5279a015af262cce86ebb1071b58c3c6dcf408ba827ccf88b097638929d6249d16506e75dcf8a1bb938f2f)))))
(br 106
(k 8 13 0x55a3d3e5a41e87a835116d1a6ad12dd60bd6435850bc2f5fb0bc7d63c8134d5903127e13450b69a7464c2df1cf46d978925cd27f11626ada3d5504ec19ffdb871834d0f6842c3bc539121f30f502ace8f99ab4b758851ed2eeacbb893f1346da116f066d075b18a70b2ddbc47e9f17d02fbefcea9c2dbac07d554d52e2a9e888778d84f87f5d235633f888fb71f36929c1ac086b761ea2d6dd561f3696eb046224b9d27b1e16f267a16cbd59d2bb893f28455b75db86d349a849b6b9cb855733d110ef4505bc9888ab0a65c782d67ab3f0d2daab6eb5ff)
(k 7 13 0x49b39a41e50a526a17b266d855fd3f0d3965db2cf40fe85a5dc29a4d17f1933507d93353d75069351fd06abf21f48d0b7726ce37e87f434e48d22253bec9afe881135784089abdfc47ec4e89d7cf02d21e604f42c3bc0529edace0a76d670224da75fd4f03194c2b690abfa7f4223c9bcb3f1429e3f1567edace023429e428a42f8f3f5fd695ff))))
(br 98
(br 152
(br 136
(k 5 10 0x5ea131920f15fd6dd79b6d607883cd605d7f42feb5bc814dbdd9e6d616fa4a31ee86b7967b7)
(k 8 13 0x209a9a4fc2caaf2afe81e55254443bc0139a1f775892dd8c411ca22660fdcc1fa0856e62250db97a82b73395dce5a10ff6b1645ba7996e5fe35addccb7a10ff02799691dd8a1c7e5331b012c63582b0fc95ac45cc1cdac443bc0ad92636b73b9022662ca4cfcaf35875db879b81bad076e1e2abaf449cad60243fcd03beae242ff50b6c2b39dc942e515dbb5a28375dbd7836dce4b58780d4bedccfc356d0097d3caa8f3261de24f24dc6ce403c515ae01e5ea8b6ec617f8f34203d9c9da72878ed83f73b90f3420fb76b5ff))
(br 164
(br 161
(k 5 7 0x3e844b76599d37621f75ce54900234d9eddf6beac0fe5166ce52f8f)
(br 121
(k 8 13 0x7e370e79b1f51620e1ee1de1a63e62dc3ce85f4349b46f624b8dc7cc39d7e7943bc3c60c756ba3e469a76912936e34edc07cb1ae4f11705f72edd69e6021fb680e728b60cda6eb217f802b723cbef4c0543bc7d512921202ce9b2cbf293cd234f5c16ebac854fc6513e4fa794f6d05c5b879be9a60e0203df9425c7d524543beac0fe4d4e24cfc1de1b4203bc342af940f70ef0d4901a1de0e1f8354edd62a1b835753f5905)
(br 111
(k 7 12 0xf58396e758934e6c126ef2a3bcdc7a24bd3b43ac486624c047ae6c0bc7a24bd3cc4ac4e08e5d701e3ae5a0ea5b620a65bc985eecfdc131246360b4bcc05eeccc5b82cfa3c0ef2db101fd0ddb982d330ef8949)
(k 7 13 0x1abfbca32422025fd3f2acfda3e99c4c49110ef01c9503ed3b497254974ed070da125db65bb7592a1303c5bd41c54095a16f5070fb0f5807d301c3c6dd640be553cc9b0f1073a1952553b41c446eb1bad6422360e5170778261a590701de25cbbc341cb23d7420fc3da72c798ba9c25d7e4344f109a5c1c3bc54398d8e736395cc8f37e8be3ee1de0e222ec1df1234cab0f92fb31d644f9a107b74905))))
(br 188
(br 136
(k 7 13 0x6713c04684dece1df620a8f98fe31203bd7f4894f92f30895fd4f142bfa448a877850afea784f5fd24c543bcbcc4f07e4153ed50877b7abf68d2ab0dc7cc690f502fb7b8fb556161deca1576e110795330bfad22fea7823893713c8b0b15616ca1e5fc5572a1de1f624c1435bf88b4059778167f2168fcbf9877867070d20f5e6bab3f)
(br 106
(br 120
(k 6 8 0xab450916e5083a287a88959112923da448681e13b566dc63c783a29f98e2047e41edc70f516f127edd65ea24075e384ebc71f9930ef)
(br 144
(k 7 11 0x19a2e38778fc803be2685246397d81de6397dd0820ca98e46077d8ce8694131c3be4c7e5141c077c993e5121a61d6fe60d32607acebf982f8e3f21263f3a63f9a76976e906894bd4d7428b6e1bac893f1ed2243403c71d3e44b7a9cb1e76e47979ca82a74559)
(k 8 13 0x3705f4ed450731d8c3ac448f698e8a29c3ac2dbac4e875817c5ea03b7ae9b064d15121a07793e512276049d077dd8d26d0deba7278e8add63f2275b6ca7c12245d60d0dc2c07da7597cdd37a8adfccab2ff97899c1f355b75a2db9124914e9d608f45074eb609f797b86eb890fd011dba76b051493363d6b203bcb745070173a2f43f27f261a4484f9449f8f68449fc9868a7c114e9d69b608f5853bb2f926728f69ca7ee5e267b74559a1)))
(k 8 13 0x1cabfa0c90f14eb5b8464c3ec0858f217e4364c172a49b387784f5fd34a5c6d14e9ebfb42729a5426dab47aff80a97f808ab29db6fa60b3cb2e1f65f634d0be86ba7d58de8955e38933fa16d00364cde1f0237848a837c08a9267f421de726091e926d87d85ff0b0240945d31fcc3edc47a48c1a51241c7f30f0fbe71378e0bef94823e606f0624490bfc1e499d13e1613ac2c36963d640de8ab207f3c79376234d141583a4c4889762ece5114787d9769d3f2f10fd9c5995a137)))
(br 170
(br 196
(k 8 13 0x39e513c161de1cb24930593c36840b0843bc009bc781cf299839e50fb073ca378f01456cb0ef4eb0b72fb73a7c82e03b58dd0d3776cb4cc375db80ef05150eb19336038e13e47ad9213ed4e5cb0da1b11b64f39056121ce9d61bca00c79b8f99b6051080a8ff89f3ce72211ca9f2658ff82c153ac07fd3c73c05e5158429f38e13e5c4710da1ab09f2420778a81de0dd7021df566dc79f823f94dcbec0fc141de722a1d6015fb)
(br 184
(k 8 12 0x7cef4bec016f524423fe108580fc8280d1f9211eb2247fc02c180b7a028fc97d89203ac3c41f60a22434842d3ac7d1277403a7d3e74c0fc82884210174cfb47ac1ba781549891ff1241a1a5260a1d6107a6725ff7d01d60a7303ac42035d68fb2fb0421e229cbe49dd869bad24050eb0bc715692070bfe1e24906c89494f10d6bfa0582da8695619ec5569de7287ce7c4e50d7da11cb5601ec5572617fdf4b1cf0dd60a10877807582d89b87c858490507e1ff39dd892ac02b75d88ab7d1bac146e92214f93f9)
(k 7 11 0x1f72add004aba1d31ba721120a0d1eba10e5dbab17ec14552419f4c27cdf8343c53ac152fc80fce5d8c9855a76ca956921e67397e405930dbd02eabd3225276c841c891125f69ee1af945583e9924e4c1375b2492bfe09e2bfa1adb02a0e17726bfa1adbbd21d7)))
(k 8 12 0x4490a4813c6271c0587fb590ee8dd0fb00f70fb6b228b23edd33919c6719cfb74c35e387ede703e63ee6b3ed7f3dd210700f583bf983c4840708407d516043c412c61cc497a808b757ed1f21ff732f68402c7fc2485ac0862412108fb9778108dd933717adab58ffa4eb841d083588c1809b80093cc565f627cd09b86e0490877bf982ec8cfe84210ef1f502c319bc983518c2cde7c27c9261de158c6238e6fca1acde3ec40253c1de72210171e2b371f30f)))))
(br 113
(br 136
(k 8 15 0x53c8dea02ed80b973607f0a1fe2d07e92077bebf8a3dac1fe387f7a13e5a414379263ea1a64cde4f9b11be261424ed4bdcb0ef0da10041de1a5840fb0f01afda275bfbe880ef6107a1e708f6905db00dbd370dcc28f6906e41a7c2d084f41c28d31e7e1f9a42f3489d63f49853887785d782fa104935a7ed0a788fa128422da6e02fbb0b8f3f03c8acbde8926ba10046fbd002ded3ce2788f6b690b0efc90d67e4e837699307785831dbb58419f9a7582fa7899c0f3ff1eb0788e267b793afa1003bcf3af961e2b76b7d29)
(br 111
(k 8 14 0x1793f40f5f5b70468f49016dcffc27ed2ac8db49e70d69fa3064f2e84348281e15a25242c4907cc893f9b73ff112925ff030a4cac29f42e840f23d243ec7ae880f07e89d7774a1f61a63e879ebcd31f4bfc16e7f3a66647978285e89c105391d89a4da662248cbc0b6c437046c117385a2be162473c7b482d2148d3ac22da664f0d306d88d8e78589c1491851ebfeaa10ac269590d24d0b0ef017c1c7ac9f85e3f22445f408b580792a497781e6b2ff0d31f8f439224c3fc594a84456da10a169d62142e4c49d0a953c3253ae846f596d0f0c94eb6b5ff29)
(k 8 13 0xc13485e4982daf0b648fa85a530a7e1b424e884c06c9c2e4a7e889af10b0627b8fb93554fe4af2a95edfa2bcb4c18593e70fc267d0a5021fde760e142c3bc538be0d7a01e5029e5a51f82f19ca4fda464b38453506bc9e96729cb5bc1aa7785ed22a82e14c90fa8d653d27e178cf5e0cf5f0a2db1192d6529e749bd4e1494eaa1bcb42bfe68912e52ff89f2936edb03e6d24bf2813a10bda226be8d8af09d0a487783087aa5f941169db551a4bfe32cbecdbbd0779b6d2262f40d0fcb4db8276fe0d7a1b0ef01df0a0d69a1af0b05)))
(br 111
(k 6 9 0x2e4af2bd3bc0e11a10125f5e702c7eaa509b4249fe9e484207dca612935f122bd3ac39dd42434af2b1f300f2d6703ee8b1208856da0594ae74e0443f7d2d936b29)
(k 8 15 0xdaab32464b3b68116772bed080fdcd9c5bb3beb594834cbedf75c013161253c6843bf944ad5a7c81236e56ad9f9c7d102df425082c74eae2c11a16d02488c59fb943bc658997fc04a7c8738b3fd37d3f909f224c291622da0262c8b339a849a1e50ef03bc13e6bf4c25f79d5427e8fe68403f353f98b8913f44f93f9a16d08b3f890f9be84db937835092698e089a9ca26d67f21df921ac1f721af968417cfc56d61fc4b683593bd4d267efa52720ff2450a7c89f219d627f34224c4e48ce52da17a0ec90e3267329673242f790b0ef21))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, true), (123, true), (159, false), (163, false), (179, false), (183, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x62000208000000000000000000000000000000, 0x40000000000000000000000088000880008ca100000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, true), (123, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x62000200000000000000000000000000000000, 0x40000000000000000000000000000000008ca108000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, true), (132, true), (163, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x80060001200400000000000000000000000000000, 0x40000000000000000000000000000000028ca100000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed2)

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4.result
