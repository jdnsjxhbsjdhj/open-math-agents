import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificate has 181241 leaves before up to seven automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 224 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2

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
-- names the most common cells. The last 8 indices also take four
-- more bits. Soundness of the case split holds for every cell.
def choices : Nat := 0x11589a361e088a4241712860121c0a06c4608090041e1607740182e0f8142820f9093fc1816803da06ef098544c110741833017d3ee0a317ebf9f8200f851e50879875dc1c7c3d5ee270d8a030f1763d0341e11b7052e16dbb5c62d75895d2e51d3a844d410b690ae7158c868dd710a872e473325b238178f8482c780edbed0180cd16e04cadda4d5699087e5c20a709237602e19c2e651c5ae9d688d59ade60974989a2026c9ecb6c2911e7763989904346288e0bf3d910aa971b18ca44a5caf0f04e623088a75283197aaa1ea6186b03c9354691241d8a69f3427878512cac598d63e2b08e65549916a6f592eca84b2b15d56cf502d0d2a5351f924be232bce4585b1acbe5a33a858a5e56998c25b36a9974b3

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
theorem closed0 : ClosedState 279 (0x10000304000000000000000000000000000000, 0x69421c00000000000000000000000000000000) :=
  (br 141
(br 120
(br 139
(br 107
(br 161
(k 7 12 0x2414d334c47970303cc43cedc0d584bf2e53084f60d4840f9a3faff4d481cfa74d2e0798db804d2d79821a507003c7b9cd774dde9718bf9c9e8024345a321ae8818190d16a384b9ca38267b350501c21971f69)
(k 8 13 0x243e3cb52684287ec7b04253c0e47c0c29d4ae802b9c7ce47d1b1f40371a91f40f819d2020a1fa9e0182400c2434538267b6c9654b880309298f35c00fa43f44f11b7b03f49a0b292d0fbd02f8f87ee9821698ff482e82c7839351f7101fdbc3035dbe93d0f0d72d014e79c07c645adea03ee232420609b2dd7050fdbd013d302e602ca403dc484710b0b60797b80a3616871e1fc84052f00a1fa028d85da84d29db85f30a681e617c041e5ee161fa11e6c03ce6c04d40a05878d96988068487d81b822380a01c128e7255bd09e9a472b2d010af89a828421e08410b8979c807972dbd1f69))
(br 113
(k 7 11 0x157f3f1085e9fb4825509066f4f33f0413f3092190828d8086bb420b020bafe122a0ba9e742690abe888061b7052701574bdbebaa98ea1d54c55fc440aaf81523096f41d92af92e2992bf828d65369210d204d209c693b4109c24540574c1a0603c767e537a619cc2a048a1137f920c4335db33444bd3b25054d)
(br 109
(k 8 14 0x286f4d21693ccc4058414f325cb5768413cdf41305a138de8161e90b98058f0ba098587e9693ccc4047d05a8e13cc5a026a621d894621d852099bbd3e81f20ee85ac40d0a79cb81bede706161ec3baf14f704316eaaf9a08989e6bb4213cc0f9279a3ddb73e4b97b9c85a2662020a1f981eb2e3543dda27d13691b0014d44c25a40bb9a6a14b9a120a4a02183a3189c810e699cd494f47f44d8bd5227a04abbd21e90e687fb73e9a43413cc0dd28202883052306a8e4a3ed4ae8d3621898441353d115315)
(k 8 13 0x54249f0a12863dbc58c7b1d3df4d212363480fee0c061ea0a117db50c41e618a98a305a10783fa902b75830f0ec04fae0c04539d8041dc187be8281e62361603aa98fe7a2abe22008139a97c9454241d898ba0200305b5110041e9e6620666c9a1bc7625c3d536060a137a0483c56d2360b5315e898d88a23c14e37a7313ccc41af074231051b06d7c04184c46c3c2d9c3a4947a0e4d4257509150c41ed887a1abe1613cc4c67099740426808279afadb8781ee12582d354d5f0054f30df1a5a03366217e5c2d2386a19ebe66b6e22cb52c7c3da411e5c133611cb43c47152963ed20084225cbddbc242d094ed340f2d42447019b05bd1b2f))))
(br 97
(br 107
(k 8 14 0x54989220503cc651bc14301fbb23eaf19a0a0799417cd3ede183e849ae3f61e63e8169c32a7892c3c6c328710f3d98ff0cad66c997348f70787981e6052e37a65cdbf30b45138ef887d2ddf00ed6751947fd90f3db1fbe902d1487998a29b214de9970ea40f33670cbd07f642d65e91f41e014fa121acf98e6ff40c8492387b636029f5623e8d99802bd3280febde828020bec175df74c2d1f6c46b87987b914c43f4ec01f5c175c48462144c404710140503aea67207c5a0a0280a3f020f8b4043f40cc095e5aabe448f2729328861ae0243710f30c88a766b9a8f93608a06c607412da973)
(br 123
(k 8 11 0x3992879b2c432f4948c0799d80fc8c16f4943e9f8fa5f22fb38bea46c412f87620809237da117a8203cd9d7c944c39c09026a06b02e6820221e6e60943cd9d7c837da95101ce90fd00f36f318839e806928480f30d5fe4948d7c105cc7c317487e81f733d0145603e1e74a07988d7e3c41116fe049544411224a1e6090d49f0543136c717d831641435787d4f026fbb220928491882104943cc9b092f1b01)
(k 8 14 0x106f64104ddf9192de8f63b81050316b1d9f8764b1109b8509237d1306b8107702820a155ac1235876120ea97d512948209414fa0ec140291ac49c459141090a2bf204d7ccba7de920c214f304cb5040769e7d20a02a2b381d9af06de20a07dc14a441006871e1da79c08420ba0a9e7d2f646d635c3adee0c820ecf70737be0ecd7b3076de6f7062d5d1ec7b9f0f73e9ee07dc44ce2307b0f9113388cbc4111190a0898280a0ca0a225281204418fe42612b57b237d1b01a1)))
(br 109
(br 143
(k 7 11 0x4091c54e61da721ace60dcc3f1ac966711318d0736b0422a567e072ce13ce4ac540459d541d3931022d667737f011290fb987e11310749e1ca7f9a4d2b0459c566cd41ad3cc97094b0129702182853f352b134228f0d6969e633317d0d4111d82a25889a8187a2fb0d7c64fe89c8443b0d470d49613cde723b19e6af60d4fe541d9fefb584f3b2b1f69)
(br 107
(k 8 12 0x109d27110edd4caf1881ee2a7a0c50d5e07ec1ee6a2b52308626aaf04f8b950f59c543f40ce9eedea1af0f5c2438a788c4f40283cc65356b21730cad666821650aa082a319b2b10c12ce19d0c671f1acb4140fa1825c404b58090d2b7d3b0c32f25b2cce3617e68672f092bc09219682d0d21cbd6f2f9519a9e560490d9c470ceca1f35024d62b2d4f76f52bc1b2d310cb965781a12d602afc2f5350547f7093b2b2169)
(br 123
(k 7 13 0x7b520c4bdc3f4111f4268434c42a6ba3d010cace094c4ac731aa09421421ebbece2b04a5ef2a1584a82260887612830ac7c2b25010507e12faa200414af1f72e542bcbd4d4af1282a58c33b50b58053b2bdd0a60a429f428928287239d482f350e47ee1f053e87ec5ca87a0799a6a63f9e9a8ba3fafcf4159c19a5efd3a63b1043fa7aa901f0135252b15)
(br 151
(k 8 12 0x1044165848820822620d747a020a12cea23e80504c2882013e96ca8097d00a020c4fdf654098281305810656f2fa91e835d053480bde580ec4d95a45d09e6ba022093612260ace360369eefa08cd806beaf47dcc2652d00177a09377f30a20a6c3d405214f3061977b062fb8205ad20595409f4e4bdc20c4c25cec243b4f3810339da798b77c45a798d18b2d7b01053eae840e0a798363e984ca96df2d3d6b)
(k 8 14 0x3044c08734949e6a60989e21976b042b1130bc1ebfa9087f9609b5ca8089a826e29e62f67026d6086fc1377e087995a88426b0859a57ba09e762020904fc115e2d2f01b1055132d4102d7f52109950b14f118808136502db131017b00913053e81ca3968178fb9c8280cae5842090b41ea21c3001e9619f8125f65ee043be1ee7a13cc4c18a393cc06c5ac07cbc1a60a5ee729e6020089e626cace02801052c67ce42bcc43e7e6500414d44f2d0c14f0f50867e6d9213b2b1b69)))))
(br 106
(br 146
(k 8 13 0x1e6be108354406cc9873e0f8ce126f7013949f632ccc38350f9283b01d95f1b0c49e0904f1f6907fb46eec1501f715f87987113dbc47dbc050e2bf6951f3569042e26526ccd71d909bd9e5af0a90e38b78d3ca32cc837c93b083edece12763a0e23a653b028e20eb36364a6200a3f66a3d87eaec351d42495b22b4e0ca6bb201fa8b0a1d6a337c2809a81f6f0423e6ad24a061a74532976d2120687cd20cace1241199aec9d80f809a810b79aec99400614d7b404ad80d470f9c8ec0fb79ab4a790a650be995b17f0a3f8d4713fc66cb284553af88e38200634fe14d4c40d8542f9faccf8095c614c63427e172c4e9b6705b9)
(br 104
(k 8 12 0x208651046f7f905a1093b417424091317404168403fb6a025aa0f593cc08a081eade12d2360417b256c8a8254d495d5761204e8212a20141e675eb1360a12374e04c014f31372217b8fea9cd941eb1b0e3226f1236a451fd0943a92bd80402d0a2a0d18993537883464f3061010508202cae27a00ab087ab784415055849c7c20d380ad7dcd81ea4ec20a295beca52f1408559426e40799e8695fd92e40165334913d1f710141a5d5bc859965091d)
(br 76
(k 8 12 0x39cce185dd88ad38388899830aca799064abf721c57c71cd1d0655da798780203002220096a3823f5954b595a450c08a181176cc04284076c671a2a818cf80f588828d81f93e2266364763ea16d8afdc822256094628cf5b27fe044142d69b10100a69c33b538d88d27f99a5fa5a3a9603657e7d6606444f807bdcfe8a39f8738d0315f0dcf821692f1472d0b45e20375f65a551149faed73803663e22f81e011b599f0595)
(k 8 14 0x2c4364ec7d43f96986c57c518086571a73db92f502051847a1fdc43bc35fb9002b48ef0d7d9a5a1877a0b6a3a04f80a7fb4a9c6c0905a5fa04a7f9788c4e90275c62e6a71d183b21a4247400ec8123b3ee32984651c586fc0f409940a720f44709692d4ff0bf621d2840796b48497e87ad928cc5434f7210af5423041fd54de813090f0247a2799c83fb202d23627b64132fea5e2de122f8996f09731d0e262156c835b11c9c41fd901e42353784b4847690280b034205a1f3ff710480a1fb10e8094f303e7a09713906a3fb2037206c24a11c6f4d901b901f357315a7958b))))
(br 100
(br 104
(k 7 12 0x20e9897a0e85feba7810c49e14732e454691a4044cdca9ca72ff153509b2f90373f977e26cc420dca9f678c53989cc0e0444a10616ff1545017cddbfcc85f3366a32d040365af83737025083db90ebf97a85c97c84d8fd53f41f62bc618959aaf49ca45c82515a77f2e442966f47315a7272e415a74f083031307773020270636b901a105)
(br 107
(k 8 12 0x3cc7c5aee40dc106a562a218d2325a064540049dacb4150f4b5fdcc349693c425c91c5c9a91cac9c0be4e539608e76be5bd217ee41695b4bfec80687d99806bea7806959decdc806b1aaae776398323da78ba469d74bbd2dc317256850681ac047c4cc1ab4dc82b882ab50013505614ac15bf87eabe5210c04426105270d23217c049c36612d05a9609ef532d63949d32560871d32a5190d09)
(k 8 12 0x6ce19d8b57c5f4f8b4052d8bf3e2f424025a97160777a0a2fc9325e6120bd6f4fc02808054bbd2d6b07d3b17c4e0ad296a383bc7052b26406af944ac9906b580c51cfe5413d1da4e6316b07d6b4f2bbb0b47e1d85f01b14b10562f600be6c4149c05c45e9fa7b5818e985a37e64fd3cd4054fe642d310692d72d2a64351c0a577266039474f304436029084b486da79b587d1909a1040e1ecc183ee1a846424008c8bd19952052c940143519952515a70153f27cbeadf0500b3e01424edef2c0d48ed29e61da5685ac3e9fdcd4c330f2c30fbd3f2457f76b3b2f4318b6599702059f4b0c4d20341f9ae1ec8421276056140a1b28209db35252bb9dd)))
(br 133
(k 8 14 0x4c01b119002e20d676e82d993281d8086b589901673307a320d07b11cb330033601432f60be1eca6a12ce3608812130082802d21a409df6b0970901dc08065c24bdc14d2cea2358fa321ac44377684358066dda08b480d88bd806b484b59dace677602440bfba28127e6d65100b62205bc241d8e1b1611100b623784c5a5865e50cabe461c47e2834b3f8883b653484b5868011b0ffc3ea1eb5889b2451d430c08622a8a3fa22b5d183287802a10500a86bf30619664d4652186999cd29532294bc576ea1a760f8e269656f0f61e05515dea37f02af74a004566c0171610967b9)
(k 6 9 0x2cf4e1bec43104b5858af9623d6b0d003626696030899393c14041b25e24e4fe31b24e4f016567b9)))))))
(br 140
(br 162
(br 111
(br 124
(k 8 12 0x258283c6e83602c6d7fc07b8681ee36bf61e12376a4a9162bf6120b0f9d01a1fd5fb012420786ed81b528a1457d41bc706c96c70b03436122883e0928810d6e84086a8d4839d657c3405310f73274120f13654c0bd486777401a1644e702f08915d059081e6c9b37e0faa5f5813bfa3c47ec5ee61abe01e36266024cd461ad616d0e0261cac64199f028d5770a42b1f212188c0fc8f8c93906139d75242048788a95f97c83ef0e5e00d64664413a1809056f0d1b01)
(br 109
(k 6 10 0x5f3e3e1442a4a730088623a53f350366b010219a80b986a09a5413d70131bb053055209a885455bb04cfe1eb6426422f0169)
(br 97
(k 7 11 0x29cbcc251f270c7a75f3f004b1e3b65ba75f3f230637617c046c005cc14dd84ee7ae0a4286001b32a93d884a0117f9f4e33c044a360e83abbb1074a34e8a821cdd4bb0f110801cf128d87823a706c1e23e14fb64e0f111bfcafc8976047774a1e07c50c1421928eb015d87dc7c429cbc4011f15b5e812864e235f0d)
(k 8 13 0x141640dc68b221168ce65a84692acc888a7e05e1310e632005cccc1900f145e1919d1cd46c54e1bef4842d89e14211f02855658363e33e17d7f4a0d8377e2f86f9e7ca51550eb21f7f38d096d232f9c96f6441ce8a0bfcee6b21e33e03f30e04d2978ad807928be39c9c25a696f434bc13b6e3f6620d8362faf9f58661b6b03c43622af92cd6114be6be6beb310667e19878802db98af875938be7cb72a9d61a977543dd04176dcd57c6c3c0403f6028207ec057c6c3303f60f97c3dc046c3eec0ea28bc02a28bc0ca28bec5540f08bc617edc14e700fe79f46dfac80988b543217377))))
(br 146
(k 8 14 0x16365b986828a12a9a860a043a5450d04b3a3f8ec43451d00a861a4277104252349d7c1661a4a4e4aa782a680957e963405b3ff2707c87c5157c09616641434d907a02411fd5ab3a4a3b1041a28ca3e9b775876ab3a1543e43f20c56d7fc18db8b2aa3febe8ac65f720025f25230141e9c09c842446007ac05093301a9e6180a13ba00c2da7ca86dc80d84808069e3a9a75874e9007ac6c0046d5c128d812031b2203c40f1599f00047c2694bc56c00f5802365284cc869786b6a99ebe6679fc8089e2507b92e2b92e08d602122784321011d0769)
(br 181
(k 8 14 0x976b038054d0b4bc0107dd024d6365b613079de18428097807016b0f701aae3236d2014e418c69e8cd1b12e725f4512abf9f0391f19543053b2f45e2142f52197070c802a1caa34bd0c34b16cb2f02fa501b2f862f56597885ea420edfa42866ada474058e8d4dd0347c51a0a01925dd4d02ead7e9c13cc15b206c243c040f0248613cc047c414ec03424bc97ab69069090d3b85f4301e2be051b61eed21a9ad610861a18486805430e820e55bf50c61f3de8d21684ec30f95f5b0d4d05f3b21404214057c1a3e3322943532b61a4bfc5f2dbd2f2f5b9)
(br 188
(br 97
(k 6 10 0x281e548eb98be05a700fecc998085f1a00fae7e0d6c643d7050cc3dfc2157d90c232f50be442f1cc8cb504195581ce647c47dc3fa5e32d14cb73235fbb)
(k 8 13 0x279b3720204d43051d03e20b727626835052f8eb995655805434d1d04fb70e4040d730507bb0e67a108bc4bf78384800ec824bc6980838d8cf4f3b92ac21a7a68bc75a45d81ad2120e90802908ebb86e84b4ab82b9c80a3ae6bb154699bdc3dd660eb678404307bc753da41c5ab080cf6d06860a9e9ad610c1405730cc108083869808386cb7b808ecbc6c212683630cb634bc75a54e0388c1ccb50c13d0c141c02a799a681d828d863059918619b798667f25b1a5f779670806bf877c30353cd7efe41fe13f7047761f4719))
(br 97
(k 8 12 0x50be020d6a4105bcea40475cc128983f35a917c450d8e80d384a246ac73331050c489665a82461e094d50222956521eb60345299a7dad82d352cc0d33059901a0347f46a0a66860fcd42ccb5043c68949cd7c8c0443264b4128481780acb98cb235594c8c6dd80a00e82e91d61b980eb9a0b0c374e01c66e601dccc443176346b0105079a67332c55048181c7f40d03806b9a291b580a3b4a2d4b52209929916f3ab1224fb8d4c9780fcf22996e646115747610b2dcc750410ae89991ab133220186978cb73235fbbd7)
(k 6 9 0xfaac3cd861a83cd863ae60e787574e057bf95903e7ee6e83afe0fabacf083a4e12d20097f7451f99983b771d00d0a1640c7c333fabbb))))))
(br 126
(br 159
(k 8 13 0x94f01f6866f792b0132b512309e1f3c95998d621a2c22939c5ac14432b09f721ac3424cc0f31a4e0649c469382b98152f760a7d882582954b24e308616b052aa28437932c153c2400d0de412c0c7dd541872cd6860b863a9a1c57a060e86cc20d99828618db89cc120b2c606026363ee0e237324cdfb182e5ca97a0f8af4141c4fc5540600236662f58cf4172c03c26e40fa7f8772a36062e6dfab31d8b4b2f1826b13cad442fdd0045ee33c4d047a4b07e20355009951303ee5e020b9610b584f3900401397907a423e563612f860a4db544fd116b1a0161cde06a1978e192e2185f4a33c4f0dbf4ddb34b8b04f05310bc230b963f84379c36b04f43792b1d07)
(br 163
(k 7 12 0x1e808387bba190580e58cd6344c90e3e43a64142cbc6b0c83161a65042cceec00e166a820166a0e02d448a35559b0226a3e0661c0c9ad2802f6d7e5de0e03376f6aa4a8161935319b15405839a83dddaa554c50634038350c3dc68ec1fa7e23c807cb3587e8160693b7d76fc03a18bc0b1135051d)
(k 7 12 0x2aec8473145029632aec8cf0b313512aee0b09ef64bbd050434dcb0050d4d00a5ea73e597a581aaa8ed2c2aa695ec86088e0256661472a6b1599800b5b886a680be8b47972a2f57c2f998e2c3961c4062d2cbc9d08baa86147966b4d3311d2a33d852cbddcc6e42f07425e597811e7a38230335063479b258bc6626d7dc1ee3b1a13674821a93ccc8d1d050b31bb)))
(br 114
(br 190
(k 7 12 0xaa06dc4049255dc81a83d396a53af81c0d5749152e40360216e34e2f81ff392aba4de88601e7ef9615f2c911f9fb9971f7a1dbcf380e01c3cc0042dfcdfce3b79bf014eb29fef28616b509255b52701c92a73f043a70b113573)
(br 170
(k 7 11 0x5817360399a97985b1da82f42c9c66141d0732f99b10a62b217220de92aedf0bf6f59e1003d5be15255c5297985938685d8582fb8f7b0fc4114d4bfc45858f1178d2cc41b5cec8322f31e50c29cbfe3c53a5f19a8071d0a21645a7bf7311)
(k 8 14 0x1cf3aca14c403c46e1430ac80dab9fc283b4811310b263ceaa2e4c4576903aa7318d1a42de9d726203b48d31a23a205802d3f47f34eb93106c31510c474ae076911e30a5192785350a73f06ef92a04abfaae92b253aa803a49f9a842c88161aaa164fcd4c409e607d1429f8377c1241b3f0684abaac309f83ac804a8893563584c04a7ef839f9a82cd5c883555a44f3278341f9fb8bf69df85bd030022249046e4218184e3f85bd29dbe9529cae07491502c0b35176162ec2c9e1402c6d5c5d85d3ae475a29b26a0b0381bfac6c1602ae927e5d807bb0b1767238744ec572d80ffe3e6cf2dbe15ec0dd380372bb4b113147)))
(br 102
(br 186
(k 7 11 0xe22609b7eb28a2e5c403a4abbc8279ac87972e2aa5f90c0051674c2b2570529c1d191582d92ab85dceab83a48a87112ee4920207572960b3bbd01c6b4d1782c8fb8ffc28c32f7847ee054d09e8b4b2f3b13cc9e15c0b66711c20e439797aa58388ea68e9bb0e83b58434d2b6102184a4ab8c30b6e2fe087be5eaa5091d4d1969)
(k 8 12 0x76bd0ac2b390d61795a7b086415d2cd7c62b10f2a5295979db48f81e05e4abe1db8de877b229dc4c6040f0a771590e2b2aa6269008a1e895de42a0595d1e13744aef37a5202dc46f571c45881e6f391c7ae958301e3dee99d4957730ac7338a54039f9e5ac56720bd2c576b159db48ff3857bd1a4ac0bdc4af7a1e55c2205f49a59f1d97b48f8548885701495cec808dcb895cc405b895ef6042f088492f56f8ae942b4d0692f521438bccfc44f9393e4fbf9cc81d271fcb97f3992f10592729e64c4bcc2b97a9725c97abf990807012285701130a8495dbda5bf1663fe1795efc178ffc397a9a3ee009014957095e918dd8ae4211076f0585))
(br 90
(k 8 11 0x156625586292b28e1c217c97f8e6b23b020ecd23a0d90fb3b348ee89588822490ab562a0887e8e0749cacc4d30a1861bd715889243c8e93cc3ca4ab83b56d223ec4aa0ea3dc203bdfae224223c23574ee63e09fe155ab0e245bf315e8c6bf6914f5606a8e62bd490155f05d380969330c4d292b27e2eeac1502cae629224816389a48404b4a68e85f189a56469bdab2f50e37a65884921a47dd8e66189a6fe56646140a91dab71a70fdcec2481b0933572c44f045c1e1711dab691f03)
(k 8 13 0x3a0ec745d82cae58ac920ae13590ed1cfc186fd146113053100e922489322026df011ddf829081ddf82a6de80a02803a582b0df80a54ca8ac0382b080e13c15367ce41f13414eda42b00be3492701b094908e591bee63e7f60f2d24fb98fa7f839f8176e6520e7e02c740b491777f24fa7fa6c1c16d41fc1c540fb0b21f6f2e61cca4560f5270163a00c39b798fd837620d89aba48dd0e8fd7449d0f5004b2061c5ac134905b7c8382908690700e5ea59847072f59f0311f8c0f18a43ed2c5d838a52f91d0b0741bdc4740e5c8a629a7b84f353411dbffd1007a7310791d7103b487d83a0701897cb88e8d20e03862063dedfabf2f91dbf79f10345c6dc74c40769b39f2b1135))))))
(br 145
(br 119
(br 156
(br 179
(br 118
(k 6 8 0x2da0af979326a8ffcd746ce079845813182363222c43d8544653184f0f337d99062147e5be04088cb32de631a45e66f433533)
(k 8 13 0xcb198658102914fe1bccc09b0849b227c0b7e263607d86d49d9c75999ac3797c740f334b03cc354384f98df938e835c11bfac27e08aa3f61e666561e84ec228d14129a86145518ce05fc1f9b093b7851c0bf851cfc0bac07d5be06fc9e459c4401f3d7f1327ff466a28cd49d9eacb300a72d965ca8118102167cf4c20b66308f5821c87c0e583d8516ce62d2c19f593c11026823ff0f360a9cc448b29223eaa56022de20d0baaa70da8e7cf41f1d70b022087a84581428220a09facaa810743c7e7d84518d9bf214bc4392f71b8191672f))
(k 8 14 0x1560d4ad025e074453c2f1ec178483961512b1554f029e1ff043a8e97cbcce244bc1a8988a882f0131fb6ca36fc459c0cf643307aced63f6b2db026236a35061f19d5481310614f96d030f4500c33b68c1352397822e09a88988279a58281da955023c6088ea7b28677702c43cf04ac436b1d1959c443299b68cf56f2d23383e41818781bcf42209a76736c086603d1113d529b381644d04c459a72f2b25))
(br 126
(k 8 14 0x18b58ca004c5ac3c4b11e8240480c580255084c4ac340080227bebd99862028c52dac1a98821c7d3c04c3ec9de5a447037ab626b310d0be621ae1fa04c3f5ec0993df044f2387e80988265f8090f82d36201e6026204c9462d2826656220a33147028086204f62d2229880b581ad3ee344110f836222625600f5f012f50142c5ec0fba1efb4bcb580846b451304ed602f2d2005e4c4ac35345b05fa95018b031470ffc620a0265cb2f)
(br 114
(k 6 10 0x4b082e5da85f011d2881204d1b38ca0e8b133cb4b00a4e015a4453151364009c88600a79ad88028c49c0504cc278799bc04cc5bcd474ac44024752cbd2f414556567ab)
(br 102
(br 198
(k 8 13 0xf893c204f405957a0d89ad609d909c1584a7802ca14bbe0267bd0d6be128483f76426b5822a2358d7b6be62bf206518cf882b65189eaf49d0e0214c367fa17af62b1ff17a058fd3f10145fbe12dce1f6338ffbc93a1da5842b1e5b41d3584d3d0618fd7f13cd8811691d35cf98fb84e1ac9c7e9a1e8fc02b39b4471c055ed2df86d270161c7902a6f3cf82389566f2d20224eca9e0da56b314bc8568e62bd067096f10d83f41131816f)
(k 7 12 0x127fe0253fbce59415a38db0262138e42b01256723ed23bd946b20456238983db1390111d14c40bc9d9456d2c20025619cd60303b200b28526b33dec183a5e9948b368ace400a3822cabdbf6f0445e9940401bf0125ea72961e5a4d5108bc6f11312b0329893d89adb584bd06d29016583e704f21dfc44acda5ec181fa691ac6c228da9fa6269876103))
(k 7 11 0x8e2262563a0e836d8999963b3e720ca0267060eb083698814a3560034fb1113580280b488fb12281ea019798c17f9f0131001275f656d331944d08a623f10e9d1316f07c45e93447dde444ac4d08b58e804cacdf010569010b7ce88f21f65205311462ff0749d0272d9656735)))))
(br 107
(br 159
(br 182
(k 7 9 0x1d8116b1e59c1390959aa1839809159c57da0490a63df0899c055e8f990a053053c1381dad9a76561a15265793504765792ad57b42ad582208ace181379452797a6be085be1ab0b2f22cde8f99a23511210319)
(k 8 13 0x180d037908ebd01a9a06efc45e75c19c5519cf398082b0d4d1f13300d037904e324d089997a3c8981e5970ef65c243ec0e622f2320887d823670512f9a0f24fda139ab38463e60d7b4f213cbec0c6596ac0d5ac4519010841f3457910a3204464c57a768321af28e04727a7b83cec4441aa553c910de7fe26b586bc84811c9f6210a98b1391b4f70f2b211c1c4f721d10f31106a1958351f31ca9e7203432f3be002e64f090063357a20c835018cd584f2b113365c1))
(br 171
(br 95
(k 6 9 0x21704561182872751dccc23016667362304041e1ee0af9c2b7db7310ac5ab7dad83e548c9a85385c08125647b21342c0be44e520e43c142c8c1a02991030b19bd)
(k 8 12 0xfa09652460d023192103bd01633e3fa4031fb09c32137a73d7102182166da79818cde8c4040cde8e611836f75c0f83faee6bd0f13c0fde8c94e034b83c8c35de8e67701eb8322b0f0ddbc301101a188cac189a8e60630d383f2a323983f0cb507c455600c62d9790adf704064d7644f3310153b7364290a63fef4d9b700c03bd02e05cc1582206865a97a5eb9818c801d95e902e6461e610834861cc4791de94d5819064297ff7f56895a057a9e60339a4f33fdde81ae63fd21af641ae16f23ee613cca4191fbdc3a9))
(br 163
(k 8 12 0x2cbda08952d619403ce5d2376879df8160f47cc344630c2c0b431ef69dade0047cc0142f9c60858cc0c8c0f98c2fb43cce407d97b40fbd821094787ce41673f6c727a194f4086dea73be3e0217c04009ca9e0859b5558ee3bac8fafc06da8eb562c8516f5bd1f39a9031904303e12321e003c1479ae3e3202a616464288f981f31f19013d3908f23c04f50c431eb381e8094811084eea6109e808f83e0160b28cdb81f0b378f432d5ad48c00e1e6161f35107cccea60897ca1879292ad9405d387a03211f19a935)
(k 8 12 0x7a07e04ca07b90a3f77a47803bd1f55a781a8190f30b758f0a65225b2d598d48190d8581887b8de09da2f1da36161d2a60e0b4308616190f31f0bd5baf98435c7c198f0f70c5142c3cc20b38c2278e68ca99da193dab0100d91aec78a985738d53c0301cc7c0a19a88f069c8391f034f03b938db0836460f76d52060271f5221db9a87b283205f1eea0d84c280a084de4f1fce30839614307bb609ede2df30f33dd49524f30404e4640ef473e0b6c0b01e78286b533c027a7267823194d63c3c1f50d80118f7ef4335190f3c1b7311f3))))
(br 123
(k 8 13 0xfd278ed0c0de6161e6134bddd21fa4797b067a860201e64a104bdd861cc4f0613a197a4a09ef4fc3cea42c09c1eb28c8a646ed671067f904c3cc94ed0c9da197f3d0b0103b49d4cffc3b54c9c32fece1220601de862ca13f687983243f69e80fb980c8fb9eb8798627a7e175356be32844ce0c409654087e80a6d9b25f3024a0435fbd3e9f83a9dbe97cd497a044313f30e08412f900a9e2c3068607980897efe29ee83132f9250bd275b35cecdb278ec1490dee09b64a20bac2fd7e879c184808582b0edce851f1d617062f4ca3e62b7508b016f090d02b0f3026de1202012dece12c9c1e6022b25ed2f1b)
(br 139
(br 101
(k 8 13 0x35b08254117b8ca6f3d0371617a845042cd50c6f31868217903553133c8d602620427a02e60f48594b41947c657506581750c6d40c6407656d23e2068c81270f895d56a1ada30c610edce85c31e8f812b7e186f811b75081756f090d0c41eb98086a4f652d2f14cc214c44299894802691f0691379653507a1e2094c0fa181f2f18d3d010452f70f0081389bca99883d0fd39b4827910f887a3189d4d0d94b6ac2ae180c8442d4c040fd2a8e6040100fd351340827b87e8980a980217fc2c3c6cc41302b480d85fe1b1e9efa0656c05c7a1821ad8596843632a4d2835603c6c02ec4643f45369096523)
(br 95
(k 8 14 0x32af49c5e964695327850392765219a802994b56b0958222831a4e43cca93b005409e44cc4d204da594d50c60bc81fd9a809882a89b48c594b41c10b7f7a1ec197a3e077037a1a73e5c34b7898761eea078486802879b040997414003cf663511470f310d49e00d3cbc43079c3c0b32ca5a5e17ff04810d5a84b83cee3c010b33b0b0f8305005afec7e09d60eb5f34739c10102eafada8883af5da9083b2f9308ba6f704cbc455b52d0b0f313480f0b0161f0614c846902c3cf0409c093c0b0f83430fa1e04e3cff65f301090c40263f61e60f010b2d6523)
(k 7 12 0x20d560b434bcf5d4d609c0407b083e327a5ae189b560f4ea1a0590f3d652d2f14cab0c50cd59d7c0ca98730d2f034194d50c3f062db53031916d59ac04169e81a5e1945e230c45e2325410651fc8958c8f0dd43c2c0f287623d6902d0f30b11c2d5d013630f30b0fd0738343021d5732d3d0107)))
(br 159
(br 95
(k 8 10 0x2a9ac0bf347cec07ef40b6541c5e56772e04b5509e6977a79095ff096aa31064279a58480ed77a1ee262551c1905b2a0e67790a6ceca0be5c11d897ec72a22c5454c1281e5e1caf040b4cfbe0287c34ce62cb6546ca187c0f3250e4b4ac1c19caa3e1b30a564bda024ac34394592cb4bc11cb6cc16d9a5858878b7c1dac4293acc4f3356739cbf6679e982727684a6bb2562c4df591ab620947771824fb3049c9e762220940c251f57193301)
(k 7 12 0xd635c15ec5d6be626660e64b4512f64279af98999af8099e12d884a65159c914953a8f4079e09c9165c0f8ac07dfcf00f2a5fa01eb8cf8b0333f21ccbf59f16bfa7a06654cd970cf5ce4067a434190033fd193355d8a28086b5ff228589592e0819df09e6050fbfb8f59c252b011351))
(k 0 0 0x0))))))
(br 105
(br 143
(br 165
(br 97
(k 8 13 0x96b73dd4260fc0c112f9060d69573dd4cfd70944d0433dbcf5c01b1babf9a836a79fc81ee0030ea60053ddadcc00b9d7c81ee00a7992b9e00b9b79eb820b6f3dcc33d8dce341d4f7504a0207bb3c4b3e00495044c141b4526b820113c4f8072356148c8921a35924a60e7febee04d7fc1ac1c4f4c13027a602bee027a602ff7d219e6a827b33cec4f011fb06b5fe2343f57c43a87e85f26bb63abf87bbe81d393ac3dd5e2d70f75e24a234e5a53908d7539af10821fd0111e735e21f217fcc683aee61fc747a129cd040ed057fc352c90e821fd0415fd59757307f0fb751d630681d551bcf0f)
(k 8 12 0x13d6b38bc0cba81aa7fbace801e786b6eea820780fcfd53d6d3bc5bceba803cffcf4040157f4f6eb3a15813d56d412504f6724d58925ee7d66aa5c60ceba8be1b6b4d42fb0525052ea5f0f427d5841b76d75351ae6b3f31e81ce79ee341cdf8dbba82b9d183d2f2683af626b582dd7d2afe11035347464192693b460d414e59c3d0f4bc1a948e444107bd963a069ea695a7982227b68033d7f0b72f7391ac4c731cd6469cf8bdcfe027a0a0f5ada4491da743d6b7d07))
(br 175
(br 162
(k 8 15 0x679e8280a341680bf5fec7f4f4cf41050100e5fb1ade613a1bcf8d75017ccfcdda3602822603436b23341e2820d03fb67321b010f01da604935140040e1b4302436460a20c88342c1228346099904f329a06b1ae6025046c1a16071fb6717f5460fea7453410b04145a30034fb20ad80b1a02806b202c6cfb1aa812026943c1e8081204afea782946be1a4e8f42f278283b680b9d0073a017f0b7559d0240b3d010f0550f79d1d8261bc3fa5e0fe859e8082802095f0bd464f30db0e530b09a9e646b1aa802aa978c35f53aa68a30fe8085cc80f0b1b412b)
(k 7 11 0x481c6d01c7c0253db41a8a060acb4098c9aaa86d0301ee340c64d55408c16540380d0c050d6d05aa601c462d356f333dd499068785f3b980cb6aa8aa820da561f553508e115b40e640b2a871aa95ccbf86d0b1b52236b1aa81ab6818da13165c6aa5732058da08783627988a996d09e61e352b555f0daea130461601c3d59d6406a7a1ed182515b4130b0105ed))
(br 180
(br 109
(k 7 12 0x2227924d60b3f0f41b4f4163e02e94369e82dfce5cc1ae7cf43e024bdc013d390d73e26d2016229efa865a814006e6922b0f11cc05d587c9e6020b3e04ee88fcce53cac4f49059f87e07e70e67b50f506097b9ca7b780ba513d3a010f416e6fe86db5a01eb79b5c042c07e06da7a1bcc042dfdcc0e60f8fbafee79e89e6a51369ed)
(br 95
(k 5 8 0x33b489874348c88800b4f5882123e802e95b825a49ddc19e821f5a7d0b)
(br 74
(k 7 11 0xb40ad3c27c6bf885a5ffde0a8e61e7a0a9a44c643beb88a7f20e8e7afaa39ba819773980b2dad2ff06b4f369130daee1ddd5cc1e7b9e2b5cc8a348986d2701ee6167a020fc5a1605a32efc202c64444f01e02e610e7c22ce03ee127e111cc39c380412d25a33560fee6720aa28450e48b062374c3edcc04a293c546467055540b13012d31545ed6d03)
(k 7 11 0x268ce0a0f535b467ed09a565a07ae746759fddc2d13a798c8134b46415ad4b4329f6b6073272d4d1b49f76a368e65a331a21db42b2d0ccf8da731b4fa36b9d18d69e65a95a09a0e353ec192d634bc436d6cf8d6412fa8327e61b67cf50ddc07c3eb5da0650ea605aa73fae0f082865f841b5d71f16f3730b0163))))
(br 170
(k 7 12 0x1f7303768398a75c2c4f39841b535a2b6d6807ec04e61e1f8a2d6bb446b9867bd9143fb41cc3c03456dad635500067f3c9e1f5a27be8d9da7d0706d037302f3ff3bf188606bfad1cccf0f6cccf5bad1cc07dcc8b660bfd3df3eb67c3c03eb406e6be0ec1cce67c540c1422d6805eb829d8ad6d4f7d0d)
(br 190
(k 7 13 0xb404c2c140580d1ff45770165f7cf01ee5f70b4f300bd77fb2fba28fe83b07ec05dc9e60581a1075c832b01777fb0ce3f603fa160206a2eb84f3012b1ff2709e616461f5a0da3faaa1b40c1a12071515b32018011f1ad0501fbad0b4388d630274d632d550f47937f8166ff0f0281cca0845012a8a36d0d5f73)
(k 8 12 0x2799647703804ec01a760a478573a7883770323a454f3ed01dd70514ad70d4503b9e22836b18693867450f1770ad3cc3c050340e22afe81a5feda2280e0e9167c4533806d65ee0a0072c5fe077d9500387ecce4140397d80e72fa569f5a0681ca301fbada35545150740ea78608197be781ae7e47e65ef9e1acda2f2f74f0d0d8486d748da827a0f4743d4104812021b5043a618481cc96e091b186013ff09a323a067bc2435dc2b4ce27b697b8484f09ebfe5f65ee3d6b0769))))))
(br 119
(br 121
(br 159
(k 6 11 0x368ff8dbce7a6f850d04fa291079a17b41b159685680a683a4d6708e5b96337b5b65c2f03f434d2b01b2743672d47eed08332b1436d35)
(k 8 12 0x3a1e3d8863a0a01ace1487f44edb5a08636bfc0d69f53db20ce6dad7280f11359410343589d9be826878a087f6d3d0f314501cd6bb4d7541c82cb87d8109c2747aaf98fe56a114668fda0d6899aec82dbd3280fdaf99fec9eb4ed03c4da115059eb6042f3385af69eb69a8796e6a9ac6d4b8d66a8fd89a0a283d6d0d51fb1341355fcd458a1a8c452f9813451fb6b0b42d390fd051964b36da8340d1aeb535f46d4a83d6d1fb1147f209e78db879880813fd332862296a68ad1a93b3866ea886c75a0fb879a1ada0ca1e7d2dcb3b))
(br 118
(k 8 13 0x3f60248aa803e60407b400afad69a66a622b404014ba28653bc34b01b4a1bc35a40fc937e52afea2d680bcf58d620255ed0352f138150303d41f22700cd40517b460835b1012f0410280afab3516b68c1d86bb401e3fa8a1b5b864a004d476cc83fa1a4a0d4ec3586a2e181a9ff808ad17d4058c4bafa98a65168d3c40b78609ffbf9d99a2c6dc06202fe4e7febf0a40f68bf0100fd8fc8093af807b9380b4820afa80a2d696a04407b486007b4871f20bc8a31f68c6b143016f10ec31ac6b4631f17cd3412501b735d9)
(k 8 12 0xdef637a58eb250ebb1257b17a4a5198a596858a281bd9589d675b78fa80d691bda0be8b0207a8a3fa078d89286a48873783ac16656400af9c6b192875b7b4f6856928280dd8f5b48688d2511a4a02146e9b77580b78116fed352b0142795809466228e6411b1030bd40938fd8cce13899274304f993f094be600895fec9d8caeb41292c51de84a2af6aa51988016fecb5811f649f62020949c2a1aecaa8279a888013f82511b1d90468e34c4acb415ad3624a6b0d4d)))
(br 159
(br 111
(br 180
(br 90
(k 6 8 0x4fac8f8651d074049c1d6036213fac27091b1f5707580b181d01b11f11d96ac75ea8c30332b182a51b16d)
(br 84
(k 5 7 0x3f06d3fc4e054fc154ff070240d829383c55c038f8071501c04144765ab00f6a5f6d)
(br 114
(k 3 5 0xa8fecfc1c3fab)
(br 156
(k 5 6 0x9c578f75ff8573f115c575fd7f70315cce05e364e3f856f)
(k 8 14 0x36c38fcdd7f906c0e821f85f6d871b43ec3f2c46d0987035fd186b11b4261cc30240a0480c3bfc96a0f11fa0b7892a1f92b0fbf26b9798ce4ac38ff8360d83e8843f09b47fa21b61c7e0601dac17bc38481e363bf25a87e03c3ad97996203b5cfafea7b86d870770497e49dbf4072b0f13382fb6c38092b0f133b7886d871f82fb6c38092b0f133efc87eb52f35fd3f106c15078f707e3e01c7e7c0092856fc398fafe81e21b03995bc4398f8e7820fc7c07c17f7054731f4119c6d7f306c0f3e0240f82fef3f603994010a8cb821f8fbfb80e65416f1dfd007c10fc681e2ae6703f1a078ab99d7f4078ab99d1ade27e20789943ac04bc6c15078f76f)))))
(k 7 12 0x3c966598fbafff452203801a52390e3b81c7fc7dc13d2f38682a0391807c10d6f8501bd601d59b4298ebb8c80391df8870becdbc07232c4b105e3fa0dd88ff8fb963ce0365e3fab105425bc36140d009e08d848f8031fab09e06da3237704c1bd30439c3705cc3c60a28a8090d0246c510dd885f31b0701ad25))
(br 107
(k 8 12 0xc300f3c33fcc8480a819cec4b14ce180fb81cc849a801b9d8988c8d60681a97860f200cbdc7b82bd190d09032e60564e5a7327d898809430223ee13b5968090a83ec4c81d5809b1c111186e5365862362618bc58cb464d534658d8f43289cf4a63201b2743671949a30d325a618ff0865c103edfa1e1e80938c9a8096706c0f3fee1986963bcfe7a32e1e383f86baa681e6a51de4ec32f709199777)
(br 95
(k 8 13 0x6c81c4f34b3ff0119c072b4135835a541c4c4f30f13cc13070729e696036205b6602004b5ec02f68132f2d95000c2e5801079c84c255c64038ad1309576730c01090030a0ff68035a5e072b2516a015715c4f3010701222024bcc02ee0f6f23eae320042f7094f303e32aece022a62fdd0871f570f05a0e039bdda5e758240eae02566a2572d8613dc35944fcce45eb7aa144f3c0c80b7e0cde9f99babd134b17d413d7fdf4fccbec24035d212565e0ea7fe764109656008cd8819b109770f5624b2c5ec48abb38089ff8bfb1d5cf104008788bec73411d7f43cc43439ffe0959a604b0c092fb2f71e80f50f1b16b0797)
(k 8 12 0x368a2322a0602fd5f55fd1b73d444b5f0104b015f0ac439e8784b5715c64da03ba3ac042f89c8da8a062b32019a509dbdb544136b5b410c0d5c2181b68c8a86839c13354c1c671688c0c9fd4fe07854bdce417d9d3cc4f842798983c10c32068a4f150a2ae2f1bc53436d14464036b01b1039032780cb681a28a837bdf48defee6b0ca2b81a1b684e9f90553d4461140c7a0233bb3204ca62a0e6a0e4bdd82098389e00089a7b9f98699b639ea221f84873fca582f7009789830f33ba0cbba96be33d140697ba783ee784e964f0d4d01937a81e780cd8e7cc80201be86ab861afc8becbdc57b1076b97))))
(br 163
(br 107
(k 7 11 0x30d7c65066c4d4629206694be0357f2907e8c87980d7f3d0b440ebb58169abf806cb5f19c34d01965352075c1ea084b3105032a63d0324e0949350107f1904a487f19027196306a49e87bb94a08f5c15860b75d4a1fa10c03ce7c0f37f0f196301ad2a1d58a50f19b1490b)
(br 111
(br 179
(k 8 12 0xa72065983d42cf76c53c45f6eb7ad680de70ae32061c61a4e6e8befe4665ad290dd20c7ed140f3f8318cafeab8dd4b0861f9631fb116fe94e40c2b9c9ae5fa14a3f296608fd8185fa2348b4b821f1bfad810e417f7b704c135c3cc145e717c0f1251170458a188b220a55c647c6fc2ba89ace6b4c4570ae72062c40c0e03f695dc090fb9627aaed651032da2fdd0a3b74503e21f25f3d95f35)
(k 8 12 0x2c54db45e0655ca5295b68c06c08bc9f18abeee0803350d407ed54d60c35250d5bdd7ec07045575fd0d6940ccb82028279aaa996ac0e0c8eb030d03aba98a8a2289c81a3101e3624f3f9cba86216558bc0bdd5ff5411e6baf02ca568be56ab94883ad810d35cc4032b4adb7290b2b7553518b7bafd8a58138c5fa28355fd596bc09880e5b1a53902eb605d4beca20f9c14f184fa581ad0dc10f))
(k 8 13 0x18bae09620063362be021fdd40b055fc0b0507f19038a819b1015739531ac150750f396503ede181e5f2b55c01e3ee736215ce58c03e55c6736d29ca182f8fd8081e241b287d6c08ed0daae03e5146d02ab8f8d68080fe8becadb821e621643c1502c3f041fc7c6467bf02cffbe37883cd5573fca8085f02c3cce71f70f34cc10f0fe72378a2c1808fd86703db704296f99c512fb680db857dd0a8ca3a564e43c19267a4d61fd0c32bfa1bc5152adf1457f43cca52b9fce4d3078fd80ed9a9e85503a983c0fdb15cce0382a17cf43ec5b4178214cad0535f3b3356d3907c522ba5932ce0bf62aeda7a0b0125)))
(br 111
(br 175
(br 179
(k 7 13 0xf199f6d17f583d15070580799227e6ae3612079fcdd28d280be62f9c7bdf89a7b83c6c079d1a880abf895b9e13baaf620380e26007856fed01eb4f404eeec8571b2c5457d440a7e0c3648b0bdadebfe3ac2c1f9180a6a0e0394c54a25f1b7774c7385785ed6f0c43e136c9a8178dd881c58b681cc6b57cd040915d4c0b02d0421c2c3d5c6c03f7aaaf46a21aa8ad9a35f1f5)
(k 8 14 0x1041214f7402c1af583a0bd9025f0bf7aae12362610413b656883ed56aa816090cf2d93cbfd16b4346785988fe8160bc42cbf56af55c246c3c1c81f6c1c8feafd807032af62a60397cc079ccfe8dd5707afd8febd862378834fa50ab2da1a313ad545534d657ec2b97f8c76c7f5145403e12ae360d842ab8dc0840d882434092b82c6c3eb404ab81c01ec412ae1b7a15e44576d17c092f0be12ae1a3bd5c1c541fd037d607413741468d5c540b0fb131c1))
(br 165
(k 8 16 0x2fd6ac40b1d0ca3e86f396601c7fc7dcb3e700e3fe23a04071ff0d64f7e3ee43f386c28459101e143cc2bad88dda32115ac6cf5af980e5f1df5404d15dc0ed63f6ddad057071b3ac3a1b4fec4ed6ee0f6ac2f8fab683aee07b7351f120437c8458191ed6f0bd914ff380e9f233900ede01dbc8c43f380ede1b0a09f62ae6d03ddc258d858c86cd59dedc0e0c9485f436d358f01eee4f258276e1ddb45f059df3c49e8b8215)
(k 8 12 0x56e795a961635a3a1656832ad1b770bf4607150bf5bb2107da07426b73c2b46c17620743f5a12961deb5147d1f63d4a20ee7256858d80f8c858e87a7809a2c280e45049188a065b55fb46dc28e43e83add981074160659407ee0eb4208fdb28dbb8fa07c6c3ca29e1b6040dc7bbac22c7bb593fbb5a196063c0f70260407b8fdd6c18aa0d915b647b97f6deb47f64027adba0497cec80f10cd8a78a36307e45f2031c8a3031fbb1451535)))
(k 8 12 0x78141931064d403063230b053e819466acd6dd4c0d3284f30d329fc85635b70ca32c087826b5cb8280313d34ef2efa1dd6eca6a73861970c310b016ca1afa4a662062863bb58097b82832c08c43c00ef6040b310500fcf4a18599c16938992f9111935a500d4d090077a314f35f1941906a686a00ca7d2067a58c74bad89885be87e8056709c6402705f42f88fd8139e4b0f0b1b))))))
(br 100
(br 126
(br 180
(br 107
(br 84
(k 7 10 0x2787c4042a22c2f5b14f0249c795de1b48c36b027ad1f305878016b0547cc010b059f0364e15a031e2b63484f3ef316b27c9fe0d938176276be0165262279cc29310f03ccc2b11840b518b0101b4f690a29eedb139895831b13083e60e2b361d8ee4ec3279831bb0b41)
(k 8 14 0x6da4e67a137c2b56961002e613e7e586950be565a4640b25f231d50be6c4641f727f856b7d857c9c188798f427ff0b0cd82c8b3c2fe30cd97c8cbf9f280395a7f87a4e0c2569fe4e8fbcd8c232188733d208627fd3f77f929469184733d5addd7c827bb017762b1f11365f20c66d8f05fe73c01065a431bb7f8d02bbbad0c25601cf4bd456836fe2df5ab081e7b160058c2387b08cb4813cd7e4bfc643d015883e6c207ce6c1c556cbc40566c0c2ff0bfe1eb415001633861e54147c41f3054399ff6540215050610f1f3ad87590e687951cc2ccf1f300431bb6b8d9f00798f9ba856ff3606c7cc567a364ad049b0bb8d7318ea8c34d97c8fe273a5b11911))
(k 7 11 0xd25f082310f6b54404434e82cad5f0d2823d510f08286110c387039d151f3031199d03c42fcf90ec42eec0738d958b0f9b480f9e7c68cf1f35bad2e4160e67aa21fe6b46c7cc04728073a3e62a5e004412b1b08234958054400bbcc4d236151f307))
(br 165
(k 8 14 0x1aec5a46b078167415bbaf85f1b05fbd1f36106c1b45ca82c5100851bd1b1f34101b0f1f39d2f04e0a43c6816229a5447cc5f11a323a97c2eee76ac1b06d040d8085414009621ea1303e6268236d20e0bfe9e7760d8f98e7bb0434f305dda3af66c0ab6e9e673bb41172470105f77b92b450d5413086430e5ca8addc104ac2b2754dda7985f723562e6278e7dd8584e0f93080b0f91b36c221fa3e61e1847cc6b2c53e5f07cc3cc059c97ba19843f402c3c7cc6c35bbdc82c43f427d74303dd842eec140cb98063c87b014715ec9769f620051c411063fc6445951852c21a395bb8c26b08e13d195258ac1c2aac8bc9e451f3691d)
(br 175
(k 7 13 0x1f5a05007cf2d6af8be2184b4958508f9af805fa1e602bba15f0b02b50406c4139e80b0f0a80411d51a401ad6341551f351ab09d02dedc9d67b518f43da08de5800afd080f1adbb0b0be2d878e55115ad06ca37a3e65e1360b279a0a88589c84c7a41691b07)
(k 8 12 0x950f98ab95bb05fa10103b161046c3b97765083d2c575a039e74f0509f2a30ced2ee4458153c00f9ccf551d0f1f31725caf97e825adafaac0f1a0379ecb35ca836071f305a1bd2e49d0380a3a3e62a06c7aee33c3d4b8b0eb825d9f9581e2d6125097a1230c6f2c1b4b0f9978309eaf946ac56ca8cf2f13c8bf0567dda5835e092a23a5de868a54b0bdf2c011935b084811f5d84bb4b8b043471b07fe8ec39603f46177914ff51c65dc06828f98e86b1f30c3392f70f2268207cd7d4f46c8517dc04853bde84743791d0769))))
(br 102
(br 175
(br 166
(k 7 14 0x2c81fce50e743e436a1a7976291765e1604fb63b2f1f305da7cc84b6f382b4f94a8ea6fb0f923c42b59a547c53c2b270c347ebf8a0e3e427c898f88048f980f98f8e3af43d57e45ec789063e33a13cf8ff8fb804afa8c33ad297a7e3ee3e22f4bc9efc1f336f3c2813b7ecc8154f8f980493dc863b3992b590ff866d43ad)
(k 8 12 0x166d0ad1f3c3056777404d68e5ad2bb92ec438fb8eb533a05f5b3ada1621ea7f9ddd2b409d6eb5b4ad2bb91ce23a7c81e2062a178ac2b549ff815c79c7890c0eb51409d6c07cf0ea4fca77fdd0a1a9ad09c1eada2bb92f4870db73520f10b6da2b27ad2f1f95f056ba97c26741b0eb5a19e175b7656b9ce978bd276b47cf7407bd6809ad6db90f04339054ec320c87885ca1bca78180107bdc86417fdcb6804f0f743c00f6f74547cce52bad69))
(br 170
(k 8 13 0x7c6e414054171c5c82889f885e97af9f41fcff45eaa51f12e49c16fc285fc01075cebe45097c580273771bc4219dbba281493df83d4bf31978fcaf86d2f32caf4861e0bcf8c1eafb5a014c73e67298c191798fa223ef29f89fa8c6228bcc7dd3164bd6fc3ec6d3082297adcbf835cf9525eabf95903ee7eaafb2a4bd4a42f56d5f0a4290c8bd5bedf45f8a81f3391e86d73060a860609e6151f3056ee94d92b684ad27992c4f30a8f98784e0f501827bd2f1f95f5b)
(k 8 13 0x5caf8a4694707b3ca7a74bd3b0d23e62a509b42c9329fafa3e7060bce2f4a4151e5a51c3ad086b36d0dc8b92b368dd3fd088f98a82c282a5c8781230c7cc55f4509b43e7060f98a8287637cec33d847704241f3150ee72599ddcb481803c9fb716107869e0f16b9513cce337d8d2124f5e8c35b5ea2c3ee52c016640507bb1144f0512cee01a7b4dc95804cedd9423abb84e34f290c26e5b6b40d8788ed201a8df4538d2560e1f3152741b4eee8d20e03e65f72754879f4753cc6b2386b7d1b6eebe0d7420b3f0a1dc6c790176d7cec3ed08569e6114adde74053e8be6b3f8a7b80a35bef087d3fd083d7f4e9ad3cc9d77dbadb931)))
(br 90
(br 180
(k 8 12 0x2507e534e4e855d4055fc3130c54fe9d7c0569cfd5a0c5e47e5377560792f585990148aa2e1ce840e1b9821208249408aae18a83081888f21395c2b48f986cdb8798e60f302206139fcfc542294bc92879d9044f22f9006527e2b874fba158c41e6670556d2264acf22a0629e6152b2701e686091cc2a30c1676825f21cf0c7a3989e6622798addbf89e61d8a82a0f5ff404be43b15a9e61d8af0b6cac1c83edcc621579272913cc398a93cdfca52966424d51765fa5926d0ec4a50d206ff3200c569cbe44474bb0581e20bee607333a2640ae1b08f9ee818d3ec3d2f1271f3516d)
(k 8 14 0x81151d0ce5e65e97b623ef5600487ba97c7cd4f5630c7cc6254b9ee81f315398a945311d2900fb98d3af8a1bd2841f359691286ba131dd3f081a16a82b4e0f926415a7a91a5877469056041f3279988e888d2088a86925142be0f3498bc94250a8c0b6847dd11c7453ee83e6bf50ee5825204fa7e21f4c44a81db2f9bf074ac9c10abf4e625da9e5c1f8d0964a13129d3217cb6208273c7cd649774fc0a7251f9a9dd17c740febf8f4e50942622f92ee9f8059fd5820e58947cf740fce096adfe20b2c15e1bf0fc4ac749ca4026ee5c1603d5d4bf3a00263251f31f68774009ac13422860428694f4b141251f3516dad))
(br 84
(br 180
(br 118
(k 6 9 0x1dc0582504bb08a0772ff3217d3a3e605ddb0976188582a2fb981ebf98ddce84f012298c1fd682a0631b109e0a055140e66e6ac22b0a743493b0c7cc3fec8459909b9dd)
(br 166
(k 7 11 0x1599ddc2b1dc05a404cc40385b9ca85d9cf442c36cc7459c06ac131726fdfa845b9d169794097d81acf405ce0c173ba07132b04de4ad1143fb3cfdea85cbfb387a8092809c3d5865ee0747ce7c6197aa6d3e7ee33ed9fe8022b08b72cefe187ba1d1f31115)
(br 190
(k 8 11 0x1882b4ff410065f22b9b3f94e1aeb4745599cc415678c4fedf23983e6627eaf201d3f3289887d800ed8ed6959385cb76654e825680d4ebe29c3ec618f981853a0bcb980f99587d80b7fd7781988575aa2015799d179d38315683dd80ab3818aee5fc00dfe644230c7cc20c94aee7743edd83815031b2313b411d2f92f50fe5ca5c587ccbb0b0b7bb7f0704ebe2e43f2252702a7786820569cd9b97fdd3f)
(k 8 11 0xfb0736b0f9ee83b5f03ecbcc76041ac6b591f32f3ad1a409879dc8b15986c63721f3dd01f63ddb1d2b3440b23c47ceb43482ccf1f359030175adf2ed1c690a81f33f7ad055768fc61a469013e8540d5ab20e61ab46b4709c6901a3e88736b1875a3e6b3ba7e20803691f46c87dc08fa07c647da047d03d14b27dba07144b11d1ccd3ba3483818f9801d3dc0da40fb1ab364d97c8bd40f8c0db48363a13ccc44f6907d12b11))))
(br 162
(k 8 14 0x2b08e96593f01e7d0f935ea4b93f143b6671593949722b0a1d52e75ca42d6ecbed0766ce50906c27183b3f655ae43d483c34f95051840509e0b56419071a02d980d0b682b8d07d0f903ea564b90ac82450ac3cfc4e64e522e7745cca82c3e7567e172031a558ab018d5f2ed721eda01dbf85dd83a9e3560ce5f777271765f69f720f98a829882b8d07cc0bf1e2063e6b27e2f8be7e375040decaf9394800bfb6c2bcf0f907cd3c59b387cc27d995f7c82bb30f501f0c2cd9e7d7dc14b12c73c9f2fc7882a76da4a2cc741ea0b96fb5f3e87c80f52598228f9ee8772c9ca4a127d8430cf986a1cbdd6d81)
(k 8 14 0xf9be8a82a23ee83fbc93e8e72b23c88956dad237f747d1f4bd4a6f4a10536a7d2fb05f89de9f6860c34a789e3e62a0a14e4f4523472e61c93da5e4010543e41c8aa7829280ae72288a3fafa87caa40501405bf5d2287312878148a50942df6fa1f23ed493e74451f6a49e76156fb42029147cd84c458afa6c3fce87c8c353ce88a77520e83a3e60b033bfce87c8729e5ea095061f22cce53c83619f0507cc1633f739630a581b30cf997363e7ba27c7cc744461162a12f5284fe619fdd6d81)))
(br 60
(k 8 14 0xdd7f91f303aed928f982b2647cc94bc004947ceaf34b56e89fb51d07cead842b07ceac7f0017f95f3f85d856ff2b6be15bfc697883e73e5e7a094bd8e057749d2f9904ad72f0942f4f9a8f98ad64fc5b5e86b325a87f3520ef774fc2f8f985f1f3bf106c3ba07e43e62b3d2d584749ca415038745d85d59564a82b352f91381c3a0042eae653f40947cc573212b5c251f39f590175615dc8d64b15cb8177b67a5e4e4f258d051727a9d2882e43c4bc17878eecfac8754113a94529e978b1d6cc34f84ab9cd01e24fb4fdc80f5b9ab05e2cf359722f37f94109c0f54fb178d2a89e8a5752e7740f5ab9d8d6d)
(k 8 14 0x2541b61014056715564f415d986d595525057665519cdf64f19d86565c0db086da9309ca4e7a2e4ac8d2ab95b65d020acce4e18794e5316d7f33f128502509286ddb1b45dea9023692bfced87e6dcf418d1b43c252544b1f20a19cac04d89848d5dd0b68018d2f83c0a62813f10da1e2cd9c1459a559e5cbd2cd9c947fc7dc25cbd140f992b485615c69a43397af8812047cc56678de3270ac0f310b23e64a7e2c4041a43e6c4c21e91b77432e07ccf53a5da09140a21f27a3e61e62dab609f6b63e62b338ab593f01527eca8ae641ea0c0471bf8ab38283f8fc7aa39d1773aabaa274bc6c43382b3e3e6bb616d35))))))
(br 95
(br 180
(br 114
(br 109
(k 7 11 0x432b009cf4f704c3cc2c02bc8058f1960c759f8620a4a02920c506253f02dd8058fb1e122d651280220a1801412d311f3044130888e0fcc84d67e11c10905f60549b500a020095928421f307f53f3212b2d69)
(k 8 12 0xe14110e6d440082994430fc010525490e9080092a084751084821eca021ef0187b29829efa77aff4108eac81d0f471df829ed2121ac244d9880f25691f3013776a024049fea182809b48481e64a7e1363e63484e08871e0043dc052b8303c5f51809293a4ab8618273d3dc1e62d427438f05527027af660c60bc8b13f0f1d67e364a49c0a024a923a40532cda184f0109026f20be1e7d623d7c9c3156823b282024b4e029c10f01e2078a7b8840496b409137524d8fd8090a66c4cfa0616cf87b2820a19ff80be44d0497ac0096cd954c47cc26dd4131e04cc7043057cc1d7314b0fb1e3ee0a780fd2097426623ac270941ad25bb0b))
(br 90
(k 8 12 0x568987b2aec2784eae5a908fb483d4f30093b6509e626d23e69ddd0d2a63497c9362f92109b4f5108dd4f510f7b484829cd9880a50e6cbe413769e617c93e432701feb08be43cd0c138f8be4312d639b024842c0d256ca3496cd8693196986211fe107262bb0c4ca765a92c439b3bc25a49ddc74349383ad041f9b0f07da594849b13669652101f0fad18aec9f1f9b546f03c7d7c04c10f2b260a78fb493bb810cff55f621cfb2cd84780b28868f15b0cb3610abe5073ced02b1f92a80ec8f93858eb4d9b207cfac0940da66dd415bd67e61fd8709e11f13656094c4a427c06b4013cb486912dbf68f9384e093f5749)
(br 84
(br 109
(k 7 11 0xaed208edf29f4ff01f3311db7ccdb289f3fb2b9f800f6cd802d053fc691dcdb7cb280ef6cdcfb386726d244ff059f00b478b1a7f9f8b6d42ed3fd5d3600f9a3a7fa081ea059b6f96509b63692d210d2561f309f761de623e60a11cada67c29b7c82c14cc5be428a7d8d74fb533fd1f39b0472b69012ca09b483f13311f34111)
(k 8 12 0x1a66c123e626c7ce741867736160059be91f309c2c8404a7c349fc4de8ec39b1f302394b79989365f216223a2b89f1f32cd83fb3f0aede2b8799384ad44d9fe8125707aa6dbe401ea1f363e6ca0a4c4313497980a6ab78bcdbe41ea2bba4178af84d69390a4832cfcd812414d803059f3fd04f39b650129fe2113cc00f6bbcd82b7c8ef3bc7424184066c3a9e60b069ad3b43e1f9bb4167fa407eb57c2476b7c9de1ea9f9b772767))
(br 126
(k 6 10 0x7e6023b18a09085f50263e67e6420d73641213d6907044740480e024b69058031657cc7ee3e31104091fad0be04a0d680826cbc43d6c4e9883f9407ac8133b6fd99651f32f)
(br 156
(k 8 14 0x4c8789760253cc03dd9e023e0fb297b4b380fec1c250b4901c461c1393616923483e2493ae404bc4f3070f100105990251e84b523e1e620ba80b8fd2b8691f2f1b52ed3ce6c49146573b808d9eb41b70d79a53b0a5853f597893cc16aa4ecf3e13e1692070010b46a4da834ccb282b04a922be19f2b8f97b18692f1a52cd629c1f692f2b04e5e07cbe340fc2404f59380aba4807dbe414ca9fe264144f3659b0078f050ff4576f91fe129c9f8505f3f1fa074f54edf222096a412b7b8256f76fd04adee12b7e97f848df13164946936495bdc02d9805bb6f72ff00428c04bcee92a73128db24f3a9b719425054b27676f)
(k 8 13 0x13ece903c7e9c25e2920fa541e938fb8f9978e10707cbce103cf81f32f410f10275b4fb0be6484012d242ca5a8841400292121f32f03e7d60977276716a0e328ca1949f3f73c15ed8fc01051a595fe412801eb03b49584f30f0fc0fb7e9038f98f97b18ae056027e5e0ae12920bc56c0524a0292ae4215cac8301efc62b057c6024a922352c25091f32f001eb2f20ddc2097892ae12ce4e0ae129207015a493ab90804b481d692ff4aa4800b4ab9585d0f548fdc5710ed36fd20715c247ccbc2ba7f8bc1fcdd5ae5e0080a3e6ee4ece3e13eee4f83a48012703809272f67b56f))))))
(br 170
(br 156
(k 8 13 0x488462f6505e4a22338cf0a6c9be44bb0268444091561409e7420ed65da873e44bb1b20e55a111412845f85808677717e02164e048d93f113cd549e1413cc1e84466e342b5079e163287ddc15524ceef72067acc893e3e16924a0581667acc884f8592d245e3e016829f2f11bb0f07c625d1743e7212c2e47dd9ddc3c622e4e53c045d4e97fc46cb8dd9d5d7b0f63e0342179242a8aa02092f142020ece1250626bb10a261f1c80859282885270f81384e1f109dbd4052c7c4b052509625879c974071fbb19c4b04ade5f0a124644e19c1c4280a5cf8f885092141c1417425ec2f4b11a157)
(br 162
(k 8 12 0x2a85ebf0900225bf2903e60233c2c978c9c2915213cf3f684fc4e343cf1420ed722244a419d2f8ccb2912c52ff2b66f0338f80827673b770cf96162d896c65e3f2be03b771fb2900b17e8864052c0b2509e6020f99480b495d81676548f9e781f2f1243aa4c88592a087613808551d0aa3e61287c05242c0d0f97cf87800d08658581c7ed3d24b91d8074f3a14b0524883a4e1232b500c1ea0525e66f09e10d1f37d2c412830f8a99d00f0413824347ec194b2501250c7e40c5e0cf08f867e301f4b6f2f273845ae390c0c492f0da10bc21a48be7c08d6f8c4b2f2738443030091f6f2f0d1f357)
(br 114
(k 8 13 0x2fcdf3e9b052d442c7b78ea86fa23c0c47a6c4c09c182b2819215fd4bcc27c18fb84f836f04dd20f5437d09044499b0443108da89b9108a1be93613f8f7f6a1371e768326ca111bf43050718c188be49c2208af818e44a72f10eec97ccdc680225f2263e6ca1e16a1a5e600dd56ac60fed8f1e069798225f286fa4d876250c72ff3b8f41a1a14179e396ac61844435e84d71f38f41894ed0efc142c831280c2167ff6a6376072520a63d0c29b5311f3019318f0443ec10c4cba7606138be4050985a157)
(k 8 14 0xc431010bc479db2b647e46f138446fe106f8f4ff02dc64e0f9f08ee1eabe0772f38f07a938efc25eefa0312f38f4917ab8b93b5eb644f9380b3b1798471c088fbc389f2f0ce9f5d4f36f05022de02c27178df8663c1ea09efc171df408f67bb78293a480f9b3dc9dbcbd5e142bd0824019b13cf7413cc3cc4ca2d42c9e6fa3a0bd9b0b9132a48651945cf580cf87862ae022ca5c8329e6638efa18f1c2287050d01a1e038a4bf5d3104f89e7363e626390f6500f56a87dd454f3626c067c0726c0f3f6a4f80b9fc72b86807a110626396511050920a1903e73a0f98e9764b0f983888292fc171c05110d7d4303))))
(br 165
(br 124
(k 7 11 0x306843c918f980b508a23e6460280a290d49030dd8591801e3868f2ad294902329911f83e0a19222d86805ddf697805432b6441c508c8308fd9ff8761ee163ad5b820ec0aad290f39de47cc8ed45d91a6c005268c01078f9db82785004152c1da8407c78f99195a0068dbcb64a8791f313cf492907e4648da9da1e608c1fa0a860e4a0f9b7412eefb4bb0d2f177daad074f3)
(br 152
(k 7 11 0xdd08403111d0563a2b6d525dc01faea4f2fb25dd8552d25d0812f041e1ee760783396610d1110cd88524b0f72dbb1d0642907ea3d0c00d6866d5242c488bb478291da93a3b00a3f32ebded6b463234302c13cc052c56d209f521f990ca83bb34ba12d07)
(br 159
(k 7 9 0xb50f25a3a0ac8c849e6004947b4f3023f3b7cf868aa4b0aadee47cb0f996978b92e4bcd9670ef6825f39386858cd95474b5dc4d9fe84c00929769e7da0090d6a461fd456430ac8ce46535a54791f3132d07)
(br 166
(k 8 13 0x1863cba03a871165e717caa9d1d8009392ae41556402dee0b39f396f474f38502c17ce8ecde115f0258f1b32181f13911dbd42fb36304411e1879fe70d094eb4d9096a0e10e3c85250b2301567c1d3ceecb700b9f39255c80f68a10d602ef7236cac0b0f0867fa05ed843076f012503b760381a52029e75a0389f04504bf2c070bf2c076b952ed2c208424da191dd81e74a6eec742c3ad1c4c1d79034222f096d64610463438a5bed3f4f60e02045edb6b7178290b230f1f32d)
(k 8 13 0x1d76a9213b3bb808c649d6c2c43968bbb7478ed96cbc3388c5a4e8705a3a32221fe42d6f2f064440b42c22bea520b4bca95d825cf5f50b07cc455417c9242cee2849e614f6e564b5a2d2feb19e4a00f913012d1f30265211bcd083a08520a51c040554f3bb6f5ed2b0a41d27c84652dd2dbd9b01a9204d8ea7896a3eec2b4a48c0f34d954ad2949250b16e5ba1c7867b73b0472d7b33926e5dc33dc85db72a81ee05af62f95dbabc49c76ed3cc5aa485ae79b016a7885a4a16460327fa1692125dd7c11a3cd9482f2d0468eba1665aca4f88c27eccbc9b1d2d47e705f274f3124be424c97c13d9cf84f39fe92fadb70649e62d11c5a4f3b702d0b2325551f30f)))))
(br 159
(k 8 11 0x1256dd042006166ec4ef3a84a4ab8552d259ec04e3e03dace00f7090f00d6a486f85000cfc28ff6804babae1ce901ad2b2f0040b6cc05ec2d9501f10a5f6603daad6704c855680a4812c100939951667609879705a3e25c3cd5a2d3fd2b5db0e168ad0f95f50bc7dc3923b3012b070e59e790bf6a6ddc10195f50f915a06eeb7e93817cf9c148de44c2f8f84f7a6ebccb8031905b1f2f2d026120ae3e924212fa413092fad0f1f3)
(br 166
(k 8 13 0x1f36f270ae53ce07ede12070f6260117c034e1646001272f1f32d000a4c2893ce1a002ae922fef576010b037a0afc4c047cc8c2f0bdec2088eec0216008f996d0801ea1ee12925b84f3592a898f98796605a485204f5524177e20d254e964398c14a7c8d383b33fd2fc8520eccff76c234e7a4b34f309e15bc07a9c83e47c7cc045946ae417c6dd883870f9aec3c024bc0f772e007a8f9d9c1a14fcc571663ee7493979e82c0be74420f98f67ef541ea7202575a2559cb213ab25eb90125e4785a4878f6248923ff0e04ed4ae4f9790a1f03e5e4ece41a3c2dbd40f52cbc1f98f4bc0ece04e845e6eaba495a8f0bb301ed)
(br 124
(k 7 11 0x2920f88c04f187d243fb40130a921a1ce5292477a3380485944042093a77743a9392c91438a36e4be904978f98091f60867bac397ea4216fc4ef4678f986f273fa83c4243c0788f8214bcae461c09191ab220d290fcca204af8d585a3270149ad)
(k 8 12 0x1b20647f44e03ba1230b29bd063230b07d5216e1c1f3631fd004015b0acec631f272fad00c82e843e65b7a0632f2d29c8ef40b0042d5b1230e0f9b18f97d6af87396de8020ac9c00e787d242c2b2a820c7e5bcafac0f103c49c24bc0a405240a4bc4b30f5011f307ad418d01f3e72903e5eb909feb1f19fc626c647c2d27b40183e61f23e1547cc1547ccffefea0f14900f997f89d67cede0c63f3d2eb258f97cf80f95827eb492f0523fd0fa485813eb30f3c73a3e5fd467849567fc840f105b6a46162f1f341ad0f)))))))
(br 90
(br 170
(br 114
(k 7 12 0x3ec295a0f290921e50875f594251f54c7da105462d5588e888114d8249b1f35103f431d48621fa76bb1d4f30cb2703e66ff16e3cf24e520c4a6a11f3115157053511f311e73128782925514909e61fa04a48e814d6a79896ec288f986207e9d8e88231bb611364dc889bbf272920c9e6cac620c9b25510ca2f99b094440cf22f84e7488a8811431d8fa70b)
(br 107
(k 8 12 0x15e1355620614aea43030d0ce6a1ed241fb6207eb094a4793df4342458987c2060d01fa4f7d090197a58ea4009887e81cd831cdd48621fa761889e76aa85263360684dda7980ed7d8d3cc1209e75aed0f04e38279e3c884f30f65cb17f5a17d2c12bbed0ceca6a4e3283e731889e6ca06ed9b7701ccc43cd249e6ca26c0c7c0538e39888187e8620f8080f031ab9a481fed188290fe38e92f91103bbb10c463d483f4ec31bb61045c74d81a3c031fa70b)
(br 111
(br 97
(k 7 11 0x139a8be10d7ca219544be66c0c2a806e6250f0eada09036acb981bb47eec2b928c7a52b8fa8d880fdd8650faf808020fb98da5e2a20601e3f76145b42ca284a1e3e03dac60c43d0a7905fc72905301cf36d030d)
(k 8 12 0x2c40d1a8ab7431835ccb501a8613daaf8088600da95a73750f0034500dcc36eddca1025f68182a013b687847e745093a8812c2938fdc04c7cc0262858f3c812025d3c2b21bec7fa8652061aae15fb462651d401a361ea80100497b45d0574c45418943e0206c60a94ceb6208b8e87eb1db77421d6be03aa1ab1da93612f48cf0afab5b96384d49c7cc138e62baa15c0d8e8c73006e63e229cc542095eb4006855fb496c544c71f56c18979a163cf230c651f931c868abe00878c60574ccf3014357030d6d))
(br 113
(k 7 11 0x1364d9ac12da0053f2da74b58255e8453928822553012ca04d6d08f98a56b18653031f3086d6006ff86019f54c7cdb43431b841fed9b1da5317a844c6009d725f68ff0d0ab81d40f0dfc1204aeaa63b47dfc1342da29cd55a3295c5d28875c37f6d14ba62197a94c755111186a1a709031f39d)
(k 8 12 0xda91f30e16b5fa10c2d609bb00903bb002bb08606179c78f9afbb807a856e3cf22ec3c21af88657532f30a6ae14d0d7f4c5d94d0c040e741e9a87fe0901f5725b10315d1a7315d1b821155a4ab5012c674a5045ed571f5ab591a768344bf6b7873b1cb5709a1062858f0a64e52c79e4d4455088a22d097c87a2f12871c03d647eeb6af975a0a84a128c42a8a7fe027a4a62993ee6d3c026b63684c70558c1f7318b5ad5bcb57031f3516d)))))
(br 175
(br 111
(br 118
(k 7 10 0x55156c4c66a3c80f36aa2808ed511da8a02b6cf0315dd6d5588061a15cd5aab100c3454511468451a8ea863d295d46c4030d01ad1da8a02a0637984fb4058c008a82c03faae2a06058061af6ab80a8d8801a880d08069ff10c7e403a50156303570d1f)
(k 8 12 0x1eeadd013d2a6d461452d68d47c1582a4f03690d210310f085043fb1af9482a3b5147f00b1a857c7c0ac2815a705484a44f8a8eba75f1f670040fba878524d8425f00e6f8422aacf8f8aced587f50a8f54752119e0600eb644018507797a989a97e2f5ad29284b1011f9d0109593c28ad2b3c8fc28cc4d415ead693949461cd5a4e423ea2024543e00c28090107c540c14df80f1503ad0d5704207f61ec4ad0d750bd5b3f9486cf6808f97a18ab4069c3a43fa878e079386af8ada71377a078063c56ce94d9d29baf926e3c73c91069fe8017306ae71e0fd1f510b))
(br 113
(k 7 13 0x2a22bea6085a70c7cca7284da121a54e1d4bd43e4212410543e04d6882209f997d8d2ea0563ed226a63e6a256857bda10858607c855cc36d73021db5e83eb45501d445fcbe4456f14dd39a81e1a07e44567888b4e3f521083eb6265d4ab2f7593503151f39d)
(br 112
(k 8 13 0x3afa45415411d5761214815037ff0563d7c048782b46202a63e61fd3af8b14cc68a7350526a260b63554c4368045559031b5861b406c47fb420d88299131d4e2fcc9f841b16dbfadbb0b15a1487dcc3c5315a025e8f98ad01a17f5f0ae010317c7f35a70c4304c4aa522a8f9a8292f907ad680bdc7e1c305fd6664d44f8bd70c5eeea23dfd7c2c57cbf41f571742fdd88f9aa9818f98a80a634c42540d6454d43681f6835290b51a1cc2c7a1e469a81aa85712c04358d030d32feca9ec0c543500a843555ed1f02991bf162825f6dadbb9d)
(k 7 10 0x2b55d4c2b97eb43d6742c6b40401ab8345680d08480a8720362ae2b40686740f9a802278631f5715030af6a5f14bca07c0d5c541397c03573d04faab14101ad1f3510630314101b126c00f488d38f9a885aba801b1511f317a07980af97a7495a1e602a34e0d42989a098bb414c88fc42c702741292badbb0b23))))
(br 112
(br 107
(k 8 14 0x5fbf8552ffe1000dff0c688d7f55ad1e4ed7f05fe6a5f21d67c759b1a4faa62a97e4dafecd7445520a6c5e617cc583e70e5fefe0622007b4edad26c3facda46a5ea1798749a979bf8259abf963365f222070a3c87d01e827d270fb8e469f49f86feb43fbc85b8f176deeef792726c3d7f07afe5f2226a2fc3cfa1d89255452ecf26a5ea29976fe2206520f99cc037d08fda03691a4431362710bb93cd9c177e4b00c7939098f99ab2816691a47ccbb2ed5452652ff07cc16261cc1f30f3b70e91f35f0fd0352922d1d3ceefbc23b4de841353e8011f30f302ce7522f87e846aa835417d4f3046fe3fcc83555053aefb621776044ffcee13c46c41f37f69032d)
(k 8 13 0xd404f542fe770ed2701c2822bf8183f819f8afe4413272902a6a3987b2a4b385f3d2ec15afe1e3e6ea759fd7d26d4750ca921fd243fa480d3af82fc6b9873b1491d42440fa54c553f8d7e963a98526d052fa8d2f12f99934ce76282154966a14bed3dd858b5368bbef0be4f444a439ae83e672ca5d844cbda17eec353297f94209eff1b77debd2d2ec6a13ceec3c015f9047f5f0ed7f9108ab8e639dd8783e608b999e0087ec4f3b77f1e56623766aba6d87f5f010bfc55140a45f4b0b0fe522988a79dd95342fa0608d01f0ac91a571f4be4a90329910526ae17687d29036509f76291c2be02dd6dad9d))
(br 133
(k 7 11 0x525d0f99181ed7496fb3bba17e66c1605af88b5200d141597fbbc066a1e619422328066edd4c4d82cbe26dd47f5fb70f3299961a888ca1abf90a6cf47cc236c66c237bc0737c21f444234ac0c2b1f46a53df3600752fa58c6803290f0b2f9029956882d95d79b08bf93616878032d7dcbbb1d)
(br 126
(k 7 10 0xa60f985b746b17e6c45fe93845f0fd17da43cc6953099692f708ed2825f00f3694710abf474fb085d56cb4bfcd81ad7c3f47cc6decb493bb95258876be0ec3ccc3361fa3fb2c031f72ec44de7b081ffcd9a852037d63bb0b1d)
(br 161
(k 6 9 0x557f69047d111f5da444742b5bc9c9b01bd69b3fd1146ade4208a6b3a36851eab794a8803ad0d57491f3)
(k 8 14 0x3a0beb2531d110520786a4ab839a88e61e92195cc742c50ce8ca92da3291c650aef265074443ec8dda1599436b28ca5ff3e078cb3e64b83e61e5ffde03aa63e6359b40b654913351bb3a1d07cd4c044ca163a1faa11941a03405b5240c0eb28531d1103aa8c8feb030d495707dbba705f2fb29196e60fd0f319653763a1cd643ad5c51c7030d1cc009acdb2856cb2b6f4261f53f45fd35568194a485806afa4875dc00d633a0b1016fb030d496dc14307e02d243405a88be2ec02fe00b5f582d25b40c018fd6405a4868039d285441d60383c20186a4b6d681a87dc70d176fe42921f58c2edfc9c84742c2fce82d87afa483d491a8ebb9420098d24030d6d29b5)))))))
(br 85
(br 165
(br 119
(br 106
(k 7 11 0x27442aaa093a0024ada835a1072cb409606024eaf8855502fcfacc0b6a0f6855e30a8b36d01056a99d5f056aa03e405b506b5140ae358c6d2658c4ff0ce3f7023680cff68965a0a3688d2d958013d4eb6b1836a297f8da4ade1651425748ceda03da2d35)
(k 8 12 0x6b950460a219ad3a6ace11754be1c897810d72e258fe75405159ddc07fb1350568ac74a86364040a4ea2845ad6f00320f6a2c8881451aa8a820016f940eaa2cea1b383bc9c0170ea8023ffc167d680200ea857821aa034a40a08fdf6a2a8b684503d4d435ed9d458245140544450d4bb2f71fb1fca445598a40f6950cd40675b401045e921e940f51b57f400a2f4801b1114bde94d50c91ed08b235b3a9202829052721b40515be50cd427028026a1660f9d501454167ab))
(br 143
(k 8 12 0x5a82ea5f2f07b2d8f6738d41752fd5858ae6f489aa61430aec21a058da54afd68b41b4bb03daae13dd49e61b58eb4632fb987b45a0a5e17ec427ea97b95a27dfcd59c06a3f69efeda06afebe073db0324494be436d4bfba85d5ce8d604f6d9d2f797157624e9cf78541c0d51ab79f48f689e7d2755c3406b681c658f606ea29dfd7c2c06ab80d6d5fd01cac18cbf3adb4b82861503c4872e80b4b3a000cecf828f885f0be901694d43f0d40c354680417b4012f84f9d7d004012727828ce0b35adab49)
(br 161
(k 7 11 0x1451460ce87202008285d2b29429306dc0256ffe4eed8ad007a4a56d5c6095a1402275b76c0fda8852ae2a97ada29287a3f834a2196dcbe740074b824a05070d456ab8d4ff40e43e754352f9a97af6c56ab8466ab6004721f27395ce7149aefa829ad0a2026a561151ca30a1448c4535a56f491f3)
(k 8 12 0x2d3b843468591405d5d0ce91eab2f4079ce9592a481592a48398869129490baba7284a75f9715742205b42549274d7420bdd44b4f52204bdc522b1b4a5082564a9212d38be79158e55a3e66a26c860f9dac0a285279254ac49a126cda3e6af82a253924250f9a9c0d43cc0c4552e0876879b7880f36f1ad0296f10f3450d44e0f3d9250910f306a3fd2a1517040c14b78abe5b25693e59e21fe9dbc42c96ad257c2b6ac4ada02c969c2d03ea1f24f07b4ede20f6b472be64a3e61380ddb8f100e1e67fa03b78451fb32e086f735e81e6c1032c41eac451179445b125495101))))
(br 114
(k 7 12 0x2c56da83280aea79a8b581620df4a9ad1284f36107e84b5b4200e8609357314c5539e18aa88f98430954212a20a1091f35107043730f3009424d81e7520125510ba70a7250b01a072b9298e29d7e66c0e06abe0a8801e6fe8616be0a40e7483cc2d0d44041cd441c5524285aed42851414099b67b9)
(br 102
(k 7 10 0xbb1ff2f387116bade1b50c157f2ec0f9ce924567c0c28847c296d3eedb40921a4be82a01017d6a8a78922a3e6125468420d0a9efa248679d0315bb572749d2f012d6a8a747cc1bc2674ef76da1dcab0610e740c1acbf45e65b55ad00c32b78486f16f2785495f)
(br 156
(k 7 12 0x31928c24ed080241284a19f05b9670973d12856ec1c13ce757c48b3a8a9c33a28042759e7c146d284a16f48b3a08cb915fb902d2e0de8ba25cc287d2c571b4b2834525114541b6758c33ced0a9d76ecbc2fce8271b50c07c3cc05773e1600a6c1c3c400d095c4f8083b382b8f8194a5dae615bc33a16364404a1e602be106eabb7617d65762a07881f635fb99f2f49)
(k 8 12 0x296741e2920f994c13c14e4fb760f9a88384ebb99754390728450829c915859c5c972c2ce058659d6d33a482a5754c7cc398f9a8801b6b983fb27b99c9f6ec1cd41b4ae0e1e25c8bb7d2b83da807cb01fd5a106d41451b4d5840e8604f4245412857e459c1249c3c45ea32cfc4bcc575b00200878a489201c561c7ccd41f3328161aa7c4e3e63e0aea23e6bb5cb6b18144ea4f1a8228803726a28abb78518d7299c0057ec63e2e503f42ce1b58c757f67c6a08a12f313afe1f635f912fad)))))
(br 102
(br 166
(k 8 13 0x254de0b9111f7b34aa186d07c43dca459095bb09e60e023fe36a18f8d9d6807dcb5642d03dcbcd3f47fc36c7acd0c0c1731e36636cf8f8964b9110740f8cab7e83e26fda50b31e1ee1dee40125b32f3045be145d054941288d28731d00fd4fd1d1f3172234a1a47493c2be61643c855d1b50a1fba22ee5c1d3687cc543dc3f8a7c228572227e7ae5212a5c0fd104784158e82d1d1f303e61fa8516e890a09654b997396fd03b2e1ee7e603bd2530aee44695bd4368f8973322e5b50cb911b3e7)
(k 8 14 0x2cd9cff396cac1d248aa035b85c9ff80dbed3e0366a7ad06d4303810155b2b0bcda368a86d5b2bad214430381a516c521734b3a061e88692ca4e8ec4f31247cd6e0416d247cc52ad9783ad7c7cd25b46d0aa1ee12d9a485d6878156110bcecad214b5b725c8882b210e925dc2ceb50d6a162c83f4f35aad801a7d9fb8922b591fca50ce707e9e6b55b211af8416a58bb032b11071243d1bc7b6211b96d7d))
(br 126
(k 7 12 0x149cc3e6020b9b7994eec2c0f1f39d026c16ec2c151f39d2f6e802c3f4042a3e66e856741c0f985d97fa56b435654ff1775a65910b03e6e14d89de54b5f2ec2cbc0b176166a05d6805cab1c040763ac80b618d2182da84b2ff1480c3866d4b3a01cad04d40f9ce94a074305111d)
(br 156
(k 7 11 0x63a185a481c0b0020a3185a484e926ec141ed425aec1add858e8219add835ce82bd850a1b58d23abb4b1765da19a9a4ac1c445a8659d2f54b00b6a05ff5b221d66a020a659d4901ad3a48923a02248743c85044d4911fd692a1397f8d416ec2eac4cb288d3293b66961ea2743d8b4b11f3a565a83c525bc0febf0b1a13a9206ae07576162b11912f)
(br 162
(k 8 13 0x3fa49721f9eb184f3e91fd247fb9911b45db695c1c3c40d41c571f4afcf2200a9e60ec642488fd4a5705ebd21582a3e6c6758ee457cbc9f01e95cf37c880066fe72ff4ac8879947ceae740e8ca5e9e60f594db5603d2407ba9781d5d97a79815dbec0c5e00e34fc58c1b57c05761b67cae8d0fe7ab9109224af874368820afe3fbbab430b0b322cb0911dbb172fa960c23d1d0f1f301e7d91492ff0a4434695c16542edac1c0701c070f76f0bb050743496db5)
(k 7 11 0x70e8bb070ea7e824d5828225582a284bab28445f402d583e62ec2c1d1f32ff1588a7e812e85f4467ce742c43e73a3a57c3abb0bab00ea58ac45f41cec14f7616921d035cfb687887e5db6da83a3f87980eed9582a3e6a60767ca51309d2b8f7dbb11070651f30152674249fd892be01406923a02853ae81815fca73fbb0bab35)))))))))))))
(br 133
(br 159
(br 119
(br 160
(k 8 13 0xe212c7dbc445d5600a1ea4acf8db383d51000c4ef414841d8067e21da7ba09bc445c01143c64af680c443e0082b3c9804e8818009c83b131ce8818b80100544e406220967208a6c4c0400b8976308fcc04e401de871df013c898b809936705230093f10a883fc700a423f091131a043c64e05134b17234031f1fa6d69420bba5395b1af08fcf21f0a1133f70ecfc0b69a8f9e2dcaf1d681f096732b5a1c484a23adeddc6797b81f7b0044fac24d41452848611715a3644c984e39261871c6c4479318f263595783f26422f8767e254ec2413f1dd45999774d030d)
(br 104
(k 8 12 0x10523034df4361034cade120d5e40250c090d3505197b405035790284868308482918615538d97b49dc41c424344b189c58bda0245e309387a8cade0049d0c219becb52f7265fd42434d46c854d0049e9a88834048780945151c29fbf01024393d045e30fb38745bc44090d4701a4f50084922a21e802365e3e00796510f888c53d2f0f672768f8aa6a03d4e4ea7612ca32c45362f034010d834138f815db396535090593)
(br 153
(k 7 10 0x4992622512315a00b8a882200496b536ac128024bafad08420aa88b1f015f1446e4cbc164bebc28888d86b3f0f58aee2f4d0bc49a7ee38ee06ec4bd8eb201bebb12f111f0351b1280d6810ee25e7a1bc5050d)
(br 83
(k 8 12 0x2bc04d79d80daf498e208436bd8410c36bce2120a062188fb8bc9d086279ed00d091b0ec3bcf007b66f14f00a126a1fe9c981a0682d78430d034144493c5fb5c77c1e4246c196fc243b0efbc3bdb1121237661fe9c9811758680d053f06c26bc50a298804868281e43de245fb5c52c1dc9b2c76b8abd840ec064c0682d79f821bc8693404c9a1f577bc86b883b0193043050daf097b)
(br 76
(k 7 12 0x95129a38f688c0ed34992f470209cf08120267f5fdc39d7db0bfdc2596f47110c41d97d783b390105930314ddd1c7b400a8abc8c08b7e049ca3b7a2464f1814ca77269602774171ba87310f7143cc5b897f680488c48052105f476f11171163606d1dbc765f2602f76127093886305578453b9317237b)
(k 8 13 0x350d05006861aab4179aa386a6812955e8e36bb6c0d2709652fc3786c280b882e0684808b08ef43090d0503505568697d78cd00187a898faaf9d82e51b19305e8224c34247a05f0480c99785c02414d55a1b620e3da0fc264cbc2e06c1b55b10476f930997f5cfaf090d3901f2f930ec93472beb437644d01baf0164c243624448dabcbd7124c0d5daf4f2e21ee0d8f5121421b121224cbc2e498bf40d84a186d8bd80d9262f6272020bc7289af3b4b8b))))))
(br 95
(br 152
(k 8 13 0x2d664d9801ad3701a3e209bfe9a81a03404dc1ab586401379303003370d0c7033733770035a3102312650dd1c0372c80f4839f860a39b86d6c9d08031106845e5818c8258c9798d7160421f16120966b5a030d89001cd8c9a8dc378884f35228371fd5d378011fd1bc257d4645c1bba6892c049092c0983dd2dacd58a0180623260ba42066e0e088013b8321396060dd4cee0dc4432121ee1de120641a2ed6262c4243cb31b8ca9531014b332d)
(br 86
(br 106
(k 7 10 0x720209fd12b786bc341bc243c6cd69627203272a079e4a9c500c9f3937c995e094052eb72c5dc281440f3cbd0292c7ebeb47f75997dc0fd10075bc22ece55a8f263e6004975e38a643451930ff)
(k 8 15 0x5f0f3d83e64a35988176840a035a04b54020d024bea5d172d3762ee84d8507f8620b34f83d4e744086df61f2df01bf056f07fc9837994ce67c370243c4b12dac13760dd1f15bfb41b80802960dc06840f9caaec12a58468f8c99b8082d690e1165e65ee9a024a66e0072c3e6bea2f758a0a447a29882d53b61c3c47c501ef6220a88728e03265a0e05a6e822583841530feed6962e06715dc6cca85a5787895a02b7c9e5826499bec0576d6388c8de3900c645d018223e5a04e6477c7ad370933))
(br 75
(k 8 12 0x1e13de07c5863afaac46544192686e4d016cdbfb848ca8ee8079ef2cd65a04c443af081fee242ed5301f16498dc0f7bcb03c7cc244d968168f98982d3707f8088a881ef2c651f3251301097d4b4dc4c06841c0092d7bcb359da6e1e20489305a122e0f195cb3b400b781406130f969b8899816848785a02499273e1103c38a28096877508020f6f7094453107a396942364c587b5ef2c04a5a02d1e1389443fc28496b4088481543260f3c247c50944c1f0244c135f10f2d1f32f)
(br 64
(k 8 14 0x17983d40fbc9b6113790c4304b1f21f96f03fc3e63fe4e87024ef660b0a0c7741115ccd443299bb800c28af0913144e41c1933144791102eea18056106f12125119c67c504fd1ff1f09f76726eee1a0607cc1d42af1220e07701090d3337ad0f603d4cce40f5bf6f0be3ea8b89568e30fb0289a19031832a258097b85d445685d6f56828080609afd9c014b3db2d0c98449b8f99418a0af6079e6572c4a83b588e18a0e72060120e723e6e22005bf336f0d6951789b503e651964c5dba0f8ba4b3db2998c87904f144407b14451c096cf1414130243c7c62a997c62ab86f9309136567ed)
(br 53
(br 207
(k 7 13 0x6292ca661ed002362bfe0266dd0feed619d8b79a580c99d886787f83e2a9984b40cd7cc335ff01005ac57897747cd4403263d6660cdd61e064d433a589662660362034d47cc32cffd341933c577)
(k 8 15 0x6b7402c4811891f529987b43d91403def2cdd3701dac3dc7d40385dcb33015318a9add612d0791c57abfe456b0f3ba3e6261b8d61ee7908a1ea5326ec40c1c5ad7407bafcdc4c1405440f9eb81941c7cc944c3705d6f5682813072d9301a1314069b82e8f987886026ace1d76232064b72ccddc50aee24338faa28228f5454226d6050ba8f4b44c1c49d0ee8f980380e1ee3ea33c1d4cb407fa68cddf157c41f36d8a250871512586a1ee7b6b0f9b28251f3bd13035da199680d671bbbdd8115747113033741449d8a5a881193a108b4bb12e8610fecdee89611330ca3543072d0192fb35033d618d899bb808330a6260e5a77c54f5))
(br 91
(k 8 13 0x17c9d644c5da9d274893d12f96f3bb0010982c989617cc3ad577dabf222c3fb110159eec45f4da8debb02d6fef0bdc3d4ff4191bc4c77c7a9d67fb76870f3022f65d9b82396c98f999cfeebfc768065e87a82c9865ed195f91ff0be4035fe55c2f9116fb0cb3fd17c8881eec2fb500fd202bb4be61d64197b41a87a82c98ce1a0d52c071f31b96a7f832050056f930c88843889a80f11370ba02e25a04ff05116f0d95)
(k 8 13 0x35b1426e4d9c8b1f32f314dd2d31403e722ea89072d01a3e6eb4597b79d48bb6b0055a0f9ca83e7df60f983e75fbde3bc178b6b01c044044ccec5bccb4377bd163e622c93cd0cd16de603625e96067e9176b0b7740e25e2fefd219fa55fe0bc53fda0ff339ffe28752efbcffcbb33f17a47ccbd843c8f98af1f301a3e6044d57a02d7b5b7bca9d274b7b85f967038018992d9c0edee16978d880a880c9999fac0100dbb6735002ce6f621f300d1f32f064cc02d880b76b567c577)))))))
(br 103
(br 143
(br 120
(k 8 12 0x421100c34331f2b40f9a09a847c108e58a8471c23206222a8247fb43d0660687cfd4ed3d48219d4c438f9f79c9780c9a832ab1a0d4b307cca90d688b2108839593e982aa320604131c7f47c84640aa427bde3e76a108220c4fccba423e60b14f702575540c3e58a38ca98f6228451f31ffc70c676314f50c5f57c3112a769f6188629f6be2bf116421986ae8191fd378bbbe0647f4dedf1fb0417f74d08ca8b11906a38fb8013b18f6adf5518c7b8258f9d80fb8b1aa88b8d313f16b2d)
(br 145
(k 7 13 0xfc04cdccc245e1a004fc013798241c819f99c5ab1824373fcb05230ec5d030383bdf3d83e96aa4591c1cbd8298f68020990f1331fe842c7660fea2534078a08cc3b898b95012de3b063b32344e5a2d2c1a67e60226ca9eccc0862c1a6a2e93822ed48b2106bd92cfc4a931c7e3dd8e25ac27ca9542253dc891f795470ab3e62a97fbbe34532f8aa66891f192d)
(k 7 11 0x3b8b417425aced024021d86876aa5a32662aa2c0210bda395f460beaa968c8184496a683e62cf692ae558968ca38951efb61c14c40680c89819f9d809a091819898093eb4140f4cc35dc0318f69b83b3f05f2a0a32415bc3f0a8c80a0704863179828993b333f0c23e65e1a0fc0c030b13f74d819f9d83f031523af)))
(br 113
(br 160
(k 7 11 0x1b205b660600766fa79955d01da7ba387f647d5dc101a5fb0c47e383c67685a9fd1fd2fdca9f43c3da58093318ae9420128ef65bb202284212dad1da1ec04b53dc082029ee5bae169085af23e0d5e41a8c2beaf6020a0010999069995e1da68027ee4b7b0313)
(br 140
(k 5 9 0x8814134340d5a056100a11931183e15190908c1f195107cc1f30d2f)
(k 8 13 0x641200c6544264b4643e955d25a096b330013d83fa96679614cec550052cbe21ec54d92980ea8ca768025a3f8e3fa0ec2af60b6644d9690caa08c9287d090fa1e1f43d7dfbc1f300f212d194101ad666078c10f0fa1ebefde1080f2d19410239606b599d9805150092c0b47dae3fa04cb5ae82324a0aa32ca04b2165a1041216508414572c02b78df9637b5865ef19091ac7a3588800acb281ea1ae85bcc12dea508275c8a3207c5477d086bc78f7032269eeca425af72654a840aa082d55268fe82a320085a3ea009e58542d6f6184042d410062c004551c0103191e4456480c0a3ee009423fa6f3cc2b5ca8d60613f99545014b31)))
(br 161
(br 140
(k 6 11 0x311f3791d864fc611f86879189548f241f317a066397e232b260a1f83b0ec0c3b550157dfbc05410074e5469a28052c12cfcc05046067ede3de22a081e3bd31f3ad)
(br 120
(k 8 12 0x22cad49820baa7ce22e0afbf788a9514c7cd040f9a987666a28fe81f35328a08820280c7cc452557ec7f402206ba3e63b53114ce9500c7cf07bf4c07f516c451410b42d030016f2d1f0020b972a58a59824f903fa8a5fa1c80b3928952512abe8a1628abe020f4bf82228fe8115d531f33132c12cd07c3eac8061f1ff2fb0259231f4c4c58392f1683e635f8a1875fb6f701f451ff0143f3fa154f482bf63fa01b2707bc050487a5a07cb405154b7547fc07cb58c45bf60a7a8032d7d5f7b)
(k 7 10 0x7cb20d3bc723dea904b4190f9d681a0cb8e3f1fd0caaa82114f59a1c9759aa60038e5a589fafd583b538919250be5a01f335050d8707f4019507f56401530021f35916382019507cc02a68e07cc4b0153651931)))
(br 101
(br 145
(k 7 11 0x1d92a3d0904f2fd0ed7f44f39b10d65e67784aee08bd032caaf34f924cbf5ac2fb281c3597d957fc1041d7704244c6105a6e824a8d619df02d1305082bea2103819bae8027d26e7e0fc149c099ba086fe91fe8c918de104bc44400dff7a41ea322580c39372193b101)
(k 8 13 0xb407800ecec75c0464942d03f1280918c89a0785d5f701231da0f96878c10f15c0f501d315b82012513074137014de190179b08c15fb1033f0891d78d36b078820f8fbe082d07632ca261d878d62c4647bde19cfd4b1c7250650704097042d451d8983ebcd3e40df0494951944c190f412fd07a1e60ba5bc42c467050424174dd7dc10d88070f56b0436203d4fcdafa4588ca0e983553d44b39b1cb0b12d1941250193))
(br 173
(k 6 11 0x1b2f63fa58b6404b4ee24fb41b998031f304dee4cb4ee0665a091302396c9bd8942d33d99fdc7064019a75a775e310b4068fe824ccad23373f02580824cc09932d7d)
(br 179
(br 89
(k 8 14 0xe2a61c47d47fe09e9032662512cc425085216bc6552cc6be5142a4b41f53f24c2d714f53ea587b578c52cbec1bb7b8939f12c80adeef624c7d49402a7a85a093f711ac1266267e606326330edc4b4ee008899b969987603e03137b2d93c702d930f502d930b465ff40bd3ed6c230fae0c632112d179981bcc64b4cc3b0323e33026ffbae5b278e14aab190337ebd931c4372fc652cccb4efaa9ea658dc2d0e25a46327e508ad934b18bed88557b012bd9b9683da7a96c9a3817d9dbd8947c25add9)
(k 7 10 0x620499816c5b880ca9879373b2d1bcc24cd740e231932d8b1c431d7610e3aac71c2965304dbcc646f30933b106e5a2bd848c429d99ec81ba0968710fe4c4b464af230d5312d932b40d3b0ba1a1204dc4d3951c49a0937062bfe072ffa136f3d34b2d333f3))
(k 5 8 0xfbd326229887bd32fd8034fe4c27e612263d71)))))))
(br 91
(br 105
(br 102
(k 7 11 0xbdc138fd391f8862bc7e8fdbecfa19cd437c73e8ad373f016ec9b9f87af87d130d404219aabc646f0d602e20867ea9ea009c9ab39825f31cc73f0102dad0180be9ba88027dc50793f00ade460e6bc174bde64866b2ad600cb476320778a26486726a0602f79947e9c9a82b380612adf03393b06a06f21accf2f7759c86fad3f0537bb)
(br 109
(k 6 9 0xde6035e17f538afc8983c1304c09b28159d4c0feabf22762d78a01e72389ac4e54ce0267e113b06f3f230537bb)
(br 74
(k 8 13 0x12b9fb25782d2f105b7a790337dd19d2a33841015fd44c16afbaeca80a3b04d3cdc0c3380a6f1a1b8782d5ff6b86e9ee0886a5a018d4147de573eec91168ce0a650b41fa4983dbbed470b41b89829ae783909a984f6b098ce8a3bd7f4f6ec0796be81e28bedd104131c9f6c5b23a4fcfe415d5300ad65ee209f55c9306e06052d1100a2d3724d961bccbddac32028b4dcfcfab2014058500a5e61f703234980537ad06403372dc701)
(k 8 13 0x710ce26338083cd4298bdce4649f989e285d2fa88670cb7a8d404dd7b0d7533909e2bfc8ca3c996fc388cde83267026f2060d59cbecb823e837413eaf87832670cf393344d4c0c00626cea6cb8a288276708af81e2233159449832061b96af9801a789d86e5abfe771ffc70dc0f25a226ebe8207ed9a263799df1c3f36b896de65289b5819711a82440d7cc8c1e2078c7e86f30f14137513917a5a117d01b1))))
(br 109
(br 120
(k 8 12 0x14c531dedeeb2a029df6610d9a7e5d88ca9ef2c08b89bc130347dd9bb6001515f977eda58cd017b01fafced9c544085bdc05761bbed62ecfc009fa88019fdd9f43414f15d576226e1767e2a1f86a530d7bc543503cb7143fbb2f01e6a5d9de417503d76feebee0ea2a0a055bc5a1fa20787e8887d36c54d61d85eede377d2029bc5b8a1a3e6194ec0aa5544d41d87a80f9d954d4fd53d407a834ef1c7f7176fee8e2640c341bd45d47c069d7441ae28df8e8fd0f5053967)
(k 7 11 0xb4443f1082d0f079dbd103d7dd4445041ab3c130f1f31b81b9a96c3e28675d0dc4c0b473829e13c504eec0162a08c76b0b4de1dc400415045a82b782286104446fbcb24de0ad69f9181ea03e65f1a92f72e80b1fa72569f82c8198b1fe720dc4b6f1ad3fef0daf))
(k 8 13 0x65353f56381a06f4b78942007a4376c02834040d54cbe595c4036bc7cc1ec9b39782fb808034282328ca6a0bbd241013793036bc0182f9a08987e67659c8280834004e52d95c48c370050d270bd41a13d4d946715dcaf0c85f055bde4c0ac9abfa4e23a8ea321f53c05136bc50d1f4270f82f5990d150931ff05b7ec1393ebd8197b1501a6e19c5750dcfa17b9bdc37e90dc7fc937d7b5f4d890fbc2210fa004fcde8474ed90c98930531c9ebc5e05eb8a17a9aa1810c8532065ea3f18a06220a8f8c801150fc843fa1934ddd)))
(br 139
(k 8 14 0x67c50b45e311baf8bb4d179e816b0d58bc6507a5aa117a6928466e0066f3f0078f235a057ef2990586b41a5e07f575a26d627e0d0323af5131404a7e2b9a28a18225123af035c511057364c00aea5e1a02aea1a51e90a10aba86c3874a3a94a62a16e2aee4c2b69455aa5082dab528aba94534f4af5d823e796e2b582fd3757830818ecbc30a69695e254265a6ea21e06a5a9a1cb924602d6d783ecd0bdcea06b1faea0d5d6bdf44099aea88c98a81840c8f6a5a2382dab23823a2062b8a820e06513250d52513af5106fd22bd476d8ad61f84a01a4a7e611500d3f07c3d496853412d7a8e18930330a1f154d1786e02ac24e05af5141dd)
(br 143
(k 8 11 0x1e81dba57c34314b53405673d2bcce3ac84932185b98f585f17b0871fe96e2225a1ad7120788155fb0144c6f8a1da02cab8a4f2c00d5a0189869f9b9d83f7b0c386b1338df14f430c0d1f575336c64c036bc0d870f515b5e7e0a0c2dfb50763e1e2c6044143f0e08c9f6b58385fc76285a0c8033f373b1306e53c53d0ee5ee0ecfd74310edef2c002767e26bbcc8c4dd04298383bd1c35340e76076aa2e98a987a0fda07898e18af8c86f8bbaaaa0d3b4d2d6b33)
(k 8 14 0x21c265d0820f5132ec980205ee0ebf241d330407e5776c00cec4c018fcaee9809ba8851db0fa0f51f86935ec09abae901db1e5ecdc7d31dd03589b064c6ea23047f4316bdd104dd19082a22292889057b930dd4547089117b033115011ed671840ff6a86ec21b9096a68370ddd06b2dd50ddfc3753330e411f3daf7c0fa84d27fa7c8ab740788aeae5952616b7b05367829fc9b826968792515030350d87050ff07c53d)))))))
(br 139
(br 162
(br 120
(br 113
(k 6 9 0x84a1e134fc095d119d93a53001b1ce9f9280a0e74c82a36109c245c549d0282a011709a96010fc018b0f917a9606d3c4040c0a466344d435d7da1)
(br 103
(k 8 14 0x2ebfca788e4b4c40511974ec0fad184283421c81cea969885d41a11b0fec313b5f010db77969e8764ced818614581812ba361e068ba34d74bcec2f0bc01e327148fa519841eb8e1b420bb2a2081cc8310a6671c341eaf8a35d6b4d0553f3031a6de62dd7c4b74f5535d1e9093e2fca71ed4b6ec06c38a32f70a30d0314eacc8821ec5845dba311c1e86ca9468a299905faba0c9ec38fe81913c28a40190968193d0bd761ca11042f761e10f43d8f7470cdaf787e68b0659898515fc3e4c9d818627abe5a8760046469809097d9f984cb53f90a0c94b78023e3b5d5315)
(k 7 11 0x20d08c3050f03d750d43d5f01206a62a00d7c5d0fbb9d13e0a1f8033f1f5f0030f2d02a85046cbc7d28417684146c057612976720c68473d291c94146f1ab4df4541edd81233dfc5bbf87c545a053d75006124b1b0f07)))
(br 140
(br 106
(k 8 15 0x6a0fb822a09f893c2806611387e20f19f1f0267a01cf4073f55f1274150f9e9c899090386392820a2f40da204a0e1e03324ec6116cfd2c7c00e66ccdb8d2591a7ff0f8392a078fe482b1807630740cba749e8289e8a94a26cc818ff8050555dd4c214454f4a52d9d2af1fa28d8c210306d74288a9eea9c84cafa6858039f00e64fc341597d43e420af86c9c1b1f70368a25072ae0f4f02a3b572342080afa8f88132bf56d11f7030a87c8151d0d93dbf481f3f4b02c9967a08491a1fc991)
(br 114
(k 7 10 0x1e16a7e0d0f030620a6ec041e2e04c5c240687a89d80d350820e1e28ab8521906801293443bbf0b34ab6064f853a32a7e2e2a02ca40b0c9380f0b91003510f03f2cb03148b9f8a3e101fce35270d2b)
(br 112
(k 6 9 0x171f8a83d271f801aade8e355c791510653e0f78c9c8b184f4fcc72ed1a820540276315f18e169d0f13a1e01579177)
(k 8 12 0x2d4fc1a1e060953f1b0f2b003a50d07a7e0a4fc343c1fb78345c540557f5fcd62eb786a09b7895c903d6358c3543210433f630e4bb3112f4868282515c25c14b04a269ea215c3fc1b4f0af2262ee0b84a26116362539010331a24637040d9c83216026256014c405024347ea9ea6187a621094405cb2500b6a1901484fd40cbb82163488f544210ce5c7e9c90a2910c432105c7151d0391f05c34ac4314434140502e0a821e6d9b69ea6189445edbbc5ce4064fcc5c1909d0d3504ec0b82e4f0a2910c14db12830e98963fce451d50d15dd))))
(br 160
(k 8 14 0x173104a56051d8783d3ed09221a87881f0f530869581a0b76410a1410b908d8293f143c23f0f505bbb2b0d01b170106ab61e5a9a0c45c2d00e8342d62745b5f2d0f16c07a107a9aef764882d5b0fcc71a9aa35611ee2e74a880813aba8807877767e522e3200b76161883c004fccfeec5c3a68404750f5141230024f1902802e3868030d4d0cbb89a31d343cb491024349106c38638486a68171f07a1b00878fe625232563a01a260d83612035f537041b06edc4a1e5600e821913408041705d043cec09a0494b1006322313011f40b8c8344c0a45c64170d015da1dd)
(br 165
(k 8 13 0x176321b68a1ff794c540a4aeec14dd8ca728c7d1293fef1519170525a03cb674718fc55422e1de018a4fc5c554227455dc6417ddc9c173f0bb410b1845cbb9d2d4dab1562a9d0471715a303c50b19fcecc0f471b0eb3a0bd185d01078df092c2545e1c016561c3f2420859773a208da69782e0ac5c01458f416ec29082526a73828a8c2051d805611dba8b795174a4543c286ec2a2e0f4543d34028083c6c1c1ebb807cafa19684a8a8153d39059781a2b8e4165e563971c530b2d870be5e3bdaa5e9617a98725b923aa0b0f771b05c157700f49d976e0fd775f1dea60a954429ca583d39297f172b191d)
(br 170
(k 8 13 0x1850403d40d058c1f8a098e7c431497a8c24310452c64e05f771dc70be5e1600dddf4345099428614ca4edff96559fb8b606994ec14b28a817010522e46175f77686fce11fb851250b7e9db128ff84a4fb0b20ac84d63017c726a89dc74172b91aaca40c6402e411351a111465da8b8a8b713504545d01abafb43ba1422d8adbf493437ac96c01a28af6fd23fe0a9222e8f812df42820b2fa305ae382c0f7d77083225e061ddf52c7d15c1600a0978ba01ac68b4b00d0f3015d7ddda11b)
(k 8 13 0x61bbc2e5d85f54fa9e0b4fae96f1002b6031eed85a7fb1ddf417a603e561e96dba08780d0300e5a0d1b64fb2d05a9f62f5f2b60196439025f4a4728b969fe8391153ed6c7c5400877d56ea7a801ed809c9f53c176dc3fe82034aceefa01eeba020f4ac0782161e362980aa0d188216a2ab0d55720a885d219ddd001d290a881ff384d484ac741503e2a06054742753c0c073d0f144074bc49f6b65a6b4a6780a969a80ddd4e80d2d1d635b00d1f1d030a34214684bc3a7abe02d016350a88bb9d289783d510a83877ba829a178560082a7881787a0a892c2fa681c63dda11b25))))))
(br 180
(br 114
(br 101
(k 6 9 0x4d899543fca9150031309b153926c4c95946437c36041e807861a2b5e03f40415078a08640103b57dcdb28c8010f2dc16d4d9494ed044ca30651300a09d8120b8c9b60141153937)
(k 8 13 0x5d817b9041d36178a0f41c07b1fb5b1daa97d867ef14727ba8a0666467ef044a393dd39171500d17034220f5e05c34077bf8c4408bf8bb530b0baa62e32a3310540388a080054d74a464dc085fc745db08a6aa160684404d4c45041f14ac5f9d8320382e1b5e0a6220e4c800aea0a98bc98a8150512e2e0a6ca2e088a41d044c0141329bb3b07454e4b701c420d175d3707241550824f397901a3a20838a8359c9041c099c8272e3a04c9c2c1714240019b1d073765ff2ec0c0aac82aa7de2e32620526319ab053410b1ac5c84dc02a26a6220881c948aa619cb1d5a94d59b191dc52d))
(br 120
(k 8 12 0x1c23f30bfc27b28c0d145c178b14a0e04fdf821ef56ec5cf41700552060881c15178b02e2a7a0a004a433a780988838533d67c5050720add01ea7fba868bbe1174a9030f4e51c441c1093853177bc1c4422cfcc26be1a2e2a12188a955026220b8a29807c849ab34a7a2a17cec1e2e83d766209a214f51365d7c088853d54c545cb4810041e622986c05d104fd6768829e80bdc1c4415ec5ba28e408c08144c0f1475174943a9fa8954c33a39e852ba93dc0cba0e4fcc67473d9d132304e7bc035f950be1a2f84ac8315d5317152f)
(br 126
(br 112
(k 7 12 0x1557c391d0aa071567c223e001d59b5b07a0e61430881a68a8170308d394587c9761c0bae8ba0632620038a8fc3cf8321ece594073202a725d290a22a130c94a9a060f43c010f4e4547c44dc07a8222054f5341c3d669aa4cbf8c8e9aa2901d1798197e82515297f0a5340e40cfd4bb0a4558d0465879dc5)
(k 8 13 0x1e82a3a8987cde9429988d862ba8c62c05674dc53315d871103c75150f7141e8787a2a2e988053dc5870f46e0f66f144b311b21007cf5443c513b370bbde621e9d43d51154d04b311b01b0543075f098aecec3804a3d293204a18d83d27038fe3f513ede67f8b0538a2ed74c47d4461c342645c8604d29394a221ab8a1532b185d3f998c684418eaa1cd8c81a4faa806e514a1a226e0f41c089fa9861f970d1511a03c587c91aba128198a68e81ead8987c52ac96c1ea8818a8820a9c88d394587c80c1b0567574c43d8287c40294a0672df0167d644383888254f8dc52f))
(br 102
(k 8 13 0xfad181f5a30c84899031b05de52d93814088ca8dfc4d1062ef6056a400c55145c7d40b97d98a050a9cc5b082bfa4840d47744388827253384484079bb1401d7916360a12e7a10c0fa6bc294840c643e9587519034d15090097a4840c541e9084465441e8861c2f938c37f2ff08c87a0149c99eb631b1322fa18186213be95a6bb8e80a288397f28886134a2a07a2afe0f455458c458f5fc2f70ba2c7ac30e0f4188b95b0a683817c373e111f09c08478987c6d9407ade20bc59ca04749c87ade2294e62c14a503af295345412d8d16360db7fd3f40dae9fd93cc40dbbaa5c214a2bd21ec383934528180a473d09c52f)
(k 8 13 0x174360a2e93815af0d836a206cad8a618aa6ee89b2118baa7d1105408a79e421150061b111082e284801fb0a62564e06c8415dca23a134525ea33409d786dbe48414288db285daf0635e1b530e584410d8471525c3d390982e284944441c0a49ddeac26c1b9f1f07336ca329fa81862ba02688cc8840c228bb08a85ea65054155d110dc5c614d2b0a62a5b04411650351dd03d59298b8677094803371f19d95deac32c782265030222183d940d440a8f89b0365770c41518e8821151885d7d0a87f5d31278501c92809545412bf9894803e1338020311008bf929c8a8f800672fe4a2a0483efe1e31652b1d19)))))
(br 165
(br 187
(k 8 14 0x3d1420f047ab8a7a08c25c7d48f1685ac2c02a7ac3263148e17c649b7a5b5613dd4be5f3a09b819103498964d83080cd87c93e4c0f1b6c691012d2f1b04a9591b583b16c9af81196b5816c98faaf8080c2f65b26be1e0b68c93ef000e3b08b64d7c16d183fa349f780071c01f08f63d864d7c7fc6dd183d011bf12f70f705864c0fe8dbc551907e08df897b90382c247de052853c2c23ea3d8f1ee5e4d7d64933448e518612f7bf10f7048fbc1da38feca8a8b83d230642a8682e55197f2b01ea587c85d7cbc1580c6404ebf6e1e63f9e9d637af8d86bb831cd834869a870fe1e6058b8c807c7566cdb5f771b2d1d)
(br 192
(br 166
(k 6 10 0xf8b2ec3806e1d0c44742703eb3a8b2ec397968438896836ee1ed841c5e1a17807ec383e282cbd8e45c564cb50e8bb610d6c24e16a314c1a0a6c38a16179323)
(k 8 13 0x23508ca0d1dea6465623834bc4111c1d7b8b1ca7e60b0ca323a060531d6519232d0ac0c958325b82bb046560eca482064753d4930cc782cb4043d94adc8203a8f6ebe25b9265b8ffcf88b74795074baa69ea16e02b2498226519538f15d101d2379046221786a3ab8464988c44119dc5e062b9108c0c97c423391dd51565c55238584d0b004bc095fc64757c612ee2c9f22b0168e022e2382ea1bb4b8b34701412d8d0ca0e1d1822ec20383a465600e8e1a5e064742e0b84d1d1f53f9036ea0d85b08b75f1151773a173b2d0f41746cb4bc7b6d91f6e0fd1d770f))
(br 177
(k 8 12 0xb52c0c96eb82dd4d3c41efaa0235f5416a590343df760de465a0187e520028246a63205b463fa0bdbc322def0112d0b5bc7d53aa7262a11a4c1931a4c0beed1d7b7e5a41008ddd0c9893bb16f76bfa4988832635f97726d65a2f1a0ef5632075dc5e1a0e91ab80e2cefc1b850d118215bc5d3a2b26236ec0e967365f649948360e0228ca50a2a5a0a0552317153b8073a1580c1593bf2ecbb078ce82a2e1b2d0f)
(k 8 15 0x16c2f266283abe209705761667cb9681761032465677052cf7b06c293fb3cfc4ab33dec46c61f609f2f6c103b827fa7ee60bf8c39e065a1e08d270a0a5d88c5f8bd1c2b555e969765d858611b2f1841c508591a088e854981d8b3bc3af65a08e2f58512e542b016b01f68f761d230c2a12303b167b1196c682f991b585a16bf8e82d02c04f20b7bc2d4f70b42d931f79547bb00401590f2525b9de1d4f92f9a3ca8ae88b82f4705e8f0a08f762e1d235700e03bd80fa31601fa3e21f71ff0fd0cf41842c9d46460618b1b010613d9d0de288e9d12c5c564c294681d07acb80401c6c1d1701d18b05c3a5980eebb78defcc921e8b183a0e8bc5bd882a3232d0539))))
(br 177
(br 120
(br 161
(k 8 14 0x2385a1410cd25053ea98128fe969e838dda11420a7d2ec7202838053f1a11f114c1e7d0a6520abee3ee00597a11287ddd4a6128fc4dfbb533a04b342d8b22c99a32f71a347aa05a23d6465d316cd7b0bd0404b2c645b463fa0282d99030b5542d0483805014e50ade14852b23237a64b687bc02d1882a3cb0330e9909dd05276149020506fbf1d8494afba0883460445a0ea1d35317)
(k 7 11 0x17a5fa2e64878480d87838360da0d3a1e00121dd173b09050ec1bbd2f036078381e2f7a5a016e8818a45c040186e5c0200ce4021b170522214a3dc653bbafa012bee724ed48222e5480453dc4e0c5c6c4ed9872260de230a1d4fc4df3b2fba4280251c46146c1be142e9d1128c37760420918978b1068c5c1d8fa9041c3d8f70a049d8bee83adbd3dd16f6411b0105a1))
(br 160
(k 8 12 0x1420d82b56dd57285f404c3b01dda11820ec82bf64ba7a80ee874545c1b1de64b25702e321dc74e5063fe1f465060b9d9f895e573e8a31517bf03f4fe1dc75f40d818755c31cff743a2eb61a0e455422b80e1e56028d61f87981f8ba09d80b3e6c600ba080d0c19f88182a374148c8a8bd081e1f8645ced6c0e9582e970786ea08b809d80a5045c04148ceed0814c45041c3a1bca408852beea61081cfd0429191715bf23007151d0a62a01a322a3a0a87c0e808540c7e41d075462ba22e118283d7512e3d0bdb80e010fd1d04f1091d1b0f2d)
(k 7 13 0xeef406aee97e8b9f40c647d0d01d459b0745cb454074b48a5083a8a571915250229a1b017a1151910a0a0b90b46075dc6454346e814b7a145c568414c5e84648e040140f875dc640ef4038640c072306f85050d15af)))
(br 153
(k 8 13 0x74054082bd7bb9447440be8381faf9f536ac570aeef56088e19b7717c7480cda88e8c81817e28287d8107546314f46c1614268ae19511d014bc0c3403874541ecd81b1d5f0365e0741bd03b3679028451f05f1f1d191525002820f8384a3a0f504166f84a5fa3abe0e829b80caa85519031d02acd8e81a2825e6c75563407a1a4e618d8e825410d8382e29681ba10be5b17dee7402e880b06365e0b4831a7d03f41f20dbd8283c982bc0c2d6294aa914097a351a1818d9b028dfbc8790cabd440cdc06a886186806320468401f486d1a889c0ab85fb085803f44e05468c0b930523)
(br 120
(k 8 13 0x2a098b85f0b07c4cbf4134b879428a001bd64978f82f8f8fc54340fce81cbd238015f003377a3e2ae48b96b180f22b60b61e5d808e4015d899b839bb039762f9201f773a0fce7452228fa852324bc5a3ec62e2af60262e053717c8a6fb0c4ecb87b828df0530ca43ef401b3e22e8a13282659fa94c5c6445471503016dd012041a0b83ca40476b1f101bf05371760f09c902217b848ef4561171523)
(k 8 14 0x8a073bba2a0f8540851723bf013b654878189b2c08039682e1a251f408810d08a3e252d7b072db17114942286c08180fa5c0c6403817072901cb96de817073de4a680ba7d84f740e3745c07e5356ae1f8976309ee8b8c8180a9c89a262e0f03c098ba682e0b9c81e14d7d47e62e26820e5a01f94dd85ab8532fa8a616262e285442e07aec2c2ec2c2e194eb3ee7951970a9c8752988829b29287965022f25205a1511aca604dd859762ed7ddb6a6298095307e2d0ce7c80a8afa8bb9b0b1713412337005cfef42add190306851572ec5c2eca217bf2905c344c0f03eccab921554474bbce406bfb898036145171523af)))))))
(br 143
(br 156
(br 165
(br 162
(k 6 9 0xa03dc3c5f7d61785cd61785c158be385fd73a0caac5e3b6e2842c2f2b55005ce879f8761b25c6e95870507)
(br 172
(k 7 10 0x11a0319c19b387a91c56158561e8d91e319c6a33a7c32472748c28590789581986419abbf78b0331925866f69f69f20772c332f12b8d2d0cef62d485872cd3e5ee340c39e330b2f09f31b6a67d705)
(br 177
(k 7 11 0x2de04894f8d40c4793e48f9f1adba387b2a4aedc1a95a5c696e4e819124e9793aa68e00edc299af086cac24e751cff448915d1c89c704b52e21ec032b111ac2b9d3fb7590236e592845f64b2c81f6e8e2dc258bbdb5850afbcd8576e4b9d10e963b1a5a2a5c41669f25af71a04b3a1b4bd705)
(k 8 13 0x1a92c08c94b48501ee4ab2f208cb4d4ac0c9f8185fe896e592ff08c9c38ac8c9f8462cc593e4565a8e03dec16bdca83dc3a5c681e4bd70501d0f911a1cd4007591108cb43c972a12c7bb71b790223dd10743e434635c622466a560c523350463a97ae8d050172b05d5c57637b184070ea182f2603841cb308b8192d1d7b1847e3893adc585b6f04f8b3e0747eb23230a5d061e67184f3e191ec118dd11f70b2f70a7a03882160e926711f73143a9ee075041d192347dcc50ea7bdfbc58320ca5438e7a0cdd640b82cb47ec69f206444173f57234739))))
(br 151
(k 7 12 0x952f0825e16671555a3202f2d8d5556c980fde5c8f1a07b976f54712eb82e2812b70240911d707cec452535c4a3bcf11a1607c64bec7b036f76e3deba2cb91ad1116143e961795a8a4491346448d93a450ba24bfc4edb83612b222178f912448d82aec080fc08ad118f73b1a0b2e4b0bf40aad0f928815b3b37)
(br 109
(k 8 13 0x6a129d930ef393701f6139711de1b395ff0cf260157c405bf1fb887b80d9c9bce8091b0d41ebf8230f337849cb88e86103f1761710d46ec41f1c8ac173a1d7b0f00b0deb966c400cfc7c1615c6c17332b9d0cd1e9780b96e22140f2f4b1b1d250172e489221e24387e0edf8b5bd80fc8ef97e21d0ff0dec2c7918c7cadc52619e1f0f330ccbec3dc986b17331344c1807f42e9408898b99812a510e222e89932d481429563f2211715b3b0df0c21667590f0303dbf0203c0c9300c3891ac81fa26e8e7e09e31e060ad3e7fa93024dd1c08c3cd4f20304d849bc9a39c888185ed1c061e3d80c6f879565e347b0121606251ac7f20f754823390997d705c5)
(br 95
(k 8 13 0x3de7c08c2090f79eeeaa0128b0306007ae339a8288d2d19c67d70555970d405e720bdc42e34333bcb96aa92e0a3880bb053c482122203382124b1f12cf60b02ba014cc5e38ac95a062de5ce238819647d46704f1438ac80c3dd4c9d0355f7b6b85ab63a964a020e58faa2c464c02e1326220f63eaee0ace07a3ea1ee0ad05dc03c43267457f71042c24cc0e2b61ee77452586f4f888c20a21dbccd54b9fc96bd8b2115c44a3e56244c2221e82b38613f07ac33e1e812665a1688d2d276f986442cbccb0bd64060472c5e7f20293a5e2d8d4b52c10c1522ce10e6a5a32ee116228622c445a3215cbcc71e791091d0f)
(br 172
(k 8 14 0x3b8971077920acb58c009270fb1a9596cc998c74f8f84a5a0b56dbe22cb5ee4c09123970a048f8098d18cac2c9592968e81dea8f80b8d178b1c62c694a62c6978b1f54090f716095d628b257325a66320c91f4b93102c20ce3433c90524c3a639996b1da8161d82c1f19df1c52c07e1c658a4899bb84b11ae2172245878833178c698e9f20ee5ce316325b5602e5ee4f943c28c23b051929f25a217241dcb49a581db19992248833272d991ec76c20ec141dc88f83b412d63710069f05c50b01db1b88f95978711fb1261e064983b1995867024fc622c65223d8cc2581278522d8a35f168c330f50567)
(br 186
(k 8 16 0xba2a12e4c07d848c8780497f8782537790024cdc43cad25194984a6e7e04a3293150cf2610424643c45642506a1f9330d5c467930fe31262b0a03cbfd2a03ccce2024bfc25b3c5d718b66378d0505fb020828b022a0aab43f8895c7c940487c6404918123ae21e02e0c8eb887c68110f9280b87c65c43d6c38c083dc0a28a8192fd079eb2fd02e7e11151f9389282b1f907e4641d710f59b10cf023151c0b99d1604540fa2b1410444243f21ee34b6972618c2c07d8c2cbc7b17710f61)
(k 8 13 0xcc2464024cc64467e8e1121f72747e3035332b0ba6b1a5a1e64808c9d6d1d93c6026668f0a761d893e324cb43c4b5a338461602475c44a87fe1c252ed98d4cc5699866466e0a0838a16388715b3b1df159c1ec2f14bc05fa160442cbc7b1eb3a2c0823711c41f7b830443eb67612b2622190f68a0567016f617ac9804ca9e8f62e0f40fb1a0bd85b897849822e33ee3d826e208dffe7b926713f117314453ac9c0563710b230fb361)))))))
(br 162
(br 146
(br 160
(k 7 10 0x122448d838c60a49cd4cc05283223a3186c1c840621e523a062524e264fcc3bc266320f4663e198c833270cc332fd138f80794999fb1a684e0d61cc601accf85b950f81f5903c7026f193814d407321a122421618cfc1a6605d6409d042c2717291923)
(br 165
(k 7 11 0x4a08f1cbec0e90806d98d7845c38e4634bedc162323a4208232461611819cc8b16f23e12271c645ca405ca46442198033068e243d4c21a11ac60a5eaa1ac3dc0f3b122420f1014350f51787ac21b0e0bc3dd42360e2d83c70a7e86ff0d5b950c699592d8b37d0b64f1286520524e865b35166860e8c80f77f29718c64fb219f80f7332d8d4d)
(k 8 14 0x2e3e8230ccc8bae8552705d3405cc8c643590f100309990fc1c8c3c0f13c3e444912bee4e0f9055890f515435163d1705d3d6c0d09d3b55895d024092f7007092f7391ac4c2789f40a2fd015d00b0702c243dc3c0f1664603a7829d99cb806be821770487832095d1d0380049ca46402c24043c404808693a092740d092f7072022603424753c0b808bf4148641a02ee01664050d095d33013c6998550bfc34fdc4e0049ca56c3c0758c3e4275b02409130e99a780f97e9382a8c8e94aea69a8246cd07420387b9785214c58e39f948b803cbe25242fe3a32052866a075640fc90d640750f287c93c4f40b8eaea680202c053c41d0097e8161d02c043dce53b3325)))
(br 160
(br 151
(k 7 10 0x3e800415042c8c1fa6d588e0265c3602050700f9287ace85b953b89026021f81189809081fad9d8231301c729026020265205239709005161f8356c253d4d0253d8703d43d3f4d0717)
(k 8 13 0xbe45be30f08c4e2e5225d7c03170d0043f21481491e880811e8a38315b29951707eeb62da3813419183303afdad94879f823210f4461a08c841bc5e6674a23059330f0cd3f1c3424318384acf8048098ccf1c7c40cf1c7c1f03590d1beac049f980bb182e092f30133233f0501b8e1accdc69a132667e00c4d3f7638697b8483a3d2d80901330661206866121ee082266603c61982878660b31317e523f202660a4cc05034fd9900d0280998f8b9455c882e7e113169a330d5b3b77))
(br 188
(br 90
(k 6 9 0x5b3d198781a015d1121a8d0304cad8b8680d170911db697188011f977a4ca4fcec1f1f9121a2a0681b12aba1)
(br 69
(k 7 11 0x480d4d7708c1b0735806a6bb8310d4e534b4757fc0aa5d340090f31d2d0f334987b8472dc0cc440cb82e4131a104d5f1d25e2416aea5c5c5704052842c7250ae808d125d6d341703ebc44f1d05ce4148bae998291fb6783f295b0091d174faf3b)
(k 8 12 0xd61cee21cc436c22f076627e1746c6633cecc53dc05168d5020143c775e02a84cf3b311fd1341920ac732872f274767e0ccb4460d09db0634346578c40b818cc3f01aebb8332fd0029e2019fc98968170b58cba9a11c984d7708c2431c8c5cfebc0125ee9e0a069dc992d1df5e7e0a4fe145cccec1e8b877021757ec76620345e4e85ac284f534c92f02bc64983393e3971423bd13111411af85f8c23d1af3f0c65e006ccc4378389964b197d782866268b8992fb30c92fb30be4c2e98d5436a14d9702e1db70bd54334d312dcb)))
(br 97
(br 209
(k 8 12 0xc322308fc071f06b180699f188a1b246bc410fe9981802034528a15666520206baee06b17332fd05d354d10420da9490e6a661e0029a5fa19a9928020081984890a54c3dcc4b4170248c00bb824a40ee2e61632181d780a5dc5fa8a0fc6cc093514809984121bb826bd7400ede6665fa05a6602a64a055969480a982901613105174410fc642083e56cba9a4a1288a0fd114073c1961cb80235a2aec080a73d070401ae83dccf5ff9d31a1)
(k 8 12 0x612bc34076307e0d4d034cc0904533c729030ba9a0699806998480099e3948180d33e30f7716a0d0e8bc6c078948d4013b83dc0d0097eb199830879e8cc890f705b07d9a8786619b799297ea696835b18946a360010f9cf35b1d780f4503c1492c687b8149f87b814b19fa998eee0901330501acf358d8297f919034892d4da10a5920c7173f2972cb863c894b9604148b8d3048669e2521e18ca443af05013b))
(k 6 10 0xcc1d074cc0c0101781034d47435002722e6606ba00684aec9812462e20a76240304b2c745406ae83f17ab07e524605c8a829d89a1)))))
(br 165
(br 192
(br 146
(k 7 9 0x552ccf99884b47b27b8f44f8b996166610b2c2c66d0cb47464871380e2a9849c138788674a5eb25b21868173304b279ff0425a7ee084b4058c816424e526a074bfc0e19c681d71590523)
(br 181
(k 6 8 0x11e4a43d9ca5afa061185e4e290bc34710ed5d1a7e009128605c648c0580c696a38360b4775c2d8d05)
(k 8 13 0x8e0b32d4702cf85a86b2e5014268be53e433012d8d00c06a3d08aa156d4a472be818172308d648b11a1a3968308688c140054c3dc38b5d49688d5523d085eb81182d48050d0ec8cfc52a3814bc21e7c141daf83c9421c16cc20a6a3da952065a468460a238ec23053f1e4558d234144d936d48d930fba38433fd49937220a6ac7dc0cb5ac002768e7e23554b346a3968c83f16818013b2c83b012d470878d2d057d7b32305cb7b28438bc9540c193d804a1047825b3bd109a0f2b9f8bc34230ff9740e9fb8f6bb16218693e45f50fa8096a38a99d0b53abf6018464396aca35ece33b0595)))
(br 172
(k 8 13 0x664e560ac5ea52063207d595b2b00af6030ff8670335067351501cad6d84294ace2b65e1a078966acb0066765c484b14c281a06fb423397c98212b0959f591484d3313624ac134ae7ce358cc7164992f31ff0325227cc6c9c2833190521f7591ff12a4ac7c80f7b1ff5902f336f5132deb3e71ac61983f59d2583b2ccca36541f6c4bec6b897b179303046b181d580ec5818c8069602c0bc772855afec5819c74f9590309ad619c58932adac669f69f31a395e4559cc6864468caac2ca5ec078934ccacfc4468181da90b01c8f88eae80d2c07899833ef4f8f88334d8d2b352d)
(br 152
(k 8 12 0x3d94606c21a072b6d102f59d4b819303da588c981719ab03817891f825adc0b08681d0800ace381430861d13fd0cc893fd291105266045fc7464184dd6443110d03085274d27cb72e8a40c358394cc3a2220f880c3301e8a14002220f753330e948c800b8a241107610d352b0323a33148191d1982e8ea582e8ea5ef9c38040c87c833058b5111d8bd112b524b5d290220f903296ba3a0899959a89d5d0176a10f963ea5d12e2c44749dab0232a0b330513aba358c7b5104441a14b94645e2406a9629199d0645eac5d01fa34dc4054c2ccc08998e54b1b06afe72d4835b701fa2215c6d88cbb3e54b191d032d)
(br 177
(k 8 14 0x1c4ac4610c1f626dfc681d7f1ef0170bbf2fe36d4b41485a5459db8a4ac0c1d08f20c4b2dec0687aced093a0d2f8113c401def6be883a4f914dfc696a58b70197f518be09262d5f79d0172d191d1502d890b86bd18ba257de74bf2092a25ed8531a2e897ba14703a00c8f440e93c280252fe17fc0252a612abef3a6a808522b052323a2a112bfed60eb29079aff856195f78902eae742b136523214a68ed4821d7dce446baed439ef8f71d4b2d350010f9bf074d42f0d1188d0a85285a97b03a0b8d4b2d05)
(br 166
(k 6 9 0x333f0f5845e0cd9c070d07a1ac26a0667fb662907fcf22ffd993841198898a3b5307a801716135230cc11aff95203ae118e2672a0ea2c46962ccb3cb5a8088eb21e4fc429bf8d7b2d)
(br 178
(k 7 11 0x2dc283311d101d88a9998c9586b5c9e8ae2bad9f8ae5283fa52b5b2f0d09506b62b67a2a01f443d8911ab63de88bd0c980f5b1043a2a1a3262e02d0626848c6b55811411bcd0c1a8888286323a2d5a20b8748d5f369dfb18171d8b7b056fe0a4d4e2a64a9d99814f5d042c18e7cc259ac586a52323a1f8cc37e884f9630fb12b7ee29351917232d)
(k 8 14 0x16ef695254d423224460b8177f1ef2d7904b5b96f9ee5a461180a67feff67b06b711d116e3203dd4cc24619866320c91e88431107c853110c9980ef5889196c68418f03744b63d022bf9af505998113311ee3620b23e30463d6fd1fb80ed11ecdc29a9587e158573f01617c889d804ad6c8ca19300e5330a148c22f445c4d08dae2444dfda96bc825d8ad82d93c283311d1067de299e8c8d6410164e19889798ec3fb066225e63b7f01917059380e22c2465635aac208890c740ec587c8163f907b8eccc0b02d2a4a97f9ff8111d12a322fdeb5232d3529)))))))
(br 180
(br 161
(br 186
(k 7 14 0xe9b80540b38b42ac486d181a3d8bd52ebc1cba25ea960344c3e6e28c459c3388867a50d0916c981d8bf4bac170247412aece831adb95262eab043c2091d3f50767b17d54f50a6267856c09bd85fa8bae14ba412b22e02aa7b92d8968ea089637ced3c2e848f6aab32e0748c9f65702ff5f747110b44eea8524bd7115b2743a9e13d5d63f22905a5fe1f5508ca51d09593919)
(k 8 14 0xe9749e009178b3f71f2ac234f0486e7ee4b05156195d2c916b54985abab6526f91424c248d3c12d1ec40f5168954d2bdf5b02995d108cba1f2bc169404ae8c8ba8e0123ad18b08e12469e077890b9d94861e1064b51c03bd3129a56b6722643a22d362464232e62d84072f67efd62903e6e9aee26a4c3249b3893118f4e4dc2564340ddec7ea9ea33c793a725781368f16722326120f6c5610d2695838ce2d934ac23b3c981e8bc4be1d72a6959683e0f50b652567281cb197f9be37d35569f63e2b5b2d1955))
(br 160
(br 146
(k 8 12 0x33e86672004e4a4011293c7c0505f23d0300cbfc008243c413b2901054c84cedee99010513082420ec3ec2103d104f56083ec4401273b2909571210539230952547d43dc5fa3bdf1329e01ce4a313010504d5b0f1353ddc03f5e34d07991722607e262c7a221381b8b1e9c87a26ce236100f127e3028337fb2d81e9f11ff0de3ff2a220031e0a19a944c264cdc54a72ce015c405390396f33df23090d)
(k 7 12 0xf64e87b90230e0e0087101391044c8c27872521f0d0320c898b60b8989fbe1a0612ce43313293b03f4a0e4cc0f889d2cc95c8f0cc7a262662c3faa8c5e732663d396719c42278213599dfc719901390044c8c1424079572900933010514ace5703130a42642714094f053903f20608ece120a1e49c1f653be1f0d77))
(br 155
(br 146
(k 8 13 0x9760e782ff2b89a839e2606efad829236f80388918462785149cf28461186619c248c9e1407198640723110ee726facc08c9f7cbfc358e4cf8e9403ef972c2098111ff2150ce425c45b0721266fa1a064063e8d83474b53c19938e15f9058b60b61264245be30d1344d1d04137ecc878934ccb5540cc4c19e89c888039989807333967026f6049985547bd81267ae04ccd3c34cf4b99e451f112813334f0090b27208130933012305)
(k 8 13 0x119ec1c1319f163d0d0e24e00a0918581b8b1e8278b4311b3814806135b0d03303390295b0986dfb38e3270276737d95d4ab61bbe7611817990ccc341ad0c04e650c423e3ae4616007ae726b898063d036262640cbdc5f8f8d2998687204c7c75c0097b85fe3fb9f3df01f1399933236705090f24e2ac2c199c86626ce0a1900c049989b72160e1a31f5198d803a509670d770460a2d9d92e035482acbac826020a3b7b00c0fdbd80877cbfd6c093dc681aa85bdf3b192d))
(k 5 8 0x258c96806f79c40d3b8225a363a071d18b11068380246d3d402223b8434f5090d332b))))
(br 171
(br 154
(k 7 10 0x108318b9143c4454d6287b0f1268cc4b2f715501e07a15055e160140f41578ea4b07b885d980bb30563a016cc2c9cb3017ce0ae2420e216660e4671a445a0b82e2f154b72dec1701f2c5a1545c5d2f52f4b93)
(br 160
(k 8 13 0x89834d1f519f1a380cc5c0b4101290a43ecb646930a40047dc8f445b890121a14a080bd119570281819f1861e3158ff451c1fab8333f1729053b30509ea3f20705c4ca43c94f283ec6d8192b8923c112b712cc5f22b01cfd5ca56c8c5b097715b299311e191ff49841570fc8aee24a88c140493e501104b8bf88520473212e2064441a2fb62bc355d6c0ce42b80640e88065fe1f94ad8688e0300309710d00483e2a67e677e0a01912e509ea7e0b6fb8263e2ab01bf0ac179b780b57633f5b292338c170bf584030907c4065b3f2993df)
(k 8 14 0x5783249abd1c0381015cb96a6a4d556c4981812c48c8018b8cc9aaf28a8055500a720193f47029181e5b7281814d04a48c4dce177e1c41e8e830d36b4eafcec4551fb01684041dca624e3caf67293c14c1f38710681d711903224b4136256c4c190b6e21bce8e05989c2809182802d6dc40a1a2d552b00a030e24e03671ed5c15b881f68e47c0ad8680d811121a8f26388192f14701664b44f0cb0b090165fb430203a24ae017867e0584b8a39665980933bf010523dfc5)))
(k 7 13 0x810aae281c912d420090b15c299a843433230527b6499865998092c19b585dec7bc9712d051425a27624345506806052822e9da1014cb62676847c8955192509d1911d080f5190d8101d4b034640ebc284cb417b14796032b7463fa414507232122e0a30914cb45c640d679d9315))))))
(br 151
(br 165
(br 119
(k 8 12 0x15625be8560ad377514431f80b9fadb187dc121c580a02b189a86060582a95a297c8d6806245544518d22ab46258f68b0f020159f17b40888e8b1f8961ea9bba081919b4500c366ce06462403056702c40c6cd814bc0452df402bd8ce8a2a17a86703155ec141ed840c46045e4c5a8580bad096fa1f21f60dcef622912dfe154ae941112fbdf56e1c2daa85fa970e88221705c18051f545a38d810986746117150c22f0212d1620f1c2c22c2fb2635b445f0567ea0640b1a282fba87ac481eafa9a1a0aa0a03ea83d761890fe6c2c82102459b155020a1608ac222b5c08bc980b0fd120522e386167e12902a8e819b062ebb08585b616755a323)
(br 95
(k 8 13 0xf265c0896faf6b1025be97e58d16f6d60f27d3f23475aebe96b1ce840aece8550b756545d791aabb02f7ae15825bebd8fe83daa92df5ac409f436c704813e84b8f1db01ff02b63c8fb02de2e83f9637f70aabfe1e617d6cf40979623022a958faa290245204142ebd8b9f5ac0311206f21171e04552b3eced49025f0285eae7d05c177d05eea3d1f5767407410f700efb82028ba563b5760405d3abbbafaf60599c0bb5902f64e87d47a961f4bfcaf7403c6b4aced812f45970d6102b713ae161968b0201832aafa07103da028597826c988e5b9619897b21c0caabe95855b503f97b458167c5)
(br 83
(k 8 12 0xf281ab118488fc5b560fe8c8c2c0c832bee0ca1ea41e3573a4390487052a5f41c41118f4258975bb603dc0c0fac9bdbe97d80a3ded8f63da5be9c9b61df547e672254ac05274bee0402c9bebd8070fd80a7e2fa1eeba13e6ac16d2df40687ac0c9856468a2f2e0037bab9d00b26ab15235d547d4148c2c16aa8397b05a086bbdaa8463b49a1ce414fa0f8a0f674be40816b18f6766ccb5e89a56be8a01c7b3a9775c34144983fa333a08a06c29a175bec08d28bb3fde35d7dc811f113e9a11617b0d7d2548e550c719955b019455f29c69e4950b57ef468bd9742587a98516042ebd80725aeed8067bc3dc557b5d174ef7b4597016e3bdaa83def4bc17d17dd)
(br 99
(br 155
(k 6 9 0x3ab740a752aa071206aac3ddd7b0ec14df40f5c17eb85faa17babd8591236e04157b4506526ea5367079893e814345a054aa8a7d032b)
(k 8 14 0x5ecfb5fb00f6c5b052fea06c0c880bcb5fe42d8c3ebd96e1c290030f5890d16a688516d59027d8919a92040fd76b4dc17c7e612b0d4d1aefa11b4a5d7d379309b89532f47e05e2408b6df5754cfd401868fc46cd9f41f40e6ef4b58c40d49e8cee8ab518659f6bf658a276c0c9e85b13525581c375b8789841907898449b0e7dafd8190f51f8196f70f1db09a560164d9c3fc48cd4ba86d86a686f2636d8c3d0f51f8cee800a5e575b0e05f741789190cfae7d00f53121b8d55d5f7179353045e301ff271e00713527eefe0c81ff26de057ce85d708efe930c8e7d75d3d9fa825ebf39ed8c1991db01496bdae9b85e0cc88295d1129a566707a1ea3f190d5b1fd15))
(k 8 14 0x463ea09c2c5eee44826c48fea2d48068febd82b0d45dd00efa2684d12a0e0803a513465ee2403fb26ce0fea6c480febd86eea28a8051cc482cdd09361670229b971207e47aa16f60351c05918fa1aaa578a20764268faa280d5b1d83ee08cd8cb8e725029d7195d0463d393bc941487e9b64a24f4493bd01ec4f78c839ef935b4bb1c11ae59c106455593d05b82825f055592d97d9b6ba2545559a3891fd7b0b69626ac57c6f12f6c2b0c8fc3d0c86ad8fea28a8ad4b0cb3d4b930c221184f64c32c6419a3d905a42548c9b7463d5d055cba3891fd7b09a6dbd8939516eb52f2c6f190551f5a32b450d1c1bd3bdd17)))))
(br 162
(br 160
(br 179
(br 103
(k 8 12 0xd93640fc7c4a41081ca53f48d274a47e58c3e42d364340a485a21f92d12efa1f90d1f505adf614a7e85a19254347e58d6c1de98999d97064bfb6200db95983149269616518097d0d07c523213c5feda600ebea12bee822606104fc0124e5232bf9d70b40a01d3f441092921230118fc82848e52737565340fe992e03eff78ecbd359083660a0e25da60e11a886c018c8337f24b9f484d39ddd295d)
(k 7 12 0xb2e82bea02aea881c0ca89377403288d34b819a6972fb588eb00fa52efa055ddd9d11a9a04d6c30898181086a75f5777402ae84d5f7078cb84d0feae89f46afb85a08381db4cbaa20285f4816a0859091b58ae036c410ce8641abafa0995c169fbe865cf8f8884141c6c23046c6418d015ad80c6c35f40691823130305b9))
(k 7 11 0x2341c100f2f3a4a0980a9d07bcbae841b937423b91308c0a6745d6c57e5973b01b9d970033f07b80d59c1974709f9d0b73b2bb6374171b0bee270b8daff848981b098381b0f90b9ba0385dac36bef3a0f7975d7d01b2e145f57200ca42c8183d4365c0bf47c0f50d979d5fb00ebadd1341b725cceaff8b905f6b72e527603b8c11a440ca42c818f82bba8187db90f50dc181))
(br 120
(br 153
(k 4 6 0x82a448dae5161f223)
(br 181
(k 7 10 0x274e79740816dd0a93a8b1940ee62401054bdb9ef0d887b90d773de058dc08360efbc369ea0a9ce9851230540c159d2f4ec0cd880928d64546806849191a07b72e2e006137a1aef46b5f7ef00c6e84aeed8032eb58d83d6bd30021f25e81cb91a1950d1b7ebd817d)
(k 8 12 0xbc09f4362608c96e4025476c7dcf1d8171f52e8f409236b970479e3b02e10a091b58080200e88158917a5265068b818097d03eceeeedc486f05203177e06818bae82a89710f084b2806522e464088ac1515c98211e793a09db05cba4091b5cb803b920806429565c521ac8ecc14fa1ad5459954ff42090b5e38b8085eb833c04146c9727c8053fd1b0b00a290107dc1971f4d34b8b8087cc581f71ac5e5c2a7a003325a218280b1a05da65b7a060522e021690c298d7d5d95)))
(br 170
(k 8 12 0x17c8835556c2f1484e29c7bf02f9f1f02c365417ce87f85b630fc67c430890f943292f5044c587a9c686964487f9380ff224fadfa7e62dd280ff0f5c30d4d01a026b05d13ae0bb3e3e0586ca9bab5268bcb9e10253b8615cbfb417514b17d121fe3604834d508bae0fa6a08a81967403258bb5808579d15ab0975f013ae2a2e0b95c270902fc205f84ae0652a2460a65c9d2775414aebe8015d1753a8b2fae328a416cec4c2345974bdd19)
(k 8 11 0x1ac050634270788b99d2087ca293a6fb13be801dd0b4320056c7abe0b6f4294fd04df9ca8b61900e747a96132ba3216e645de50d0061b72394fc41cac5cbd00b2c3d0085807cac96e74b9010ff1bb3a3d2097c0f7943fe3ee168c3e50dbf172b08a6510522021614514be1fe01d3a2fa2cbb04054880c04ac6c9d01f030fdd2c545c0fc04114a504544b07e845290047e75d445c8c14e7456241e95804760a8021ecba58020d87c802065dd79ddd1925))))
(br 156
(br 170
(br 204
(k 7 11 0x19c671b05c670ee2fb62fd9b19cb2ae324b89b0cd58be14670d956323e4e12f0a2fd9b0ce2f2fd5f9102bb3802774bc4ce2e33bf2e1ec4c0ba90f62e57975d6504bdd1905fb827b3149442f786c85c13da5817853b130ec4bb211213ae1dba80cb2cb85119a99d5d11)
(br 214
(k 7 10 0xfbd80597dbd842bd8fce78199d012461627644095189c159cbf42468ee50a7bd94507c3d8980b91451f903803fdfcbf40c0c8bdec7d54942257fcf6360c8898f058dd493a4eaf881e8cce811191ffc7019a9118fdd5d)
(k 8 12 0x314232e4bf57c1d86c4c9da962803bdb58245d9d975718acf12256cc032ff036cfc60af965f0a2ac647d146c87ca4459966ce2fb7ec89ba4b915ac045168ee48cbf405096bfe3e13096de28a060d8571b0aa0b724a0147e5c0fb788dd0488dfa2bd88a0d80ade6e8ca2424228cb58a90aece3628ddca3ab014a20ed72e498ca33bb3abbae25c8b2233cbc4507a5f9e4f0a012067b688f70a96d90d1bf7b097097b0bf67e2574b854527408a2e12320bcea24bfd7444856788a37c3fc0fc4c6de3bf3af72e00f5976b9d5d058d)))
(k 8 12 0x59173f22444088d8573f17445040c3d17dec170789125f671b2ad047cdc04cbdecc13d8593ace17e81b736c7af3bba322e416c4c647e55455890972e96626f62225f8c048d89b382c9b283384d949441a39d816bda282fd96c6cb835e8c5bdf97651c722065faaa16af63d9fb81cda9fbebcb83d848996a0030939b5d79700ef6032d48c1b89ef9c1a38ec1eb393a08f067a2313372505c5))
(br 171
(br 120
(k 8 12 0xa50b020dd9b29bd450477b01a771409a3af40302dbe035844d6e046765b9890068fd41c46d72e71dc838c2c8f7c42858bf09031de12f6278a136170a16a724aefcb823cbef7c244c0ef41304b97d90858530b04842d6260d736170a4601217bb5afdcb97e4f71440e822606082a21225cc623bf0fc40c02efc8e15ad7404146cad85d1197aa1ca208db65ea53b91bedf6d5439444bed9bfc1ae5c647e77400f6d4d0372b6ca4b8cac66d81969ee89835a082cb818db651ba261aed65c148ef40c817749d6b016ca2fd274159f32e0dc7e435ae8280470ad6ca3f2588066f8477ebad60b2e059ac066e9184d82b5aeedafc826c842dac0551410117)
(k 8 13 0xdd5b65052477a2e10a2e196163cd90cb9b8565bf2303fc1fb8fde81c082e56e045bb203e97031916dea691211cac0f5814d081b91744c381317448dd5702625c0577745c14e7574271232061080b6b00290ba42dac0400ec8beaef4489dc80144e3efa4018287a8bf57795141230b60e050b97c2f45c67744e8b93a365045c0ad60ba75ba235f012d371ba5a0330a164611ab8026d65a02f6029df0743030c25eedd085ce14ee4013db5c28581682460a0132343b081361530b1ca7f238d03ca5fa3a8987f21383091ceb6839d89c5))
(br 177
(br 160
(br 126
(k 8 13 0x77d0900b89b280efad72e0426bb7ca80876c64244c5c10f3bae0a0f6b34f54b94f6c1084898bb281b0521af6d60f40a56c84645c2400e5c19b3126522d81caedcebeee8db171b7d61466f7655fb032ca0fdbdc7df6dd41d5ecf4292ff912f7463fa02e43260b8ca9ce8a80b6b4e800dae4c00c7dc4401c8908d8389d290340e5e9190deda9ce81eebe843eece823a349b586c14530240fce5c246421a3dd04d9d3d8fb8d335d16f7a214dfc7bb589b1920c8b19931b1701)
(br 120
(k 8 13 0x2cec08033b73aa600c4403197d651ec479d81d7106890300c147b44c0801b8e3a88c481ea7b831b09375adf44c01a1ac5c65eefc059d8111c04676056c03eed6bee478e57ee740df65c014527b17410b62e2885efc0a439655fb171900d7b7529c48491eb72256c751d5bdd7ec0480507448fbba9476c087a7743ee0427f652ca26c94822ea60167cc064a4090dd7bf1fd9d150a5a211e0ba202cf9ce80a27406ac8bbe81c1803274a40314eebe8063942411076500253dc675d3a5f2522e1089d291105bf01)
(k 8 11 0xd62e0a8176b01ab02553173e95c0a45d9432ad87d094e8fb88a7e800e88b82e3e97a948b60a4053a63848bb2dfee81954c042b6caa7b73bba0a7b6105afb6bee12afdce8ac481b0ff6cdd97089195fb159d18c32835f808358233bbafa6e8b80915895b0d004016511f9bf016b1ba2e2fdbc2b879a0c054424146063ff29011de53170bc443ba0295fbe157510905dac6426c0e2e020212900a98b8a829170bf590284819bf1701514123)))
(br 170
(k 8 14 0x338229a275446c044b72a106275e7419dac23ae19ca56c6bceafd8dd9d5ff00b28c8d79d19d1227454653f428d186c1119bf0d67dbf026256c6b05534511b0c7170f503d624661434015459c162887084b38bb787b6b05c2a2413dc5e22eca00beb916ff842454648c0042b1eb66e8451715065a7beb9be1ea2eca03202361145c5432c2423eb97883d45d941b00d597b6b25c97d705f6c74ba3c6c059c15befc111ac0cdfbeb28160a32f7ece0b3a0284c094eee81926d4e7441091589019011b0f7ba890658c8dbd93e60a6fc7c4045d940d812d6f63d8a202160a0dd17197b158593)
(k 8 15 0x818c82e1a2d026f6f76749d1b650349d2d07b411726c532b81825a98b95c2996cdee81490a6d4e267464549411a088d8b80baca35af75ec418d8111b0b2741ee0f446fbf1b6710b2e11df88f7bf6710abf1f146b4c428f8a365c13b3df1071a2ce161c85137b6b01053749d1700416ee97ea24faaa0446c2165cb23eeb88385017b6b12eb20fb2ed7ae10ad7ae7b148085801bf6705651128a14a540a3a9655b6d8febd83fa032b63fb4641450b420b28c808b8db1af46db5fb104046423cacb83bc645d12ca057b09052a61edf4db35c94f7123fb741fe24954c5c640bb2801bf05679d1593)))
(k 7 12 0x115540396de822674345a4e87c64540a4a0239b4494de8154b2f73a2a0b26275ae0a0f80810b5a752c02d3a5fa06037a4488de4dc052b89d0f58909ab2448c91205224647c288c86cd64112eb28d7b234044c0c01301516ba3230b90bc6e44224eae4bf66c4edcc48557b059381))))))
(br 155
(br 153
(br 87
(k 8 15 0x7b76880db7e703a115b12f536e8a56228d46e4a0526222912522ab28d0b6f5e417ecb9362d56c8d7917e84d89152d292e5960ab592fd91ed034bc035f41c231d1344d710fe9a33125a062288a22bffbf9ac07cf244520e96c681194c881d4d2d5b07f713e8683a0565c1cb564ad54139180e1b5a968110e8bcb445ed03f42985d196a4e471a07ec7ce23114b40189c27233903421c1cb47f0d1ff01f392956428463f38e0704397bb08684e460396b887e82e4379c8ac26a1a88a1a9fb9fe84497e92bf830a29cb5aaac85a86f385a139187e8232b17952c26a01a071ffe7046a6724b060a2e48c5cb08a85b9889557b4418685955ed2f81)
(br 95
(k 8 14 0x2240687ac7f9d6de60b4745ea63b50c32032863a5a2ce64861aee04a0305084b41c5e00cb5843b41435c496838072d1d19e0a5f5200df400dfccde61931f8436245e10c325a30df43475dd8c890041fa9e20bcbdd841d1c803acf0bb5865ee16875f4058735fe5ee216c4d4c5902409f5131fe27af502de60415ac4968129cb8f6839da3a5f5361908968e854c08b5c4bd4c2046faff712f610bc5522cd82a868ebe80d7f3708aa3312ef221dc1d034349822c0f86d40fd2253c427baa24fe43eba8fb13520e4d9340302889964d014f223a20166c414d0dc0a23663a46814bcb4129c42645110a6222ada83840cd89e14222a82b3802acb789171112fed1f5)
(br 119
(k 8 13 0x9a08d260a10c4b387e005f40aee1a02fe9150e97b2fd561034e92fb3f30049be719ec220bfaa9260d5fb1265e0161d223fb18697dd89564d97ba84d2b899d01fa681a182daa93a1fb526005dc1c43f4031691610d0275306787edf8d49c6187ec9b082855050aa0a4e2ab8f6855af035530514ac2aa4e56461600d0c1123768029591bb72c0d2f0340424e0506bd9a8294d0343771d)
(br 107
(k 8 13 0x416be787ff6885fb1e61c4663d3c0c03252fa8d2d1f4e2060219e5677350bf4be28f0981813033b0458c97e814e29e2bbc8551d96cb9ce180a3c95833da0d4641aee0697819750edad9a5a0180656ed19a1a5e22cd406a68640ddc26988061a5a1e63c806ee0140f2f0c05272464e3e9a891af0e29e1d948c818320062d4f7fbe92f5023f63887b80a9d4819030aa46118aa32a6562f001cdc280689291901974acbab0c35dc11112973eaa8c80b861565255aa938aa339a5a1fa08d542781b9ccf55ed03206019580a0c81f6e5866b8807db225e02a1f28200c47ac2996e440623cd2d25)
(k 7 11 0x768fc498611fde90fd619863eaf6014340d3504a0b26224ff6d61847f4932f70fd61bd96d8c1034687850d76c8804f252f7752f0451517e92a0f68c302f5290f361bbd589a26ef9f41d0c892258c89a32253434ab1903)))))
(br 156
(br 202
(br 95
(k 8 12 0x9102c0833091a8ca35122128b030600d1a5ac181f283350519d6e5b0135fb2d8d55970bc19848330907670ce060b65b2f1a019a82f1f900edd166c0703b325e1987322cee201cb6c603c586765038907e33b7ce8a143291574f102ce2ddecbc0bd05ec1223a06733f6121eedc4097b09fc85700cbc44c35870b4330599c16d42f5b872123a1ee018029fbade6c2f417b03f947983ed8c41911d39770f)
(br 119
(k 5 7 0x768116a460a03e440f3f07e40b710503007224b82aa80ecc9783a816765)
(br 87
(k 7 12 0x609d097b07590f1c7064b8551cf238c0a96adcbaa80b03f19c67b68c68150713bb617c380e2a1d095911a5a655b0f3912706153ca041956e5d56a4791060416839060e9ca5d943c07f2728e350f0d6634c9685b0f659755b7)
(k 8 11 0x3c0c644db2c9b2d19299c82f29e682d5503d9466dc197d32f9a1d8582dcdb28cd482f54f007222d550063aca1540c4b96d8c050315e47a6a427818f32200fa6a43313c0edd4c0b58e6c191d2d407564983819b733c39d09d4fcf3283b13104033f7b0703f8b488381d072306a031fa7a0d4ce43a83819391d25c3f0312e3aca610f306557449c8fc1a9da0d054edc33bfc83b231e5943d96e5d549d498640e648b119ba5ac7f9ca3c029185b08a68707a909))))
(br 172
(k 8 14 0x30d4070a03ecb26aca1a80c5acbc68284e2d40c460a11b290a2c818970f65910e16f1074e40c12e599fd1d09c6968670a0ce759464030d48e0385205941a9189b6f527c9277ee1abff8182b3eb85a02ce8075f109045a08c8e80e9d02476a407033573a246d465168c8e9ce18b6054153f735ac8b504a3ad9c8a3a50250417e8ecddb9e8593fd678678d19e7c1432ed41c3a4682cbc05679b019875a8485eee82361190a7ee178fdd64b63b1943b0567006014ff4fdcb6c233c28ef2ee5ece301397890272ee273a5c3c0ccc99c4671db9ab28318e8c813330f12d2b)
(br 207
(br 146
(k 7 11 0xe207848189e8546774650466a027bf6c3b13530ab380adb964f40a9ecf81ae8b2b1a44bc079231a9e88a0a1c1283511e353438d8384e123320256f3d3557652f035651b06aca4ece036be29d8511c129b2d0d438898ee5f8487a3b28c8191a988cf5ba0bc85b98bc89435025943cf40300d0479e79100c034fb19682272f723111d)
(br 160
(k 6 10 0x4687823070369f1b2e719a8280a33b086c026348cce298469f208d4c24440ae888cfc3f024594f9112d074700e7e0bf494038323aea9d4f1c682f222023094f130503)
(k 8 12 0x540c94479941d59030f274311d4708c7e0273d065b65076cf23050c4cf2d48a250273c0c77194251c3c2d4fdc0c67849182eb8580ea38b73d0248cd5941a9e8ca460a11a460a0756a1e0a967c2a35aa7818fd81b1110a4a0f031725ea536501f16049182ebb380755de46aca1648a2ce7878b9a509ea37365cb8a7819861b71e68fb32d64c0cc33b106e73f7106231a3093dc3ee061e278130604613061607ee376a6b8eb39a82805c317dadc0dda80fb71d03dc5f60743eddff62c0672c77742d584f403da8746d5c07014cace0140c676bb0d94bd41b0de6a0f6a05aca4e191d09477b)))
(br 187
(k 7 11 0x1725f60a07acf7ed708372f702128f73c0ae0f8c38bda782b1f91e6dc540a35c94158fc9c6e6c41ed482b1f93882b1f9388fd8110468d9edee5840c00c74ac471c67113c57dc440c3c0a0157e1c4cd223f6ce2fd6427a788fc84159b77b811b0073a3d0678123dc97d82446e047ec15e1605ec429e8353d074bfd1c1d032bb731)
(k 8 12 0x598281b592dd960459c1833ad8d83707024a0f69e0b2e1720ace19c146c8502e783d67158b4250507094128deb88f67094aedd94d47b0ac6bc19ed641c129b87a579e198240dab95212f61985b3b128e84a7a56ca8e4182a8e16e130702014d51213c424dc5c9fb972e2f619ae408b88e95a780e959e83d848fd8d8710b33dc878184f12cb286612918280e8d87811c6c1cc4028fd823721e17ae13cf2356513c97059a8285c878548e8ca7b78818cf18da8ee0672f74ae091d0ca12268ef603aca3d0746c3c0e8783d0fdbcf11e3e24e8ca7bb63b078274113d593132edbcdb8ca03b8601c24f76c3c01d4f6c0cdb8e988b731038aa380f07252be7)))))
(br 180
(br 146
(br 114
(k 8 12 0x25530b2a817d22a817c604aa61626e20a6228229998380ab080513015554e8c3890868215538812b890a985dc867b900d99b9010861a5ea038a83b270e2720ed94fd4826608666723f5085041c0f109c842d4c240881a015c49c056304a1f102f082f9ef1119c255b87c939490bf83201d0c445bb28389c84fbc4437032ff6e4e42a61c44c549faa7a87e60a948de1da197b82a0c87df80a2d026a6762197b8130a9d949fa8214ff8fd390864f7204272e2570b091d)
(br 102
(br 87
(k 6 11 0x24e44a339e44a6e03988186e44dc487070482818cfa8899c3fe37d54bf455250221e3143b700f11033df28554f5012860b271fc31a5115b)
(br 105
(k 5 7 0x4388e1bf9dc10c770c247100b1f5710f73addc7d091b)
(br 186
(k 6 8 0xcf4a434f504f9bfa1f197a81d394b9ba1dc30d84373be5bb441b3911da21286d14b9131f511)
(k 8 14 0x4380200f0b390e0913e3fe871b1103f9fea7ea7d77cdf4d01def1b1143036b9991fd0c0243f474431b19abff73161f210c747f02ee41be4ea54f500a6cf8aff809af27af781c52a382183d6e53d4aa0380ef88e17feff085ffd9229722622114715ff430366cdca1f7805f1a16e44c9c7d4168fe87bee104d9f15ff0993b1ad87704af88b909c104f57f8ff97e40e84a1f78a5e79f2ff112362adcaff81c431dd6d8c092742f4e8e55f109a9e90720907086123b86013a1cf984f7855cd09c244ee4fd401c2587520e87e87d2ff09b12bfe362a97fc5505f686652acf989e152ffef0ab9a1347fc71430913b91f57b))))
(br 126
(k 7 10 0x2a9e843089ca1c6c1b0223d7d19dd27421ba8a67a360d8219c8dc58f444319c8aa7a438da6838048520493b7ecc8131a1e20963534791e81eea831a553399d0730e3622660c67f118f6d0e6c18c583629989984179431101d1a26f542727fa0888363907d41b89d5054073b41434d1d)
(k 8 13 0x737cb2809332709daf070e25ea014b78fa8fd425ec9c7484448182401cc8840f0a0c2724fd3f507a8a47b0e863123385274d05b0fb01d5ff2cc7d56c017b19c29393e0db7c81b332705037360e83a72132765670360e3c94c740f20ea63b160c54c127a13a0ea603ee72061266220e8f431330533133d10219ddd26c740ec58f4664f0a07a3e2430aa07ca3a3384a8b1e9de0e4ffd8c7ab67b1d03139570f5fccc9c188e8627a062a6ae18bf99889480ed4c9c4f8fe733a22661884c4dadd489b5f309808e233806021cadcd82903217f16e621987bb8133b08fbf390f091d6519))))
(br 160
(br 126
(k 8 13 0xf57f40607e80fd290659477640fd032a7f87994edc1fa251d094b6b73d00a1f19900d6c07068f46622362601c8403908182ff0f0191d6c2123df0326605085565206a647c44d01dab1907a0e420d9959021539d14c6c0966c74420da7c49fe254d2f1042a60854ce3594f0bfc945265995b0cc330ffbc81d8b1e8f2660a2c80e9ea52f1a381f64f504f2f90bfe954c4ab64c829ce999c6993da5590311032631d2339)
(k 8 13 0x2fb9c9721a065c94823b907e80db913009c19e86826d4c2c9b668859ee48ce41423c34a4034738c4e9c811e30d030064623f843e20e70d73c61a5209ae40770c08e3ec4d4ce56c8f098134ff04d4c1997b8757cc13298bf4fdce6dd94ec5b83a72ca0833f7392903f57f39030d7903d677186821792303e21a07c6fcb929231303d0f501b381f1a51bc44ae4787af21f1670d0b2f20f88081f121bf004a48ce4142433224be4ca0244c849c8e8521fa0280a1fa0fa126672360264e1217fc9ca4034db90d77))
(br 104
(br 106
(k 5 8 0x36075390509d1045b085dc86dec52ba94ac29b031940717e93f46f59053d)
(k 8 13 0x28ee4458d800cd8464c0628f7c1a938b1361d93859c274c5a6e8c8ee454da823021508a27067a0a2fd1c47006edbfa973ae5ea065fe5cc087ee3dc78231389de10d290e404d4ce56c39b765bf0521fb396f80109b2d2a6c0cec710b929272337c207875cb9df7f3886bc833711081ea9fe0dcd81b33271721b018fa8f600ee77c03039cc58f4027323a363d330d06c00ef80227724d87d40c9b03f77c4dda854bf01398b03422205ee0cf45333930079d483f49c2c7f26e4c9ba31fc2f76127b92305090365c86c0c2e49ce62c660a036661d8e40d94645483f4242154802d28bdc243f4748bb90054709f847d443331b0d77))
(br 97
(k 7 14 0xab43022060447ea8bb97b1ecf4341ac4e0c213a42757ccde784477724600ddf438100c1189c1a525cb2df9ec191189c030de50232f904e337eca0863c061ab6760662f19906c8133430d26c5f20ea18b36f8a57fae42460a121d3560a0ec9cca3205e6b6363309c2181a6dc86bb8660e2220af64d8181b1ee88871b330134a06748247a438760882d2dc8d5471b7b0d2f)
(br 90
(k 8 13 0x661a0750c330ee1bd8268189c2cbdafc4d03139480eeb8188854818e86848a81b0d5580b2c6aa061a3a2a9988906ccc377c1d9481b89186063a1af6ee08e3a2a0e826361e0181e64da98e86cc409634bf40e852c6b623a902697888929215b2ff166340d5405f62d8ffafc81d975955a91369e550e6742acd876823b86054b72fd553d0069e551b7b05faaa3b0ec374856c4f231ff2dc4f0793a2a731f2b33e81815390ec47668e05fa7ee9e558ddf2d)
(k 7 12 0x1e9c816f0ce42300403e38ffb73b06610d4c8ce4142406ccc9ddc0b206722fd970068607463b53923050cf8ff20db9d968361b37e5f11fa92e46760cc340523039b73b04c43119c82b7e180d458cc146c240d93bb877970ef2e062fd03a46dacbd48166d40272360e566a4142766cd9b7c33b2d7b))))))
(br 171
(br 119
(k 7 14 0xce050569b121b8060a02d841312226b52708621bd81a684c486840a24dd6c892277c0268f1f505df6701a1209829b818650f0bcce0a02c2625ee4c0b0930b3f09c82121e053270b2b034820ad54b50d2709890136a37d0c009480366678e90483b5ff7e64fb01df0a4e6fc0277cf6162be72719c9b19386c2090b930523)
(br 91
(br 183
(k 8 13 0x501554056c80a7204e463a06811909866fa45eeea03cc9c211901e4d4c2efc231d51fe19c780b2e1a0e31fe8f1fa3a046405091932248d4c4c0798fa80f86118e87806b8adba85ef8ef0d0ccb416c5ee9b12060cd5c0785b881b124656394812074457295b0d498213a8680305868067fa20ff7c389081d89753929001dfbf01829192e009c82611d3fc13533907e26119c9fb8713311871295b4f96f3112b623e92d37)
(br 191
(k 7 12 0x1c4ce0756c192303a46874982832ae71df1c4ac118ac13a7bd82846ae0751903118eb8e187f05a4c8c0602c8d5c218df23cf0f7872e3ae208dac03644b50c91b58236b0bdf0061a068323a46560ada28f314f293dee27a415c8867930c818448c8e81c19039260f1210b2353)
(k 8 11 0x4c0c098eb773c4135f701d032102d940b0d3f920c27bdef8ef3787898388bef24dd44601e1ccc3335833cb0cbd8af7438908645a03f7c0300dc53c15b895d6c340501a66275725c06df92e538e25d7e4197f9171231d00e911996a4ccf44805cf470ac520217ef29184f1315e9e0a17cf3dc40d4ce40de4c0e4ddfcdd41230f0459c9bc8c755c6e8e7a53f8e8781d0d0ef391d23570f30638e91ab893078953b7)))
(k 8 12 0x134b4ae2403053940644db8ae14fa626a4930358d223312f12061fbbe2256c1f99c988e19b58666e19959ecb429a784a5315004141e06720cce47e675449ec03cbc4865a0ff0dec64008180d7724c667e2fdf07f86f6160ccb403c1e1c3433192be70712bcb00bbeee195dc07b2958652b117520f77031900eb6095c40c61a2465dc5e1a0882479dbd8e221d471e9250670c8438a1b343209d3ecc64202c034fb8fb2f88c3411397b88e5801050455c72d98c375a919a0b3902cffade6d50171532b230148900d9429c4a38c986f60061fa13c0c962455e684414dc550789a0fd043031953892b2d1d)))
(br 146
(k 8 12 0x154cc551d0521e046dc11290fd35142680be86e875151c07e948291d017d2a8c8187a71aa855018d8c21879e7c0579eddfcf43c0751ca5555b16e8a0eaa81c481e915671c5b809540df4eb03843aa81d679c1434088654c16e9ea14a356e723af202d843205c4aa9e8448e88853890bb9230a6660704501a687d031108e32a76e1e624fb52045d4119d0fd1d0a60e1d08e72824521c32bb8e8783c88e7ee6f088ebd80e24148084219557d1b2d)
(k 8 12 0x1521e6530fa1e62c40caa47531d2246cb400c67265e0fb2289290c8331b5c86bb8461121a065891b08571b0360b265fae160a8365e3b82a0182dc803771b1fb0815b77052ee19068183d390a81e9c8297c9dfb3832c55d416be80c96ba85bd6ff7523ba8cc2225547727be816ff61fba99de900b13918452f719e264d8444865840708c772c5405c9979e95202c7a8b0d610059b932f029031911c2dc4b3912321aee002720a7d2288f1232414c9550020b0611b6a0a1f5640f84455a9ba3a0147cb0431d9b0ee3b127d192d1b0810509f28a2ac277058889fc422889fc82b0801be87c435dc2c0ac981d1523cbb97b))))))
(br 119
(br 171
(br 165
(k 8 12 0xff645c8c0fca45eb40ea1817210feac912fad079171a8885f208a6c22e7e46045fc7e158a55fe92f00b0602d9a585eaa1b5e05eb40b4331d6ee50d2b42bd191103da44a2d220b9fd685240a58dc35047bcac356c052056dce326040bdaf70e03f15a281a18433507e3ff3f94486e3592a5ff5f2bef12ad84a0945d130a0fd1f9dec08bf9dc5e229f8186a682212223db965a846161127442228883dc48fa8b8a80087f74c1722f18e48c158403d842c0fa823e1e95f2681e161a08a067b9ddd3f04d85ca8a6454b03022ceba8580b9d5f7b2f93)
(br 153
(k 7 11 0x1be6a060e9015f44bd89701044d512061a9a02a85b7b98c8c6c8f6021a325e5b255231f95f03624018688cd6bc0041f2fd1a97a256c0d0e9130342d7cbdec408dee5fabe3502185bd052393)
(k 8 12 0x1a6e39436bc93910e92b0d208561107ec75a1285e114d4ad8c15cf8bbe2c353425486b4090be546e04fbc27e92b0daf01a633701a4a06b181a69efc885c9ad865171de1a069f8aa2a8ef6f090d2baf0010b3f0cace204342965370993230295b0d05e8b948098b94818042dc5ce5948d0407f3206867780c8114bd83f5b30c7e066e005ca6a0f954893713a3ea63459aad847992246b8606561a9a0440c2f2143965177b01a4605cfcd12060ca1246035140efc0919417294eb0bdb38ca3291851031302e0601b18db172339379315)))
(br 183
(br 153
(k 7 11 0x610d3b8935f2f0032306a4d7c08cad3c03817151016c2150891f86a6958710d0c2422f5f0346c770bb17b17ca2530d95a49b39265e38918fa85e3885881715107191511bb10102f5fb5f4da240bcf4317b0d8707e863a8ea062f9e86a68ee28e087d0d5fb136a25f6891b03a97d97bdc9ce83501ba23bafbd8894c409c21ef5f08e6d44ee0697d78cf138a422860d4d1d)
(br 165
(k 8 15 0x2c34012307d3f9b1228162b4726f62023381ba208ba326f6518cf26073ac2458dc0697aa2c9d06e1a9b19dc2224eb3f45f4467479319e8d841145e4f2c5421d16964885d6845610146c80c5ca8aa53308c20a1c406a42c03154159c207048745b10152f56105cea5c982056d2e2c813893472c0a585869781343a1667354309a16009bd686a688b8c7d10540803c3d6f7b323d8858d8450b03a2e6e9a1aee1f413b39aa18434d234beb459a592a0d786dc418f896d2cb3678b2b6ab0e3b8220be3db85e43bbaa88a9d4b1b0f2b22f1f80317774d2c5c434008588aa90093bbc0d195ef3f17af0a61617a3232b)
(k 6 11 0x26460a026e08b4d0d86bb85b0d1195ec8379307b0147dcce19d662c264c1587b8b68e9a1a0164c0454178b21a8b02aaf97d7c888cac1f22d2c1f2b15ad)))
(br 175
(br 153
(k 8 13 0x1a561da7abe5e2447d47aa20aa5ea22b40c3dd04891a8ab061aa1c3617a6ac82f0d16f5a9b2fd448521f07d5a7a6a1f20aad817a080d2f63af136a23615a681ce82371769db960aae20975ebf5b221e8697811cd84881d6afd790276aab8a88e95a0b35a3e5fa0f9a95a2fd9106a2ab60682697d47e41e2be4e904d6b40c15abe16712b2891808118abb72c1f03482727e06fb45f0ab3a172603dd7c0faf8220b3a07d7c3d711d0d2f7b)
(k 8 12 0x2b002563e12d441180959cb6407b26ce099ba8803006fe1a9a562a02901350f717e85f2223010cbf5645206562b5a08b2612e4ec433c9b281ee8d9e4d545417e8aec441145146c13e5ef67a41c8aa8f60f4747c25a99ec820567fa4113888e9cb2b8f680bd68a305809195865ed09d93488e21a162764d9cbc3db8876bfceaab643d1da073a8a575200bb45f4e8be3a14e4c1a910b0ad35c13d2f039d7351c4918d030d43bce475c48c5f7b2b4b3b46e24cbd9c0508b3f0a6f11e272c1182839013515a9a01452b1531))
(br 179
(br 165
(k 8 14 0x9d4b11846720fe4a4234bad0e410a222e08a2c347326f602fb11179306914b3ad0302dae45027291714727624139236108abe9d0b8378bc9e5807fd6c38088bd8962639d930dccf46c22a10e57b0a452eb416d2d7fc26858183fc340ff35217222f9523fd12d6c2e2c2f8a88b171fe57d2ec412c2d8e740356b647d64cbc0066ace860b9225f5a02e2c3da686ae23dcf8389fca456cffd7fc350ff0223608ad6fe3f4d030d0689f8bd7829859cb9dc41f8b82e8c8cac2d8fa2759d140d0c2f04d3f503056521aedc0cb6c73a09d341fa6d5a185f235a12e040a2d8358bb507f9493a6101fe5201a5d88d8178b4d0d77)
(k 8 14 0x2310c0c08f5c617b05930b0937b1182b38aa56ca19c7b0d01f16f5392305014098291959b8a3231781b0d77154af642b068518ca1f09a50397b6117146c336cf261dc7e4034d1185f6d90524673266e2a1b80d9f10d8cd3fea8c294fedaff86a05f357dd4626068fcd781a06919b958032b0ae5c9725c98ad68821515825eda06b481932f04b0b67ccb904939b2fd15493810246bf6c9197ad2f5f0ef5a0365fdb40a5eb4bd0634006361aee3749be87906c0d44018f859632662c35265e138e3274306c35dc17836b43d86a695a36566a10b0246790477a0687c0fd906ff47f948a7889c0806d8b186d3c0c812f08c1a1b00c2335512b710ff))
(br 165
(br 146
(k 7 12 0xaa46035dc8e1dedc155b350ddc11fc8fea59daad2383f908beb5daaa0a6dc035fcc222b66bdf27a1db5a9616c35548e152ed309e88edc1fcc2227ab66a5fe7685b8d4ad68598ff96eb5daaa4707f9b04e860d4d3d05cfe54b0919aaff84bc1022971a1ad4847a31503)
(k 8 12 0x64922de65e02bb5849b26bb83b605842a7a1dddb03220779d030287946b11513b22230540ad1b09ec08fdb38ed0f035c3c0f6bb814c0d1903962af60abb4ed3b4158c24d841405e4808d4b0c0f69962a17a835dcf415239503401beaa584374472fb49106af41107b62244bcd0f3a3f6dd06c09783594a183435c09f46c35c0c386badaf7708e7a19cf4184f744cf3b26023db92cb87154b))
(k 7 12 0xceaad9004d893ac2ce2143eceaa2b2603ce042f00c44ac00c472c1b6720c8707b9f1f1fd04b08587b8856158ad680895f682b23d90860f421a3819586a680908d5461133b6a52888c7ff05090367931535))))))
(br 171
(br 103
(br 161
(br 160
(k 8 12 0xc0a58d6c060ca6319033f35fb01a0625d6d9624018ee3f64f1970b4ca823a31fbc1de907b932901074edadd6ca4357b65d908eb611e4c7e20e13c48e355b6513cdb5b104068e9261953e9b703130b40b6551c108ef95192d29052168eca85aa716b61480c96948ebd8346de551c356505a1f62fc76dc1d010640cf4a7883a420654cc56ca48c16b188c0956f04589fb8537a1b7d31f6775b5fbef0b41a12b7c6474211128246779a7be57004295bdb190064d4c0ce42909303a9895215b29390db36d7dcb40ccc86ad9824eeddb8180fc899a832060af6ca42994811a9a081dbb286d96b440c2dd040d94018a727d236ca60636c0c8c51934129015d)
(br 90
(k 8 13 0x14a98a60a664fd575160c20627290a7362965230092ff0300097ccd8440e142326ce52f503290315312db89b2326d756d96fc5e818bf503be1284a8e0b6a66225293953a12afd8a712189ca4a3a9ee12ae823c2d783aad318b2145510b6e7794d69886da0876dc948cac0d408b7393101d0d39008c4ef1c8046316b60faf41d0d2a92e02ba0b554025b8cb1dbf30098918974f25c0407c7e4956c1c928c6dc0e540f852cb26052cab7021163fb5e600a097e8149c8c56c55e50c6dc149a87c0654329d36e0d5956dca5a15614cb963f257b)
(k 7 11 0xc8c5a155947e632d2bb45f251ceca5fb260188c3440c8cfc00e041897fa3c98880081a088f265a068610d136b60ecb8c4b534089185e1b5f172a0255d1f51948c3be6d74460881ca88a062c23ea0666ae8525d6c918fd81230f7865cb11e3eac2bef726ce4584e0741cb4729a9ca061aae8473f53765c3f315b0d4d0031f52b62c343164844a50d23af2b)))
(br 165
(br 113
(k 8 13 0xc2005855fe3fe005857e401cfb894642308e7dc23305b61c80cfbafc8972c08e6cb47e1f8640fe8c8cd7c2d1ab3e7e8202b0e58db455b81c809688a7e3ee26cb46c809fc2b58b71d0520f3006147ed6e73172a346f50240ed83a16d14732a17a733ee6f1ad9706b299f98231982d89c80a58070e8083f290f194ad0a4b40764dc23046031919a78d19508ad9134323b2bb608a06335222cbd4be22f44743edc230e1611fa6868a632cfcc70d95195b2b)
(br 107
(k 7 10 0x12e9ad60b506241790ead1295af8060896b5868e52d0a5dc0d264a45a149584129004b4012b4f7030caee2d6318e033554c56b28d1e711cb2b0cbb677aa45f01d17705eedf3818021be546353392f79f44b62c64190654c210238212949dea600c472c64ac25ca4290f00c044b650e7c1cb2b192d23)
(br 89
(k 8 10 0xc103f3834f16b1bc0b6b5885b4baddb2fb0667fe1fb0463ea330cc7edac0cdac3dc339ddb450526db8ab42c05e4adc0f717cc1ee3f602f267f47f4c9588c6339ddb450f3240d710ad542b0640c4a8c91a290640ad83215ad87fe9323af108d7cf66a4950a4df67b2fb05f68e1fed1dc4498fa9dca4713287ec77db4b0b12c3052dfec599592cfecbec2789263f652344d3db7fb4b0bad0932fb12737626bdb16cd42308e7cc149b8ad7fc7bb5d1d901)
(k 8 14 0x1a3b20639f99994e88660a72067a2053902db21848c3f33339af93f90fe4344a4e57fcee6c8d147029a25272be600b2d569c99a4cfc4d909646770669a6894af99cc2ea83d8875a99d9b8c1400d980b33e34f123c8f74b00b2a2da5d6ed97d877b54383f64f13188f9c6d8188eb6240163f63eaf60ac642baf2316a7ebd4099a284597ab54eef615a5ea0197f720bfaf9ea8fba148cd53852b1fe5a96a5a19773339976b))))
(br 145
(k 8 13 0x7ee980d5b0f0043d63ec0765c053c42d7902d075100e5c1e00d335f30f23efaa0b53c65dac0a53c48c23070532642a202ba03c0310574174a44d96c7df480a1ea4602a200605012301a0206a78f480a5108cac8474e40b60296521f8180840d44a4511f010c2a8ae8a92103059303f0385144853f2900bdf009557c3a549529f70f542a88291de85f790792e0f9301e21b30382d975523c903c11912d61d971743a1e0e0f81d7b7955ed)
(br 113
(k 7 11 0x13378a083f951bb18db778ca4a3210bbc240ced80ddbef6b05635768c84c8c84c9a0ae8caaf49842a080856ca32464087e3540b5812cb0523ee06c2b5ca8ca06bc9b81489b2834accc168085b4714b290240800ad8cb2cfb87a8ca034cc1ead630d34ac096a92b321f8698466143586a2835498087c37650d56ee52b217b)
(k 8 13 0x24c4a26a4fa4104dc7942d79182d3f3057a6429fcc7a81f89a9c87735d320c0fc9b90a57a6be607e6dc2d0fc85a6a727f2de607e42b3539133304c2308cbec40a155e9323d30279e257a4cbedefa4370a4ac0d16e38372d0958b2fb098f0c63f2db3f335f010ffc4989301cf17be90f76665ef0fc2d9f9fc91eca048ad3fe90ad3c404cc3c1fedc5aca026ee030201ff3501190560c9798953d58e1a9a2f8acc35650ee11632ee2de9d304dec1341013700f9a8c88c042f0daf1d)))))
(br 175
(k 8 12 0x17868352b5503519b71786e5aca00ea4b61fe5e8abdae20b41193cacf23ab2af54f04159fdd1e15ecaf8912f0bfa5d48f2ab654ea4c41aa0818d6336b63f217edb8c8564d03f2af3cf108b236232aa0359e227d8d78619a83a684f59f507e4277843fa3f35e79e203f3a6b64fb11903042114106a421786d780d7520807869a00c1ff0cb56cd43fe1b2ca71232720854c20af8ab8d429453115)
(br 79
(k 8 13 0xfd303ccc3367895679986eae199a89809371987db86384af8815bf82436cc02cfe429b1330460244d6cd4dd976c06d7d482d4d06aee0355c6aa35e1fe3282b0d0345ac616bd827c4cb83a4ad6ce4d40d34034b99e231fbcfe40f6e068090d4d0850414d966c4abd8532f1232726e0f71235550aea21fc8ae72121b5e2a7683c768f8a37a2882309bd97034bd64b7880d093f30f39193de5e8481aa2ed01a03510e403de8184cb82306a881a1201b23be6491b78809df3f30fdb00c9184deb2407eda971)
(br 71
(k 8 14 0xa23f907bb65a605ba40b0f7311980211d780a404d457afd31508f050108c67620460a159a86a82021ee623b47c0965246137a0c4121ba88c85f67fd0066ebe6084dc245e9480bd2855123017139010f4e9d78326201fe43a28163819d30b08c230eb233f6fea038c92b21d140bfd82b2117ad140af880f1e0ce38ed190be90cd052789d58e3fc7ec05242337aed0971a9003b6ef001db3741024ae661503336210462233067db3aae169aa60a0959a9881180823012b3706a88f39598807a9ed71b7)
(br 183
(k 8 10 0x68cbb1310ef1465ec43fc635e10c0d169a2c4045f3b9899801373bebc048099809390d65c541686a321465ebec434c4ebd143fc268581f6e4505b0ff8701eeecb191dccec4c43cc02cccd414809b8575e2046416ad88a069a17aa445db03f6a32f5e1fe0e4066e0debc9a09e1f92f881c48ccb8a85f108b0a2abe064ff61612dfec0fb75f770875f0d2f0cc160473632ea0169ee46335f2d31e9)
(k 8 13 0x3565052ca1e19835371dc093f9336b12aee17cfe427a44c16a08352d04c24cc0447f95801969a808e7651a87988310f70becb0d406a26e02e23a5bc42fd7823510bf4b4df4c08a08e7650f22988a8af2be9a5c6697b8805898e4bf3a6972f5dae20a593a215ad82919205340cc51413d4ac0395313b5c6dc970337ae2120ad6cd30aabeff6f606870cd96801cadbbb988c80f24e526a00cc40e5a86409022ad9003632d31191022ad90b401bf959886a6805631085e090daf0756490e88321895c0fdb96069780bdf065db2a0348c3fd440148ef407ed0971e9a9))))))
(br 161
(br 90
(k 8 15 0x721a87c807d68526a42462dc3f27f14f70a91aeb8431e1e635d045c1a9ce1f08b10d485ffc7f40c2aa289dd7355d03f22e0522e7ea10a09a8aa3f52084536079865b73f500732822fdaa606934b19b0cac6b1171368a05f5c3c089c9371e6a42a2018ee8af840c3163935644400e6e45327490c2842f68b87bed5697e855ed5687b2e58bee971c82e0ff68d594022f988219c8b78ec61471e440066c357f14f70fe81d88c77f107fc7171fd0a5be640f71c449a1a0f84c9c94c5d75da73806dfe73878be8a6230d1fe720fc8995b3921d3d4fd4234135e12d)
(k 8 12 0x65838072223da16e6c3102fae0e225a05a91cd9b1083509835e100b96deba0e224600a5a1fe1ee58be211fc34769da6aba2256768350287c44b4de1c0681a3ee006ae1bd21fe2b43fcbc08a180a58dfc356f21ad11808afa8835871be3fc7eafe1a5601c8c25bf842df5b975e01d96860bf8f5a3512ebe5e1a0f420af8088662c6187373a30ed50c09fe82b23fa7a0e1ecc3035f1860e393d0d2d4d))
(br 153
(k 8 11 0xb22ac0811590f8551557ef5c1bc181530025fa4b09fda05a90645687cc88f4489081f9b1908818e246a656096056312e46b4318f481917102c9895a06a46fb4030e24d8ff2fd25c4d0f63ee31ff524b0d2f0ab365f005a91b30c435f20a6bc8379b00fa87ca6d68dd7c04b401f63014f0282355817115a869a278f5ae18206ab024e9049b38a98413881879808c801bae06ab020af2e062badaf51)
(br 165
(br 126
(k 7 12 0xbe191b811c6af44379d700a5212282fe6a85cd8080cc6af4f3ae0280a78a980b22878be2b05eb85c1bcf22220a6958be1636035d72b0f37f0026e004d4ac15d69775d4c3dc2ec68adbd3ceb80405d68cabd5d1afd6ef39db4b0f6be0afac7b5f0bb3a910b87091cb8f01e5f910b1b1123f305a99d20f35f19a9)
(k 8 13 0x35c1eea90f12d94a6122820f3010df0a01c849b5a3ea194640c91bb616a442bb5bc8519236b52c1c8093a17d7023194103c5dd70f315b1a229fdcbfa1e7a1ee35cd78ff4f5014060f6148c19edc701b0e174d4663ea5fc4b084860448ddeed9500c110a42232471bae06aeaca0a6b634dd2175d2f040c8fe26a7248f3891210d466b404ed0e3db7e2ec29ae2ec78215d3f50642cd6a54cac4b1e825b28ce1e1b6deca1c5bd3eb2567bda3288d2b25d6c883d3900a35112b0d2f))
(k 8 13 0x2152c5e028e5bf0a6148c0656ca60872020228619c101f2276e015317806487952c17eba863a918981343e5072fe0256a26a081110fc885881916704f1038982fdd7558102606c4d523f6ce072bfa2696caa60861e6162a9946544028788a2175d56040cbd8794b3ddb8f6b6cb9607f5c2888ac8671f2caa8511f0f26a26238323eb2ca09806729e57da0ba198415d190048dfc15574654cd40cd543f8cb286f665fa0f8342448504bf6665045350f9010f7ad2b014d7dea4659437ad00d4d2b154a9010239b6f542b28c81365009b9a9685e5309e2a6b20d7192fd1f55edd9)))))))))))
(br 139
(br 162
(br 140
(br 75
(br 113
(k 7 11 0x4900cec572b3240f13087a97817db81cae7c4d134bc525ea0d8bc8300227bfe9f903dfc04f1e79d82f3fb0955212290aa9fa11a9c278c5426899745515045cf133b0795938996f2750c9d0f50a3c307d1a4e3f64504e3e869a108779a612f05)
(br 109
(k 8 12 0x14cc405015a46c3a8ba5ed20bdccd2a3523b83fc621dcd44696814c46c04b507edee1fd48990e34caa046924823490b5a57edbdcb72f700a4a3fa059021309a97502887c8f8dc14009e8992f10afd8236fb288eb5226264847fc1300aa42cb4439f98f4950dc0574933485e4fb0f7133f1b0f007daafdba828dbafd9e825753906a4a2a968eacd0982908057f2f0e41cb7ecfcffe5fd3fb01e7e7502efeea61204c94bf139ef4715)
(br 106
(k 8 14 0x6a268453f15993c280327dc6af4b3c91381f88da6cf8f96603e6efe67e246a54991f8d98fb80d988091a1f7e4c9a82803bb014541f90812073a0b03f0f091b9301aa3a64fc4ed986f4a2ba394414211f09d99050057a993f1f9e92a407cf40415cc4702a2df1a39f813b3548f966db1d9663e0b92c60099eb21f06c5f0daccf807320c46d5c01062be494edbf49c63b086a5cc0ec4c1e360940c00e789616642401e37539e0a98e4c883e005cd8c1b691340c2a485356c39dd803b600d3ead10f00e789a3e07899618dbf49cc1f4d599f0ea8b1b4e93bd201f2b76e6098a5b30f0999025e74dbd2d)
(br 111
(k 8 12 0x76bfa0ff045172fb2f88a85d1ddd842b5115462e53a88ac18489085877b71b2456a511145c540ba0b1a42678587a2f766228d4c21bb091215f0eb3121bb0b0be09dd6ec86d4b10c4174ea21d46393878bb8aa02e3bac2c752a84e05c722fac842edd877161236260b81e8b98ea801ba9442ec405149a41542c125a0581709c2cfc40b0f36f129236100bb54596a622a8feb56ec5d176d4910b5f0c72d4885ba90837eb07e65abaa2c9c2337cf1d516378df5ebd64209cd5688f43c45521af531c64c887898e423feee08c9c07893ad4b43b5488c3fb0f1910b1b0f)
(k 8 12 0xb6d4159762a4e0e69f7325a420360ad384a882b270a41ad172cb6d4270026396530022b460081315473f33f1701b0f24544ec03ca644acc70a400b99a9761b0f431764a149761f8ecb0f12d0b23037e19100f0b91063767e3344c290f513b0a24e03e743f915554644510068a04a383d472294c7e6460b6b28e296f173f151141e938c85d97cc88580f919d18eaa315177ab)))))
(br 86
(br 103
(k 8 12 0x1563539c80d1cb7994f3e7e6068987f313d0c4a73b085312706b4fde09cf54fd22a5388e09f4e06b223c28a8cd590e5b19bd21b691e96652b86dc1f54b984a86b987a00ac92a030de9995e86254d9e4b19780998b797a1a21c347ea060340fa6d201f4dde0684ede627a0bd6f3fb31065440251c6403f482645316f15a7490c73b063cb0ec62de26a20c4eeee544f5a89e361dddd487602cec6c189683f27776020acc43b0c4b6ec3b0eb458f51f9b783b310de76538e361e336ec75a398c3527311443d29e68a21ee6e988e4531e90474f9018fed187661038453ba702debcf453e51c453531ef1523)
(br 89
(k 7 10 0x4ee10d986d4121cc64c7a710c32360d0b04ede379a909de01f73bc70b1dd34646128b7d590e354fa657a2f52d921f11932a5e8185bbfd0ff8f87cc897b266781b5f51adb9cc4ab983987ce8fea37d332bd2541b1fc9632f)
(br 159
(k 7 11 0x3af486817e9badd81d4bfa4343d240bdfbd242506fcd5d12a9821354a94e07de2a34c3eec1c55898453513c590d63c76c76278b14fb5917ad818a86db7bca84595b52540717818abf807b7bca82f95b501c762f152f7510618983fc1f16cd2f3351637f085e373f30702bcf1b838337a59226a6b55d97cf851a90d35d950f2f71b)
(br 166
(k 7 11 0x4306a953e0bb251f3585992079f98c61642152d6128f858dcbdd3e2a577a65d988153507a1e1f200e754f524afe0e03e406a51773afec6025070f91fc900763006c6ffe1eed92603c1d8c7d641fc99f2f)
(k 8 12 0x9def1528eec2b14e062aa202c1ca20230b0149bb08c2308e3c76c2d2188d6c22acb78a807015d8a90492cbc1caa51c16c7f40c941c55fcd42ec947a160f546ac00d66657ac92f1773a21c94b7e93d0702c86a48182503ef30c49cfb037adebffa3ec13045dbbdaf92ff03155123ec16ad8a92ff2a5bfd64d416c24fdc2384adfeb20e1f9031641f9031fbba5076924e81c07de0541c0697ce85e614ea4dd83258e74bcee5a8f45d9d0775009bffb3c3e8e37073446e3b0f8761faf52f1b9f0f)))))
(br 163
(k 8 14 0x1441e29e1c32bf21a487a74ca725518211f15cd21a07c8979ba2b83e423a0afc63e08d5c3544255c6ae1a468f97a583edb1062f7615d46a41786879d87a0be340bcc404afc7222ad7cae521f77017493120da60b0700e869a2352c070f0623aee10f75443503e4e861aa8c8d03f928db3276f4921074575107a2e07d750c1f0f7a55d243449c69ffc1d4e834144c654f76c7624c841a3e5e0a05e54034fcceb4a17a90d20b9a75e5407a91d0d4170c4d6548367841cfac868f8bacf28d5405318dbb0741da51a6d6188e828a3310e9ac5c0412b333a5e1e8b80b31490317f435aa887a233bc1c03e986a953149750f2d)
(br 97
(br 165
(k 7 10 0x645cae228ac2a95f1938010568abe5785324c9326357f8e440aab215565bed245e060d404072a879586801070782eaaa4af82355172d06310c74ac05cbecee544c4a8988622e4d9a343ceb2683606dbed3f40dbb070105)
(k 8 12 0xbb133b027769e0694a9206a8824808baf806019fa8074b761e00a3f24d4f005767612352920b92544495f05c076fa9fa83dc319792696ec3c1d0a2766487a480fc7170ec0d2897c3f0c3bae82e1377d4fd4c9a50fbb5f9d300a920ff1549a9f4602f015ad9877a61e0079386a6978761749c6a1e92be0482f3a944253c0a6441a921eae3ad3c1691878b8d800e64347a5e5d9760a1789236d25bddd43d40a887bf8bb0d2ec0d514507c5b09a992f03158687824eba19321a0b4a2482149c7026514f046361e12ae2884c48935925e2d82f53503490f5f25))
(br 207
(br 64
(k 7 11 0x510a3c62d1d03e030430a2a26884ac30a6968e8d32d07690a3560424ea233cec6d242884aac270ea132242b51d570428e0c89e145a8637ff03c4ac9c54a40309e564e9f1f132420f1146062a8eca431c59bc6f2f565a3da968b8360715c746f4998c5c1bcf52610a18e81c4ab790d26d409c079f431d4d05)
(br 20
(br 124
(k 7 10 0x65841d28d443422c6e443b898b62aea6b0bcef1cf2237c60856c7c248682a581db0da81b5fc887894f081879a37225e1237ee7cb01401f38cb01bf2963b50a2c69103ec696420a24b214924475a52f0de9)
(k 8 11 0x1e3565eb2484168e857ba9a2758c1e24ed19781385ab65e2421901d1a230f10345e01c845eb60bcb634474a6a01cbc30a9435340390934072697c685db514ec29b920a17bc2c91d0320dc303452b0968ea6aaccd09b86a23089ac9211d0ec960eb87525ee325d4e961e692e7c6cbc12868d6548d96861c9468283b49a6076a4d3134b0c33f3133b05e16de85a4696046de25aaa16a6a7800b082851a327d84b4b6309444696817440d5b8b014f41af2cb4320d23313343d0f4c3a7d21a52c132581dbc407d3ef043164588d84bb09fbcf4c42f701a5eb60bcb600e897bc58f4b523a31517))
(br 31
(br 159
(k 7 10 0x702e2a9609151b1033743a4213c214b51e9db0962609edef523abb12aba02a152c6a2ba604f7435d44092d1f35c078d09958e871899a8078519a078a89786f38cda7122b20536f8daec151031525)
(k 8 14 0xa29603547a4832504d0d6eba9474c0fd8a83a02621787c21054bcb407048635b2f0d0851e2334845fd21883bf9a80e06851e9493341c21ae8e9088dbf4d11a066682574bc0701c344303b7534091e9797b866f481c84cd0f6dc310717724bdfc03a68c23d2f9f050490dc30eadff67d8836ee07886ca41b1089221771440e87fb7454778697c203427e6c8978627f0c5dc1d899bacd15d3b72aca4272d72c28d590a5f499a3352c54db1446c51254f09571ba961ac514b22c276c6165813e94bd34f0b6960f5459bb66689a07ef0f42130afb8423d30e88c303d3a62a1f981a635b11815ef3d3117))
(br 42
(k 8 12 0x7485560789782d5b4d1543e178420e5a178a43e1096bf9a82f270bc2f910ac5e4f0a178038ea8928f83a085441cb5a42903a9629e1074a2178f8a7a55c2f4988c190bc564f0a2d407895938a94817a7e98f89a0852c688ae9f483a27dd8aa2bde1198968b8571703857e1066aba58e8ae2fd20c45f24175a74c4a099883908616e81c619f434d06e318fc83e0e4d8d2b89321c92f05)
(k 8 13 0x25868861dca87702a24913cac5887f76c259d9a46c28e784a961287f8b72de34ac0a4aa5988eeb849db09a25ab8622fb6a213f6c30d45a49417311d02537babfc4bdbe95701ca2d20ecb4a22e362612861311d02fb60b98b58860397e9b3e3b863d2ae1d8b8d808ee3353c5210aa8622f4d2d09207211dc0e9a1e826b703b258cbc16ec950bdefc407bb0078322dd8044197baed7dc2eefcdbc008badbfed183752d3e43fb3fa668092800a287a0a574907aff628c7f57cc5bddf78b988a328f0ccd0b80da3dd1ce620d518f14b02e63921e814d2174d00c0ba2c2857250bed142f718b52f9c228b81aae520d694ae1713e9db15)))))
(br 64
(br 240
(k 7 13 0x2ad7d14af2201798a8ba38ac649a910ac9e140008fc8cadf08fdc0c563e1149c833f70847c2d56c47c2109fb818618a80e5eacb170788851cb401f679257324740ede024742f260433a4a9e8e81c936a4d05)
(br 218
(k 6 10 0x126abc60b63f7e1031f0b30e93b790c1d9300c07a94ada89f03a1a68280710a387c5b1fb96a8e05032d)
(k 8 13 0x118af5611555024e11c649a2af26442b27850011da48aeefc60248c8fcadf08fdc0c0b7c23221490069e3a072b1f04501e30427ee3e268130df5c63c35be108cfdc0c2d41c3c2cdbc5eacbb517472d003ecf24aede276cd0d241707166de431664ec63a0ab5231ca8e847430700e86936a0c50c0e9a0a03e5617cfcc7a5a4209d6a2e4605c122a03e75dc48b0a8d58213f508574219105a1e18dd8522d151702e620290da8ab61538915b29dbc57751e90a8a484715026152d690841404dd45aa38a9689fa0a1e0e09e06cfd305be1e31581305b32440a064207eede3de1092aa802e9b48382d172b8951505311d5f1)))
(br 218
(br 53
(k 7 13 0x2782ca801a2a88f81f25021f1a88fed8173b1b0a2036aeffa2b92a5b48eeb81a49010a78b492831b7570c45d4414c34ac0516835476c24adcc43495928e8691d828d25a01a2e5b7a24827ed818b6f4ba3e3626134b426968de4d058d076922ebb89a5a3f762a89a0b989578c007ba1eaa21701ed49a0a1184d13310396822a49880e4a0979c6a6e835214903db0d15)
(k 8 14 0x1343d4329f2a42ae5b7f84b59b467fefc561f074a71f10cc2a70dd486a0b98954578c9c0e8d81c2ba65bc0da481c3d40f56f90bb490eb5dbc860f527210079f434d05012b52ec5e243214906c6118a68e88e4d1de2a420e0b919684d0313ca21d93c4c97d20b53417038c29abf21a92c51af70ec495dd70d20e1ebd3a6053a5510e81d1f0aa490934678e92d9a3347544242107250bee128fe75c757615d0c7f217c5cfec1082dd8a988ae22cec6131171b0d0bba906a625515e319fc6031f01ea37a4f8421a885c9c842fee8311d03a1a682825b0a688421134742115072d3f5))
(br 53
(br 240
(br 165
(k 7 12 0x1561e2381404ab25055760145c0357c368a0682a48097d811f1938af220d4bc73d28a85e561a276640d0061a920697ab828cb0340c21054906a4e5710958b54977eb06bde01b8e442f14a922a0b95868932115c341786dc0e8985a6a05cb43c21055510605c7ed1457240d4d)
(br 175
(k 6 10 0x561782815c344c140396bfa7882b1307a88039589801030ff00d35030f4902f2a9344f74ec1544f9c6daf883c55134515)
(k 8 12 0x1062a2deec3c07d295c3b1713022818087f817014f204ba451240f9b71a808ad185dbb15c834520c140402838422315c3c5243c419d8744f2edd8be0216acd6e01cb56c3eff407cf8eee91a7ad5c0f175f70261e12a561f6e07b8576ed241aec17135a44cb70f3b01477085243c0b8fc8260a4a879b807815667ecc17b09dc07b87a49a80bfe8d803cac2a323f22fb08724619a53c2e9a1140c9e04da542a281906022b461d892770f0ae9277eb0ef243b4d1b0021fe006cd9e9e0035f151451502e921e289342f0d03f43e20a87c8d57c151d8b8b7035713e9db)))
(k 8 13 0x34aecec0aa38ba0f37b7027760eeec3c3f45d8a84f929aec56dc1fb462740c0ebac174d032101d4be1268762e24f58682f4e085450315a302e0b87b740c07828ac69cf30cea079e8740c845316944150781e2e0eedc1d4b214903d0f1dad85b4b03c3f4513b0eedc0cbc340ff02e8a3d15a7e9db1242aa492c3f42dd25747a0845e92ea1e1c62e2176d251407a487a2f6e2a1d96e2a1782dd988cf258f828818c4d23bae03d0d53ed94d4401cada4744c2dbb07aa200c5e311d4876d243c09a073a5e13bb606a7dd35c135329c4531db4935c5313071525))
(br 165
(k 6 8 0x92250be5a050fd0570a135acbe5b8202f0fd2ec682dd803baa485c30ce81cb549050f08a4e0643d45938bc281e24af8462e5a13614dbb70515)
(br 175
(k 6 9 0x1ba2b0fdc570503125548513a5e178ac74923f9e4226d382d7f0b43c2d690bc3347f46b4a1761f21ead77f210507)
(k 8 13 0x21a6b240f6101da9611a592439e02ec3610fdc85340c1726d38212d1741e9a014541e6963072acb5e1029036153a68e3cf1369f2415175a41c13da40ba68184f03075a73c841726d3edafc8a90f10c1796816dd924211584439e0b45c13cbc0a3f25594b080ff0adb908189a17a70543a9680fd3d050f01e5a2e82b48382d1713c050f1a73c169fb91c570503211342f4fb7d20780aa5935840c1705a2f325d82edee6b61551a41c0a4545c514da703c1700a3f255934a5840c4da7054078a4a743c1f4c4f079ba0965ed20fd61032a82f4e03d1c0f37075f7ef)))))))))))
(br 120
(br 106
(br 161
(k 8 11 0x73e4824be3787c277ff6892a538f87a9e83d0716e1e051ace96e352dcc45c171ffd514f3a29c9453928f5fcd4256fcdbc3aceed83dd3128f82875cd02535750734c66a3928eb4833f49a8cd5183b6e4be9d3255c24b39f24c45ce4268240cd3171939a1384d383a92a7c7c3a87894e5352d13e3e251a8283a0838e64d424298a9035fe914ad71f4d0f406a725184c454d38f4d67403dd4e53f5d307f494e535073f)
(br 143
(k 7 11 0x3243384b24a7095426f1a64f38830a4e0754187e5166779253938b3c901d4f522b9f1f04f3e14612e7321a04abfaa39398730f9d07a69411b03c0f74db9321207e484174db946e7a631172d0cd2f925082d10fd7bf283eb529c967c007c6598d25993f)
(k 8 12 0x34896f43986c082e20a7c1b02105d4411f848d225bd40d48d8d2250b4c47307c0c0da98102ee9a78f8d24a563a0b44b4a188b8ce53cf822cb7a412720b1701e968387a82d0721411b05b163b0b4c42512c7dcd7c0412ea9044d3f00a7ad503fa7a826a9f8381e6c30b3a445032e8f4018c7545d7317324c60d0b5f03d2d0de4a3e0e0f8311f53087e8975464af877b4b7a2c24138fa3fcef0904e7e6c37f3d7301cc2163a27c14091d968bdb504b9f8d1f0971a995ed7a9f992324b72c8b3f0b1b0f)))
(br 103
(br 126
(k 8 13 0x22c6b3fd234be400b5802bf4a1e86ac95ed297a816404dd7c3d41daf87a61c5b5938d1e51641ac1c4e353ec0fb957f1c07d9e483d14b8e02d634862babe4e2f8016b4fb1a3cb8ec92f500d1f21c2b2074a03c6b01026ed65931a025522e878545d015935992117c6fa328d8c13b581f6fa35d17da41ac042a3fb2702f54fb6b2f90f283fb06ce417a60198de839bbc40d6451ea9cca43127ab540f732799147765185da315530e88b2fce9a8c62bf8e1a0f8fec0a31f09bc420284bbf4707afee118dc37e37b8fd4a3e12ff29c7b5)
(br 91
(k 7 11 0x16a5e8c8649099c3d40871c07e3f0d9da8284f0f258a17d076522a0f0971605477357dfbc4590a9ca153f794ebf3b66ea096a670bb29a10a8cd19382a0541efe14c562d9a11afced8530557f1e8c2862ca1a3c71b0d)
(br 146
(k 7 13 0x1b4f34c3c295194fb62ea9f4c9c0f938ce0a2c89c391f0841413c580f3071762c84015f039d17f76be6f489a1909c850420c581e64747a62c89c07aa28692ae705310cd27670231171dfcbd43117684cba727192915)
(k 8 13 0xd7aa5f6636a0234c7cb3c90f08a822a9bc1c829fb87e8ca301fc2275909d1c03dffc1d37ebb78a294839e12293e045aaf94d4631c0d4e39ef14d074c1d07a83a347bc3b1fa7214c271dd3345ae8e0ea2e38b73d07bde73aa621081d98f19384653b389a39f2484c4141159c9a5ea2681dccb7f8c9394e58a946134a4dfe1ef1dd94603d4340a362a98e1a2e984a6eed429bbc25edd1e981a20d54ba0a6200c6419cb05abfff7bf87ab56f612915a1))))
(br 109
(br 166
(k 7 13 0x508744c25a90dc76a96eb25f402c82316b0d74236250fa181b8312848218d862373a685ad34425a0212841a902495d41f046124a3a08c245a3f1b0f0344ea7d9f83f25024ff40486b7d086a3579c2335a5335048401efff6e622a6840bf5523fb4aa75935d1c945baa7349d0f527425cdd7d37f15)
(k 8 12 0x787c4a7e014c19fa180094c183425f684078680f0d1f0ec1f94878d20f2504ad21fcc2b21e3eea01b0b833f4301f39567849fe3f949f849583f210fd1c3f410340fd69442067efe0f4fc09f2ffe8e7ede5d9d84a3e1e0de2fe52268374df408734fc3ae9811f1810bad3cfaf09bc9435a45407482020257f5903153507a4d156907a0dd3505d4c7268e804a0908479f3f1b0f2d))
(br 107
(k 7 12 0xc231292b31cb41503e2a0a82b08308fd878c21507cf87a436932c309ca6fc2db275f22c0fe3868ea8b6b034f694b53418b1c72d7658a87501f1925b70029faebb44552dfcac8406b7885527069753fe38692817c9403326117c849c7d09f1c34ac3981f8e1a5a0a84218fd23e1bb61f43c6cb3008cd471500db3030f250509)
(k 8 13 0xde1e0a120fae91fdd45576079a4fa36121a2cc15825094631058330c3c3f10c078490825c73f051b0b32c13d3b081b4ff06c3d4508a87515a71046ebec0541454bad38be378e1a020d049634251b9a95dd804d04be4d4549c24188623609036c21e0aa10341ab0646a72f8083c9cac2d9c0969c99e13f01e1ea2f501e1ea09454bd4147e421f823e975955d46aa9938684210ce80786068d80525a104efa250a1432f513958572c27018ea054bdce62c15a761086e1285c21ea0a054954e3a8fb9ad24e1229e0c1d57f4c0a10d7cac7c096d256be0125394253b3941e66900406a7251f153f4ddd)))))
(br 160
(br 126
(k 8 11 0x268e834a0a68744c1d09a3651410311d871369408dfe4513fb3141351320e4d31c345e0d918280e03909443784e42461cc85468c1e8383107510f475342f00e4246362e092baa3d305c17a3130d166e9ae83e2267607c81d4d2fd00b0f92f1f90ff0ba7281b7d8532262be0227d641285b1d6c05ca474b20b8174fb9507e9f66ab69a3482dc385a498e235104d4cac96eac5ebe821356c461788c11a48560e4d1ff4100721233f05f32230b1b0f)
(br 112
(k 7 12 0x1191761e0f80a0827c3c3d4f4139e8bb27631761e09e31fa81df94f80c8a0f18194f8f81f074ae9232096ec510fe8a21f22301419105f760a2b29111a086404fc0c11d048c4ac8f180238e447e1e527626806012070141e39108f7611a06b22da478c04fc1281ffd341011fa1)
(br 91
(br 189
(k 7 10 0x3b7d0c14f1f4ec4d442b0ac64014ecac8f740825ea2060fc904071b3b026071b28d08084a035ccee2b350ec5c06c35240d237dbb123c67184603ad949d826ef1285b2ff9773c02821499e7505c88297d5d1b2b104a20dae8020fcb37d6f1b23050f)
(k 8 12 0x78c94938ba1487c885d0fa3676261f46c3c3473047a87f4a3eb78d18980d080f936c4d3ccf46836521e57821ca35132b0130d578133c46d08144c041e4a1378467270c8c71b0d3942f57910050d6700b463483c6c014ae069e0fdb3f12f30414d0bf6bdf940d0cab817ea7c8680f1c03c0b8e0cab8d81a2b8ced9f880d01a263e38e3fe3ee3383f72b018c873670d3503f713a1026ba09a7aec410f051671f21ff0a1251333c3d047e288512513392b6f1f))
(br 175
(k 8 11 0x32c82fe33f0ec031160684352b0d0bf49203d246f00cd4bf4ac13a11f09a1d13046277617ea850609a7892620211878294201e86342ba88ec2b8f82f452b86d0c080f93d11878029a89883058d00e1ff1f733c062c8ffb183f2de019a8f95ba85e591240bc0c041fc67e0ac3a0193cbc4d1f79f30034900cbf4acd47c134bd8c1788e36fc28809a8297c81e835ba9b421676e1e02fac1189db87a9a020a06d24160fe3871f481ecfb12c835e30341d7fbe1052117c511b06bc7c25f6e11ac7ba1d4d2b27)
(br 182
(k 8 12 0xa1dd015d824af8080b76ffb46278fe59a6ec1892770f175063b87f7e861248ac0a2ed08086085958143dff46c0f887a89a438689a32638ff8fb80087958034201e20eb23fec60ba034218e9e3f2638ff9580e0787c814ae8082fd010f170cec71f94f056f02e8780958020a5d819ae98570311684690214917a78182f4f0550dd8910fb9f88d45d1042f1b0f9050f09f46278c10b0f1b09a9e175659e1fa656ea134291347dcfc4671a434d78c00f18a271f08029a5f42034f1c345e7b424f010fc4dfa59948b21647fd3e4593f159db878281307aa4b758e6e8d313778f67dc50ae80f1b03f6da5bf53404d7684d20076da61647fc6c3edc0157684010f292b27)
(k 7 11 0xe39131c3525f4104ac077d1351007269dbe8af7405262566a248760efb761228a367180741293b062e306ca8621041f76e0e52562e87a9a1ea085f2360a1e1783d399792293c67180216796dfee30f293b011e5b8ca406841dee8b34d08c7a00f91ff231f11329012cc3c1413234058e02db80d2f06f7534916e809ab8ca48130b23292b27))))))
(br 165
(br 95
(br 173
(k 8 12 0xf3c0e17da8564f060a4ef2417a49283a90838033b2f0848cb45d0b4ac2d0305c0747108ee8aff20384ebea2b0bb920ade4880e46761b51443e490826cfdab24bc2b1d93d7a9f82b02938274925084ef6a254234505c90fe33f20b5845749eb0c9493b16e7992efaa16914233fb1082e4e7e0856a1de447a232783013f5908420e924a12ade0a149de483a908384921232d411ff0ac6122d24be08d1504b412818ac0a30905b60188cfdcb5fe4470b90477043572949134b40c00c1886232d129584a64ed829fe852039680f06c93b0b)
(k 8 13 0x811585a2b0b4815751c1049294503b27455f0bc6d1d92ab85a2e2b81187b9680cd59403e514e92a97db06d40ee8a82063b838113124490184a5667b6c2db708c96863405e5b9e6f8d5f0b7952d234941428636d41091968bdd82b57028b581a2811ea8fd846d60a36ab88a017a2762e0f4ad5c290f6cc149e0c3b859b7bb78eed60a166060a765f62b83e208d86cc160ed40ea49440a4d4de5f3055d24a256249fe451145fe76c07ca78944a7496f0515d2c946b05e0603919a89a8a5f04d2f03b185e078b0848c14070fc072123172d01))
(br 90
(br 161
(k 8 15 0x3a4e00c34849a2fc0692da00f04c15f127a8771f13f5f13b56490a59d044d36892bb09f6c75a8d145b3393b7af8268994a081dab275b5fcd4368183b94d7aa093a36a49f8ab9d0538e3a09eac4292be21e245566d9d091392900ca2da0d495700cda09f46141491827cdb8df825210c2e3845855beaaf8823510e9c8ab31de9f822b6af98149157ccba723fa1d28ca3cfb053821fc2924139eb68fe8659fa88b8efe8b31d8475fedfe45bf288fb60848e266a0a43dc5db70fbb08463df8ac9c2b1c8761ae4656724e52001a3e8dba7a97c425e89cb2829a71e97b5609d463f3d109f2defaa1f9eb919f87a3057f5747f036def0564e290a4292b656717)
(k 8 14 0x8401574900292961495a8403d240c0b231447e07aedbfc0ae26a292564e40aec02cac7303490f7583204bf010926d5b119d817e8217298dbba10ae288b808175b59879760d68a522bb68097d80b89a886d0f053ce5b1749c103b51420081a88532b50807e385a891865030fe16563a328a72b130e89e24b0e6a25f03011ce3f7230e642074a522166d030f49250462e03cec17f046536c395c70af8740b8102c4d76521e02eecc73faf874040d240160f43e4ca9e206be021240c3a1eeea1ab))
(br 80
(br 107
(k 7 14 0x142296b580d6348908567396c54f44d016f3f5ce8842d15c16d49a00e1f1ac92b97af884d050bd6aae02115636117393f501ab6042fe115fc7c4b61a5e6158b58c452ba1e387f030052c0102835c1034916b980ca5fe95ab9149028ac59878c97f2f185345daf861490fab2d0b)
(br 161
(k 8 12 0x142c24a9681aead18fcae0fd6c76be749340f9c9412f9d08ac207aa0d4a7a1b4de0f5611bcfeaca50feac0de13952cda0165724bc5c16c3d522422e9aa7591ab016d4831d74a421a01f92821daf8beae5e1f89b66a22bbcd13f32ad94e1e93ad4344ae4992bb0ffbd6dbc5d241ebf8840f101e2ffa616cfdce55921394bcd42f6392a293f0bdc12afdf784a3fa821e3783d177f0507)
(k 8 14 0x558b80a0e04e211782d24945a1682d0b17a4d5af83f9e8385f3a0d43dc03968942d97cc5b1ff91034f60cac48ad9d8ba0a0c129d36116d940a42f04db253503490f4610f4be742e06a065f35992b242f2d0ec9103ab495f0f05d39128ba1685a78d08920600b27a1ab5f00d490300d8316a4959a82dd84be740f4ac2f038306ae6b7015a1ac859496a48782d9d86d8da1b5286ac5c37c6831c845e0637aea49683d072505bb)))
(br 100
(k 8 15 0x2a1781a978a9fce81d7f90b6be7f2bb09ca44f979f809e7cff25fb60a0b8b5779fe5042707d84c5c13bfbd2a8b69e813eacb51de32702d4227f8da25e7e648541420a88a25db58bb6b08a215001630b673162ec201e05517f909c5fb62840e7e097822b0784e02a2dab6608ee1ebbcf3d01da7ea7f876562a142da054ff15ddce87a80745f462c1d0745c0c0a8197674bb07c8a1071fe4bc0d04b4358e80e9f980805968e87cf9761449c770a9a8a28ab6019d976d6820c24e169f983d27511d1b68a1f9765a6b56be860f5842e7717cbc0543c0b760e0a85f432d1d0d)
(br 161
(br 215
(k 7 9 0xf75420a9835053d0ff5103d6d359d05127a52f8e7270500c0deb0061ffaaae11c34c14b00db4d524037a58d163a754f409f1daa7ada06816a28fa81a2c513d4905ab7aa3b181ff25b251c9d02352317)
(k 8 12 0xa61a9ea88bb2f9d2dc0ff058c1ada30554b51f948a76e462e004a4094aca55c00ca8280208d47051430525d429bb350d41f9c857392fc4f7d40127cb040bf79cb08aca40bcf41f20b91ea84683ceffede0728e01630529614a3b7814dba387296015702e0b97fb18570d290505113250025211c184ce4d4fdc17b798c673bcfc8c4b0e4a4170a5257c419f2ca7455c9d01a7fa008bf824e921f834ce18c1eb83de2e8a19c9c65006cebb0dd50256508c9d9d04233f355b))
(k 8 12 0x20e041395c3f4492d14fb64a560380c9515c8b8e3f4b0966aca6390c15f1ce4e69615ed40b43038112aae168bd4fc0d48d542caf04b502e0e5a003352189d2494148fe522925abe0f4bc05133050c350356f90f4ff5250c6d2585e0a4e4a0f52c104bdc4bd2610307a5f64f05b50632f24818135a8b9196a88085a24892be168bc6810c0e0c5d0196a49a80b068bcb4a12505bb))))))
(br 170
(br 95
(br 152
(k 6 9 0x3807ae8a5d08ba278974382121b72c54ae92efc2903284761f60180743836a0edbfc4d043491f70de30b55b290383)
(k 8 12 0x2f1f0943eeab50305ebe172d55cec06d3d132557a102313a1023514b07d9e36a881843513b027134911851036da15703eee22af81189d08b836da81ab8ffe3809013525aa597a7804a58f9d8459788b49c7a932c09ade3907aa961a23f23e830304a266896baac74b3b573908a3b31c0d240fa6955dc65a48bd7c08d245e08d941a1f5217812290f030478e093b572d45c2c0f879062520c2f250fa905eba1287f88a250f87818d307d87d741789809d5e173d440e4b4208a4ba60074d741f1149412a2b3cd7f42d92c289829d1027855b5702903b3458305217c7aafe8b623610f3b41))
(br 85
(br 161
(k 8 11 0x5f8aa1796c4667a53501f613501bd2b6ae047de51b505f762a87a939de512f91709441eda284eabdb89e2a14513aae4abe204cfe6a08fa4da36ce84692ae1557ec965d154555d17ed2dff42f901ed8b9cea8bf2fa2942176841c4f6d09c214e684a744a1db36d145c175244742651b40d5f1c1c97401948725d1f96dd48b95ea5535053420099fde5a905eb64acaae0031fd3a14541)
(k 8 13 0xff1f418082fc8b381c53b985f910948d4e1fe1f4fdc0f9f890c595be34f4916a9e0b0a7250ff410a7350ff0d60dccbea40ff01c7c1059eee0c07fafb741cd3e0eed2421c7f74a72782f07765e1a954350d57f6944315ed457250ff08635a50b5636d570ba7a881810c3544e4b57d017c715c0917393ea8a79ba035c1e546978172fb1ca785f60087c88d016f50057ef4d45cd2c4b2eed403d52c2625b78b95c4b7d01ed407058dd4f25bea1e082fa90394b0f50961ea3f22e018825eae01f1c5d41d3072098ba787297b63e16cbc09a0c68dd2097c4d1401ac64b049780646a2dd5725a1))
(br 90
(br 186
(k 8 14 0x55df87e594177287f845fc8318fcabf08f9fb9220d27d841ab068268fc95d6c45bd1fe15903bc20b02e2ba63ed080c286921d0b05b15bfb17c71dd34bd4338a824230771c2c0743fe0b69816b2fe1e7d12516ae440fc95d6ce1b515d0c34a45702e9e356057cb51c7150e73f20ff02a72c751017c11515d6cd6befde146c4056952e847305c28b1ab86abfa7ea0bc28864e8ad2afc865a8ab80f4f1ab0df2e10d508f8b72dd7c754457295f1c453915e9db0b7420a2af42c605d5d844915d6aa20b9457c71c350b62e28abe382e6e82aa2ae7ea722d545cf4c510494fa50f0515f1a15f092631f9124cb515b57250b10f03c5d6a922ba88261d8263e2551a1416d)
(k 7 10 0x14e2bba01a2a7a0bd3a4938525502551a108ceecc08cef3c1f767aa8233b05c559436da9ba4a3695c514516c5c5685bff2c53f08343e948a10f92856db4be405d85b72cfdc068786507d87bb84513079d8dd3a9822f92a889d090a39e9914391bb56fb429622842a2ed88a4abe22288a3fe194a57c71c290a684e514b2a088a353915bf))
(k 8 12 0xbc179f88777e5b0f4bfa70bc2e67895056f8c9c3f11a86a078d4bc9c0fcb6cfc41f95b1af08f82f59284a16b67c684a5da0ad8186aefc9ca418fa6c2a22097812a8ad8bc9c17faf4be7c7c65e685e7a5abbcc73ee983b5b2d40d0585b58c1f40d6465af9f4a46107a8a10ebee5938ee5f6d28419c7d0602ef3e86178540f517cbd4e048123e43030bc7717cbc7c3915e9db03aee06a3f4a5f2fd303a8fc97af85b2f0f250d))))
(br 175
(br 95
(br 75
(k 7 12 0x2a57602f45015103e780e1fe549940950dd952bb01c0b328bd4684060c01c3e68434a89d8178fcab823573b02f2fb3b696501c040297dd8980a0595856fe20290e11dd95cfd827b83d4ac0544078994831070e5f4f13d1199ed256004ff4b31f034906d5b5fd1458c5b3fc80b0700d24ff644550aa164502c840449b523a90f)
(k 8 11 0x122233f0bd2c5f8f4466b8185a48870ed480e8f89dd807cd1a7808464b08d243c011444eb1818f409230f2f70504b3f0f097ba0c7a107651307cf82601878260983c7ff1c09a5824e412c4ef45a81879fbfab4853afca58a113033429603d24763ffaa09ca61aa10e84e2104e3eda938e07a1ea3490d5e951b0d8cbcfc135189200d247c3c2d7c48e581e2472ca784328983fa40f6d1b44ba10f41369d54f50129e1a4bf65133b39032a21d01e121ffa8918d527808061e938e248ec21a88018794a4e380d0148c2b910f090b57))
(br 90
(br 146
(k 7 11 0x15c1fa2beb84a8848e5b1ca527510c74129bb0b01390869210d13518a80685af8421185ba87821e38581e93b1dc36e552151490a6422b83d413d7090ca433a2186803ebf786be062fae8753f0422a1241694ddd04e420d55f12105bf878018785af8fe069381a9a025d4097f21691d)
(br 161
(k 8 12 0x14e39ba8212348744634b6a880d57195052420a48696d5131c28b2a0848508f9b5a4fdcbe4e511614590da9ebca72c2df8e56d0da7a04e85a54e3e7ee1ea27774a60ca826eab87c8ae9632b1c821e123681b463495d2c10a085fbaa1e9215c249a19694ae422bb6a8818da36a6846491430a4531e94a15f1623b03576d510d2423b96105245294a298f15b1d8c6a71f4d0a7dd4dab05f1f9a16d3f)
(k 7 13 0xb694a4200ab8ec0241a3a194763ec08c76c76c3c3f311874576d0103510269629d44ec3512da59453a8906064b01154ca731faa43a868ca1cc84347416e1dd40d5f0b6ca3b1f60169ee2193c6ad21a13e1c0b1db1354820b65db14473698e808187a482be085f10b7eae26daa21a43f0d15d444f740a44d7d9401a4b7404d05140357510102c8a5fbba1)))
(br 102
(k 7 11 0x50ba82414e0a7f760e2f8e45629429c363539fee8be295d42474031e809e3c43f3eb20a1cafeaead2038ddc3cd01f5b2f14c8d37aeb4a66816ea00d8cd21d03c2c5ee7e7ae18a1755f304c5b0fb35f2f)
(br 84
(k 6 9 0xec65d07c2a0e80818071501c3da4150031d2d0f075a67c0ff740e2a28e7976153b3740e03a88fa094250af980495ee876cca209cb4a13fab5f)
(k 8 13 0x70bd4430c577409db5054405073bb8602e64da0509d3e3e825f9a0562f536bad2a6429c7c062a2a636ec52dd838be1d76c5774fe7409c3ecbe05e202da822ac00d884db77e57ff4aa20a93fc510101474560bdd45a4bcf409d054421d7e7e7420a8820d2afce9781ea08fe9441c8701cf474b40700e7ecf2edfe417a88fd381ceee18d20082d38da2d0ddc3af9cf2f422aa80c54ec318ff801a95b01cd47d07341381380a081380a0c2842d25e027415280b181380a0d882a03e5040685b544510a23fa85349780b420e7a0352f5f0f03c3a8bdcbf6a91fe15194e5581ed8a8a1ab07dcbc0f07bb9d0f5)))))
(br 95
(k 8 11 0x653eb48161e07e0e6d490da9e0f2b13c5f058861195be8784e08922a4043fcbb4f0ba472ad48122f91f50c0c0b2b865004a47ed046d37a8a5f4ac3e0c29d04d35203f690fcf2280fc9c85c04349f82c3d3c0c01c043fb70ba179e1e4f82c721cf18d27ee034f2b0260201f949d35dbb051f014118ba78962b0491375bb69134b62309921071185e5b4c88ebd5042308dfe421038f9f84d9f2ecee33d060c07b948f8082481ebe08417f9a90b0f2d)
(br 205
(k 7 11 0x3bd5851015dc18db6796c3d765a0085e0ff75326ed8e181a9c290a6be56c13f4153d47ea7d3fd1505c510a22e9e02169deec165661ee2fd2d051b741679582e061e5480c22879845411707ecf4045916e948222c06b25bbf139151f)
(k 8 13 0xfc0f732d01e9682f8f13f1fd5b15084134f20c07ac8842d4f3fd3f702e2ab65db580503348837f93f710776d61b45aaa0a83cfd6dbc7bc2dc3e0c41d7cad9062dcf106e6d601e2a07c1816aac1bfcad807b987da0f3c836b6f1374cf33bb82a0039f56eeb20564e3fdd0fc152d072101c7abb0b16c2dcf09c9f64ecf82a1ea4f968f97bfea0835c183fc9e0201ddeec1c9047eb6003457ff830a49e1f20293dff47c568c164342ce181a9c543d015833d0ff0112dcccf2dc96cf7f1069cf5f90044c848d2ef9e823f6018422fb707c5ae6548691f03cf590f14a8b057a43e4bb0345d6c098e45406848b40fc9c8a8b8180ad88199a420d694fdb)))))))))
(br 180
(br 126
(br 114
(br 95
(k 8 12 0xb83717139f851d50e818b285809b2858fda7f8098798b14a41d9880395329b81c47aa08580cd80b3fd02d3fc189fd83cc074ff1107f60e0b4f70620212a62020a04b497b8710b048289ffa7f8d2313fb074109fea2071329fe00b2858266d0c5103b713fb0066c076a60336ca161e20487665024ddc429b282431019b0013b1325e2124c87e3285a9bfa80b536fb71013009ff9d8240c78f140b01012ca45e297e370113534119429b28fd824410ecfea3753019b07069188635f39e1d41cec038080e091337411ff4bb090a60e033692053658b22801809bae9fd8961ba980e127e614c53039b0ec1353710b1721)
(br 90
(k 8 12 0x53055854a22a2018ed9cec694440ffd8c009ff97ccd8625d0a51437189c807e287ff540f39712c253139637fab1d0042883c963403eedc40c31cd8a2e2ca38936c6213714c491244aff6ff20ea78723889dd9885865370277614ca7bcc4308a8cae26ab3d4a65931a50130098c68130e7bcc4a40083bde722389b283fd53358b33230e5ce7c2196bd4312ff9b036300998dda98bb316b2117)
(br 140
(k 7 10 0x733d1702a31173f0318d1d0ef7f8d041d71518a383888012eca4458b9885803b9858038a948b9fb1823a7f8fe7f6a23984831610e9a60a7de628e0e221041cbb010e203bb310b43014f54fed4a22a23180252299328263310b0f1)
(k 8 12 0x19a3f002533f3fb025510101f98a948b9fb1801dbdc4c3c298b8a9080bf6c444741094a5293fc84441d07140022e2aa20062a2e7e05c548411c1b94b18373fb21171504402e260336c60f1026a64943513104207553a5211107c5a302153c50371aa8242a78a2203c1da098dd85810b9842099f98dd8b807690435313310c43c18ca3608997a812a089a9cdb28251e83f41ee99cb981ea0f53fd0c1053dc2c6f36ca01fa26a61731015171))))
(br 112
(br 100
(k 7 11 0x545d3100703f4ffcdd87360fb8b71f282220889ed230d3e11551500e226e3e1f8c2e1871362a26c5441016303ad8152f50692f5df9f51862a3130da5650c00420ac929a75c0701fb15592534ea9b827e74a22b63862206274ba9e1570c0eb0a7b483d146c4041385976194f5503b997630ac82c9d4f318d)
(br 145
(k 7 10 0x34a0b3434af9e98a614383d0f08715041ebbd0f8b9a0e03c2340c3eedcc2346483766214e1c29bd80c0f3d990950d942c348d2fe71a0c4d2822200c04626907fa9fe9b33c9d950d44188017318a7dc681f8d9f003016b1be6ebe007a7166903b531931bb9917)
(br 90
(k 7 12 0x7d8c172108f0f61a7714870262e9d05d7c988629f71a45809614597b97c1fe7a58dfc01bfce807949b8066216328060a6ed4c03593117990995d052fec73a1d262be17a8ff66c750c310152f97f1625f3373a0067ff0e0ff8a5f226cbe4c75417c8fd40d160969ea06d362991d11)
(k 8 11 0x2e8d2ca2e8920f92e8093b771a08914046ee75740c9f02a136501cc8031f703e0e00e7f62a071f20040ca51798f908880b1f03d0b010183a1365990042519a4a2a0600c5441011f11873703d111d022fe21801f353d4dc440c4ecc90d9424a74118fd6fd6fc6c389f11c156bc7c8872f3238873914c4c0c84441c990bd50c0f0381e5fe9f10e22067ea01dcc1e10aa8870a838c4e43145639d41c5))))
(br 106
(br 194
(k 7 11 0x1ec062608bfd849c587c802397b019fb84dcf5d0261e3ca7a8df0f971e4e5a4315745121cf07c0c1ed784ecd93b0f5e3a19eeb2a1d0f0baa61e8e8dfbf9045661f141c1d315244987c80d0410848063e7a02e662847df98d04cf49132e92e23c8fbf31a099e92265d7fd1de1e03dc7df161c8f07c84cba01975fec614f0131)
(br 184
(k 6 10 0x1503d17ea2c54029a1162a012f90a6021753d454bd48439808e61e3453d4561c0c01e360c46c3c6fc4c313965)
(br 94
(k 8 12 0x78853054f62c711741d3fc8404c1d041b4a0e29d054027a5f202a72011f11c447ebfd83aca7f90834d9e285420a7a808afd12bd747c434e28026922d7acd283ac59c9153a13d4353abb0e0a07f65fa8b054be48420e2d281f0e1b8556c155b9c40ea1f14398390f262a7224c5406c3caaeac818578366e9fe4200d04e2069a6be943487854158f937a91407435cf040e86c3574a59d871f)
(k 8 13 0x27a729d2ea7a8e7be055769403e76f7d8c20ce404399e87e43e4377381b4ff1cc2ce5ed945998b1f65fe1e872d20dc05753d46902a7162b99eb9c26ca3e2054715fa50a5db050fa68c5710750d731f0f11741533714ff4633d9a76c734ff80ad1a2dec00b89e862d272ca1cf8db6315cf3c714509ea2ff1cdb7c78a418a9c9740e656421078dc31cd9160066d3c8454210785281a68a8f80f8d80a9426c6c144fdc95c44c3e42ca6f80c1e009b84da68f80426cd87c30e95369a87ef0315031899d9361f0f1b19a360f71652f15b))))
(br 109
(br 88
(br 177
(k 7 10 0x1a4f22634ca83d7103cdcc1731011246913126543c004ee6ce20ac03366212e572a13691b054a39531aa63e20f55454aa8066f4a0ad546f360dcac3703691301fb8f031ce3407143d05c7f5de2943492ea294342392ce8ff9a07ea9ea7393175315)
(k 8 14 0x24a0bbc24dec5ccdc553146a6a20128316045ff49f6d207990ed221b1cd8d834f78d20497d84d4f14299cc0929b4d7935441061e6d3216f1462c625c31390769fe1d9b8138a3113418b124860f92e5f6390244d05a46cfcc5102f9419b4c98c27fa0c58d858414902a560d0f3022827b3f503f5220a4812b629925ec7d4157140d155b4681a86c614c934a24cd8a60c53fc6d062c438fc1f4ff41015d55f87f67e822224a888613fe2cc6823603f4aa6090d697500f569e529444629956d1a398361e288af28532f928e9445fec411d61c241fd0555f3cf4184c39d28aa98a50d10445d424e288ed236f625c147546c3da4288083dcc01b26a74a51151f3d))
(br 100
(k 7 14 0x747d0c3cc7a175fe4c4170566c43ac815870031fee1254ffe6c4414153142a17c82b0ea511592db940c9b27db940be5fcc3ef3634c3a9444ac0882ab2060566ca40944454157401ad89b29e50d7a5e30288b1ecd9480fda0f7818889817a87ed7a507a9581e9580e6cbc56c17a83d4af977c0aac85fa4e8a517d715111f37)
(br 94
(k 8 12 0x2a4ea7c47faa600417155d1ccd31a008540e64d5016fe6a6054066f320bcf54fcbe41529b5c1cd798a1593d51742a7334456d2008a6efaf0564dff4c0d9fc7fef174fecc49f1fd9ff163c0d8367f662163d98a778a9c82a830568d7422c6ca6dfb00fbcc44d1d0c23ed82ece90ebfbc62c795e1c87a278a8e0f4543114dd44c8f91f37410631e07aa78a778aa380153053d53d1537a3a50ba62174c42a15b485d318f3fb053736693dd751607f45a6d2fe298ba621629b3401c7ca086905158155920e3e40ce40a8fd40d16691f14c0a92e6876159d5d3787)
(k 6 11 0x529b82c0550d1d3fc518dcff0e03ee20f9aeb21885d7b1a7f839b8ef80bae948e2863e20d6e6370a8f807b8ae92a18fbc4ff49f607325181f7faf005c50d64430a469df87e53fb0d))))
(br 107
(br 100
(k 8 12 0x355860b2ec2a694f1b8ee30a5da41130c0c0230c365c540d73d302b860b044699301a784bbbb49cc52868ae984352e281a2a54855a44dd49739801a7c58aa584358808d23d550558544153980f83ebe2d3aa9703ed2e69e0b02252004447cdc3c0f901811271bb486139185a445037f91745d59044dfbc0f70a82ba60bbb1843208834ed9fe8450c141126e34ac690c22e5f625034f31)
(k 8 13 0x9909e1c8636133274a2e02769934cd282893d786d0c241a5fc246317029978cc8b8be1ff8271a5e23fcc82c3a56cbc446c7887bd3322ec6188bc532178a65dc179cc84d283152bb8250c9c6ad2807e29a754371705b1831859880b6352b981885b1978c681b8482e1f9422cc42d0e6c643d073d5551880a89efc1436bc0d5889b7f14f700d096900cc76cb14680dcc640d176ba695887fa9f5294a4e1b5e4d94b6207fe9ef4a1a3212cc4096ab48da18a61ff9adfc75aece94a9d11e1c808b21fd3094629ea063362039031a4bc5fc6664348ca746c3f539a7c055ce7d40c3f9c872bee1cd74d207b81eb825a79cc0ad303c38f901ee4b31b30d8711))
(br 111
(br 88
(k 8 15 0x55c5314c5bb06d3c0c1b0a8f82609bfc81fba389bd87d94154411319062bfb198b4a322f5df0dd8b36061d44c3f70f836aa1eca5e2b60fc6c00a1c1ea27af7300cba105379e378a0184789819fb89b133fe89b2f18713eca218e6c2caf3c05cd806fe6fe631a2f8875f0d06544459b809c59fb48d817a81854e639b4d78d236073c6561cb29ba7d81b2703736174c41b65276f9068df0565fe859b03176e6d21449cf464bc49d518ea34a88c806150bafee669af1162707aaf9763a9c81e6173636fe7ca0e6a74a5f05a74af510a2759b1b43)
(k 7 11 0x611702c0b016271a9f6058171a5e2c605a193a0931f08632f102c5e2a5013310b638d02f9405662c616873602c9c0593978a7caf4fd282707d667c9f0b870a2165182e7c517f0bf469fe2fb1436091cc2c9d0c342e87f5e2e10f14242a9cc2c39d78b886124e0d85e212518d35e2fc205d310b4306f9402c3c0262c58d9b0f1))
(k 8 12 0x2155d0549ea0c6ec2a5fe06b33217e7d334a4683fdfd818a48d279911a0c636649e946422e7c5ac22e7c54e6c005cd743134c681e00c6873bb0aa7a81cc86226f54540098985ac22cc4d232360bb76e66905400aeb9948730aa7a91a0207325f222188620218dd86218a7a8c30a9466e1a31975f1a403dcde2c41690f51b4d0c40faeb987f459f98e6ba2a17a8ac3b3985d3fb310104b3d73174c6edac09f67e7161ea360783ea04e5dfdc00a7a9472e7e62a5d98862055762d2ed2be71a1437ce575bf405fb76bae63f8135303d662da6348b14e7d43988c68459fdae82ed75c62cfcc153d59039921)))))))
(br 84
(br 146
(br 165
(br 177
(k 7 11 0x1d0885b88a3c4c1c02838531b1c826010a43ede3c010d8858fb734e087b92c1d038a8360d838051fddb9a4740db06dc0e8ab4b3bb80d0518ca46d148290f0bf1e02bfafe087ad3628c35b49b1461adb7e60fc4a5ffdbc85054a4dab6368270a29cf49)
(br 187
(k 7 12 0x1c788dbb80514e1be91151002e21646068d2bf2d51a41fac274822272f34e87a7fea23a2149c0a05cd8036e11f8277ef291461a1b6d490d5136d9bc7626b7ca7c145980f16fd02b7c8273eb0a51f18a49c3b83c5464e1a0046c159d6d67)
(br 207
(k 7 11 0x2facff524bb0709b49191b4356c49498853fb5d8381f8d83857611d0a27fe4d878a4e881b851253c13e08ae5f624cdf784901127041d15bb5b8b0877f070e86d870da4893de058859cf45102afe20ae980ad8eda38388ff6ab08eb481b2104fe951110011b5db88580b1110811293fb0723)
(k 8 12 0x690a48c952623c1c0104f0e09e3c747fcf54e1c49c3d112308dbed3f41842c8c694fa4c741082d840b7f073053e36904167a0583a4dd808ca55cda9216ed210bfdba822212fb073542b91c78ef785d9bcc7615073f03f8ea888e88e0a53d44147479fd841112107530741d0f305b0f31d0fd3bcf5dc14dc48c4d1a5c47441298f4d20ea2084642bf59b4212b8ffea8211908d4e33ead1c780e7e0859ca28217d8daa1ff83a7fbd62083863199b0b4913))))
(br 161
(k 7 12 0x29d941a4e570124e354bd43e31b2cd90806c7fb57746f1d1105f636869ba02c3839c8229b0ba08a0a3838071129023aa124361db40c03c35243a03e3c1c071404a8809a700e741bba04a4810cd9c8427ea3a0e7bc113fb0340fb11210451c1ebc670e8849d4d8fec420f261ba5ee0700e938bd6166c84e4229e808a24fb1093c4d8e8829bddc3034d)
(br 159
(k 8 14 0x1380e6f9743c7ec1b57013e34f25c0684745c6fa1f8203882028fd9149e9a208a2ae4503c0f3f4ba78d813670055f13f504f54740ee23e01a12098bfdc622a20466c120ddd08412921083466849c802b8909fa809b890ea8e80fef1fd81a06889083d7851452e8922f929e7f4a7065966c4c04ee826a20394474e404ee8138840ebf2123a0783a3e451c44d4401c247413514f5013ba668e8dd2f530c7544e4fd4c507803a4d98e2570fdb28998a248be4a732cfe81d5328cd89a7a85d0a23e3baec539c3c01d26cc85cf15d944d7c430c4d44e75401d444c130f41023db86ecc14c519ede2270a0fde141f1b31f3f25)
(k 8 13 0x1b06ce78c9338c7811efe881b4b5980614458df1e081b40dde61a112ff0926d06ef8df834781e88c10f909c289208cd81fce48c9c221386849345286b6f1803898271e07c928235f307c88ba24f56fc1d99061260d14835783ade6b01c444c04034744c0e8f0f413232500e493d08a024706720b8a08c4c0308c4c3c1f00306c108e3c1052405a4af8b7491d5f301ebdc782d276c8f011f0f1b01eafec78987c07153823a01fb1ec15113013070edb8f878020041c07ca98e8f80e1ed4c741ff91a88992b8823833040e84925cb1e1e08c493d8303d498325390027a0f41c6aeda4c188347a48780b232513c565))))
(br 111
(br 95
(k 8 11 0x9c8f6d810ff009e3f3db60714039f91ee30691edb0228db40c0ae5e71e2bbc938024780e3c427cf1db6949887e1f818da0700c4579410240e7e3ed20948f024db671e3b657916239e9064604d3df994e11a043fcd3b6de0063d5e7607f662653a043fc7c140f6081f06188461f1e28e0c763680b36627202c4db7c9087be805875e4060762c7b1e1e3e26c02cd8fd908c10302a3813b6ea8120bccbed9eda82ae09d04ae4f8388b3fd0905f28336161281d6f102c3e43c6880e2c04a08121fedfab91a9cec412f99c07ef318f1365)
(br 140
(k 7 10 0x5d881fba70d8c34b1005e9a3067ac353ec00ec67e1e20c5be290328c12398582869fd802cff457e917ca3460a1a9fe02423730b00b81231d7aa73048e6160a1a4e02c6f97a839596fb0d030f8a20f50e73a0b2f51449c16e7fbd2720ff7ac0faa0b03f623b730d0521)
(br 155
(k 8 13 0x32bc85265068180f913034544386c1828263102d8c0e017ad9ea82d180a4e1a23d9421054d8a30d0900a1a521082c1cff76c4780f783396536814aec7814e08db06df6061a01439039d3542c20d1483396d0d13aea00c2e1c1f6c1c66252090fb0c4610fc101c94328caf205232e89f63058cace368681c1afebf93a078838077ff0a5747e22e8c1435bc40f19035201d1c3f291501a31290b2010d8100d1e81b174a26cb1e01c8407149966c071bec35b40d6c8f1b40c79478ca6d1866c420632204cb1e07bc9380701d74791b70606c73a195d42c656741cf)
(k 8 13 0x4787e06160f102c0505938beda1a026a2dd0a31e021fe10603be6088fb36e9452c29dbc53bfebfd2c19c81f2d3278a7a5831f7308a41c7bd86da50a21aae7203a08de038fb98a8ca0391eca7913034ce16594063989414bf01d9e3d440401c180619c15e4419e8dabb031f760db1e3b60355d6c36cfe9ddbc13b38a27fa2899dbd0454c68c538f8012903c7dcc01bcb481a53948a739008f879752280d4f55d0e69f5594d9b47c0c5401878023b12c54e48f136501a2a0081a6d5d034da26060ff049b2b8988f130f04c8f2ec0d3d4045768a9c0623c4d75e4a4ef1c80b034789b29881a01996ac01b2cd802e9cbce3cf24e318cf3030d6d8119))))
(br 121
(br 118
(k 7 12 0x311919a313ff0f49c9e9a09a076234b084d0399062ba691b6721c348d80f1717fd301b414ff0f49fa8101cf81b413fb21dfe3c1c0c57cfe1f1747b020a6ba3f7816fb8f032fe4c97c3b9f17c15537f0fb14cbe9f02a8a1f7f4fb27c06cfcc8fb18f1269fb8be298da7db7d87f0dc393ea56f9149798187f152049fb1e1f02a9e7ee23dc41f1b4fb050d)
(k 8 14 0x15e07c6dbe44f8fa6828510501f179afbc8153445b7d8d29f2fbc8c938138e63e1394979c781b3fb071a51921085340cdb06efc26afe9bc5428a5f7c7c143402bbe8f091bd57e09ef8087c46fd787da60083f5771e9fa42479367c18d1cfec9a7e006b30e085c68c9a1a0e39854d21461201a08034f71b3fd006c7e6d3dc0c5dd19769a1b5d34b7c80dafd8084d01032ec7d4d33e0a0d85337c8fa86cfec421a1883d414bc9763eaf60983d429790c41574056927670d234b3a685d084bce3c26f187c3d418c287c31297927144410c23e292f34d3fab))
(br 101
(br 114
(k 8 12 0x2ef83d83397300bbe538987f9521e9c8a8053a847dbbfb89a98ce7a621855c29988a6c227801e925082a7034e2232036040f50363d9447c08a4ec3f354441a4091efa1a4c41e26ca06008ec4a0ae2187aa7f6018687981149383f150f2723a69c54a42cbcc088d7808c087f80463e04ecf20e93fd1fd888981988298881b48020ec043b8139022820be41ea073608f3b2f90227fa0897c8197f87608bcdfab899f5941888813653b136620ff8304cca0125051b)
(br 109
(k 7 12 0x3d15082261e9c9883a09a98213da30bd402c0cbd47f563554cd222821f80a1ac6e2779bfa6471f852829086809a9c5815e9a73488d78150297a805209e85a68694ff4d800cd90828fcdd0829fe0e4c4fee2c4769111b)
(k 8 12 0x30c0a898e76e29c54a629825a4946439a981b86026a63e027de420ad35e04f4e216900a97b9cb0e1a684d0ff0bea04c7e6c2fb53849db28119b2681f4d9f903ef794e6c444f13a6afa8571309691b0d208818053d270f417ae19fe9d2a6c6420d20a4e02884440064211e91167fa4e0a1b5e00c03310688853030133f2d2423209c0531630f24ec20a87c3fd05214d1d00c03651a427536114c7a272107ccac61e4a40613b18d20152f739ddc3614dab)))
(br 91
(k 8 12 0x5d7f01e041740732210f1ba820ee60784c0d8781c7da403e283ae20321e3a3e259c8411b3488f077113651ba4983807bb0f7307ecae09a780387ddd83d1c0f038fb486ec78989402c4c1044c8e3c3e1e13fcda114111e6c1c6d94ec4b074038980b88965d8bea228f24c84bb0b077301dcd038f80f5ed24180e8f41ef9bacd0383757f53dc0c01cbde048c7b0672021a5cd1d06f9bf21058389e2828ce10b0f744b24c30ac40c3c934b7f04b4e29d8e6a8e7406819941a7adfc4018799a57c43acff4220696bf2068cb2e2ec0cca9634aec3e2c1395e3cfb9a3a0450407a80e1c22c44e6bc6b88c98538a6a7bf11938f7f02988c9bf8209fd7a4cfed1c93210715)
(br 86
(k 8 12 0x5a6abcbb250c63c31472ec1e15c4cc4a40129cdd8b0781dccdd03b48f80824f9067d40f0d3774369869bbb3a24c938f1167249aeac893cd4e92622060be69c7dfc07f672235e2ec464d1c1c5406d26164606c441a054bdc8b270b1152f720e7f0d377415e15db36c4ec4440092649bfd8a88f77aeec449ac9271eff67201867bdbcf80d651e3e22fe0d8341b1103f3e2f74d0b0705)
(k 7 13 0x74a70e9fed86e91f54ea40e94914088389e7fb9d0071fe7fb1d3901c7eecdd11c1c650f8eb484d908e85d87c4cd2f506908d222720e0c4bfcda18a280ee888cc4e5bf1e0c65c02018160723c5831ec4d69136a5be035a4bfa6e88a293a1d0745ee4e8749d2f7bb03a7f3f708879b0f7d43a83f49c8a8ce0d8361a0a9a53774cd1d0444b88a3da6fe054c6ea388e9081e6bb0b071f05)))))))
(br 90
(br 146
(br 158
(k 7 11 0x4f513e50be59c0f9b81cbfc78266e120563c5c0265f2ce920942a4237848ea3f080c6ea1692048ead8150e495243bca1b85f2e121679b1d4130ad39a44218860878fbf89b531a47afeea47848e829478a2720b89b785f34a462205f7405ad8d3ca67490d32f169024ce0f42445bc11e5e37e4de09e9a48499631d27)
(br 182
(k 7 10 0x4c75744a1c83e4ba33a7c0fc8e8881a78b75d03f73d1f9346348d8f010f13c2513dd43e4a2068981fb899281ee099fba7d983f22bcf8440c29a783c04d3cfdc973da400d255c1f92a8d56d929c84a8fd00e3c744423c0414ae9c9b8721395c9b21492504e124d936715)
(br 190
(k 7 12 0x8a4a0781e2e83c9e0c0987802078da9d7424dc11124059193c1851759192494c40a77f4593174d934ae1193417573f01f24a2497e41353129885b1fb5507f2f16724c5e9c9ca7062de23c0d17c23a231115)
(k 8 13 0x5664cee5479387d9ca11e4ecfc28e013d52557b48a70fb23c0c5409a2caf04aae285daf0f494c44787d91e062a1bc9d5e14cc4065f2d23a0136f52d79882f1063675f6de0a9087d85f20646222386710a38696e150026625e3aaa6df5e1bc6c1a1214cc2ea34d794e13ba11ebfafb2bec3edbd4a4623a2069e52f52100a82a3e3ca572f521470624a03a4227a81f28acd869251ca7e2211502a3e213454ae3791b7e821690af282a095a42bca0023e2631f5ee6284ad2479889e4d258acfad7a98a6901d7f9077bebc4a621bd4e4a74b15472785))))
(br 111
(br 186
(k 8 14 0x15ec6014aca2988a81587af171d45ea2f90bc61c2419cbe4a40b0125f2fa31a3c41f60dc24250b2f93965194e18d0092f1e1671f9b013f879e6554f7750d0246c1f13de3e942347c3cc0fc6bab1b6806f847c7e6d870fc068a8e63e1e63687e369e67ce3c46d0fb1cc73d3288fba80b0d0178f1e9709fd7b1ab8fa024be40a97cf297899c21d3dcc67e643ba887251bcd8f846e504c3e6e054e40913476515e15ebcbfc3fc247b851cc50ae2b5fbe3395d64348413eff770e0983dc18c754554c0fdc31eb0ebe17a85f27e161082f90f925832c3afe9543d3dc9f2bb1ce86e329183f3e3a17ca7c5ea17c8472f9bfb6567ab)
(br 158
(k 7 12 0x2a7d0aa2a7a0f4348fd8dc4c9c6327c5b539c8148a8fd8dc4c9c084748ccf57c20f4042a008a20a51d9c54e4ab7d01f94f59b08ca44cbe6fc118bffce1f59791567282f1a5024856c9cbcc0789387a81e1087c809275b2f9156002721f730bc424be49c17e1a70ce5f217cb9c2f947210425f21d4240997f9483139596fe1238f)
(k 8 13 0x156268f02a4e8f0d026de18db8ae1218a59f80c5663c9c18c9c3d48f5398f84343eb181a06e1cfe7c2069ec78baf2db0231404cc4bfc549c02cc48cc50175d3115272f91b419c5413012304c2b4e0042ade5e6054c43d012f9278f062460ba62c6ae6d05e64602e5f2465d590bb1a0dab8ae172363277913ec0db7805cc4547c44ec6ae18d5c0544cc45c8cfca4150156357bf5067153d055a41442ae67b0ce2b4e2cb4f097c818d67867c0ab1ab9f9fb873210553dc042b21e6e0843dcc07808a9e86e0074dcc10b3944569e3c0481f6e64205d59273709cb2d236a7791f)))
(br 121
(k 8 12 0x2941ea0f694bce3c150c6ea99590125e2b652f2818694597c9c04ecb4afe7ca3a8d22a9f601862b60c49e34bc54447948394fd4540d1e1a14b32123485b5f92c9c8ab28e67900f847900f84b65e239826c5e989a1eb33e3e3a07de51e00d0fba92a47c3cc0d09294fd40c0843cc03090d0547c0daff8373e0d8bf48f53132707dfcc069e49cfd574328a83287bc8fb4b384e1e87b1a9f61ecfa640c6353e996d00732cb3a3989c70b2cc847acb280f591f9f1d09a4e03ee53327e26cf85807b48f809696567ab)
(br 101
(k 8 12 0x1fad817153a83e4579d82e2ab71614a231e3f3cd380992b286a89bc81fb89928a8fb4872b28a5e50d212b80fbad2875e922d34a7a52f9110302f9031f0032165065035f90d7bf280d0311e2a0699b1fe1035b03a90b18c73606278d2f10f2de3cb49361d4be4841a47dd4212f9a503111d14bca31ab85881d29bcfd42bc58f40ad28155763037513cae120b3a207ced6e2c2bbc9e9a49db43c948f20a867158f18ccef2524e0240a8498ca49c054a5bc0a94b1ab9f81c949887f6f090092f9039b650329d4be6fc355c2caa7158f164172932bcb78752f3018750305614b20a6ff2b175652f9a51123)
(br 91
(br 161
(k 8 14 0x19aef0250f97f1feac0943e5fc4f26eace03d5d40d670fecd5312c4b7f66f780be53dd4e061f2eb573a3a41eccd18fe813ce52c1e9cc1bf81b81ccd1820ce6643961033297e80f4e5fc01ccd1c18613d2e87ac8db8366d3f78107354726ba00e9c5f55f707632a0afbb6c27a7a9f5ee2c0da31353170753929c435206176644225d39294e2940e65342a4725d037f04d0399a317dd0441484acbc37e03ca5109c8680425658f04acaf204b1e3fba87c94a7513f344c1f095fc678bf84b5e6be20fa7878a6254b031d)
(k 7 12 0x1b06fbb9a06d94d2ea2623df4dd654b065030fb02301be8231b13658f1947c3c3938a04e60880dadc0276a3132914f76dd0e8f9b8260743c4f13036908108dfe0ce43e0888c3767136579))
(k 8 14 0x34af81a6acbcc039ace073869bba5483ed20060336421481e3e9a3a1491c3f214c983965126112927c223e7ee5f219c7cca1ea14e966d14e973e36f797f94e3f21c85246384bde9e4c36e097c3a7b1e14e1f6074e594f4a71f97911f86571df064bd5053a634f75df06349a67296fe1325ee23dda30027a41a282f783392fd1b408c092e5fe20ea53d5547b348f820ddc1982628a6683def6ec19cac90627c5eb56bf4e15c7e65f6188ea9818b95eab6f956da57aad1c0f8d5894a405da55c7c14e820f9320787ba9a1869bbb3a29c4c9627d81e3d09988266e521f0b29a2bd5c8cda08d8423a71ba5f21f799ab0317153f))))))
(br 120
(br 106
(br 182
(k 7 11 0x11e3b028672b3703f131b2a474108e474ac0823f212063b0f6901ebe1373a21071d7300f500f847e409fbc2dea5f60bff847e53ed6c06f4e0eea1b97c0453c3818889b139f882206ce0fc853c381888cda728c8b3f079f00c27a7675915)
(br 166
(k 7 10 0x4a3341c5400855bd7f4150fc915cfb6b21398b0601f141301252144db7cdff8bab2031567045d48dd78360203f41c13091a494008078b873909d783a97b881397f3d83c50c473030036f78721d7c10aea98b804e68987f0975a702137d3ba8a95d53071511)
(k 8 12 0x343ec4ad2310f6280d3321a721f826a604cfebe2eb4e121ca58095d1c854afa83e27f6ba07edd4e444a51fd84c9cbfa9424341c5402ab21f61cea4afd0ea72c22ba200959156f8511015d10722ab65e21162ab33e1d5bc7587110d811ca99af1a30e0a95eb29f6055c69fa054be56664fc4381f9152f15b15eb3320bfebc2ff0bfcfd468c7d8bfebcbc46ff71887bf7d1af7e50d18a5f200efe47a0e2ba80097ccc98b0e1223e641cf1c190fa21057434cba0efeeb4e2a2206394afdf14e2a1f60aa7f44349929cfd4cd9f039a5150d25e3ca34cf813cba3d3f43e3321bc61288d2516ebcc40e45e2c23cc4fcc8e7a4c8ea1a23c249c993fa715852b)))
(br 146
(br 86
(k 5 10 0x1a9f60acca681f09b9d268aada7da7c2bcc42b0a1b934a6641c294841c210b23)
(br 102
(k 8 11 0x9712cc6bc2fa58a82c0e054bc40bc4749c8c84150382c1503f0837cd0547f7460b270549f60563c05414fd6940b1fe8bc54a4e4642a63a80c0af089cceb60556d3e26ccc584e7a10815170eae2164e46c20df7c10918283f30f8b9387a89a0e938152f1e5075272104e47f0efb450a4782b7918970dca7058f3fb07eafe0540b1e028f9fdd299a2f10546f4e1b8593b387f66f94bc685279909)
(k 7 12 0x231d2bc23151709b1517852702e6e3e03d424170318f6f1de101d710b0b9382908852700bba1ea0bf20230ee80f611d27094d0698a92e6f360fc42a699b9f1f1c21ea00f59747f084b783e8fb5993e0e47c3d7866c1430820ba91d1e2a2ee0cde9c24308c4cda7151714e6e310b2767)))
(br 91
(br 166
(k 7 13 0xfe9e740bfd2858b134192c5c09b78396f03f1529b7a1d640a74e2ade878f7f025156f3707110b32e01cdc04131021f23909c78073d83c5007dff847f61b4a0dc349fe01ebcc397f1103fba888369cfedbc1c9bcd81a171d41a85a7271567083730101c9e668989b2fc842c3f3797e420f078a01e6c22069fd81b8883835bc1701c74171302e2f127cd2107527a7671523)
(k 8 14 0x5d8388f290f87b98062937023c601fc61f68e338fb485943d3821e9ce63dfc9e5285919ce63dfc9e1a33867e3082cf4e0731ede47cc83888552946e73c60ea724e046725ff1e52f1f0868022beabab20688c4d97c889c839fa3817536fe21cd0714a995911f4a8e1a08e5f33611f5c17997c820d397f9fdc7cc87f1703c38881808e7f60619cfee3cbce64018465f3ae6882e8397c80f5d1c1de5f22fae6e1fcbe41f105cdc2e8b97f99cfed0e0b25fe673fb02f92ff397f00e9ea6edf1e220d75d11e22720efe039b9f946709648eaa19e3ce1170d0ce2f3e319e3c7f4e4e521381fbfce90e0d22cbf4e2e0fc4397fc7bf87e6e0e224d8018fdf8694342227671f15))
(k 8 15 0x711c504091e2bac18023e08d780e14eea0e720423a03d387999a11e379ff83ba8888242a75203e423a11f2e3e0f434379b19c75117f3907bb28d4e116be3f10468b5388b789b465ee5f611e423ea3a3bf040225d547ec0f87bdd9e8590fd989a79a25fbdbb468a08422461fc4fde1d3d34d074e722e2a3e8955e1f15e0e01f5137510a5f22090d7838888c140ff4e219d1a537742ef87342d9c974a527fc7801d3f0acce807e9e3cbe4440fb47843d8300e94dc15eff6ff2ef5d0287c8460ae84c3d397794a668f4a79d39bb4707153f))))
(br 114
(br 140
(br 86
(k 8 12 0x12c76620b82e6238c62265d177aa5de685ee2e720e2a0550bbe0aac85fe054514559ab2f901662059d9443f8347fcd0728c0de91715a504f13e10577c054fef7c0a8bf0815519bd10038a97fa382bbfc60a85fe8a0aefacb1818318fec577c1e41ed2228aefe886f6f93c295824ae8f2251e41ce5cc31a487a6deaa881ceab35fc1c0301cae5f209b782c9c818de3b1363171529)
(k 8 13 0x3d544548e02b7e0a97c939483c44791e622949dcd245181e2b3c204938a8078a4b981e2e3146df1e2a52031a4a3150a315dfe10540a84a9615c64e561a01ce4aa0ea720e8e03c41ca400ee652f2017c97fb7c79c9544783a381a23d1c1ca45424478a80e550971e793129536550ff0ab52619c8ac0895392a81e20e41c9ba76f15295108bc601ca74aaa08ade8dd10512527d2f1b482f9e31bca4541444e34115c5bc28b7c6e883d13d4c4151a5e3312b11))
(br 95
(br 91
(k 8 11 0x1e73622eecfce1104fec0b03cd060b3603d4dcc20f327670ac3c9483fd114959b86f9f95b48539914d3fc1eaca1e2194ba0fccfc1dfdc04dbe5941f9839fafc837029941c3d405b280777e5b136f965070f301eca13fd943ec04c14dc2fc4cec1ecb1f164213cac69790566e04c3d9409e282c18159b888342bec47bc0eca1f60881d89802ba520084c14dc098780fef03810f0df8220e29d7e899db2c78bb5d001053f0f2ca1380fbee0a82261d5952a3280f9039457cc1404071d39256f)
(k 8 11 0x52920bb5ff31292b0260523f62602621aa72c249c505152160c5522786f6ea9c5532b13c03a0a6cc54405878807b2818166c07b28ae0a4292062a6560889fe1e2a201c3c432ab90a4c7ba81d988310b5502c2108a0aea98a62582976767e0788bc43c89a98a64e022caa6104fd36025f2a207881380cd89b0f30f10b01e3461482f939659b570c5750500e2bba93670a097c89b282b7527214925))
(br 85
(k 8 12 0x5605a4e280b2b0178a9226c3fc0f5731ccdc04c1604f219ca4acc544035271414c4cc4f21ccde0a02a24a4e00b03e2d495802898210b00c360f15247300e1fe0440dce043d29c79c1493116f024f02302e618226a6631e12a294bccde26625603ff31135365255175032b8a88898a1ba886827c0b98938a1e201ae6a2ce120061a920251c1c1ea883aab8689b5751490a6265d0a2379ff7a28aa4d87fe7c4295929938b98802b7a883c426d94259c0f11bb5f28b6f0d186a223020f41c390e49544078a899c10be81f13f570d4909b0f3139f827050693e18899fb784ece21173715)
(br 145
(k 7 11 0x162eca6ac4a04a4f761205db185929f82e1d02c3a5dc7a0c84756699b1e836709050620f08474088380fdc50b83750828f070113fa9e2858220c49c841102c854c749433b79816c55304216077503ade0a65e216718147484251d44d9c9c0fc841c13b384e423bde1256058ca02c2256ea0093928eab1038dee15881d044e12046045765044527614a82223f03ab51)
(br 75
(k 8 13 0xa9060c7be0601a38a8b806a20383d151562a2e31a881ac80646809130a87d9583f1081807750495e88210359110ec1e0880113098f00089879581ef30603e202760880f83479fbcd584e0266231818b83fb17073f053076f111529001d5a88082e1bc44979b511500fab3b3344228888abe8ab5108451790213f7252b0f09423ebd546ac2514851af5ab093b02411513776c4905ce525096f70cd07255315136517662091d60c015d9281480e136f26d8c5cfc250a63f0717210530728b788853aebac259c54140fe0a652149037153f0fc84185d45412220e04e7521078a4842990788c2ea53090bc5)
(k 5 9 0x983cac1c95814943e8784c5424741ccc2098305024ac2c670ea121a068129b210b49))))))
(br 140
(br 106
(k 8 14 0x4ba5988289d62c7a72e615d8c3114a2257398b1507187fd34a4cb1d990b9e0972a762539690078501024076f11d31f6858b39151c62227ad989585999071acb18bc56c178f4f29093234987ca9f4cf4d280ab8cb29f6b60dfe4f27e8fbf18bfc3ff978e8f2c3818071874fb5b2b81813393b6901e2458895ea5cc7c16fd25ea2213eeb6e4c8039c97e271607d6dd16e623d34a07c4591dc7c826fff320f880effe1a4e43f234acc7c88c386def9be9fa59990fca2054fc52c3f73576305)
(br 111
(k 8 12 0xc42169021a509c422e2a31043aad25e207e9f60a0f4149c0a82a0407c21fd83cf84ffa3138129f0d2564f4a0a4fec7303f033fb0ac9c545c170e17f96415df0aa5f528a9a4ac879407ac08a40a36e1f8a31fa9f10f52dcbd7a409ef938290821050843fe9518fa840c7f08fca31757fc3113058b6f1460a2078ca328f54e60a4e37c0ceb398290839829866187985ca63ec730285fe061f3f73f6357)
(k 8 11 0x18220a1384ed215454d2421bda408755a54c2a93839150e48ad3d2fe22560bc7a437bf83ea028afa69445442b82806271162704e26de2204dbd5c1424178908318290ab86f8b1388a88692100a45f486dbd0e22563a042d20621e3c8f7f07e1fe9a3dfca4729f8b27f621c5e3ca42062a0451e21c4565fc1602ec222420a1f844313fb0853fb150fecc63c1608f2f1df150fe618711212b07)))
(br 70
(br 106
(k 8 14 0xcab31c5fd41ce7f94bc407fc08ae26de27dc6940f794bc4230e1a43ec5f314bc50a75c1314c51775c711bb163ee3c3a95e0d7e89a7a120a9c5a35d0312995f181ba330c08022ec0bf8cf837e30a71b71050c4123a86dc5944c1fe2051e4b02f16343e282e885cf60c0f5b4c427d8c7b049e8495f8b811bd18721e959cc138a4f8ac99054d153156e71072c666b484d07c4bd5bc46e2a14f1f626020a29f54710b0fe7253ea82c7c427e82b8c4434f1a1794ac15d3d5b41b0915cbf2381445c44718e6452978f28858f9111c71f64f557396525054ca3884d3fd1f717fcf8e60286e56e2220543ec348d815a30f13fd571f)
(br 111
(k 7 11 0x4215f2a7c0ad6d3ec8f05776b65e23ae048f02c15667cc44787f8670547b5454e60085ee19d6e3c5b3bea8a988658f0291ecf31f130812566f46458427a0676f77513079283aed9e857eb21518a84fc385a8ca3631ec18d23d05f957751309c505e66337b9432ad97899d7c47db92cda0b9f38c4189754146f8f571b)
(k 8 13 0x5dcd1a57dc4388fec7d68c2e89848be6f4f85f1f691b00f9db880f565408d27636a207f8c07ddfb8da6338f87a93e6727d820463a67b0e5e607a9eaca1eb1eee278c412b8a88154d1719c7fe9f23cf43d34928d95b681fe268d21fe0a0da884f8f8946c61c504bca614d2bdd0124d1507e65315179f1804c2714548b10e7a2e87d979bbc7822f4cff47ca245897713d0ce423d15164671e86cff47ddc15ebf42a8f13134f40f30ea65113f3238367fa4a120a0f4846903eae2263d0901c82b8b488f11371f11e6208954138a1ea68a87f1123c673f509252b1d)))
(br 91
(k 7 10 0x6b07d5ce6428b983d37153081ea1e61e21b8beee249d47704cdd6c009bae8fa8be2489a7c40f1608d3b78459b92e3f690f100f1f69014d205cbe2c4c2ba4802c7c58ecf880097d392b78d8a52673cd869e186225ea08d2987323a29412d292ed2b65e20d23e24a14e3e24a0a03992f4d)
(br 77
(br 100
(k 6 8 0x61ccb680a108ab085f99039f8210f8ebb85ee0faf82787e9454bc40a9faa04a52be506e2a07d8183487da7e80a691f12b992f)
(br 95
(k 7 10 0x2a5c4be9c873d0a3463be187da305a48992043ec991f1712f6305615a88ed525e519bc0b87492503b2f3183d43c42f14f85e230e044146901ff2e4f95c7e7a409ea8814ff53cbb897b78f807aa7712f4ff07a87884f76d1c4be1c01fe9fe92f8b05b712fa76f8f)
(br 85
(k 8 13 0xa62f10e1e69f5b84fc38a9ba48299782f14fe7995456930e0603e5e62f5210ee7fe2492c384f328c63c039b9dc55bc378d48541561bb82ac5013156537497b00acf839dd4c315b9dc188a9ba4ae8dd3945e29f4987031f50a20e2f0bc437accfa4d380aa7f8158f10f50f10931e2f1fc14492f52102149c50927e624e18ac39e9325715d324f95d339eb1e215c0c561f618a0aae3e2124a2061271414564a093c33e992b8ae61cc8ae0be76673d63c417cc92eae1f630e643f571f11500c03d485e2a2e2371f63)
(k 7 11 0x212b3b838bc2b0ac5489b29792857511593e572f1f0845f6d19462712f00f2f650871410dd9897882481b6cf87f1f8382f103159099a3d6d062a078cca5e75ee19714bc4bf941d0754cc21fcbcc0ff0d28c47f52e280e1d712f1187))))
(br 161
(br 100
(k 7 10 0x7a0e61851cbe19784507c0f0cff743a0266e0e1dbb187ba6d00f5c3dd27d323ac21b88a1f14f0f9f8211d7729cd217cec99371f91a53c9f1f2f0f30211d771863fa30f760d840f60d4a6e0a4763799dd3f00faf978ad8e303e52f3f5)
(k 8 13 0x114923904eec5d8e41c075f9074923901eefa74c5383cb85e0725075062a8a43c6dcdc53942208823bfe9fa01c86ec14f285e227f6623863dca9f4c80983dd98cfc8771d1785e0e17988111d1793e9908839b9fa80f58b438538b6f0927f624b3aecc42505f743f1487fd6734905c1cdc83374e5aa3bcb9a21ec1b98dd030c3873394c3e5df141763ea8b6f70ff87442281c1877674731026dfa1ce88459fa4f5818cfd5d24a449730e4265d708395d14cf60c394707370f3a3))
(k 7 11 0x3b6d1f946fe01e1c0b1b00c375da3532b011711c4ac4c011171401e28285dc52b2fd1d8ba32bfd8ca3f3525e108215f3108714dd007ab8b460073e5763538da48ee25cac4414d7cbc0bd94bc53e0be3a5e230ee22faec24af8eee702092be02dd5d9bd18422f97885e0ebbcf8453471028ce118110e5e004ad4cc22ba487aee6e0ee26010f65077d51fe687e970f691b1f)))))))))))
(br 165
(br 126
(br 187
(br 107
(k 8 14 0x1ce692e8eb694f016322e0c9184baf0491303258c803190a4968e3607984175d0322e0613c4da40bd782e320c8d91cfdea8929134832ab2682c7c44934a788c5f0ac020f61170ab87017363292758e464a4858d8ea08a3fd3d4153911c470f927e3b48eb2fb78bd7b8175f0491f10bafe38321b390923616fea2ac163211f15a40c25216322e11f144f11843cc040527fec233d842d3c43c6f57440794812af85ca6f408c3edc46879482823931e1272a56018ebb6149bde8b74782cac4c2f4a4dc3c61c50fd)
(br 111
(k 8 14 0x648071e2b1bd182562a80f9076c6ee537a362603ce6c05c5ea25ead18faa8837292e8639be881803372f4ba05f440dbecfe4149bc8af8086485a08b5193261dd40b2e80cbf37b6c6e5d01b7d9b6f64eb6cde37078c8af8eb2106e5255770dc61c903c5542c6c3c0f62ede3d9d80672db8d1bd29375f03c48706908bdd44890882a317511532464955842fa30d8c96f2d5fdd57f5b63ac6c5575cfc5)
(k 8 13 0xa3308d94a0fa97e574d24b97a3fe4bafc82c06bfa54975f9059fc8160334a7eb7d80adf886d7d415a37b5f0d61603e4d282a210e1fa250f0a8610fd11e87167430a685eac82d7c645eaca10594407b143e67406af8b80513192277a23e28309d55ea8264cb90e610685b1a443c23861410363020f19b81c8808d9781ceff21e0aaada505442be54716980b78056f00486d41054495610f083a638b080858d94603ea7f202d60ac63196103c024fd41002c66fa3510610f104058c75878c241016f1b1723)))
(br 192
(br 166
(br 114
(k 6 9 0x218885ee4f9b3039112f705ff2e21826deaf31602eec7ec0ea9596220590a7c9396a1ffa8c1d27110472c299443a509fe89c44790b4329)
(k 8 13 0x6290e484d4f91be1e346283874440b875db9d2f00fd53c507043461291a1f0e920364c250bd7c44f9705a691e0b871d1f511a11248bd04294304449caac8681501fa9f33ea220ffe5fe17f8ff80fd114f9d74fd007cfa6a7cac81d2493f61c4d4f98d1f502a184bfd2a9fa222cc9fb0e26a7cc69fa8192e0fe4963a49bb0496f7b5b871598f03407cc3a4a78878920114f9873f55f14b8aae82fb1ed6423bd87c898954b11dece40f8898bc0f7303c2c27e9783e21a21d669242fea0761603dd647fc4c04c6cbc5db08e90ec946a4bdeabff9764ba789713026836e0605f0e4d1d7b01ebe2734baeafb865970e2b21e798f08759a54340f3ca6cf807a0db8163a1fea4a1879c50796e2a22c9d18b))
(br 145
(k 7 11 0xca01bc82b3c8464a15922161faa660916162e3c8d8981285af806a213564208dc6978867b4883836272ae1c32ca099ec0b898931f50b03016a6173046c8d1c0402c26a24a1d8410b511724445a397800a0a88ec8c6c3c4100de45e0763faa6461b0432600c645ef2096bb26234717bb)
(br 173
(k 8 12 0xfd0be5478184e08fb190fb60818580593e744663ca411eb36e561280fb197f026827fd30220ed58cc781d5dd586c9a1652f235dcc4a39db84688ac9380ba2c7ec1a060c9590872f19481dc12b03ec17f87de7a945560616aa0370e0e005a788e8c8b2e58749732cc8f591cc3eedd94148083de894955642e875ec23469faaf8811db8ff8363da482f497fb75044078db8048c599fbac9d73fa26825b90dca0c91c7807410469224893d65211cd954652608994ba2a81e2c0f1231b0b47)
(br 194
(k 7 11 0x2ecbb078c583a56aa2ee2c021262cba568e142bee4f98bbd21d2e0c8589d7f0c236225e1782fbbd50c25e9ea972ec36163a003aa210b08e214f56f495f3945daa97613798b0bb76bd4f903c42c9ac22aa1f605d5919550ba328e26562684c5e05a3808b8316840189a5e2d540bede2de53f49f210e220e04d548cac00d66dc7b470141)
(k 8 13 0xa804fe51c4f902c3a3ea06c32ca0e93c4c9c1478b7b0859216465940c8bdc0aafbb551f169f25a81c051c8c117debb2f3f3041b74711cfcc4c0d0c8e936730b030037a13c062c0fd23029532c808018b1193a849e5ee45aec08dfec931f59b3980858063ac0c342397cd3d51f1622d3d66c528687ea1f5411269ea01d4e3cbb418b0331e00a0919f9806d1c7fd0451a3a7a9771ebea6484628c5cd85898269fe9bd8437b08fa84d1fab0808a9e58fd4640c02e4c23e0bfc8020fd51edc3ce3dc9307980b1930bfca7880b9b047cb531905ae5afe9fe836dec2f7160de29e5b28c918e821231bc449bbd0b74f5154706f9315c95dd1)))))
(br 177
(br 222
(br 166
(k 7 9 0x29bb16e0613e74d420742e226e522a0dc3f4b3033244607b85444a43c5902a2214c443f6141253d6fc9f211d981811b887ec2cb3658237fa60888cdca407c566879611a4cdc24938b22e31c3427431f1bf8f01)
(br 103
(k 8 11 0x237bcc64191112a8e6083226066e1ac34923fe18e4d1f50d01eacb0a63b8e9ee321ac349232c74647dc019b81537a30bd03124a4de6c196b7f3bf0520c819fd7f4bd04652f2d64a82a2f66ccb5901030f21f1c711949bb180526ea62abba300153231b1e59ea06e52f2bd2f42a8ea601323291257f1af20aa3af56465bc0232b7607f2befe1e304ffefe6f17ca6222a8e065bc068e805aef4057941595470540206728156f11293793)
(k 7 12 0x3a568e274bc6f4923c1b24858eaf8076b0f20d2f0048c6dc408c54d60e01f14be9201cfc6c06fbf78b15bcc685e9b8fb88c9e06c92f49608958322a8e3ad2138ee1fa2696e8f760a823d65f690dc1fabb9d00eee360d82c07b94adc149d5fcc296310e5286ffefe0a5e40cba97c8f3ff8da3b7805ba8788ea758d91e7827cdba39ca232937490f)))
(br 216
(k 8 13 0x95c91762dd3c565a6f22cd7c1717dbee7fc0574d7dbfc159b37290322e33c3def40c0b925ca32037a788faaf8bc981d7700f3e9b491b4703a0375f704f562c645c0c03c5aa92360b7175f76ac583a166545dbe4c8b728ca3b48076b0d81a4b0499480cdc054c5dc423e2ef404ca42c2f7f112456398081f637ea7fd3c4a565e42ec5c3b260764dff49f238958a51e34298a82a0fed3c41fa22c45ed4c041b06c34bb9d2f03c1b010a62e2a0e0450c431fd09b8b06c98b80d88a18012fb1fd86938e8861b034012fa34905)
(br 186
(k 8 14 0x694f1353a2e2367423a7c89b6946b7a8c84d1721c1d4ea6afb8ff8fb88d4f908ecc02c4d829f2b33041c43e635bd42301f36e29d7b37f5fd08dacb3370dc230fb0148d5fd67a7c81247eda40a26cf33e35bd67cc0d2cf1d7a060afea7c869245d647fd8c118783a4f11b49660a860e2d60e348e87f4348ea780a82ce8360e678e87c8a31ada4fcca3004013fb5db58fa81f3a2dc8fc10f90271e1f70dc5f110f904c134f70fbbfca7881ebb0fb8a12f72983abb1f50f95ff022beed3165097b9ea0b17ad28d53234376ff59191793)
(k 7 11 0x1761b0b90e6490a49a40706b884ab483d1c798d1a43c9492a561e3fe01fad246bffb58526f1f2c612a6e0cbc948958f473244b8d8651da40f7101d2b798d6f0a495c90331e8e03a321b476906dc50caf2f4f2de25c98f20cb78279e0196f4f9473c88b484bbb00b882e05c05ac12dd89a2a24cf62e49015fd2ec8f1fc83dc042a10dbf4071f779110585))))
(br 197
(br 159
(k 7 10 0x4b8aa791e4fc05970fd09ef2c901f66e38935e4ac4d75a85a20bdf82ca8798b438db15c9043d6bf65e501b072106d7ae52f1445e62b2300cdfb8b7112c959bbc86b3f350aa8b83a2a89376360d836fee1d174f03)
(br 145
(k 7 12 0xc9af86b8bbb0f7171f505c3d8baf922045e6ac4608ca31f9a788fa801a7880a080b117b17bb24422efc00c043dd8d04bc016c6069e20c62e02824636a60025f5910cb220e36ee0ea1f54f11d50423250471e488587ea980b9103e4ca0e004410f07116862ffb185918d815d191841230b1751)
(br 166
(br 186
(k 7 10 0xe91a238fcc445c3d87c8425f888b91a4d0397a083a9913c9317110221f24f2645d643443aca35240a2df69fa0dbd87c827a7b9fb89fb66b088e876928605c92c64310c6c17617365a90b1801b3434123)
(k 8 12 0xaa0f53142386a2fac52f60ab42eb270a16f9b016274143292302f018d01fadf2a1b9480f5018b124070e80580b7ea487c99400b79461a2e06dbc8d5987c99429809461a2ec60043d62deefc1b86e025221ca841116482e491271c5aa4a088e9ea21858fa8269fe8ed0c79239c8920e8ed0c2d8dec5f807bf8f0111f6ec93c8b71f111e3e2860e8880948939f0750c49f58ec5b8b879e446562c0176f1137410448605936a2c746084299b630533675a3f4e51e08a0b780e9b431b23d1))
(br 173
(k 8 11 0xa24abb08fb707e879aec7402c8c230bc41d0544038758c1d9177192ca07016074101c173646763614b44f6155ec3c47285837d6b706c1d9423d885ff2b28068e7fa0f7a28ede0a6f491e5370f902aa08d8381e29b1d4368216469201803af5410dcfcbf20ee3e54014fe8eb233f1263d64458b72ddfc7acef0d83e8a380f7eb16fd66e06cfc1c4122dec47a65247822498798239b1f8fba3818ff85f3b2480141510b17)
(br 194
(k 8 12 0x236b11c4455124ac1ee22d54470f7154aebfe3dc2495a843d8dcb82b55127a28e1600c46d624d5446bc44747f82c2385cb8aa571ee9ee126f415e8a3ed8771283f4363a1e5bd257c0d6b20b0f72ee8447538b1772645a882ac5c98163aa63249063afd10ad5402dad8c0cc78527edef2462e2bc8c117b1e74455030f603553c80a44685542f26bc8fb9f881e23c8fbdf88e2a91cfdc3c8d8554fd3fb126ec037f901b39793f15fe78060718aaa46d6c61e414e8a3bd85285051272979236f41)
(br 222
(k 8 12 0x54956f1ba38a63ff3953e41d3711c010337af252c651855761d1f57b0a6a36301193cb14f1c49f29fa97ac63226c113f51ac7e3ea3ee5eb1a0851e39460ea60e85ea78c9a3f58681806e7e67e820040c793f1191f704219470074f947010193701065e4a58c2bc1d1c5611e7b0747010951500a387e2c8cbc94b79185e9fb8bec0cbd0a57b2a763940c066f4b2c60cb794bc8e56509e20b1f517d7d405a788e8191e0b1a6f66fd03dc7eef44d9fd9ec7f26e520203c6bc1b1ff0160626cde540b0f2165213c57fe563e406de8519b231ff630f2857b28ca4a3956f02f8e8798a8be2f8e8fa87f28517fc0c0b7b5393478b)
(k 7 10 0x31a151ce503ff0a8ef60b72b7900e26c7fd8c976f8b470fb39427cb7a3c29182b069b847c59fb8bed3c16464ac5bbff80cbfbdbafbc5bc80e2de2c8c075900e8217dd047dc23631ff0345f78b934703)))))))
(br 207
(br 159
(k 7 13 0x6b007976b510bb20d89792e0e36258b225cacb8b8f2e50328e11d0c320cb088619af75f71261947d508e9fe2395ebdf84b67a38f2477ff1e496475f72340b86a3eb87d88e7f50444b195f70328faf0a0eef65d832579e62856dd1c3bde6ec95154bd11d)
(br 166
(k 8 12 0x1496664948016f8dbf0be72ba2008954b11a1ea037e4b92a1ea8f85095154b01db7950de224324c1f1b507444bdc39af985f3370897ddfc78225203a31601c2e1d111d484b335c010a9fbb6cb337bf0f25264d9a57458c1708d21bb1e454b5014908f7e046ed7dc018f1e403a23b16f606c794f9a0888951b12ab3010b017476a036032a42c62546d6a0d90801370749c45bc3c9481b11b30772ac6006cc9d0c0cb41111f71ff0840e9388b781b0b07900e8d988801b33c93a1c28e210bfa80085948217932c06cd8c059083a224e07ef662901373f123)
(k 8 14 0x9542a3c582a0b0ebd827ca3b188ede0ff88edf0a3f12306f611d0a4148a82c14b08ebdb1800e7e020b410c8fb84aa7c92a028e11c5402792963052f209f2028e4196a52f206e52f33e23fe20c52f2b2136526e0fcc7ed1e55bc8c08f2a963a77852f3760472f7ef0eca8a8294fb852b207eca48f2abe66a854a27e628858519b145ac511463c3297deab08e80c5e89b6238fc57e1f20e82c49958b015afd83a167e2ab22230027e200df807891c7dc040191d10043e4076d8792f03888038db1b7bd83f107db1801796f234101d9700803a31628417761d7b0def22ede43edca462f1a08c5c19403e8a3918d808761b03b234717bb71)))
(br 228
(k 8 13 0x1e206c3c5fd40e8893abc01ac9c40ee5aae34640313b771a0702c753405f241b232100bcbb528444fea5201692424e0171b960471b96235e0b2060594878171d108827103a5f21f7571a3200c3a3202ed42a05d5a0a697989715f182ce0b3da416705fd9e1e05030e34ff858b77f590f02948f609e178238bff85d81d885bbcac82c3ed7f5fc9741942d56b81b589e0bcf8d6302a0a9f982c5c191d93)
(k 8 11 0x114588d2208c3dc4d21ed2b920f2f61e0eb4a3a341a6ccfdc771f2052fe599fbb3c3c67a3b48ffb18115f707416f60c918bf633e7f5042fb0eaf8b482305255a40432af60a4ab49798ff80b7b938503a2e57a448c71b7ed3426a55cab35e3cb8cbb38c6b7a871295789e9a3fe3ee0b25fe4da343ef3fc3c8bb8b8d731fbb7a80a48d3e47159c11bd4ffe6b1fbc6c7c84a87d869cf4f92305fd0fc1591ff6303f41f203c2c740aa5cfcc161d179303)))))))
(br 120
(br 106
(br 192
(k 6 8 0x2bc35920586f9f002dfa2220aa7c5fa50d470948364e289fa2a37a342e89b145d151b6be1b97c92b05)
(k 8 15 0x5ed405c902a1e03efc167464c682ebb00b882a0a8057f40111058517ca10b0a6160a8e8530b214757dc9c0503a0f71f50220aa6a1094fe2094168e143cc1b6f0043fc3e41b4f1a28e1df48af3382cd883537104407edf82e48b8988ea106da411cac75c400d982a0880c781b11950c91b8b00eea87cbf9ec2830cf8d84e1eb08edf8296a258d86482b0992954b1d08f9211f256425e8ca8a8b9c83a03f49e27a06c3dec475b07a40879e083c1d0fd036117c61185d423cf43cb70f37f1d136c212d092c6c3e4128e8059b1b4f00a80b3829821d0d83baf11fa24ba38aafdb92e1b05b61af1d3bc552c017461c03d0b1ebf052bc91745))
(br 146
(k 8 12 0x70f01eeb06250d1138b9480c54dc06117981dc96f852103a1585191727274fc01eea0e4a0bec25317184d21707150d4701b5780d9813af0722e2b2a3242c1517099740a8b9ac6e0aed9cc782a450544c2fb14af0105c4c3d45dd7b30543d11808c90b0045d1405d7f405763e14054062cd205c5400b08e9e84f8a8ba281d1f10163a1f20054c5c4c07eb580bb5c2cf83a1b8ace8c9176f5dbf013aec28e813c2e48b8340fe53fc4e160b9080b270d23e705)
(br 151
(k 7 10 0x26f142c16b36223611e0b8a16ce3480fd03f5d5078a0baa65f3eb07f83da99e83faeb4e2a0a0e04783d44e046c2ec0ddda88b1b60a1ea10f828ac3de116042a93e58fe847130521ee7b5d531517)
(k 8 14 0x831d808580206c04e41b0fa8ec07ee2a98983805da9e80b1b2301e1fa3a046361d0f0038fb557808b846d781aa80fd0b4ba3c0d919ae07ef1c787f380f476be5c2d45d7cc3574416af171b0c73daf1d0101b1d8b06c8c438167f25ee23bf9ee29cb08283d1107a220e00a6e9a3a2399204be96490a393c287a26932a7298c939489a11908288bd577819db08419e10fedef4edebe1f9875a3afa898bf6f5d53111703905228e80161cf472c78ef388e21c7414e40971f7e25ee17b84e7b8200c7afe00afaaf85bacc78ea28bb084e94e263905073f15))))
(br 114
(br 192
(br 81
(k 8 12 0x2079d85580a3956ca0603d04111d9945c5a94abbc802078fddc67632c795e650ca16416f11d8181387922ae5207b2bca48e315eede68407a88070f2ba48323a5a84445a30a48f65298c8b8a90a42843572979084cb111495e138857cf8d5414878290171652b10d921043ff1b1128c8407eed60cc5c9b33fd05a97f8880f0a97fb7ca1822089fee59481b43648549fb56303d9207fca7c7063147ec776a152705)
(br 111
(k 7 12 0xa2106d1b182721410163fd0f2b81fb079fe82a181a1449c5d829fea1c280f1410341e35e055d68c4db18ae1e23603c5040d078d781e34626d8c0b4d8788dc181a658ff55e1e30b3e11ebc1705d468c0523cffc05a100a824202b27212182ab8db78038780543571b3b0790aef25ea8f0a00f3b03470a2aef29101b577927290161e176519)
(k 8 13 0x2e0ae36f376052322e2a0382f14bb16a178a0788323a0526559076f2195e411034f503b1114a39963d4c645c572c1d0645c5dd0976761607887abb0b0b81388b789655328c8ebf8369f05dbc0d80b3e0e0b830e2161719176160a8b9da99582e2985e8c431b29cd22ae447134d7ecfd81532c45041a34c8dfa8d23eb0a0344711af1229b26dfdc3c40705a18d9d8011fba3d1c2b651a42ef20883b131b13f6128fa898568c15bc2b0b2852b09c1e17a9de4eae52f21e44e521c3de2a2bbc88a383488a189b1715651951)))
(br 204
(br 187
(k 6 9 0x11a030044f90067ec17f95e882f1e2a520a81938d443c19150315aa82a55054112b95c9051a885c540a43cedbfcfc150555f0a15e29ef15830d11b0f0a9df181b62bdf07aa0fd0347)
(k 8 15 0xa4498102a8e2352606143783a6c03a482b360a8248ab7c186403a486ced043c0188edf0a01c196e320562c1b5f53242cec3bc560c1b06d05de761e08e2aa115b782a2b19196009fa39de888f1a2e408020551cfdfac01fa7ee8ea215508ca07360ed1c3b08c0876cb6eae3046408c087f8015306544adc44c40d08ad36022a228a4c091e1df1a3902286057e42b11c55643b15858af3b11c54572ba22844e345c0ec54a4ca0153bbf53f054fdc198f470a20ae5b7f80d490a496a31f02ae30604ab3b15e6e56e27250b145671032160ca488119150644e0b2b0f55))
(br 198
(br 84
(k 8 11 0x2b0adc42706c3252651255e8e036926aa8bc80d49005463e055c089ff81511ef1049a30d18444ff4253c82a3880c7938286b110e82ca11b1e4ae712cc15bc24ab9c465741fe9927927410ada47902bac039b0641b1253de3dc0b3554504a55caf0282e9fe82a54adc44c57ca95eb3472cc01599382850f19820624b2416cc0f5468c571b14249bf12c4e2de23e200834c157cff8f8145)
(br 72
(k 7 13 0x154705414238714740814047fe3c1fa3a040b660427fa0a479920b032a07fcafd11705414064bcd3e456d2f2093031e9501529054ac7c80b6634815e5740547edfe8e3243fe4e2b94828aea1159920b660427fa0ac082ca8410534847eb038abd1291779130ac5fbaccfd1c05457effbf70ffc7c08170042aa346024c0d993c18942bc91b0545)
(k 8 13 0x15e8e55abd5c57bcb487505c568c360a254adc41e76dd61e63dca55cd20d89c4a15050adc44caf3898a15055507e11af18a161703422a346408848175578da280a55d081e202909584e1387a8059b06cd322bf235902970088b098e2f91951015020dbfa8235e061176b3f05c364220c14449c653895c64bccfc42706e042b138dea4aab0aa5317151902b271906847098b9fd781b2adfd4a415810ac0bc50d9381e23faf0ac4e2bd785556327e2058a2e231d36a22ba489251298f21667270f26727250ac1e39236078845473faf1ff1f7)))
(br 186
(br 84
(k 6 10 0x124571b036ae712f30167e1d236a22238b28c8e27901ff83b31c63c143fc4d8d8146783c6d5cec4c08816040681b51118103d8a0b66e545)
(br 60
(k 7 11 0x16927e20a5e53f41d0d80a0febd5d243fc150299f8be883ebcec9527c871373f11049f1706c0d17db3888e1e06dd56a0a3ff065d02a0a02d98af010a9ba282f75900f591ff1c43fc761a076feb1f29b29042eab50555)
(k 8 12 0x389e85e8c511b12236762b847c0a8b887f814a891c0b66286041b058f450142d68f1c48d1e594aa8210af2252654916b8ea214814af556107165149b81951110446e0545055560c050ff11f0257aa86e554fd0440a1fe0a27a578bd18a2b5578dc18511f84564ca1fc8a2e712b948c9799f8832a4d5832a4d5a7e95e1fe20437130a97c81ba48cd5abe0c08849ab57cfa086cab579d8361fe3fe0366e248c8111915066ac0ed1c0be89b9fd78981a05559f31f7)))
(br 84
(k 6 12 0x158f25292826938824c7a38ca0657f419111d94bcab898514715856e214451b51449c1063dd644449912901b511106a3828acbc836040dbcb2ab9c8119523812c455e3c0de38145)
(br 72
(k 7 12 0x11148691d0b28e3cb2946bf1291708e7ee8f15cec209b89de544239fb8293f73b105e4148b8caaf1e924791c7929a10599502e1e526e0bbc958981922ab3031e0441529372b4501dcb054f281511e4ac4481238688f470175d238a9b8ab08815d12717792901b57492ad4417156539)
(k 8 12 0x71810499f0f38871651e4a55e0c7614aa838c7c083fc0b8a8ae0c293b4501a8e0aa29963cb0b488e651e4a55c2a95b89c942204531e5f23287a80f18e322e52f20788119f83052aac23c95464ac0f25622b240f1994089e8ae08bd8ae7b91831c46e5a93b080b3d249c4111e49c5cae32525e67e250865b2a3815cb293f70d272952041aaa01fe4e9f553f112a763ffc615c28db89b28410f0645cae52f20341c4f87883c92948c858ca0d212b63)))))))
(br 102
(br 192
(k 8 13 0x72bfa871879f05fe2aafa5031643a02f0e2ada7192e0b590f38958576f0528f4302bb1948cda83fb68c8a84959294bebc0ef43bf0822212b038574f51c817f8cab8afc31e2188f1921297840c13cf90cad241c5d68c17f91e1e0171272f4707a1e7102b0a52ff27439787c7ba84787a486d0f1b5c4ad0c5bea85327db14c2fd13491e1f0e11c0d1e322aca4381fb8a2186c521c4ac736f5149386d01cac456a36a18a4328ac456a436f5878f00f1ff8703c2693979fca9e0cbb0de87490f2506f29a304424af9974088f8aa8838f0f1ff87044ee2f4d1505)
(br 204
(br 187
(k 6 10 0x15370150f8a3edbfc7b338cf3f73ff1f7a520a9546d054af0f90bb7f82a17d7d2de819060c89c27179f1815d507e83e40c152b6747)
(k 8 13 0x1c0ab80f75f50b87800854dc0c2b818931f023202a8eae04eee13865263c1911ebd40ca4afa8a878af033b8adc6fc15a3c4a1547006ae7181850ce3223f45943adb8771b524643e423d261c32cb4a428074ad2248018ca4da8575e3ad6e2f28c1d4c3a2a2e28883472b04093c7a19036aeee20bfc2ffa5af0e206ca055243b51866dce28e054bc27c18da32061d8da331f02ae2657854af10f2a2ba20651da4259781d8116a3602ee4195b88b54787a7e3897a38af2f026ba065bc87160497ffc706694ce5e67b1f02ae7209a6fb07af18ae7fc08f8e2a1e71a555))
(br 186
(br 84
(k 7 13 0x50c84d358453a2b8c8fb98e6fb146bfafe110467424879c4643e6fcaf0fe80a1f20163d3e142bca907ca5f8ae2aaf01fe15c74ff59eee11c32ae92bea092af0207f82b7d87c82bacd1fb60a6938a786d1095d25944c1b1ac741bec64fd5240e87e83b493f534d7880dbbb68a23a368df6db3fd084dafecf490f906d8a478948f49014f45)
(br 216
(k 7 14 0x14a155a80f029fe8debc15d1e60fb8319e3dd5941d879821531d8766f5e24da8b80a0bebc7dcaf2bc1e0882ce875490443ce23215d243ee0c80adf60c9462f31c58dbec3eebfafe1100b5e6e1e61f20c801190f31aed45d7463c089a3a4915e1fa0dc884d2fd982b2eab53daf101b694663dd430874927fa31bfda84212c85240e9fe8e2fe372faf0f91461e675da82fa5af1745)
(k 8 12 0x13c17c18b817855d134da054bcda268ed7895e9e074545d1420c14bb71610a62a2e5aabc7420d661db5544d0230e07ba928bd3f50b2ab0e2a2b8bd0e17af536bc4f3949a191505e9b5e078944d15136bd567cc7dc2cca97a2bc2dffd3e402b3eb2bdcff5502f060269e1fe4a93e60e7c11e62707666d8ed3e55c37a93e43fc4f93bbd081558f1264ae7ea1263c4b33f503dd4944f9152ccaa04dbd6f6d402a7cd7a7ec7c8172a9153f41fe155b45e0176c8a55c713e440aacfac8371357831ff63)))
(br 84
(k 7 12 0x125ecbcc7e15b889209e3e2c07c8798ee5e61967d24f4142b02b485629e0c4f0d9340f9af950270fd689ea9c05a4b284a1f37e0a2615849af59802818f055d071271b03b1b776d0053fd37bb8e82b4740862afe94fb746af054945)
(k 8 14 0xaa7a3141433d186e3dd4a106c9aea508920a4e4a0673d05a30993fd0882a68a85e159382f054daf00b5e0289c2aaf3d005253d0f909aea27014775ef602b4851690a80b5e722044d95055504d3d270089e8d829280882a68a80b5e3fe3ee388a7270a8a72707c87c494111d83e4111d8f8d78282b7128ca33fd358441574064551cc5289d40f5150765f5f0217d4e3daf0235e1f219e9c7a3e20a8b7e0bc6c0b8d21e6322a178ae0a9949e0b46368cba82f4708b1f020e23ff1f7a28c945d8f05270118f81044920705af6f)))))
(br 90
(br 186
(br 111
(k 8 12 0x55b488a7e20ada48ab60049e8a86102b73615f2c2bb18be48405f59545773bf911a02872bf0acc884b4702ba1db92d1f442b9fb8172e9bdb9cd64fce70175f1470875621e385879362d87c85b2c8a8ba2863570c62e261ba29f8132fa6c3e417a1f2ff560b5c77f0f90b0f02b7a02f9de55e44a439f2c86ae2d7042d4be5640da2a1c7845db114ec56f48f2e81b430873fa8206d0e3d1604167047ec525ac3aab6847949cc3c13616521e691365)
(k 8 12 0xcab5218bba11e4456105ef6b962e9e4fc548103d175915030a297b8b87abf618d968a7508b17633d59b51549545b4328886953170d242176104347851488605d4c4d940be4869fa0bdfa988f157f112b02c1fe0ac28b20b9110c4313652c4691fa8a8caea4311511975eb52bd230a2932bb8e86d298b827cf4a63fd38a8b9f816134fc2edfd65b45e84509ad3430c89959c3f002c36a7a2f94c2c0f19456740aafe290d32fc2b322651d77ab))
(k 8 11 0xf479cb0f396ca2ab223ef450e8bc82acaa2308f24732bbd58250102fa2697909bcb008888f53078f2d2ca479648f0f22948a8f20108fb707e879c4a43cb491e79ab657721412b8948155914aa838ae9a49c38939481713095c4451c05a3d0c0f15652b1d05779136ae56008ac9d1c0ade8d1bd452f459793980993bc85891bd8f0f10c3b1fb891cb8fbd01717d42d8cbd439b19380f15902d8e45e55ca411d64541e8ae88563dbc81ce7d64f414acc8c78784715696549))
(k 8 12 0x2c050157d43e44e95945940f3482a0ac20e02a6c1b12236c64243b6a480557cd8651b212685651111d21c9a19545c6ac5b0887f40516a675fd7f1b56c05110f915c08878143e49f3a26abc671fd0ce3fd088287c881bb00a7c2ae83d0b0cf2a0a05b8822ae014ff4220280a1e70a00a1624a85beca102d257d6043fc3e4249b76c3b1253dcaf59a3f6c14d228b8a7869418ed440a5be47fb0a07c18ed25944c36d58743f06db5242487981faa0fd182537a27476da11810bf01b305af10537e850041424808b6537a4791ec260822c2de2850920adb2acdafe2888dfc087c836125b7140e8d82fb1b49014f45))))))
(br 177
(br 126
(br 109
(br 145
(k 7 10 0x3fa7a1e05cdc1f7af05c69955abc8173d07e81fa07f23ea1a3d1737016b02634de65da4048989e20903fa7aee1496c669fc819d809b8d8b500c1b23406a63f64b86b1fd11eaac9080d135aa3aa83d0d948393f90b212348df0d0fd53130337c5)
(br 173
(k 7 11 0x3d8de1f61252e9b295b03d1dd305dec1b8ecba6810a1c9f43bda481569a4f485abda4f7bad7843848f5d4691e837defa4f4343d4d1d9305acdd7de85f3976908c697723c420091a4814e880852137aa1f6d147953b371b03f4b54386d2455238cfdf0369c5)
(k 8 12 0x13a1094e46b975e8c503730058dc3f5ce5cbd1d2749da31de8f5e4ec983d178ea68a97e81d0cd3f0467fde10a98ad1942366e3983a02c8fbde890a98ac98b8020091f70ec5e5e4c35c9859cfdf846659aade23a26e3742578af1d9700b981766dfa1c11128dd34074e40e9c9fab5734e75e54a3dc53733573410a98bc98a829425787a8b3af0fd09459d7cb8e83d970f42f261ed78a83f12898175f707acb8d879c91e63408c85544bef84cdc0c6a8ead4159347c569)))
(br 107
(k 8 14 0x1ccf49b7f51e57dc0b9ce8e9c598a1e09b8b9e3173c3ec1a5364c4dc55b2f40f12a68d35e2f416320593d364c696685fa691301e9d5fc66ac9a3f8887e2eaaa8d2bd0520e1bfafb1a5674c0c64dc08b349c2ab48ce281b81b48aa2e0197c9cc90e2fc1444754d0bfd24d334bf22f262685cbf205c5424db87f49b8110502e2a03e2dce4c17098beeacd12445170f377b0bb5f13b8695f1fcf46f35f747e9c585d9382952d2ea1fc24734d01fb7e6e1f2e05efe9604e69282a8191da71434015ec05af1283ef4668b8754b93c56e126aa4879b85522b341f378a025d477459d65c0dddc3c254bd5691b)
(br 111
(k 8 13 0x1b06987e826d317a3a100b748680b0d195f0b6df0cafbd87810d18b8420b8c8213797c47e03f2021f38ebf461a2a348d37a02808230945805b714c7823290b6a878d9b85f0b18d545dbfa942a8aaf9083af49082c0aaf809bd057b128ea5fa30d0aa1e0295b5f0f370bfaad2375e2a8210dba9465fa16d543a9cc7f8fce71b360aa27160686c0da39543e4551375691542adaa748416c855434238526e7e8f1b0fc5)
(br 106
(k 8 12 0x38e690617d34dc21af073750f03ee776e27a0687151b98710f5f3d14602bb530b000c04dd7c51b9b341b76e208b214cf7873d31cded4c54150e6a63ec9bb0043f50d2cd0f0ac59094a0554c84357e4c5c6282a6e061378baa0bf78c57f66a980f375f2114c4d7500f3528882c3868371562d0ce8f2396280f0f703d1ef41c4041fa25b9c51c668b8bf112db8819b82e1ff87776ea2cd7d4a157fc594238afd9775feeb2ed2078eac63d2f437c98895e9d03e4cec00df88b0103373f303d360925a38113771051b)
(br 112
(k 6 10 0xbf3a01f3a12e062a01808b8c9b93687c500f55730021fa6e5d81ee6c9006026e2ee20dcf43d13e74059e89f3ac6aa004dc371fa14d)
(k 8 13 0x19b88ba3b5023424590806018c8064333de1562c519471ee8e2a10955cc1d91a851c40c455666ec51b999a66bd83d90c5b374c1b9329eaf613dd0a50a7abde38f6e7462aa6098277a0aa9eee7760034f17169c581fabd07d40c87ed09b9ce8c05ac01032590557acb4705ea8bd0197ab76ac6aa0cd71013703c978b690d31655008a9080f9700c51b8809822d808fe09590f3725cd20187de845a7aa8f4ca30df549eaf651cb8a86af822e8476020ec043cdc3544dec764ca6c3ef4bb013172e07eab48d98a04b4800955c5cc6b00280cd80180a78b8b18d9b8583d87321d153150a62b460a41e26028a445b181808d800d8c046cc9bb711723))))))
(br 120
(br 106
(br 99
(k 7 10 0x10392015bd8502b3fa28e7e024877f306fa27ea82143de2a64dd8b888732a4557c66a8c545c0918abeaea1e1a147a651bd8a8150d0b8fc97a01e6c2e2a5fa39c692e1b6f81a2e1e3e29c3a5fa90765c548e876361e5087dcd517b99aa62e1282ffe71d57f5bc17538f99a7511a91505)
(br 171
(k 7 10 0x196820ab7a3809178102a0acfa385ec784abc668b8a97f8697a0382e1c736ee9c37930a07af439c90630f171504b238deb96607e56c0c9125f7c1b670fb0f5691f02ebe0451c0f3f3334a975a71b05)
(br 189
(k 7 10 0xb82ec6ff24c8121b0f5a703771090dc88a61b0be698a731b854150d82a08121b06c1517cd1c41b053d037031f428360a825e66680e820a8a9150705a98068ae68b80a371b9f0541ed4c55761203faea7a2a4554c1c518cda7ef15170dca1051b6f)
(k 8 13 0x75023f20444810d00f111b03474140d888171105c15a91f0fb2046e01d042e258d88976e90bbcda703a085c3a12cffad2363fa22f502b20e828151f07a8695fa8fc8871751a424356c0545cb2222386952348a8f87d805c44551c158105414731a411338b8a8f81ee9c547c0b93a2de720280bf9a7f26789d4b8de81c8ea9c7c4a7a91514efe0e39b7b9e0174f9154705e040b8a8288817151f9f01433475c423cbfa3ae20b7a39d1c8a2a69c144cc58efcda717156f85))))
(br 146
(br 166
(k 7 12 0x59809848122f1eb36f037420de3d660de3d66173e6f830598f0f07ba98f159d0340d0348e0c118f89df38338680d0714c2c8c2507ee857e41b07e46173f06094ffe37159d142ce23c8c34118e908ce19e3c522ac9176f002520236ba183b33bbf19a1a068b96642325c54264f79b58017120ca97f05c12848682e42de2a039d4d6dda15fd0037eb33b85)
(k 8 12 0x7c03615f53c391ce129c8f8c803ec7ec849e471f3b6901ab2296482e0cd1917a7290429d073f07f610bf8fc1c7d12a5c24351c32485ec1c9fae982383cd88fd311f2e03e987a8b7d37f172fd02ef61e238724ad23e2a0388c716e87d834e83ac81f4e63c0f11df60dd41f784b20605c1d1c5468ef964294653ab3ca3493ab2df031647dbf2d80c8f8e3e8a384868298989e0c00b8811c88d87848073d1f68429dfc64116854e324e2e2a52054e40601a12329d2c84f7523c470d0967d11f37))
(br 151
(k 8 12 0x4b80407f41df4045bc7f138ce58b8a9b8088bfd0a328315011171537097830c5d705c4e0c24dc538382f060445c64088bce8abe818377d0aafb8a6e8a911348090d37445f41c196320da3292a40388e5cb8b8aa3847a0888ddcb450590d01273a245151716a05c0e2208f1c34263df6041d41e3c04838122f064183a83c782f072e0120e1783131b10c1309dd009bf026163c23cb84c6c1d53a2286044117504c282253ba826137e4bbb0228c0e3b42c7820d18b8120e5190c07091b830111c9ea14c088f0a6fdbce40385d7f40705e7c076f11850f609d383869a09ed4c5e0c3a9bdd7ec0beba980f975a99d1505)
(br 91
(br 171
(k 7 9 0xaea6686820878d858751c7369c05878d2ea36ce0153c54a9ceee80693f2361ebf201a1f2efe1c6ef345c250fa2235869fd838c78f8020a4203c6c2c7d00a7b1b0f0aa38478bc08344e8345ca411c78260103053707)
(br 166
(k 8 13 0xa9716b03f47e20ad188800b891bde6538ea7a1a06d0c40efa343d4153d23bf1660235be92e2a5f9b818152a702222b0a0d8957e60c06df48c1a1e9ba1057dc8f07abd8a8b8070dc8c3c6f4423dc4741d0d3769c389082a6e0e459a46ce41091c6e0e04f4ece108b81c3d4078e81567a70d86e0eb8839181701398361e28c5ca725150dbf0077d970093c1fd82e4e1a1eefcc845615bc0f2a4530d0dd520e01ce407bf12f80ea62e2a1286e3f88838171521dd9d)
(k 7 11 0x1f41ec5c149bbe979c18477d0071106c78b8d21f63c3ec3f0c929178fd1390fc06be80711116f629d1868bc7c29925381e1b0205e9c3f0d47bf6f06e062640c29d18b8683d8b82e063e423385e9c641b8fb80e034fee3c073e83d1c43520380c21fbc1c44530d179d)))
(k 8 11 0x821eaf88b38423a0d20523cd2682366a983491aa54d047a220e088233e6f13e0a3794e32225f21c80da21a34e0660c0c44a40854e0c14fd41fe9caa5242a7c216f052717025370b6e869431a5d41c0213f5e99ddd069bebf8dc0ca91f26c3d0d0d2439a54cea3838a806e0df42c29c94369bba57854af0f455bc0687ac182b3a2cc255f9056760c00a19d8180f298980f8f0471e86fa0119a462b7e08f11a9158507053f)))))
(br 114
(br 198
(k 7 11 0x376840684414541519324c949016846e04c9177921200aec0037f02fa120a05fe364ec90a414adc415725a469b48ad78d22a80ebf65c0902f2084640d2403803a30392c0d08794f2b03a11453483a077d15c5)
(br 216
(br 166
(k 7 11 0xde11150bb027438f3b1bc87921211e3c17cc4c1c9686046cdd09bcd0714dba29a4868a64181e6c66f3f17150844d8260c53108de7e2a2e0789442160545c7507114100f3d80e8212de0053c43f64da8c098384d0892084bccde121f0640928d9b83608475fc1300a986e394b804324ec6c3d767e0d97e41d075fc47111b87981e40dd9d83a5d84e3abf203837071b416f0971)
(k 8 13 0x3183ec32f23e9b80d87dbce480dc2c3cfa923ed0c0802ac66fbe9b0302a6e8e3c9cc2a002921f45c540c1f4be40cacdd64fc1ba38371b1026e0e122bc1c5481a1158c93b578090fb819b800edc3f26e1303a207d031f604de844703e0454019b95ac88838ef964dc108158f357b19b8187d01f1b7a315374702a1228f840f2749810d070848c67e367624a871415ebde5cc190921e57c511e1e452bd78a81e4f404a16b8aef22604d25d60c1f9580d5749af00e93561c40457a8711327010011b3b15879788008b95e875c04dc41e563b750222e20c055de424038f4921e24ab822039f86f3fa31324e3f1917153729))
(br 171
(k 7 11 0x15881cb15e89024097fa191e1b95868561bb24798f96f03792865212a6fa23881b5e02b2a6e059f36300b0d9f83612e2af430301f7863c07020dd1d03a2220092f72b85c6cdc342046f2406c3dd48a6e52b632403c9e202d4be8d81b7612e2068491529afe7)
(br 189
(k 8 15 0x1e40a9e42604791585643bf502b022b59110ac341b9386e224786e561bbc9f890ca4370dc444a9bac814408dd2437017478ca9bac9f8158cc520554c52b1c440ac8a7157f4c5cf315ac8111014b72b0260980848568405015ffc7d0f715a482f92cead0455948c8fb8152fc83ee8c02848d80aab948c979856a102c7d0f715a4b19b9f88e6148af5fd7f088a9020a86063c8ac07b882f380156ff2f337a30c66e36060dcac2b0d06e8e7fa24786e060dc0e843715e045415c117d75372b591426e3143cb55715295b)
(k 8 14 0x56730a94853948a86e56b62d8120742493c206019f9420a82742062a8dcac44370dd2437a101ef225408066e2a529fa04959818f0a5e40a7155429372b0718115ac82a04cdc64a4bcc124a5e40d2b63034816b02b96068d20e122220444650c8101b9081c5543960d8f20e122215868791518a260981c54dca5bc559b86e222ac1e66e055d465640a1f9acaf559b81a3f2bdac0da48fcdc3cc0ca4837af0dd64fc0b3e6c61f9461a57b581b3f0fec2405290051b093fd00e1b09811126c34e79f8122232860640a3c14e281838d79b9598b420ce826e0a55f155e2a02a522b3700d498f816f1422bc5284dc2055d64572915195b39)))))
(br 102
(br 198
(k 8 13 0xfcc0881711c60c431bc94251b1d481254da1050539fc8dc780a4a1b60466c08d84a9a025244d2faf3b01d09050043d04d3c46c1b01c76a5dc26af89a3a4f81d270a92f175816f1b2f71bd03fbe12e36564a098740e84c7cac1d8fddb885b2f158561d978f80e9f088ec9725c7fd7a54d9b782d7b486f17012220a1dd1403170034908af8560369251900b422f07c0be981ca575df1d60c1fa397074691d87c7f5464a9a3a82f1f912d157cd20385e179385e9abfa178882d78a8368c8564e4d756688f815706f75812f40c47c0bb8adc40a82aaa06128551da4049d3815ec7ba83b979c0a18561d0383692121bca411368c9342b27157dc5)
(br 186
(br 171
(k 6 11 0x5e1907d0bc3892322a6e17d795e548122e9b2e374832faf0553457055a4649402f2ed60e05d7d765ee22042fafbd0941f97d7b480997d785f1375371b)
(br 189
(br 90
(k 4 6 0x1bbe95ee881156d06f461b128297dc549)
(br 45
(k 6 10 0x6cc5df3153c2eda389432e15628386e151f4af748716c048fb9769f1ea439faafe81b572dcb80f387111345b87a52f)
(br 36
(k 8 13 0x2522039e81b5187a8ea873ac6c0f50fe85e8cf47118a7a9a3a8d85ea3bc386e7a1bc8d18799f886ffb30fa9fa0541dbfc07edbfcde3cd6c15e7a0a9fa1b86c9b1e77edf21bfc543e9347da3155b1f4408dc364d596ff0fa6f1e77e0568c360aa68fa873f506e441b82e2b463ea3e85e743ed186dbe1fd0545cf4fc43ecc5374d63ebaa68c571085bafa6e8aa2a0b460bcdc110bcf54e0a363fe0141cbf6d1671e63f557cc8ea0dcfc481bf1037e40aa93e47fe7d64ae2b815077d5b63)
(br 63
(k 8 14 0xdf1c05e3d6b8f464d06e0454ceb1f8e1b26b7c829c70d8b29a1f61d71c2b87fa1f63a8faa62bc8b7ce3d194a9ab603d5350e3f504fb08c3adb7c852baa683ea7dad8461c7fc7dc0721e44dd04a7b815811f8af152b146bfa11051ff1462a1f60887e9a3a8d80a97158122346df28602afc3f238817535f8e2febfa08749af78f31fa9b8e2051f15efe6b0bcde64b33f80ad61f434fd2940736c387d0fb990817ff7f0adac3e86b206cbc1b495718e57373147da3155b63)
(k 8 13 0x15e03d4f44d438ff89a2cc387d8753d2bc7fc7dcfc416b7f78f464dbf0fc3d7706d46928610e924f0b8db322fc150d3f43a9781b754957036a9c3da81beb093c217cc8927f46ea1e98a9286b2c618f4607aa698a29b7db7d52518b9f88a3155b7f30a36fb154331c364d0fb89a52c387d871f75b1347fa30da1b7c8628a9f534359d5fcc7543a3014fa363fe1f7143ebaa68d627bad18fa07828d8ae05af639d)))))
(br 207
(br 90
(k 6 10 0x923be69fc87e7724e98ae4f0545c4c0b9d44c77cd2f3022388e2bee4f13751df347dc62844557a3a8ea3a6f7e508fa1d2b0eace1d7728c0aabbaa4ad8120ebb875574943)
(br 63
(k 8 15 0xaabcd6598541f9af370b30528d5d2438de94aae5e3e62859b4e2952e23b8225f467f21de1cea0b8452f47a607d3c2e260a9bec71a90fe8122e0e0aabcd64a9b8e20bdc56471bd1f6304412b49660a59b88f8fb8ff95e02b581b091105415af705c3ed1e1c47dc24b187c82bbf5e6f7e28f14d601c24446903f2b38157828eee23e863882b464386e15a30f92844515d31c41c0ab357c438e68fa71a33f91f477711315e6e238a8d2714fd31ff01210efd298e360fe95341fe39225e624a1d183feb3f87e36bfa186938bb8bcbce1dbe42bcdd5ca30dbe86e2f3bb8afc95e1a6bc3dc7d34d991c7771635b)
(k 7 13 0x178295d8c06f66fb8b0e3a8152f7053e85d347d1b1d4fe7d11d5c2f460711f4f750bebc3fb510f6a17d78bb09a7ba84c97d781df85d6b30f6a5183e9eeac6136bc7dc7fc35da8bda975bf07f440e7871051f771f8051f49439f)))
(br 216
(k 8 14 0x628781505b17458c751d43ec2f87a815dfa5af2650d34578789217afaba8d8c600b2ebfbe0ad482a2f460beaef6a2515c2b848371ff2fa51086285a486fb89b97b1d784a04a185e078487d8121b97d7a68e205124d65bbd1d4dc6c1b8437d02d991ce25780b664738b187c8ae1bb885780afe8718b3acb82ef97b520a8bd18798527311eda62a4de810baa49b8fa570b87dc53144abfafe205651e614f1ca56c09110fc171d08463a349371519)
(k 7 12 0xaf8ea5134a5871f70ee2f872654a9bce0143e5bea507b8e766a7431be8606e1faef660ab741507a75f902b9a070798a09a3efa66fbe4f1345c7fc951b97b5e3ee295e1ee3995e6f66c604c1b8a35f0b8ae984f76848f314c433f98e123a225607dceb5b218fd43e41ba7bef8df211d09f02388fb6bb803faffd78a1e2b87e16093143fa42ea2f82ea60ae1f2c64f75a34919)))))
(br 192
(k 6 9 0x551c62a380a8ca7e802763f1e1a40e71c52bd061a6bc00deb89d8f9781f3b1a55e2a01e8f7594eaae29597a07cbc830903e5e4a9a1665e76837105)
(k 8 14 0xdf00e2a7e00e117d25cbfdbc3e97980f15d323ec071f101c78f372f437150a41914979c783155d246c054dc57c549193f17ae25e8e1280dd79d9795e38c795e004edc4bef425151f00f15508481e7d4902a713e9381f49f4f1ed5dc15ce77cb20e77cb37e1ea01da7420de02b20ca948721c65fcc62abda61e7d6fe106e14e2878a3bb06675f4bcd24a506419011b74d0c1ea5286ee241be8ceae5e6ef1e294ec3a9de895c0f2b8a83b0f075a9390a5a9753b71bd2f8104faf692bc5413ac8e28e1f45557145914a0fdb7f8765ffbe2949c094d59e500e13d11c60ca31547372b))))
(br 90
(br 186
(br 111
(k 7 11 0xbc51b05715250dc2a0a5f7160c08417bf8a1faa0438b06154526dc50f7f03fdf690a86dbd0ac08148d89821d315372a42a4a1561f2fe0b1b58c05bed0827e7b68d88715d4bb1d442d5c517e746290b382a3717a3)
(k 8 12 0xe281314a129103c23e0571415379167136ea1b8b84ac5530174e7e628ea17e11f4911fcfc2c7f17990bd52242299ac1575a70906ebee1be980f5f024091eafa8163eeeb2e2f6d5c49d0a459870a402c621cdc577ab0a107cbe94212a8450bfb7d87c943be7589f5f17fa9159d32c371ae84fc215084a681101f99915291062a3e6e0568413022fba07dc42223157c469130786e0f908a848045e5c44ad21a494542ad48229f8a024fe43aa9852ffa613372b042ea40879322115f8b230a0ff8a3791291c4691b1f771d))
(k 6 8 0x18a0adfa3cbf0563c447901f6f2e6509438a25152929c49bd0a8e2f23e148095d46d240f9f46c75a42b9285c921d152b))
(br 171
(k 5 6 0xa12865c15254d002d490a4d78010077cbda90771)
(br 99
(k 5 9 0x5a11294203d194237020ad781540a29be1e03f14a0bf856221f2508522abda97dc5)
(br 189
(k 4 6 0x54b8a8414005c415cc125f7144daf15)
(br 198
(k 8 13 0x2a9a0ea64379aa30541c248d8360f97519c9b460a83efb8360d9feabc4d9acb65ea2853c45347fc6f85f5a913134361f2ea33d1813690a83a095e1fa680a4f28dfc728aaf49b910129a0a7fabfa338af212697a8fcdab609ae2af691f0150709116f931471016ccff41106d9e055e005dc5483d0a6cf8a1b355862bb8db381b0903696ee3a135a4028e29ee7e279022a61ba3a915ed205df075f9)
(k 8 11 0x37d94c88afdf0516a5ab7db195fbe1c58d5f522d58c0b412bf7cafa95fd7f0a47e6d5b0fc3fa369cd7a5782ef86d695ed4b589a0d9043e552221f9b436e295f7e6d626903222936ad8af38cd9567e409c5b43f2063c33afd8fe47e40f9b3051f0140384c08360707c8fb807152cc16a41d4f1109a3f1133c69124147cbee3fa2cc7c3f111461e61b1bb4682df60147c7f43e4bd03e5148e0f82d495e7104b9e11c54f9f39))))))))))
(br 153
(br 126
(br 166
(br 155
(k 7 10 0x1340c1370c37027163d11712f1b10e21c0d8c7b460861ed409b78266e36921ccbc1b8696655270d88821cd8ab4aea0d8f43d347406cfe5ec030f02f87268e87e81eac87e5fc43ba90e7a4203bb69a03e3ee1cbf9c970f60c230fd0e7a51525392d415215507)
(k 8 12 0x288d8d60e00dac3e3a17e3a9a07e5cbcdc26f0c6c0e12ce41a5503f5234cb838ec99520c23a3483cba68418dafc4c1d074fc65cdc6907b2e0ee2f20f63a7e241007e9ecb8034309cf494753436ca20e7ae204af63b260392443db894f413231d81d2284ecc08cdc0745c9af99f883a119d9dc0b04e2e4f45ec7b09227253de70bc08c2ea5c422d9882a24a06361e0380dc31d0070d1d2503e7e2d107a3f0607c1dec28ebc41f2df1f03370165ef447d4c071d9315))
(br 182
(br 107
(k 7 13 0x9e4987a9b7a03f4dd3e1e002d3ec640ebd3c4bbd04a9e002b6034b184971ba9bd450072515279df7a5fa1b87cd82892a6a4c550be4c17b085e1f35f7a03dec066ebe0bdec3a81daa36115e4aaf75e06de4c70f370360779971861f24f2569)
(k 8 12 0x1426ebe160880ab0cb80043e506c4953434a086e7ae2a2054f45eaf858bd611049426de9b83d017102f1632104436bd44388880f414bb4806690912f1af0035f1b36123823fe0ec2c5b16c04e58dc53c24ea70c3751bd1b2f07a531500282bd8d03d01002a63d5173710943c8dd48d56b0dcb855a46912a6e510a9e84befb48d878381e2953642a207a1ed23601e1b3e1440088544640f0d4fdc7022d197e80de9b85fbd0a201d046c841b2f69af49))
(br 154
(k 6 10 0x3a4a93550782fbd81b0387db485f7b17e03a090c3eda495340701da5c5e41b0391607036960f2f93bd)
(br 186
(k 8 13 0x1a41183b563203bd6412f300a692823452784d0397eb4d780769c50456927a891a11636c732112f0b3be0ee201d07c88c64549408a881c1ee20393c3fac8ad7807886d524110aad40358d5fc61521070398d3483d3c0f451dc5550d20b070d3863a309783a03a9f371a2ad5514d38a0a42c618666c154666c2c1ffcd88abe12f0da534740f1a4e4aa0e13c2280b087b8a3a5512fafbd0023fe02c8d7ac6046f20e5e8075647fcbf5e545a40d80b88f22498ad20db8a78980360ee202760e226e3c500a7807992c88de77cbd13c23793f1052f37e04c056c08ca5e74c3c91871134f1ff4537)
(k 8 11 0x701e2c072fd691c40ecb9e402e60fc5e41ed201e0990daa48c31903d349b52888e84bf1804841f15542a838697902fd4d1d55c50554d1d0176a0e0389f9e5f5e33c12e2d355474550793bd05400b883a9b079264d451507471c303d7f0f2adc564490ea2e2aa8036390771013b1c5e40f4371c1f9fc89f202b606c1c8c248084636262d892074f43605a4ad80a2879b8070a2020fab410160088aaa9a3a1446ea14d07037139ea6d5cd811404aa9a3aab5fbd29)))))
(br 120
(br 106
(k 7 11 0xdf0e4231a0f8125412a3f14e40f9132d77c2045657440ac5813810ad3c2827ebda9f244187e897142f5d44af61e0a61a962515e70525c1fcbd8783dac87e88129a5c469d11d01f164f9069020236960783602762757c3a90825afde8680a02e897ae20e3a2f51b3603ce057c0a0eebda46ea4008e8695b0d2b74a016a745060ea7151f)
(k 7 12 0x3e04b8a0f0b03e9bba02d0c0fd418943eea0e076a4aa07e838a914dec1d8c07d34762c1b09a81dda9a73141091725061e628361f7e4ba046ebe81fb8b0608e4c291b0828046421bba07051341f154838f94e670e822043c23b9a0f961ba03ef60a0ea76e01107a701c743cc028f9f54ea584544e9146ebd9b00f1e039ba0881f9d5454141280785150581a1))
(br 114
(br 186
(k 8 13 0xf612aec54434816a6c35163020dd42d27141e43cc544928855d4dc318281edab889210c35455c4c710a2ea31da822860a248430d5157390bf0463d0c63b5517d81a306e8149289562acbcc7fc815b2acbd6144f932d56571ff2056c9b5597a9483a9b859f82514f96ea29e050d44446401e6d2400200978cdc0a8914be406a48112f70bde6d45d4016c60a7ea107dc70b10a4da80c272df60ae22881c3f03e38c751112f70a222204444a0b36863607eb506838a8d206aba4829714d89b611649b2963ab052b157054dcfc219fd8e216570d51af)
(br 166
(k 7 11 0x447fcbcc2888b7811dd03426a286204541527c502ae489546058ae26281da185813b787286a223023604b66420a83909a881a2888ee85604128681f168c62b084b858681d45c4c503e3c25c0e481e289c9286e25f6cd60358cdc2c4203d84435111831bbf)
(k 8 13 0x12456bd8aae15f97367155002153b02480d7dfbc8f215efc4c8a1e6e3880883eda5e4022d22b0aab5f921f40d57009d1abd09e43f447869d8fa3887e806ef8111b39713bbf00f5a338ab87d38f1c881dfc68f275739290e2393edf8a1393ec7815fa4e6bc43a31c48637c622b6043791901343a1a35715696fa1c83909c355d2dc615440584caa1e006441afa0325ea19632a24f0a1386fa3850d574981)))
(br 102
(br 186
(br 84
(k 7 12 0xfc8c8a8a21e4aaf1ddc4710c329150f1dbe84daf03aeee37a2489236b89c8610f388f85952bb87c3fbbb895cfa5e6249c4495706ca20eab9c824b6879c47c117d6fb811b42241acc30944e424cf8ae7fa1113044ce6d1f81a30499fc72cdb46c0fbb91e1110838618dbbb6b88e23f0e23e83614d05)
(br 140
(k 6 9 0x5f3eb203f25ec681570076115070b1908e852b19083a8857630bfdf63214914a964d0bf2cabb1863c3a5712fbd)
(br 98
(k 6 9 0x1b47c64c33682c05b18c8db470201955693ebb8d263bea497a0b8a2f5dca22f54c1c5131c2163771d71)
(br 77
(k 8 13 0x71050f03c24afb8fbaa49e029c8590555145ba2ba4bec082cbe8451961aae28bd7d372a45082aa8e6045462a784f398110eb2204378e089661cbccfc4810ddf97a27e2f3c7861a52f57c04cbec0fed18a829b89e6089fb61453c4ef5c427878c62cbb8c65ee24390e7e2438fb97ac60b023e028494f2a89251050f04f559e709a1f23ee03a1f3ae03c0a1f2b23faa9150d705078fb83ee9738832ae721bd43fe3ee631f8125)
(k 7 10 0x13701dcf8d8790e3f110e363ee63058103aee5290e220758ef4bdc407d64810f8fb9ba3887a79784f630fb8a50cb1ac99cae924a0c26f46408ae4a320ff74611d4d18c11c5103a240c1d187e23b94692c62a8979c6443cf8bf1e20477dcfe43f217e5c3f251f4d0f30446e1ce229fabd04a92ae323083f1fd30cc844e7bd4d3f515)))))
(k 8 12 0x70b7de8e257f0877718f03c4a09587115eb4d783b11134eaaf0bfc9ef5c4bc7c289e81d1507cbc0f8a92a681dd34523f7a04ac61f20ebd8db750c2b23e83129e87b88d221c849a3a20c3f41c07e8ebb82a1a56494bc25278ff27a6949c5050863e9798ec15478ecfef405e9ad24a05e76d35e0bd3c004ecbef5c47c2f05f16005bf1e0f5179eab810e447b1eee29e9408c8a9dbcbdc409cdf6871efb02071df97812050c629e89781a78306dbaa4892d38a4a07b03461ce5e4a184fddb67fa114d150585))
(br 186
(br 84
(br 170
(k 8 12 0x523aee5086d44921481424a3c3c0446e0c15beca750afa87c922508ff836a14100252050ba9124ae7123c153c6d0360e148e86107517118a972507a1326a88a8221d8fe984134f8f184b30f94a89a1b3f90c37f2f060a721b6a423d243e4494f125843c54838019f1d00e22a2e221c1c516ed18da30888d952b34d051f23c3add005b51d246addc08ee91e0e1e936ad4419497d)
(k 8 12 0x75847e1d775470c050b0f2d205a10a22a078933e36ab89e2887f49ed2721b53d15e403d3ecc009fe98d444f00f3e7e4da8a686913c3f6c07a78080f0f907e6a454647c940f9fd1e0b0703e3a0a06c1cbd07c1475dc088148434b0886ac1131a3c612106c2c1d45c40b54929150f0297d228a93ef438ef829490ffbe2a8af210e9fb6111b61f06248bfc54b32cce5ce4a0b8a0fd642b93454a403934a6f43f1faf))
(br 111
(k 8 14 0xaf17a6fc23e31e05b46d17a918536aa8bd811be7f93e40fc8857256d6f5144af0f1b455ab592bc1dabbd338af9136ab8ff956368543f021f9b8bd3f2ac7ebcfc47dc70b7d363e6d102db1a1495e3f7a3682c6d51571b49f61babef40b04a3f5640b6cf81bc88fc2ca2aeb2c65e8af220955e812f52bd03230a1f604373f07d55c51b8ab7d81912901f02005c3364a3e157143a8dad605b56c0ade891bd291543f5e468ae2915db5e41b53ed6c4f8d1f25e7)
(k 8 12 0x50adc085781128be45415c9454cb27e8a4a18b2bc0ba8c617b8aea7964db52440fb902b722521f670fc1b70cc33f0d282c3611505fc315023365f75a14d0392292841253f515578a727afa822217f29e8dd54774548884fe18f8858469108bd41287e9363ab890c88589297c9d4454457996b3222926c9b9f0bdaf9b134612171e11f771d0eb3a17f7461ee87a0fb48e8ab0820eea682cfc1fe6bbc0b2d4f5d422e6805ac4dc8a7c2ccf9798691fe11d77ab)))
(k 6 11 0x7b2cfdc0e2c3367d2443e5967ee8fbd12471a71ddeda2f21b54436a88d2924a61d79c40f38c78ddaf06d69510dad2924a71791f))))))
(br 159
(br 120
(br 126
(br 109
(k 7 13 0xd80376f451cc50f902436bee3ee0a8b80ae8a3d4803375e80fd8d03f655a20845c0c144c629f881e15170fc6a554150bda23ee0961e363a8e87c82212e367e63d211706c8e015d486a47c10828ac09aae2810caa1c7a1f898d8360d90e12bea0d8fbba952c91d0fdf)
(k 8 11 0x130243d0407c580f1dafa8bb094f75971172e07fe103991df2e363231c5e223ddc592e00f16958eea1a0756f2f694243403c248b4b971b2f09f16097871625b54655421a58246c5dc594aea1a9a3a1761539470420600ea5541ed3dd763a9e262ec3d2f32fd13cac4706fac34077bcbe32bf20574c1e90a8435b7b86cbbf81b135d97e45d8e806260eaecef1539952ecbf62d2c550aabe7a6487caa3a00645af8bdea855efc705f5091b41130f17))
(br 171
(k 8 13 0x159f0fb470540c07da38533fb01f1d6a2505f7b5e0b84ad3a7150308e5648ad4173da5c555e065fe1a14e03c8f2e48324e6fd415054447e477e0b8bc15110fa122f0d0fb470942a1782a0f220555e562f0a7750f503ee6424255788e2afee11caccd03848bc3cc347d3f03e304c97e705fcf9212de813952f40ebc141fd7c45c0e0380f3f33ad7e8bdc0133f3170321bd0901e2293c0d340e7e6684baf868b8bb07bab346c2a5ffdfd41b0f5072f1f)
(br 90
(k 6 8 0x424f091f81a3f4704f39031f8f8171523d0814c8439c54e4251c340d2685c21af89082601a7859b70f4fd03a4a26c0c71d14f391f2b)
(k 8 13 0x25950450a9fe8a388e0a15b8c1f95879423f08a7f15a8a88a380980f2fce4a0387e828d11a22a228e25812cb87e84b2ab3132bf7c0393f4464a4b8af382b7df815970753c0e8a83a9e0a94f2f1dd3750177f70ea781d4f751318a9ea92a57a12e2828388fa79581ee69a38ae6847a94b8152304c2b3ea7325070128a97859ed96d3cac7c0ce2b962f1102ba27e0b61256689786a3815230bc038a8885edf2159181f0a97815235e8486f380e3525e89848e87fba151fd1056f01c2a828228e3f155081f05037b64a172b07475034773427d48c92b4b1b2f9f39))))
(br 126
(br 145
(k 7 11 0x2e0063b372b05d95445f01e90956ee2c5c4a8c6260609ec627136551ab01e77dd4972ebe1704c8209cb83bbb2ed040d22976732e3c89ba8d813050252f15b04e345b111f06de4caa25e099fc763c87a813790fd00489a0d4876215e472bee0ede43d65c6c395481fa3d0f8e65c5512821655485de44d4417e06261fa253c85ae781fa26424755c507)
(br 140
(br 109
(k 7 12 0x12e1d57ec3c25de4e4793fbd30140d8f81b416fbdf06c5c03dfdc1fac2ea5285cf4530da5c79c5036261e0f8411b29e7cd481ec2354a6a21b173f3210c603790e67207e898280f5b0fb807a08db18f9781e4bbc80c0a3be1fb2e0a4b82fd130f1f37)
(k 8 12 0x298d84a880601bc8c6026c63206aa2e22d842fc586804a7ddb3c178b0768b130115f11f0f411b072f2729e413bd030c22e73050c7220d0b65e32a1044d4c67cbaf8fa89783f0d0d8078c8186319078aa9d21a2e00f10d3f54f50091f0f4139978aa2a8a8b1037aa7b769600de41658c0d54030a2bf762750821bbb3d1f0f012a5a8e381b8b33dd424208df58c7635513214913c156286d5406ce5e418534a9394f75d301b1f0363f769e790c786c76aaa89e0d0d8194d08aaba8989a0174f974d61024342555511767208b7a0602f97bb052d5e6cd84bb0e48a4fd51b2f4319f882868c33f1554b1d))
(br 155
(k 7 11 0x5519e92088aa09191d055d5cf4b8da383a05f3977926d1c74e4074551c0ecbbc84d1d0039b1e53474e53dd74c1663a7ee065502cc74eb493f7034f08a3a495575131e43d97dc241db74711c0c2603a908cda86d242781847031ff11f1c75543c03f65de40323878f25a86d1ce4238789a47cf550940fd551307)
(k 8 12 0x781e7a22f0c02ba9e41f663630a88a2a1ab009c3430f3a65e9e5441f05610638b3a82868e82e3f33a8f41e86c3d41fa5e02d0838024aa1efe3a2c474588e84873b1215101c61aa90c7a03868ea69aa1783a120997d47ed5490f01e092303cbd4408ce65c1e10e42ca260e364a0e8061f037a203ec6c7c10544361206f20033b12a08387b4f128e958980722a387cb301d1c0d81c7cfc4609c84c83a7eef85fa091303790f21aa7236bee3c87a8395cb9ca036410fb95007aa6a883f2ef83d095b81d1c59844b2f62c96659631662208acb787d81d0d124be4b8ec380e821b3f11f0f37))))
(br 114
(br 140
(k 7 11 0x1f62204c450fb00e4ab7e7115904e15e4069453c76039095991344318878fa285df10c8a1b899d2288481ce564fde416426441aaa0638efc07850790bca22822d322f180fd3f59790229d8e78f9ccb8555c9)
(k 8 12 0x728cb876591677e8505131ca8507d89b281ca8cb94c25e38e9583c0c11579030547e8eb20e4391f127ca38ac258e85426f30a0a84b09288e95425d65e44d94640fa561e1f61e4320756164ac05bf03a72064a6e184309fe8dc442f7b507008a38a8cd0930829926683c24ac740361467a3b4d85d41e924e0ddbc1d0f0241e07490124a0a278075bc26fc09610f2b1b00e81ac9943c044740c540264a3e87848e9581569806252a89ba809650f4919c5085550940c42e482a89926484859a5e482dd80798492e284b050430a28ca994288982713850a22697e705252b71))
(br 102
(br 198
(k 8 12 0xc89c59d47c038f9daf475258280a048bd942f2b05287985f3e3e2a10c7cad3407fc540c0751c849a56324a0ad3c1307d848554d0068e322a125d49a00adeea1bcaf349c2b1925c50aa2387d8482682de85eca04c14ca564a158bc2f3fa87d85f661784b3bbb03a9e01eececad341d1904f8ea7894ac12ad8777a5e4e3ee2042aa0603e494099babb4b2f3b1f0574b6f02f2f31ff10842074304bb3136e81321076fe900fd2f31ff10809a5d9a1896258e84bd5496f2713e179798ff817979cc844fc407434d05af)
(br 186
(br 171
(k 6 9 0xa727d0c7c334bfc9a2a4a3703f76e20b7c2424d08405d8cff84573f704c15245296c7c5bbd2faf)
(k 8 13 0x561c1525c7d34bd1789a3f10fb82d7815c53886c154d12c1b00a9b2fbe55af6f10943f0f30944daf1f72bc3f0f303c555912825510fd53979815095fc3c2575025447dc7fc57879644a0787ec61e62be3ccb2251f70942549a75b11c8a133ea195e0a8971fca88e2263e9e022eaa24a57817ea78f954943d3f46417d782f1fe6b1817d7e6811877505e179fe6b182faf1f71ff16aee3a97f380777432bc4f6f921f9c38aa95e9e4a8af4f1ff5b17b5fcf9a0bd1d5db88f8541459a5e9e26aad78fbb08154f04a3aea03a5e9e0753dd44c711c4748a628eae29e25cd04a9a12d78562addb88387987728b68a215e97861715dd134cd0904b7f252b3b84f721511d1939))
(k 8 13 0xeebc52d79f41e3be5395941d85e4ee21d8d8651c190073f16fb0fca94ec192504b95a79c83f4903625cb9fc84b7b12d8ce4bceebc00f76765e0a2b1133901cecadc47c078f8ac0a0114fd1f251904a3e0e29e0a928f91cbc0ea5e09a5dfec618e86ec47c94ac1dd3e611f12a684715024971404e283a10eec430263f4514fb10fd6632b1d7fb00915c7e8ee9f63b623ee20a721ca6307d978f8564a00f763ee20973f9026eabb392f1faf3be7)))
(br 90
(br 186
(k 8 13 0x6281fafa68c5b502aea5f4d7715eb61c7847cca0547dc375b3f17ab0cd0904c2a3e30c5415611f4261222099fa68150fd083e6eaf0456f72fd8a92a8ee83e098ca1f8a14614108d8fd78650f0ca42a24a920127204cbd5873388fea64846184aac79bf1556c5797a3fe3ee012f2d6860951cc5555b2f58537c16f1d3f42d848be45673362c857373e13c4c4f4b134710b7de5e2c721510a29e3718ea2e203d3c953f7847c25026f2121b894ac0b90a888823de93cab04c25e5c4144453f44b08b2c120aa89c92b28e80f28bc8a2e224e28490f6696a37684ae4f1551256d)
(k 7 10 0x250899462b2c440f279c41550929875e3e7ee3e844cb7e1284a4e07494442ca797a9613c6ebce21246c49a71ba27424a3e066a58e8481f1d51716579009ea8f9285c25490e2f2214391f21251d2b))
(k 7 13 0x3c7f40f4f03a72ca02851308e8614b37c7ec0f59ddc32a47961a103f2851d8fa781f2fb8fe8a20f4f254d01fbe4507fa3635a68ca0561bf01dd375137340e0774c261e60574d84e412a6c2e295643b4c1b3a994c2420a9113fd319ca383808bc814c37e3ba7c0561390443637a844367fa3c815361475c407692308381f611d05210a235b08281c22af49f5905dd4daf))))))
(br 120
(br 114
(k 8 12 0x5212e60fa062ff0d01615bac18bb831c82e2612526e2d40785a14532203c1cdfbea38884e4829be838cd0240883a9afa8999a8a2e2a006cc1bca81bbabe8fc81f97db3831282607f07bafa0fc8080d9f8ea12fa1f1e008b381c901d9205f744a888346e0df6140b8484b097d0077d8f0a10b7d83106fa372e05c4c04c1c26040489b2417837ddd0098483c78a113830100461ba87522be8dc181311586cf243efc05826439201d846f0904c4b1d4265c6c508885c1bbafa0fe705)
(br 123
(k 7 10 0x4b3f334840e6041444050886802a5ea8139a9a668be2206d842c5eb88260987a802068505096719a2a0566d1433726edc4648d829789625b346ccd151700487994d420a50beee8fa1d42f1f713ee4dd8efb10b8090d7d1507)
(br 186
(k 8 13 0x142411488d81e0793dc142c03c357c1522814150f9d0146cbc03c968a424d9f444a52f8443441ea8c209cd02a8a05285f5d40fe187a6ee87313c732fb3f302faa09f9f789861970d858c2639be42c15457f831855e2d25dfc015dafca585f945058990991454fd42d4c852b616deb18780a97a9d23ea3f501553115eafa89877cf88aa282f345c03424fcc3f20aaf43c008e4dc01bd7102212238abe87e6e8687e614faa18d6dd03c1f98ba7e9fa9529ee22078029eece02f2e3f525c7c5a1ee71bd0507)
(br 195
(k 8 14 0x2e6185f74ea00878bbaf338802c845f26cc5d8bb75540b01cd2ecbb1f997d82c0f0245c4c0f750700d290547d347502b9a5d87ce8c90f028d9785a058083f33f1278864d997b8fccbec13058780561084bf67e61305c1eab345c211845e3f2f90fd0c0d87ba81715041130f1b2d076307c2fea9339a2e0a838c30d374058bc1801170fd500f4ddd750a7ba004dc55c917d4545f3464b882a2e0eb66680da99d00a07ce84ee85f2fb0785f515cd1700d091fd17ae205a90fcc5c1f9cc923cc340251cdd93c600e5e2a3e0572c150343c24a43ecfd42f8c90f1b2f00fe48d878c9bb710791)
(k 7 12 0xbe3243c6cbc0dc6c3c02726edc41c059fc8164b8557c41c40be80bcbeea2a5803ba859143c2f978414ddd1b79a2e0a1db1747071303404e6cbf40f95a29861e9a2f85e86af81a1f3a3243c6cbc2906487af0978f81f2f0d054164b002be1e32485fcb45c239683f7a3e85c541f154b7241d8c2f80f9b1b2f0c902ddfd59b1b0f205f4295e82fbbc97107915b)))))
(br 114
(br 140
(k 7 11 0x29d4445140d5716a3ca89c8474f11c47032aafa898a7145570c54a8b0a28b8a81517059d438dd8573405cbdc55440ac1966cf0f0a425ca6fe040315514501b0216a380066cb41a2e570300c0b8d83edbc01228a3360d836a25d8123616ae0c6367e0d17bf2913370bb0b451c6f3660a43c20544451404c5de6cc258b9c8d828cda29c4513bc545e9c04c2c8bce8555c9)
(br 145
(k 8 12 0x2392a108c6160600687024088695bfb38f00f0b1b1661eeb060a0030f0b03dd801b7e5e041ea2e60b8fa3600e725a0160635c0ce4b5440402605d46186dd5f4168da287803bac1aac0d0281e00e52eb07be3909bb37166c2074084700ba683b307dbe8cf510e426046c0b839543947a83dc057d026046e5c0529c0f520581c298f5052361ee059701605ef80e721303766f8451bcf07e050b0051b0bdf03f0b1b45b30fc9)
(br 160
(br 95
(k 7 11 0x1d246382c0e82a20294413b70166c5204c3c04d4595f409df82bac185fbe80e5f517130a413bf0f1d40838f7eeafa1956c170fc97cc0f70fbf13830bea3c8f2a2ae7d13052261e1f6120277e0a4a05d6c0066c2c0e1080b019b1763004009480e9b9ff05c3dc0b94888ca1f65b136f2d)
(br 75
(k 8 12 0x5356cb37e7cc026d6020f0b6302a2e0441d45bc05b368eca03c47fca42b01e8e5a509483ca38a44d95bc3ec1560fa32a0e41c9eadf9f302d3f5105b3616c6060227f614444bc6ac1914413a8c7e88e38ca04e0c0704c7829080f131380eea00c149403b28a8054a2fa06ca4c9940e53563ee05816ea2505c544da881e25356c61d41c00783ef5f513285145c558fc4e52005ba7e13888281e2298641e3c23caacea22caa2df7e00306154700c1fa3e88880087a388a065a41996220a2ae720244c211d5fde0df40c1689a3b280bbb3a8e4a145295b)
(k 6 8 0x18798132d1c06220122e2602ca206faca0068b3602544ab0b5702a8a34c177e262e520caa336228a2ef13172d)))
(k 8 13 0x15c54556529c14a288b4e2a0931e23c54122e2623b8435d581821a888c7beb2c09769b03ca8a989b2808f29bf1353650511e2603ef0a0450c92610163f64709bf8300709c250efe3df4058162888c7a184b07c78eb0612259c808a095d0c2bc79d4930626efc03ec1686a2ae4a5b8a44a2b97f36470fb10c1f65b05efe3c244d94bf0610f0b49027434d8586f29171bc5b2ff1666543bf115102c722fc3d36171302227437d09c9811b))))
(br 126
(k 8 14 0xbe0b14401b1cba68015b1497aca144e426d122819b810d45e40c08818f8dc2abce4b880a6696c065e8141b4103ceb3a5b01cba680450744b68e0503909a08b97a0a05c55140cdc00ad85400de8f85e9f8bd82822ad9b88a1156e94170f729546f40ebc0300cdc79c9712f0543600d4451153940b5b16d143c05c0ef463a380d6c4cdc0117a265e87cbd130f8b0526e14dead81e07b98020fbd0abd80856c5c5407d483f6317bd03af4901700541458dbd8a1050b81cba682e17ec1b0b5b0f02f2e153903f40a0d8785335a0916cd1b1713370f20fc90171b010b61e728d61b5b01df377107)
(br 102
(br 186
(k 8 14 0x17d6eec0460df775d405b75df5f4501d2ee91708407e114e0e7ee117d1503e2b8af082e0be38634957291444421d2b841167d4a867ea6185d8db47d418240bee8a2922a6e36914ae4a3217d9410e3c051fbd15c15d0e3c4cfacb020bdd4126e362f47c17cbf0c540b8a9b83ebac197a5e828f82e2b2e2a48abe178292a68288fde812751b8137a5e2edcc6e4d02ca9530bb183b885ef090805f84540ac29a04cdc05d2f840784d2c144329bd4916c0ae69442d8aa284cdc14cbf2b60bdfd2816f6e3cdc58ce74dbd2faf)
(k 8 13 0x15e710fa3657e8c887d1b0ddbd01c55347d402a695e05c5534fc40fb07aa1fba8c9ba9a867ea0f80a190146e04e20bef6be2dec4d0389a5e579329a5e640864094d5789a07134bdfcc1926abcbcefc178244a367157b789a57a481d0e9c5eb8abc5e97b22e3a206c942fdeb883f5ef617a935e71a7e70ae0b89ad44a05c4a3e17c0a68735e2a04d1f12aaf9285f5e004bdc4172bdbfc1dc05c63ca4578fa8b538c86d7d29d7c2e371e2685c1e0372ea91f712f81bd036be9ffc78943ff0af1e26251b6503edc601f8f94ca25c5f62a8f20df4970a9c8010f37cc704b2af85eae0543d45c4e0471470e27205f740f494529375b))
(br 186
(k 8 14 0x32848b39b6f407339b5960408be8a23ec187c1401c2d875220c15860405254d00b28b9830a6d4ded581b8347952e6017be05d48dde83b8863858842a935e0ca919b811b80aab916045adeb88571525054e2048a62b022eda14c5c17d865e842f8bf4e1c6ed4c2c5b0977a15a7173f08b3f31700809949bdd8cd17151d43c2404ba99a5fb21b58262a5157e4a154afd89a861943c2d7ddeac0fde82ba88a928052a352171307de817a7073a6c22a0298f0f133eb2c081445427225209b29ba481e7d57823d15b6f445538a80f130438f117d6581114940995d7e558fb888538aa29481317065a7bdf888131504d8e11095b7d6537dd19)
(k 5 8 0x14e1f001bd1faf03c89d08571329bd051571f2a8934e2a4a71))))))))))))
(br 143
(br 156
(br 145
(br 109
(br 182
(k 8 15 0x348249712d3886439eb981cc7aaf9b54390f010761db0cf84473370240925097915b14f5cec2c02e964421cee7c3c421cee7c44ac1eb9b6af881dbf81de490e44398e7160b951b8d2239d95cfa98473b00b08788da2243b0b6b53b515c078cf86f87dcec6e44ac078b085b34f24ee442c1b1ccf5b4bd8c334edac4f9030a831b51fe0dcbf754166a0202cf407c9e9a86f06e63582ced4c2477dac16045bcdc26ac1b9c86e6a250da06a26026e0ad218404121e07a6a399f0f43d0106e6a7e2024dce5bdcc49f0992c647808c9df0afaec98f3f13b3f)
(br 166
(k 7 12 0xc3c5f97d83098dfc7808f6bf4497e870de5f670a4a00aac2fdb4bf0b08cdc063c0b25350873397830c3cf85bdaa8cb951ec9f118fe866e61610d9216dbce3682c0b03b9508cd47c4012fb37ab0ec3462c7a2395018786e4a8de1c371b018f046127b02e5f24e40308fe137cb2744409dc2b783b2fb1651b1e23e5f243d4630dad4353f23df)
(k 8 12 0x2b3faa4c0ef7e057c40f8817921e2077be176ac6107bf037e0dd06060dce4026fd4ef7e06ac0732a161e41aac0c0243c370139815904a1615af88df8167204cf7e19c1703570a12641bde58f2d639858026fbc9b81812859aa4c1d90626666e8e00dcf878126f0664b0aca14acfc2ac04dc238583503239f9883eaa93087e121e2387623879b9020fbb50126e1226e12b3060781303561268e1f927205faa43eb8f4c2f664958159782d7c557220cd9e4d5444078ee0c8f4300fb350f1d9983be725076f39211e26730106eb2f22523d066107a726a1e061d87606e3c8f030139816d)))
(br 103
(br 165
(k 8 13 0x5adc960fc5a968f16494ac0cb68187e2ccbcc6f872f0501d99cc88cfc252d47016870fd8069f2f6468b61113c28148d2d4b0f68d2d2b5504b11005b40054d3dd1c00c782daaac00a982208c45043ac3724a8966a858283b950648b93014700147694581135232b2d390cc23cfcc3c12aca3c2d3ff51afd48f61d4b02d7b5f25aa446bd86f8d7301404fe54d7411dedac3a198091e1e85b3e23fe418b5644a1ee0bc74050fab5d4845a0a7890e34e353c41135d4bd802a08fd83ea8707d46cfe441f187b472d0b4153c4042b3d81ba788fa80916896b0f75300b6a17fdacb51d23c0605a90b20b017f1b91ed160106447112b2d6113)
(br 172
(br 181
(k 7 11 0x3267c3264832b61d832b64e66984839309c6446141579a3d308fdb4e7c17e487a8285e2e9862f9f75f919ac31fb2e74c5ebf6215863f62f250d6f63b4688b7b1dad855c691dec042cb41a49c6423b4cf8271911f2338eb65a81d04938c87b019f8d2d45f926689419531845a190b111f)
(k 8 14 0x9c322220c2ec1ac82c451c5d07a8281911276c90583e25b0271c649c7c3387a828c90f11cc761602f1c2ff2c83f65e31a0ef1d1c64b77c113585ab508e582227238c8a95d12f9a763087f43cbdc6a88822271907ec0cb19868c419de69521e5ee2c8c203dd857d477d50f044326703c76179b5e69f2066b206850bcd61867c2c1430858fc38325485833136685a1e0a03c2c323e0323e04e8cb58d1c0430878ba2387ec044c05168a63f6010763e2d631dec74e2dec5c8335919110c311078cf866323e2249c3200127993d801d513330f12d2b))
(br 179
(k 8 14 0x1cc0323879625f0f62c378300b0f701f8afdbda7c8761ef5e3aa0581ee7abe963d830bdafed88617b0b0c2f67a1e3e0b47fd8bd307a6e738305a8e1f0b53d6d0fc081f4f15c87feffa5c9fc85b2e0a96308c3aa05c581f41ea80f11f8b1f703ec61848c7baa40837230524c7e2cfc40123fb5762025bc4bdf343ce40311af60a0392b0f8f11f7e0a360fadc07c3dec158d740074623c5e088f066e03ec3aa33844230b5fc53dc11e123dbc63b58b009993300cf6c3460a17d58421f8564171658816c220ac4c2de61b22cbfe30bd8c25f945b5506fff3dc2516c6a3e12972391fe117e40df547d7ec4ade07f1593747831f700c20d64dc394b1f3f10f13)
(k 7 11 0x2f1ba5837970dd2de40f83d8b090f70237202c0b2f34f943a083e3af61e20c2405b5005df18c7ed42da597e49d80f70f12e9617ed2de4bad241993ce3258c7c8f0174d74ec04814d2ba07b87ac80902ae83a1e2e8112309c230b8b5b255a4ece46c1a624336a330481f4b3c9cc8f03e6a19592d87807ac8f92d8827eb6b98220cb68786a89059907cf2076e411090f6103))))
(br 106
(br 81
(k 8 13 0x5a5955408ab2e8301f7b07d2c098f95aa81c8fa580f819721f7ba313050db062fd14b9049ca5c080802505e5d41edc87453874257e52cc90f9541f05cd6907d2e3f9126b607d6cd36a608485f1f0391f5b97c94b419d81f17a902048f809c8c95c9d45c80bf9c9e81f590451fb1b831043a0e826447f3d390f90b40f532cb4f4c90027302758fc88816d02cb45a858fb1ad8823d0f4ea160ea163e3a02f243e830169f25a0580fb18597b84fb185a7c8b20fe85c3d98160372f606db443c883db788ae723ec616061e18d045bba85a023b1b006e4b51d31)
(br 123
(k 8 11 0x324b21f5507e04a3146027a6480137abcd0506f460a3419f206444432cf67c1ea0b7e1e60f99a090510240e888833aecf82df8009b99c14e5bc2044f9a1ea408045609d2c7f0fd48589613220c42c3cc0c5fc2c4085c88750db39e8678119c96ab9b3e097346482e58ac0537e059dbe141582ccc3f85a58c44a87dd462baaea5c0bd70455615e49fc8efab32ccc24c7caf274c04a3d75c126563f93aa974bcd3b)
(br 95
(k 8 14 0x5f50584b87d41167db5de0c5a1e14c3cc0b2dd50ee13a987f413cb8fa80b168c04c1ee3f91f54509c74271061ee3ea53c5753d011378b78b4113b05a023b310acdb07aa0ed8c05b32c66f5f5df0b4de4e08878ba998722e9383e45d20481af12707c8010f30fa92c20c18b5dcef059d87afa85a008035e24e0f90721f50f70b5dc1f649d8783b3f30ec663f604e021eede70618ceb6f2716a5ea81380b15dc13462e8ec0b3380f7703c3dc76bebbe0accf3e2d19dbc9dd6440f8fb8764f900816a28fa8752c6f9602b383f6f02e93b798c7e7c27912bcd)
(k 8 12 0x2f8c28b9932d0440b6e4f59b9696489581fe8cf6e59c1e9681d2743c88582219dc8743783b11413302c8200c3c404e772044f47754c41d84b39cf85b913b0b1f028960d54f97b399e80ed3e5ef253e82165a668cc4f87859062d0bc4cc9107fb59f3903fa3e052ce34b42cf416af93ec548f87d4bc40b2f8b5270789ecfdc808be1d02d5f8d3305a820ff3e727a1662c6379642e4c43ed92036d06f3367cf4e4760a003660a3b02c0b1373988ce4885aac283da54f72c002c6ab1a1e81f10133050b2d99))))
(br 112
(br 123
(k 5 6 0x9f05138ce37330873b0b3f0dc1b82b383b910b09)
(k 8 12 0x4ab245d1a82998741fc64241bc18226d350dc64cc6b18a0a73531640a12162447c190900b1a07ac8e6a6059390fdf028485d88183706a370f306eb232660607c4d4118357f430b390967f151858982891358327a146327aa6028480f1f07b0e0a5a1762015dc0c9e80ad628dacb41304d04373d533306b87050058bd30987696a616c60233867a619c32662d2701dd7192599d1448c5923620cea8191f17a8324e1dc8b1922990901ec693d887b320f109c8d639118f626314c024bc4bfe663464b42d54358587f331ac2c0c0ce7a0a1b8640ccc5505488aac281809c6a033e7a0083f01351d918285a9843a09526b8d0b2d31))
(br 104
(br 166
(k 6 9 0x30dccf81980866ff1e199bb690a5c854dc9ea9972c33e31e64099b2d4373e65824b56127230b2e40062d8404a7b8276f331b8f77)
(k 8 12 0xc87623d867c53cfc28699f002770aee4e09e4c5c8ce4d4c09e7c3d93b9611a26e04e9e4c33190911012ae37c239f0b0056a9f770b3cb7785270013b37e172c0e49ee5840cf2d6a020049e14418bfe7d65de443d07b3eaa12954cca70c84853954a7459fb9610a7a2852e67c3391cb110e46204fd8f5d9f001913927c4e0b5d5313e2f31fb17405dc6c00645beb6c2db020cddc251734e239f0b0c48e79851061e0ec2d550b22031130dcbfda26a1f60de3644470cd64642c9281a91c4cc41ea7caadccf888310fb6f8b9612e466de0ccf4271b0f51664e8543356d2b))
(br 105
(br 94
(k 7 11 0x15974411314c53130eb14c2f2dec09504b4ad575415c680a020ad648f9e1a8188e010240d145c808741204d2812822602464004b43396f60d441a5659695aacc8229dea812be0ee2c0772ceca7aadf64582c22e59d825046c09dfa4c15979a4cd43daf8927a6313b0ac37cb6fa7)
(k 8 12 0x1bc3e4e37c88d6041cf00cc8788eaa565a35da803c74287c1b0e796c7552d19035318086c3b313f0c90fc88620f809f9d82980b199332324ec6cb43c448a9835013f23462236fc537b012d062a618914ec6ed40187cfc5a08d55472dcb02d634caa8c40922dbec3b04bfa8d938c858139a86a273b1b03b310b10c432f322c3cc6cfc102b602cd50c058c64b186a86376a31c6c1fcf54c45e38d8f8058de38451fd9906c058de387f298feccac8dfc535986531fd5b03196d))
(br 107
(k 7 11 0x7627024148601586d4055096592c8c283187b08f8c8589630448d8aa861c492da5845d1b1f1977032c54fd832079a0ebe392219870834ede02b1b43c108d32a7096726248aadc8815b0140371a28329155d725115021545e69f229c9f2965ee2b2743e4e583f8c818eacd9906419131b0911)
(k 8 14 0x25888810f31d9640a0ecc4b43abfa9c65dab08884711cc4b46475878ec530fc4fcb5610054359990108762589e82d9930a098865d993dc7e2221d9fd39387603061b50ee478c0c2764f6a0a1d96a080a0286105c500dcc01b9d8881457ff7f2d8014043ccfcdee4050ecfe9d8c1d966440a5a888c91102b08759102848761d98b54649dc59f8473b05676090edfc405b5005953b1fd4309b953b632d1b0b))))))))
(br 120
(br 106
(k 8 15 0x850182fdc906f871711810115957da7c942020174f92d5909617240622f0a2302344440b97980614590f88ab1a5a8e3081801dcb2403d11103d5fb915726148d2396a589f4c9f806e7d8c3980833170f998d2d003cfaca38b302308188cae5801b472c44258e6de6c600380a7cb187c689f2e103cfc4447cdc56ac8453b0c47e8ead850024fb5b00e1f1a26d8c0387c680eb33e0454f905d6ce417b33b06391070fc91f2b11f060380e399f2e5845f0f38111a0fb9f2c804a085ce74411a723f60fb2ccf8dfa28e197a2c206220266d1a2aa8c20d386f4111094504e3ea3d178567)
(br 103
(br 94
(br 188
(k 6 11 0x1cc0c033f521c696fb919806b96103206345327ea23408c207723799e587fb32846e060df2d8e68b788d2ff2ccca38360750c084847d511e2cd12c831998dcb2d)
(k 8 13 0xa15d0c27a8a1e8d28a0ed4c12ba8e01e55417f508b913e5807250934c4a315347182fea1013163d3902aa6095d33516047ec2f922dac0f0a8760f2fd6122c0e0be25f35e6eb1905f25c97896a5e68ecea61174241e9a9802b2c90640c19284e4a15d22c0847cfa34bcc29a0c591a392344c04132fd47cb7b00600c0e580e1b090030206e04245b9fa3985a612065dbdc0720687bcbf42d250ab1a0371eba2d9cc081b5d11ca18139d122e1410e73165fe618c8fa9a584b09229c641ac9140aa0d4c835939471025fa251022a72130306cc20be564c703531f37))
(k 7 10 0x5a95a668aa5e204e5a3b382ca3ab4f4cf0a4e308c29f6b0b38e0be4bc53e1667f1f846127191f0a39b8d31f7c1bc638b9b8d4b0b1318d11caa07b5b55cb8d2f11be551549e3664618f82acffa956c311f147c7192d))
(k 7 13 0x12a1a46c4d879984f59ca50ddfc9b26d3ec04cd9b8099b7fcd03ed29b1b03f3603f8e1e0fcd8fb9ac1fd7ec721e2347e6cae74fc2386fc625d1e166c6b30c48c5810ec9d0f8f0813506e1f68f0f7f00223479b091a7020272c960f43d126e26e9c12ce8e2a132968f92721a72c89324bfd2ca101ec23547675514c7f9506ae6696b06aa6164de6a7e61371f11)))
(br 105
(br 109
(br 103
(k 6 8 0x4a0888f35077a66e7e1e124c404cb9f997d80dcefbc24618ffcec3f093f303f0f731048122387b86b5bd33b7f71304430c0c6d0f3513af6248093a099fc2494ad73373f3d)
(br 159
(k 6 10 0x11c0b2e850030a0f878804bfa8bdd7e3cc2cbefb78977525cd31bbfa899d8da550983ec2a33d6411371f35)
(k 8 15 0x2485a1b680913110233708c2cfc670763ead13b5ac686da076fee9d0ddbc7c45fc33cdc24264eba8769d0487e921606e7e1bc259db409113d0fc0ce4a1f212de603f2b9d5fb750da1ee07ba482788097fc940faffb986a1a8f86bbe1eede607e6d73ad0353f6d9d1fb0ac1ee1f8bccdf8a46a0dcc47958dcda02ff61f93a17e925cf541b60c92e6c57508cda110253a7ede6bf67a07ee75a07fe7722920ee4424430fc1e3233a16fe1e0492e133f33a8268719d1d86089b9e849430fc8c2c274fc22ea62897af12492ebfae619d2a0bf494deb404f44e9f86a1d87dc1f235e703e46b5a860feb48c2dfc0257f43d9eb799d44e97e816132e4a2dd24c43fd9e809250b0f2f705)))
(br 123
(k 5 7 0x6f9a8a122503705252f07e6a0ed0c140250c1494092b5747f3b450b)
(br 95
(k 7 12 0x4e33af8b1c5d970f7703b133a8c41d53c4ec3c7525228583249c3c45faa3689c0b2f751924e6732cbf35dd04095f07ed50f116c6318789d6316f117a67e604831250da83a676bea26188599a335dedc77154ef4c3b255d0ec77324ec3bbfb82f543c19cd4517)
(br 74
(br 165
(k 6 11 0x82a8c3697b9815495fcd407b89403737f0f03dc012504a1a81bfb9828580760a038e5f602b688d2b5504c5f615b6856aa4a1ac7d4260aaedb80583ddfc5d53017317)
(br 193
(k 7 12 0x671b9285ae60de0c5f07c84e8c169183b7f450f090126e5e00dcc3d17cff061062c4c450f096d28c090f01e7609a514c128212283a61d822a2f3e57fc76120b645041a8189e24b3a1efe16368760a349be083925a1e21f2e00a82261b43ec092d0fc50325a00612ce196d3577)
(br 179
(k 7 12 0x51825025168c3e4730ed548ba618b468a028459707a5a6b461f207c41407e63d668d19cda9ea0b2fa6ba5682e3f20ddce341b9e803735d351b466f19ba2c181604bb88a6e006bb1e6a2281fd7f0bf49d7fd50b250f01f5b9032eed605916de6134a0596e335bcc25dd04ad0586d3fb11e564e1b5042cd428cac7d4124a1bf8c6f05371713)
(k 8 12 0xe61e0792ac823474280bfc5c946402466acd41337593f2740dc245c644407ce84b5a35052440943e758c6e05c94250f1919c8a4183ec9503cbfc7ed7402a7e899ab696e3b0058c96aec68220e7a606da2a368325a1e22803455d082ee1465e605a502505144c01b98192d770fc50ab9108f18670fb0bf2441878d40db41787a828cb208581dbb84f18d730bdf02e0b1fb7b0161e2112b2d970048785eb9ec03c5ee3f6090302b6897171b4d44e82e3ea7f0f739c545f7090f2b2555))))
(br 165
(k 8 14 0xdaa30057f6d17b982d7305ae61fd0db4d4750104fcc7fe9e24687bd6b9bf8780f71d97d8da4a2185a16a48ed041f9181f10f71af5a2d4f18d7f73050b023470bb6e05b9c696824b9da82db54fb6388c141fe3b68b8da7f016aa87bbf8780beeb4aafe1ee0a0084c04d2404f6ba2e0471f70f13a3ee0bd6004142c1b43d6c1907f53a7f8e0ec4caa222e4a178cb0f0b8582224b681876031a80b43e700301495d0504aa7f805fdb42e12634bc24878030103dcd4d70f1ae0f4f10043de35fc4687b8b85d6b9ea8410f02a8c4697b983b12958aa25049ad1f517fdad3b6e5ee0ad0429a09acfee077de82beba62fadb898aa0a9282a04c13592980a4db88749735d17e1)
(br 172
(k 8 13 0xda01e2bf22e4e08a1592e4878856225a1dc03deb45afe161e3986d1524d19dc126b4774a168b22398941705d649c113ba3849170f65a6d774510e3a8e87849451dc921f4a638445c2c640a305d2c8978270b36da95655968a6da32064b41169465b53ed6c1905f178968c8ee4905c8d585a2f101722fe65f1a0c849b50c8b8532700badcb96da85a17190b05a1e205c885a33578e1b60c771dc3c2a3b85cee5c0b1596aa36d25c963)
(k 7 11 0xa320d22128f8260bd60d45637ad05cfc8d639687b67886eeba118d51a260a3f20b40aee174bdc5edc492ea5da60deb417c68d47e0c1b8b972411ebb8354921c39d3c4e72fd256f339c1f24f117edcbf8587b9840da8a640da978ad834a98c83e03c7e40b036a016dea37030dc7cff1c2728c328a249ac20b1d26d47f3f0b436d)))))))
(br 155
(br 166
(k 8 16 0x2559468aa479a8943e5d43905f6f67f206cbcce0da487cd185f61b0031e25870711ef60f63cd4558391ee6021af380b1f101aa988160db3f7ea2311c472fb007378d238d47c6ac77b9169c82ff1f1023391f117da38945be680a2885271b833bbb49d8d77c0319c4aab1b53f425039f19c4a1ad587a8b5565c23438ee4e1861c1dbd93801274f1b90ee925a00e03a22288b6e012cbd8027a40861394303e407619f038f39c943c770230ba137ddc27006723b87ab16a78897a13b85fa8a2d004374708ab7e30fc9ad58f887b1dcb86e42d189f209274728c04bec124bf6701d1035bf013d0d69c350d5ae2ff4305fe37610bfcd67c0e3c06b7e37013d538049aeb99c3537232513)
(br 170
(k 8 12 0x16191dc5761a36715cbc1567c2c67b19ded405b18173e3a0dad404daa6c2c8c24da855410bab0120b3bb38493d5397c293801429420b0aabaee831a28d9c160497855d341a095619cbe166d141266c1c450b000aa9cbb832610d848df8707590f912dc0fcf0d554a15d0bb468a5081c22e8a15bca103c886407e799eaa4504baa298dae85eb807db83a84ba07aa80597b0a2bd80f0574c1d422ce7815d145371120ca18f06a418d83db80fd30626a4187a0e786bbe33cd4030f550e90b04e789424aba26857451a8421bb8246d9c83036cf225e01602c6a133c1e831b49456d)
(br 178
(k 7 12 0x12b3ab8c81567d6a920966c8c2c24da82eac0ab385521b3858699f2f852705f6160ae5f61692ab27cbc16a26399f350235783128d839f8560cec2073e089a30aec282cf3e1f608c2c23099541c0b4100f3f466a1128a448997d9436e048d855db81e7e8cdc1abd6b79f11ac8ab0b55272ac64441e87464922f0890cdaa4855191d01b9f492f772d)
(br 186
(k 8 13 0x5e55b7c239b0bae635aa8aa41a0a2807396913a3fd31a0a1c04d58c87ac84a055a55616443711aac0966c6d0e0e0de34bcfc5ccf874730d8648c1ba6cd2059aa98133709ab0dc166078bccbfd059cff46f3e5e1aa240f67d3b36891b03c720ad6522ab0e0e22248934a038c73a4902c11a50e6ba457f433506e436724c48226904a1ac7cb388609404f53f66c432d4860e1b86e1ea4367891b01f3a01e1e2b5630e6c6860161e33e016dea3563435913ac6b6922f122b203dfd6cc090da64d441bc914266ece8203e742d8785802c703c12015b284161b5949196d)
(k 7 11 0x770e692f2178a116474641949ab5523d061280d84b3b68ceee23f3ca7009285847a1ce44404b7c6db41cd420c1edc03c1e78830f4512bc83546b8c8d2286564442f06a0f54887db3b68591d2d552b)))))
(br 160
(br 90
(k 8 13 0x1d692801d6928543fbfa848b81517490b1e9048bd58ab010121f023483387daade55c0e4405bc80c01db8251c1504aace444830545d5605e3cd14150b834bcacd58573f96c5d1455bc898185b05d5881ab04ac63d00d667d8e2f5ada2849c2ccb34fd295649f1c09110256306359cf73f2941f6c24e09576d164e69d27c5c2b858ae2e1cc5c573985b18080f8c695e7425a9a2c36bf8193e091f9e8bd0d58a10312c1e8783d0993b18082ac200d2e845c0f73e3d0f010b03d0b0f1b4904407e3b08110f1b1d1f)
(br 80
(k 8 15 0x1c26c5c07ddd7841c03dd4539cdd7841d667c06c5c2c87983cfe38f89f20645642f515b1ade15a7a2e1ece87a8073d01c7a1603e6831030f4e6767c14538059da126c0a0e00f13d03c7f4054e03e3d6741d667c7300bd16302e9d9f070f8d0fc466a741e7c259113b3e911233a0b4963571fab002655be53f4ae47c6828b30f00c9de10fd5bc831284ea78ea8024f90177eb66009f8eb87c8ab8f97800e7eba27302688282e073986103b4a2c3c03878943ec6f501f440483d9b7c861171783ee0e7ea3e09f2cc21a586e5561aa0c0315558d6262754c05611f079f0fe0fb483801a2c09023081e880db787c846979d9938090f611f2f9111)
(br 95
(k 7 12 0x65829b59c22119f8070f112161f5298ec36b38625e0083d0928798ad40b68da238985eb736d69281a43ecf6de07881f1a41abb19785e9617b68f938762296e972282803ca9c914ac3c00f22ce11e301e56db0620cbcd23b81c3c7c08e583b07532dc1e25e4aea0bd8407db48d292a76f0ae0e2f9101287ac9f80e221d99cad25052309)
(br 75
(br 182
(k 7 11 0xb216172c6022cd08b8788a16f0e8882a274574c2627c3c47e07894d8c04d3a715a2608c1d0d5800744734f93f635289231cd9cc3c41f1528a1b7005cd8c66cfb7c689d1436e739fa5069e1d114f6e733f514f6e739f6f111234a50b7801cee984c738363572f)
(br 166
(k 7 11 0x5b8230f090179f0122e770f567088ce0c41f4a286ddd7973e4cb197dc80e47601a1d3970043ba1130cf4f108d331e021e1b56e2e11a139b47a131ab00c0f010072f5a00f9ad013d1640b01231325)
(k 8 12 0x2b508de4dcf808b8788ad3f1206ccad096043d40b17d82f6e739f670737767027018d4084eb3cdb7c0eac03ddcdf5767026ad66442e634ae5e46956ae063a67e64600eaf8c1ccfcc8d645cfc0c6dc5ccf50c08a1d12de7c0917fb840959234702a1f20ae98735983030139e08c5edc1ee88b7d19f025c22ff025648d1c5b9896ef2062653826060251f6e147056041503d105c3aabe345110bc67092266209226621f66a792847b45810078d980800ea97cc5c2567e3831cce41a565e44c0c12a039f170f116cbc5b246546a0367ad6d)))
(k 8 14 0x2725b20c1b60c243e4b67a1780e234e19d251219e7c4674a802a7667aa713af608802cf16a7bffd1062810fb68560ce9e366996f922c07a7bff110fb017368159e2c0146adace7aa7ad02e9dab02599052f0f500e5f66689914830044c308b92514111243c47c0043c5259a249322f3a9ee060c5ec09a48c4041f44b9c587b3107dcc038895a8115c0db43f06095ec6708b9ac8078d5c7a8394b07e0c63aa2b5b45cb382cb899ab00babaf1535c89809e811ab0220f8c634020a5f4f3e0af3a7e03956124049c5c3c423ab902da228e71a00cfd5c7c0fcb972622755c9414bd8c05d583e5e18cd8496704b4a24af97a280559c5f26fd58182fa11f795791)))))
(br 165
(br 85
(br 103
(k 8 12 0x6adabb3a8916a0a6d3d07ada0d674448fa8e67aff3b64c82a4ccee08ba3d011b4065a82b9bf96ad73e0f6145522eb40b2b81b68c86d9d165cc9d8f10967e25b68816d8f15b12402b69ff9ccd54107eb56d9d7f00a6db5126adad8c671f916139ec284a810cfa75ada1031a4080d582b7802398ab9fd18b0470662ce4bdc16f624b1c2b990089d5fd1cf6c196b59033562f8d5d2d)
(k 8 14 0x7a8607a0b3e91b90b02b814e52d85b415ce73ada00ae639b073d0c1cd0cd43c43216925c802bdd09cd241767d246b16926a449359d0a6e61ee84034b39af89224a0896fe6a572744e249a98c43e7a189d872d050bab0025a1253e4e61d5cc2d049d02d494eae80f39d0b915f274de115b83992d4ac88fb38d0236e39ac80b574971b669f25e625564254fd11a4e9f29fe2487f4e624cec38b70c7522730afebf836de05888082802410046c01490dac60aafb984751c80536b1aed4ceab97881110435311001b69ffc78a73f479b351cc231204a4f71b0107a01f3b6ceab83513b3f6a09a1c784fa988a76ac67250507))
(br 80
(k 8 14 0xbc0c1cc3caa929541a04d70ab07490fad0730f176346b5a05aac5e067eb201cd4039ae891e550438f35d18d174aab201e2d225084be15a8bae84b8d2caac08891aae86a305ffe355444adce6ba02b838d7ff55590166a1aa2577440c442f1a8aa0625a444bbf12cc3e45712efc5ecb725ad835bf755812245517ad850735d258965fe2ac39c587c849735d0b358d02c9a8b31ae6175a5a18463a180431bfc6a4858574b248b87b8d1431a5703128f71e0e0d2c37222cb4740312a3c1c44b905ac23dcb0825a160b634ae925e0b8176b952752c0bd8e747a430b00f3a142bf72ff8db508b07277567cd54307ff5235630b0ecde4a8d46f2ff9f1749ab05)
(br 90
(k 8 11 0x1ab5cc2e93a5d8157a111a5a1685a1e1969665b996c68e8da00da82347196fe65e7c696a48014b398e6824590436c589496fe6a1687822491fabd58580a918573fdbd581597c9281cdbc08a88ac834a384a5bac938a88e355249c4b3fab85002965d22d5432d5ed41facd58185d22d667c01c7ad6d0aab215872fe7314c2b3fa83d5ff4c65a585a86348b0b76b135d04562d2739cef6076c6bef2a4b23472d17)
(k 8 12 0x89178da132e81502af421781e24612cd843cf094bc0ec35c1435ae7a4b69424ba35425a1792aa811890ae3a1a86a5b2a306d6075c02016d42b0096c6a585889129381db70752c0fdb095e2402a591da912232d1703b35390ec4c014ff4238108cd4e43fd134302736285b624ae056576d9d1dbac18036d102da1f604702720460a7fa1f9a89c7da8353f03c2caa004144c0fad2507))))
(br 170
(br 95
(br 177
(k 8 12 0x19eee3381e1603f3cbd040273cbd7c12c2f040bc914c6709590122e4f9797f888960642474c703c3c4351903c2c4b574903c0f0b2f1f0242ff33f7cc7e56e5b9ae963e2cd9c164a1267c22249786785c791e48286acb3b844cdd082c5927434888931a2c645c05b1992913267c3c475191423e2b8578f22c2e3d57f47750882160095c57b30f5673cc5b8f51f10ec13d286921069dcf3d03d9b5763024090f912f6d)
(k 8 13 0x19e8c7503e5f4607dec1e5c42a28b644a789b6f63e962294e6fade9836adc485b8907cf0a15fd71b55c11a9f25145a8275c175b167a285369660b92721c804a7d710f122862cc6aeb63e963aa248b06764486d2f0ba248505550152e0bdb416963e04a292867eb1258c670387616049fe4771ddfe47fb3e3ba0acc88c241c88646112b9e4b09390763a6104841912f45110478b01cf46784919c805a2bd8773d02c43492339c9128284a6495c3291df02db18fdbd805540187b3e4fc8c78124ecb922979267c19c84a8f700cbfc773d456d22c12404f716128027fe7a1240647ac079d04b0e8596e4b17610ae723d87b4f14b06af79e450b49631f0f))
(br 85
(k 8 12 0x450160645c3d46709ab0550f90b2f00a720f2e0bd14449ce8972df15ce401458505e8a010e75c5744ad8fa5912012db9e0082c32963e0ba24166740d0a0aaa2273d068a4a4492c11451ec670788f6b2d745b10225f62d8ba244b3506997a48f84515540ae73a6f60e2a1251422050450f1494e88a32916d09dab050b6820bb5a75b40da16ef5607c2cb56d2f00b561f49016305e8a44888ce25276ac144b1fa10910bab087750b2fa75d)
(k 8 12 0x456dab01d771f0f08a2e2a2992834d242c49171f27db40b8f60b491f07b394b8a6162eda02c60b28a1f6259147c7b2583f20fceb87b175945151b48a05c247c944b0963f2350b22c9c819ed145408b68453dac849a55b1f0f5512c4a1247c3c06c43d8052d9e1b42506016f692638e8f8782bdb87b59450b36e455517156109224e9ba81f5d892ac3f8977fb105c919dd5ab8501e8f8cd892af563e114092ad7cd3535b176d4ba1)))
(br 175
(br 90
(k 7 10 0x62d0061e04c2b0f3fad590b2305a1e0186a0f87aaeb826155fc121eb23a18d5456d082207122d80f01508f9aa0558e8c5ae594e240db400dfc22b22851cb48c5ca105b556dad2747a630592d63550962f423e15c4b350965fa259ace83e2ea6044176d9935c0b9fb258161f362122c85b6d173f03ab)
(k 7 13 0x1e0e079780b6d41ecb97d982a58438297ca8618fa92c0f9b0b95c1c850f61e571f2f2b0462e53c28af22245548e031104c0f032ea9c0d41c04f42723056722403ce7c5a270fb979e83f07430121f22649135a113af2e0105016a09fe84879185815c7d46a0af620256ce8ae5b3b634300b427a910702413a18fa80521a983d4f40356c8b38078cf906ad633d1d4ae0f912f6d))
(k 7 10 0x7896809cf3b8ee2e04f9e8613b3b6d6833c4c77d3018f1b47c142bbb83ed39707d14960b6343eaa19eae24a28f82b4825859685d8f050b4ac071f34d9a07010b43ed2763682b0fa889b424e31b40ce310db4ae3ce307a0ead33c0db60c09d0d2459468c63a0492c8c2c2e5a3b83d0b16e4eeb2dd75dd243bdb8b863430bfed4223b96e0169a4efb857b71f5071f0f)))))))))
(br 162
(br 160
(br 166
(br 114
(k 6 10 0xb7210fc941612412423fab00e123345c0e7e360de121a11f1c29630623e213e51c945c03e28e5e796c731cec1c2f3ab3f33)
(br 72
(k 6 11 0x38f80397d8f8681a2f1565255caa7ecc8096feacfc578383fbfab2104f332fb04ede607a025fa0fd33539287cbe34770024bc7cd9827c7cd997dd586a8d5380709332567)
(br 60
(k 8 12 0x27578688e5e1283e4598097e009f887f5fec294a8ff99a68039debc071f2104f9611f4d04f59703019f193a6834a4d315e5e5786aac7fe56653f44a97801b707c1cfc1f52a1c03adf8cfc34004cc7c07210149d999f86e380a4ccfc2e0709e66ee1a25ecd2a5f323e207c56066d60e7e0fccddc34b31a87d343badc77eb038686a9b320380600e027e3e1a04ec200f6e07ce79f89f8fa6e3ac8358d65f29f24e210662f94f96584f94d3f9f0032503f47c43f25e4d99142620622fb2f90c47c6e421ab578083c26821311fd5f729c7c4031725bf8d)
(k 7 12 0x7c43dc13dc7329b4f2a2684d951ff1f703e233d358eb23eb33f100bb1c865c7c4066792e5f61f1508ab073100e5f61f109b5742310101f8099a788794e03258dbf12b561f0133d0fccc0494d41a99a1c613b83e7e9a0d4cc2c9ac38f884f95f97981f4d1f72cc06678bcc3ee3eb20294a999fa1cbcc3ee3e38e0d47f55e578d61c3f9812048597999e3895599798d53664330a5331f135670d))))
(br 146
(br 175
(k 6 10 0x454b81806732670127e3005b4d42301d8c0b97c87c6fd26134cd4e91e305c18cbd06440637882c666db1a5987c4079e80c498bcfacb94a701e1f60797ea7886dd3038d1f)
(br 182
(k 6 8 0x5c4c01afc19a4030037f8d350079f3317066260253c41270424841da53c6f527c89331b7a89a03b18fc82e079f5919e02c6c66021ee498c63f24f94f18d0f)
(k 8 12 0x98ec1a5d43e468cab946a0e4ba8c4d3c16e544c035b4d46d9533ca43c3ec53db83c01b69420e7609d7f6d350780e06b6bea78508d80d5b496d005dc9c0700efa453b1b54a01e4446fa9e2d88c6d3525e3406d7ef3c0e521e1306038ee0bef3c1c0b9256e0e6202148520e03e79d84eb69a8db2a0c49c07912900f70177830f0046a17c884672ac9f817d50cf220e1b1358db42dc79b8c0638c7c4d4353ccc02e31d189947074228d3c4c4044485816c0dbc403db130531e72e8a0356c06e5224131729a13b09a6a11964fc067af527e3350d184030d6d4fb9)))
(br 151
(k 8 13 0x105cc4a1f2ea0949c1e23f90943e68c0f53496240bd589dab1d86d5f251f44a1f2ea07eac02251fc95638d14044a1f34607e7b5623902475fd0feadf41e5c7d02c84e0be9165c034a8892ac5e556cecb902eac1b42eadf4ab5c8b81c0f907c0341452adf4b90a40cb90f917a30111a820f68c5d124a2602e9d006138206d3becb80614cb8b6d12278c5b6d953b05be300db6349401c0df46aaf97b9460a6343f21191a06bea2e14be899aa5f0018fdc6cb836c6cb83f97ed5ead789aa262e01d5606fa7a0fa8c0be447b47c60b894367f0a68c0d14060c72be91c6d2531)
(br 171
(k 8 12 0xe59f01e28e46073992f950182d9fb816cfdc7e664be5410b1d6c0e3cc34114fc60c1397df3d6c06ad8075b2f0307fc0d4fd3387ee03c88356e544d0480731ad9f883333387c4b61a8fc601806ce4187e3397ca81f99517f81ad895d10940632206fc2f33adc8f2b6803f3d6c2c0e068b822c18b8229988e0ccf5b0f09013330f02e6606a64ce070619a479400c18068ba25bfe5c008b87adbb8015f022b7fadcb8045c4191845835b0f3f29)
(br 121
(k 8 13 0x25c1cccd402e610632afef00401070245e0f9f8699a787a0f8698c25d3c6ad061f1907ae64b84d781490b98057e2134103a730d00f73d1fd17b809987845971732e0220c3406c19a80e1981c4507b726b470602e601c02b61156c032a22c08d23f1378f80e41ee261a66034ce0c3e6a9e07da410939e8b61a07b2f72c6228488490d98912130e7805040528a4e09830f8d86f0f1073a507bc18cd410fd9a7ac60209fc74fd2c87899c6c0fcf5cc1f010720c69af10cee69e2d30247a021a661fc60b39e19c360c20c19a8039986a97a3830173106da3507da40360c3e66af174f03)
(k 7 10 0x7010d407c34d60dcc368ab6d8d05356fa021b4cc6dab0013f3983c19a98803b485c7dc175b055cfac8f9aa784b80b989407e4cb69e414508d830105fa1f24a1b404c57c31b6802296656c345c01226ea0fe681f91f074f692f))))))
(br 146
(br 165
(br 103
(k 8 12 0x2aad08065d138ba233f5175641d94ade981d5db70022c42603a20fe3621301b3b708d3ee42e9162329d31549a9e00847a2013b10121b3002b209a787bdb9683b0bec04c11daa846008721ee3b9929d31ad3a124bdc06dc4b8922602018ef2fb953b4f330da0adbf380f92901b9c3cb3166de52e70502a26a901409998f8801336fd99052ba3d6709f6e1094919a84630575ffc608dabfabade176844d7fdb00b9d0f7338d25)
(br 109
(k 7 9 0x304a7b713c3dcd41e05202fa092fe526a13e7402449dc1a180b3fd489d0743ddfc3c231e87a1e643052509d872687a244d0515092da36bf80d41e21eeff3a1e008ec5e07b83b1fd250b0439d3f1ebf8281de78584d02808ef4c0831fb2fb953b1665f613014f7d33)
(k 8 11 0x287a405550e70513a335f18d25eb0cd460d8350102505b30fc4943359da34f1121a225d706251ba16d1649e20eae80e87bbf998ff46186741d7f0664a0a19bea78fa17ce917722ec4d0a680509b125aaa6b9f4ba03dca4d43b2343dc1d8297d86b826629d826a226fccb677720e847660e9f98c107b94c6964b73c6d305fc4a97dae4144d1680113b90d62666fa9e07b8ecd7a90081319c47af526a29f3c20a9998520b4d555fe340cd488d7f0f70f250b)))
(br 120
(br 109
(k 6 9 0x2f02e424d2927c7c0243f3c348f85eea331f46a52cb84a7804d2878122e4a1a2789e27e9b481647dfca40fe8f928787f210a51f93f74f353f)
(k 8 12 0xfd647dca51867a62513c33d30cd4e4a3f3d22789fa604f11f98d412f83c97ac0ba8b0a1f270681e2293dbcccf2e0fec9c3787f9b4e09e9cbee828a5f0792848069986d741d19878baa34500f4f1035461f27a076cd7420938041a664a0ccd433a501a66fa1643436d29e3e81b1d85b3abb13429a0a85f7200b9c21350251369808124da185270018fc8ce3852e39093827199f1f01e04e67858f6e0350f70f66cc84806d653ec0cc7f5b6fe64f1a07a8d64fca9a5a04b4a097ac70d2db8fac81fbd984e3e25b87e44f2ed9ac8f84a4fb07d640f1c2709dbf42f1f12ccc80f09230d06a2ec6968a115086e4bd423576cc0ec66dfa260f87808761ad1626895da1272917))
(br 175
(br 100
(k 7 11 0xe6a1aa7ecc807354303e991f92cc156441ba82e0e029fe43e0ee78fd80e161fc3e67591ff2cc866719e0c0f8ffafcce435910c6bca1f27a0368c46b19787574091d827431fd8c0446b1aa821ceb8414593190cfc1c2a8126b32430d33)
(k 8 12 0x28cbc1629cbf4c230705f3a038fa87813c6360c1e5e8210d221394c121ada20d8c12750cf224cb19397af81a5d03c8c5c0903dfc590427513002fe1e52461e8fe084a7348c5c64078d8121a078078f3cc869bc02aa83f4c828f880a2accac9d6539393e358cbc13024094103e5fcd4a70043e455518a78d75d336ceaa3130501b09db002124687b8fe878584f3f059fc090bc1620cfd7ee743c3b09e7fc204d185f607858fe82838320c87e0610546260f01990d80f1f51d851cbcc848683fb0d071733))
(br 180
(br 100
(k 7 11 0x1f3c0a01da42de9915545434dbb3c1610602ee550023e83b700fb693f1cf1fb0430fb2d0a99e3fa61e0034604c25fc42c19884179e0e90602ee3f60027fe0089bbe98da2d1125ff8216d5455068aba0bff94234b5c64e0feea1ee199fcb6e081d8b38da455330450d2ff71ad8a8034fe1ee667ee03694fedb0603dd6607b80a7d89ff0f78d0540a7f431f4f)
(k 8 12 0xcf05c22524139e450b1665a1f1140706eeba368217733c2cb5060e6dc3487ba373c7c3c2d0b42d7d7f5154557707c1cdb3e168ba78c1025fc4010fcf0cf0f70f02e84868830f2e80bb93813cf33c3c2c7ec130043c0c8e81f3fb518264e0f8580bb81f10103c6c1a2e0783e9813518083b6e5500b321386848099fbf084c9c848049f98980938b80b47e404aa9fe0125a3f24e160fd3fc21cfdc37841c2741c368616c0443090d6d4f33))
(br 185
(br 100
(k 8 18 0x1322d16c348d6305c168356d3f0c0d191ca639f30be4332dbf052dfe114bfdca598fd29420fa7c6ad8e5bf03f4a6ff0b43f1ab73ebc2729fcc286bdc9ecc1ecee18348959b0cb43319066fe1e8ba240f516c3d0f52193835fcc3b004cc8d2d07db04051f052ba3b076d29e09edfa860adee1128646b193835fcecc0ec1f4c0fb704d3f0c0699a24677c4099d83ec3e44e080d992849e86dee17fc2913277f330419e7a84ef0c1dc48012706998ca7b8199900eb91680c68332d0cf2f09f885e03dd646c0d6267f32a1a07e780c8b89d0ed85b55172034213ac61f25b4f28446b1d282da90b45ecc19948caed181e00bb8fb424f83)
(k 6 9 0x1e5e078580caa8761a22cec6f4c5c01e21ef3a1e34f8506760e00aa32fb419a6d202ee3b80a0236820c3ddfd8c1e743aa0c26da029a41cec2f702f739ef0d017bb6a1c38380ec11b094f))
(k 6 9 0x5106ff61e02ee074070f70f1de180087d017f775d0860e005fc07b8d8837fb0127770f590363a0103b5d0103c6c5c098783e98027a602ee3ee7ae8039d81f91f01d300efe170f70f0b))))))
(br 188
(br 140
(br 97
(k 7 10 0x132c62e468185e3f0ba0fcf034902f63219f8be890a43e45dc68c885e1a0479603173f3b037eb18fc9781a86105960a4d43f29fe8646678345e0525e292420fca6ad81cc3de64be34b413d4bf4fd09e5e3e3328d1cf258c07ccfdb5da2688f4669a0cf0cbe890d4305)
(k 8 17 0x9e1201533e269f4e73073f08f9e73156de7f0ba78482803369a705130ea78a886732781fcece64845cb40bd4147e2787a8865a9aee0b824070ab4f07092ac239885fbb14f073f050cc4d1331ee422e5a05c842fa1a6bbb59c21c26756238b9f8019f8b8a83eee3207e2a66828384219062239686276467e2e5f9923eee70c51230c141c66869a1a202c6b32a81ccbfe7c0bea9cc7e4b406c9fa8f31f16305990c60a6989fb60de789701399996c6839b182e497e5832276acfec068b82f568a0e1172302e467f67e19470351b772241cc93263dc5c849173842b60aa3e3973e03c140f91c92f49))
(br 120
(k 7 11 0x14e59f812670ff2c5406c4d0806dcd0868e59487c0f70c868a80b32f38b2999212d1700e7e7082596039f8a81a3fa10bd49fa3993f517128d084890bc5829c34185f1d27c5f849fb3cbe52d4d0038a80cccfc418418361e98ab2f1a25d5417ecf8019fd1b3e5017b3d54b9ce64b417672f)
(br 165
(br 151
(k 7 10 0xc2369546d5d4103556729682de5d10b6345c2da388e82034da1ea00c2cb6745d7301da25cad88e067712216ac3f74687e85bca13a9e27b9d5ae8195b6785bca76fa01a9b4e1500cb40f53f43d0ed0e2d348d87ab05)
(k 8 12 0x235240f04608fd85abef522d93dc1f65c8fe846e52da49d82d0f905a3305029d1c1154703a06332f0028180a4892053314c92a92d0e5461d608ae98b80a558ccec44a1ea40a1501e2a004cc151c5f6e004353ee08ea55c3d4a48021369c8749ab05014574c1c05d58ec0501dfc1f816ac843300a6766190067e03e30e860b56169213484084fcf4400b0efe33e03ab0b2d0eda233878ce0a02c697b98335492409998099f99e89d83b1b2a68c9a5a2e0c84ffe32d1c65f60fdcbecfc5a76fa068fc2cc0c040b899d97d817dc3a489a7f560dac7468726dc81db72d054f))
(br 170
(k 6 9 0x1cb1e6da5594850d98f87a80ac8948a1090ee0c66508ab6e5827a485427c18d8430d3313c27a4a863465b40c1557e449f058f8b621e358cdeda0d2f)
(br 180
(k 7 11 0xf83e1b50c3e06ee050214349084d62e03fac0f090b2d086da1cc21848867e9e3e20a0b9a60e2a10db41b58d0c19993f0ce5ee170d7702c7e01f10b99ab8707c40a4fec2c8c3c4b4cc27b7e89e5393c245b3f152cc1a4cf08b36fd0a82886993f771745d6b2242f51d8b13c1610a7d81751ddc9f1625d52ba1686b68d2d4d)
(br 185
(br 100
(k 7 11 0xb6eea105a1202d0f6ff5b775ff0b65bca07893d4e229c89f9e0fa5c9bfc5e2c4e876ca10eda4a15d005c6a1394ec5a1e269a845c1d9a79d3dcc01f2828a558b9f6842a056840ad0afa9422e6103f54e192c63fe64f3966861f29e0b460fdc5e154f6fd5b43b13e861450b2cfc1bc60bd45c89cb2d83)
(k 8 12 0x22948161a6d1b46d871b46445293f086df20868adf2520350cff50e0581eeda039b4bfc0b3fa82e3985b194804b687b8df570e7e0a0b81c07cb02e9e13c141c24540e7320ac60158d0f960fd8ce72dc3b6978998b2ccbc17e58b867cc834254600399ab0f730b2d0140219c860b66005bec3e447016821e65865a43c41d1665ee0a0eb48c606d9bea781a1918c5e1ad8c7f19c73f0645a0d0f11777))
(k 6 11 0x70f0017481f21ee7e1fc602e8e451327a2de58bf47f0f70b0f2d0d32fd34c8a1f21e0a728070b87ad9d80f476994e554515)))))))
(br 118
(br 165
(k 8 15 0x943c40afe8820f548c3c682e57f40636a41e8bb04b7278080583c88f5cc5d190bb3a5b8080768c88f5ce8c8913c40ace09a81ee730f22c2d73c660d43dd82479afdf4d7f5ce1c7306ae64f5fd018d03490730f4300f940701e06164f5b03cfa7e19b441e5e760b886fe2d5fd24438d50cc229402136fe350cfc2c46f383e261b34f0031a5e0a2741c1aac85f3a729d8b8a91a44a185e0f50d2240a7d1ad16290a6fe358c358ec2f0fb60da87706251b16da2148061b127d17e531a321022db7f81c48145b2ebe80a7d1fb2341f22ce340cba3ea356f5c893e8860a05c8382731560617086e76afe6b8d2ff87a1)
(br 170
(k 8 12 0xa10f91987644d0ad83b01226842e807332fd77394ec2a2dd0f0df800c18665faee05cccd35b3b0a843b30c815894da1cb02d879eb1807ad9d8d8736339454766600220c05058e342e87ca288a2b465e06a860e0876aee2f6310cbe17012c71f2450e9434a15fe80f3b287040d3b8bf0c2f4880fc70de15f32249e0fb303cb62297d82e049dd047ec41224bec4f5b5fd831b01fb83452789e419cacdcc27a1a485fa2c885a80a1e358cbc34f5e74d34515a30c6cbbf07e6bec17ca4a7d83b878fce383999bb8451541a4cf827808078fd949dbb807e7858029e9244d0ad8151722427acc1a4f280058e0ccd5670b4d1342079125f6c109ebfa1fb83498d1903)
(br 175
(k 7 11 0x1c0cfc0310c04039984828330c66796aa2a16c3407bc3acc1f050143e76365987c73aa8a82d8793c2ec6060070f7638d043b19becc1c46b1aae482999782e17e75d41e87ac488d173a88d03068c7170f5076c717cb891917c2e0824e835f7503996cf014170f51f891ba1)
(br 180
(k 6 12 0x7e1143d47f521501a3e0a21c07aa7e1d0c1c430d07e0e0a6fe1e838347ec3e06ee09e120e2a338090d13c4f0113c7c2a0e860a6613e0c46c387f6863e30d0c3eee051b)
(k 8 13 0x3f8a8860be980da32cc3d1414151f8590b87818c643052ff17405055bec3e403ec2c15450f1fd0197701e1ee1f13f63068bdf8ee07828050104f1ee1e76038a8fd82a3ad08b34307e3455c9050825eb6508398fb24142a27806843e62c0505ec6aa114ec6c2f0d2749d05e2f4d0613a15d1dc0a8b898761e0dc4b481e770a88d01a1166022ae48b31f8d050547e03d8cbc8d218297f9420f008b3014682df9e8b38d1fc13ec6ff1a3fe497827b790c1c1a120a05c6c358b8380f172f01c24ec0245c1c546b00c0a1e8fc3db528dac058c1d9ff8243420ba8d83f170ec13b34f07773397)))))
(br 111
(br 140
(br 216
(k 7 11 0x73013100e621e01ce4e608c5c149a839fde980f1b1841a08c34fec61cb1755a28e603c82891b772241c4fb648b90801e21e6600c3f3d667c1080da52f1035b6484214afe6425a01e139e07a2862e7231a5e01c04762343335733100a36730260216816373c0dc4a2ae80300ca64401ac8a4fc430d01ee1245114330f72903ddccb443050f0b)
(br 230
(k 8 13 0x1cc0bc43c17887e78488d5d732f147522a988121fc243dc3c2cc47921e7608312ba1d955920197fcba3b2903d416f108f6c66121e8a02d4169908343c549a98b98583bed516242c62c8a76260de28a1cc374c73bffcf71545b11868fb84210b981a77b788cd146f08c343bb1d33f10f0a9b73511aaa082feb836e06622e04cec51909461dc48dae82e5510cb6422a3085b2976d04840f7324ec6c3ddc7328c1fa2a1a8860a6201a529f9987ba7433730f07)
(br 223
(k 8 13 0x3110b983f8783f8fb87e7848b303522fe67e20c5fc7dc31e7732f0417503d416f106f6c24661e28ea40a031d8c4ab0c8360289847962a818fb82923106a6443f3c07a7fd214119878c5cc2c0087dc3c0263ea06a90131154262a866770605bbc03db1987a28461bf1c84230d1de1e16c0cc6c74c5c0b27e6a620d4c40a4fc41f148fb87b87818541c0372233833b06a2d819081c541487d40c410d9e8821b910093f07330f0050b17a0802050121eac7031b5d77)
(k 8 12 0x42e60081e12598be48bf99f89663ee34f3b99785f9c4ae80a2c9546f129030f0d35ff0301ee2fbeb2a9888a890243cef3c69878c5cc2c0f08c3f67e819882331730a31583007d601a081bb6330f450de423bc3c0331b1073599f0fc8c374c5c449135208602060a62398cc1f846161ee061e4eb4c541c09a0cec1d0b6064219aa81c5402f4c3ea0605a361e3220fcc8236661e0c8661e20142c5ea32111414a28188a33051b5d77))))
(br 165
(br 230
(k 8 12 0xf730a3b70509fc22108d8703b106a4f1a70f1a0746e621c1fa39aec69f686ac608befac07ba788bec35c12906ab62a57dc350f78d5505a2fbeb2aa798203f4a5f46794c6d089106d489106d4e780a912a4f4ba2c8ffe60e7c681c383b3f3040c640f19e8d0fff5c3f54cdcc2c0f4d4735dab08d735d2d4387e00cfeac176df04762a322ddcc1d89803735de1006761a662e0192356151224f70167d136a36038627040e46d40302d580fd3508ac3807b05cc0c73051cafa0f3b3307)
(br 216
(k 7 10 0x3b6785835b50700f106b9858150f13e8291fd05014d41c02b787e0a43c784b407f74ab33e0f4a71c345ccc0f4a503730b05a558265b6e0200ccc032d7317224660b86a0b561507a30152ac0d3dc63daaacf4662e287accb748fb8e5200d64ab29730b19)
(k 8 13 0x1622150833732f1822fbeb0148d2d5530401bf87b948265f50a5fecbb420ccd5960cdab985956004e6ba5a0ec556aab8701529230536aab03190d61a00db8ba0b7333172ac0789fa90d6aab871136a3600c17471797d44c3982859983805a30067d004168dcd421cc9cce0f2f1f41ad483d425207aa80f0720a030129004d70fe72450e190ec36a5cc2c2d81b9403c71c3be9210b78e1a16f1dca1f8fe3247c20ad0949823b5093d540ba073ab1c10660a03eabeb12fb17d44c55beae8180db8b889a91f50c7dab0a8fa891b00f919d5390d6aab29c561c02c05f41e151cafa0f3b33071fb)))
(br 170
(k 8 11 0xec4ee06858171fb8302a290fd88de2c201868784e138b82e24412241e1603c3f3e0e034121f62274c22818ec3c7c45114763f706ee360342cee0b81a171605cee3f7067180ec7e7ddc6c2709c5c162f0d0f01e22f9f0174a1dbf89efb22608bfc162f0d073313c228fe4ea2ff4f05e1abb521a86b062ad14290b01afe65eba0b86a5fe9e062243c49e0faed08830913e740354855833d4515a3)
(k 8 12 0x11454170d84d0601d1ae8321b05c340b070f017468763fa61dd042e26ba228a8321b0593f1170d0161ee05b98ec1c3cbfc0174c8e0e219f41fe38b86809e98282e2a04d75f409e367dfe160f10b879fe81a337e04c0d0f0b01e820d7703f2320c0b0fc70d1701a2e0e3f60f446030f0ab3e9e0f8141c07b481fb3d03e1ed3c610c7c14430123f706108f81bb827c0c669c1900207accf88c345c05034b42c09dd40107b878d83ad28e67587a4f4ab33e51b384e861aee055560a028fec3404a782c0b4ff10606153fb3f029bf3fe982a8e1f8030d2ff4fe1073335))))
(br 104
(br 216
(k 7 14 0x388e094d153b9265e04a818903b2fbb512927722f4240bb8326581e4ccb4d15292f5157420a429c72972c9ff02ee4097c88a1931982c07a86b4a66ee1a005be40d291a8291a928d810c2dbe413fc7fa86165235090431fd291abb9992e8d0612f39f55d98d45993fc5f3321a81ebf979d987a8356f70d51cbd4ab1651c25b39f434d05)
(br 209
(k 8 12 0x47153b9265e00c190924f2c5c19268191793a10e35b431343302ee525ea08742523b8ee49854ee5396dfe468bf4269d80926125e0622e2a24c7e493cb05b554d0f5a103f3814306702108cc366a1eaee0a1414534d397f1938aba1041abe303682520b6520604e876614adf1c0bb820928d97c89420b0241619bb818026046ca533770f50d0119280877335584d0f5b597b30fb81992d9b7869999481e09eac5f60f884eee672e3100c04e141f266124b668605ad9cbbb9989433153505)
(k 8 13 0x1260701eb969a2a770be9a2e4aa2f265e49a04a111c3f25f3c605e78e771949818474d02e2b2796525ea3b8ef964997843a13b8a12845e4ca1059dd0cdedfe520a7094d0c45c5497448462e0be594e1eb420b7020d9a87abb869a72fe32711342728a401d981d9487adc0bb8554517c6cbe4419838120b014979e399bb8180499bb87a868860bc946c027b39906a1aac2421d9886523577331663fe35077ab0672e5f625b3434d05)))
(br 97
(br 216
(br 126
(k 8 12 0x2ac01290a756e6448c4004a412460250d3fc0491909a8d8977f0946b9e0a93fa19a92ad80f2dcb83a6316448c756ba5483dc893533c0da930cd4c32e7a9a05d743bf48741ee1e18cfc0789fdaae64d44c8bf51403de64243c03d1a01039906b9cb99a130016f32fd1042fd997f15732121e4a2649d3f01ee1e1e2fe1fc13170f7533133010dacbb982e4ec4829b301cb8b64888f3e34942f9f9822c494816cd741307b82f54db30243fd191a62e67e6022da340f665dcc28908c63337f224750ce65fdfcc3dc658485ea9b66005d252eb0660d91e7848cf2973866b58d733f30faf)
(br 166
(k 8 13 0x5786a5787c956ba2ac3e46a7a9a0486aa687c8d4fccc5d0138e1acfc1286662bc3c04d98d40cc250ebc5987c8d5365d644d117af5e003c7f426be66943fc706a7e5284a199808683f2501b069fea187f6353f3323142e61db243b251b0a1250f91aa682e07f50c0d99291a80dcfe580f188fe81e314b8bcc9783e24e8042ff8d252340bf635ccbfc9b2e0f8807ef4c047c4bdc237f1938e2e520f89a9f9985214a1964c901861c9290f0b32f990cd0c041eb5c0b9e999796a184019f5992fafb8daf63)
(k 7 12 0xaf5f50f93083461235647e0d6311a0d4d01cd66650646bea42338c578cc3ca644a50678e061a1928a85912644cd7d286978970c763172933029c7330a6ac642514a69920301e2e535e7e760d41ad187ca265c1374e5c29133b00f133910522bc0e6436667e05ccc35744d0875e7e3245f5e339103ec343ddc0c89a525ea0bc6e444d0640c4d2f0da1)))
(br 126
(br 165
(k 7 11 0x8703119ce6603df3c4a1788e840304adfa9a03c49b3e25550049d2ff0fb94bf9d98061a8befac128fe80f76599da867465212a8457d4b7e86b330f755235461d998a9352a79744739987bb99f9835cf0080ea78e78943d1c50a0abf44e8773c8d73b9cf81a954bff3c0c8d03ecca93525ab)
(k 8 14 0x44928b39708356c3250ab412d624956c2ac3e65e2c25225fcc8947286ad75340bf45d7406ed4bfc0091e3cc9923a78e58781f17e80d74438f879a9660327d8361d887b30f9f0090f70f032ff1ac078d9b0e643606c3d8f2e5c06e6800b7997e8240b31ff632da78ccbf87929988a16b2f139e44899cc54c4817cd01b3b132e44899281d052f93a47895d03fb6a2d928aa1f9030cf0122812762d87b8294503bf30465fa4a0a40c275fc133291255abf9d98ba008199e762740c033b0f73f302eb603dca41b0923470faf))
(br 166
(k 7 11 0x57ac8197477639bf49f66601ebcab310041d730f903f35e0655ae81b0480e1b3f2ff6599a18432501f971665e4a1f2598b31ff251aaea68170355ae40087c966064a622184a3bb987c81f95946818b30ff97aed780d5ab7e96a5fe0e67e64d2ff659f9324698887b397132c9b31ff1927603b983b7331e72f33631859203d627e09252641a1d8250f008fe862d6093f3323)
(k 8 12 0xaa16c953417af18b195f2211457b087c893e0bc38450090f2ff99afa50d030e345cd0388aaf33e043c619987c0f91019b18b8e7afa59900f1fd1343fb334ab61a5e038451f0f03d3417251cafa6203d7c64b188c5ebcfcec112275e00e265cec579785e5fa179d82fb3311c9129af035d00c3605acbadf1b1a68823b0522f9103af07f4c330e7ecbe2bf210665fc0e879ea9987bb8b90f9038a71303997124a1732e55e787c81c4d2ec4c08e57368982a98904a9f21f94c682903658e6765d7d31a1))))
(k 7 11 0x273374c73af30c5fc5c1d0fe3f5603dfc5c2429cfc124a0fe8a13560e814f081a28aa035140c259604e97fcc99818297f313f17151053a03574158b052149297c8c729b513c4804f089ca403189f918b8189f8bd5d095e0d12f16b120a68094dab2442903786fd960822b020fd7818e80e87cf9fc1da50633f537abe5740d7f70042a3b3f3173377))))))))
(br 180
(br 126
(br 97
(br 165
(br 177
(k 6 9 0x1c41d730e672750989e7102356e67f2a6679c6a46b9c9464390e8f763eb9d4b006c61d0081e19d58c103197349)
(k 8 13 0x260a15634ffefe46ed846ced58e6921581343291dcf03905126367c6ba3419291db50744cc103c67c10a4da80750c236a52fa1847e63a3ff11a924697f83abff3e184744dc3a4da9c8921347e65f2611d13d18b09e1d674871d0f77f00455731c4fe4013a84c132b22f5c3dd4c1ce1c8fae07887c422567603c5545ac6b9a49999e4b00896560e752c13ff5a8415f25e71cc1b03c505c4105c4ac15c697f9ff81e33e085cc0862dcf5c4bc5a5da9c80c9fbcd8d7631073c29a09294882e226461a6320f77325824c588f9425c7888018f3f708f0171595fd1ca728fd9658225c788e88208762c530773c9ebef3672b3ca44171130108fd97f9c73ebaee504baeb28d5503))
(k 8 14 0x2d77e3c751d6d40113c10e3824b07a7c0f5ff09958962acb8d3cf9505571a91139f2a0665fe1f15597590e2a61579e1f23f9a3010972a0e52ea4550f0118f4e6a41e43ca2a434ba1f74d139e1766408ae869c6aa1eb20ba7f3464a837dff43e4cf8c3c04a408bd7ab2480a180fd7111121a034cc0f4d9f2a445647c079981f25a93408d580f7f0891b89c9092e25c3e4493f9a306645b7b9fa6449870f01099330f91c5ec7ba901fdf0f90a5ec3dd56345d0089c9148421190ed8c8c0f2781f4fb3544636adc423665d411aad8c46bacce990e111be4fb99ab0f330373))
(br 103
(br 165
(k 8 12 0x14806b2095a61cac949383edb8b2aa061763dc1f2524217454a625471651a29029d3151da3839b71085ffb74717413174267f2a6a9d36b1ce3a238333f90ae99c89e735d0a7a61da789c5ca8320197b8392e8c948221a2e8c15d5f90e6ba239ccac5a588d458cc13c64bdc8ce400bf80d9fa31466b73335d28dd61d876a619b5e993c4d24026661e2210a654210a5741049c3c4cdbf6640c8e8476989082265d3311019938c8533311a5013c112a7a68d64904ee4863470888ba19082223b7121232b)
(br 161
(k 8 13 0x259242662ca457264d12a8e2b0ac3e23fb991144426efad84f8b02b6fd279914a328b1104f4a210279f12b2fda55356ce41d0427e6c373073339f49162c69929444656434110e642ba4504be14d8c9a6164a51526bc1104529165cc6664cc2b059e19952873992119930322c3dbfe8f6b21ca22b8564bfc0c3e3f60fa64a5110d059737b031ccac97feb948c8117543c41a6692044d37293c3c4cc1ea7c47fc135fb0880fb25e54d2b55)
(br 163
(k 7 11 0x12a1f46c5844b8a4c6495025749716520951487e2ce4440ccc842af51a241424cf8fac8684522f4dec22c447c522a4a5ec2c87bef8c88d0799a4aa82ec5e98ef060e24f0bf74e377c641fe6634d61774e2e5420879ca6692022e8084fc6241bce248465ec27a7b87de55c41fc6493060c8799846c5a58991110b5859c325a9425564598d9921199303)
(k 8 13 0x6492034cc778d90a4cac0653c744acb9c833531dcffcd61d25ced7412a0ae23f60f6df7d46aa8174c532481d1ff299583bb30ec0e553c4c6b25cba0e382763f62e83b95717fd8b264528c8886826a29c4ecae244f09e064713c7c640699a48b7278728effa1f2b0f234450fb09ed3037fd1ec8a08406562284e7aafc8ffa0d2e43e20e8edff4ad7ec49f483e2093fe8d8af0d0482dc5a3bfe9c8477fd0368a491f1b30635b7fd03954b69))))
(br 112
(k 7 11 0x25a6fe4f993325c58137ac4ba3739d08c1fdc3cc99b583593ee3554128a9cc5d3d84f99dfc50a37f5d319d0262787e283fe281cc81204b625f2221fca473259955188e808b5cbe4474a98ea802278feaa310d6029f71a23630ff1e26f8d23159630e2c6c30c5fca4c30d2310f3277adfc0e64cc64085cc21ccf4321e7e8d74c674518c83c4aa313349)
(br 100
(k 8 14 0x730be865b4b8b07511736b09f4a2f8a87ad22fa187a04b488958e61ce2d2c09554e669c31ce741cdd48439d4855be4b553d1900369feb6e28e455506da44504fb5b41259dd54546257126191c73044869e398ab861570f4c2182a78552548672d28e97160614b0969398c5ac690a91a148a882d246b9aa8d2110e71269430d188c811550bbaa7f4f022aa2a13c8236138443bea88f72861ad21a5d69e62563a279a46b7302a322091c9e152b0e69f6df02ab68d1904b1a152b63550752a0fe9ee1112b310d6d20a80f2b692f14f8389398609a52b110d33)
(k 8 14 0x3b6915714ac6c25da4ac834b045690f8baa0dedac73258623cb495dc868c38730c12a51908e036953f14d22098959982b1b5c8218702ac4e290d78092f128e7c09430d09e087369e26a30ecbb12012b6764f0fc513da6893552c7d04206ffa278f87b48da489b1b0436910d246c344db49cc9b132c606e250c9f1464741464389d46b33e9243a640f58d4a4eb6561a61869c3631a499a527191ac12398922b4639857d64c849fd84cb9854a4152b270f13377)))))
(br 102
(br 121
(br 161
(k 8 13 0x112125bf4bcda6086926759050e65f9db4b89e5e609cae1ea796fd04f39b10ee98c852029667c0302cc8520f8b652720fac8124bcfc839b1d310818c83d453980a13466e077ac1a4ac1f0c1d66867b50984938759bdd8d24c31d00cae01b4848c823a4cf80e1d5aa3e2e949571ce268f1411c4e565e21383e6e1baccf81798b9b8144f014dcac15ada3cc8be869a0ac33323ab38474f134490129e565e2238063332d25ee0774c2be71ce9e4500e922b47691467e622a388a3d9588adb860b3e3474c03a38141e8fe874e4e35507fc209a8e3e37eb33e1580a6d024af8e6427430ea4e0cf580a12cf4a1147f4272f103f1eb9accf83d1f50fc7a3fa067340e8b09991733)
(br 155
(br 196
(k 7 11 0x146861268c24992c94ab60bfd64fec0c273f52e4379739c3cba2c932596d19c840c176049e7f24f50dc8413015b1f50130502db4430e174268c016d43e512278521be8828993c582c87d283dc33b8948da714f50564fce0ec4c0481ee93d61e02669bdc8e2978c03e4bdc09a5df1c4e48a30d674a71139f5990533)
(k 7 12 0x18c0582c58996a0167c4f34e3063134f2b027324307245cd038866bd7e82be3637596f7e273e0a664086721031e42daa9a4ac2103090070e3c8ac9ee40dcac066fd2f31a53d41593f39987d8764f13c056ab4ab61c74a569e26ea125f43371003555d2795c33713f913c4e8c39dd44f133309e6692073174613c4f2f739099984838815182c3b431b89c1))
(br 160
(k 8 13 0x431e83009dc8264d1e99808280081814e4018f49a0220e7e48f01731f599f14a1cdb60dd44d038520501b684804a7f191c03ed4bc6da06078130f004bdc3f18cbcdfd5c44d1f80f0f70f89798b9480125d14263e20a660cc0302c3b685604c7c4149c2b02a6dccc83c9480e0c27015bc7d5c0500ad27f2148080c1c62cd212b9294072f70c81e2eaa3333905683271e43ec039580e3f7c518fa871095cc581904d28090f71331367)
(k 8 13 0x66318869a10c243f701332b23e0436828ace20cf9a0083829986d3ac123619cfeccc0c45079587d89e3f0646199c58e20e890300e9e57824f8328624b34570f0bbaa1b5165e246c4f03843590f330f3122b36b88fb48839920d0c0a17d12863e0f83d8f114138f9ea18270bccf47d65b45d174159dc4833fa8792771017322e0fb069ea4180818144384f669200f27499f09e950c7ccc1e90f469251a1db4830f8c800c7841998081564e40cde4078236c78db068a018147d0c138268c22cf82722a1d299b381f19578173))))
(br 111
(br 124
(k 8 12 0x478e652050908f1e11ec4e408a7e8e2a6e0286e8a22d1d3f142ddd63c2ab323d3ac5470f60cc68c4310c0c1f69024f43f09e73eb51c187929408b1eb3496273e903150066e3ec632032ebd620c9663460036dc162a185805130fcdcd212363c85dd303a87d89fbbdb98072591454258e87b1f00ec6721ee2583fa5cca46f9f81945151881803450830739310f4c641a287dce04210733fd75310babe61cda431b7752dc4c0304da43dc10839cc1318dbe8b7b81fb191eab78b0fda5bc22f4831bf6321e11cc7e1a47ddbc3d213f305af)
(br 103
(k 7 11 0x1382b3311e66afe1062d65f276f04f5199abf84709593c38af0f862521f24208fdf2a8a6724e21150842b27312f106f7870509e66054cd1c0fecce1c17840169402c04161ccdb42fcc7f82c18db92f549c02938270f51f878827af023df9f9fd89cce941cf840ce1050313305b315e06feb0eb33e08a73296f52801cfed4cfc3d1fd284fb14cfecfcd35f6f3323)
(k 8 12 0x27b7a1e8c628c68c5f3169424bc44f28c0ca54390f463e33e067ac8b0902773891157e8d0c57a3cc427e28a56d2780696625e21f83f3058706d8f2f31f83f3305a5014323f00c331cc9c161c27014ce95667c19d28848c03f3c6d4fc50be5204d6cb2da0274ada9e1f56c2eafeba59880f07ebfa19a243dd65bdc03190671e478f821af0501d2b9a18580f90c4821312f12d4173e05b147f6862189e430f88e2b3e1093f060921be83117899dd48b4389a300a6252a7f8627308e3cfec2950d8c7f6160154a86435e005f5c38f8cf80b9f4313e7e0910efb47c221c2c136902e94fec16edfe0a5ee0f98a69471bc3ff43059f02c151f0fd1e15470438b0b05a54ff3307)))
(br 91
(br 161
(k 7 10 0xa5751ce2c2953caca51460b326e6605eb339a8bb928c45a6dc94666da27812ce53da4bdc33c9837ef17b8f4ce941c4d146564e0c9080cf5d2866396f110398b6f230dc3c9b80e0c320673e2252ba524c75d29382b33499fd82bcd45a6a3cc8b80a3700e8b4baf1160f461957)
(br 166
(k 7 11 0x272518999813991d853f1b7809c7a99d2a7c787c01ee7a02264a0cc0b710725b984301cbdc33e681e94cc1985d7803d289837132c9e854c58f44f440700e722789c58f43e40720e0f333a5038f19eaa450cc46264b8a05e732434d0860e66057138b9501d2ebc278895c15c4c75d4528895f3433071f69)
(br 146
(k 8 12 0x1b61449893c18b5b10c5fb09cfc8869ea661091f181988f8c4d854f01c4a08adcb61f6129d8756d19c660e9f4a264cc065b16f8c0f35c1cecc120d7f51642c7b809c7b9987991ec123f3e441e68799c8ed3dc714528983689cfc97f94a2727c5378c36d28df0771670ec7d05dbc1fa59f907c040fb2f51101fbe05f7f448cdc075c81d4f3a89e9309e26660f8222826393e9e41e6e1f610d7201111f69)
(k 8 13 0xba966887c9ee667800e2e9409c5abe780785dfb7dc56c6780ee28e01e940b7103d700e71034fc50467e04f8d6c130e56ca4608e2727d071f52c8f13033701e4b2f31f803b6f18fc7c096b65ee36ae87d9be6d1f19e0f8206d219f7c2eb7e055c25ab8968a11ef81743ed66fd2adf031be1e0101e1f62ecaac948aedf1f730227ea4c87d8398304c9683271064fd4509c79061f6521f3704c074ab7c6e1f6af01dbe371f6979))))
(br 86
(k 8 13 0x1315d1fbe398f9720bb881f13307c6e53402ccf04c58f1283a386211ae4dc5c9bad9488b1866e669a0c8666e2e2b91c5b0315c3d4b8b1c68e290a48e7247ef873592b8f9b838a8751d675340fdc7c5326e4d14c04cfdcdc7c4a526cc90c2ccc0cfa4d62e1985918ae0274f5e0a94f5f2b16479be3e0c6d170ab9cb7ebdac6f337c8af6b2f32be743b29c580c2c0a87dd44d333707050cc38999188408f84cc5c9f1188e862106e07f667a28e059f05ffbe0523e10707c07c51e14198f882cc88e9d434d2b)
(br 81
(k 8 15 0x49f1a2c11e4fc6e24620d729f8a1383b710073e4ed2a7ba80040c7d4469e259ddc9b89e472581608916da871e0fd8476f0605800b047d5c45ee4c4045c6e44333c8a4f111f690425a93b889f0b1e9a61c1582f980e88f446720b810e2f440623017113311c4670f6dee860de1dd41f163c6f83887070b0f426553100615c762d2c1737c1dada6bc046240e06c117113eb0da117106ed65325cffc1d7c5a47c1449c580faaf8c487b171ed1a283903118c3228fe8373d9d8304d3f71d690399d09ff1223d295c741c0e4748b2a53175b4b07404f146197bf78e838b101c77bd460747fc132280e54455997174f15)
(br 71
(k 8 11 0x863606f4faa027878afa660cdd6e487071338752888753162823631b0020089b892cdc9c4216097262a2594ae131084f6011ec1344b4b5b88be0c44c864ee42e8ffc3ea020261ee62d60c55431713b331711dbe10e948428c161cb6109199f8445c38439fa32942e23c4c8739a7331107067c65c86c66d2150250a83e1813058f19eaa050b08b0b1309d75c351c188633074fc505cf1808b60626378f8e3990f59c1983a2ca5751139376d)
(k 7 11 0x199182926438bc56c2123270420a2d8fec43be0e0577cdf4fb055c6129863e20b329a28cbcc310c68cbe0da0d1e1f4fb5b03ed1e07fcdd866627dc8129b87db7e86187dcfa94a06f0d46c651a6f1a7e861cfa87da14a328d378c7c66427676d)))))))
(br 114
(br 86
(br 166
(k 7 11 0x2dc55618e541fdca9743713013301302666025662378f03f7371325037073315016e2ab0132e1306e2602661b86606602e2560044cdcc63c04b5c1b838089928662a7e602c26ab1280b278f710188589928d8363988f172551e16721c42c6b2fa8b899883713c31018f1cc122a725288f6f52f081637ab1307332f3)
(br 146
(k 7 11 0x23d3c1f103dd4f1e620f886f1e7e61991e7262ae97980c4fec6c671e0601753318f0ccdf21bcfecdc479be4c46ea617c9be46e5327c3c40c44370a9271e21080f11c53cfecdc2b1fbfa202a7f7be0c45c1637ef93c2804f04ec1e6e0841c2e0b0957407058662e260b82e0cc05c63c3583c19c988311703c42e93071529)
(k 8 14 0x278c48f23c850a0d80fc26311edea53186e42a7a20e7144a8fd84cc78cec1718a9c0ccfe44931131240253d24cc37933907151cc6e0c46f1e238730bc112f1805c5eb80431af4780e4785878e88d203e28c614ec0d8380733578b95e161b866e67e61cc6e0dd1d362657ef8394a8f5785878a4802664ceac3718c645c25892661bc99c8374f2589838a8192a4b20cdc0383353173100f9e6258c7a47920f7c83390f77349013c1479b84b8a1c989d833ab0c45c1bca62e923306e729b93071529)))
(br 146
(k 8 14 0xa8c416ce02436188edc45c04afee26216422941885a18133105b3b7c9e1431054ae320942c02c044c722e404130b6704c2e426e15025190e47113211704aba0e26ea62616624e52012e21b2711e049293858576f90e2c50b274306c2505b88e21be102571170524a164e420a62a9c0942ca41d7131016320eb881d717081ccce4096426e168a097828f310181f54f11e3ea6203d113c3331e37d0e2420c9881c1b92858e2e10399820988b833310b5d0422e1985843330739007bc798c688f4f0c1b135cfd91e3ea6203d100e9e199be4434f9398f1bea997218a3d7216076106f571b1981b6f1707d4f43070911)
(k 8 13 0x962e01d392f54b0464c1c0045c16e20452ff3cba9bc78541401f14eca7038a80e6fad8040cbcb98dc0715291e42199e078c538a82a4b19c426ef2524e018d32a34a582ff03096721329370373907151cc9619e4b3d1bc1e2fe1322949bbc888e206e268356039984f009bc798a09b38dc943315050906272e10636a212f31cc4b01662e6724581017cd5818c8058574b3931812785086e60f3562e0b3101c190bc51cc620bf082e4310979862109bc78e639ef92c0b97c99c0b9e84c84dde49ca4098e627c5ab01b0b03a19980041cc46e3c33150549)))
(br 90
(br 146
(k 8 14 0x255d24668e174621513d424740b0c1715bae8476fd27a9c8188fd87daabf89ea1266055843a2799ed514f1fe3fea9c9f5fec1667a22205ea9a8e0750c4a159b0369e37e988694f090c4942a0669f8a6093da425cc9bf4c42b5ea03a863e204d3331c1128566418e0896cd1c9e1419b88943387d8e2389399895540787d8011333419b8490b01153170e23d27088599a0c058e8110b3325310aa9a094c425550440c555b728b9dc54a400ddf3c099da28078db7e83a429e01822aa2a07efc21bd485c25e20bcfc680fdc3c040692ae29c123a3311371f)
(br 111
(k 8 14 0x9662ae04ac84398d5f846313ec5c31ab13a9ee0f51767c736357590311c21d58181618a38d2ae7e054f3024f0a1bc665d79314d258b98735d2a98862371d6c607e70e660e6349eac7c2b21b8c7460c057d19f63cf3039acbf91a6e57d10f50fb13d6a58e9819c3f295d3d4540db41e40642e62b956151705988157b0261f233998ae7a6e4e318def2da1cc5731c11cc1731830c454fca48909e061e13c0c662a036998180b180afc2b207036221730daa30fb9fc15f4ec442e6062ac399e90c681b635779371f)
(br 121
(k 7 11 0x2583edcc2a0982a833937291565f219859693d8dcbe784690596927df03a33cf377926c1505e30e3a33086af840c7c7306c3d437c6836860e4dc2b32f21326e4cb07142c27a8a8b88d00b18d236399aca3099933036d2640521f1370b99ab009a0c27aa7e8ab69aca509039919a6e691b333f)
(k 8 12 0x7c991cc63c2264a42c9902c0c4a1f6d02e1f1129487d34cc00c5ec405c0e1453320c42e9eac0970311710fb1a57c40fa789e697511c29209b8aed201a7c5898037334a586d1487d87c3c40ef80f030962507d94cc885cc4289857df1f691b44b098b21f61cc19480e978c68de22571f3779090740ea785255104412fd105640d145c2583d55404a522f9072fef223574e1322c94d597a819cc8b83ee668e83ef3220882ff4f562205d3d5b40c242b8e67f51cc876622e8317f0b1635718e653d40db45c1d23fa0959ab08a9ea51b4c9eab2da310244f4da7333f15))))
(br 84
(br 111
(br 118
(k 7 12 0x3854018265b2c4f4ba5e6006e6fe019d9ff858e614afee61600fb03635d9da33105dcf0b001ae8598b1813cffc2e1c33c2e1c4c1f14295cc2c1885b187e3fda8b57f27e942c1ccc27bf9820e8b7bb4847a7d188f130fce41cc100c1d89b7b87b8873ffb30b311b)
(k 8 12 0x1622d715843549da46c1b06dbe41b27210a49b3100c3f6300ec5cc0f0143f4ff4d9884de2b1b091622fa53fd36376a0c4df24e6895e060a4216036264227f80c69fe66e61e23f3e086bcbd44f8788479f0789fd9f83802d797a89c730ac9c13fc1ebc0391da462367e1e2ae08b9e15051633a1f831cf8f8828589d02ca4bd4398593831aece82d198807b818fc10b7c939480e09c2e9c3102c4c7c45381dbc54171427c2dcc02cf93e62c60a42c134e3982c0a02e953e873f0733ab))
(br 146
(br 109
(k 8 15 0x9fe7e06da40d8c1d10b3f275fcc5b40eaff982253b0233e1d9284f0f98f050852147ed3f05a4111ee8c3f93268a79f33151ac0b35b093e8ff0463d4c0b15cf4836b3f3113009cfc102822db0057504c5811010299c78093307613178271c1a7804eda783ec36e7842b7ac587ed3f05a44f9d83ec0fd9d8855b4bc1037a21b61cf40f7338f01ee7a07b99c1988854f044c43f9320d348f278feccc54e40227e21f6e07b8173c4d1080f7b3054f09e3fb33018050f71b53cfc4547c09ff82834d3f0d3c14180637c8c24b11b061ee07a31e6220c338fd14f117d)
(k 8 14 0xcf1a46c0b31003d4e535a4620c43eca404dc82c5d34855de149c03d0f513b94d23c2aee0a62804cce29382789e6714634602f5489994d003a30249c294d991a46236ba013324e7102d3a3ff4d1169e31348d9c81b69003a32149c12c2a6cce2a2b6b3809dc4842c9a0283c4d8b006109feb8a4f34241b1083e0ab7c869cf016cc9d35dc744f026d231a70246c3fa787e1f98b184708f0a9e7e0493cca689d4f3183171698631e04974269f320c49d86091b6d13c050140407323349c6ddc1281409b8e64369f8a094ec17fce4ec3d0f77f310b33))
(br 121
(k 8 12 0x747e09a3f07150501d4d6f9156667f2a0a5021163c171413e3e0ef601d352dcdac1e49c149daacfcab134cc1714108e89b5633730b18a0f5015297b79270014d0129a72d2135a6ac04ff13c52fc067e64cc5d0cc13c580e6672264cc2ff0313c58f01c54159c01115820606c1c7c4199ac40167245033399012660ee6012660e2a03351b381cc8663603c02058f27838331b5d01b671981f5671987cd1a2514278184ccf99854038f0513c56d)
(br 91
(k 7 12 0xf02bf264421c87c1dcc08ca9b4071f69003a39f8033fbf33833072e84db7140307806059983b988a2f91f8476080e962219b6818076d1f693b12c479c8da3e0e04c0433d706603c79c8d78f00fb619d18f889b3835e3c1c4db71404d9d3453a6d580e66af01c2b89c59b47da41409a789307011af072f54b1344e1981c1fe169d34159c330fe2f733076d15)
(k 8 12 0x13c6d1b53c0e899d29d0e9ca58380ab6b380198858e84f971b63c0b13c546d8f130e92f5210d2d6a7110cf8b1e14e9e962687b8a9c86d691f07051861506ceb31056d2945fa7f01e6189e29cc132390a5203313b0b0da66006634e01803b1539798285d583142e661409b1782c7a204f145731291cd1e130110b8f7d0306d3f101b98f8ae09b3a721304e2d2cda2a2692a6636c7842ac859b4946d1513495330fe0b11af17e1601b6c784d4b368a9c986368d86d4f1af3e47e28595cbcc36a7b0c1b5753131ec0b9513a661b6d1f05073f)))))
(k 8 11 0x19f8c67172700609949b80fb42a385b3729013079903671101f6b00c526e0e7e096060a52cf5162e0dd3c14e5f27222960e0cfc6172702e4da641cdc018b8720ece221213c39470093914e8e27169602206721f37073f15009a5264be499213f0624e1fc127ea0f51487c845c4c9320f5852f50c47ea0fb19c3d40907d9487c15094c6149c0e2630b3203e155b4fb00f5338599073f4d2b))))))
(br 159
(br 126
(br 145
(br 181
(k 7 13 0x1147a090d025965f721b04b93c422f5dcb588869362401fb7fb3f12127ea8571200ba64e4f03e49a7ac7b83e49304dfec55d33f1218b112f62ee7aafc8021d80754b98b2fd09e12049d823c59c80ca8b1010ee24026d67e2424fd55fb17)
(k 8 13 0x75554d17862661c84c0131055c18b89170622e1523fd62a434238f916eb0858d56e4318697d8bc48ab002ba2f16559560149d862f162606c4efb58308bec349b1207f624610c21b125f62e1899809998a9178955d701dae9981713c24cc4e2c7709ba800de4c155c300d533b471789df1908a36189987309ba836625e11d3e40289170626623a245c6433175122ed61746204899995211ce42fd5dd301ee3787c80b1ee4225c253c4c1cc86e44b9d9cf06245e2e54311e41850de5ae24ee0c444cc04dd5e4313303bd54b8dc4a680349c32d60351cee244f0f6a65d4731172b))
(br 165
(k 7 12 0x136dc7412d3476c4790fc55433178180e9cca82b982544d66dc960969ea730ace4b7137934c592f30967e316ab1a1cccc32256dc4c4983f7197fd310be821d3032b20b23fa323f65e606564340f703a221cd7565fc3f12127c5aa818d36b2491a5f94b1a668a59c89e272a0a07bc759030f6b23da981d1fca77f6e4b953902a4b1d5d4717)
(br 140
(k 7 12 0x332a813e2c75132a2fc7421cbc4a58289e087863a966b05b4b1d15624647c12c172c259fcf945e208635cd24bc22c84e44bb300825c987d84b3f3619f8aa92a026ff7c0340f13f10ff8fb81a1993eb05f1a0983d658d540c0eef866722c43ba64f130ec2a978902237aff53ec06bd80c5fbd646b19f883f78d08dfa5828278c8f673490f0fc401f5832c71ae513fe764f5b4b1f17)
(br 155
(k 7 12 0x2aa2c4c2e8569ee1f7470fcf0031dab03af25601e125e929e16af204d472a8c8e8550d0da4e9ba80d1c958498d5500f707da486fe396cb23fe32aa060e8431d1906c67a68e958cf5d49470f134034366147191d034470f01aea1b5d498977)
(k 8 13 0x2b7706b5d17075de2c278b898090d192ee091b0f1dc471706b051966b05cf1d07625841ea2c33124230cc34b043c30512d1f2c74458b9de246c0887d88ab21ae1414c335966c32b0210fb59191f10c430fb0f56d1c353447045a5a3e5809470d097a67b551d08e1a664b954e71203697965e0783e5fb5485f455f94a81ee0198cec2e9dafbf7847d513df46d2c1dc48e61e0197c41f16d1d8d7e972e0562410b987810eaafd9de5fa96f612cec1e12c3ec19064108cd79a7c8341f887b89786198b03550bf4bf20747dc3c2b0a6326b0d8902a1f747b9c9745b558b47d31793)))))
(br 120
(br 106
(k 7 12 0x2386e0121e0e1983fa29e5607d2c04f3f473364827c88e27e17ccde88fe695cf9c88d3701f6152232a2552c56b7a2721a22ea911bf4701e07b2438cfd8e29e2b672563ede0188e1a01a3f207e4cd726e06c903ec0d0347e30913fb8f8a59ca1f61c4e4022467fccda5b35b1f3b)
(k 8 12 0x1dc46edfe7d0300e01dac331e6061a0340b9b88818672d80c3401c0e6cfa228fc601807be01a58647c0701b97d9983a3823bd838f9f81f090332e0628e0768fc20623962e338fc12a72228f960e2a238fc09019095b470d021091d448f88e04253b904812066e0a80ccce684a386831c24640fb2721097aa8b066243b5304868f8b801a79223e048689e1b06cfe7ce40f890842da38684b21034b68e4f1f3b072b))
(br 114
(k 8 15 0x1cec159500749c5092b203f1d7bc80ec5344dc0717e72254e57c40e4b711b8320cb881c8399ea7a26e7e76628a8072c834dc62928e2ac655e0340763d137019714707dd7e6e27b14064fc1bbf5e01c4c5f89ac9bbc8482de145c64c5471502e579d82e0bac8c9f8073b0d032433157c2a4818310318a42b8f2e486489e660f8af20de1e1f61884c2e0446b9f3901103d13b073307111068bdc9b95827958380ac5c0f3e0b81e14ccc40912f925a892dea13d244f2bb33307c50b91704d999c0097d84b17b901f24adc40c672e3720125f21f1070887117b902e8206f2f3073f33abbf3705)
(br 102
(br 186
(br 90
(k 6 9 0x4a4ab809332c40c55ebf54af8949170e6d544a4b6875c312c592183b6b12e21be6f8ff8a8421f6f2024bfc9ea31d647fd57141f3777)
(br 117
(k 6 8 0x1705d4cc10da1caf01cbdc0fc3f582855841babc1caf174902a1bc509617564870e1b1f7177)
(k 8 12 0x2e075315e370a833592b073f1d4bc0b23fe6e660ccb9d35921b8bb877d304f2f1d63aefa6ea3b878e204bbe6827999b83709af04f2f3b9b8adc41c3ccaf0cd5e2cc383e17d78fb8ff85987579f88af592ba18565d0aecc6d15c3abc3ce14609827fa3710dc22190857372fafef03fd6c116bd6c13fd1babc6c038867e0447dc87d6b21f4bfc7d590fad8278983d64555b390625e0a87d3e14368dcbcc1c6e4447dc99e74fd87610d373056c69f6601c3ef1401cac97661b55c259fe856c6b61f6e219a2f72009672f33f1319a60980431d8e3cf4c3cc37e942e0e5e6b6666e2d8bc4957af3b)))
(br 198
(k 8 14 0x1cc4cc3ec96136e497c14f1e43be98720e663b89ebe26685910cbfdd59aefa6890567fa10cad341f1403958790fb090ac7b7933096f372e2092660bdc95854c51c11d7c41c04a7898b625acc7e25fa16d2e9c2b3ca1a680487e2e967615d2de6bc258fcec3c8c9b5dc5e10d2cf2043094f1390b6436fdb34f2b711f059a383e28cd7719c0e132e176cc2f352895e74d638771f7670f31b477d701fb8a56959f1f109608886df2676662886338ffb8938621592c5f6179b47c5c61c66bb8247e2f4db9055c5870446631024578a9a2a05e2201fa5deae10f0c1d578b4b01c258b81d8403a584b583f1706fe9570749af05)
(k 8 14 0x1be660ed3ee4151d83b689b97843890cd44aff8327a4e08a1d28191102a8a9a05515bfc27ccb82a8b4b1e6086ffedea3709539330eee53744ac1dd2877894509a560bd346fa207772154d00e76674a5739e347054453b02f4b210329edf61f9084b2b3a54d02f4b3baf01f94b032b2b33345e604a789ca795b88f8b20567289170384d3b178ae7b790390797fbb81caf142f12de421e8964adc51c4f1b41fa1a5a680ecfcf2ae922faf096f22f00e21a59d95b88f89987268716d0e2865609c279f5432bb78b931629c5845c8075333316284bb90fb8cf9c8e238d99325c87d0d34ecc506d436100e86eeb9718905e7)))
(k 8 15 0x2cbc81731031172b2701731333f471dc7e7913d4e663cd787e7915b88f82b03905c4711b0779f8501356113b3302b7727e1476663b866560f816cc225a25622158f87db89fe98a01f147666558cd660fb716304412c3f26d12cfdcedc47c429884f1f71058703e17ec2420a0f5e126ac199c956e2067bf2ef23c8e4dddc2dd58af170c6acbd61457b545c0f13ec599f19ab3320fe473f359e10feb38e2e6609f4e086f2b3326615c2baa334bcec5322f567e0259dd58484b1749af1e4dc076d5771d4b1842f12e23e0e23a66998480fb88e8ccac440246d240a98818a4d59b8b82a5d02a9e2662878174931336d1903)))))
(br 165
(br 126
(br 166
(br 97
(br 209
(k 8 13 0x1673e4aacc8c11846268d4f900f771136f509b4fb6391d98183b9507f4fe2008992a4b0a0471c23cb438187e67f10044c5d2515e2e23032f32542aac88c0d8c7fc131197425806cc8703b965ff392844e574414d09c4ba08ecdf40d0c25d98068f0044381a5d9be82a5c6bc0d54fc4733d8e61d8b0e746662ad8c39b1d18cdf40f71283a1fa388089825b31cc7c44b3987c835b1d18cc5d76fc43d5866230467e611b897fe5869b5bd8aa761d131748759bf9852873f323da807bb8d98a4598703e7)
(k 8 14 0x12c26ca90e963a4a9d80f894e98531e1bd5c433298500c04435561090c8dc7447133b30e37eba23f54d50bf47b9eabf889b3e7965faff84bd99f88528fbfb5390b30223fe9f2e2f60822e6171bf13011cc01d5accbfc0271623d101a18e7cf2a10dc421b8d9966c6af1668ec722cba869b7e1288f23acf1cbecb33450c9504bcf673e9a199cefe626d5acd540f03c3ddcc01ad6416f3a90226b5ff1aea5841fcca8ba0208d4a9b8bdac84fc3d583dc08d3e79caf5981a5873558189bcf2a7384f96d9af9dffc0f728443112fb1287e843f3a9924cdec26d8c8f4fd8b05f6c608d7859e5cfa6a7c833af0cd34048f319ec11332cc33715d29bf8d))
(k 8 15 0x1b19875340ea08e2665e045645fdb863b510a7d97e231a2300cbf2915e22b257c688f3f42108cc8232ed0801b347004bdbf45c138bee2408d3ff7127334d276ac59809431a11c444780a7e88c2307ad7f8ff8a18d5f90473f9796b9a62eb88084710b18424eaf8d5315e0650aa5748e176dc5d710159176b0ec319095e222e05dec114110e22665e0bdec11334d0675607421891f53195e10b1818cc462ed6022661d4d076ac08ac4d3085ccfcce450bd8ec4c27a68e8bc5ca8278ea6aac9d0772cbc230db3f18f322d3c6341ee374d9eabf21191a072a25174b027d8e6c874627cbfc4f03879d28caf1798e602739fce1e34bc5f0c36a22e3486bc2f0367c0dc7a31749))
(br 178
(br 103
(br 192
(k 7 12 0xeccc05c5b6d11ec078c581e23f331f70267ee5d06b135ae8c580f1410d807b93b58699c7b8017b4f75903dc7b1980809bf98c95c68004642efc018065e69f21dc58075c3880bdf28713b17b8960cca8e2950ed2d3e43f7161ec3ca425c6897a22580b033b710123)
(k 8 14 0x10a03d640c4fbd84ac7b91b780ca7b819ef5ac7b91b18462367cc6fcb11b1726f70a699a61d8b03f9017133bf3948d6305256950d76e712f71c42ccc4dca9642dee4e2fe626cfc6810cac9f286f1d2c64c462c5784f9cb199f30969f20ff97fe558c3da98bff2ade47a272052472a37bd8566b9182b8d388591f71ff2cdbc8d937b8511a561dca9ae24e34ac0e9c8ee562c0e2c71629952301ff4f70bec7de54e5d30f2a64f11fcb8bde8846344dea320fc8dcb5e2bd643f231ff1f70958f90ffcf8639f9a29f3191f72363165cb26062611a5666072e8d0ca8525f95c6bdb586ba50c77e851ca0acbee35ac7dfac33539d06f5f12dae4c4b191d5d))
(k 7 13 0x561782c14ced0e8802d3d57dc7dca11fdbf5d0161ee2b02c079c11d0a082b5d0161f10feaedf8ba23e705eba4f0a6840eaea2caf230bd19b01b630ac7d68401a323f95ced0ae846e997fd8ce5068193aba20829e7190826129948d9185c48490ed3dc1da7c9ff4148e8ed3c47dc4a161e0681d95a099800a99ce76660087636309aee73b41230b07f2359d99a683346e5811410b2f71))
(br 172
(br 194
(k 7 11 0x27a86547102ed611a17b18d263d956a61389a3ee4db1859f883985eb9420ba854c330b7b02e1d9b08caa7ec582f0cb11171ec5e65e07260192c931569f6d60bc0ccc07dabcbcc1993117b3f14f9073508a1d56b1425e6285fdd7dca1d51119bd9f8948678eb180e8bc79f2c5c0f70b9080cca72c3ee7e222022f6333f14d2b)
(k 8 12 0xe210866329f17e7135cfc6043664e19ac8e72713fceb22e112c78e9a528fc4443ec0cae8d31705bd8059f8bd975bfc25535cc3fac8490fbd3170fc4e5e70b0f0c61f6fa0c7537281efae166605d583b6b053d32cbd8ac9c2679c54ac9f8bd9080cc3dd4cc2b2162ee2520327e20cc98b8661ad66a4f205e6c2259951e58e1f8a4c79c75972b7f86601ad6162ba93c8111717cac7cb882d71d32b22e0a71dca14ac8583ee0328bd31793117d093d71101ee1639a4f28337b03a2e07b859280b7b730610b7b71590f03))
(br 176
(k 8 13 0x1cd645c57f287371590b3d819730e61373acb8ca8f6395ef4c960f746490fc413d32c8c8b868bd92d0c91bf1a28668dfac85c4809ac859ec0b89ca87803c6fc2ccc02dec4c72bdc492a662e03c4b2162c8bd5b8948660cdc53435c4807bac99b8859a208f4c718fb72789a268fb8fc437fdb833131c574a6fdceb22e56152497341448d65f36a87b7f1ef0a666148ac8d7fc05bdda8b8950be7cd8c178016f5148be8829951587db789dab0e2bee07b985a18522f0bdfc4731596e4f12dc3eca566fd74b71edc438e09eefdc02008a98b9f8e99a32a05c2efca4388583238908b8c29a562612c9e59010b2420b2be78d)
(k 8 12 0x87e711632089261d0c2ce7658b81924858b2210d6422fce5219866097421f2a99dab0118b0fd8c3f0baa695197fd31ce7fa32c464e3c0c9f88297f508c23d319e70a423b34ab1908e639ae91a46afca552e845c394bfc6446a5d98468d043c719e5084433fd395666397f8ca7d9fb824794652421d17ca323a00296cf05f287ca32473631d0ce53fd07f3097fa18e51d198fbc380eeba352c22c750f9464440ffc38710f0fb5901ef7e35c11399c6fc053f4a9066e2022fc3dc33710f5901d19cb108324943e5290b03)))))
(br 120
(k 8 14 0xfa0e0753a0f72e241c01eb2951db7258220ec3c4b3d87744a72c5c54293e81d444f72e24474790c3f2502991670886d3b1208311034aa1be8387d0d172aa186e5f4447b116a60186da80d39b9811a3c6688bcc35e5a7ca2c441a8e0a8ce6bb91acb36a1b9728f709025f3a22fcbe44f1a12ed5f54cb92e4442ac69f447d127cb2917a10342e148253d2347129390ed1e1d99be8381a108544e522e6e066e289850681db8999f84e879c4fc30b8a24341c0c29a19852701980b8b454c345d1cac0463471370303d39d1066bf0a018e7744ae367cfc17003a27217c852f34f900e58008fab082edece222d813cfac96cac351c05c472c0167812f)
(br 114
(br 192
(k 7 12 0x30868fc0c590af6e4b2902514ac8587f5195c8cc5c43198395bc9964685e840f22e3227291e43524850bea16133b4680e0b35e55c405ebc1719492bc2580949dab8fcc2dd241ce201d255c3c4fd1c1cc2c9c158b8863f3085b88611d8580b278f0ac946c1f9c81f9c8bb7807d73b3305)
(br 186
(k 7 12 0x4d13b09e2e1505c85e2c4d081fcf992ac7a2104fc1aae0ec1c3d251c1488e44e98382919a17b0574359950c7122903f172b8fb81f8b94b1e89bbc8661f702b121a21ff2fbb33b6325447b0d9a182892791428257849813f19f12415473c8cc285712ba5c82d9b9d9f859a5ad46c1fd58cd087e0bf086eb223d0c1850f44ff433370cc6444ac005433b071b1989b8519497d)
(br 204
(k 7 11 0xb899b7e888c68032a666e2564495ce296558329ee0ac495ce276526e23e8405866840c8b81aae92724788f59497d81017a18500e7607f5e0e2a0239713422601636ae078b8075701c5c9606c7a483b171503f71917a13947)
(br 198
(k 8 14 0x6f4495c172b95815190febc491c4bcc7fc190d1177901917799f37b1ec7fdbc111e464658593a1a380c9bc5c09d0de51eae930202e0085dcb88de0581d0c6c03c587dc07430271ff2f30223f1ff1f79f07e2e0fd241dbccc1481028a1810cc14fc424abaac3f2485a184957286ac1523d1c250503ede45dbd7450a24aef615c2e325602ef7420328d0ff8fb9bc5c79574947055bacbec0e6f02c22867fb660824bae521c4b23fe7908e972fbb327051311e47a4c08113fad98d7388592c2185959380d4981057d)
(k 7 10 0x380b0c9c8597b7d238058c92c2b87e312266ef20dde4104dde44d84a684ab02e4fc605c9c348e478dc2b9c834c9c5cdc4de4a5242cca8a421a0c441700e8622b200e173713086ae173929792b)))))
(br 102
(br 186
(br 152
(k 7 12 0x438f0170f720581cfc0ba998441a99843b2d54c43618707097060bb9a102c423f70855075916c865cb088958218331ed486a31990e331710c39a7e8338f34d3f75c4787bac80c93ecfdc2a87bac8c2539e6149fade3858a3435749)
(k 8 13 0xb7120eebd5c0095b88b6d118624490169232056c68d5c070f000bf8a98b6c256e28e0b3b6d11703ab205dbfede240c8542783adebec43aae1b863b9032c23f432b7179255122b8f4af51ad47d58457c295f3e63ee6309e38b0d980e6d4495eaf2a8608602e238d788021f22e424abd7808bdf82836a49e40a190b2432da4c4a7e8661c43ccfd55e3889f20a5e602d250c2f1bfd1d6e1436a491e5e0178f3db38db873d138acbc8162b8fe8ae1e2608ba38af1f729c1102ccc3cd3a1f25a8b82dfae8b7571a32a2b19e1ed1bf590422f590bc154957472cc179c20d5279533083b0b2f71005d2ada485b9d4197878e7d716b02af590555))
(br 198
(k 8 14 0xb2d1176242cb3c9e26e7710498938876aef252112f23cb0972270f5a10fada3ca3d5d240ed3e110b36b895cbe04164cd2439d667c23a2174ae2400e5e6610f6c27f22656e203286922f574710e0e21c1edc5d4f204717f12ff881a3001393ec58f61c1d0c6d2681387fc05c4f44d5889a16170276b8f3717b07e9b4f721590e2b53134952c8461cbc269582cfc9412bd974072684d3d519fe8456408955ecbb6e2a0f40700f525ff0b7b6107a165e2185da55749af0db664d2989a07c4ec2cfc73a3ce7271469fa8f6d0ec2e64225e05f69e160ef1c5c52a18bc1fa1cbcc4f43c707493305)
(br 192
(k 8 12 0x1b49cc73e36a1ac84e095643c139845eb2e2aa05943d11259e3b57792902f9f590bc2b0bcb96b20ccd667f446101d262409455643c0ec2cbc1f110f440673e02a661592b710bc01d06f28f4318b462a92ae8e2584b2a369341368c7c42b36a7ecc858c3985b49a860946c31ced1abdb87bb90fc3f99219983f4c90ccc1c36a187eaf6bae3087e2e5ed85ac199f8660f34e979842c09e94bc17b1a1e7c86561989d4a871cc0e8657495905)
(k 8 13 0x1f419bef18830f5905fee310742b34a41aa5c44187d878b213a1c0b633305c1772faaa054153b892b9c4a17d2a9480048320e3cda29e226e2560178b15e1026e2268a3131f5892b6138c57e105cad2427d94a0fb87e38b80c8aa4ab9f8d11714a56e20aab97a382b9ca591e47b09721eb420dafa28cfa0fc3c62b9745720db5f4572e841e3b695df7863c002724e2e224ae720e1ea921463d088b9c46357392f81))))
(br 186
(br 84
(k 8 13 0x1c4ff41cac4403ab9f81e8901c1933710039f8d83bcf0b49044755de4185b61caf2ae1e544f13d2401428ed12c3662bc1c71af103cccf08b087cdf8281491ada16921b52557422acfc2b11471030a13f566542c80788cacb9a48af437e6095bc8490dc387fd661987f4010730b7f6d8443cca19d0f9bf055d0558c9fac8ae1247eaf7e7b2905749196d0e2165f70af07573f4710f1a234abb70ee2caec6125b5570e5fe27a36cc179c1f8580ca4d58fb8072b07f9d07a10ff3a0b6163f2919490f90ac1642c1921730950b5ac383a4d4821d1e0b6a1107617d)
(k 8 12 0xb8fa16660585eac07444da6107b59db15f44fc5c5430948448d1ec540277ef25559b56d3381615d4e7421e35b4574ba14c73f9e8da7ea7e2f57420222e2a088e70b7f0a8e87e148583ee4f2745c44ccac571cdde2165589b0b918511c14bce635747d108d4fb1ce7d8e2e73abac9f81747d89e1b519eac5c07d6fb57ab0b9102de3be8580cc2df71c5cab573f290ae1613d45c166e3141e55c685857bf795d15f9c0587819b9866910b878d556d49))
(k 7 10 0xb2550059277f599172b551a2860719ff68a1dfac8daab04d255de4a42b0661c4cc5cac9c24bc82e560cc19cc8b9593948161d8b819aca7c5c0f6bc5c16ae92268afdea2b8a664a159ab3f47))))))
(br 171
(br 126
(br 154
(k 8 15 0x8999e471268179304616449df9a2ee272112f64a27e282f260469603ec512f62e18c5d560a64e3fa4616e366421ee5c1e16c3d1c0ccfc65f943da69be52f24984977c5017fc78785833e52b71390a40b22b7e5cfa07a38298508f9c4bd105345161249c424ddf0449a56f3663638893df135270a6284b8bc4b8a4c3ed740581405e6a29124a9a0d9371400b3ff1fb970f122c84173aa68410bab0179a5ee2389120d52f2f7cbcd17937b042ab17b885f260594a8a1ac0bbfb9ff22695c5356c3cb881b975f112e9fe2b66816718bd32cc4d6fb5924570605c16f62b133355)
(k 8 14 0xd6049542c4b068858792ecc04330ff8bfc0b27d823cc0c2c8d8c0fc89923030babb3d77150828471704717390d1dc6bc48cd5e0ad1e4c5c0c20c0c562e3bc484492e195eee0c683120672a322bcd17455515039dee2557942bf3c3c14458793c05b8a4c84830f7067e2aaa11f12602e32e20f6222f26fa07d33be11558324ce3ca06e6224897147050bed7a9dc0c232fc94d1c38d58475b776bdf224e201a868e07ef3404076251d6dddeca101e27b18187c44700c150c5523adbba485506d1ccc38ad886f2554d2bc5))
(br 120
(br 106
(k 7 11 0x2078d0b922380c710a8917bc9e3054173a8e39a0725e4c2e58458100f8c0260456159c19e15c453c287c541164794a705c8bcb0a26c1c10b881b915b0b73e2389f8c29c92285b31fc92b00c992d806225fe0b723ca07b7c0fb458101f70d5b034ce1f68e0fc809154503e337)
(br 109
(k 7 12 0x33414e68e8222f961f5d47d43a1038b79b2cd7362191006fa50ca9ac55670fa06106fa07c63884ca4dc447d3383e818a5c4231ac3fb990317370d090fad61196c712904672034cc23097d03373f0333e866090d47c513c89007a61e8e2a08c3890c89487f240e2465b8f3030e24216d1c378c1c48644713f29372b)
(k 7 11 0x24092147329670e27b2e9581a06ae848e942508fa942f650aec480dd1c3ee27e5381a1e0ce23320dcd09334d0034b0343dcc08c2396979213283267340c44239183c01979e6869b81089ca46f81869b82321086cf24ac14b980311012b661448687f44dc824a4de84290f86e279c86829cb55030c19497a82b5b0d0b119cd3083f5191af368e30824d34183cb11031517)))
(br 114
(br 166
(k 8 14 0x9e6c2209c44bcc2564b788b20b88cc3662992cb712743b3011b3c92912c3f28f04a8f6f1f50f5c25d9e4c0807fc1c272a6e1c5043634c266e660227c8cbb5b3011b3ab0ccbccb92ced556c63fe07e604715084b8b6687ae063140c0073fd09973325f14093eb8d98367181026060cc7c41084d5d98071e6e02e6e714102c078490e3c6c0785829371732da60f7101ee38848583998080cf3c3ca44bb300b1b4b06d2425b8b0c0e4df8629397f8026928f8a5f625b31c401d8cbfc01d24388f88265f6168e17d8330703c24ff65ecf175c0ac7fb2e521980dc7acbb88130902c122b3fd007212b25c5b3c9e7)
(br 190
(k 8 12 0x2befd03ca126bc07331517e12ad858f638df9c803dfe5ef82ec1abbc83f601eba010bbf1c5062eadbda3e28284acf23ff060fc8263cc18ff8181f62be5ce41f10feac25b89c857e88b82585d7ab898083883ba80f120181b668a5089c1df80247c64457285bfc9f2c5617d81e167e2bc2aae34e5c1fd78652c5c05c1623f34752c25c4e42257cc4b1f99732c3d156cdc1024e9603efcbfe53f03907d32b711244885e78710ba7af05ccc05b899ef261007dfc8858912f910317c2960583eef2561201e45240f01ce20f470c6ae0b8c36357bf793f1bc9)
(br 198
(k 6 10 0x38a8430b0382757791f40c03e7c080d4d8240efa2bc2c07097100e12ae8f8a2fe440456d7f0207d9c75fca2fe06fde7c465a38454981b3c9)
(br 206
(k 7 11 0x1f78a1678afa06142f62bcfc2c5749c5472bcc559df83ec0bdecdce0942c3ec9c4b85d7f28b302ebefde724cf0bf1b4b24e48070950b9854a10a892bfc9450a10705dfa8377c08722164b09136160d497d81)
(k 8 14 0x712b866fabfbc75b00e1e69163370302bad9f97e5b03374700fa7ef7fae639f4aeb66e0600cdc0381e293d1cbf019c2b7020dd1c0fb8e6f09e165c082bb307de1bf073c31f02b6648ac3ec2dc08b62d87d8b71e6e06225fe0dd1e62fcdf7c0c373cb851c2705f86040701f2c559b80c4b81a115e16efcdd1c0641e203b7f086fe12ff06dfc093e61563ee6f7e12e050c0c2438b79e437032b110255c43c43e83a6c4ac79efb19b818afc51ca07a283e3bf7e6e00eae0395e161971c5031808f8df82e575b3753473fd1)))))
(br 102
(br 204
(br 160
(k 8 13 0x5e3cc1bc7e4fdcbfed1df08abffc61147c4572f15cfc04e398edfe22845259389d2958a52b978fc57a20cc1c07affa288a1349e24ae198b89f1a388338cbef1c294ae5fa229e3cbfc6787c51e0fc672df8123c6ff09914fbc62bdbee2452bd5c71578e31e1322809e387defb7f91e117d2ff1fcc5e6112716ff3e979c38332f08832af4a2445cc3864ae94ae0246c091900306d333bfb114715712c264534f7dbfc177d2f3c70af574f01c7d3f10e25f9a2e4aefb1c79818af5700e92772e42ac312066dfe5e6259f8b8031507e53ff2e0f450571f13fdf29)
(k 7 11 0xcc08aaa56254d03f2917331f0951c064e5dc4b022a056e21b43ec06faaa14b3c031c40238e9c7ae82b80c7ef8da17f807016d8f7d810ee0cc0e134ae21c5849209d25de240246c33c23f5747c5))
(br 186
(k 8 11 0x2216578150819e3ddc3ce38a1f438e9e681e5caf3ea58ae1713371f4af15112ce0147dd3247bea7ee28c625854337d05c4c57df3f10fa226fee3f1cb9064240f1331105f5eaf7e6fae2bd1436b885f67d33731f45d71c507db30fce395c2bb1cf98e12b845f457df3f10fa1f6fee3f1c198b833450f1110255eaf7e6f061b895370506e3ee06e7e2e71f902cc8445c0de3e44420c7dc0599c518cdd3f5c4af18caf3f137574f)
(k 8 13 0x95342ce5c03ebc099be8282589117022e039de0c9e2a03f402038260e04134ac7c403a0dbf417c18f8b88072b8908b1b0ca1aba381303e21fa97073325d3c2be2c4c0e020b8a08371c54725433d70503e999fba38b34f0507d82b470293852255344dd7054fd015b8e2a39bed7051f1990714193dcc7c0fdc4fb8a628f8a3838cffa698b6626a782a1802574f78a8e0b3d7710bc735ee63e0557e7)))
(k 8 14 0x398aba70a554541c4cd568e124668f0a1581e830ad6d1cf2538a157022a5c75d420a0130e0e13c1ccdcc0f092ef5e2a0281583a38e31223e048e1e0791fae17fa7829c829770daee1e15b8ae852148797e2cd7df5c9e0a262a47e455d4b8833d71588f13495f77dc504b07f28448b8cdc50306e605ca55e399ca8b0205e249454055b5dc11c3ec2c0a94bb879f42ea0c1b0f3315691729484475c71455afcab1f7110ccea4b448309fe04f31e68a0b88ab657024afa226da55b942fc3c42e8adf8300a8be63ec7e605661677ea3fa610545dbfc8adf5b29371903)))))
(br 161
(br 102
(k 8 16 0x229980693112bc14019291257c54708f0fc81928f82f9314316778517e728f03810cc2e73066ee3a04aebd613f3df122e0cb7c4ba91bc5e8e74a104b81115182e66973909b702f0a3b85cb4570245c6405b8a3fe934702faa05e7103bef249a05fe409a8e3fe9f2158179e3c76c2d0db0a024640cbcc5184a189b7e0122e3267931106de72fb40934158bc98f840a7ddc3c81052f8732d0e7271fd048c8b99ac80fce95c2d24c4d18815f2b84902ee063d1a481232526607b1fd11e74b41233264e826045e0c05c667fc1f9031594e4997db7c7c0b8092b4d97112324a09dd317d10245e158bd2c991257c54702e8f2713a2f4219e3c19035707257492f815b)
(k 8 14 0x314b40b45d1c324ac5c7e4c2b10a5f2605c4422ea9988f2603d770f0b99b18171798ffa4cc522eac28498b9ffdfcab1788baa67ce1168cc57713a3f93313e64c5d6cb55423334960be4d14269c55928938a0122f02c52304492cea6b14b4088227a0adfe7624449468a8e1491223022f27421995602141677736e28daa73357a18290b5078cfac96d8d32661268c1d77af2d022cc8b9481d77af0595545285b4490e82cef9087843e5066923a8eaca2bbe29ce2fd0fc91c508fc91554941473ba616ce52c28e74e4e14189a181191cc96026159c209bfc209fac4a7409191109695552d179303))
(br 163
(k 8 14 0x5094bc95ec900d0f3305bf014479e47c333882868f20b21aa1791f19e7498290501f9571499082cc792c7c71050d508aa069b58bc98c6f2aa52c92847c3ec3882805431d49d9107c9080b339e3c808218d1e44d8d0555316879c0e39e42017900238869127121792912643921480594b1b8838bc86a85340d1a692035e0b7e5a20c0642cb45fa0900306ef2e3c80297a300293a6066fc00a49687a0ca4cc078369f897fc68c81fc3ec5a1e16c4df913bef2033770f911a4bee28d35303424559688705fab2c65a160fe090b03e9e2e5a7719df035b405c65dc231786b8307998634f70647dc5cb655c403eccaca3654965a2e2f9303)
(br 166
(k 7 12 0xcc156cf470342015c78acc28c72fc8e33f0a3e2665f80171033c708dfc0c282971e78f2fd0a224946c44c2a6d0868850912992660330b8f2b040c285d3e4b8918450b05c92068442ca432ccc46024b017ab034cdadedc4711083fe26f3aa8253f3388de487b4da12d)
(k 8 15 0x927851695485472b710960499fc8486a5c2c7c095e02b1c8d95425c4b40f95c992703920170bca05bbe0195b8bc8063e8bfd2471df05a0d850195a38449495849ab08bae225bff7ddc493bc29562f5290ac442349faef5607da4b681819ad958fa178adc45b89030d498ee3b81a8402475dc71ab156e2d7be22685ec51a283c4f50d58a3a906e842de3822b1865565fe727d0377490b666109363a3339c51e3ad86bb80de9c4aa534acb5541797f8940bfeae92778f5b2848d260da360d8c8ce16dc412da1aee275b5462759c9d6dd304baf1342045ab912907e45acfac97f1a46ad889a10b6323686da1780b896d0d490381c5))))))))))
(br 145
(br 119
(br 156
(br 179
(br 112
(br 170
(k 7 12 0x2c4f42358a9cca861445e61fe196fc1fe6d0f337c890a430f43d407f8899e4408a291b086f4b1225e044bd5843fc6f0e29d0c19d0cd4bcc91246fcda370f303d467258dc8c6d33c8b0867911ea9dbe8c1e8bccd4a76f04d846fd714ede5ab08fd8915b01b680361371dcc258985443fd04171b6d448b68030f44db4911f0ff51122a6218865fc8879879910ff5131c2f543610b63)
(k 8 12 0x59e30432f58716adac6dea2791e264535107c601161e3313c898a361393706fa305fcec6dea39807ecf63cc40b253910af6aa6aca1ecd4419b90a35a14b529c47463f7c62190b2e9ea6a260610b1ff87016eb7f10e167ee6b99cda226a01ea6a7a144ce1eac21462e7e466e720a14c9ea6141bd93e910ff194554110c6d91636f5044059398d0c1867c9cc6dfb8fd184437fbca81ef62c87fb7b8673d18d0cff4d403d4d54e633d01ebde887b09b8110ffc884f9ad382f0ff0ab22171fadfa18cf455a74fb17ee1f13524406631ff950619f3d37871f))
(br 106
(br 104
(k 7 11 0x1c219745be47f17b89cfd453a78226253c0c2812458d87a8d209836974f3ec23ac3d475eaa2e7c39cfd185ea29efdd73e0cb7efe0780f0f7d5eb0f5413d133460c614f60484e171602d2e9d840f50cbaa4c9a97981eac232905bcf64c0de5a97ba947ecc9c194c25ee3f260bc42c531101fe7a826ad184beb0bcc6cb7db7df8fea5e209e14289e9c8de615b2f71b8191)
(br 94
(k 7 11 0x1463572cf465878b08d205ee3eaf6696111b96663d2d18405a9d861c530799042fea9e9872e4c0bdfa45604e5e2e92f707d7042f3eb0b870a7265f92c1ff0397222061481cb07a0dc8c087f816f87451c1af48f9b86a372b6f)
(k 8 14 0x1d6488a70ec8b7db18fcff837c0c28deca3f210e2e3e65194c4474f06f4b8503fc7e07442468c2c07e440187e46fcebfce1b75f01ec2134ab62064403d49d238207ab18f863870504e49c88583fcb407e6e1e60a32f540167e20f333a303c4f58cb53ee34308419ec08dc6f2c0dddc7e3e1e22d4142b123af2a3ec63197f4dedb184dc06f6f2cdf0a03139cb370532db66583c5fccb07fb796842c5a596e553987f8ac0f1371f8d0e95f07c2d8c122d7e91f633f0810ff07cac6dbc0f9a83e166d0f1599f03d4878508f0a42cf938ca02a7ea346d15acc7895054290a1e82cf8cb223e2258338fb13f58c1416cffd2c930ff8d2d99)))
(br 103
(k 8 12 0x1235da827095a831691107e1893878809d92f88d3b786e113396a119303c4225a82006c78e1384e5e2358d71b3f6a1b4dc930b29ca745f5826a304e2c6951c10de277e4ece288d23044c7d4c4da81017d60dcfcca70bbf1ed4e5efaa22c207d8cd99907e0f50f30fc46bb93b780b352d0f10b4820160c5b8e16877188165ac69f71b6a085131f505f3f5428fae58cb3fb17e53ed4dbc14cdc18adcdc7d57cb444cc1bb085a1982da86098b088827110621889b647d4cc11f44b21a863060a2636ec4cb4139373f23)
(br 118
(k 7 10 0x4163184de1e20dec4ff1c00c7fb662296c411f98191111ecd21a46d0c2ff542893d88b10ff1de7c6c0c272df73feb7032228962fe058d8fe3ff759ce8cf59c08d8802d0c7d57e60c31a64fc221e62049c9e656f0de7e428887a1e87ab384f7f1f8053f904cbf54cb577433533)
(br 94
(br 105
(k 7 11 0xcb9107ece600ecc6f4a188297e60c1ba9944304ca574a4600cad0cd41ff2c6ab9a9858a651119b8ac3cc28e894629d3ec1a8fbfa9b388581cb06ba209ece44adbc9507bb1470f9b81b1f5062e610e3ebaa43bf8792383621604d04310f30b1a51a92831cb0f3c12b2d)
(k 8 11 0x1fe01e83aa208d9846103fc9ea3115cc3cec5443d488627f70c7558403ccfe9c1fa7b9cec4b518b093829eab985328b9d88c34f4648962861394474915bed871c6c2c3f9e83eb3007fdfeae5c0c8851d543013230e062ff96532c54504742fdfc363554e8cf4a728cf584a31e8f63d53b0c98a213e5efaaeb6128d3ec299ea8dfc34b08c34e4ede51947d6af30a2a381498585151c0bf8c1187ac7ccb379973e12cbf45d16181279167))
(k 8 13 0x32b788dcb2d1224e09c276fb6b6599da99604938810281bc1758f93a182d4d49dbccc28e05fc036720da78cf9840d96e3c3fe049e459c13b081e601a9f1c1fa443cc4726634b43c413c18d431e3a34b6d4cc03ac7024e2d0664e0a328788408fdc2893bf9c82830d19cb284e0d58c99277f014ff4b50c2700535277ff00f3631f53311c0a3a564831c82f5801e3ac8143ccdcfc8c9f488538307fa7f851cf829949327fc8e5825431060cdbc5170a860d7970b22bf217e6441f430ff0a7233e5394e31bfd0147253a2df90a18a9cd626510ca621f8208b9f8fd3f14194e8a79eb6127670b))))))
(br 155
(br 106
(k 7 11 0x40ba92e02c8a5fa489ca787b55097914f3925cf43681856aa8a1f3460c222aa9729c1e2352506c05cfb0a7a2c0c23f6b2aa970bf494092454ec29f46262043e4204f43fd3206205d40dd843e7546c3504a73b66bb7e05960c050221621c2c0985accc8180ffd5309640a2d55059470189813023619cf46781012ce0b1d650f)
(k 7 13 0x3c56a3f0a6aa14e8ec413a70d836e920dd40f4561110b007faaa9c4c090f0ae244474078dc832b110ee36da22a14533506e0c2ccc0f2a81e3665030a9c9e06142165d07960909d8414830ea05942c810813d39656d123069701236a713228530acf4c33e9155116706a0a0d415540fd0cdf91244c2c613c268361a30b0308f2a9ab3848c1a990611610b65ab))
(br 163
(k 7 10 0xd931017b187fd38f89e48b18dadf0f9aa240c83168950b03d83e7053107b591f1b471cc85c1818790641b3817dc59abd80457c1a91f1eb8585e3321b6f387b8320f5db610db57c3a3e107325e3c83e99590f10a3568667df65)
(br 175
(br 158
(k 7 10 0x19c24510a2221ab397af1803c1530866f0905641031a86a4e223a0275c2fd41b39b4a704a5c08158888311271fb1227f67590d45a5e20cf441cf8b6442d547b6d82f2b5f035112b05e7a09671d1f)
(k 8 14 0x78969ce1feaa18a387b338f61feaa3e35c2cda2a87f8183e07c3dc12b228824e4009137b0b2d07f906418b5ec14489699c1fe3eaa0288e05513102297987b8260c369c87cd417bd85e3a1fe061e00f959c139228589cc8891d7670723a9600c743fd544519cde89091b01eb7b383fcbf40d8f43fc1f6f4b04d3c08259446c0b84ede239a88875110d86cca8ea26de125f4ed212216ce2f0fe230ccb5042d2ca0cf41475c3fc5a839111550224506b2a2c6567f7054460caa5817db0741fe171bcbeed7a711a9312b))
(br 159
(k 8 12 0x88bd140b9c82217cab05151cdb0e42f456b94fb72a0bd4a586a4a8d82e0c1e31335113101d1fb110b81a780ef3a5833a387ea41f37d1e5cdb2141147178ea5828ce0ea5aa811e3112122149c44753d94550626630a445f938e888cb5624458938e88aae3ddac450e81b184259c4536424bc651deb08ace6d082ce12c9c8a3a2232d5ea87c8511d1ff83dc1989e3a2228d5d888e0dd483aef0da78496a1b2a8136f104cd512068b821846c451d1bccd560963e53130262f11b0d426543a5f4e0741d2b6ca5b0431c7da56a4959704b35319786a9e011c90fb0d9896aa31270c4c10337131779)
(br 187
(br 173
(k 7 12 0x43cae4808c4744e60433bbdd6cf63e07d6c198fc180bcb56d0616675901f910ffc3fa7a5e08a459c0de5411810b23391b0b496184e50609c8c665a160f4488fb09c8811f83675505f2a0b03687db1a1e57240b0a222821326e221e9842d3e51c022823f6ce2a44654330cc33411fb6d813101f7b0b368da9fa145b40277c27d647c7f5842ce405f2212166d8303)
(k 8 12 0x4ccddd64104be44467235c26960ce5ede134f020f7679206e7f2130f9031ec0f30891872360e846c271c8aa83a06561553c455018798288dc8822460339072d104e152e9e053ca701be34fe552fe223a047aa22a204474c11367091519504474354112e9cbc670cf0a4e096efb20d6cf56339782c7ee44a74fa44538fdb386b53d4ca88d147476ca7c14b11067824ff0cc33410665e6d63f60be447733d96d8131))
(k 5 8 0x265e970218609b0859fd2c13022c217469e0752c03fc2d2cac0edbbc8f2265531)))))))
(br 180
(br 126
(br 97
(k 8 14 0xd34b313d9ac49b293db2120492803376c856628a288ac45918ccd70fd911fae084fdc661f0524d54830792b281ea88267907b0cfe8b10f0c2be67201ebff62418fabfd9fc803f7560c14438fa8843c3d07ebc87b9b8060188621cfe91a8aa40798681f5432307d4ccfe4c40429908bc9789116a28609c849a2f3d01fdbfa1d181e80909380a5a8210f37f93f70023ea8b00c970bf404fdc5aef80cca2ff80afe879bf8dd8c8c07aa80fd701004bf4cc008fa1af17a202dfa86218070e221f50c871fe8fec4401050028600cf8f8f26f809f40d647d009942f503e50d73)
(br 146
(k 7 12 0x42aa0049cc4340c6948c3718a9e1bbd86237031f51e89e43f08267e279690d13c1e6188fb86e0dd3ebc21bd1d884a820269eeb8b4a66222a8c4278095411313306fca1e5a46b31431c64e00b843d0047d60e9419bf89e3eb0e221a9a03469188d2319f511a50046e3111c09989b93da5340c504459ac82d2fee261b8230131062723c89b4d882301d92117)
(k 8 13 0xb62e2d97879690cc07c04bcf45169d8817d32fb44b98795ff3da5c5813ef7c0469112d244b9bd88868270f126998d901364d9212c801556ce991da44caca540862c7d0d897b73176b013accf80f58ca40a4f321a264992f901f05304e606034a01c3998038711c7d03a50d1117c05951f809b5802bec60fc04fec340117ca94443297a9ac1369398391e44ec429d90121171323e2002674a62914a51fe901b4a01c38fb8896cbc088285b72964040c772c8360d111f4d37)))
(br 84
(br 121
(k 7 12 0x3e568a198786d010069ec78087f84799b6e2c08661162782d615b4803590d96d3ff06d8b130cf65af4c09803131fb6d00c3fcbf300edcae3c046704103816d19c6f0d2b453100d4d0cd460fa6b688440bc93ac86207de59c6cbc88301036d4503d0d0ff0cd9c3306b6c7b9869b58e4040063f7c6b908fb98661989e298a62804e45f61f6905)
(br 146
(k 8 12 0x721f03f4fa0e617153c851151c3f29034853612d1e47850cf0a232927310cc011fb9fc6646118cc9ca79b29c7f2321050fe8fb10d899011f8583d0d80b38be2f8273109c171ea3643dc05989fc9ff80bf94c35b40c4045ea7e3548d441b0d54f53b110efe01a9d3998215109e7e20853dbc6927bca98e843f38069e7e207d994473127b7800bf989ce0a0244d3e0c45114041f0289bc86888471fd03e8af20090afa0cdfc138a024346f8fd97cc0da53c08afeda0068afe23a2115fc2522d483a454b09d4614c40107eecd2a1881eb663cc28987c69df054d)
(k 8 11 0x559b29ad65588b0d9fd9345f3593868584ece08cc5330b00413628fe02669a06202995385d58c520c3ec5188085809b7ca2c061756c213556d622fbc3fba303d4fee5f94d67008565ce0dfc23890b090503fc1082b3842114bd52c3082b380a633080527210ffab0240300d641d4f0ff111142ffb99161f21ce2c1f273d79114310c694040d088228adf0fb9818110f8c4041f73050b51)))
(br 114
(br 146
(k 8 12 0xbc34a09cc5bd7c1206e4e12ce004cc09ca4c5bcfc3f094c2a3184fdcff429916c262de12cc40a6e420c2cf323f063010517cc6a50d02d809880105376167270fc00828c24e32834fdcff4459384f77a8be5164effe029fbbf8524f0040fd130537210b029978bf987a07eb09799388a0295f3ebc2314ce0c018798a66651a3a5194a70022ea7d3051e32f34511a0fb3f937311f5a20d95e7ee1f9e34f6f11)
(k 7 13 0x651887e8746909205143185851cd97a800d2d886ec27f5617c81ff4a22060134f4185e281302fd27f26e0868c37176711ed318a0ce5be1b8985808e602e6c22ca044dcce1849d361602a2106162604c2ed411f6251a2c4c7c4dcc50dc4c63df0b013f005be04c07a516314842c3093936108614b9c84cfee66ac3717670905))
(br 102
(br 121
(k 8 13 0x18a871895887810f4c5b4bc42b0acc443b6c0843958266e02c5050d2361fd34f40301e023e6e0c51401c3c0b6accf84d0f50f4420f1270036d8187081b12290f1eda2b2f109a1ea05e66e424e01eda370315c3a7df283d0ff1be0a065635f5f9004caa65e1e594df052700ade61640c1f1058b4d370caaa1383a7f222f78d27f66207a026600bd9a414ac3a8d83eab13d0a46900dccffc0c63e1c9a26b98faac57db6640ffccc9cc214aea52b0938483a0f50131f509272167)
(br 106
(k 8 14 0x15856d202ba7e38337988566f652f10ff40f809f9c673a500db48107b4e1d1f0ff02b271f9f883a87f8de9d8b063e33e16cf24b652bc656fad8456d07fac81801830f7064e0cc2ebc3cf3b7c79134fd03fd643e20a09f8a1f218d383ea17dfc012fca9c7d4fe46c808bebf55317dfc5f1e8fa87b8053d2fd2944f6f094fd3644f4f71940b063e218ad95cc86583195bc19806e74a3160ce70e160280c3dc51a487031d0f4870b0dd387f81f0510e7ea0fb2947c0cdc0f8c33383a5364053f129e0e1c5b007d899b86c7d5a43ae29987531024138f925a76f2b11)
(br 146
(br 94
(k 8 14 0x10e061e605e30e1621dd4747d421529e86613a1c674f1ea006d601ba8e80960e1c7d42c690630f4ebe095d4cc528cc9cf4bcc75349b24a1eb64048333da483013f90311d750c4d2de203a93f30d560baf145b98808fab081d184047d54409c7fc7d54e05ea3ea9a1d5123eb4a7fa5294e095d5a5bcfcc2407b064f4a6f09e2e0b8710647698288e620c56c669f6e18b074a2787e1c0c8707d8023e1fd83d83a5273753)
(k 8 12 0xff861cb601427b4ef87c4fee644fe50013f3321c123fa7108090f9364675f937c753788de0dfe9c836fad938589e3109e13c9c24bc410a782f127090129e1ebc685e500c4ffc057c696b7f1f8378b0ff3e289014fea2f15f91f509994d06ca985984759b82d7c51189e80faaa54c2c0b299457c51189e9ff808288082861011bd14c418c791496c41b0bf437533f9ee280a229f4d29e588453f919ea5fc6761316b6d))
(k 7 11 0x4d9901f6f371104e22ce07c3e29a11f6c6164d9926433bd8fec421633b6842628fa80c7a03fc30ed222c206b1f545a6cc80bd4bcc3ee9aa5371114e4e09c26ea22ce120a17884ece30dcce50f59ec5b406ef2de6606e6f1f7918415a4a5031151))))
(k 7 11 0x3f088a4116507e9a1103029c9d3616c21383d4259c005054453b3b0888289f0cc9d9c0d24e0a1218b946599211701ea0a0ce1ebc613c2814c534ac398f8d9364bd43d1d2fc059d940f8b2a588d088581f01329b8180b5910e164100ba72f93d29d84440f69c5ac59ed4ec2021849d959c1430a78991faa7f8c3f8519d94c41849cb39b67052b2f)))))
(br 159
(br 126
(br 103
(k 8 14 0x23951272b1aaa196223190ca82844848137b05371f12d9409bda549500c098b1337097625ac49c7b201fab24e4492c9a4ab19080fb1f042b2110337136b7912c1e6fc14dc313f31dc042b20a6e26003051337510dc95050dc4cc4499fb8058b6f5011057f12fd8de4222dff4fef4c8e01b7f4dd2ec4471b819c2afa2d2f64040a762f62fec4048dd9470826f2100185d94725085d90102c8fb9b82087d9bb78887e034fc43ee4e9a0b2dfde611bd04844de407e2762f60615f3c189094f2b)
(br 106
(k 6 10 0x3ac3982804025540272138b95004c93ae2c252cdf09e225b030f2228e184447cdc04c0de451733646cb7aaa80c25398f808753dc50ff)
(br 100
(k 8 11 0x2c405ebd6758b210910e56cb0250c098b1b0798b210d8c58b65aa9e8ee208f5fc6b1ad8d54031af546b7907737413580877413595988795f04400af8fb95800e7b057e2cc517c072c04e3fd2daec4cc00c584e1ff07d3fcb221c6c120067e2f2be3ee0f404bd4dc628d91600bf9e87f83e6a83ea098b12c62fe02023efa1c5808c61384f3e286bef2d6026b29ee50129e3e12a3812d50fc4591f88fb98c6b435f0fc276b01792b0d)
(k 7 10 0x2cc072c3c400c5821790ff0cf05010c1b104f8e12be0180bc9b8092f8d9c101792b0d056024ae25448904e9f6eb4b04fb1358f87f84f0313c7cdc04d3c0c04a78f86e27470044f1389bc958684b01628c5470040c3e6e0a262821e49cc14fb12b3311))))
(br 120
(k 7 11 0x5f80f9c908b82f120ff0174b1bc4818210080222175101a2e16b177a9a120a2fc459cafdbc840ebf82ea20a2020b7e0287f80b129a560ac04759f82a4ffc062c00829b8010527958799c865672f46539196fd2c090123e5b3903fce32df92864a8909227a6256de1d48421510ac0d055f0ff2f)
(br 114
(k 6 8 0x1fe0132888022e1b86f56110319c27338026e2e07f8dc44141ca58ca4a4f0a2260949f9c141ba58949e04b1127e705172b)
(br 102
(br 198
(k 8 13 0x37dacce03fc06794b36a880fb8187f80ff112da59782f550bc2fa901de819e7cdfe4e1f607fd981fe9af2ee2f4f2263c9894aaf07e9f21fdea68027f103ff6caa27802fe262ed84d7b791301fe2689df1ff1f70029603fc7dd541f12f5fcf7cfc4010967e27f14f703ff6c5eed84d3f7791309cda04a6efa1896135e40fd4584d138a1ffce0a2cd1c2f0be7c178f91dbc946db7d1c098243dc8909e08da8a3e9e13426ed8bcc7fc7e29f221a1cdeab3e70510c439f014bc40987eb7f8b21d0bc4c1f907e4bc44b6ff270fb36c26bfbb35783ee3fa247f0ff434d792b)
(k 8 11 0x12c23b0bb8133291c1d024de2de09b0827123e9e56368f256028a72f02c59b400a38941f0798111d9f052b390053c8895c483cbb8ac1d39978f8872112c9cda11099636f5439787f3f0db7a5e9a0a1ffce0062c264b1445137158798431b0161c0dc87bc3618c3a7e80d8230fc225ef8fb8df370f3396108422269e424a202534790b6b243a1a78895c48a24d144443cba92ca2ee0f4965389c58aa73bc83a26ea512f0ff03))
(k 6 7 0xbd42409ab009112b00a96ee3a3b87f58a68ef3f0a661351c774fb2a412e921156c6217f51)))))
(br 153
(br 126
(k 8 12 0x2d4fae6398880f55ab9805212a86f15341544a7300d8a88557d1443c4a061318787ed8bd8557d7301f5d939aa86209f3621630337010b231cc36005ccf4018d837015f015061b8087c48609c140517d8c7f2f3c70fe0a86b27a9a35814ed5e565cc0fe39ec7a073c7df4fd028b9b1e3ac8180858c2438a96b4f703077bfbfbe2813c1bfb99e88869b21547c289171a7af2e6398f6aa279be6e061b80b910a2deac29e28b98f809162f700313d543ba8e7550630f113ec6b2aa0616ac606afaef83643869390e6361053dc52f)
(br 114
(k 7 12 0x4087e8741b948084087e806c43a2202d93c2c080858c60fae60b32302370fc313fc8bfa80b1858440c5118ac2511100fd53c50fae6a20883f4970983d078ac2160a2a94415497bc4e3a13f24c50238a065b5512e0fdc5050b2b)
(br 120
(k 6 9 0x5b1f010bd0b30bd8c34e0a0047c01a975225a70501d7b054d2b05ead808014f10a037b523e2b3140221b8a16308ebd8610ba7052f)
(br 102
(br 186
(k 8 13 0x211dd34184c49e5639e1cbca213caca207e1cbe3e4443ba68017167ce3c51e15716bcbc314153c9a1cd45b439dba0c189b80bbe380fbc397922a222288fec310bba1a7e811154c41ff0fb90c3fa68c5533f85b1a79580fdcf1c2c91115110cc51b06e1b9ff80802a9733d0f431a1908ebb85fa507fc5553ccc80ff3c38897ac87336a881bb1934f58a28b9bb8268290830d8c7484165fa52fbd)
(k 7 10 0xf37aee03f59e5392ac808ace2aa95814565e5cc2a5ccbef47c10e1fab33ebd0f2e63ce285ea8b982f1f721d87147fcf417d34fc03d7a7a3a5e166c40fc5617b09a7e18dbd4bd4d2fa7050ac62a7eaf4146b05f027b0162c583a2f205dc0093de4ae44144749417c080810e5faa7f8305c53d0ac3a9090e16439e875a91b2fa785))
(k 5 7 0x2ac771d07d2173005c8b180d58392103e42e6016c72211011d51)))))
(br 126
(br 179
(br 105
(k 7 11 0x2ed71ea0582f63aa07b5c02f568cdc1151962167f2fe0fd462e2c72c443987d75c21f547d44c2c3d8b86a8fa9588843ea8fa9aee6169e2163966b1707d42cfe54c08206226e0910fdb1112b511ac059ffe0851ea858ba58b5a31f9961e20dc9f1f12c46e2e6cac49d34950f16b77)
(k 8 13 0xa395bed3f48704d0cfec2c0263ea56309b888131f50c2df69fa18416706c5bec7d4fe40fd4f0b03023624594c0fdb13585bd9220c22616f60223ea16058dc4c8a065e0bf263ea41082ff6ff2108e51f504d3c4837e209c9fd81bdbed3c46b613bcf86f8e9fa308bf05158291fb3741184bdc04d847d42c0debf27ce2522ce6c5ec084342c10654212b2fb03eac217ce3587e29b58683d9bafa8361605b5ac58411011593fcbfd9b8375f57b41130317061b10e6541cd8a58ac6302652de053cb390ac4ca4fc43089819b8b831c58ff4fe373ff18407ebf8b6f4c4b03f76d46bfe1bb9d8853272c51636028527e203631f50b23))
(k 8 12 0x237f79fd6b958ea1d5853c4792ff84691d3510b364108bf322efa961121a063302b164345c0c7733c16b00f0b1fb02c5c0d066b23f6b7056c2308587786a9986245dac4d0371f55f1e57e6161a3544496078bb998618913c4ee5f60ad840d770ac2b7f10ad842b77bfd1317b17b05ea8f35c2d2c82056262ea925bd92819ca8bfb10b1b8786b110c221b9ec48c2df41b61fa1fd0b2304f031315206d61a568a2245c05df554f2d651a2c176b951b800e55543c00e579c19caaabc8a90fe5ec08ac8781854eb87e80b94eb8782be8db71f38e50f7d650b73))
(br 120
(br 106
(k 7 12 0x4f0be76503047dc83a7d10530fae7fe0c280a3801e7654b0e72a12f9d94730f0079a98b986fc72020a03f4021322858dc1fe4516164b2543ce1473099160c0161030dc236fd0a02009c81fbce0a026a74e2529d140d28f047e1667c3d67bf01472b)
(k 8 13 0x228b224dc398782e0207e8021e70a06f8ecfd01611ce242c058e914184e45c052c2a42c720208c040226e0bbf098089b82f44e4043cd12a205dec0fd89846220886e461b9177e2611874e45c0584140066e96338351d1412ec7054e36c3faa28a1fa244a99f8541928a6118fc0fd510fc0fd25aa54e7e14053854f77f11476c343cc08cffd4e0c06e27621fa6b61010615f0d22c1e6239cecade0c7b18b1180b0908b8061fcbf2d70607e6882a88087984745894d2b))
(br 114
(k 7 11 0xb93f4dd843985c483a2242d142c4e45c052c510178501610508951b107fb16f41a253dc0ea28288fa8fd80eaa9c00b063ea020f90268a251544a41809ffe08c23087f5142154e7cc2021fa12296bf20f72c4535d524aff074e1618444d8bda9c3f46d87f3f0a6f25032cdce56dcec207e7213058501172b)
(br 102
(br 186
(k 7 13 0x1142f6d1d2a2160436fb4fd1fca4404ac288590e6b1702cd60ae9c130fd4f77f115226f21584ca945db162f63b9e46d15bf88770fd2c5ec7dc7fc4dbf1dd0e7c01146fcda2295879c280208a22fe00b054e16563682cbc04c7d404e6ef0612216a312358d68a18e3ea3603ec45907dd3f7856a05f513171f583870161)
(k 8 12 0xbe91d021b60400c0a5978ca7b03c8e8a0428ede0749d8405dc60a2837132287203cce4f426028e560f2daee02de51c005b5dc5ea597b286d73538c2f60a07eaa40fd0523802ca1a222596f318da0e804450de4af9c010113580bdb080b63ea4e021601405b5444390ebf3ff0110f534e6d004a7058896d2cbc6f45842ce02f5b8110c1405b5dc29c3f40877ebfe5f9ebe85facc189808284d0fd2281f159939069a028e0e85799cfb440436a1f38a925033af590113792b85))
(k 5 7 0x7584332b0da8a1d19bb8730b0c6163a079c29840b8951)))))))))
(br 123
(br 156
(br 155
(k 8 11 0x1d03609a9b38dc3b2b33013252319858ba3f92074c26158a92b7506b8e95e687c80b75132502b5d05e681626665e2082c870f110e1e28618f2c3b2b0443f0b3397c83b0bc44ac1e97b39525b6b85ba928c329b780dd4da4fe415b487b9a811533b330703fdc602cd4fc4387f8dc440594c6159910a975910e584a6230223c8f23d4c5e6ace0b65094370112e2f700f4a7883d4128161e89734bf40b14f347ecbcc812f77505ab)
(br 179
(k 8 13 0x1203693305d580486e3e2d2667498cba1a4ecfc7c6ca98a752014dda4671b82cf6ac1c1892816ce02494cc01ea3e4e099304e1e2658373f542b788998b8870b0482717610dc373333a9d5af8d90919c171e059280f56f0ecce160121e7220acfdbc44cc03ff647c1be152c102b7b21fe03fc7dc097d7aadece263e4e1bc6713d9092450a350963f27608856993f057331ede665e36025cb0b6701a9893928cc13a1c972c0390c73271f3a43fe7333531136491631380b8522c3835a780e6e2206f1ea7f201eb8116b33eae6a9d58360b0910bd9038f84b1b1e82c42a5e680b1ea58611b05ec8d593cd1f2707f1e90f23d62230858916307a7f24b27cdab2f1d)
(br 107
(k 8 13 0x5817b3223e5e192de3fb4115282a61be58882200e7223ae0cf9b56104c935c7f9798bf50e235204e1617670166697b80b631397e85eb0f5356c217e80b1bd9192363aa44459a76648365e607f99b565fa05c3d482201db2221fe09e153e13c8b3808cfa0a442c94be040225e63f609c44bf59c2ad9da5842d8581eb35bcbf59cbc3307511390798cede4b96ca05ca91285b380d6646f6765252172409d8487910b03ac8858ea821d5bc7591d7d91b1d448ba84a4faf9a3e5e07cec489fc7c941aa756f2f2513017b204b1ebaefe1fc1629a0ec81662eb8202e1c0b27094253141a9112b)
(k 8 11 0x122788597c08960d4445ef2d208c9f2f0b0bc12ce4a01613024a82dc78ce3e26ca0c5d4d73aa98318522c117591872b012ce27d8c2f1338230f2217025e258189384e1656ce07e562e13994311d9585918c621c25945184c0d5afd4840d483ed20e048955605aad9c090881ea461789e6ac5d7c0485854d18f99a2140bd72dc08f938760ee04263e25750d2eaa3092f1b97))))
(br 106
(br 120
(k 8 12 0x1dde82b21058c23d1747669cd2703493b3e682dd47c159d484009a9e92e34eb97a5f275cd2503fc0b650c2160eea734af247402e95ea978a9e680a336dd7a760f434223ad4f34c30b83750051dcd07f87a0283bd535cbe4ea6b9a5613d0faa488e99ad927027aa1d0f30131f52fd54906fe6caf40f3833b750b25047cd3b014ac11c5ebc6872a474ec2f241d4dc441d4dc619d95a9e681e6c30b33c5)
(k 8 14 0x3b53129582c9c1d843ea8f89a9590e1fecd21c2dd404cac16eac30145d03027ce089a95a999e286f0904ccc0501906019c8df1e0207d0e013597371864e1d876b60b65e24e99356304e139799a8ea770e160c49f0f8e2a98993527d8c3c8fc86a4ade021982535990d5352511872b1523e004d40a811460a1a95c18d9229a97b0a3e4e29ba87f8d80e0d844ac6c9583fc7c3d07f835872b0565e266f48f9385ef4c78424092821bd1f0ff0ec7ead535494218f2b751d0d))
(br 146
(br 109
(k 8 12 0x6a86f226d201e2621a4fec426a866c9b21e6079d487f213d0421ee57f4825a4342a5745d69050662663260204408a99aa180b43184691de682c864c02e44841aa0889181a7040f3a9217521ebc213a93e860c4042169af530d1d02ebcb490e760fc227610829aa183b7f0ec2c1d817348412e68f59e4c07e77924230ced0c1da18fc2c43578788aaa30866a822246054a99a828ee0c1ab8c3afe4a21dfc77a0ced4d0c47828530ff1aaa81fe3569af30c10e6efe26a619d8d26b9d9fd837d51153330dc5)
(br 103
(k 7 11 0x535d0312fb3f30316f3f3130c57434af12812190379f990e493d4831af01230ecd228c24188ec8726a40f9b8bad207f6a666af3101930c427350bdc16061f8123f6f14e1c34668c6a4d9578624a024636334841d88918ef3132abc64ef06592afcd530c9d93b611d)
(br 97
(k 8 13 0x7487e8f5ac04090c4917f9251eaf8094c596091b0104aba394fa01d903f44b06778a6603e9f9deb8763d07eea855130ed86419d2c21fafaeb8a07e8943f9e87f3125010223b1061e6257f050277f3d31a95f192221aaa4c4c33262cec03f3fb437d03f60383d54f906df676c20943ba9756c848d9183b110016daa46c4a62089940c64c30c4c93b25930d93bc30c4c93b25230ea36c2064c4d9364d40461e7afb27611879911931257f1d)
(k 7 11 0x1d46e0cd5af53037011b0901a01862d31b9a8d808076ffaa33ce0ed0c7f1903025d57f0dd4cd714ccd51798ff47518762661d98e32860609d7cc775233344308dd71c8204fd2c33b099d23bc5031e93301d5530d2310624a33030d5cd1952ce4d9578ce6cc7a9b25e64a826a3206696de09672dfaac70d31c4e41174a927c9031351747a6edec7af237f1d))))
(br 91
(k 7 11 0x692322c05e4c0591c2ae84b65355fa922c696b08b179301b755d3491afcb8039a8349a83868099ab4c9b581bd1ae8266abe0201c340c81835a4ab06822b48097c36866af201e61633baaf83486a1d260e07d2f70b751b036461f9a2d2d7e5c6c87e9b2d20463f3b2365f013b)
(br 166
(k 8 12 0xc526807fea84f18979b5a68664d35072cc62bf82d3401629ad5822c6c042c07fe28c64357829ef99abf1421ef80b583868d605e295e058df5daf02ccc04578cc17be0982c013b7b0943ff141e4c0b07617521b0499dd48586df403cc8427310b04a1636020837d3b0bc5230220ea68390200f5a90ff0f334a6d58810089a3a022a7078a0e1a4673fafd48d32e3d8d167690103fccd6705e2d59a85783e28038ed487f816007141c01170178f619093474ee4c7519c1b07636ea170601ff0ae7a962e48026024ecebe0690127671d19c0fd0bc5ab2361)
(k 7 12 0x586485af48c1197a321756be2540baff3de8fa1f41c3655afde818be3f2e1a416d9072ac1612ef4622ebe1d28618d78580c40fa42c298c8b998d808831068ec92f76cbd40264be85821dd40c2eac30c4b061aec85998335303c5c7863654c21d8b64ebbed664894327578c7520c0d92fb86160ff07c5))))))
(br 155
(br 95
(br 156
(br 109
(k 8 13 0x231798ec11175bc7637845221203fc445bc0b6da87d96a3307a3367026ceca3f6f0ba5b9ebacf90203911956a4880a9fecb670766a548025d533bc0b6a1c78d6299ff8056f50f70372f3378784807baef84edc056683e41ff521021ff520150ceaa6244de1e1273061d83c17e6b387640ae8cf054089b696608843d566aa4bccd40f3aa221eea99f1c79a71e79d958233b0ff2510c22ed4143fc14e64bc2208a39b887112b2d)
(br 106
(k 8 12 0x176a2d0222bc79987a1f5251686602ccc948e199e8b60f543d1687a40ac891b50b0f1840f733168244e2c0105ac61f2031bd3204b3c1f50488d48b6445f88949c63b5169ed1833094124f95aec180895c88b61c0307a720b6a19644918fb1d083a99115cf60434b086d1be781287bb798788a40db87f9e85a6d03cc2ccc030f411a9819113750b42d1b9788565fb0046e2b530ad646d07885aa30060f2c7c67c0facb84101530ecc85d2511e3aeab567cd)
(k 8 14 0x1900a0f8303c9424426043fb5107ae32845d54f042c418281947024d59425094bc4045d0463d3919574d47711a3906022a82565471d64a830513530aea62254c5783270baee3b9789161eaba9ba8918f0278f7709d4db416860981023d754e7db40f51182dab399e016061ee17884c587660a981fb1743dc174ffc7ec5dc14f1533b89ba832a78bb84177810461d6a21c7d4123b8b02c41e58163ea1ee2e9d8326d168571eefaa1e1f8ec832ea9843cb13932674102c938fdaec7bbe69985d533bb347708ad41ce78194f108d22721e89090fb13e91670caee331e01ff122208a981e8909251d)))
(br 180
(br 126
(k 7 11 0x10c9a0e30c4e1133190bc05202720494c4cfa0e420530311330b3321988838225f0e0ec1c87894d3710e224da342227c3a688c46878a6871133072420e137dea908f8a98cd4f11641d50bb9ea64202084461c10664c6430229e3723217d072b)
(br 114
(k 7 10 0x68446b8580e0600949f8830b3080cc02261bc187e85848283790424c2186bf540442d780b060841c0f11085f1821072b842890de0c2c7c54c069827e167188be88903a981e60f091d2b)
(br 102
(k 8 12 0x17123f2d4691d1985ab5c49d80b8905090a67f689268448e8483acf99a9888fa4cc38166ca0c9c6327e1dd44cb188f9f8733001d54f09e3d0d4db4ac691a46d630331267090fb0eace0ee5e27041b4277519c247ec7d63c0fd0780fd3adbf4bcc9ea7580ec9861f130c2c75ce40facf8fd93c7e699bb83787f9b40d5e3272b0f11f19f066da0b02c0438cad8cde1f946c66f4f7530ac740b28cbdca34f787990ac0ff37dc381f60ff03ecadbc446d572f)
(k 8 13 0x33822368fa0e7e760581fe09b68398403b384828660141c3fc14938159c1763c1c23e1f0c4e66daee0a602ce368db3e087544413db63ca9251b4223e30e084450601928b71e0208be8390a09db4233e6083c089de7c7c61c090fe4122ba9bc83d40f77013e999362709c849a038244474ac0ea4efe669770caee3a08652652b87553112b0c36530cff841bd8b0db423c3d0c815320469795927773319))))
(br 171
(br 126
(k 7 11 0x1fe4e438896a9a2a91811c5fb27119b878899803372f08943b5029f1aa811badb96e86fa06156d4fa0a1fe04fd555023aa8fc627852aa1ca38092e08c8410dba181be95801290b1392e809f67c42e8082147148f8823037d533707)
(k 8 13 0xa43c3b948e81f87858223a368750f0221e720ea161eba662cd06028105752df7d070440a3a8606198330b4703fc140262444438897959120fca42f812074644048560fb910fa92ae82b89691dd863f91d60db2670a1ae248f18e6d33a7f90e048eee1f624bfeef2b5b086ea0bdd60c36a185e161e6194c2f25cd15e56771ac26240c34418580e992fa16c209127890b0c9299139d06220ea6560dc1c64a0df407be88bbfb50bed07aa3fa3ed8859f83e8cc0f1d2b00cdc4407eec829c8c7a853914f71aebe61fb120bc406b58b0f0b040eb87e83e44892b000908029e322520537070923))
(br 153
(k 8 12 0xaf91770cf771d044560177c81397707430300f954928282b4f10ea57a7897b08ea2b0f416a4ef0a1b4ac61dabb8bdaf00b1ff898c63b7e608d7fba97818684a61014aa564600fd2f10543ad5340523069e355045a989ad5546e060e6d43081831b081ba96e7a260a5e15404b10fd89f6efa0143f40200ce53c790941fa0a0083f5553c401a78aa027f2a60143f40200ce43ddc00c736a7d05a9072d)
(k 8 15 0x2277c6e1a011370f30a66f3e065e11f02da2a4741b99818c8570911e3a4e2063c8f8567066032dc0b683303370d770111d4f022195dc223a0632000c7d9bac9c91caa857386620ccc04fa048e818680798e8aa1640cddf42444aa97e2930402066ea6465609a0183a7803ad80821077d552b0098c844cc2fc045b8f1fb08c241ca400abfc7fc27a80821077d59007c17d0b21ee2604c7ec1fa02a6066e5a0111d2b074640c1784dd442979df34049596aef121a03aa99ca241cac8c3c95801470044f1303372d69)))))
(br 107
(br 156
(br 158
(k 7 11 0x5484a025b2043a984f63c164d48f9eba0cc943505006044c250cc447719094d2123f6ce205bcc3058c8331e01eee32663382c01ba87953cd078cd5ef80fc301e1207bac781266032d2120c9a5843ce6835670cbaa9d5bd8cd2dc3ccc190182f3d0f8f0d26a9525e1f39a07078093513252b)
(k 8 13 0x54aa816130943c0455e680ffa90b0483831c26ac6437eac2c04c1e5fe81ab193905e4a17d587f81811b091ed4090a90b236381fe075601c3fc03d485818e6d6c3fc0ed6478c19b32072b0900781913349d9c89058cc295600f92fd0ff0332cac94128782c9592aa8090fb114160ff159281d882f88bfcb21232064cc59252b03fc0ad645fe4a3207323489407f8ac9556820ac961c1c443ab084611a99a41c0117d998aa08d5409073504c041b804089b82cd41cbec034f1ab0b59f218187555b089f49b3839ec78099187207ae08c23d79903b382783a989f3d2f0ff2505))
(br 180
(br 121
(k 6 8 0xe24214f83829021cce4a434df8dc03c9cccad9464d90d2ce049997d819b500ed2121f60c8815d5305333108cdb8765da98f0d)
(k 8 14 0x10c171eaf1d4475638f84112f91af53025483d97cd4ad804a42342844370d0335cd2257904c2197db7da4479c9b812b4bab340ece19a4a46160a12058160f47c46f0fb113301a0e038581a235e33dff4072be62f311cd0f9016aa05b2ec88d390f250175ec21b232166a875b71f10ec3ec7910d783907ce684db24a22218ae4a08822210daf07530e54787806c7a78d7cd3b5308aaa05079e9c80b35c03e50fb3ba900e3f54f503ece5a40709b64073640e573f54f501c573f501e3f4e51e1946457230b25092b056ca01d9c141287f809990d24aaf112b0d2f))
(br 171
(k 8 13 0x559bf225211185be0a04a12772904a3bc8948440c6447394ac6497c88470197833472b8530c660879da4bd0305932ac070679ac3548d7cd250b01c4203884ab9603a98895807065f427baf8859ae7d058139fc85879ba6a42f7079811029c9faa5da42b00ebe2164b9a0f09230257f3640357895fc440e560d39a0ff25052baa47a736bcbc69308198cc7e1bb81e611dca728f0f0ceef0704ade6711cd08f5301ebe4de203a7c80ea497696b090d)
(k 8 12 0x448c80d853d9b281bfa9033c2d4c997804c64dc0c0da97700c23008ea266e01aa85799e0f093700d54e4f4032ad487280efce58565252b2ac39c9554ac3d0ea064a0437a075e932f00b6a15322063200d0c61aca3ed435dc3fc0652f9a06118464981bbed6499b90ace120a066ded78187f81fe030ce720ff05932f00c8187d86bb80de501814c94f00c114243ec03ead786bc99a13023aa0907252b69))))
(br 91
(br 159
(k 8 11 0x1a33d5e6817419339c8fd4cfe734cc064bd56a6b01bae8cbba98685a5f103e47f2d7390b25a0d2d465d536248727f964874f71642d20ad42b874f7cf21c3f42f76f881317bef89ff805130fd05f304a0a2b0f9392f7cdef0262f545e085a05cf04c3bcf2b01335651bc359c03e4bdce4ba890dc7e7f203e577bf354c970be64f4bafed89d421f7e5e24973aa7ec2d3f901a930de1cfe6242b5f15d01fb352253cac8905136b07)
(br 156
(k 7 11 0x3a84c1c0b43c0f75073d1de75070451fe7ec3c2c438790247879ccb2ea0e7a0bace668cb121732174dc053ff1745def0ef5f340082837832fc81b983a99c800c184c3ac184d842cd73a813dec4fa5ac3ff668f26705b9826d6a60f5201e0e0380eea226640ea7ae16026a66602840dfaeb283b3832cc9183289a999835d4f357e4112d072b25)
(br 180
(br 175
(k 6 10 0x533303c052f984d4c0d11ba843031988c237501a663343cc7646a7ae161d81323026a6660ace0327ee00bf8ec8c0e40ccd235f90039a5a0e01f2039ceb8072f91353332b)
(br 183
(k 7 10 0x5066ac5e029b276461ec751b21aa716ceee1d5345300b5f71ca9c588c3624365cc0af60164c2c17af788bef0d0164d9c04e7ec14233b37071bcdae6b97e80e766b9327701f0c4dac071c601d9379af98070bd70ad023b85f7ae8305135333)
(k 8 14 0x70b230327d993300d3707ef01a2d3783ba8cd7b05873076f30ca562d0f779d4f41cddccc068ee3203cc4e2c776f33304c0b47dc0dcc2d26434ffc6b80e6839b840e68388507a9982865002e61b1e0577671ae03ce2c4ccc1309e3fe9de09ff802ef01f677af9a0e56338830501f79a7646108ac6409954134f2b0c35fd3fd1b8cc145ae69d8685a99c806aea2c6cc59754d9c15869362445a98be2d909f48770d00aa726ce03e60c1096aa9b2e919baea676560e07e0f261d3ae76460687673e97507e0e19014071fc9d9183220ce43d7ff7f2d88bcd3b0d531560efa41d0c225ecfd4431f50d6b0ba9)))
(br 171
(k 8 14 0x330d1b2d60f1b33eecd07c18161fcece08382372ec8661e39764160e03f780d169bc1dd40362475779741f0404157fac67ef5f3ec1f3c589fc8211ae1f61a7f216108218f50d8919fae0f9aa67203ba408c43ae161e60380bcde97530c01c483febec983f4b5841919082fcd0d02c1b124380b679ffb345d6b930753a91ae83046ebb24984e46750f0b067af9b79ec83ccc6c9b8ea1602cd6759317c7bfa46ce7bbcea3bcbec679b9c99a2f30bd753070075f1d708cbdc6b83a9c487e82f8ba9b27508c06a7ae1649829e68591b38728308f64660d9d753cd072b25)
(k 8 14 0x18c847f487e80b601c74c9c819b840c78ca159d4c35dc0cc640c190db85df3dd48bf030fd0d7900feaa60732663201cfc2f65930aa73b28a6421614e241c8c1126e1fad609594aa4497a87afaea11f942a51e1439034f1121fa07d99400adac91c0980819c9b80671d6e25554c34ac0d0aa1fad61988e0e03624663201d4c01ea45faaa1fad6f6194cc3d04c941cac00e99591301c04a404e2c1c1316ddccc0c0394802061d41f6cf403026660183ac807290075313035b0fd372d)))))
(br 109
(br 156
(k 8 13 0x2a4256f308707bbfed8943c5489a050ed630847c1b799843c618143ba8250b15c0205898ab20ccedc5d0dc44330f1db3f91f500f1630ff094ac079583fc0407887f81e2570e3a8b4573f00f1030ff1bc381fe029e203c58c0b3303c61cfe5ff5402f37beccd0f519a66f21ce0c1f254e785a0f91cf3d7cc2d199fcb79807f9287c8aaffa03e57cd3c45747858e6844dc17562d1a4ccfe75415835651ffb383d50b9e066ce1ead62603df3ec7fe409064a1fe468bbb6e3737553)
(k 8 12 0x3781ba9cf83f90b2f3350fa861fe2be4c3583fe0d5e1ac20b2530313ea66610e9f356d0e7831282831f1a05640c3fdd4345d21cce3735932f0264a3710a1a1b91cfa2412918330d8544985a404bceea23052a87f825650281e221230bcb70bc3dcd53f933095d4346900410a98982a19a9582a90bd8aa5603c261fa38e0c0fd13530e6a6299c9fc9b87335bd847552b0e6a66eba07e821d5551580fd533737c6ed6d2235be69791e4066e2a44a0f870427fb830343f5f4143fea9f40218c84632f53550ff2d))
(br 105
(k 8 12 0x161a060a353132500d0f7393701632aa562a9fc9a6b0ffc55cb35bd8ac2fd00206726e5a14c4da40d002bab79932530b21db434bc2285fa9a29bd8c8017f0f356a66b044752fd186ea7f2de66e5a0caeb063a8981e30ce44183f56ddfcfe43a87814aa028ea1f6e0095494d21ee1c66f06b70260a550fd0752f913252fd2b3502b2541ea9d47501e03aa03c0407c7b28036e7f23ea01e23eacd06f326fb2c1ea83f904dfe5aaca99752fd1d46d03dbcc17aafe0880b993f3f83f9d50944e8c0b16effa5b9fceae683f90fe5fe43f9d5657553ed)
(k 7 11 0x833508d840fe1ee3f90f6a80ff1353232b007b09ac9887af2986978ab992ad8408d86d41949eedea30f48308781a2ead59c80897ea92f682b0b039c190c4acbdace18400dd4dc841845faead5130037f0ffb5552d4d89))))))
(br 107
(br 171
(br 102
(br 146
(k 7 11 0x22d2063e366a46cc2bc8215301843ef1a49cfe47c018f9b2138e298d23e0fd55f11a400da744c71476e17040209b5e25270a6d60f34315ed2312df64fd46087985f1ea53d408cd4330523988cd02d795e02668041731eb8a2213ae08fb495e0f3739042a7885e523ece0848de4d337d)
(k 8 14 0x3fc7c1c5eb58b80a6c7d2061fe07f8dd7e21bb78837e1c70861fe31b5a9e180634a58dc0fb488627c37487f8882d48404386df60686c61fe0ea209dd25e908b9b203af892712246a42e00e5da77c6c8b92ed296d60ccd2f25e886d206326c99aae174d3260ece23c4bf0baad8f28e16c5b2f3e300e4bcd6c845e3cf2521a828a28901e672175f91e47910808217dd7530337090990038fbe0f1a3d6c06126e198431f9938665e71e5e827433523c172f3857905d3ee10a1818c805690013647ec1faa4e36ce01836019104b21228fb487fbb85e9faa5c244bc0d78a5bd00c1f61f7003bd8fe9093a4572981d79b85e9fa8fa44d22bd4c4f25030ff2f))
(br 156
(br 182
(k 8 13 0xb75b34e08ba1762496562ddbf221e2e85ec616c2c8967c1b31b01f191afd5581eba244ba57c21d4ad8c34a46bf55623ae856ab0bd7784059d4bc0bb5633f9044632e9a67c6f85956ce2b913f10bcbb660e6b817c735ef5cad54b76d9ec0cbd8b9b35266adc363352c25a9db81fe363e21ee4c5c0fe54f66a7a43486f0407ab1d2a255a980b912f63d712d262587f81e1401d9c1fe36177701)
(k 8 14 0x69a9239584619352ba0e2d98c086603e48790fb47db851c306decc02c7e56e375212b223ff9e5492a32e578566467201683520273c6d74648da2c0e881987804199a95a059c00a3a06d400a38ac6781230ac6f8586fd49142ed40085b38271bf0846c75703220461e01471160408ea4959212999588f181f649808612f066f24e0ca5644ac00b53d91b19273a223d4dbe0befdc4b090fd91e0272b7220446cce06146791809d7392e85dc90f0f67f24b08c1bb492a475601e1e66be691c79c8078f5d0105))
(br 114
(br 91
(k 8 12 0x158d9e91b2564215e48b815908798580785957240b8109cae440bf797a3200f7cbd40cd8422f94d86f26442b04b9a1613e72c562e4f0a03fbc00ec8066ebd192f46e1443cc25cd0b06e02668031f7d2856491264af734845c9c0b2a9cc211c81083ad8d9b85985c0e4807cb4781e0da581dec8948560ac7e469cb011ae3234998186f37070a406018c87264be8eb8e5636222245c08a7b9cc1e09f2cce2ede0781e42860dce60e05878799323382397de32f864c6599c5c250b27cd05)
(k 8 13 0x2160042e3c4b85e482993b38b5170bab0841b07073f080f0527c921171930a3241e19809399322521524e43c9050b00f375c73784e366a494840509c1f9396062672a0ccc437babee084f73fbbab0cc9d7a90626602a622560c99307430c99a1918d5630858c9c30177ac90f307433240271afc0ff038102e0b03bdb529155622bb086485b0a6f8c9b03fc6f560058cc2160c8b9493861a183831c0b266c03edc2818de80552a664e180e4a52172232d840b9b0c21630c2c5605b7c83a18287353019a973e91045c010822e63aa0b89440b041e660639aa8693301b1086561cc2c053741071151))
(br 120
(k 8 13 0x9f19e1e1f68e238d233352b0bce5c90bcae442e9580c2b2f48e0095823ec95bd82b215d1f50569a664e0af2fbd0315c8c28061bc88bd03138532117a5f36b22160065eb6a2e122a242324841f527170664e910b2b19a7b0fa9082b3d9087b211f5170d9a92132c3e2610aea41e4424a41a45c644e0be42e4410c78210215f1bd0317c85c885e818cf08481082d84213f1085af660580ec89121c901a9fa8649c84274d2441da4ac1537af6006456fa42441f24ac309380fecac1f246105f336a507bd910b0120e61672f1f0840bc1ef79c07f381398d845c3500a98cc33e6b4b7ca7e8e7326fd464e6a7e9a4cd5d2f9f0ce1402ed42f52fbd0305)
(br 90
(k 8 12 0x3cb486215b488a38013108f332704b0b0991bd291a42b212f4047c0421f7a25626c34d48049cae140f03fc04a4692a8158fcad764690ff011f350c400adb49bf7a025573655efc886e1bad9537a10ddd3dcbd632f4306f424c25ed4859de44a4399a4869fa04f1f96f8012f19be1695b0ee09e124409e19b137c3bf7a3e19952cd2586662a61821f872799bf86b928cec416da47c4a42a26b913861b85c9f621b091103)
(k 7 14 0x67179938215f82444be40ced3663ef20122f31f9a6938a40ff4f8f8d2090d21f6778d27907d153112b0d3ae108c404141343fddc1a4476fe1e082b69254d558ee2a6f484bdab292f51dc0ac7e6c52420854403c384d5c88c37702d340bab0853626d7da7d3f4772bc8556024fcd36f41427a986194cd484412980b02ea507a41d4444b493c360709110343))))))
(br 159
(br 146
(br 207
(k 8 13 0x69808b21a8f898278afba380d4d08e609ad88899822f1a14d6bc47c9312bc3e006bc04cf6ff62fb1fe70211121d78531121842ce3e6a1a2306b5e1a7d6e74bc91365e339a842085d6ff69b7f70baeacfa23f260a19a3e7f20fba8189ad7b2437a9a926358f71f131528ee5114d185010a897ee8c98f813e30a23f67f26b829e3a8079849ffdfd45fdc317f4cd441dbc6221a82ca80ba553fb82a242a58feb86629eb81c0ba8989da73b1bad2c0402efe2627503a980e120b82e02c1511325)
(br 75
(k 7 11 0x7cf21447db24a1ef9cc4039ed4c7961174315fb0c515444c16465e479c903e4d95f301c4c0a3f5204535a90c40a3ff5e04d3c4132fd11426a24a0201107288a2a9229aa183fa8818c801d904547b5e46c8220e5fa01c4432a24a42823da429184a3208a47278538d3faa9112a5ce13653531c1)
(br 64
(k 8 13 0x438882511197681917930220612f2918f2092149434253c81a22437acc63e3647c31d70c57c3175a91123e233945d07d96c7e4c32bc865791fed0f23e062608ba23e2317e8e128fc980c88a38228d88bc8891b308ff680b21f6b345897903cc0e4a11d0c4a6207833fa1e400a38fc288c066fd1c5d07d81ab63f262a51d2a194647fb447045e4c1095789404515e44a4f1f031ff04a3e00e09289293c7f04449f9b5c0257e72442c7b9ec7dbcc8901b6fc90fc7b9ad9e3b5e705d6a40f828931f018034dc34f07c5ba181833daf20c83ecf8525135f1)
(br 218
(k 7 10 0x2f930448c3193868af170e765cb1119089270d2b81a0e0c8fcc13530380799fea886aa61a22861185e1e584424f0a0532cfee64e88cc2398f39920d4970c6626ca108422e13e4e66ee2f0d3f504619110165408a1864738886bc80453cd43505af08f240c9ed4c1922a8928980bf50c1c19112501d5)
(k 8 12 0x12b64289280d514f1f19e12868feb87e6d702f5e2240f1ee3ede602b258200de49e3eeb520d3851cb0a7f2030d0cd95e43361a2472a7c80d453ccf2501a9a07051301f23e3107c947900cbf413d947c12bf8bda9837790fb081aa7d783518994957ec8aa226268bec3e3c9260b5e0993c45fa26c4d44940425094255fb3dbc8f63e1940bb5a880e17535d027e1978d78c392bfe05de4174f0216553257b135f1d5)))))
(br 176
(br 156
(k 7 11 0x1543ec9c6e10d646444910094359065ec10d6466546e220608e4809e5d9c04d829f5633be04fbe2789b381247197b035d5ab87d8952d9411091dfb509c45ac18506cc915515d959cd71ae8a089b818f655ebaa87b4765191f)
(k 8 13 0x2217aefb581f070ff3b84d6b0900fb5aba89dc4b87ea0881b9b589ece126a8605f31a3503e257f1ae4a33b10311065088197e8045c199943fce55a14ca48a247c0ddc2392fbe4ba5b28d410af88c71fd7f6c448eb90a8873972fc91c1d7890211ff05e271d2e260612323581084b28113f91cd647c641fcacc252a5cd647c3fc10c64df671b81fe3751064df6777178f80dc25acce5f6250dc116b0dd9c7c14d40fb3d92c8e2b9bec5e3e03fc946fb5d782c28896f84843890c5dc0c74f789c10911382efae0498eefbe320c69fa3204c49326a6e042c6ea00fb593fdb5153123eee0f7bc21952420e2f63510ff030d))
(br 158
(k 8 11 0x617513e17b41a0034fabed3b469de81bb8c8498342493cb05024220b89f5661048c84a0711c4aea1298e5f6bd89307c1789df8263f66a0a0256f5735094ba8e0651c196a8cc7f7c09278ea31470d55dec04838064ffc244dd47efb59c7683eeac76cfe8fb2400dddda320f90a4a72020d63f6890915cc20915d3c4ab6193caf0bda048fd4bc3d61857d5cf042de325bf2c322e11ee42be22ac85929ead6a2263b9127f13f34243bcfdea8b16487e64a72e75f732433cfcc7fe721325c3974b)
(br 179
(k 8 12 0x4b3b8ee850324a23da3b8efc6073e71a87f86803b987f92e4cbc25944c70d849cc55eb92d5464b30d784e63675c071fb2140fdea9ca5aab38ba6fda3e1281aa98898837ed498af3707f869786e4b304c5dc11055ac9bc8837311103fc6e1b8212ce4940687f873211901b7a0e575ccdc7d440c05c94e43b4e423bf1ab799b84212918198dc3cefe4c4292f6e5828eb8c44321352be15ac04f3e73da3b496140bcfe4a79a17d9885e3707356705)
(k 7 11 0x11cb230f8157053465221081fe0e1a0607e4c1a5e1969a0606b5237cd65dac346b0bf2e4c1401087fa5c9978f80485c647c1f55c88c607f8386831f847c640f9b83190b7d83fc2321aee03fc34bc0c04a68893707fb9caf850d0dc8c03fc841c9a338497e0ff2f9305bd)))))
(br 175
(br 156
(br 146
(k 8 13 0xccd50a910f816853789b13809ab2b382eb2b78b23e0cd9463808079b193ac8f858c85dcd01cb7c2b29e806c9d9d923f225e0cb2c178a9a186a1944c1ef63d5f104e1fe07c9c6a879bf8ce38fe5104f223509c6554477181fe3f8cac9880f1f05e6a261fc65641301654110c01c888c3fc433532c079bf8a7b866f2321604611c7e848785913027c7fe6849443c07a7bb2407317f75f7028d886e7d491990fc30647a910867a0c89e440409d46443f540187e445523d73911)
(br 76
(k 8 12 0x9f2725f20fba5190300e0408e059c03fc2e0644474382fecdbd9c019c816aa1ff0223c60960205eb9221908aaa33fce40c46c4331925f22199548903111b006220f030a1772403d707a72bf635ce400c8f5d557fc7387f87b3f527e80c08879a7c8ce43c1ec4e1411ca80b3fd02dfc01c088cf9bce404142044c042d8b63911d76fdbd9c3901f68ede16c2c0316d1c4465ec390f70a551223d8539014b65)
(br 106
(k 7 9 0x27e6c7a91014cade09f9b63cd1940fb8f83e650f3393541f9f2943ce16442c16d96443d351327a03e50a3f233e0ca9fa24d941b81853d0370322dece0631f7b18c0f342d96402de633d0ab021e40c009c95605643646c0f030a00f03521f71f910ff)
(k 8 12 0x7c601c2805eb965547c2152c4c05aa8062fd03e52ce75c4b072962603fdd40f901d9c4ea57ecb10de0c084bef3a86718bad48489aa7aaece4b13650c40ff0703fdb207b9881fed918c7aaf981f0ff6c8c4390f5ff52f541cbfe8c401734e52c0fad9ef675c047ac170767354223203ce4479190b13010caae001589624f22221ae220e014ff43ec6861e61601ed41ecd80e860ab025fa1380c8d5891b1038887f80f3588cac616328166f0ce96c4446544570866a5a879858661e8ca4613a19a8653f507cca1f6198f615bd9c42eb87c3d8f8083e3f88818254a52ff0f11039903cc6c7504c177e0f61403394b0021e2c43f3413757b651909))))
(br 180
(k 8 14 0x1940a0031131328c8018798030f3310e496174ff43cd950c1498994642c0220262550f818143fd4433b28ca0501a08673f50fab78f46503e061fe1a5e278f61488c3dea86aaec81a3041e1ee08cfec1ef5b3d4bf82fdeb8395f3017f1033c103f70514db87c89982198f472be6021ee208827f61eb3d4a9846138a41a33c4c150c16faa26ba2313ccc4544c401d75b2828f608721e2e80e1f208846aea22f130e4bfe03c330443cf063edd50a13d51e26099fb8435311305fc8794130fd83c04d0d4c12f60302ccc1901efe42059990c39092301652b)
(br 153
(k 7 11 0xaa0502cf3bc954c40aa602881911ec2839acd48a90f34f031523e05932f07c91004f4340283f221f25b930148c31e442c108798880a014840283e6a49e0e3e86046c40e0502c22aa46618eb9f217804f410d8c1c13d0d8c5e3e110f30d0351)
(k 8 13 0x93bd6f85672582db281a5406de982ca96a21c87212c4b6f6585932f08db23942972c980efcd913e44c19f2e0c2b29583ea00c64cf37c2d481937c2a590a1e9c81e00c3cf40f0f30f739c03bf083d23d1ae1f21e70b52fe328aa05c1ee64a78898079ce4050c832060642e4efc1bc84db1917075c1190b855302b7f0f31e8354eb0ace7ade2141ec2a7d6422561a5e1120b26230ca72cb4b0489fe846fd261e6164890c328884307088684348df8130f985930f302246de565889c6aa08332b0df6fe061e6221383cb7939499403111712282174ac4f31cd51191030f30b195131))))
(br 156
(k 7 11 0xcac81be0ac83c18e08088823654ce0b398f0236710c2ce40414b72a8a9412d58c1c0e46554113382c1c3c1c81fe7ac60d4431e9cb19fc82e1ed906bd4879c881fe7a0e023e5495202004f4119a976fd9c0c8fd8288c8798e53c0f8cacef8065d43c243a824a6329eb77b65)
(br 180
(k 7 12 0x448c9ed4801ac83a241404466dc0ff09b01230b0501ff52002ba6f6e0ea6f6e03eb21ff537fa0193701b703fea5042983fc042980db81f0ffa93d0111921858064854c82026e7206a200d047a00f9eacd487f8697854b599c140cd4d9c3401031531ec78020672021bc948ce3e1a652103d59791aea71e4f6e01387facbc9e81f2103a91977)
(k 7 12 0x1440f225dca27bb6b719790ce3944c98286edb0badc0a61e62e069e8591ff94cf6fd44643d60c481b80b530df6f51fd319510102c193d0f3903005d047a32548dc48d485879df818bc0dc640ddcc43a81a4c54a440f869ef3821809c83edb2ac3e027a00de92fbb50044756068fd481a883d1f0c807d0d44f407c84648143a903770ff))))))
(br 159
(br 95
(br 179
(br 185
(k 6 10 0x302384a183e08175104c07f88822dee04978a89780a2e86fbcac8191c1091829b839682c4e63d44b135125)
(br 86
(k 7 11 0x322706495444104819eb0649db42884889b2669b27f7a66ca385d3166813edd937173301d332575e3ea458486866ba55d8c1f6f2d67fb4bc47056ae6a0dc7c2b25ed09a8e05c44dcb41c0198e0717d8299abc1fd8b8848e5a0387f80c71d1c5c64364dcd5511111ac737108b80ff5110754d553072b23)
(br 75
(k 7 12 0x24cc2d2f13668c10906f30f5046065e363aecf02e5ba6065b4120dc8c5e2e26a20cc32562309411470266619c3d4bc7fb7640981337dfd1705e613bf582b2309464162066e265a2ebe61161eea60be3d584ee0ba8e09885f553049da7fdd502ea60d45a6e122610c7c0ff2509a6e2f2d5107)
(k 8 13 0x3301b1ea068c2233acce3d4af640f301fe03fcb6bf4fe4267e60e0245c130707f4125f162c55f27f258ebe680bb36c4940ff0b96a883577026be609e7831772fb330bf5753364ac0cd8a8928195106a1a197715c6fda3e0b804ec73c442e66023373f9cf09839680b96918ee0473d44261dc3f42e62663b41b9fc96e780b969b89838ff836a5d88d91fd0fccffc3725d8816918feac67dc5cd90cfac16a2c1687a8cedf5fa168dd3621bf75d88baf985521228dc3fce754771581f6d0960a670a1dc34a206bc1195133051c10f307f8381803d58cba3e0e0ec7c060dcec0fab8ca7a82d8f8c8ff99f68070489583da04984430494c1cac255123c7))))
(br 185
(k 8 14 0x134b096082d33d3fc4a760092d4d0765a1b12048381d83a7f9640725e303b890d178124f07db8709676be122dee43c1648124f02f12073b2d00e120bc0fda764b2a5600e0943030142f5f5a8680a477a225142591403c1096a89801c2ff84df8807099fd3b96b7bac82509094ec13448ae5e382072a3a876da0480913756697af8598903fc1dda0767f207fd988945591f35013823b03b579)
(br 197
(k 8 13 0xc40f1c7ea20c58479116f25e253510646e0afdace097b5b5940b8bc0c0b7a01c3e428afe8a2ba1b98e082d2f30662c5de43dd042d05aa201592a22d0f7d55e9922d00e7f6a02d1789610b544591767dc3700e350ba8ae9929ebe61efaaf2d60aa0605950960b7a02312064101cfde42ce39059405cbc654ca02e965e37a03cc3705112be6f2060f80ecbdb8e22c5c0775e7a080e01de85d3303bc9f87b81b87b86efe2ba2f254ca5aed037df2e819160d57f5161ee25410bc3596839fbce08485a2f5e818283da1f603feccd47c1b7554416a88511ffc789037945)
(k 8 14 0xedc708a5abd00de504588765ee2e8fe958478e08c44ed91114457904a46565a8208d7f409589c85f55fd4522d74fdbdc07fb7b8240ffb10cf0704ba8560485e5575054c01d3fd6a08ebe54ec0395ad4e71d8157a2b950901312510120d6def2aa31207f9ac2eca8483a18448f9d824340f8b8a2da0ec7c1fb411276a656478e2f85e3fa1799a2e01cfe5b23ea0be560387fe98bfb2dee763641d6ad60872d2b07093f0a2da16a0443ee55e44ae487cafb405ce62c1fe5a5e6cb342ecaa89166b07fba838ca6700ea65f2b2341a9))))
(br 103
(br 101
(br 179
(k 8 14 0x16b09561b96a083e0c9682fca99047ec1bc864c636a8dc423317be2032a65abeaba0cb26bfa13001ebafe84d7a208798110ceb856424f263e368de420657f51c94270dc8eac376992a498f8d36f734ecf7d7f44987e7f7a62124d1c34c1d272a1ff5a6e6066e7215819234987e7f7a61be4c847908c220a6e265b620966f1390845e264a09c4c0564e42df261b5ff4647c4fb0b6962b2724c35afe4d2c56422f03dc051318e0a3e22ebfe893c71f372d3d)
(k 8 12 0x12cba732fd87a5ac485ff0fd5d6b1120f76b0a712762781c95217316b135e639876ba2d5ce262c5d2fd12a4232ae816ca90c484d481fc97e92a5622e54e44b94f8c0c824952ebe007ae7697955fdb10196b6507ec128b5f5a821193c823072b955d0ceca2b0ac67e32a421e3c7530c3032ad88d6c21690ca86b2f31ae2c136b13823cabcc5fa08494ac27e389f2f160c4acbf62ea9aa4459fdcc403958072b1fb45aee0a08c993084561f81d12f25a24f241922de4565abfe0c45665ed09789792dc16b1042d8f300ebaa60cb580cca8e4840f5213ec407a903242d6bfe1c9fe4892108d260864dfdc1c97056424a4fb1c10913))
(br 89
(br 185
(k 5 7 0x163be5d18203d64c04244c01588f42fdb584a0226960c356af01cd)
(br 179
(k 8 18 0x613b988ee4724caf641ea2d2c169b9883da3f68bf472dd90035d3ff2bc5a4aaad8804938841409499b89893052e988211b8f81dbd968763d96c9a3ec8ffe396a2d0b46e32335747a0f80d53e502b0da50d43c567649c0bec5306efe23b1fd0ecffd774c5a8289c59a63d2ee68b5130b574c4169586e12978f9a2034ec5ab68fb27ea00b40d74ffc16efd8e98aa187b52613968289c596a16ae9882d1f0b43b116f65b268fb38e2581d97dbdec85624c843f1372d13d54f50fcc7a132fc855a5b4ec73405a1ee6e265d0fe814c3dcdc4ec4c40673e252b3507c7b42a3f680ca39180937332dd93f019dfae988a935d973)
(k 6 10 0x16b28641dc7d9b2be6069588b6b65270ba3fa24f245a560cbc9fa8621695832f21888fb33fa1880d2bd91ffc7024fcd973)))
(k 8 13 0x6a83d61258615ff187044e2cb52fd8b5092d4b56416af25ac20ad6436cc30a2c24d509ad408bcca9681806b540a5a091365890252643ad7b45d07b21354dd86f2265a0e0cc7e97b12c4213dd500ccdcfcc4e3d40b4dc4cbbaa6203ce9968fe4123b8f533d90cc5655b08084671d2e26d9091afa6310624e35d540a4200c3eba0f829b89826099f9ac4d314c4f64cc0306e26a6264846fab565b16024766e198b4354b4bed1c0126a0296af9812ff6d31337b106656ed0f68e099b96ec9da3c86abdb7b908d52fd372d3d0701)))
(br 101
(br 179
(k 8 14 0x1bc98e439a5c73d73903cc7a608f40bf4de3d4de25ee1a1ccff52f628a198e61fb06a3e3596e7e7c8070f303cf7c439968396f55a9ff47cbde3d421472dea305ccd4ff4359f85ae7b61ee1ccd42d0c8cdbd41b90bfe86e3900c372d73db535d3f9156d60530d2f71573ef62739a960dc3d466cfbcb92cab06a280e678061a072f7037cf3997e8e50f327b8dfdb1e4d5cf054c498681c60b9bfb87bae99a1165a5fa5d0372d2fd537325c0876c250f7732fd0f33d0acbfe24c0ebe619aad7fdac3308eaf34014d73cbf0dcb4bf4e70f8175dcec57f40f8ffa5c0de2c10af9a9e783f8aec5e0a7b86e453fb85774aff8190dcb77c05355f3b16b0576bdf094ac12e5a0a3ea07e661a075d370f313)
(br 197
(k 7 10 0xa91e5158217b539e54a28557f7094f2bfa006bb9f17829ee22c0dcfe40eba3f6a600642079500e3e03dd740cdc128bc345d071754c2522d3cbd4af043cc210389e09d963fd3d444c98f25b8e589f84210e781c5597a97ec57fc1fbc8077a8a01c074f2b5e80e5f101cfc079779c16b)
(k 8 12 0x1156a114865734e62d4340e1c994079afad4342eb983df897b89e0fd1d83e00fbef206e7b6039565ea5f01ed5ac2999f5c49de9135f2a669fdc7a890e57fc8a96047bd8919032b51f57829c48c9fcef83e961a00fd5f107caeca8382d272997d96a473ca857954fb99e7f20afbed62f879afe8185e892106bdf1bbc83237030ddc633afad47c1293b6cf21c873b62ebca99586893953a806af159c80f38b0298798fdf79fc8950f71cd4d7f5741c44939da2b0af8d4c5d5f65c1)))
(k 7 10 0x1260c1130def2f50ebdf6a00af6ca2443c4ae1c1c364352ece335f335b24b89fb3f915d7f6c41b9fcae87fd1bc5bcd7cc1b969fcec81f9986b266e260e01acfb206eba1e64b057321d90a8e2b0dd9335f01))))
(br 103
(br 171
(br 173
(br 95
(k 8 12 0x1b21f9839fc8371f5198238fd907e5a607bc7ae8086e5d199ce33c7919c8662d06e1bd89c853b24608f641f50021ee8b0041c7ed741691866230908d041691d89ccfb81a630da1aba07c04372d30c34cc085f4ac2937235fb9f106ee701998ba1776d6e67da0473103f3116f37392e99969b2014dc3d4620ef392e9b969091ca81a0697807d43cf2f542d8b3301fc7a938418f59b63192c2649fe380f32d21230b)
(k 8 14 0x6d8bd4230108f23015fb023aff2fda5584190b42d5b8b018224d85b7f3ae1f87a8c48ec4e411c5926236110423614f106103931848c3cc2c4103926420294f18b9b07d040e213ff5d08d2a0343fe95b303f4fa6d83e3f71e04846c611908464988d842363aff0526e11b3cf88ff8931f9501d9006084fcc77109ff808ff81b8fd80caae86997ba788bf35209e27ffb20dcffc3ea07d53c5ec47a78ae80f5d5333f30cc479b87e93c6c4057ec042021e646163ae020b40c51e731190871f52f0d0b5f))
(br 179
(br 101
(k 8 11 0x198b9b22c46c20d8fe8244f24c0523bd046c263ed1b556118acb4c4becbdc2d3b46207d8d7ec2d0b62ce56c1b968186e2fec78279b1fd5818cdc1c35ce4dc0e6ced0820e03373f2d23b1064930cad8320626cb441b5230b0d60491b341f76d3c6e327f20df0437b704990849b87b8149b87b8370f70df047ec1ba9db9ffafe8dfbd1b99a9e01e6cd5f51fb5316a32d617d54d043706ebfaa62fdb7d4e416bba1419211fb3ffd35d)
(br 89
(br 157
(k 8 12 0x852d1fb07d53c4cc1f05bb66e2ecdc99f98521ff4cc4706199ac231ff05e982d3307fd6c29239197d87e8d3351685a768b67c7e43306e1fb332dcb036326b04da805d78fa83eaf604ae86e6726a602d2c23c356c47ae04b8102ca5fc7060c3364c7c13c7f8bdd1dec02d7ff4c293e9bf1e5f61fa6980d5f32fb1570ef60347c4ceba23efcc3f96bbf8b4d6c47848b48ea407e4cbc11d78ccac109a8b68e0169f659e3ad8f968fd82d631a64ec20dcb67c42f9507d4f663998c2bea0b6bccab5f5cd05ac6198b53b73ff)
(k 7 11 0xb423bd7697d81b968647fc19b58ffd4d741ff8211fd53230b01fb3ff5d066793b9ff83ea986e3f67feba2997eec74f340dc371f5331e4ed3f32fb0373f31fb5d03f1fd190bd58300dd7e4ccfcd7ec4f10b4b08f0323c060a5f608cfc1181968591e2388f6fb08f623f37b032fb06453230be731))
(br 83
(k 7 12 0x10a3f6ba06e5a66160cc2c1985eaa584b8bdc7e65f64baee9c58d50030fd6aaf997b8fccbec0cc7d7542c3b807eaf9c7a85333d52f71aa3ea773f32fb067aa17ce626a9172e45aac5a354beccec41c2923c7e4339f07ed44c9983f33850cc12b61a6a8da320c8338e9933ed047630f7aa820e099851fb6f3332dd9)
(k 7 13 0xdad117edbc990f53300bb56d0272b1aacd533f1fd0d5532b3bd8824cc6402ebc7d4125ab680ffcae1c0b049fa9998682e819b81b8184316820e2093227089f869d7cae8336203ebaa621796665a30831589cb64212b0259c57959b26f3ee01cdc7d6a95afdcf88309bc442430b78616f8f51871cfc9b22dbcb1212d95083d55d0439b62a6062425a1ffb0810c18c54c3fab13f0b23))))
(br 185
(k 8 11 0x585f607feaa5eebf6db83017c5e085a5831979ff81fcd49ffae83ff5fbb1cd0ed61b3038faaa6080e7feba42857920fa7f620e5a99214e0aa62c64c7acdaa91807363b66eb617a831c7a9f9187e6d19bd035102c210dc3624b32ab180e168fb663eaac4c581605a586e01436cc27a7882dc91fb558905b120ef6068c91fb5509f9d307ec843dc42beaa4c91fb3ff075d24c0b60df6646b968885d375b11204afca5464090dbd036b037890d01b02c605a732a0345b1217160380e7e62f434c92d7687b96a205b734320fbdf125a44869ffae97a12868b40c5f00939c747a83f6045a8484a84829798b53f224263d6f40b4dc2d08724ae7c405014842d859516b8e210b7d231b)
(br 191
(k 8 12 0x11ec82383010daa0a9e997624d90c5b31eabe6448531fbcd01c0b47d412a712de61680b891f50640c30ca94c16471ea7f21885a10e161a3ea16c5ad80c29c487e1647ae5e8fcc0b54c8c2c06bd87eda62f4843e9fc8fa87d3f93ff5dcd02f0d5f90a64716620471f27fe0b4ffcffb1ea49902129586d98477d02d3ff232b55192252b3b40d5b11c098ecaf84aaa9180c61254c4e41887e823bd0a4c54c0def80631954f890640c8b58d6c5eabfce632062be6cd7311363f1fd1b309185811a4ef57c40c8fe8230f3cb359fc836deaf881fbbd3f9531277a7d4f5d51)
(k 6 9 0xe584320c5e4b42f47e4c815eb18311916c5ad831412f64c311b6f4640c2d498bd212f46c657422d1cc4169b95818e580c4e3f29bd003291da3614989386e3111398123)))))
(br 101
(k 8 13 0xd10501c988c8b0938b18c8c2f5c050148c00be81ca8726e5a18cb560c48180b1b819184210df842c18902c98d60583d016bdf0046dbcc68109e76e2c0c01808fca83287b8784987b94824c84bc41f13cb194df89b1ec581809b96ae8a98b0441f20583901370341394f42d02207a909681744a92a744f43d02ae837210881c9879052621f316169e80f7543721932d0036ef2ba7081f374a90953120047d6ada06321b813b7b3822160a0882d013703233506d190300cc6a94bb28728d023b11907f3e6fc4394f0f023050d40c3f2a001b7ae99c8d3075d1f3701ed)
(k 8 13 0x1b26aee37c0c41b4dbccd95f36b999b20314cee66623798310fdd55d2d0221f370172a371f701c2fdd507c06be61e9fca7bf687701c65892d7b1dc44ac968190600a789ec834481f68793799123f91f52d11242004894f74f107ec780fd2d3709007e96eac4bbaecbb5906366fc016fd3c60c04066077e1ee1e24cbcee620422219c04140fc5d486e6fd2c83ea37110d2f01f276d0d71e37197735106ca970831f7b174c45d030db0f75d650f1ceca0fca9061f3701ed5f)))
(k 0 0 0x0)))))))
(br 140
(br 159
(br 103
(br 126
(br 146
(k 8 12 0x16c2cb784b6f0fb2dca8591301d4d13df030617f3078886342106847c201e24afebf8dc94454f5903ad04216c4514ec03c67d650a0325001d7371cb26421e25c4c212cdbe543a9e3e26c64139f834327088d284b045bf4c41b06a24928a1e203f8235dfc68277f358e3d93be501c4484d411001ac8ff8c8fb8628fb0be1a311300878800d6422dfe089f8979827e5019d159c71f74d04693a64240efe60224f1a6a42117646c93ce50adfa09825d90937c1f62cc2e397d92e8fb034752a0681d593113b70eb110fb09c8d113f14b6f79)
(br 162
(k 7 11 0x22899218b03d2f10cc88f2c37caa940e86843bb86096e43dc004ce340d87b81e58424b8fd81d81cb8074c1b19aa52e07b80a2b595217fa48d210bfd24690d281b21c36fd11aaab52f4bd462d2c0681a9efae5a8bfa428d8984379986a2820ada7d8df8e429209602061f0847ee0505f63992f9537)
(br 182
(k 8 12 0x214f0010e898039eabf2006cca25fa2dcaa581ddf002f7b24a87ec00ea97c84010ea2a5b588a589ba7fe6ee193c1b1464dba42261b3ba63b1908968a0206355d9154251fb4bc313f25113007645eafca5a292e4b4f1d00fb4d8b34fd1116f09b4fb5b6395190040c8857a3f01d90215f010f05e660cc2141dd6f51545f0125134917ac65e93eb20c81fd222de2f58c026df69f11792543dbc3ec5eb18184fb1bed8c84b2004bef43bd871fae96f113f137)
(br 166
(k 8 13 0xa90c31ff034a9245400a240d1db94b0857abf358733125d86210702316af7618d667a72a0fc65cdc0d34f595bf112fc7c57a96722480d970ac48d125c02d72a00a492a6e6207c53d51a00636fc6a022debfe3d8505fb7a06968a06fb510a7d84b97bf8d0c6421ad66d71c17d8c340adf90ccef97a1d83a37aa7aa5d3c1bf0c774c332cd7e400df8670a5fa1dcaa5c58b3031be142cdbc96fc12f58216981b1808b792dfca8b92cce6fd2f2c22bc8232a022f3677e033718f6a639045163214913)
(br 186
(k 8 13 0x11242d7194a87ee96bd12ab2f20d7014b1fd00ea8cbacbc9b839525fd5a67ee25de82ccadbbc8594f00af44f00af404a78057a9ee7e200a480e074c70959b779371302ab21646492f224800afcc79a5de8965e978259880cd9ba28451ba780cb7fe398c2ce387dda23fe4c847a2318fcdf8d5e77c6fa9407fc4c3c3dc15c303ddadec27c69ac4f1678463c316b1a230f7cb95234d3bd4b08a228ffea96b8e087845e82922298f8604a788a133c2821bedff278eb38269916f44d9363ffaa1eda71fe4dea9c8591f9c7631955)
(k 7 11 0x3c311315232720c6a7641312494977a098bf4699cca813b190842de3349004597080109df93b7809b78d57fc26615f61f6136f11190598b735b92c22a581097d9aefecb5bc8453f12a4d43586a3382064cc956cb5b19c800a49f88d7a93573066961f8e58334b6bb955))))))
(br 102
(br 146
(br 86
(k 5 9 0x1c30e6f0b68539cec6a9f7ca1ce1179eb567842179694be7c6f06d4a5e4d990ade16f23)
(br 73
(k 6 11 0x4287c610c9fb8bca7358741bd667c465283c49c9a1a888ffea8778eb78019a8ad290e7ea0aeaa7a84a12ec8de227cdebe214061c9411053ca581aeca25acc2874fb9)
(br 203
(k 5 9 0x12e4b8991e4fc4bcc3ee4b8c56dfd34299c8d66197071b230c7e9c81e5bfbf66e46b9709)
(k 8 13 0x1aedfa41080839340124e871d130fd4de25938aa7a80249d6cbc43789c9521f8f84d444538a8fd46b30802a7ab32722584c08a5b7870ca84c461c6c84822964d99b921c877f21d4c6f43a7a90e0770cd6fe084541f90153390270e1123eaa7871debe536f4b2b536e422bf94c01d682143dbf481d3d409c38877f14e26a69635a6dc9622cd15fe5eff53ec1350f5e63094cc4bd40dc590e0426bc61fe14b084249a4e3f8227f13e36c2961a84b781d610313515054e63fce1138151fd0e979fa86b7f07584a7aa13e1c1ac461c429635a686ba584226de13735fa439240ee192ed6fe43b8cbe6dd0423a2615534fb5f1))))
(br 166
(k 7 13 0x10f861bfac24c2026ad30e54d5fdca59f0cdd6bd090ec020eae7ad7ac20af662bf1b7cd4061fc297aa580115fad7a9626654b9eb5eb080e7ed60f8af2a5e95c0cdc2f57c04bddd0024a4529c89454f515c62073f1549)
(k 8 11 0xc88b7bc84835e103cfc0983d7de5248721cec619d94ac296370e7ba925e24809457544b7349e109299093c2467ee593f26463372490aa507ce6b90f72a9160862f0cbda51725eacd0f7394b2fad043f08e8c89a25f09324cdc88cfdc438a51fd4d19153f042084bd63cf849979057a51915090c4a5150aebe27ea10fc22a0658c3190b7d889250c517847fc538aaf8ea8011881c542bf797c3cfd2437e555ab6bd03a9eb725c583bb775824229dab52cdc309fa861313f492f03)))
(br 120
(k 7 10 0x10ed56b4109a958440ca880849ce5e1c11ffac64ac210192c212b2f1f06b6f90911a2bad2717a831e54ad4b8b51b5144442101b9f08cae580373e675b96326b62d2ccd1893636212b2f05)
(br 114
(k 8 13 0xcbe7154935b6a6f82a9de586cbcb58ecac9e14036c6ae24acbc84b953c8577959e742859c29d86a01d2497ce64ca8ad684f3f70de6c07a88546363bcef865bceff1800e9813d32ba7d9fbb7e143704a35191503c45351ba485e6010dcd6ae6385119cb0979590306f79df027f2c7f6f39e75fbc8bf2f30dc7dc3792f3d6ac92a139a8b35a00f7c73b1dfc4eb217cabbcc2959f8126b1e46f73a586f1595cb018cfb7ca84a8787d9b82287db781c8ff833cf96c70bcc450274e1bb70fb0636fcedeb2f237a340c5143ef4410786941312ca725d70ffc0d894ffdbf51461316fe3352b11)
(br 90
(k 8 11 0x729fb8aebddf03018bf8a81e13f84ac450488b4e2a66114c41e9206b216edecb591151ad1351102118e937f2b20498e93be2b86fbf8ad588a667e060ad647e1d8fc3bbf1593d6c28e7e104b01493f09636a7166266af20363652405671c015729d6e00acd2f9c00f088421b3352b0ae594915cf213d6425c131facac0f49020b78a293c4c4f14c84754784c703d245fab3f031f)
(k 7 11 0xa36b2e167325f160ccbc4be490e58282a90a88aa5e649f80097c58f8330ed86d430ccf2c1cccf5d93165e6486aae420a961d800a59788414dc2540414029b94e07493f0b2c93f0f10fc59e482da846959381b9d8aee40e20a49f84b3b12ec41dcd14f161ca58dc562cd651a57491305216f))))))
(br 109
(br 126
(br 111
(k 7 11 0x9fe1b06303373f043590860b869fe0d762019bb0cfcfec3435818d75a0083c00b5e9bf813c5c3b50836a0921c6cbc0878aea0d7aa734363438681540c8905c5530821e02e2ba85dc56bb5152e6a21f81ea0946e13fd7d73c4dbdc5f53af082f1cf3f3411b21)
(br 91
(k 8 13 0x1573c7397c3175b2421081fb9736485adec07b0c1f56a7b78114f431dea20279e8236420f32f864490b589e25ae18411b21cb952a4e60688e5c5ecb8fd8615f1016fcef0dbf88d63f6426e81e9739c59780f8b17aa7a581e119e70c29c9882362186908dd530e8db0cc4d741efbc6627823a8bd43b1fa7208e3851c1971fa7958b6953c85f5a17e236695050079a99becc24f116f1f21c1a14ab6fe642230337)
(k 8 12 0x372b11007f87bbaafa985344d82bc306a1a888261196bea16f4d84f46128856158f8798a25ee4f8ffd8e3c92a0a7fb86869a618059b0f38686184c52e2c61ca9de02bdba84f0531cb30cea790ff06fe8819ff4d86d76a1acd44f13e544fcb358dc14953583fc6e3e0f2869e372b111d18752006ccc3a96f3288463173d6403fd4f1484119473c234b3700ff1e4ad4f153f5414f0403620dc299c84f0c0f146f76b3f0ac2b3587b99e1b8980ff2f1d487847e6a60276e1366e3ee4b820f751411b)))
(br 102
(br 146
(k 7 12 0xd6dc4a0547ea9ea618fec43aa0a38201b13581fe179ae29fa480798ad28428910cbdc07997881e7d230457be9452bac7e9c82f56b02b820a97bf7cb84f6b10eb4fc2456bbc00d6ac93f867e0f1088f26e9e70c37e150d5a35d31b9fd87ea3f0861e74a7f521a70bc86210213fd31a18fd53d443d50c27f5319080471582d5793fb319350c2f87391d)
(br 166
(k 7 11 0x21510576f3f090c2de2ba18e810a8d384bb7ad68d46f21c28e8089a8de12611d2f54b09e12288742b55c9f2e12962c4265415c42c2061084b84f4abc28214325d9a4bd8ab9aefb581f76107e022bcbd69b803f48716240fdbd5c0fc4dbc861453a5456b410a182a10ea9cc6f7782f3df633f573549)
(k 8 11 0x490fc429fa48125bc56d0ac20ff2f4b09226379445e3af224842cbf18fc51490423a5e9629d3d6e538a21d0fe9e2d2c1fe14e9673929fa48ad686187f9781fe03d4fea29d290a8d381fe358434a43510689c97b2e5ea425e3a218a715288bd52c086579725d3f7de5ac5b2963f47e10cb9b848c22f021b5c51d7de2a3f54f50438a2195c44e2908570f110f08ff889c55f1d51be9f3506eb20097d68c563317a43fce9613f4903)))
(br 162
(k 8 16 0x492f0de2b2117e69341b8429606c8524561ea036921ea5e164ac5f3e3e13c962a0a8dc77a8a588713c4a2a9eee12b0908225c9978099506e7e227b80f71f0f6f7042b3c20256360d5642887e18066e64882de422f493f0d30f5a907e99e0216f2e3a9e12eae44a7b3c027309026434e0577564e7da8bc762c69a786a03f4753e5dac288490a1cf4d2f923a10d3804cb85edfaa71d2f52551a46c7c81fb8f8812af2a0dc6a7881b0774d2f2b92219be172c0fdbc439d3a900f5570e53c265dad2c0ecb8426f07a809b89e4398cbc9a15cfe77e3506d8c8d932190958048dd484b0dc4c6c04a7154905)
(k 8 12 0x9fa222044ac7c4fa7f95c4f112fc5fabef85622024e4111307ea579a5ea420a2687c8507c3fc7ee0ae9227d9587889e9ab202a7f3fb06d5c3c47f4ddf3f1963a491644aace193d3404c4895cf0fb094e6b24b7c84bcd2f5210503007fa08da7cbc07a848130f5510e46a5e0a344b20604f1b0ff2b1f095d11b09f2abf6f1a829f83e34654960a232607f5703f565e43cb09679d0a0244fa75106b511be6a36ae37490301fcfec3d4f26bbe0d99ac20ff59006f6f7c1b3f75779852b3f0597f38d3cbf372b1123))))
(br 106
(br 126
(k 8 12 0x3043a362880d37bcaa1c6ee41d46c01e599dc849411257e41d7f25eb051b101a7e6517f3d16a42172fe1ee03d54027e67a921e81bd60fd88eb981f57588237066029762be07c4406f583741b15f1d00139c6973621e23841d55b9107ad7d276406ecba5afad584872f84434740e8dd1d4b8b208d81e22105e9f897ab6967ea9ea0beabb2827349c31cc186ff2ec3ba07a4afeb352dc806923265e2420783b2e2f5bf42f8ccd9946e451734b8b0612f10f516e1c2f56c0e9425c0d6c84dc0850edfb727306a420070f72737f3e5003122be420940e956ee4e65e2bd4909)
(br 102
(br 146
(k 7 12 0x4d1d0fc6cb901135d707892f5838cd786dc2b79c6aeacdeb2693c043ca7ea3a97862f86c3a05fe1b1b94b0be2dd8dca687e1b0e8253527eb6e7af64172723e2e63e4d694e71788b6e73b308d7941d4d6944461a94fd2e1b0ad5fa5b99909)
(k 8 13 0x398e5d906a7f2b34f3b0b3e72d9d87be7374950f5b614b1b86c8f4a2fee62892ec425d88d8d9bd0358b87111d0ff0e67603ced6c4b16f66145735490970a0e5cc5cc7db8dbe15f8dbe04a9804a7a9cb7e562d2c5749350500ff211d0fc6c688e81fe4bd60aa6a1fe0a83d249e1f86c3a978615d3c295fee4618b4b0131fb4f09672c212f4ab6766e1d4d4c29212062b93c2d9dec9cc049bf4d92f4247a1ef72398122f426944b8ee1b7e8e609518b4b0095b1c6b69605950c6963e012bee4f5b03370e77225bac4b4b9cf0c743fc3be9477d2de84837b21d34b7a7e7349ad))
(k 8 13 0x3ee3555124492f585049b9208d8208db08360f116c8527853e3e0ae3fe4f39c5972965c88d992b849b8734b490507e6612dccf41ccf59a0a3a0770cebb9056158feca09867e36c61fc0f9eb5f0c221d90870c6110f5897cdb11d08524588770c54eca0807a7d89b258906bd7ac6cb1e19f825ecf5dc8d8a525e14210d8f8bd52c0f819b810bf9c694b320dab9585c808f88843f5c8d985242646b4122a25612288010f50ad050fa5b981f4b06362eb2bd95f091212b09b92b5220843fc04d8884ac7cc315b160966d8856420a3a0440f87f84bc915cfc8e182425f5826e451758912b0907c762bd941014094b6584b1f0ff2645f9f2b3f1b93)))
(br 112
(k 7 11 0x9f4ef20274ef26a1f986920747c1f3856644a73f09031910a7e55055491facbc80485109e159910ccfc0c8c0a2c93f72f907a80909213c206b3222883d40c83d527840fdc67849251031f2e42a5114524fc5106a131614424b56b4b144dc5149318a204c5804dfc5a583a6e192436a51496f05ad)
(br 100
(br 102
(k 8 12 0x133d7720e4740875bd69e56ecdcbf91210fbdaa029ca5c4f91287869ed91d611874e568add92b1ddc9f86607d57c09cdd16d60bf4f5cdfc259e8c15fd927d881e9cc5fd90f76f70d6fe7e6a5ebb90c29e7309f7261eb0873f31f72d83fd4361c30223f12f3364d6191f713c528fecadbf8e9683f8af79ac25cb86e7ebe0971607cbacb8a52d02ab5cc741d00b7b1fa0a861c5d283ffc32197a8e82bcf25afcbc482181828219640d3cac43005b3432bad10c8a2543ad607d6cad3c01ad9b9d81bde8fb85ed28fa83d445ba9adfcc6b2f35b1ac218b432db909)
(br 126
(k 8 12 0xd8be03013fcfff3e5d7d840ca88c1975f09717724213fd2a5e2b506e3ff0f5b91b0901ac04dc2465bf85f7fd927dcd8998197f032fe0ce18063fe3ee3f1097d662208d80c515ff648b229e43c958eb2f119f2e7fe21e3c5a5855c7d9c304bbd8fd12c433fd09f124b3ff9703ee4e528ce384b0882089fa86413c586181e397a72320cdfbf9812659984e82192f303709279c9cc4dcfb1cfc4e509473d3394dcfcc733ffbf051190063382ebc700ef47fc7dc064bdc30e0baebcc15309ffa78b3051ade49c61c343b11d)
(k 7 12 0xa73f037866b09eb32a08b673ea1bf877f7a960a3c8890901679cb65f2c709e11f024fc0c640bd42734618d825840ac7ff1d720ac9c2109c6ee40f97e0b9e0281cb84c480927828fccc279fb744bc48db270fee8482ce58ac9c16c9cac7c74644bc482f521dd013123612c24a217a8fc1b449395dc812e172c564e0bd654272b051d43ad)))
(br 91
(k 8 11 0x1240ec283a420a0741f6220e9095842068607e36249a8f866164ce447e06320372266b501be1018f8c83210c9f741920a48512706a4e8668c88e90d680f2b01a6415bc685271d61087c6086078e4191088a27e364624877c23f075e40dc9c1ea144e428a5b98972fc3c75a4b8fc1bd29fb826cf12495647b1994b1fa25cb8ff7c0c39c586aef6b04be947e9c86a2d5afa65e246b015e96f8b330747e7349050d)
(k 7 11 0x2594cac06c488c119b8ac6e9d9ad2f0d446c10d680d62c3406f5a782b0891669098606fac8c44ac0d034e762108e6399fe86e1a88e807c0d957fad210ad1b1e55a1a43b202bad190fc8c6c0d9fab434016b435cfac210541d87786ddb20547f4051d1ac3baa084753d40a819fa580f35029520fad730dc349)))))))
(br 155
(br 180
(br 146
(br 109
(k 7 11 0x149fd93fcfc09829089e2791c30bf9dffe88161f623cf8880a029fc9827efa14527e529c69e22462941e8a87b4a8e1161272250da78887f5d1fc7c409ebb3afe861fe6435ce80237371a529fcc4484b4890064a08b3d6e62264bfc21e3550944580ce44e9cefe1a7bf82310efb8414cc76c27dbf1888b79d2497d286fa7ecc94a860854b668f11050d)
(k 7 13 0x9c74330f11b2091d024cc440b346d7db7813a2662285190091133062223a46026140a0bb324388b95fc2ef288b0911a50d2f02f52149014662f9304f0a3208822761f8495404f3c67f4ec9d954a48c5382686110526417d2889fb84493a19c607ada64874a120234a260518c11a5e3550d0b08411e35c266212d026d8e349b431d2d1977))
(br 111
(k 8 14 0x270c8c33fbb50aa2ebfda908439fdda80f51658cfe1ed8d06d4841c012bb9e0ab461e2674a03c5cc18b9e88cf5502acfb1878885cc3e48f5d7f2f0ee3b1f908a2a120b2724a33c4cc41c0bf9425590d0eeb25aaa060bc192f58509feb50548c1c15093f27c092abb80c7b36a9fe860836a86420e5a8e138c3b50382c8c0869ff6a18ed4841cb4230436a0868773b5072d21c034300c3c87b98386bf81a03a1c48f2271f81b3f230ec0f730d572913e3980e7e0fcf6c68b024cdbc09bd90ab8689f071fd809bd8f64e20ca4e67f61609833cf20c267fb86ae1a04c07ae225ec06ee04ded5c1cb798decf1307214305)
(k 8 13 0x41a9839141061ee720ec209e720e120a043365211a3f64210ad51d5425d64e414b4028389b06c841cb5dc25c3dc4dc6b996801e35ccb5dc034529bcdbfc841d0c01c24355c177c0c6864e3a3b8431d2d470755606320099f84ad855e34f0fcaa1189c7e13ae7600e460d7303411df9f9d9dca403fd094cd29786817efa784daf883ce426767e0608320bd978882f438026fc7c406966422570d00ec204c3424088381b0d1fd844ccfd0c142c119f85e1a00e7e2a77290ff)))
(br 153
(k 8 12 0x13c01c74921f2e600fb68979bd24d0a0c9f880711045ef9d544f224be6a6278e804224fc4b4016b21e1a2de7552b024abbcf3876bd2a800514059b9cdfabbc919122d524895a8ebb8aa9b0aa7a1e39de4215589072d2904fb5094543c45469640396a7c4813cb41cee1301b2d4fdf8903f24a16a7a29b91a01b4d0396a7c482d2257dd3441cd9e4a516f40ebba140b2300abfac8789a49890d09f1226d3c745ca7978b5492d4c3191d77025d657c51a1ef120f072d5503)
(br 177
(br 126
(k 8 12 0x623a0ab1a925e0e83a1e62f4c44292ee0d84687c88c1d2446aa8108fc1d251e9407004156d5d5dc2ada83a4bf8788d07d85606aa1b29a2f450d11df5474ae351c0f57ec8e0e6f360d85b3709128121b4f6c8371b06aba8c8d8e8091b07886355b50ab6a2a8d90a4bb847a3b78a9476fb586b3fa3c07eb5815d51beb78e868f6a0b76a8e5521490368e5609a2a8e1194837fa6c841ab62303370789)
(k 7 11 0x1ce0ac8d2615c46934705e01f951c3c0cff441fb0077a5508cc4032a82b159910d2a289a2698884049183a444d278905646af0a1d85aa0a48098907224761d81b53879a0a48228798ed051256160d96a0a9f83ab9194803ad8ec00abbc8483c83c480a83bcaba4804de978161e09ef3be1482aefe983dc1d26240c1543ec061e1577c4e13c0d344907892b0d))
(br 171
(k 7 12 0x520dcb9471308e03d114858472d7705a52498b51f643c0b53c240496ec8068dec85514e445ea461486849242c0a52432060d81fa3a0840d24b5de240cc451c0b0d01246f8de724007dff3bce7859480b290885a858d924fd1c8d5c0b09e16bd03f216134303006019c9542e4c2784cdc092f0742f3717b6a2149772d05)
(k 8 15 0x154164cbc04c45019305bf0b0186d51c07ba3c68a93905072d0891b2d7701c4606cbe4c11e248d05072680705111dee40051ddc44a39520a0e365b960f23a1163a5a8e0d81bb8c80058455030d02244b5b3d864c142dec1d21fa01070d007794723364e616ab20a39810b58cded5635dc1087923a0dac6811dd5ec66720843dc4c141cb401a05cf0b3baa81e2d41a43051316a5a03c3dc35541c0d24112ee5b83d120e5a044aced83dbf381d2d4481d8557d979077e719499b21350c10c6744198cf3c6bb9360f448396a38450b089590d030379c3f109b120987635dc4d022a61d8d078396aa801070007463d7e720e5f86672450b93052b)))))
(br 163
(br 162
(br 166
(br 188
(k 7 13 0x15c1e15edcc427eb2424d59dea36e6209fb7e6d6069fb87e0c010076c2f2fb8fb81e3fa17e83f07520e49fa1f92fbeab0c010fd174f101f12bdb9880200b788c60f44f434c3f4c4aa0eae4040c40475723fa00d6bb79710c1d57d710c03a4ab809a8d6db063af7206b2fbd75b98cb9928d07987832c2d3f664b518cbe34ae022e6611a965124908498f8e397332c93fa7)
(k 7 13 0x11a5984a3f9618ce365c21d980d332b90ca43d0b486671a02274863a54828c98b87cc59741707f277267ae2e859bf9bc4ef06234c6fc07eb257219a998312700f6e6abbae021ea9ea418ad418af80ae8bb5e2198baa43d24a914e7207e4743e40467e487e47c109f88d307538666987c808fc8a7db29f8c1e0662e1f2037f1a354b))
(br 126
(k 8 12 0x7c498d2f031a9550740405ec6070b1d154dd01498d410431d0b063523d1988d2408654210bb1a5e070149074970464a037216fe02101070ccba5e934a6a254dc086340437549536a11caba945240cf3c2c2c859ce5ebb60338d2f490464a16021197f48a9f95b90f03b52bf258dc515f8dc2106a580f19f63e8c58599f06e538e993d00de3d55a81bba07e632b720f0490f1dd5c80d1f8858ddac04cc35e58620539620ca49dac25b9013f2317)
(br 171
(k 6 9 0x17ca87e2b9797f86853a59565d021195e578c0f1661e6e33c3e544bc900d370f832915d2a64d983449a71f)
(br 121
(k 7 11 0xf9010b9010f9350bf01e70037e0042c925f1b22b21565c5c859243ca40b8382124ab86623405bc5ca52c2e564d45200e3fa3160fca43e7a172429205eb217c6a0862ae3b23522a4189380a48004fe758c3e412d8c6207a9093831e390c04fcf42e404fccc1469372020083a3d24a2a08aa0c5243a06e1f31a5e02be5791e3)
(k 8 13 0xfe75162bc888d2e40533222c86df8ae07d3c4f5a32a0fc7a91510313d7fb90f4743fc0704ede4203a820c4755c840623bd2ae1a4a81e43a32201ebc64e2bc887e0e3a55c1d7a55d3c434f417039460249c57e1e31f869183e00262410b4503f230b350bd3a492a9104d8da72701c658fc5e9ca4072369c7c232b8680c65c023519e0c57ee646343e78c03e406340d571f2f0170110295d746827ab012a45701cf7230d40b93c6d3f180685af8b123170841aae5264a342f571f494b)))))
(br 180
(br 182
(k 8 12 0x6eec83c3524359f839dc294a51e43c63e52434bc2fdcef1e7919074025b1a01475d3f4fd42c141730e17fd28587a1fe5e1a1b21083bdb58665c875ec21950b2d144528b968c88817bda543307dc5fe078fd87c83a015d1b23a0f7b490d570008281dd7790d01a0a42921060aa23f07afe5a33005a7511d04e42296e481511e57c35242c2fa743a42ee0ee1ec44b5ae7405168e881a9078336b01490743)
(br 166
(k 8 11 0x459ac2f288588863b52c82e06772165f320077b176b1721d87108588968010aa489255071781ccac59ac0107bbf72173201517958b0f609176b2e4b92f28858883a0ea483a05424cc8b21074010aa4b19c801495d570d1ec16a701aae6b2582dd700858e8056c55c340b006c4764292249dc0118a0c5a1067a2d53d63e4ffcb96f10d0b4500216009489eb66ba13f4b20e0083d0db90bdf43)
(br 190
(k 8 12 0x288fc2f900fb214903a424e01d4445e415c1c073f54fd01f44fd0c01c45e40f2174e22a20f21686274900b58a48082bbc9d5241c2fbcaa402083aa0e1715a73f2302e2a053eba5c58a853a5c582ed617d0c2de42407dc91603ee42dfc0d76fe13cc58eaba884aba87828a1bc802479e43d7c2c084ff9474b7918b8588bfd64540214475141d008076bc58a9c8797f5d57490d0722e0fe0e108b9c976542e8239b1d07021074b176b042fe1081efe0e07881f235bd908ba481dd72e654b90f0745f83e5063f225b9010a29203b64750401038766c5507e1e8301170b2d)
(br 170
(k 7 13 0xaaa24318ed48c259194e321163a11d8833c20702e9ce4aaa22f113641915023176f15d0de410ee42caea20b272557f0d9c3a5e105293918a52323e7d67845c3c93858e3630f2b28a011f097fb7c78860ff8fb8bff8ce55d24a508a3f20fb8f9049a58b0961f22f9174af65fe03d2f74e978c3a945c9bc6a42f4794ae0c3a50f19f2b8a50b11592f0d)
(k 7 11 0x6226c1d72108bca8df3d89bb51fc44741c110043c42cbd908bb58271d36413acaa827df01073163d6e908b8c8660880eff67b1d0043a498f6e5fc18c8ee40cb18ecd8d9311b2f6aa2d40f6c9fd8fe6fc2116b7ec7be022e161ee94074043e4072301e621a71fa202ba0043e4fddfc1d038462ed60bf643f90062c3e44607aee7887b501f84008788020f5872f3349)))))
(br 126
(k 8 13 0x9b06c9c8b8680fb45553b00133494dae8553b0027a00a48ec3c0792a778df16f67f21a55171f073f1aadc8015e8e72fd559b01f230d55ec1d047425402921e154766d7412a2eb997e31bbcf5237408adc0ba96b02c64742f4941095dd00800acdf8232b1672078819276fe703e5a3b22ef2631a2a83af607d2a1ba2004ccf63da2811333d80200216667b39bf8d000b59c9980899837888bc59ce8ca9880b1d2f4294349003be0085805c69883d2f07068e82a03834422f0149bf5d05)
(k 8 11 0x79110b21614e7255511107951110d81055061e54457490ff01ade0695d0ceca453a880b5f2ba480ae0e2a6e01d4e00a4879bc94ae8f20a28b4f021b283318b8687264a2d3949ddf80f8eae4bcba32ca4122950d0b2f1f3b03be514e485e01b525e620bc521a77020682e720680f33539c9d816ba0b7e0232b020f87f8540bca80b9ccaa2816ba0ba3267185391834eef43d9d8570ff1d86bc82a42c4b173b1891e485e00eeba88bd38c8f20ff007ce9e55ecc0f393b0d1fe7))))
(br 153
(br 123
(k 8 13 0x3a24d589b14b248c0968a172fe035a3b5f23062be611d2b10d4a5f2a48122d29aa819b03caae095b2e4abe46056a91fd10c33b617c8c44589921e6b9db91251d51034ea5100496036b4940ea8a2d2828c88d4940c9387528d6c8a2a08265ca584b1f98f8975a05e3220d51c125018c887d84f1e2a2052ff614edde8c44d140f705b46d6a58c49400c7eef44bad18a280afa48584608a6e34490490d1f9fc835b520a8fc9256803591551253507)
(br 119
(br 175
(k 8 12 0x6b86a207e06860d062823d0f45fa1e8786806e1818f624b5344e87b64353d80fad030aaead90f75587a1f50f5042a6b5d6760fac1d73cad55270343c46ca0c683c03476b4d70cbc01a9203aa75075447528bf82747d2404068625a2c61d2405fc3c2d244bc2d239b0915b3b05a8610c88e80d2f034e991490c4920d3f9d0c45691834b41e8684f225e0358c18f48e8233f14cb4e9911f549015f01a2d9da880d9d49890b)
(k 8 14 0x17c74bc4481aac48cd97a782f624b53401898e4f60f6bf2be3a5e224753c17c555f9d3778eece189d0f07a1d2d9b7701e5e0b5343506c3cbec40c57c68d88d97ec8aa0c765fc4b24862fe1e2343a5a1697cd803dcb493d21b18ec823ad03ea0d832d0e91f52347dc4f220d2f03636d8fa47d5252d7c2c122189697a0c681b06c3c441ab07cbeb41046c7a5e5a1e0feac5e4335770103a4606a686a5e0b6253c2457d865fb2011bc898fcaf8d4810b6f59312078068843c0ef45fa148f2407c7e57c16dfa88c3c23891aada58159a9185523c900137409183f23355bd903e6a06813032d14d46253c2c35773b))
(br 111
(br 175
(k 8 12 0x51ad0075a82002b20616c54075a235f274a21e01d19039f0fc8cd416c7c0d8f88364e06d06a646b4030be5e2b616eb634b40fd8d6434bc0d0a4ad2103ab22b786dc96569486e181a2886a2b3b46ae032b62aafa8b1032056f1d92a2122421b750ed46a415c775439d2db23f21894bd2c709d971e23f66c9b2525502d631d0b47d52e1c25f4bacbd7c04b100d5fb9d07f55264eda2ba9aa649893a8f1034bc2d069549600eb4a61c057c1223ea02be31c7d046c3c2c2ba881b28e0a080fa1889150eabf61e1a073a1e94cad0dcb43e07e65a1e35411b0107)
(k 8 13 0x29230355c5e819780ed591ec8152268a5215c4c1e960607e485a0c83e5ac606cb644e930992621b235b0b0b5222badc1f1aad85b7a06ee0411235a3eabe5e8a2b57c3a06ab8c616820f5add6c897ec8315ab58eb311d17e416c880f5409f98d91e175eaa08dbb858aba980d576b06eb21b9687c16ea8d4b70f411b0706248ab9047422878d801b2f1aff551fb07b8266d87b83616aa8fdf4ec80c53c5075fe3f60f70311d0c47d53c7a52c00c7eef420d7cc0eb40c6447d52caa2f58c1a07d60cc7191b1f9455f0b01))
(k 8 13 0x7e88f0fd74ec8e90621e68b52178d413451b0b0068ae90636201a289b192f70d6571a98f487e8262f40e6c6a1684f0319891b773644d898db134b861135f94b04c72414b84f03db510b59fb28a07d3c14e780d6cd401a180b612306ab813e2cb5340f8cbbc4e1837948441c0317caf5a0535a2308aba9958912681aaf8611844109dac6442c0f4790840d8d5c341d440687d5ec44f5b0c0c7a288631a2886dab36258963ea515f0b01f2f146cd81ee1a6ad6241cb41c2f63f260451a825a00cd4115f2b8681164831a98d414d8e90b759922fd468fb846aae1957d60d8593af8c9ad57912f25))))
(br 157
(br 119
(br 171
(br 114
(k 6 10 0xc365888b40d0901a5ea06e3ea268f55f3f1702e62408abe9290b4c42d556309c0129002525b3205fc391090c6be7e365292caa52a48527e090d0b)
(k 8 14 0x6490eb421b9484b410ca7943403c2eac0b0b43cbc06c242c3409169562fadd19124c372d24c6c49ed80b96a4f6c84931b0105726625286abe1582e244785e5ea960b204dc279a87ce9e52b170d05e6f21d681b8b8e90b49212d0a54ff13f48421252978ef894d04e5626884b4872f170d8b05f2605c84b40fd3fc2d27e90b89230d7dc2994b2f0d6304d8597c983f09c245e3e1a0be17560797d6c8ad82d171a8c92f6315b0a06a027e521596cc831a44beb40597c98d86e2d1582dcacd57c1f9a83c0f322c7d4353ff5f7f2f0e92ba50b17c37949b845c3a5978d67e3785f131ac069485872b170d33))
(br 162
(br 179
(k 8 12 0x7ed2445469b89866199bcf8775f0b91ad159df85e920a45c8a6e0ccbc19a289a1e6e1284a1e124957c2c3dcb41acb45c17bf4a80da506d0526a40bffb6b63e17c281fb490525a41a48fc85a5ff16d26357c1f90fa8db8b0dd0f92ded8faaff8dddb0fc9c8b84596916121f214805bf97c3dc8e5ab61e9608c2c9a013225e01f3225e235f8d02d8497c880d94a1a948d14052464e1606979a81a106940d8fa9057cc4990836cc0d5b0bf462c2f12c34cc12adef52d13f23172b)
(k 7 12 0x21172b03f172319b5836d7cbe4446120aabefde3309b62108b988e82b1d0ae44069681e0fd83e45256c056aa1216464a179dc0d1d208ee2f5b02b0d0b5580f4975807d4a48ac25920f83e4b6965f220345c03494ac5a16460bd1f0d2d3345))
(k 7 13 0x462e560b45c5f0aca677d144a36c704118b45c742d8e92846239682d4711caf4412de4b634042152c5726239685649234504d8b959557fc2309066aa116562e623a10c74495b0923a2a8491928590e8690cb612604cc2052cc48d14950bcee0330f70f2aef968581219a3caa3e0943ca40d81491c7c20bf8e6c1d02f26635b0ee17133305c8d3c23552b0135)))
(br 111
(br 171
(br 114
(k 6 8 0x18c254a6d5840087981d350057f3c1b0f0b037c68506ab83f1fed5ac0243f51ea02be1e51e4e19dd17)
(br 126
(k 6 9 0x855a188851ed43547e57c0aabfaa323a01242053166a1abe1e162db94bce507c474f8f8b95ec0163b94cc2d4a4540fb3084c61a17c4c47b5015b17)
(k 8 15 0x17d0c5e1704fd281570ae1795e3c2f0b8103f1703c2c092f3f903f31e0fc85808fad83e0a42f0597895d6c57053ca577b15f4411ebfc22f0242cbc4227a42c2b174fb2badc589f2f1bc3eae661a087a45a9fbb80f2903c242d0cd464978188be495dbc86325d2c208652162f211884264858bcae37225a96ade4301e161712d5c34058da941fb3083f63e2be8906c06ba86ea43c130fabc8ad80b02fa4cb5aa09ba4a42128680b0d02e2c2bd48290f10a6a43e446d740ae021e36203c7f4570f11b15c5b170d33ad)))
(br 179
(br 180
(k 8 12 0x1795c35e40396d687c211795cac1b1e403d696b58363c8adae3fc0d8fe8aa076bd5390475a1e4564f0a2903f7ad2b0bb5b523e13e1e22d4bc4845c0e01d3ed3e5e5a821185dd71489f6bf097ac9f2f0434a0e5603864a5bf810d0215f0f2d8f011bf8ab4a4e2d1d0322191938561a0855413908496af858039fb856145b4783f72b47af8f80e172f823170d823255f0f290be4a13dc841c114cd667c330382d0c1c6b22e4e0b23ad3f)
(k 8 13 0x1a2578102fd297c0c28560384f0247852300747d12280e478d2d17cae11f02af0a1488a1e6055e148c1541216be5aba06ddc138d85a1a1611a445a09b3c232d85f3bf2d0f70b6ee16d7fcb78ccf1ad7cdbb52831a3584b0b1d0bc13036be7d66b77410965e06e44baee1592c2d7d149514b740fbb8b6a9411b0ee1fa198ac2ababe1e085bc210fc10ed9147fdbc1a2f4362d6c1fb796a5a05f3e7e1a666e8093f5f07e122956c7e5ac8c5c118464f0a07e6543405998072b5d1f03f32a2c817c71a2a5044b0b1f9157ad))
(k 7 11 0x2ac288c5f2d0dd036ae3b0a460e9698854878482a1b450a96ac28fd83f47401c7eea4a9b31880aea8fd83e456c0aa2952552a4c475741b06c17392a848628a2b8e91d682ab31881fb32abd80b1d0756c0fd99642a557b630c46d97ee9d6188eb76a42aba0541cdd0386ce454bfaa80b1d312335)))
(br 107
(br 171
(k 8 14 0x220564e118523cee05958f8c82d81f9015795910bc18c5ad9740646d749cab15cbe461448859485b2b15c047eb407ea5642197b0bf222b0b08ef691175230a325040248858f97c980645d558405cc596225607e51e0b0106a16aa1246178c46185c17132fd50d5892b116232b17021439a9597a7a86f52acc245f1e1a197b61076d16b623a6c324610bb68e297b17068a38645c2d8c0b97e833123d8ff856820b04d9a8591b1803aaaa07bd101470462e56621869a3d9ac5c627ea178f62e9ea8f0d2d)
(k 6 10 0x23c29583dc6c296989224b0a98637086be1198c0e82165a2b8ae2bc887c85fb35d2348caeb42f0c6322a8c419010b2d15c557b15262208858d0feb8858da9b35d1862219232b35))
(br 114
(k 7 11 0x70d2959ba0652a0cc08df6a120331ea6f12b5b8f6a7e36720be5bba620d77404ad43fa5f2fd1a8aaa86894e588e41085db0a7451ce40d2aca48f1e1255863b1daa151c68a38474f14294d69f85b078ddb126c52c7a28e5a15bc3a2192b01)
(k 8 13 0x179bc335a2d01e012d1922d0b07cae4c0366a569ea8f058685a0a8125e1b160bc7f5a9301f4b2f0d11c0f07f1ecc1f0d0dc04b58d6c15a2e14111f025ba05842c598d2c13020abab162d9fa95978684108f82321aa1e21490a08fa83ec7ba5a042a6560697837af8f829a09094968c90b4bcb32388e58822157ec1b32106958362d0b1f532d8e4dec1100fdecc632a0f0df8e23cf808d9fd68005321b85cb11930532f9aec41f8656d8c02c3c41aa98894cc80968be08b854c99091bc0dca44664b42ad2a640b872f27c29993f0d33)))))
(br 123
(br 103
(br 162
(k 7 11 0x214940d450473f1904652119f8420b972a11cec028ff8fc72027787aef070e7af32708ca5449475bbcc4a28a920392901d334c149aeb83f21487e40491f3edac9280ce388d4514ac03f533947279986352198971c94ed814040fc8873fc3d0e812be3f616c7e74c9418bf82b7f0ccffc31035f03fe92951454b)
(k 8 14 0x2b1382b854768f3815a8814944c022be0cbfe5832a3264284b3f830ab0a32462a8fc75afa486a282208e7e070a096bcc3fef04c13d3db0479b0fca74f44310c222549fa8a29184795158664c12784d33f7030218b49291ceaa561a761581caa52e2c44053e94b8b03de96f2b111d28e0918ca4091480d248537959f9191634dfc330487e08c381d8777d7c88a109fa8ffbd5fdbc4060427ea1c8fd54f4e2cac0fdde0ed56f103fa507fcb0e7f6210345a486806114be48e2b11007c2019f845810ad1c47444523822d59f81ac80612d1cfc421148e564e11851935))
(k 7 12 0x8b8600a1956e595a124bba278e88a249a8941ae18fd3c1ae699a4a45066be961356274a40ad764cd31e9249513ccc3f42b25192961095812649fbcad4d68280914cfc3d05336050fd8b4b0e95fbd31e86218a9b0c4798822821ee3de9d48723f708846119fb844232b4fdc233ebc2046de29b3f71fd01a7edd28ed9295805a554b4c084061b4a4125493507))
(br 111
(br 171
(k 8 12 0x1aaea289032240f0362514241327dc2081c4cfc8084b41a0712be2289de77afa988f6168340e24bec030472fb0357c40e2405a3312062331250521e310c418919b6073ef3f21de071228cfc83fa16ca4aabf6beabe21045a061b6b60712277bc9f71fd17f6cc4bed1417edcaa30adcaabea621627e06a2062bea26390fe8a20f1b18bd31702682448521e0a57e417c8a0908181e02448892d175506348f7ce81e21f8d5330b878f787504246b78c1710c2855032d5f3177)
(br 175
(br 165
(k 7 10 0x5b524674ab01abf4a5e0d6749d06ab8021ace97d18227850456ad8b27903b1c10f4046f2dbacaac945005a50d0074a5a1140c65ec5c0681aa2063bcfd6a51410b405a555bd87a0ba98083f21a240f750307f41e6eb5d9d07)
(k 8 11 0x13b4609068195423c48141c048a3170d0124611ac8de216a3ad839c8f6aa07ad36f10707808514500eb272164e4fdc01c0407ebac9c9a68bb6039c217ec7e7a42c7bf041c119f83424e42bc4a2ad819a825ad954570afb6ff2246acff4179a85d6c0ec4174e457033fd0ba72de2440d6c845b096a3145471fe72d5571de11d19f803aa2e1a4e842230bf59a503012460081afe9fe801236f02ebf60bce841532ac8fde58a8e087a53015b07ad))
(k 8 12 0x3768c0283cb5dc0fde994c1c4513a1f8c818965aee17d896720031e8faaf9fca28b839258687e5a02a98398862014e4ba3f67582c43dd67e3fa0e0380f1e22c7f4e45f4c3b8311fb030ae2f03dda345350bb6e189dcdda345005d3070cd7c58e98028fee98380315e56dddc310ce8d147ff1c078fd80f0b9881edc3b878c51504275dc141197d8b8ba2fb0330f070660e2fa60bedbfa2e96062662e19bba28fe89d1175442ee188fccd50257d5147a2ebe7e1ba96120255296043163fba62e0781e25a9eabb86f14b033950f0be981e617530739ad)))
(br 107
(br 171
(k 7 12 0xf7a762aa289fda67269912f63d9a61e76e2507e80389c34f03f47b2ae44220bc0c353c0af224266869c92848721a87ec3cc012dc6e621faee458624601a4a5a060448c062c65a4611818c811f44c6dc9f172a0a48c18e33625a024e4340cdc0681ba316168340c0d232b01963a98bf74c09e73d3a79a0bd192d030b5543097d93c362418625bfcb7d10beabe6145317b17)
(k 7 12 0x895f7030aeb6721a1205a3fa233916c52868b4dc0c1c090053916b7e87f2b87a2e721ee191bf2d2c172b8fdc0425207e45c0d7f75c1194847ce2c81bffbf9bcaeb442b5ce40b40c5c64231741a1183eb822e5550529ea2b9ffdfc0c006be7c20e02566a158566a16aac112f050d43d3d8f7ba1b87e828382d370b447960680c463d2b057de159ed142d89191731))
(k 8 13 0x148293c9f818524088c984508ad1e7bd032d02a9988c9866aa9980cb4154bdc44106dcc4fc8c0448c2ae1808e898a3969861b6e084212d034f8b95006969281807e40c9f67ee270067e8f0b5a0687f5a043a22208cc4aa5a8e0ae7ee1a119681ca81a0b5e42de10ae1a2d3f72f66c0dec64004a48c01344c401292d04d1ff36d6cb469e6a243401aaedbe952db8981a6d928298928afda2819b8970d2249e0aa5e1a933f57b2242d0d55a1a9ed38b045cd968c8238c96836240d93030317f2791600434bdc8b21736c74ce4d301b169e2666154b41843ea625ee22324c4fca50d232b)))))))))
(br 155
(br 156
(br 109
(br 126
(k 6 8 0x46a38d41b02bbe7e4607a69473fd43806d643cd28e6e0da3ed661054c339d11cf694099b89fc68d873511)
(k 8 12 0x419bc6879a43c50a0af225e37e4489155be489208ed984fcca3c988e55012a69b21899ab38897f510c3633351643543870f1650d410cd4c4219aa790e1f1e08c0c57471526c5e93850c2d21286613d524c550e1eb27e04a72ae0102a1b4f225a41bd564b6c61e0602a1f61eaa06d36ce03c5d67c0a8ce658c05a083d9933016821b6f9094cf71b7e90615df6343356d01b0fb3482b127fa3507941cb3706e8201282361e699113a6a0d63c6243ce89d872f9150276e104d4941ac386ae7e309187e11d0f44e3ce129e1d462aeb3e20d3cf22785341c786c4fa36f93506c1b1e43ec3c07dbcb480fb6509f465fe6a7fa0fe274e53f6c5d830311fc66535874311))
(br 121
(k 8 14 0x46c00f7c266a6613282364d8130e04858cc0f06a9e0c4d4ba3e2a604fc63fa9f21b1e1c4f96808da48788e1910b58cd50b17416878ba3e30e011b09c1e32975a4ae6611e9e4d98c2866ca23862558d0cb59e113cc936862288af38e5a3a320d93a2a091eb571b33114161bb92f026124d988628e00bca4403c2409b9b108b720d6e454030261209dc9aa9cc8b929808db6804c273d4c791a84fb7031d02666b9016567)
(br 97
(k 8 11 0x3123c3c07a0dd41d43076268306c3c24e409a9244559b10d0a6d08d94d4419d8351331570c31e71c187a48368dae91e36c18c21b090f172352fb00292356d312446d08c46e555141122732120ee183a0c906c213520669e20e9cc783371a9a1e0c6c09806cb062b998918f08e0d843aa98630e1d1b49072aa1257cc0c099988c719180dfcd42389b94f074719b9c60104565551414d775c651969c9e011338c0309975960cd45d3a84ccf835709271c8a78804b29ab9c35553306a122caa918e7010223f2551d030f25)
(br 106
(k 7 12 0x75022ab722a8a81b01fa285016f156442fcc3877260ea2676003a31e0fb0f6fcf090aa660db48274e33442e7cc86c85656f21644241a614854fd9906cca04da6159c3787d994441a43e7d67ac85318ab3e42c8d1928ca066df31fa2329fa82f5139ac2857d16303335859307b0f34ac8349c84cd6167c2149de46555914f)
(k 7 10 0x1506c0203a26760266aca1f9e1201e363f219db8353732d181e0239e67320223a1e3608c44ceca124a1ca740cf2edc259b1b0673b4611c64478e88f58269904584088e8d9664765094f146299460236921be6b320186ade220651325037be9e6a86660543d4a60da782a1728a2afe15cf49ea74604abf20f3334e81b354308f65356f09676d)))))
(br 180
(br 126
(br 109
(k 8 12 0x2191c999b10c8ce10d036624f053db410568c7fa8e08bcd53d70ce7451a3825a3373da50366213ba27fb0eb9ebaa601929b84ea986c04691a4253a448da7aa7c38881a4b7be8676250373e22f127fa341f7528fc4403e28276f61047437de0e86e250d1c0dcf88bc40da7dafd94a1ff06d7ece30a92889b81369ea2f5d539c306943d51d09ea01d51b4f4d0827d1b1767406f342f39d5d6fd0c41bcfd3589afe0768226bfa7f81b6fb178cd8f889b1c8ffaa7d5d035a5bf50ca50a643df0f514c1b178b18367f439b0fa6b1b998d0a629a083aefa7837cf41384cf6fb8d3fdfd5f46c8c1c2ea363d411121)
(k 8 12 0x48d91f51e88d281204a183da54388bf804a79788094f8d01ad5250877f52dcec843dcbf8d59d0c3db708fbdcd2a788998222a84b641b0251a1106d0ee53e2427f84825270bf40c8792978c6806c3a6ee425032fe4e067866f547084e5e7b2822261831d9473651475c4861894deaa7a18e843438d8431b04e86120250c21a6addc868420d61e20190c689b19431b0d21384a186a4813878829271b93dbf664190125e29ab611dc214c6c9909270f11729e9b1a662193630d1b36c6359053686320bf4651a0367fbaa3bd1c4f3641434d1d77))
(br 84
(br 109
(br 196
(k 7 11 0x34b606e787a22368064ff0f67c4504031289e31b700f9b7050a9e84ff3f1b4060d9f49330e909012827a3554c6c44ff43d14ea71e236ad94e029ee783d5311032a7f8a6da7ace45894093d0ffc0a1553114100f56d08bf991c6dbe52627f827fa4a7806c581666923d1327d468a7809040f899829c80087ba493c1e998aaeb6952e929d6e5381a2d4c531b1187)
(br 169
(k 7 10 0xeb08e12025263dc471fb6b0928731b6836223e20e70c1ce190ed2121b4cc6d8749022fa3782098cc6d8dfbbe738614f04392f704c75a40f1de2782922a0cc256e15fa733b863e8a6723638dca4eefb68b3df05498303f491307e6d0165eb370aba06cec36c293f6bf29d091de7f33493925)
(k 8 12 0x608522a1b43eccfc10a9d813db01e226d949250141a00553413fd111370a0d053a0949fe888fd9081b3b19eff60290e1f62fb39331240d9de7e081b4925062521260c1483d901b3bc10e60f3dfc401dcf090fb609d87549251fb0b0145ea3f1086f9651f878899331bddbe4298db181f9fd848123f1b876d5703fb533138c26760233e0d3b022a6623e238df4ca1f57426b71f73cec2497a8ba2489a998e0826013531ff0f73104dbe073a36fc60b0604c3dc133b0ba134f87b82677bf606b39b66c84cec5d09a4f78066bae8d2035f94e849280d1fb05309249cec8c336d4e9cdb3d0f71247204129d73903251547)))
(br 118
(k 8 15 0x1b062e30aa6ee89a271729a270a94e6403d5fcc046d9c3d328164f1e84a4f9d6300c250c5dce40b1e8a61226d9b10161c73eee030ff87f0f737ec2a7dc8f41e94dbdd4a13321b3c6a60101eafe63b975b26cf18ae0b5f33f30e70e1c6ccc139130e1621c2d942968e742503c44f6f7172274a6214abe7720216c6016d50109e1dfcc6d24066634a169d0d89d4f5300f5189e19d6c302c9e95242281b4f3f389528489d7705ff0a2ffbbf8c069e27ae8ee134bd44e9fbe27ec8b96f703d0b2f507a624f4ac3457f0d)
(br 100
(k 8 13 0x22401cc884240069f72fe095b242121d0b97f3189850473927e9fa90e1ea042123252364ec6218a280f8e79d8547731470ee19bfdc8fe89094f8527054097d08e5c94cc999f81281d8889091b05512c2220e83133414484f0167ef83317d8614f83d11863f64f0f504ad261999660987f5b63e28e198256919b7e87c53e14e4419e82a256945050b9770ff4251c1282984125ee00b32131230d3d12330096f761a283ff17d9f99bad9c34f00999150ffdaadd2f547b97f0d)
(k 8 14 0x120a83f4f12a4ce80c9384424cc13908ebd904888e819c1828c416e3c66929e00f1278509595241d06524bee6c07d8145c899de7b6413c9972269e1aecaba082ca9fe272309ccc94129d81a0949b1385274f1b24acabee07a0b06892fb09174133b20c1409a483a09a49fd99cc408c09e0bfdc198a2824a0a6c4f6406d04039b75a4835d957406927f66705d65d90784929485826c64746618336094f0b9530ecd988559dc6041670f70b6cf0a26c745b491931292704783e49e2cd20249ccd9c140f102432667e11c4228d243a4e13dbf588927090d77))))
(br 102
(br 91
(k 8 12 0x6f01c3fe0392846fafea14c4503ce497340e095bc1d1067f247cb80b38284f8cca6be97b877b78883faa7e9bf5be642707882f1ef6f6d04e42162664c1c12875272f1e51724e220e3428f892bfa83f5252f109c053f59f1994d7f04e1e21d4bc4220167c66534776f8909c09ee44c3fe09c4cfa16ea0f49d4c3349d8413006fa130b04c95d41903cc9d4f942702a5e0500e3fab9014fd0941fa8fa804bc445f18a9f5bf66409dd41913a9898273910814540cc78854fd3353d49c059c27a68cc1f68f2e5062f2711a5)
(br 119
(k 8 13 0x71bfba4084c40bc2ee03d7f6502c180887c84dd53c11046976407fe0c149e0934e4a23dccd3cfdc2c0577eb3641ed286c3d0cf9f161b27114034f02c385810bf8161ddd541103fccb1e6e18a5eb294ce167a4f8f4299ffac3447c67cfa7fc3cd03fb53333f80732e504c4e995b0b0ea66364cdfc461db43d38c873f50eed24e38e940f5754387c41ead9a49cbc407a8fe4f0ae3af7e5022b7bb0dff347f3221c7c43d27114d)
(br 105
(k 8 14 0xf8cf8dbb85b925fd4bb26b94ed714f3fb6efee492503c299c9273c9e03ce5b22989928924f04c94bec2c07c67c5f66901f3f6e363383e33e0c9467fe1f87b97da4bbf58877f5289e1273c3f45293f0e923f604f5c942c03e272b79f1b1867217bfda4bbaa89909c45fc4284494f53403ff7f17f1f19f0355fc7c67e1e8c4cb18250297b9f423d4fac299f985853393ee1cfc38d90e249fc99c33cfa9494f5b421cbc873fc301fbf87b9c88e1be7b488f06226fe21f9dcfdba982a3f87b8c6fee2954c1ea1117cf9e87e1fc1eae1e50163e33f0e02c3ec04bd6c3e59f8fa54907)
(br 161
(k 7 12 0xfe1a53c4a7ee074beddc14ea5dd54248f68db43d0959ea1d8f108a259d0e8f8a68226f1094dc253f73b95421042934613fc7ca0ffc74e230e0e18c923da36d0f51e2128fa3a3d1f14d751b4211e9c60517c38384571807ca5b9d1ea69fa83a770ffc605550fa3a9a6d27)
(k 8 14 0x147d23fa7fac1172aa9783a9a52b68922e85adc9a0fa8b6634902cf5b4990f4443fa8e9edca75507534496d1740daad3859293824a78923f70beb02d34056c8ce1624a7b680f7c3027c3a8dfc54edd5209f870e920e278777fb1dce5525f6279dedc4f13c3fc87056d0842193394230e0f1e1b67c119a67c077f53394870f6640fe5d5155ca01b68720e6ca7e81e1cc194fb2ff6ff23f8230fde0a63611a49ca7f185297d3867a501cdb3e9226044047553d3479077f1d2575)))))
(br 114
(k 7 12 0x2403c9c2409111d01e2126608866a98fc4c940fd24cd72450020a65251145d09b6497a4a4270882721b9084a607bf92aa80a68252309fcc149d9c1e21f8fa0c9789390848594a57019b1c78efa14527f611092ea090d83f53f0467ccc3c41f882220e92ba8222a2b841e130b282f95f93f092107)
(br 90
(k 8 11 0x4998093367058128197ca68ce4d05e88884d01f1994d4715e6cbd4058fc817d619d5c2434a293d342685e226cccfa97f8254d1f14719c5ea29c96cc1d15d3eace43364f0a12812f2cd8b64e920269422661362993b3848a6049399bbb28333722b6436475fc94671d9144aae14c27e50b64e5e257490124a3a048873d7f2bb64115195c94cc2c33848cc7e03c24008e8a8315733277729)
(k 7 14 0x1f853c2812ca4ece3a824ca025948404bb65f221853f07013c668b284db7ca7d9c143284fc10a89c1f6dfa1976c7c664174249d9c0249d3e34038a8ba9e139df2c297802042725b2f14c93f4fd41ea00e2bca0bc7c664239d84a1284ae53c0b31278500e2da7d88d2f999853f09c150f5054d))))))
(br 159
(br 109
(k 8 12 0x1d8cc8702276fa791351f04b71351c54e709fb627bc9c9287392ba8e512b28150c0e5c385018e8aa6861a4c287f53619241276661a0ec447d06efa0fb0901fea61d25074fb92362b8dc078a98d87fb0a166bf21229804e57d1b3b3323192648ee6819f0a98d83fc0eb8e121b12025d40ce9c12071e605f93ca0486f180ce1383be061984f55d4be4f3b2825e7053b931be046b21e2d9d842d321dbbe99e252cc4667efae9c61673c4d3cdc0c268e805e416e4c3410d058e3a9a1be6198cec26f0d0ec534740ec9848ee20b5404cf53086223a36720a81fb4d1d5d472d)
(br 121
(k 7 14 0x2dc9d94eb04a39982a09a667e6d430303c4d03cffd7fc5b87f781b4d033d609139721d4def4702ff7d4f1341ff0124e4d432ff0869abfe8e26acc142e4e57fc1fef30a01e13cfbf8815472ff07ff58279c892e53ee9a13c26dc5c8d825b40c343e8dc0c14c6d24091899801eb7bedb434d0bc49b43191d470cc0210d345b93a3cc0ff2fb191d792d)
(k 8 13 0x15391d66e9806e70f02f1d24bab344c028b47f16c281e069a3973402bab379c23b96fc0ee68363fbcf265fd60770e7d298d816818c25ee11cb406c69a3a394da04a8e3a7291ee536144701a8fa20d97c9821bc87b5b471d2d2e4da07d61b5265e3e82a1fce4faea1300c3c75370d3c0ae680d5d890982a19014720d32898b35d39c3e4857389e691a137387928792d00d4d475b11246729b412a38260a9a1b0a094dc1d0aa39b40d3c12f180a3a00d3c76050ae3aea261781a610ca6e681907db279406648391d2d470fcf09)))
(br 165
(br 186
(k 8 12 0x5a26e34daa89e790545bedf38b61679f44433293f6c4d1c13c74b460d08a8463f16ff46aac48331065286920d88e21c7ef3c0d9684caa1ee920e0b65216aaa482acf998dbb8785a0750edc831068652160b4e3bf5903e4525c88736895f75b4d03fe110de25fd7f08ac96c540ffbb96aaa285cee8ab13422a8a943290b0b6e110eaa4d590d7712401eeb21a284b43e63c891694ae80b54c09d0a1c79db9d85a8f0365a15b70105450aca941b0f72d55077d)
(br 126
(k 7 11 0x89b30bd43ba250df9e48955023cd86442362a86a484d912868e9a1fc3c23bd8d6bb12323a11c3c4490d879f4cddc0e83a865347002f226a3a082446c75e408f59ac24f59ad751e249d08e3a361e036c6423f17d07)
(br 120
(k 7 14 0x1d0b851f85e0b4501a1b070f01a1606a6c4a38b9a1047bfa14d0669a08e0cb323efc53a383f4770a53cd936e4665f60614fde70fd27917242c00df8018f066020a843533347bf3909e02fa0cc1f11547e70705)
(k 8 13 0x1d65733770a448c1ba90c3a093d655cf330b03c229bd566c68711564c70fb7d1343d126943c5c899dc0e2e5fcc29b128e09d4c3a02c9d6e4d09a5ea134bd5ec075d894703bdc80e663ee47a1b7a80f8b6dca0ecc0a87b738e992243d7f434d05850052297d9542c3c96c025f65506619cf88e5fe131d5cdbbb87d0161dd48612414cc1f9c341d1e47910dce0a5210dce0b921487d7f33f13258c22dcb279c3edcb256d542c0150c343d110124a4ff5940a86218a429ba80a79433fd114110c7dc91b1e415f9e0c3fd859f02c7d1b3b330723))))
(br 171
(br 126
(k 6 10 0x7e84d0c481a0e404471d1b0d6870d10e362203d0e078e8da6c480fb5508c27dad80d979cc90c842123df037d07)
(br 120
(k 7 11 0x244e15cf920a4282e8cdf6151c0d0302a680fc7e77d360603f8ca7226450b93ca298a7b60f0fc1afa8e64992663260c4184b2483b30fcc2993ce460a160c753090d003db65039c9e516fceca361e0b70a88f067f0a0d037d25c8e0270625233269c1b33850508591c182325c9e70507)
(br 114
(k 8 11 0x12900ebf84b25273c0da78360fd6ad0c481389a1897b301327431f94df8a104c181325c9e7051ce0a0bff9c0671cffd6f94062daabe837029f5240e87843530ec48221b9fbe8d8360d888920e8d8787e018dc45f412e78425285025cfb30a70653ce0a820e0321600b9f3209b281ccc240cd4c2d241849c244232888e8834900817c75c1f3c898353083e7428282785e57d04a4272acc0fc3431d1b57)
(k 8 12 0x7d33cf095089b8303f3079e250e81b091299858a15fb128490f4485841f297a87420db453424f6502c27be083a3820ca5242c21e7dc6f87bb4ca5241d1b070f02c2ce0c441df50c0cdf37e948e03f381224838180700f3e276604a3e367ce0a1991c2721f280c856d024da72b9ce55b01dc972d91cb0a9e661629ca783750450c2181a69864933077d284122e413429a2d8928601849a209ad80ee42c2998e92864d07890d))))
(br 177
(br 172
(k 6 9 0x290cc330be702b9a16ce43c4eadbe9ce0fb0a1075b15890d013122da7c29190b6131216460fa369226c64746607807ba7c87fc0c115b7d0711ac622422b23fe4d8d31d895b4d2d)
(br 160
(k 8 12 0x27013122fbdf00a97aafbc4801cbce1c9da55f77d5902603a8c56251c20ca6121d0fb0241f5660c045660e241f94890387e201c5445835b0123203854fefd5ca48c59224ca02434070f59bf01e1a1f6394340d5b1a61a65d147930114f95f8070f03a1b4d895b47087a189225dc142b623127d07292d0b46d1b6942d9b4502c9687c82dd3231421f223af50714877cd1ddd49d0090da183284598de9b3cb41d7ddf40714227062cd6c0d8f1b69e4550c18488a07c81fa0384ebd08a859142beeb69a0595f33968b6d3c047543e6841244f445b471fb072d8903)
(k 8 14 0x76fca55c4902c2d390746c1916a484844c99043dc3616b3d241c0d11cb5dc3284926360240e5a93b21e21c34576515cfa4fd8504e83835f64c04c1ee8f2d892bad9420331b077d3f00f125a09827a254ed80ffc1a7cacdca01d0c7c5f436151c038ea15e4029869b6ca1227061b68e79072d89034f04da12922836806bee1f10d10a0e46fbca1120e521f8453416c4a2951565340c640a9597d073f9300ea6c4839687709078854d0095993077d03ad0ce825344d07890d4715)))
(k 7 12 0x6f207a9a1fa01f2b272a7252dc12c383f38026538f061607027c7148581e148c0fd14e728504307a7e7259305004afeb2bfa11155c81e14eb24a0bce1a039183a0841a9230c6475dc002820f3e908d8c35b4d072d55)))))))
(br 159
(br 120
(br 103
(br 102
(br 91
(k 6 10 0x21112d75ee2f1271adbe2f1a5e51b2de460fe4aa622d4cbede0d912f63f92f5e381bac8191c4711ebc4474f19f911c06039a8087f646e799)
(br 126
(k 6 12 0x379acc708ead01e398f1f69f631dbd744d0628a4c8ee3f5af80f5c73d1340f7a2a55b473840f1c6437c52d9ac87c47c078e01d4c076be521)
(k 8 11 0xe8975f03c749c94663ac64420e9e88a378de9f71f61a8ed7418a2f5af8a9d60c665ac596f9bc26a7dc7d82545eb5f0dea14b21b903fb13c3e6875dc9fdb1d7c477081fc7271901fe1077729607e516e2a37dc9187b150ec6f4bb90ec3fd6928fe390a98be1170e9f60d97edfa41d9fa8372e2fdca587a3655b72bfd65e0dbac5f779b20507bd8bf2e4e0d97c1aaf939284e07646c7532107f4f44b95bca35275f150f40eeb44d8fb4fb14f5a359daeaf9998e6b09a366b4d335bfd4fb0d925adeb5f22c9a2b7946f234b21b90f5)))
(br 126
(k 8 14 0x8b6ba1270f66c02541073d512f936361ea01dc3320d664fe4da64dc2ea7bb5bf999274cc8d64e7ea01206cfcca203ca6e638f8bad61ea0126fba51359e86b1acbcc9c8d6486b7fe0d7859235966760e5e732038fe4a6c9d8361e1ea822387c99956f2102d978e58b78e8e9b09baf7e511b96272f14c80f96dcb36066a8a6420ad8a3e38420be635fcc5e2999f54f701b21e500e641b3831e67f568a384a3f8e17e43ca01cc82da38187f1dfc410d7b8b65e2999f5e11f422e59364202a6a42fe7ca08424214d2f1007c332002f6b6328f80232df83ef9472cd91c010aac81e38fe82dd1d956c590cab68f8e996f19)
(br 158
(k 8 15 0x871929fa7ead15697823ebe68ad08ede4a758f93af84c978a9e80f56f11e6456b34827ea17f5dbc8b178b2c3d49c259c3ac541239c567c72afd4722a2d8fa7f1d1c0071e63f20e84edcdd2f92503eb20ea384875a78187c16c3d79564032d806721f05f3a62c98f3a38af085e20fb03a5d47253945bdf96c723a74c5931e747151d64f71bcbc75cc731cbcc5e21ea3e4e32638964e146dc09f0838354b27250c40323a3b4f737e386f208ef0db83a960753ea9ee0ecfd4208e879f0838a81d4bb9035af7e50671c3501325351f12ccc899bf906b321de59bf848c24bf2fdcede16e7ea23e73bc921)
(k 8 13 0x4c9a85e2c93f54f8a18dad2f04abe306c447a10d48f4e12ce28afd321a98825377291e853407d9d8dc8e08b09c13f507a8a709233503f5098dad211924219c3d66c212cccfa2ad2f136ce0d8871c6403525ef7b302592ae992be3ae0f539210bc59a2fb38649fa9789085e2334e4e0057c1b2f035e1a7199f1f0bf1beb6341be7c6f24bcb30098fb7d9d6827b31be357215bf1c23e01c253e0f59b0bf4e4e6ace4d95a4e0011304b7ea1b1513d2f8be07ec71d92361ea9a2b459d68f893f71c5693c697f92378c96f0f51ce2a20dc82b6e378df099a4b27232105))))
(br 109
(br 91
(br 215
(k 8 12 0x3c5ee13e44ef0dc104a1a05a104aca4b82df843708285e216510c21b7af483d4427e12edf20a4bb29321a1e64c82a7e014dc3f4f07e6f1f61ea10c142f65068867edea0143fc20d1f90bfb9a81ea1fe5820a7b87ab3807aa8d38361fd2539ac21488867e3e6e9ac14c74b922fea04c9505957e404a260a09b2df807b89b657f4d78204cfcdb3421e60780a1f0ca071f61ea208348420b2e4bfb9d8d7121f50e9ee03cf1c3414cfcc6c3f30bc4a6ba3d51212d)
(br 202
(k 7 12 0xf4bafc0fb0347e3e6a4bc48970d14cfc0d90a78753f12ea2438d9087968dda96086cafee0f7e8cc5089b7897dc1307c841300cfb81f62196c7d9a825794b704266e305fdc0f89ba8030f89cfb81d21c97b02d95009086e4f9f71d435ca8d6021ea9e2c9973b)
(br 46
(k 8 13 0x3a030f8985af61cfc6c11538c3ce7132504a3a678741ddda90744ecc8711df41940c3e1ea2b2e078a61bc7d87a8254f707a9c1506c4b831f653cfbba8464db3b7a805232135324ce118ca2de5194d4671f3fb1ca760879c65e5970b5ca6e5093ecf2c1f082426a00a9fe44c7f9c905ec0f36e81eaea48b0c1eaa32e5e27e207c056e0fe0866264d8464f304130f316c7e9c8652111a0823ad3f2508209cfbbab243aa0bfba245af6079ca423e8fcdc108e9831fa7d1fa782d0f47350762a73be80d7daf71821e68b7f71f70c66438023280c6b822a1eb2f3ea04c0495c11788a61ea0987c4fc121264872f107a836426a1681fc93b7b7f1)
(k 7 10 0x2d210425a08c841dc93b7b02de511909a81a16a09f40a929ec21353f0cc3e9f8d80d16d827edea20909a8108796820f78fcc84ededfc53dc910832242430b4990d3fb2445a109fe5813e50180d3fbb301a7f643350b4411f9dbda7b80abf4484210a796992e53b03f4ff7513fc3d42321358fd3f1))))
(k 8 12 0x1516a08655116b58c77518eea0ee8407ae0855fd0d440fc455d40abf8bea357f5512102c4cf4d4c541564eee6d3986168c31be8e9fe1051d87365a869a64912dee1682d4f70bdd6dd0465a885ac9db2504afee0f344989e8d9250bc9eedea197a2d92fc9cd0cb413fe68feaa2055fc34847405e9e276662505e77924f9644a333f19e2997d808ad01076353925f9f6c9497c9050428236ced5a4a004eca66612fce7792ca298247043cc86421ea005bcc769701d8fbe4c899242825e0ee1c66433f1f06fa3eaa18c9d59b1040200ea87a8530fa8ecd7360ee5c3b0f412101fb6589629ee58ed883bedee5343862fa07d3ec1bd73ec4dc35f483d6843f321013f2d1b))
(br 106
(br 91
(k 8 14 0x4db24a0f01e6e27cb97ee707433bfa8ed9b23fa4a7201e3eaed7b0943ec0f8791d6cd1034d10f909594b32da79a33f75fa132e925e70ce6fa20f87da788ca16cbc5923fda723241405d107d92b237ede028652f11959c67bf53f519c3f6f9d107d8de0e3272f17f7e501f69fa1f1990d350910d4356cbc491c90ca37869a8331fe503e6409d981f1325c9e9132de01f6fc94fd3f507d94a2e6947fca5ccc86bfb820939fa83ed9cec0165cfe71a04b86938f92eca5e3ca469be43ee3f39c34cb321d59a6f07c9aa5412767ad)
(k 7 14 0x3a0e8d80379272b9d11d096360963abf20aba81c9bc547734188ebfbafb820af8c93f520e68e8a637ae0d9992f58664be48974dc38753c1965c6c09a7a8510f33a86c7a7228a08e92e181160362bf7203e82036c5d772be06b243f9a3a1373e9112c6f3ebb91f04bb9b112ca7d67e37b209f67e3d5125cd90a2dee0287b91ba1))
(k 8 13 0x7eb17585a64eee199a00a58d6288cec53c4101baf8fa808cf5f0346d9a77d201b9a5f3b20bf8be33b1d9b901aea2101bbabe037015f2d1ac5ee63827cb43632b43e0d06cb7053ec4470347d40d96e5821257feb0330d7f2889e1b0696e18e87a168d84bd10fd4444915b2d595009f46ee6841087a86aad4c88f42210f9395a46b446a6f919f843d4a1270500f53e97c6d0c667e06e24138086c74b4270bc4b9178d28d60bc6e4842fdc8093f283abfbd68255f2d22cea3a03d5d6271c018d41aada3cfc8ad5901990d09))))
(br 160
(br 126
(br 100
(br 64
(k 6 9 0x208083d016b1714624210c624259e81380d6af86dc8dfe7281fd1018ff8fb81f2383ec0632c631803a08fb888e5470275ea09ac818cdf82fbdfdcff8590f6ff007750f4709edfe01035b1d)
(br 94
(k 8 13 0xbf31026624501ad289dccfaa7b801033093c008187cd7840c40c3e3ee7e2790037f3bf00d7f67089fb6fe6b612a540ee080487e10c76f3c2d81882699aee43ec18a7bf1899a83a599663e03a277eb303066ba679c84f75189e44d667dc599f8a585f80e7acc1d14a1b72265f63ee7e61e837120b2263ee28af881a1ec7e8cb1f7d5391d00d8fac386dc9fe8472700e1d3fe00c8e7f17089fb6b63c9f8b7f80693f180d270fb352f3)
(k 7 12 0xe2e1d8d8419b1d1c6024d80fbf2a01c3d1c1ed286536065e2b62febd4278f30429f67f3592fc7187aad81927de58b38f3032b221bf1445e207d7d3ecfc43d6fee7fc079e479079799f880f52f1025970743c9dfcc5093807590f51f7bf00751c101d174f13012ba4f37cee5c0e8686c0e1eb6dfe03a5c978bf98288b9283a1f7f77e71adcd872cf38e5cdf71898bfe30135e5)))
(br 103
(k 8 11 0x18e58341893dc7e3960243409016f110ed95cb0fc54a03e269ee0747dc5e6f38e07e6e43ade225c93606a27b20fba42820684fac8b94b0fb952dc965d095151c07db966963e22004479f54f71f88b2346dc968edf9603896004fcc1c8c846c097092f15fddf80649119a9081303132b6ed950b6073ea26655ca3fb9604c0ced1f0258e80819da3e3fa00c0351130783e0fc8180a48061f7009dbacdfddf803daf38e2c809afb045665402f1136fb04ebef442f137c879b3afb0fb111f01ab6b1476f19)
(k 7 12 0x6c24cc271967212165e4061fc71d1931c2b49ee417f547fe4e3a9606c77ac0ee384868288480f3a23ee0646cb1d1103a1a10435d91d11871983aa0b543a9a998034fcb110466a1d4ed8c1aaa60246fea9b1ca3b9711c253f30f41211b07)))
(br 105
(br 162
(k 8 13 0x26adb4c040dfa4a26026a25d2a5f220026a3e2230c602e501ac9f89a3f119c326a0f5dc09d9ddc5e4bab8da9dbc01004be71a4d03801cf0cabb18f83b808da9c1b07e3677016f17263994d1bd9c460a012de672687ec60207002414bc88fcce36da04d5b8f3030de1f1991196e540718c7c437b6b38f801dd61cbcc07ac38277f3a55be500c2ff11836b38fd7b8fc96c4fb687d81789cf84f3267e3350d)
(k 8 15 0x3047dc44098b89a7eb2318f84ccf98fb98c318ffcf8591367cc7dcc63202e5e67e2633b1c7ca1be3ef0e639501872476f0954768812b29a3200e1f1015c8d317d7024b9a51bc5d3c7a471f284d8f3030f501dd4ed6c3407d88828818880600844fe7847c0264fc7820c8fc070f102f730f3e09cefc7ca029bfc603ef8d6c02b8d3dc951fd1f1990240e04b6b380724a27c64e718010fff589f9fb01e08fc8f83a0e944e4d9b90fb110d35028848d8881b2123622046540244da21f66a1adecb17166020f0221e2360e4600634208481e299015382f08c6dfb785385ff7fe1f623110359887d80c4db4a731807670f51f35095d12388823c66d3b0571b1f19ed))
(br 119
(br 114
(k 5 6 0x7f8e3f203764240d02a5863888fc7e4d90941)
(k 8 13 0xc7108da09c2e6d011b67099171b59f3405894d07a5e0024e2f14ce68f5358c468fc0fcc68f978016743b6b7801b6b386c9b4d9096f17111b2126d2f06d016713ede2203f3e025f2f1b184963a54c5e6de0887cbe1fb4139dc040e67cc1ffad1f71dcdf175bc709935273685f992f63057d8be384654010be56b4270445c0f80979ab78d94b15bb3d63acd5dc4f1bc1326423d26a3f204cd42f08ada58b9ca1d81f72ab60f818959f04c2f87b9f9cc8d91f11356d8707e27613dd50f124482580fbefd98f371809bae3e8ca9dad8632cd64b78e4acc807de784d667e223cc056f96b427df290e271b74a12222f8317f1d9dc5f0f73f31f694954799354d0d))
(br 175
(k 8 14 0x956f115911a72a3445644b84283668d05bf00e1e63b01443cd64e46c8c5912c7c640c0e8ce236a8fc6c1c7fe23e332114d0d03f0100d5d2464d42f29d7e0071704879a8803888798e9c897073b062036d0478c09f18061f63e6a820049653378070901d443cce4953b12a036d1141139e30721f63e6a3600c5c018b8881b490b8f8cf684d0f8df97fca1b65c0c3a97e80c6d6301f63f236c7cb780e0b7412f2693f18260a2843c4364d6dbf8d0594f900dbd403b6e13c7591ff1f701dcf4f9057dd26eb8fc8268d6f503a9f591ff6303f70fb01e2b31f21ff1f907ee8f917b36f1f00757c1306341e0e83b9e26719c61ecf012495f124742089c5c410951130135ad)
(br 182
(br 162
(k 8 11 0x6b1ac040fef03d05bc44f53a876ca797051c15d03b6e1e2dd74b70f7fd0ee3f0ffec9829fb63078e5c6c07b78a5c0e87807873078e5c6dd4910832215f8464573f100edbace38ff8fb81a19350bc320af620fbc71b05fc23f285b505bc24078495f288081fde04db2020f416f10329a5399e03d20743542a7ef04cee00eca85076c53af8a75fdb02582afafff184b22b045cc10913970b30101d59b71ffc73641e82639f80267879c8e35f971b27)
(k 7 9 0x9e0912e9e5d0f30134f1ff1905d47c9ca5c4412e4e5f6eece1b2221f62dccf1f93f90f0451d3901bc99e344440d3c64d400d7e5c0737c0084e792f6e36ba0481251104740419ede2c2679aa0839120273cd4675b8139e4b391b0fed))
(k 7 11 0x792e832025cae38dae8eeb8bf030db7e6a1c905e407bedae8980d950ff83b0bde7f73d042dca81a6afa1b6546f230372bda08c44da4a869a9c8786a0deb27e19c3d5b6b42f1441e820745f2236088cf68071b22e071bdf15a378d8645d643e8d81fc3ed45040e87d8de88ea1043ede564448c31fbc7431cc74def1d190357d0f0462fb2511b0dc1))))))
(br 165
(br 90
(k 8 12 0x58998d8338549075341ab62663620a493637938344d33114199389a1a5bb2a38a89a12c434739ef0188a6523e5968ebb8511d074fe0eee97c83a04edc655fd6f0963a224e4a82dbebb63ccb20629d2c85253510afe112549500d651439e7b10b7c1009654fceca8e2a2791c5f6539aedc354d054151f80a599842e392de404222099387dbcb78026d61d59b779059c7b147bf02659272784688b789f972a47ed01fbbfe993c8f1a230be442a511352d17)
(br 100
(k 8 13 0x22fa288ef820ee4fc60336fd23bb93c282585051d0257fd90475ff851f814daef726a254c2725cc48b989030993f30fb90c14264bcc7f433f37906b99590fb90c4327bbd6d1c43891e42ac30a27d82a1ac7f6e41783a9e7e6a54fd0b94f3f3238f8cc82287dbf8886b7f09f721d3f303bb65c8fea3a19a8696622a886303ab93943952ce140608d0139b10011f74121dc83ab9db0743f6074e6c43321dc8fedfa38088227e25e6098fb8b82380ecdc91a0133f1271f711234b208a7885d947431d7901c89b92148a4f07362b9471d08a22f192a8edfa1143ec1453dc4f8e7d444074e43becdce993cb908672b91d478d352d)
(br 80
(k 7 13 0x178961a03fed838890a5fdb2a1f980725b3054154292f3828e76f50862201c3565f5da060eb3f70fb4f88819874441cb41623666da0388a189fa228da8605d16bd47c46d0da7e6a71b47c6645c87c5b50c1150db45eb63845c1d07116f50220fc5db2393fb10e993c07dad979fb87793c5c9c2f1e802c10aa7dad8965cb6a180e0b34f54b2708a2f6f0fb17116fd0d35)
(br 105
(k 8 12 0x9509e440f16302f661b6546d790fb6fed11c03b1877271787b59479f0271b770bb7f38577901c3f17e737919c81e20788be4436cc83c46d670d00e4604e3ee3fe0ee4f4bce0968e4e0736a186cf836868ff86d03c41a5ef21f60bc0d174b64d9b7c283ace46c3c40e1f875bc938788b968ee2f9ac5ca7e90752c045bca70d2f075dc00854c10ab79f85a1e22fd6088fc27b586877248ee364e86da53843a753043d3a775358d3011b0735)
(k 8 13 0x69b36bb84718f4c0c37adb8fa1ee6a0e1ce05eddbfb6fc3c86d0fb95ed3904ae0804ff4fdd9e005b421904ff41f6e145105f54a71b404fc2ba480e46434135250c230918ba6c5f115dc3f045356f2301f6229ab7868ba586110cd434279c82e8a4aecf6b6dc802d9a141f72a1387f613ec6da5e0bc96ce57b72406a8696eb0d0464207d812a2e49e48f66de2e06a9fe861f47fa86d11106b357d21072d)))))
(br 175
(br 100
(br 126
(k 6 9 0x2882184bf8bfb21a2e45139111736202366e434cc30d0544431867e682360e0664e20bf9864b0fe721e07621b1867a2793786860e18d8f861ac380e5f430d1d)
(br 162
(k 8 12 0x270cdf83e9946813bf802671b7e33d0c0137ac69a82719068021307e350f9446df836a2a1a34d4219f9b42ca186f2cfaa7b81f3685f17049987a81a8e8f8c9ca1bc210c4387b9034863a8d60809e319e3e3a1e03c0c0f8197e86d0350c28a8508f8d9445e3310a3fe289c8e808fe84b9d9422f011b13c017f104ff423643dc668fa80f582628e09b23f301b1b909e6a26774641a0ccfcc1b10eea184827430c80f7f0d1ddb)
(k 8 13 0x1f2fb8fe8853fbca78a241374fc3a0965e7d77211e6428dc9046c03d7e4fee4e42126a048747e05c0e9cbcac8883a3e1323a3f0849e14211f35190768e0447fc863e03aff8e03a1e60b320fa55ca07cb20f8f8e38ff8fb80483fee5fd0e14096a80a7e6cdc88a7f11fd86c10a8047f459828d90985db1f10d9b97f430d91ff80ecee41d5fdee424440ece4398fb22f18137f11fb87f413db85e5350d)))
(br 90
(k 8 14 0x428480ff08db2f50f9086c2774146dec4510466436126606ca30a0a11f9419b07e1e123e9207e3f77f195bc2dbf9591bc592d03f2065965e11e4792d0b2f2356f0d50a764e2f865cb03f23f84eba0a88881e1384f8e2c4b1c7c1b70b48336a292162a61ce4e963fa2a25af92e04878d9982854c4f649612d820f9503c547f40f6ca0860d08de3675d4c6c079690ca82fa90a88a85153608984ee835b3258a21f984879aacd085444c7f1507c1f5fb0979a10a88a89626ba085041207fe22df360b764a22dc3dff1efcd90d7390931f65fc31d069cc72151c11d17)
(br 95
(br 109
(k 7 10 0x96a6411042e91a98487621a58e876175054c392e84607fa0a9a8811e38ea82763b82024e5aa2485e8210c41df73909870e878048edbde54079b042476ed9dc3cb8adbf768391f27e179ced1683f10f081fe757ad63024d69f9af980fad0f70bfb61cad15a1f2bea508448556978fb85a2e15ce55a476603e1ecf573501)
(br 103
(k 7 11 0x25c0ff5ab2a01972ea890a03a5b0aad6f0ae726a0e6565cad15bcedea19bda7366029607d5a2e444d43446083de3a29eee0823d9b788c85ed2146fb3ad08a126a03b239c0423406b400a8afdd8874ad0f61203b20752c1251390f)
(k 8 12 0x4387883a2230f54493f3543124ce24524c31d21ad0123a25824cc0967ed186a204808a2a6048e9180243dd866a86008433f0f0093f361a19999ca35a04e6a860433501d94907c0613c3d4d59c0951ed0350f7d930ca79a61a886b68439964fce0d4043a3ac3b7851c32352cc36d12f86a1e9107ad8eb41327e0093c2b780df67932b0a01f6de7233c29b2763f2212f9b863ab37ac410039b621bd24a7d7b33fda4f83f9fcd2880997750d2f)))
(br 109
(k 5 9 0xf32f7090e4274fb60a735136f50a7491385c100f1c1a77512482076279a0f3095315)
(k 8 13 0x8ec496223a078974b0443e6428d699ced110a21e243236509027e700901b11d2133204964878da76f015cda763ad03ec329d9930b2221404598fb29920d43ec469dbfb4eb163d7720e725b7c8af5d393201e1e7ce729ad2822de121a5e28820e6f5dc86a03007db320d4179ab7f690d94cd06a1f76f510d096d12c1e0b446c40e4547f417c8c5f2d1117c3c6c40411035e10f506a1e5a08f6878b285cb7f6d381e93f387e23cc9a809eb7a4cd85e707fc24901585e51fd35a5072a5c2f383d84f5d0a2a1f83d59b726b0e2f90b9a025b48759990fc8c21ce79cb935116f0d17)))))
(br 180
(br 105
(br 169
(k 7 11 0xdd3047477b902e4b88c24bec1d048a81f11b10303a3f23ff0ec1d779f25cbfe21ee52e3f3664b80fe30e8f802777bf6c7c5827225cbec36a88f818d9b21b12c7577b93645c0a8b82e7fe760b89a0af5bd89b8362619349704e2db22ed610e197f4d1d0a2fa530e826098180377026a643853915090d182120f0c13904d4c245409182123b971b07)
(br 178
(k 6 9 0x1ae1a972fb02fb4bd733f04ec0256d749539007437dc10f0855d0a62ea7d3070b107c16983dddc5d01b7ea033907b83baff818e80739a74b15)
(br 124
(k 6 13 0xdd044746d4c8180f77077640403b9a0ef62de435125c3f3c0aae84c9ea9710ce52c2423176510e32d533db28212c240106425de5c6c8707881b6d4307)
(br 106
(k 7 11 0x1dc046c07a701432878056c014ffc6b78116fed007a73f0fc3c41fa87e1c3f6f07ac6a5439bcbc56c8f11383ec0480f4f2e6cdca7e8053f366e47c6645cd29730e0b825bc441d43c49c7187dd28ee8587e50d)
(k 8 13 0x340f6d258485f12e8baca5cd3a581d8fc80ec8b81e07414090e878681eca28b641d0f017709626678f829e14e426962a6787296d93b0243a1ed2c543281edc17b848773c7c03db80e01d0c7df3f043f0c0ebb8088ad3838ef151b27f725883f202a75f172e40e81e23f1beb7710e2206cb43c4299f97c2fd7b83edbc110f1394368167c7c61c345c358ba9c1dcb85a1e360e7f600236da1046c8fc808d8323aee3bc015ff0d71626ba17e2cfcc53a58fb5fa36936fcb7c1b103c2fb01d9172712e1f6c10177b29d2c54140d8382a2e7606d0f51b3b0e83a4b1516ebf613c10fc3d3)))))
(br 95
(br 182
(k 7 11 0x1943edc33bb8860f9e33d6ede27f3fb46c8886978038ea5c430fcfc4ca7180fff2721f6e0c83aea430422c43dbd50c1c190fd0c273c6780504433fd9570059e2257dc72e1deca283b87ea81e7e08b2adbd5060dfeba9fcc3dc87603845b3e307606075f387974f)
(k 8 13 0x74d96b807d9a907a09f47187e45fe8b2e0e9b56203534daee14c44da10e9ff6e3453fcd7621ce19f8388a11edc89455d06d075d00512073bcf12e3ff892883f43074f01c39e30e80406a3839e34f7d0f09c11b2050d568add9bf30d9173b02e99b2152970fb0925c5cecf22587c415146c8485c0a8e0095f397873e92a11654fe47c4893ee0a7dc8098914412c9c121a4d8907edf2e9f43d244308672324d1d771ab1226e25343e8c89646422e078079d849ad74c31ac010fe40fef7d3b21d333cc15d0743d1c0ea183d2e0fa871649c14f072d))
(br 119
(k 7 11 0x4f2658c4f00884b46c81d4f03b10134f368173c6d03990a24e1449c5ea3a0ef7f2f509dd214301f95f770545c13c4c5c04cbd62424cd771144b17335ddbddec0188b3b131733512122287f4b1708b9aeedef2e2f8ef9a359329f635f58fc5c3aa657c4cd2f710cfc27a41ac45333e203ec3e3332a132b69f5a27803456f713cfcc048a84b396ced80915df4743ef0d)
(k 8 12 0x82eb3611042ee4e320d03e321c9ec42bef7868a82f5070c31f6bcdecc3ef0d30c9d8407fbc34850a8efd5208f93bba18278c89e222293d0c13c340fdebe3aa1163bead79bd80f77278860fde7211c1d04b4088c834008c8221a4e0188a020440c6413ff883fa9f61ed2ebf6ade50ec951f12dcc84434542084ec20d1d04741510e8f2d60e5a2e0ce4e3e050cec2da11c1d91d7e49e1409f8584423e32238047e6065149e47990746ca0eeb083a0bd63ff74850c5a279dc5e2fc4818316725ea7ea7d0219c9fa97ab7b8860865ea7ea727def1d0d09))))
(br 100
(br 126
(k 6 8 0xa2238f2478b025d4341ac5c121a6630c6c173b05f3a97a8686c26241a682a21eb58b876358ec3bd5950ee1c47011b07)
(br 162
(k 8 12 0x3fe9f201636fc8d01a9e3eb600f280e1b01ea3586a7dc81f5b0c8a55b0d0903eb6e59f5e101ebba86e404264cc5ca1b93b042a1515981b0f5fcc9c1b6d4f70143fc2120fa358c9902a760127b967c3ca1a00b424fb91ba96c3085444f02d9848ee0a372026e9dd09424f37437862849d440fbb8c9ecc253dd0cfc418362369e7706d7342334dfb4a6ee1842a15103ef861a0854499dd1900f93a89fe84219085477400e7942964f3f34309db)
(k 7 10 0x1e56444278a8f9b60a8ff7c117d0f8da13c450a6d6ff794307d323cac8b2e51f7167ca7e25080fb04f05e5bfc13f6f95f459dc82a18790dea871f2224c8453f427ca384f025bfd0de5640c0653c433b6fb1429f93b1f90b26fd9f90ed3c6941878e94048a93f6c6ffdf475b0d)))
(k 8 11 0xd65885763393b5393cb103d824112c046ddc078ba81e2d615b62d62c405dc0becec47d1ce19d8d83806f06c53c3583db8f24f0280de0c5db807dc386b685dc10d8873b6b07d3034ad034bfe1c099dd98d6be209faad6a73f4b17002a22fb007c38d9ac1edc071444cad050ae26761e80c89df50e36721f9e00e039f9be85582721acfc51c1134f04c7a1f4bec568ecbefbdc13df4bed7c4bdc0ca3815391ac4d3cad2f3f4b09)))))))
(br 151
(br 165
(br 161
(br 99
(k 8 12 0x522226a5be814ae88a8e22aa85b2908be818c803819b82ef38287d5b550b6066f0e0aab20f71d6c5c642251caab60dd14597d034d0d2dc96135751c44bf9ce22aa0d7bf5d291740c0347372d134961f40e170305c175d29370ba0cac8a5ef5b174739dae0b87e9ce8e2a5640fd0bebae82c98ae91154bf67a0bd38b747881857478a5f3ed9ce2281853ae5394fae07cdba58b70314a557418d34148aaafe0bbae4f92924c4a4be717655bc134bec33d4a29483205cfe8a9a96555bad)
(k 8 12 0xa574dc5d0539cb6aa26b44fa2ba487d031a27a2a81ac853192a9260cd6a5ad8b84987e82832aaf76226924a377a544d03554975a11e8dde5f59170f42e2388effede11c5f6c3be0ae493061129a7a032aab29503d6f70faa5d68bad8fe836c7d45c0c23b78debf61fd0068e55c13d08e9214704f6dc1e8f895a0ca3832aa2eb7628a116b40a09eb9d64906f6b96ca42a4a56d16b45d740b8c82e5a8e3f82e0be0af885afa0502efe110535a235b45554124c0a07a8393050701f64c64beec4db130a4148ce888547db5d055ad87052df2614954656456c3a4c2fb54a38e259548c4793195b17a7))
(br 119
(br 120
(k 6 9 0x50460a7d224a423c684753679b224fa961601754052f501a96fa9a0688e02a790842520299c9911e34866c0681a2d341deb80614ada34dc1da9f5c278dad0210d95474b17)
(k 8 14 0x7d05c0b9d9528abe0440c03a90de55f4050b23fe20d140bce04cda8a01806a95f11b515f56d561c1de884a7923bd80432f5d1ef9505cdb5f13475b1a2268908e268a2abe81a68682ac68342c4480d1636a3170aa0ff9177e8e2e2a8115503894d2d003557d183626b53d180852df46c2144de4794b2ad18b9183f6d1282d86d038353868582ad3868b8b617d8d231a5f0e228422281676def2a1785e1c12a282e0bcb9daf86d3b1b52df46c14e469600a464267550b1bcce1bc848c5c246352caa5f463ea2c434592a2aa2a358d6c0d708aab2169481a436d034dad))
(br 113
(k 7 11 0x1b572381b577913459a581be87d93064da07438f01fbc282d483d45538993aa7db00cae2eab4153c56ab8460bae1276c377b304937bb117408a9d4849cf83ed776e754f1a4a06df44526e240d2281a8d6ba318f464690c986e470138de75519172d)
(k 8 15 0x83c611889262312f6c05d6f193c6a98ae4495dd4036251c05c4d6a1ca80b2f99ddac4d9542e9c9310407a70077d5f36b837507b620f6b44682469d4044bc63705b74e4a26c0f4e26b5a1898f25394e4e0d626f287064ea9c94232d224029bcc1c5abe60141c5eea1575c2a83e43cc2e2abd8ab82821d414ae899d530831a12a291a255505dad25058705bd6218b482f608c233fb2b59c238d25451be757c259560c68a58458d5d0a40caa5afa37523e8464ea8807936b114fa360fb260eeb1e0d846d64e93aa20eeb4fa3629c460a7d6b430ab1a3d9274e0a13c1df5d60c13635ac7d20dac15635ac5c8c7d0ba8f7d6b072d97))))
(br 120
(br 162
(br 103
(k 8 12 0x51010dd275d0fb3940609c04369a0a4043609c9f7ca27ccee9096803729d81f506e2614eca087c80c13a28340921230127dc851965bcd772edae832db2e5bcd937a080813f6fbc844eedd1e986d94aeb94094f085051076d44065c546dd18a73f707394212336c0d4c090a74b7f210de21a711d1dc84b4f72e88c6c191fa93a095d084f4048c8848f7417f28a411c68230926c283f267292700632ca002267a23055125)
(k 8 14 0x2a2434cb29c9d9c28b586c1251a5c0520b8e4e09511f441431b83001055125004fa1282604c18082dc9182e93b38ba0503f95176cd0df77401b4d3c766e855762534014484a9b8978316b5ae80696b58081a2d3b7d0b35d29cee5c08dad0c04971529c148fcc798a7516f10d8466e4a0a0e0a24b4e5d03d2f585394fc2e4041f942929fc6a08b306e7e3e33e0249d9ca72e94e4ab98d052f))
(br 171
(k 7 11 0x1a009754f0a0085b66295bd947013037284d5b958f316dca0fa1ab72a37c340f8c71ad81f7ca00a38068656c5c0cb49b44823084bd6e40056c64b45ca4dc0d8592ed7147044a3588e32212d003d74b084bd401a5a99b203722eca0992a2ec2eb94e0bde9c5d1b04605a194eea0ed72e118bb0a03063382f83a7085510b23b905)
(br 177
(br 161
(k 8 15 0xdd89090ebbb3a01674bc897587d9ddd01afa428277bf6e5e0c169c1c372151c0212937195306519539f0de647c4004a9edb2948c918196fd3a1219296710a0a019a6526e020b5346f134dcf414a38015fca74a4dc640d2667414b28c8672706b784ac8854b8421904d0a12cbb60b43ec0ca8814e38c8520a4645bb642a77e6fca0a4641a4705129e39346419065149c37d198e321a0297b1fd26e7464b4dc689e8642909655b17)
(k 7 12 0x1f53c04813b62e04210eb8b96ca8168b84889095113016dacb76c5c8a2ca0c592d7d970297d418480c74f71929a30380e362e5a026e08ca467026de462e4e86b9f75218394ea9009dba70d81ee150c1dae5c07b856b07430d6a2120306418277e13a09dbdd852505))
(k 4 6 0xa87e80b42d385e0adfa282fa7e725))))
(br 160
(br 162
(br 179
(k 8 13 0x60b8175d491f02949830f938062514693061272817a30d11969061a62eba3e0991a7a251747c9c1b4f4e5910a46fa302913c113de0d048d7d441679b63eba12a20fa90e975185b8d013677729278328c412494641070f3082263d2e938f868a69f41c465ad608cb71a2488ca417cf41fb03832556eb35d0b3055d271f00c94d1082beaa225166ba3e01c3d40701ced0e9ef06120291721232d1b0a409834822e46b187c88dd923463291f90db1a26b64fa8c672cc845c8c28a585b45831f46d8d1303b9)
(k 8 11 0x29c1fa04d2e09a5d5c0ceebee0860a089852149380aeb2f0608e5cb41360ecc1b5040c4ce5228165c0302e5e03d45d356e56e4ec0ff6c7c5184812a22614846fa0508cb417eaf8035fdb0d61ee263f2eba0c6bf59037297e02564228684d172dbfe5130b3179709b945715d8c5d6f0ffeb8f85fa030dbb613107b6131f929d3e4a71f16317cc6d0e74c835f31f9083db098fcc7cb79b213bf8d25))
(br 177
(k 8 12 0xa80bce8ac480a43f3aae1715490443e00f1157f9d1f42534150762647ad848bee80bc78b23ee631ff021c1e0d65f436c567413127e21f5be13af704c3ec453ec7df9060084826afbac87d5995004c7997aa6a8d1c05d671c224488a2e9a062ab61a0a5440294858064a07d1719d70cf412fda88988f1f60efcb72e1befc00c6b07ec3cd65455e0c042420819240917e22820e224890717ede8929410b61bfcbc4af7e52322e2a4605c1dbe82fb81beb583cb806f44a45c0baf86d241704746fa0b397037d1b070101c9207c523228c7f51403d1808b81d5bdc5187e8fea6c482e0f3a2a096de10d18060997dc24bf34d6ca45b4b1917dd2d)
(k 7 10 0x12fc64489a121363cdbee3b99500b89a6dca386db91f46c090961317b94d1061225190309418ea2ae07d8b948481160ccf135109026e50414858944bbe8fa6cc180849b2085f42ee46c8c2da485b2906c0c8c0072efa360e3640414ecdc803728264ba2adee8c86c5c04c0c0f520a756c5c0e894d2d)))
(br 175
(k 8 14 0x56fc15744e83fc540c345a0368fd43d47dcc73a2e57c038fa8b868be860610c2454af83e2b3aba18d445e00a3fa2a10d05441cf6b42bb290a2305003d70b95d940a7608c143fc1d9165c20ab87fba1d506a54c0b82e8f83a0d49660ae5eeaa303af9b6e5e1cd909a0905a8a2846379679e1f20a084de462e4181c08c9ca5455c04013a877060060d2c23d95fad1b026a204ebf5a02027c7ad51170121744ca6b55c09d4aa28a0364f5abe2b5455c1bf5c6f450960a8493c29944b17e2bb23783f46fd75129ad172302a060f9258240159709510a676b55c2a80c0ff3f28a994154e823db013233f5530a23f59728a84d6813d7026ba0991d681323d93b17dd19)
(k 7 11 0xdd2181f42f3aba2a1d83583c1ae82868b45c8097201dfe758c9d2097c0981c345c0676c5e2c45172031ac6b605b1ab6469f40401f2027ef0607fecc7c14f44f17e8031a7d031f476450dd094eed8a80a03ce9b61ee729d8f8b400f90743b305835dad)))))
(br 153
(br 123
(k 8 14 0x26c0a045b79f20d69a83a0052475a91b06f640024e25ad4511a4a6b466206c1400b373a1beb256c8a20166c6e8e4c3a6b4047617c0149144be3b5a092c7ad5f0472e075d6a4146c9425dc8288a50514013530d7c9403dee4c9c34b0351fa9451452e1fd7c8375a9250503f927726172524b010d42f0bf735a97521a8290de252026a4b2a5d63c1303635270183157251464ab57c46a8e0992ad228c9491247e14bfa83c6b4c9455fa90d410e6cd48aa222af80929885802034114335870d35ba992f86764e8c93bc307fb07badcc4d40207f4cec3cea45682a3e6a0faa46da8cb821591505259307)
(br 119
(k 8 14 0x4eb640d770689aafb9ff82d06e8acec4352fb8435b00d3fa4ec279a808035f250b006be80bb87d3b028a5d6be808587dc14e89ef60469e16760d92fad0511fbb70f63cc49eee2781a23d90b013521c495f1daf65e092be02164a360d49d054f6c81b4f0d43f664d89883a48f3c14919f52eb44d88cd53c0400919283e0d4bcceb60a4d4068fc8d5920a467617260a2629e2b56e6ad927e185b354b851b1310b26ddc458f4d496310831fbad1f43f64b0d6dcc5dc16cd6b43531d907f431fc34d53c04006866a9e06b26b7b20c45a31c9ad89e061676166b4ad4d97e8598fa19a85a33d68161f27a13fac4b2a8e70dec2fd2b634ad3503254d)
(br 111
(br 175
(k 8 12 0xda866aed11b5a7687cc8800af859e8750711a015f36c3c2c0c2b9fd4401a8a08073a0570446afd4a2815eb426fb4bed14be762a26c8068abe034648813d8d1a8829039d18e9b510520d5fa90a52a11655d42298af8031f1d0f0410f1d03431635f0742bf4b1ec544042c6427d98349fed0a3455f07cc88f4a303067ed910ebdaa33d2f0768f8087835019b06a1f21081a08393620882ea188623a3b5fa91b2315f0100cff21647456e0809fe86a1c8f53c4590f9165da4f031f0f0b1b)
(k 7 13 0x450b6c62d938f80e13c0db50c0400cb592165b80600dd6dc540f2dea46c1c09e2535a149aa280f7772346a9e04ddedc0dbb84c1e514503dc3b94836da8b060da07da79214b61481852466b1e8616dbc4a20707ec1fb295b915dc544d8d845290b029037d072d0131))
(k 8 12 0x4300e5f120886163e361921fa07ea7d8823c90b09b52224b44f10bffcec46c1cc461bd9865e0d46c808fad88c2cd72547b1f32410c88fede18ede90d43f87524483e44f48fd9db622d88c1f91c31b079303410d3dc0d22222b43dc91ed2f007f688c888ced168462476e6c24486a5054c1c06af9827039e80f1f91ed2f1b021e10847f5ec4656a445f230b07c548021f23f2207faceb4faa7b8ed1fe1037d675e6b7bd97c993601e1e6020a21e641010f9910a44f17d3dc440fa7cd8188c643d0b40c07c042cc37b0865a06619eaf821d68f8071f01c3e4f407cbe4cc32d7b10cc32d03414d25))))
(br 157
(br 123
(br 103
(br 119
(k 7 10 0x761d8256f09353b4439a869990e23044870d3507c230fe8ade23da354be6148eb870dd701ad370a3216f04464b7844ffb4a32315a259ac38698804a29a815055fc0559dbc24d49413048cd2115042a6084ce4e0d0901ad28c14c049c4b0d213106c0681bb7d243928e96bb7f78489b0f30b029cb67053e91bfbc9c84090dcd3b93)
(k 8 12 0x85ad7689c942643463ebb2c98481f9530484b1f965a4c0f95f36f30c465c591612767f2661d866b54e90b3b93271bd9a0ef372c66c380232fe01677967f0f32145e07f5c02fe5f24a0427727923a3ac8c3572967bc568026afe3a034fc76928d43c435191da1af2b2497bc0325f28b01355333087953b052323b23008eb8861c346b8fc83e4a326a08f69b8379382927cb671fc3464e5a6cbc08f6cec2709cbc1aa612075144a0524e035a29bacfeef5d14c2d84fcbd39a6103fb607cbe4123557c58e4eb627af2f79d8c9169903b2799ef00d3f513e68c727611d0c7ef5d0d404ef3b53219315))
(br 106
(k 8 12 0xb90ac9807d9ee1ee4b5b1a3b55a62344ad1fed37013722e80109ad4107c0247c456166e4d140099866fe1540e024685495043311a4afe0dbac2509416f03e04a5fe1f6104fff4445bc008f97346007ac1f9b1b9fed02c1d315182a250099808dc82285150099d2868128f84c7402048c40275d4a1a0499dbc3384a092809d9c25bc09025fc34eee400e3fa2f725cd14c33b7a2c2541b909159335)
(k 7 14 0xde6d74d81f923034cdf46c0400f87bf48ceb92818a4a2801135d7e90f77f18e32924a8200feb9fc9464d40f9d8964e6c07e93a45f47409c344726198aa92090c40fc99d94619c861386c9eb9281a31518cc05fcd40ed9e4e6c00988090d3b7db906e2a9b01535937d0d73515250661d4106ea602c8266d61d3501aa6497d0107)))
(br 119
(br 171
(br 105
(k 8 13 0x33c1297e180dc370d347e41bbf866a1e999afe4e35926471ba083c869baf8152f86e1893993759a1afe9a0ea1abe0ea1a2207fe1bbabefe5e6784a1fa50b351269a2a86b321b14aa63abf8685be817af8467e6211994950be3ea6b13255f4472585f1f53587e8db2bb66204f34375f209ac06643f17e1c6c05c382a7e3f94b86044c41eb0e7fe1fd9bc099a88f0c74b7934fc4f17883d4099aa54c61c7d47907f0a791b49e369b87a9a8465b316b0d17)
(k 8 15 0x431b00b43350b988268f8e386ace6e1ca1a0f97c9c883f85dbc4db095df7f6f16305fdf161a137bc1f91f53190c6c2f1543187d9a86817cb1b04d5a11cfe3de0b8986a69885a12a2f8e07e47ef2ae58701f99517448266a9a1a168e58712a2e891c7326a9a1b160893f70d9509a7f52869ab19b8097085f37c71712a2945eb3201350d6cc3405cbecd4c53404868bf40245c34d4bc4db381fc70d03e8a5f2201b2a008fa68bd8e4d6c04af80de7af9f41ff4824d64c115a26aed618d81a94a94ca420845f0f5c30d931723))
(br 183
(k 8 15 0x67662e03260b8ee1f91dc5c04dc11af83790918b928198b8688c199ffadc33118b819f784d1a4394c4386bb92f445d1225bed8e0811af9f5136224e2c5c7449a3823aa41f553938b0b4a6773311e895b1a7d0116c4ad6c888d14c419e7e56e020c474130c64c0410ec40421a68eb187c8aadb0046c24cbd47493013109301318b07e4aa13434c58d6c09c6c24310246c0993172303f9315ff0e8621884d2deb4aa26ef4a056c57c27e88543f7717013335)
(br 175
(k 7 12 0x45ad0342686cc82d4d43350c6440bf689a17af8428a8850f9258fca34045eb41d0bf9a4911edea19b320d6f185150135331d63ac0694d4be14a421bca4feb40fa906a42a1964c2420d486e127e6a5619a81b11ed1723)
(br 179
(br 165
(k 7 11 0x7febe63b89a0811afbaddacb707987caf8ed952b56c09d6c888d14297d23c3ea22d48336b771aa3f617ddc2949016921e61f22681ab6231dccdac4c0b54c99a85ff0d10e1a097b63ea2151cfa355b0a67fe1d06f21c71f5d1938b0d6ee1ac7d4fe44b5f23d4a61fbb89998527f047f09a81b6f20e894d4852ed4b2317)
(k 8 14 0xb9c811afbcc19b8d1198b8688cc462f265208e0c0d0f9047060be7c3e40f901f21eebe65f03e4213bb7b89a0c680d5b11a280fca745da46099981b1f528c361249a09da462c47e4cc3e48d0a67c407e9e27e6523f2135b1737ad08c8208e8c6d41ad1a6630f904f5ab69a03f6dea7755330474619eb50406c588c6c1acfcc35344d1f83b8fc0d8f537ad5f307e1c9555b0f1ea7f25f0729e2a663f22b56c1268c24b78a0d6846f26e1054c0b4910c7eee66263adbc44613454cc2f0429ff2f03dcdc3e40be6486dea6623ad9335))
(k 5 7 0x98f8a7836b62335152b6232383f954aff8236b394b31)))))
(br 111
(br 175
(br 105
(k 7 10 0x90e8410f12fb6c2b9da98744c07f4e41c355510a760ed681d1335651503b5a0d80f14105aa994d43c46c28175707f68a35f7585c1f5a0d80e3fe21454be1f20af58096f12997c5c2f8823ee7f6f50f3501)
(k 8 13 0x215741f28a3b3d8f602be058e816adc7d4068ced08d637b2e9a820cf638cd43e47d57c068cad03e03c58c3e42fb7a8c5ec07b403c4d5948d04dc910461e0eea402be1aa4410ebae84121231d0b3b40276f74551ed94557410ee97c8c5c640041e866a07f6832430da8b3e0fab80f85a1832ae6a01d0c2f36f6bdb182b9ab18160ae6ac7bbae079b74209ab182287c8798fad4ae8570a43cbb5a1d60f87c80a2802ae1c87f6c881d1d63a821390c3b215f0b1d2be0ca1ee423a0ca6aed0f30157231b))
(br 171
(k 8 12 0x9c2c8c0701c077b01d6d8c078b1f0161e066c40e2e0d81a1d1300de50171f6b61f61f0f012ca0245cda1a1f94cea0e2a0387fd279012071f105f178b15850135331935223808c9a92ff0380bb5b743a662662046b611f28787d2f8080398808f8867a5452b606f28787d9985f01830ccbe0f04c8233dd0520fb0f0b0cc330f072d0da4a9c8683f202052b66aca069d44208c85047533071537)
(br 165
(k 6 8 0xb85b366d21c708b9985a330ce7d0405998e8337718e4636833d6662ed626036fa05cb4336f35f300f11733136b07)
(k 8 15 0xf5a0f85b1f048fc81f8216f71f0f430710caa2a89e550fdb67c57fc09d04d61e23f0ef1e0b1fd7e80cf5bb83d87eefc27ee27173ac2cdb3e3f213dac0bcfaf898173f05d4ceb01eb1e1e3601f53f134f6b07333504183df9186b072d38dca6738c3f3e15ccc0797fd5f9271aebf4cc4c2e8fcf8c803a3c51fbe7e1fbb280e52460ba43ca1ac1642465a6a05a8b366d015b131cd9b46d03b62133e2bfe468fc88379064be1e2607894c1fbcb5866360fda148be124880eba3e10834b4078161a2b83d457771b1f91ac719a868980f1b1bd43f776b0733ad37))))
(br 107
(br 175
(br 177
(k 7 12 0x42b2a551a01e613d24bb30a50a03b17db15a420b8397e805b7e9d9ad98f85fb1bae3b66c1dee8318f20f78b81bad57c108db3ad235da6a038122fb790465cd179302e1a9a6e8621e6188bf324d908587ea194ab5e79e2027759abee2f988b8c87657165151a59addae6a375209f20fdb8be3ca5fa356515)
(k 8 13 0x3f2520191fd0b592b8fd680c85cc8a686573515c622f95eb43100f6815c3cc2c8219ad0528a621f3221680fd99964c1742969d82d4888876852f0cf6817c993754018f0bc5a82137542d4163032027ea6af60b44417f2cfe16108bc9922171b0240d4043cdfc414c9bc990906547ed68026a1e6189d831cbc66429216f16ea0bf865ad76e58b8c9189ea21a0846d68026a1e16077da35115733))
(br 120
(k 8 11 0xd45f3f56a9928207e86c16a387d8c0683ec786f65d00f3275f2199a68123a426dc2087988fd203def0ea448e582429c91047c6c1c2303d941953c465db0f1b03d9a0787983f5915b2e99247527281886e457c919b5b3248c661fa160f934470d12a12ed0245a8e17dbc821929f7679a108540177848655b72968c9fabd87f77a78091920ee82d8cb2819356d8082109132325b66a6ba0cb2465092317)
(k 7 11 0x111f1743e3d8a8690c0457c4348601f6cf607e85d6cbccb4173e82c178ff9ae4dcf81d04430b1f1b16e0fd4d05a1fa16666a0af6e0e2bd8b2408c5c649a5a0455cccc40bf4876a788bbd87f207db16e1e05eb8d81927a8b9f7043e87e8af6e661483f42308efa1a2e2a1341c1043cd36dc4d8587e811f2c1c4429063df8e14e58c80e0d4d172d37)))
(br 105
(k 8 12 0x6e1ea3e2024831eabe60c61c857d3f91e4620170f5f27f21f5ff43e07f26b0a3e2de6063fe61fa0f8853827226d6148c429b10690afa06e3eb3e0de59faf80856edb2804254dc3d4f2c91b0f03420e0898791f90c7441f8687ebf2260487e7e61fafc819657fdb5306c7ea130c4fd7c0c8d8e5a53786beee8be06b0a3fa0a575a6a7321a85332aa0d47ea72410d453c20c8193f53901e2528332ca0fd1f7d27289e379f70bf6230dec7f53c43d425174d614341fe7d84785c11961e247a9f8fe8769fa87881a013f530715)
(br 114
(k 5 9 0x47b46502cc4329ff8652f52fee835651525190946c0d8bfba4ac908465191593)
(k 8 13 0x5a0b50454dc621686c0de08b416a080d07e915371882a2d0d8c40d608544d2d3707c1b2f885a9ea9a16932121b263eab6053109341cb4dc0653454d461094008d848686e90938ca3e8684c981507109345f269922ff290c9968fa86e048b5340c56f74640a464540c56c67742d86819652f72f883119295f933f57b02a1a2d0d81a0a8bf1ab2ed8c85fa90fa8d9284a0cbba325a768b4090d153719417d9a3fa32a08a93853211ed320ccd8fe968212d06848db650084716c6594542090eea7b8ca02505346e938a66f2d21024347d4027bc06848ca3239483b6352153150c941210a64213ba06594990d5f3f5935d)))))))
(br 123
(br 109
(k 8 13 0xd3e9da4307afe47c58445e1a6a16cfa0b8fa393b0e494d43411ed07ec2e1a92a09b80e9afd390345d4f4d74c33e85c493f9f40fc7f408c3a9868be99d81a0517582e507eba3fa01b83aeea6a4a662081af4e997b81fb3340a2fd9af4e9ae8410bf6c3dcf40287c841d4b00d53cd01e63a43a62e1f74c069080dcd1ca1e643a62e7605c747b05cc54c9702eba10916bea9b354108f3d350845cc43dc19a3b1fe3ff530845f4ea456828026a2b4141fb5dd43a6a028656bba9aef9f083f9d0ba5fa2e568283906e7ade22fb7fd0e74c211feb87e2eaf8f29a8fe869ce9c84e8f89059ba65f15d0d7743551db2593)
(br 103
(br 175
(k 8 12 0x1eb26be1757ccc2e9985fd7930e7d31f92e81dd735197f4b10404dbfb40feae84c34cc2eaf87f42e8fe91962ef083ae8f7f1d1908afe75864ae87c92dfd7ce13788feb09f2f9eb412f35dfc7417dcfcbac74acb25aefe3fe98fec9e683d17c7ace3790c98bab1044740e594428fd87c9a8098e49e5a6ce710b26e75d0e71f9d322d690a653527e51548a14ed8cb7f10863eda7c93d6ac8ca886ae738c67294504c1d782feba75899aeb926db1278e292aa2ac82193c931)
(k 8 13 0x8e04d54c49b1b954238526e3214c981929196321155335b0148c938679b27ca7605d1903290fc8ad2ee69985fad02fab6fa4a46442a2033eb392f715bd23a14ca577364c14be8937d2fb049bff8fd94ae98808f62b46a3a19017a7aa3dfd764cc41764fa405330bbae5b310fd24c12e1f2289ce9c9d6832db0a40adbad31014b023da155bc459030d0a455590aa4e13a48fe3ab63206252ed410a4297f1379240d49ca48c64dc0056f0143d57d7d412d7d6c21c97f310840d9943996276707f3db4fa482de3a5f36d5fa6da7e5d73f66be9837bb78eb4dd627df9a0125e2c96f0e15f276700bddbc4a7849c646497a9cac92721519345))
(k 6 9 0x5c87aea19cd5464c174d40b26c34b0746a769b95a08804a5e535330f427e166e7417b87c82f7a54dba90aed569ca6a3b9a03e5d40551099325)))
(br 119
(br 100
(br 162
(k 6 8 0x45019300a02459709e021556c2d9481a29a82db185b353d450a36e451716e050108243031ea2bb988b20f90c41a87c80998315f31045fdc3510325)
(k 8 14 0x337128681166734342413206128fa8cf35161a2e003631ea2c98b40f514345aee438fc452d08abe4ed1c98b988990306751b108b0a2999011145b173103d2718e6d5404a5ff361093aaf2852aaea833e910e663ef62225a20dec9b0112f9374bd6c5328e3b0a28a4a06310068a28a780a1801331c6aa017b0127eadf030df01336fd0be6630f8dec7c4251fddc3301a7a190e00e3e6946da0c0dfc9913a063ea3d0911004f621c445fa250ddc32f54303e513c4f010cd1630f353cec311fa886c604694317f3d455b0d35))
(br 120
(k 7 12 0x4e94425eb01e87ea29883dad0f5d68a03461166bd61d87e8480311d5f0480c58015f332f03965cd051b09380823459cb284b382755a96ebe18729404fb63ea8ba599090064a002dfb4a1148c661ef5a3b1fc23e388fc36e0e9152cc57c34cd0c47d41df28183a546c4062c0d7844e0d4503bcde11d232117)
(k 8 12 0x7e8685b1540c030d78744155ec7d5174a1aed171dc3d4b0f494f607a0a17ad05df40428922ceda0b75b225e0293f41231745a33b40fd0b803173b05c25eb02f9908a2a580300f347b32116d350d0099d88e62422e094d432a89d918229f988698b9c8628a03da8208445312304a5b98a28179e88c6d034501eda33700e82bb98814d69f4a35887443391e9abb82b4bf696bf621f9c8b808669c818afae993c4c5ceceb2768cbe10cd55a0a034d4bc5fb334e43b13172533)))
(br 111
(br 175
(k 8 13 0x10f593a0e0bb3a0e17a50b25fda0b27ff450d4bc22918027a2e568d476ae98d22237ff576f06abab12288a022eceedd1823f9434d42fed00e462d0c4911f83f6a082d5d0c403da07b1365e503e48a026b466e48807d881804633a1620746a2084f5aa07b63deeb0e13f55f1ec3bb71b68ab3debea0188aba3dd53109ddb5d0848c7b460215f53db12c514233b0215f53d01511719009a50257c34ed0a3b19f0d2f244da28ec4040951b280262ae0263d5f5310068c5c174471309c108382ea05ec482a65285c123a87886f10f3d1fd0733)
(br 171
(k 7 11 0x57076981f878838ea511d41d3cd476c38ae9527dd4c648a0075b163bca4062c4473f50317d48d4c6467a60eba61e20b9d5de13a3fa53b10521eeba70e0e62018315b0314103c13315f57f114c829d5f1b722c134f8826a663a62e05cfc0302e7e6b0e05cfd0416bb54c09330b506dc1c16b8cd40b8682e6619034f37)
(k 8 11 0xe5bb4eb4070780e03ac45f4c01c7f4a2721d4f3500e4628c1cb4698b946ee05f4c1c0c030823fa51070ba0b9ce985f0f1fb770a3468a0383907530e80ea29e6a69b8c5ba0a393c1b41c0d7403db9a6ee3e07c3ca2a345ed3700cb15b819eb228fe81fb5d1b6bb6e51a1d140c1fd5b9e8b82fbb10cc7f43a17d5463f651a28191db73d0d42bc78c396e5f1915d6c0be99f416949b514dcb733037716fd61c8d3375d170172fb2eb4e8d44170fd84f9fae805ec4e4ba6f0e33d31fd0731)))
(br 107
(br 175
(br 124
(k 4 7 0x11a09b8ed1bd42462990098fedb11133)
(br 103
(k 8 13 0x6835d7cd0653dc03ac9e99630f84648c179a7c230f300462df260293521231e8c80f3035be4c26c84f4663f63c10868def9a188ce3e0e665fc640c908340686a43264d0a44d35194f733401879862764f8f8cf0bf880d59664849a06c38189d87f847383d5f18f97f537f87ee72949a908c8fe8237f0c819350106b26118cb2842872dc64c5bcfd41fc35340486851216f06247838fe87f216f3d9317d40f6b43c62fe0f48562a2338e042466e4d08c0b47f41cf40ff089c864c1aebebde6269e69440a79784314f71e870f79491831455d7f1941)
(k 8 12 0x2446e1227f75f70be7ebae008ce631fd63285d7f3909930f41e0504f0f02d68c4c11c904d40c40e6c01d6878c3ad05304723f9fa986826afe29ee0181a12154cc07d682de53503c3e10068b4c51fac0d065fc1d71c357c2403eb46a73863fa9a4789b3608944372d41374141c9abb451310f2b40fc99ce6273d68784d8864e3c1111a09a9da353b4630e06a688fcd3354c4d81879c9ef9f099a21439da00c84214119e6cd410ee82856ac9e86a6e768f87c980f3d4d1fd07)))
(k 8 12 0xe43cc37e93d81f5370c1fa6a07e9ba78d39310c6f8626a4ea42543cc3c9a3b43cc9a16a09b81187879c9db838ef1052a06321f5ec341184523296f101c420648dfd4011181fe14d91c0f5f4c0fe480efea698641efaef726108068a01c45b786caf4846450076fae39493295d1192607f54c640fa74c44be80e725b8728ad7ef117a607e97b2dcf61964c0c94918325ba6826e35f4c11908c249ca8be2d3ad5f1a3a61fdbcfe32a23803d1d35319b73117))
(br 105
(k 7 11 0x14f4c1e07894c1ec40662f4cb72790e3116c34014ecce997b89e03c47f4a60e22c0e1e2458c8a79ba76272078251ba9838820cc58d73ffcd00c148c9062d9b323f954341f8fe81e23f9fa983e9ae8b12f83f070247fba69afe7ded827c5f7e09a64f1168e0788fdfdcd5b1075313)
(br 120
(k 8 12 0xca18a68be1a2281c134f07c312f7608ca038fce82297d8cd5f7d319293f57b394e19b08bc2be6510351c21032b7c239464a40d473f526536213383e16cd91ce529194f7030196506c38ef079b3344e0a464b4133214842ca820841cb73340fa6ca9ee08e12ca4d17c340100f8e3e2078532d07e564908fa852654384717b2834240d5f00fb765068c8a617c57c4f93fa806dfe3553e90238a6647c592ca82427eaba048c73289ca4640c949bc17f6c6a29afa898293f504aeb29085fa50d23)
(k 7 12 0xb66f00635e116e94348bed00dda0884f707109682232848220e0455f5111fa89491a09b813031291622ad988ca052a76e06318900c1201353e904c86dc8a520a54c14d6a285214ca8572fb69a98bea836e62288c4948c6413ad894620440c2d9a825e517ed6c0f74641fa9a842cc805ca6aba097940c07d65c6131dd5b0d062a22093bde51072d4d))))))))))))))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, true), (130, false), (131, false), (147, false), (148, true), (149, false), (150, false), (142, false), (144, false), (132, false), (137, false), (122, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x10000304000000000000000000000000000000, 0x69421c00000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2.result
