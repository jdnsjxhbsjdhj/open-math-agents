import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude 3 prescribed colorings on cells 0..278.
Recover the other four central colors by opposition, without a global symmetry.
The branching certificates have 121949 leaves before up to five automatic splits.
A leaf consumes one zero bit. A node consumes a one, a nine-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 256 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. The split positions here are encoded directly.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1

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
theorem closed0 : ClosedState 279 (0x1428000500000000000000000000000000000000, 0x20000054001a00000000000000000000000000000000) :=
  (br 172
(br 200
(br 110
(br 78
(k 7 12 0xcb0ad1962ba2681fd6f4ee8fa658d2b383b43cc9b1ac30c3dcbb1f59d034caf28c3b4ad2441960ff3b43dc7faba34ace0af8d2ae96660816b2cddd6943fc5990d61435ef2aba1ee13421ed985bccb6643029995d2bdd333ece9322ee0d226816f32d3329e5586396e2d62ec639863e83dc63b7a675410d09ce16f276559ee069304f3574a1)
(k 8 12 0x28c56b1e678559967b865827ce9664332d295e639420d298e458af0d29562fcf72641777343dc306bbb326059d51477434ced0c70ab0f765cd595ae6863869a761a63123fcc72bc9969414663857932ae9220cb2245682ad990a296e156514cb05cce732d416f42665b8a293332d9d05bcb995665839c3a98e2acb7574a115d044caf30c2945088995e6382acf732d9d264e502fa8a18357c3cd673fc13236860c9f1d4c71450cb98613e768cb9327f85095605f16765cff0bd8f05749f3a45086754563c1867f860cb3a8a558cb98331da511457428ae68568af1a45fcb7b3a74831c9d87f9571dc2accb3b42deceabab38638aea8a1fe1fecb8aeadecc9424384c85156f734050adede8a99772e65ed457344ca6618e39a55ad612a0ff156e591a18e508c19d11a55d2ccc1))
(br 103
(k 7 13 0x32a8b8ce82de5cd452bc2cdaf16f28ad08faae821aca9e2093654e52943b424c635973c4634769a6059b1a434f12bc0faae8aeb3a7296a0955745acc684aaba428de88511e1a6b586cce98b52358d3c41d232c8b3b4b903fc5c8191af21c350f118e10eed9cd674ed042d6f2f65cc951736755d30416f2bcdb8b78b795e6ddbf39a5042be72b2ace8af8698e516c1fe72839c832be6090e76810a699d209134ced634ad)
(br 101
(k 7 13 0x5991a2758d05993a3acb505a9720b534d773b41f44285781f48934cb508b294e9012e3eb7a0b959ceb3b4ae8df8b7b464cc654ae9660ed2d4569d6056b46b785f96f1536fc295a34cd77674e50498f11fe0d44e8758b52b59d0b50b90d408d28c4fb7a328fe95f2d667421630c758c9aee5adbd16b6d46523c274d284e9a57f41564382ac8713a32b7a1761fedfb3ab39da0b39d617b7f5af19416f3fc8d16f3424e874c8d0d59d574c1)
(k 8 13 0x2b4eb2ee7695d1771f20e9234a504491a0e7224ed3040990d2438b33ac2663bcaf1cebb95ace811e7695d0c30bb97316a99b3a569820c295acc82b4e72bc39c266ce95a173254ceaba609d20c13b407d9325694a15a6085cc2dd774cc4e8ed76c16f2b4eb6559d0eb182ae9ca6383ac599e2274ae8598eb4342dece98d072b3a19d5bd5d21a21a2544c8893b4eb03022050d6ac15e274ca8beb7b3a0e910286b1a7c8578234e939cb32d42dece98d16f31a614970ed0489da0e7674e516ceb08d16e27c72966568478b50b345c2de7348f1569984d8b53464e8748b7b460e75dd332b418eb982de41a8a1cc639d22d635e21443c77276b791e17334afe81564290e0770a721487195bd33ab39da2e65bc5bdaf16f6855d304d3))))
(br 194
(br 198
(k 7 12 0x868434cf1666983a44e9e25786e541336de831ecdba60b374cf121a7b81d256b72cc83e5af07fb7e3e5a51c33b22d63ecdcbe26859b59c1b9724d9b32bd86bd530559ce6f435e4e8b31416f4d31ee266d5b4e1af674abb32bb8d3839daf0dc8ab39da753c34edcad634650466dab01ce438ef6bdc963c1162847495a0b369c60daf0699262b58f2f5b954d75)
(br 110
(k 8 14 0x142568c10df9895ecb199b1ab08798e99ae6e68a98c49535cc21cdd886b1ecd9322f60c7285995041f6505af058c734cd5306743f942e6a1a26666ca09fe2a85adbb079028d0d18e3c98a148cc9770c75cc6bd6307dac6cb8508b1aa63fdab73418e508d9505bd0558c72846e434c5186acb32b5dd24469c33a568e9942cc8ceb2e0a143424439cc13fdab73464c1fe6583fcb32bdf31ab32e438609424caea39a29ed58d78a78fb584ab1771931f6b385ecc11b5365633fc33250857834c910f299bd21b5804182ab973684674abb2ee683fcb314216129cfb264c76941ee3125b8c145ca78364f360c284284310bda2ed799b65c0d643453c452bc2d6cd973314336bd869cc75cd337a418eb98d9b561b21a663cab0a115a3cdb37b43323cdb36f45cc0e74cd7554cb3b3aa082bc58416655922294d93dc18a4f8b33cc3646386c8c60b3b3a638c165c1676959d604ff2649d)
(br 134
(k 7 12 0x1b21ab2d4f117b19d55c5dd671753560f45582ad636541fcc1b465a85edc918f6cc326c7956a7869858cb5364fb6bc1e24e8bb9531861af2d5950f11ce8b86c9f6d585accf60c39c39cd199530c7db42b98ba8698bb9ce2ee6c8a60c71a636430ccb0c33a5bd057a1615a3a5ed05398a3a5bd0f4196196de9cd6ac735a132e29b6632a1b27db3a17b65c6985ec9709d3e4d92ad9b)
(br 206
(k 8 12 0xd91821821333046caa61827f8315f10c1154f16f4304584d969458c408ff0b3b5658cf10f4b56b096a14159c39d631633867f83c4abaee077a6663ae6d38b1858d331822c678b7a18234cb196a087bda0d32d4814cd7554c60c3f2d29416ad612f4584392b09c23a43c88b9822823a46087a0d34cc266a998a266748758f21994ccc15d455c58c248813fc182998a0899bda2483ac7caea40aa61c96ad612d4ad1331333042ae478c13c422eab8a9a6665835e99aee12e5e85cd33304c717733254c304f1056a1e3bc654a0ac218278b561660f1264c1161315a134c14ab385fac63fc27c878639fe0cb6fc50b661e64aaa62ae13339d7369c724d0ac26c8314c19a15845dcca9412cc32ca53849d)
(k 7 12 0x5cc308d597367c625633c5c30cf2ce28c33e558738cb6cd411636555308b13a29e60ccb9560e9184c10b9b56282c18bab2ed9b4e16370c1ceb1843d8f5d55317502e663982baba66fda70b1b862f65d5a7099ac6a9b2e3da2c2d28789532d458ce08cf18a2ee59b922c231e58d536cc5d4f69531af29eb084790f1e1284f1305ab1633921b24a82cd7b2c6608bd9631b42f65cdc317369c3a561695a1734bd)))))
(br 191
(br 110
(k 8 14 0x39d7318f55d9905eccf9b26e5ed0b993a7b41ee4e9dd1f41ce4e9dac082ccc79817b5890c10e0a1a4e8274317c41bf6855f35ec0872b72ccb6a19716b5bdc116b35eda865cd7ac61ce6e4c1ad633e55d6f6645ac3ed731cd1da3edaf625bd1ab0d5b5ede9a939a19b55c60dbd3520d3ae6cb9ab735995742be5d8f714f6ac53d970bd60c306e09cd5bd7507fb565bc31c7b8638f20c33ec7b9b215f1ce6198209934c7b8868b798e3c83fced2ba60844d5d3948715f0d9504382c1aba59839c7694109af68ae8ed26c6bd9f275e706c8cb1d2868ff1932ead09970619fe35e8badee887d85dd9739c2deae8aebce6c84c84e98a57dc32aeb1864d4515765c68d8363d9d)
(br 124
(k 6 10 0x616d5813122be0a734c7b9461865bb2a6ca1a0a093aa285a8c35bc16a6987d8519866ca1ace8b7834cb51f6d7839cd357d8d)
(k 8 14 0x1bd03edaf6d58d06c9ee2166382de72a1665818eda99958ce76742ced7839d0d0d32f5730e757c1732be6ca1a634fb0b18469f630ce7034d0d5ccb7a16ca8ce8afb1aa0839d730b996f42d95086ae67d8ea96731aa0b265987894513a1ed45c16f45d9d734bd0e68eab6a748daace1d2628ab90f0e931d9d3b46740e76ac7b96f31e0c75bd0b675170d0b9a2162be58ce73022cec4b6a2de0c55bd810e96859d3b45bcc48cc9d16755d6bc2c6605b5010b5cce9302da9dade85bdaf19734263d730b568c16f76d9b175302d7831cc55cced675933043562cc665eb6741ee3c47fb3ab396b076b7a3121e24359d19d58dab0e68e6b7acc96365cc1ae62ba306ea834dab0ed42d570364f72cc6accb1ab34d676bc2ba59dab30665d9b1750d18f139c7fb3a0869ce43c7fb3ad098305988689716669b6660d8d57d77)))
(br 179
(br 206
(k 8 15 0x66cc782de65bb65042828bb26b981b2b1a2618e7d8d29ee34a758628a09ee3ac8f08b9fe1b27d8d29d6dd8a08fb0c33fc19e70857933374504599b27b8b087c85a34a3d86092a7596e0dd4cca0866d6f574f319b3ee08798e10f31db52c2578a99612f4284d29b2a0b26c18e7851593684326a994560c0d93c5bd0ec9e2d2b2e1d63dc6bd5306bcab3dc759e2998196789d63fced08f0d36ec19e558d306795634da52e6c98514d297364c64d8d32d1718d0cb1e3704d0b2e3fd5d5dc2be65db30f960c1ba618d08d09860ff695777dd1716f2a62befb85bcd31ee58e214cc3ac31cfb1772c21f6638ff69432c6987f98216e3fceb19e3e41fe65aeed7b7ec081ba34267ac667dc31570cf58c11733dbd5bd730ff1e2d286f4953661345ab362661333ccf70715816ec60da57cc09d745571421e2d2b9e1b532e13332dbf745bd6bd89)
(k 8 14 0x1a530609d3dada9a57748680bb3b466cc15bd8317b6a55d684382f690d102bda2be0af8f2568b90cb9a132cc17b4ed07585b9f26c8b583649d2dcdd0eb1ba76a1ada8cb8ff2056d4b09dd0759a113e3420b93ac6e8c16fded6d4ed6941dad783fc76b4a1976fdaf6d41fed2b82deb0235e3fc504ae8ed3ca0b93b47d0605973fc3428b8af5bcdd6f41df17370da130631ecbb7ad482826c868445282605ed3741765ad730c11ba182d0873d816bded05cc2adaf32c32c5386a374c10e52e5bd3b45ac6f59b04ebda3a2deb5e86b6ac483accb15f0ed6bccf17734c6ac315059451da698629ee37a29e2a676b5e678c483b59b744c0b2604e9a6628e114f1f66c9f2da873c60cbbb56af86add10b90f9275b569413b2271692a1f25dd0d153315af6a58d))
(br 185
(br 206
(br 203
(k 7 13 0x35e738f33743bd7707593e2bc504cf0c10b50c116a6599e778788514cf1d13adbd342458a08a09cb3743e2ec9815dc216b7b4250bd60e70dd2747898209f1042f9d69d82cd770c733e63cdd05dd9f27c2f47d8a998a779d61d16accc8d3ac667b521ce3bca08868e51b2ca8869f67c839cae9ba1ba5bc9d0cb3c41ba5087396634eb798e22e19e76a1a87845dd10b799945c182cc9c17a50b28221e22eb7b425dd93)
(br 193
(k 6 11 0x3acb795f07996e10f7643cca134a6381752145eaa6ec8ae917284d299ed78af875aee28a3ec6796e28c1da574cf0eb374f329c2cc33d0b1816942cc3ec6769c3eca31a52dcbf)
(br 208
(k 7 11 0xc78b1b565d59508baaec98ba993181326da85d4b1c0e2c6a08fb99560458d8969cc706558157c6bd6343421ed58c7ac62be63d751df1df5dc1ce77b1ec99e2070872bfa4e9f214e3bd8f0990fa0f929c7911744ce1b2621645c76b1211769cef9a36056f)
(k 8 14 0x32a3e445c7d85f17e29d930fb0c168c18ac0b2a1b2a0b5e1962bc142bb97e0af1772fce730469835ec0b4e0cb6bd0b0de865b263bc32daf39c72cc363c43c75865870bba15ae49cebba8a1de3a67398919b37457ceb0879a7021e4d94aee88588595e43dd36bd995dc3ae85885b3655c66487aeec998e18f0e764cb3087aee18e32d930658e764e1130439c768c997a759e299869d8f3463921c2434394ad7059503849d1d634e67b821d366cd3b0262422e6782eced17c3b4e685d85dc2213ae08f20dd32ce129c28cef63dbd18907cbaa3b49991719b68d816bc4ecc78f90bf3863ae63d1342c3b59b64d6f19f10b5bc69c758cdb26ef86587f085ade5b816e4e9a632d0f03c59b39c3e4c986e96e698859962de7995e32a1d645c76a1a0bd504769173c4cf6bc3eccf875ade0cf394ca9932042be5bcd31e64e83265e94a3263c9e2538b095319520439c5e9e21f23049d3bdab))))
(br 134
(k 8 13 0x60cd09fd68d750f91af60c64cd7b56685950284dd1721426285addf36617276b021f63b5896f43ec375170c79d6d196b5d43ac76867b062eacb9a1655c1189076b7a3ac7cb2a0dd1cb35eba8e89776f59907686e8d928dbd62421e3adbd0d93e59565c1d616a7cb2ad5858cb7b12655a173416332d95067aea1baccb061967dce3833ced1f61dacab5ed58de9892ea1756bc58da1655976a4216c183e56b63c18f42d6b1172d6e09a164c2e4274d9624364b5875b46c0856855c3d1d22940f4c56f43649d655b5)
(br 174
(k 6 13 0xd382ecb71e669d836842cc60cf88638e913a0b731c448e979c1d2638ab694a1374284c56643ac2d45e8c533d951a101d260bd643d77665cd066d7565c1da35e5584cccf98e3ac87b2e6ad776641a131ceb655a9)
(br 118
(k 7 10 0x2e434cad33c2dc39cc737415f2b4c70c72e431cdd3ec31c1a122c5b82e5bd64db50b92f65ddcd1cd5d4c13a41b47541b42ac5c982182e0b02de8d48a999eca8608ab17231ed3953060972de9a90738cbb7a678dd18f3adcd5d4c5)
(k 8 15 0x2de1cafe8fa0d9604ca98a392d481422cdbd6244cc5683c462b7a304cf1333ad750739e20910f11a5751a6758d5834d533124a8b1869963254c733d95734bd050b820fb2c2e58cc8f58b7142e0a821f61e63ec3cca17041f6d7b524caea302514cc9a92c2d28604d09b218972cd0b82282d78e90558c72944ecad3edb50fb04eb826a5990d1b5631e58da10284291d219739da731c2d663d33514a9b82ba8d78fb356063942ccb52d28c0906839c91182f4941665b57744ccc48394a16647b44e9897a4142cc870ca1625410508f20ab28a509ca087996738f32747d034b1213a3e23eb02da866da72a6624197306a2942ccb52de834acbaea0c726415e694b198e5082644d0ad6e4508f206395a7386395e0ad31ca124421edc8a1305990c70305bd2ea63b2e5bd89734dd)))))
(br 176
(k 8 12 0x1af2de2ee685a517565407398acc9a11833b2306d0b2aaf8e68659d930239d750a2b562c6c096f0cf0f937e6cb06cab5e868cc9811af332e687b5830dcaf660d991dd605b50afb1e302b785058f17ac18684cca8219957cdc854db9332d7bba35e0c139d99735ab5d41827494f1f61f653d752ee1813edab694dd1ab01a6568af10f32d4114164dab5dc35e57dab604346af80f37458168c605176bd6f1932ee1e6079966af98632a504c7043c6395eaf8a6f9817eb1a821ab3de529c307dac6c0b5e13a6ed5f6fc5041413a668c8f73c5b9bb57cbb60d9d)
(k 8 13 0x10d6d4326c4869485b6ac08365b50f737a67834cafa1a7cb1ab580c9b1e4b98133c6eb5e1ab0cf60daf0ae98a0cbb5ef695ad38af839ceb19735667b5e86b821530f91db36667b1a21a3c5ab63c0d79d6c68658f121ad5b1ed184358f65dcd1891e254c54ccb032ed38d5aa6c9b5e694346c6abe73b52ba87d8ba8ed1ab634f10d90cf65430cab86c96ed5832673b5ebaa1abd8cd8cdb2e2ea1bd6ad89067b7ac0b5e31a1ab5046859b65c31adc9ab386356cbb5ee68d7886b2a1b235eabb1a1e73a21ca3b50b6bd816d56f)))))))
(br 171
(br 176
(br 208
(k 8 14 0x9174419e694956540fb275dd0fb18f7b45dddd5143a47d82649107dbe24ebba709ba1ce8140738d342d937cc3bc698e758d171c93ec2941ce395f12742ee304305f345cbd74409d34c3fb923e24a88bb667084a8d5b66caafa3665cc2e6d59761963bce183050b39c1ce69b9e0e76fcb9ac68b8794bd0f107aea85dcbe91e17a32a5298e7294517b2e66440b5c91957b49d30c18a468a29ba2e60be9c27c8dd7b4375c9274fb6740c5a8a60af62e6ca82f4c11ab1d6304b90dd384caafa2fa0e70e7274d36bc316e885d9c2655735dd5d)
(k 8 13 0xcab261a653c6781727887498a8b8fb64cc2afa33a0c09a6d78d183a2d1b3a61b22bb8af8f305dcbb30269a2e0274bb68d9d30d8f1df30a1d60f92543e475a8a69a1a2eeae8e78d18c9bc20859f2c0be6698b99933959d6556f10d0744bb5dd9d0dd0bbabece870afa14518a6e83bc73aeeceb46618c2a9e3921ba6755f0e5085869724ce9a6be9f6054d916bd7d0d7b325f462c618ce885b1669b4abbaba079b5e614c9ade0e715f10d71cc5ba2758738fb19f1d733e62dd1322ce9f2b984ed5d0d7abaa28539730eaba2575af6757705d9a60eb2f4cf04a9d618634cf977c0bd23c8686bca504c96a7cbd235ec8baa3aa0992247c96a1022647c9cad88794ebb265dccfbc2ce8274d33961ce29d936cd7d655ab))
(br 190
(br 206
(k 8 14 0x1d63cd67514709810c0b261d13026157319b216c9ade3d2644e88c9a8a37e6c4e16ac3941ca0e2e894a604bd0dda8a6e83747d0709bf34c77932326f493ad0a2e0bb34c342bb99139c3cc694eb19139ca501823e5c92d42f5a50f9274d30658eb3947394ae8831ccf99139c39c759ba3da3224d81de4e9f237e5bcc12d4d36043bc1a51f4c73ace14cc64cf99851b36440b513abba660f9275a107cb866056f0cd9935bde134c6ecc887c8eb19310b684a71b1342bb86850b07ca165689d645f317716f342c8bc2728c584e8e4ae6386c5b421a66bc395a1645ab072a164ec68462dc918b6ecd358d9501cb6acd084c9ba4e986728758af9ba63830ceb0385a108f6ac9d3e4604dd34cfb)
(br 200
(k 8 13 0x53b661e66049534c0b522ccb19915e6385147d17228a634ad03d2ba2b44a85bc7d15aa29520ca8fa7c96a699d213a0d09e15148699e5785147d13a13a589a6788152a29a67f40a96f48b0a295269b761bd43445d4563c316302514fb34c8793a6e87c87d9ba10b2942a634daf39c3e465ce90eb59cc31a414f33c778eb3a430269b5e09d3741ba69b5e64dab0eb326cb870cd3326d0a8a32e10e0a133d0b79465e090679d6b3833dab067b7ad0b1619e266658999a134daf6cce5039c9134c61821a658488a9a8aae9d60b5b2e684e939c0e97446d1ba7990e29e06996a1cebbb5e62c1a675ace99b1e0b531619e748da1ca1a67495a0cf0cf5ace94350b079b1616b3cd67181374574e7274c1)
(br 194
(k 7 15 0x1bade86e86d13a2c6385a5684274d596306ebe209d34af8911664d092a09d34c274dd14c0952f5a516a12e4e9720e933c6e8694625ab7c4dc8a60dd694952941ab0a6dc96a27595056b4a2d418af893a708628639ba1c23ace68da275bd72413a32e073a2eb1b42d28165c91930e758da513a5282b5a50e7274b979478500839cdd17a18e4343ac61295b90758c22e5996f4c1)
(br 218
(k 7 10 0x628cb0e104ccfb77ce531c724d9859ccb6ac10e6957315312a6cd6734c186b99b3394eb1812220f129c8795e1110f114d8b0e1312b9b9215e34cd58868568af0d0ace6587a2221e25792a53b666786045486d6f43955307d8e777c394d294e638d08d98798b99f6efb024e9ba14f2b4695e5073821794a519313322ed7859daf79410d136e88d2deb1213a744528b968439c72858d4f2d634a39439c9d8144506e9e639c61604c1)
(k 8 15 0x62ceb0eb1f66e83ac74b7a6658d32e336386b7873ac621e2bc19b5bcb5b7a608c49cacb8a28a2be632a6f5c90b11f2859631ab1ab75c13488b3ee88374fb0728cf182859636f42a6758729f2ca86bdab31a32ef999f745b91d1624172de9951953a47d8cf9956bda15cc3a4878ef1ab39c0e731dbd199342a29ba1ca1d20b51f48f0e71baa29a67c8a296f10b57499848b72624266d7b4260afe31a6ac2167457365c1ca19edeb2ec48744deb56d885c86998a37431c2e4cf0858fa374d36cc2c6678c68deaba6992a30442c34d77515a162dcd)))))
(br 174
(br 200
(k 6 9 0xef1e639c316b997b0e95bda102e5890a9162caade2f62e6216698f35bda1043d535bcbdb5e67839d9b079adec4865d896bc31ca2b426e82c4609ef17635e336d0b2eb7854cbb19b65d730f55eceb)
(k 8 13 0x19762cbfb5ec4857c3059b0f35ec1d633cd30878699ea5c86bcd3515d9176bbb160328f562dbd0c10c59827a90f2e57368431cd09ab0f519ec68312f89821773ac609452dc16f34cc14ec3750f62c0698b96ad773041ce639babfb3218b5bc65c18aca9ceb9842cb9b4217f2ced7b12608b382e42f4f518ac6854c810f518a63b2ab999e3325fc2fe59cf517f6bd893743ac639a10a116ed59951ab28a18accb1a0ef28c43c33cef34c2dceb10b16f31a69ad60b76ac3927ab1a0c12e46bd45685d910f3464ccaf843dc95ccbb62c069a8ad5b3262d7f5ddc119b07a9a669457cbb5dcbd86e8cb9d631abb8392639ab0e1635776645bc63b42b980f35bd8b66c62d8959c25c356bb9822ee624dd5fd9d))
(k 6 8 0x1ca75bda6441f6da8509971a16d5ed3741d6b78b9b2e86866cbb9af5bc655970a335ed0b3a3366bc5ccd7ace6441733e4d915e1f231e6785bceb0c31327cb76644d373d8d))))
(br 169
(br 194
(br 186
(k 7 12 0x314366dc861cb0b72ce97a0c7264309ba1ce1ce868724e0b1a734bd1ad15a1ce6450d17b069720738d2804c487387894adc97a18e294dd02f4c139c6e8c2035650b72624e72f4434c49ba2e5cd6f41b93158d05e9a635660cdd2642662cceb1d230e0cb6cd8d39c33a7393a31a0c7634912f4b50c6ae6675796a42b45e85087f8e7184dd0e710f34e28c3cc7f9326eba62e661d6f19b322322a78b9b460e71bad9b0ed58b9839e69b4e63d9b5e581)
(br 176
(k 7 12 0x1c2c18c08e16ac6546557d1951c2c18aa0d960c3cc738e1187365790be9ce1c2cf823ce743c12ac39af365ab27463c3859d3020d398a0f334cbd0cb2945cbca1636cc58d9d0cb2eec3b2a3b669ce102559d61cc8b02d5858cd960cb5)
(br 190
(k 8 12 0x18914a356d48618c5932708132ca858dab6a4bd0e13526e8aa06c4d79ce3498a3841933ac5ace73150d04a8c133c0f130d6f2666985ad3339cbd069b0e2d653ca916b322624c10625cd304658e11b432c708444658f2305330c3b62c58aa6eb7a0e11af7ccc99a6065b2a3856f6ac32c654d31c2c3870a010f10f179c99bc22ee1de3c5ab6c5632d4266788408f9314146358264bd23c25cc516b0f9314e7062b327985bc6659d356999e269832ca50616f42e6f48996a4dd05ccc71ee6298b3849d)
(k 8 12 0x1ad1ba1bada99719764ccc87786c8ad0a52f5b91a91d220161dc163d8d05598f70cd7823cf76ec674f30659ee3cc6cc254f36ac37a7bb2ec386adad1ad33af08d58ad33a5a85e833cbd1c7356539e60eb6bccb6f59359c63413ad69cd33231a4abea37a1a688834d0b1de39a3d6e99673dd8f2ac1e2de8364c893a375ad18f635875bc37a665830779a71e6cfb5637ab78de870c023321ce6e4d9284384f90cfb3a1af31eeb99f73da9635730ce95a1025e8698c09823a43022e4c539d0d073cb7b1e30ed58c3b9239e66d816b46247089902ce7a9826983dc798a61ea509b29983858103d59934e113159d2740e13dd8f0f766c3b6c3ade3563b6cd8d4b0eb3861cb79af664d58284d4bae0c78ef775a972463d6773d7363579))))
(br 201
(br 176
(k 8 16 0x17d0ecb2a4343dc859bf052b7ed78c79bf61d9d0d89af4ec3a242db532ac78608e18dfbaa52b3abeaf221e0c78873ac24cb53bc3bc4d8a743c14e758c127c17ac082f4eb2b421ec09821f8779e61872242fa5a9f20952d45c9d60eb16ac08b93048f34c69c1baa094f08f1a63ccb539c5f4d885396a5e8d79b2678be9af14e1ba2f4675775046bc376c7833cbd6bd7d5e42f46c90f61cb30e50a79ce29e29e7b8a734c5e4beb5e758778738fe1fe5383c4851726796a30e6c996d587b8e51d64ec33a6386099e2fa674dd2f46b414c6bc5f8a76fd9d36583)
(br 186
(k 8 14 0x2dec4863ceb1e60a110e999ab39db9039dab21adcbb218f3ac33c32c63a661a632dab39dc11b910d76439a65821dab2de69b82d186e86e58d3060d319673b56d79876a435e658dcb3a1116b4ceade33a35e1a6c3b8233661da96ac18f53c99b5e66d8d59c63410f2ccdd11109f05abb2478c3b025e9a61af21e5e99ed5b160a78478f36bce70dd444c706cce76bccb0ad33a4440ef39daf32dc919d222b7853c8887794f39cd30a79ce678738738ce94a03dc919b052ba25697d6bccb6ac2b4dc99d14f1de69835e56a9e2c4cf22219d3b4cb635911951ab6a4332c78c38c56040cf39dab0ec9d633d8f734ed0eb0c10e7322146cd9d66587586cceb7646058b34c63c1b4e7181644cf43414ad79110cf1a60cb19e758679a6d78d98a566d8f0568f732c39c7b90f33c764d36ad8d0d4b5e3026083d94a1bb7458f1af60c0f63b2e6b5eca83ad0f31e19e14a39d0b6bdb367579)
(k 8 15 0x304698356d6a9ec8879b0e31ab5b0216a7641eab3860bfa3566c4b5b9a054a8a214d31ca2ce758c78e721d1d1774f530260b6a336ca9da19e3a4758e739a0d9514b58889db59c364c3ac6da9954341ce3ccd91b3181255089d904a8517d4ecb9e69876ccf32266dab0738eb66cc89eec68264998c566cc39af0f731e14acd84cb22f787459b32ae19970d5b1a1e65e8c1862b363d84e8551ab76c3025a89d2f466d8d2543fc7587b9331543b2d5bb61336bcbd6cd670858d908598e365d56ccc1839c3dccf1feeaa821b2c3ac6ceaf20c173431511069a221d16bc3a54f052b3a99996c88132368c5384304d31421821d66743ac77b1e5198d0e542ccb1e50ce94ae883a27294aca97a1c288af23160d30e731c674b5754385b15e563065b721e632e73a2218b645815ad7d)))
(br 187
(br 176
(k 8 13 0x19558c2647099519d5cd8113b13a6bc1c2b9aba0294cb3949928213a294e16759903050f07b92a6cb3ac383ac2f5410cf1deb99af17932a0d32ce5ea8219ed791ee78d79cd0cf1a64a834c5694e6bdc91820e717ae68604c118435e6c92a4785d87b9661de618f6dd861c8f1733bda7059cbd1672b4e51af1af1af0cda92ce2babe9d61ce1de5d8a71af32a674cf2d4604c39b265b5615d33c2fcc89af1ee9d8304cf0f70f728cdd2f46b46041c25a89d254346b99af2823db3a2e62ac43c7cb3a61d9536583)
(br 188
(br 96
(k 7 12 0x2756f2c68344447287393ae88274690e74446660d5f43322fac4ba2ae88689d0ccbaa1d4b3ba210d7e40afb3a2fbaa59dd16b40eb32c73ba2be94a0d9274266428ed0d31b24eb5a1d619d75439d336bcb9987574f51c51da274888dd8b3ae661c1ce3ad5f266c8ba21324ccdb9870e757dad604167106ce8c3b220e731c678d9145d10659ca1da698d92640ad735992c545)
(br 82
(k 7 12 0x1b20cf3950b04e9b206cbea3d9ca7f8322c08d7ac6d999939c61cf705cd456accc9d6ce8d599930e30e7bb1a19939466472859ccb3fc73abe2c618eccb5e1b2c3b5a1ce3dc3dceb0eabca0d59963d9ad6745ac3acb990b32cad3957d)
(br 103
(k 8 13 0x791a6394a70395733b4146b994ee882f4851ca588314ceb1aa082d4471da1e1214950c719533a6cac61b27b834daf2e61da0b520434cc7105b70791413648307391e32d5f844510e10b50852f4629960812f4a307090a3946187296a56869d7335e31aa0842bf20e8b1ab9b162822a4c51d12820ad674e157c350bd05058d2b4790bd364146699632d4517d41725a83d599356538196b9b570c8cc9450d92e47a86c828cd32c65a8a2e885c9621421a6538509861ea32ced38458ccca82ec831a659d60429627581eac69d618d1d228d73302638f2cc8c08d958c15ad68384ad5f4e51413dc6d)
(k 8 12 0x1ca0c323ce731c0e731c8f0ef28cd3023ce757c39daf1b11461ced3b0e6c817e76a160bb57ce70bd16331c5bc5d9a677839cbd10e7b99605d91e28d0f0478bd34c748e542c14658c196d795f274e11ca7f8728e11b27b858cab1ab5141eec68d7ac6392515ab73465cd59a779c18ee6823c6f1864188798a0cb2ed5f6cc10f34c43cc513323c29b4e1862be999965ad9939cb30604675990b3b56c6abe1ee17a5cce51edcf0f718b3c66994617d5142be6bd6763431aaf8af89f0c33bd730b10f20ed2c48519d9915f0e76bc2bafa8aa2be32ab79812f430d733940a782c8734c03e97a40afa7b9960c50ed31d991ee0e731ce509f17e21e4ec8f16f28cd369ceb))))
(k 8 14 0x35e6acc6aea0cb4ccb5afa0d598d70468d9d60432e39e14265b1a306cab820b91827a8e29ba21e182e78c6996628d789db2e6adcd1eb18d4ec87b3acc833e5d8eb664699870d7996d58394cf0e53bd976a55d0b58d7b9acc865877ad6cb9ab5f57306b4f513b2e6ca84edaf62419e3a44ec8f73c5cd6b6641ab1b5c11ab6c4c4835a7ab7e39e9db32e6830e699974ec73ccbae60d791ee78d7b76d5b521de1b27f869b9a067976778cbb4e28d73021ee79767f8eb57cc3b3aae843cc398f1956acbd0e5183375115d41ab734ceb621873c6518aeb762e6b5b52beb160dd1ad3041ca548d6982348d698d2c46b4c6932c0831e67d6b19d1bad39ce31e6bccb0cf0dd6046746bcd1baa33a5099619d375115bc3b43b4266d38cb674e7222c6aea26632add8182588a55bc6199504f9d63dc6bce74cccb0deb1a21a59d810e74456b5f591)))
(br 215
(br 103
(k 8 14 0x1d686856b1a356c59915d46442f4d35f460d610c1ac21ba674b798319117ac6aeaa08182b798f16339d7d0d597a1915bc3adab32c1ab63d8d39d7553c1890b3996c7b5618963d8d306ba9da0304b097a32dab5f4312e08af99933a1827ab22b7858cd91633d58318d18343c1e6599615f432c5c98d075b3222c72b2ed4ae6ae8655630eb1a63646085188b076946b185c9d63642de519a631260bc67a86fdc317560c352ae8385cd36e3b56365c31418a7a8b187eff8e88698c13d46cbc6051ac6df87591665adece81e632ceb2c2cc8758d30518d353de70509463cddb5d58f19d31a32ab78196f99160f613679824c8b32ceb0f334c3523c91314a51aea2fa5045747cd7d22c32aea854b5243ced665730b3059b9e3d822d0b1661b2698c483ac8b655cf23c5d42d4768f20c6458c482b4ed204e50a296a608d932c2d439ca917a28a3125c9821725145a9a6364f36ad79)
(br 110
(k 6 8 0x31ceb0e73cc29e698ff0c59fe5f82eac59613fcc728c3642e6759ce07fababeb2e063d9139d750e75f5330bf0264c1644ff5bccb)
(br 96
(k 8 13 0xbc91e0b95f42d5792ac172bc96617a23c1e6b99d229e57c5f465d7923ce731c07393ad6850b3a1eaaeaf26c80b939d794ccb786ace76ec1563c8c702e5794cce73cc1333bc6303b50f31c778f25183bc10ebc9ce9985e56342c62c39dbb6ac3bc2f4875bc8f34c3ccdf95f0eb21c10e4582f48b2c6bc9fe1461463389d93615d1ea2e4eb0b15148b14526439c65cb7873b56a296a3f861ccb82c68685c916748df9dabc9fe18e2f2a284e8ab3b4514b539c931751322fa2945d5452d50b03cd91574624b3815ac798739c52b22ba85e9892ce15d10d2d5d137ac8afa15f5bc5f85097d1c117a458a296a738798e73bd794cccb)
(k 7 12 0x479ce6296600da45af2cc83d88f394e1179364bf0738ba96f69c8f0bc92610eb7946356799a60f524c5cc7a8b990ed387385d4e769c8f17516f34cf331c0b3b56c68d59a332eae868c6fced57d995e42cec6999072b2eaeafa32e6ad730d19d324c14f79c936342ce7f8ef0439ce3bc7f6ac1de1ded5b1e99aea2f23cc116655793fc22c5a8ceb2a5cc7990eb79960b339c3846c97e023ce72757502d4f339d7d34cf9))))
(br 124
(k 8 13 0xb58c698759c33c77ae6c080b996aceb02d58364cf60d6110d0dd2843bc5accf5cc0dd14c4348f1e6d58c8b1a73aea2d60cf3742d6679ca50865d6b5cc23c65d6b14f19733cf339d7d16718d5cc375610c89ce0d327418f23ce74346eb5614f2826eb0619139d8d5d41c251833d6b5cc19e60870870b1e7b942173634cb9cebebb218358434c23ce75d41ee39d753745cc1a6b98c89cebab1a18b28cb58b5ae607d394798ef0c519e63cf7284173314749e632eb59cebebce07398a0c534c9d1baba82d6c59460b598a51ae61ba19ec78c11ca508b58c10c53cce75f5bd)
(br 222
(k 8 12 0xc8862c61b2ab989991318a3cd675f4196c88c5afa2de1decbae6ae81ec478c33943cc3cc3cc5b63c69c871a7366599a616739e17d5ccb3b1a17d644b3b56c782fa6e57368c5cdab19d322cdade65aea01426583cd8967d915bcb58c19a918366426ccf96b6457357467c444b79632e65185bcb99676e44d99617362c1826a5b90eb67d673cc43ccb8629915bd6b5f431eb3879b161562941fe4eb9631d9101f4a1645dd0c39895cce08dcb3a0f328468c44d9b32d915bc0793ac2ce618b3304699e62fa17d1dc89a8a4cccb6ac07f9463ccbd0ab4458b2e6c1aea6e818232cb5b2230667418ae0b2a32ec8ae6ae859ccea8233e19d2f5a70654793cc654cb6ac574cab0607f2f433a3158f3b58d5cc24c356508cb5bcc6b22ba8b58314a35cc29ed49910b3b86c78304f35cca116b0cb98a6448f0c53cce7197173734255a92f432e5ccc516b2e6868a796b59ccb5f4cf)
(br 117
(br 236
(k 8 14 0x1a72760cb29ca79160ed62c6746109d91e2767992a698634c518d18f34d9560467433ac695a195634ed6657918d1826657d05c8f565c34e218c50c53d55f0bcb4660c2f273b2e62d7d57418162d790c892a30260b06b080c56ad8d5e431aafb0206ad9b744beb1a32265cc7b02658cf80c56ad9b744beb1a2bec09e6b38ae80b398ebcb3ac0b9e0a719ec69a61b7316c09ca19e2fac782fced69c654ae97d33e63d8d0679e62bad3b062ba1b363c18a9d97d3bd7965d9904f8cf5e40a722cb3abe6582ce39c6a4b394e3cabe19722cb399e798678bca1ed3b56b981a35e4c79ce0855cc2665686798d0c179c710cf5e4bd1edcf19f19963cfb9460dd39c63c599792f4f30d59a31ab66d5f1790a7b1ad58bcb36b38b39cf08b1b359d791956342b46cd676ad8f32d75)
(k 8 13 0x59cbb1752fc6044457523c0a67f832e4b8a6679960a518e2a4cf04b99e31c6d37e7985cc35ad5ac2c0859ccb0cb39460afa0c5a1e59dc12c20ca996d59830ed635a95d433c16abe9962ce62ce50c4afa2e658436aa79335f5813047b85cc618b3996d58c5b1a5bd75744710b799718d15f19eb9bee65839d9f0b9aeab79e618b5d433cd1ae6d3859cb78d98b7ae6fb9960e767c32d6f3cc5cc5d5411752de5a93369dd10b996717365c32ad59975bc6245bd737dccb06096a294f316f19528232eaeae6d3bfa4386ad5f1735bc584196c8a665045d4b0873ae6ae8cf99789c6d0b7aea1675d5410b7b4e32cb0873ae6ae8659674ccbb0cf9e62de1975757369c870a31e6c596616f6041a630573574f5))
(k 7 10 0x67ae65d4e71ee07739e2662bee79667f85d8b33dc7b16f0e765d6b0998c118e738679910ab18aa79ee0c30c7644772c27f9960c8ade33d0f0264c15bcba8bab16584ff0cb0be8b64ed8b03d46d0bf1964cade5d5913dca306585bc7d132599ee0bd19604b932c39667f98234cf3))))))))
(br 167
(br 110
(k 8 14 0x18e2758b2d637a2756f0d49dd7d47743cc6f1af3bad499163c6d56f2d6a283d863d832dc2224e8604c11a6559e63360eb30c79b2e05593e79a66658558305b939c30472a221a30c16f58160d6b0e70c31ced0863cf760d630758d36941a6d28e531c1e663c34d814ccc193aaf8515172d60758fade8e14442bc5aca30c569c6bd916056f5f43b42dedc9897340d3bc2c4827541295bd302c2868455a2e28a62d8f09998eaf888ad608745cb5adec881eec1ac61a5222c1ad63061d6868605a130663abed4aea05159b5ec1456bce75f5a107ab2e1ce63b121453aa739ab6a40fa88865d7d39c5bc5098b19f19eb39eac8aba15f364314be8c997b33ce706999e18b3cca70630d32ac799eec786056b5bc7d46bc4e9462deb1860b1e3025e8a29853026cb06061a1a2758f1a30eb27c69abe19e1862dc679b22f5836ad61)
(br 103
(br 175
(k 6 10 0x5e8cb0c0bc6126c59a6086b5608f6ac95186dd8b760c0ed65436614da711ec796b34c684c339c35e6846bdf318e3c4c1059cc71e2c69a6342734684c55d4f3)
(br 190
(k 7 11 0x5e9e2304434bc97b079b5eae864cc158c0c53059703a597305c75ace70e11d611e58ce888685a95a5c98215a0e723c39cab1f4e54441932bd8302f4b11cec9af219639cc1ac60d36ec58cb719633e79acec787581522847d15a72a212aca285ad8d0d79962bcc8adeef8584c517a03788a1ce30b6a2cec895a17a63d0d30581)
(k 8 13 0x17930a2fc2cede92a0d31833adad2b464cba8f737a3261ee6cadec681cec98b1b42bc8658b59ceba9da0d35e435669a161ee34c5e4bd1da798559451bb2166157560c3765e479b1217964d8f14514521abcb06b380f12f50b1a739d751a7086b2a858434f760d7958c34c3027291a30463c255952f462cb7816a589a62c6d08c983e8b534dab63c3647b86ac953ad83435610c59a76243d4468b1312c1abad78c08bab2618b254559790c0a1abab0a18517a1ce768768d39ce86af20b93043c57b5d5630b5a8a28a3065ad0d5e431e86aeab3830ac7b563562f6d097a1a7326302cab5614a655a1435610d3b120e1b42312d79ea70583575a50a2ace2f2b78578cb1ceb08b583dd6b2b58d0609e63026f56b079996b79da34e62c1eab7b2a0c13d58357591)))
(br 96
(k 8 14 0x2ba0c08af23c2d6c095636885852956568604529564eafa15d15d302bc84e8ed2ba1ea5f43d55d1d530276af2498af8d3ac6998b196b65ce731c5e47785b87391e75857c77b0215a1ac2b48f093156509ce639ca04cb5eb08738f50e76bc3d2c0b0abc82c263cc3061b02af9d6868695612f41cec48c49d61ce1ce6f4b909551427cf56855d36416139c8f15a16f6f4bd062aea16b5bd793b461cd78b53365846854557442c61457ca104fa16628c28212162f57939c2be4787398a758528bd3a57d32c2f4ae85eafa15a18f5e44683293a2b4cb15d15d5e4d951421ab095d08f3ca5e85f4c539c910ae9b218a2341ac478c527418ebc8c4afa569ce5c8da88b9a13262f457ceb0eb3650d07b8eb36410a515b5085434ed0e70e7614c995a1790952d44db5e64c26da10316e1ac2c78bcad6c293ad68998629dade8628eb19639c5eafac082f42b41cec293ad6af215f19d5d3d4d3)
(br 117
(k 7 11 0xd91da25412a888d904ab763863ec6acd35858f30c32c2f45b8cb3dcba8b38624f517d6056f16f69c1793d4c0adecd827d8b0c22fa4a96163cd33cc2f2d397b1ab0be8a6e494563cae9ce1961ce30c659161332dc60c9317d30ce50e798b356356d7b1a31ebe83b46118d0b7434b097d2558134c186d5832c638da35660da513310d6ac5372468c7f0f11ab69ced5d55f)
(k 8 12 0x2f50b18e0f75bc21ab196f5e46b56136418128c6382e4c79815e4b09b28b83d4a31613650b34c5f41b2858f718706cb26d9b56b09ce1612d67086c9f61c21612dcd93dc0f75e58d1d27985d4931ee17d24c7baf22fa18ed98625b92aca2b2e1b2b1821a498f7684d5ac27381e67898a1b9186cb98e18eb1862ac211a748b78c0af2282b08b797a16f5e58d3641964e8b78ad63439d7d3858529415ac08302578569ce7298616b2c2738f73142dec08618bf5842dc13a5f8c31321ee5bac28682ded7a8ac69b21855d45acbaa8a0e72de5a8298c0b166cac216b085b565bd613645b8684e73a50d0b52ea28a468a2873aea4eb1a26642cc883cc8f29c1e64a83947d08f07d18a7993a57b020c691e628e939d7d34cf9)))))
(br 162
(br 179
(br 190
(k 8 13 0x1772e60d33e4568306e59863e4dd6e40d33e4b51d90bb9ca4495a2de6ac6addb375b10e11ca0b71e65793b37406996e3cce895e36261ccb374891e2d080f30e5274af34cf913b15d32ceb03a4951b40b93ccaf14235a658fa678685d10bf66c186b58b59d23cc57431edfa6660c1bf34d8109d2edab2dcaf0e90c71ee5b94234230c2c5d119766ccb375a907d87b87d9d21ee1fe7d9baf196e0d363c9dafe06eb7a6849f06e95e619e61e61ab30db11772fe3751707d0e919e6eaba65b22078ccf2c5af0af0cb30c3ad330609962bcd32e6bb84ee0f68579)
(br 186
(k 7 13 0xad34cb583e43e48533c3cd9b0cb99e14133c8563d7305699e0f70b733d8f374a10e50ad33c05bb3a7293a0bbb3a7295a6987981eea0b3abb8b9b365ac6bcdc9a11a1584c8868587282ceb1e6e95e0893740dd33ac997333c504d08c394164c9f1a118d5e42823b5bd644b1065d916f46ada130d8f0635793ac644bc9820a0b42ce863d4133ac88cbb526eb360f321ec9ad61ba0a93759d0d30ed19d2f655a66d799b1b3302675915dccb)
(br 188
(k 7 10 0xdf9410b9b6ecd86fcb128219e504634b163c3cc6ec799321e6db8da8edb3a60b36d7818d744b1282c78729b718d2945ccd290d33a60b36c983d4c10659da3650d0950ea9a527cf5574ceb4215a33c728ed0e11da878674e50b319b30dab3fc31a342ce9961ea684cf0c9867ae6ce9ca302342d28ed2ba132132b9b3a60830c95366699d633a1a536465a6660c1ea608cd9a5364d33dd77)
(br 192
(k 8 12 0x699f63b46d5a51b31f53cd8702ac1e34a7746d4ee9da1ea1bdad7d41f65b8f35cc1b2d586c9eec6b060375a5434d686c8f71a52fe69b1a7c8d6b26b58d09b90e5b0e1623e5af7146a44f8d09860d3264f96941a16d587161352d2bba3520c368458b6a1876d5dd3b45ac1b27b8de868304ed1ea3265686f0c993a32656b82d682b4d306c9f2685a50d907cb56698f76bd8d63c0d32d5ab19d6cc6758306acd345c1ee6587b95699b5e33a6b4c6b225cd77)
(k 8 14 0x9d34d773d40d962c6ad873741a6bb9ead0866c13b714dd61da16a4374d698d0f49d109a362749ba31675b3618b6acc68b9b2e1ba744d6b62bb86e8608dd61c18732ce51831836bc3da7558366cc39b2061bce3d4b718732cdd224336bb81827995ec3b8219b3658d6859d19d0dd4ec1ea176fa9a13741827a99ec18ce8ce9820f344ccb9bacdb220c3b4a2e62bad2aeed580bb374af1873f26a4d92241d6869e20eb2dc79ae619e374b993b13a63d9160c176304dd1772fe698134695b9374644d306e9123c59d10d0f3187774ce9bac795e1412ba434186798b737461c2e5418a46f18714133a4e8c3a1a0bb674dd0d29ba3066bcc3b3aae91221a789b22ba31e2ba2abea0c113ace95d1dd3748910d3c4cb68561)))))
(br 176
(k 8 16 0x35668c1bad0869b56c987b9ab0bc9eed1875b06d786e983644332d09910dd1172ba6c8665a132daf5ec0e736469a1a3743421f634dab4346acdd694375915fc31e33a34e68dc535ebbaf21993ad835cc42c574cf0ca8ca93a1e2868224316ca9f25a8c11932ee56b3a32aae9a602eda134d17191574dd4ec0bbb3a639ca1ee708c98858ef224384b30f321a079b3a5a93a7c9a60c99af674ad21a574cf079bce1eebb9a107b96e64c79b1e6e95e02998b6749d19d32a0dfb3ac3862dad6bda157465445c3acb56bc3dd8743430e2f8c70ceb0ec0831d8b21a22662c5d966d09ba6c8bc8bf9934ec10b675930d7885b3a4359329414ace90d685950869ba1876743046c8619ba86b4221a18727c85b3ac9b1e35634c33af5861a1e2dda301ca8bb3ac88ceb0ec9aee65ade21a074b4abcaee1a52b460cb7a1ac98665833756b)
(br 181
(k 6 8 0x734bb42d975cc0739bf72d976a432e60c0e939d9772d73664dd043c7159731ab9b3231a4ec43c43d9732a0b5734804f56357370577)
(k 8 13 0x1ba394af1b27f8658cd9b27bb3a35634a66d9d62c39c5086c4d785cb4a7abaa19f34660daf0c166d9d06991e1a6ea8a116e694be832ce76bdab5e40b766cc19ba3ac17e858eb065b5e67ce75dd730d59d334c32c3acf1986d186bceb60c3bc69b160d79b23ac32cc1684c58798eb1af32d915ec60c32e32e609ce0cb32e609debb8699af0cb3bceb065a1e60cdd5cd3b0d8b1a1773d434c79a76d083d5770799ba09a374d913b16e3ccdd85dd41336f19ead08feb2ae08bb9b10d905b9ba1ea4ecc109af68759021a63cd876859d0cb0b11724089d8cb3a465cc197d374316ca87ab06678d59c736273c166658609ea758728631832ec3563a57d65cdd72c336658658dd4ec504f56bc4ec374f50f56bc19e72c73cc73d58b033caf3946eb3ad0b2227632e33a60b361ef176698c5a6633ad1aee0d93cc196365cd6ac0a927c85b5632266dd53d41d633ce1075b366c8c1675a15e56f))))
(br 160
(br 176
(br 206
(k 8 13 0x18306c9f20dd39c3bcbd195365a169cc7851860c60cbd33cf10dd3be574c718337e694d96bc2d4274ea98e09d294d90bd18a1ee6c8ea94a7943146c4bd07fbe66cb2a07797a31442baad4b4235e3bdab0f760d7707bb260c374411e67a2610f5ec3fd8b2edab1932eac783ccbd0df9e66c8c39d50dd5d4a53ca05ecbd155ed0bd755a96841a114a5e9b20bd33c6eb5210f7d46c9733858359c6643adaf05b88113ab99cb0d1996176b3830cbb1fe53aee17a5cc33cf11b2d7b561753ac79b0609d294f29a90d48879177b49d61c2f4274a50bd655756855f)
(k 8 12 0xbb95f6ac744afb42d29850d5bb2156d095f0d0bbeb7b2a1a62be5ace710b0758fa28ce132c30a6c86982de59b26614cb05bd953e45bd853658f0739a630a658254f916f64c384b7b0a6cb564eb5a16f6847380f35bcb31d63521963cd6733da15cc364364b932a6a41b24a9af33c1a17256f3ac364e48ccb66199724c3ade59d776ad5d187091051922dcaea6146442f4274d90d6b1e51b42091684196d59910d9685ad295d10739222741ce4eb0a7082742a8738bd245a16a4dd))
(br 174
(br 117
(k 6 9 0x6acb92f61ab32c7aade069aeeaf87a87990f1a476adec585d8d3a6634e0b7664738bb57cb90bb5bd731b317b6ac1831831eced2dc5d4699e6c58c486583d4ed3cd915bd67)
(br 110
(k 7 10 0x3940a358c911ea6c86c8c497f2e61eec8ade05bb3a6c82dc79a660b7674d934d8b2741b265d67167197624d08e51a6c58ce9736645cc3cc3dcf52e6e087ab22b79560bfa662d66799944c33e4e8548264b32743a43765cff0d90b75ccfb0c8b42045b4e748548ff32d9739cc7)
(k 8 13 0x394b187a86c90f7056f16f6441a60e769cb918eaf83a50b1e6b7ae60d31e6c58ff59c0cb3d43d4b398b674d916f05ea1e3b4748ef62cd30c69a61a66383a4c707ab3a6c9fe1ce34c72b3259c0b76acd362c970674e11cacc8d59fe1cab3819f31d9939d730b7a1e0f531cff62cb35dc172365ab05cb9a888b5834ced156b783646845e9724a8b7956e68d5b527a8d095f674316d082e4f5624d4843c7998e076b42549feceace08596e66442ce6ade558634d32e4664664f5175332628c6b9a163754b3b3a16362c654d399965cc6b5263ae6043d8362d670b91eab78c58ff0e1af633a3d58b59c2a410a7a972b7b420f55bdaf644cf)))
(k 8 12 0x1da15a3b4ff1a619d2b42e4ed6642cc5bccb0659da7286fcad0c719676b32093306758e70768f2152cc8d918e7999ed781ca5c9da2de5e83d5ab17a674b30ce97a1727699ed083d4d59da09d36660d991a73fd9d06acff065b3275976056972cc8ff39d8d5dc5e4b986e9fe1bab7832ced31a7b43b56f19169c35ebc85bced6460d2e42b4674bd0c73743142f27595a15ad68b99913741ba638f1674a50bd2e5d1034d9d2742e6d38ff2de568d08ce9e25bcbd6557507699e3742cc6eafe17b33c6f4dd62c5dc3c5ab031cdd1ac3c5f12943c4c5b2a17731dbd67418e76831d991fece8664364ff0c764d9d2942e41ead5b5a09d31c7fb3a598254bd03d4d93fc3d43d4bd31d9d0bb9de17731ce73b4cf5e563)))
(br 110
(k 8 13 0x30458b4233e6cc4a99d356d4834c990991b434c913842ce7b80c16b4f359c2cd7b29c1666087997ad581665e841996b3b2e0cb97a0b32447a982799635bc17e5187a96ec19fe177029bda176cf93ec58cf8e19fe336c5b120f35cc7f8bb85d99b62428c14669a1e5eda162d9d0cbb1232ebe834c5fb5a2ecd599762da905bc7a8a312260b3e5ec2de658d343d910f319d356d48699c2b093a2c629c5d8cf8fb05b89a7fb063162bc32cff65c0e128cf705bb062ccff5bcab)
(br 117
(k 7 12 0xbb9670c19736741a67a85cda13857905a996c88629af33a3a670d790b51c332d9123d6f1832ce2f26c8b78608b359ccb3fc5bc1ab6cd7d6a43941a75dd9731a31a60dc11976a5995cc6643b25b825d6f32ce50d98d23422be4992a69862817c314937448d305790b98df8ef5bcd3644b90664bb2f2b98395a15ec6646545cd996846bdab5dc644bb8b9b2ab78654b99b20bf6bce160d61)
(k 8 12 0x1733141fed88618cb5ece50f317339c15e35a4e9e6c582742e4af3cd6f1af584d91670e757c3a48590f5bcd301de33ade754d30631ce6c8ea8254f317939cd92e432c5bc519a60b99792749f364f50d901dee1ade698d92443bc314690d90c58348d19739cb90d33121ec5ece73d5af3041ce6c8674b7ac26581de5c87a87ab426ada9043cbd16a5db3ac58878d92de1b2d5ac26981de5ec5bcb51eeb19960691ea7b8e73641ce6c8a30b09b2b19a64b819628d6f1d243c859a61975cce72cc1ce488664ab3d40b55e4b09ce3bcb930577)))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x10040028000500100000000000000000000000000000, 0x40011554001a00400000000000000000000000000000) :=
  (br 181
(br 210
(k 8 15 0x6349d0dd9a30d2214f0af22ae6058d0c0ab664d9d2b4182ce981374182798e71330af834396c0b9a698604d363434c60a7a0c918269a3a15e12216e4e9a66e9f20772d439c5987398e42863c856f45cd1d0c15e4336458fc9f56fc9d86993b5cc2455b1cb3ea63d6739a0dd8351d6040c76f4ce9e12740c72b4610638c218e3e93ab48ce92213d33a578cea3619d2746ec1a6c9020af34c9e91d0af1a66e9f2e085e4f10b539a5e4c10ad63436a734c147571073d7307d5c4850852e2e685085dcc78a2204857040c2998990e7065a66bb89a1975dc34cf97345a460831d830c70e7122214d35dc81069a662ee4289106139a2bcc1254ad6746d463da91a9382de8f484e8952641ce2c881134302f48992b59d0775734cc5cdb51a730250c69d7360c1f2739372e6cbb9a6e839ab98c7b3a99834d731b26042b59d6d41a7735731a72e659cc0b3ac187787f86f4b33ce5dce763d9747599)
(br 180
(k 8 12 0x5c4e1039c85665c10c7b520fa6d456ccbaeae0816e295c11f4cab7a6e8b99810e28fad4a3a10b68c5eda91f231e1ce5a9c519b10b1ce3c59f1cf65db55c53d1970274d96dc788a196ad486a4e737210b70465da90f15c5730d32fe64c5ccbfb46c0b6a197197704daae6ba865d733b26a5954342442fe6383747d34c9d01965b8fa4e8a536427ac08cbae61b2618738658e77e45d4fc8e617539d772d50d10f0910f883eb82de90d1c24e87090d2d4d30b5304f90c7a6621e21e8584e8c132476ce99b9352182dbb1ecb8baab601a661b96b991365d7f6659d)
(br 205
(br 224
(k 7 10 0x21a1b56f436ade9b2b8821e63dbd5cc40ab99336d46f55b6642f2e993f0172dbab60e2bca1a0c721456cd3475c56040ccb2686ab63c215b5cd9915b2166ecd96f59501e35dcd9182deade077db563d7304cdbd74c1b2deb6abbb2637e1a6c99c36059d)
(k 8 16 0x2e63c59518d0dd3940d339c914359d7641bace852834ce72445e4e69b286b7210d5d44349eb2a2ea21ac9b3ad48d4b3217f1b2ca8734d96344f432e738c69b286b7232a59c6359755c31a665cd63de10ca8455a96f4f11bd39a6c89e982b884357927a2e621abc8b7afee6818627e5abb28681bad18d3764e567581154604715790c098d454cc8f91790cf65d0d7340c12b486b720c62747c8738899e286bb20ad21adc85e59331aecc021f20856ddc504fd5b435d96059d0ad99d37a37a1932bcaba01302ce9ca568608f947433aec97905282d478b1aecb3a654bcc020c32b45289f8d32d581434397e422a4e83658d3026e8878489a613d13ace9827c836446ca114a6181324e9b25b81a6ad8be65c4fcc72d50d0cabb27344549f9b236a17b6d53d305711c432c8a8b896a2e613265865a1e1867398e1b932a674910bfb2a2e6e6b3238a10d5e58d1792e62debfb9a6758134ce1))
(br 185
(br 204
(k 8 14 0xe17342ee9988791365c42c3e99556dc10e105789965c42c43ce70c13fd335dc18e99831d0f65d931330e1bba0f97c4305dd7043e5c51347145dd3313306ab61bd39c56c34e3bb2ebb821ebb99365cadb8217634ce12b59d0c99cb1cb3265d5970c732e714caab6e08e2b521e9835b50dbb2e0fa6553303eb82da81b47d6a5bd0b714a2112660d17f0c74cc72d83087be2cb8aa0ad4cc4dcbfab608a17763c2742d1f434c9965dc11e913270b3a31e2eeee8658209c2da83fc730ba774176209c2c182945d1967743e4e1087996385f11a91f2e0b2ee69ba063b820ff705371c15fd5b10b0c739d830cf21e3fc3265c4c71b219e699cecba1a0c1b7ace85b8f9734674c1834c6cbe2cb86d45baee4543fd93005dd072dd3734ce81dee6a2ac18e697165c5503fcc10ef34d330c10ef34d977051d)
(k 8 13 0xe0b7a19e365950788e539e46d950e09771f2698bb9ca2b68db3a1714541e2caab7028bc8b8bc639a4cd95072b2a78872865dc13e4bc8bcae260b7acf86d41f286860ae21b2e0b7abc8728f11ba2e23e53d0699ce42d0d65446c5e4fcb7a0af23634cd970446d0d0679827c8678ec848b72bb8f91f95844cc37aef98f2bdc13959d64c30c6e863d0b2a6ce833c48b726a50d060b527c86f4f10f16a5f10f919e19556c0679f287b3acb9223523e43e58f11d1f2c9982e0aea17710d3e5b502f2bbb82e68ad9837145dc704f96d59f08e8859ca3e433c33d0b435b503e485b6a8691d7159313d0a51753747ca1aca856db71a646c3750d10b2a61c538236eecbfebb9ca05fc93396adb82384f967581))
(br 155
(br 220
(k 7 10 0x6c95737e1b2304305bd3743fd5b0ce8dfb1a7297135431acc87337a1e23650d1970c164de30c16fce718f19d60c60c89995072b3a9f8609bade873ab61e618273b26858604dd03267398e6eb320c318f6f41f430d8f224af04c9ba6c9ca0e72cc39cc343577)
(k 8 14 0x31eb78c7aea0eeb6ad1b0221a1ca6e833d576f5950d91a36043747caae34e21ed4838b6ac7b1a197704d4a0d1b54346d51d1b52aec6b3231a31a6c80c16f5935e5572760e5634326c18e5b1acc8cc97910d1c53b20e8364a51baee8868e2c6c0231a31a8d9751a93baccbe21bd64c10f2bd97664654608cbb32bab82ce8518bb98643c2bd130b73cc30c679de0bb116609cec7bae10f1f4304c317506c986cc860863d971c27c4e0b32de9ba33a63c10d6750b1aa6c8634f30ccb3ac19ce9f8e085784cdbf365995dc23a33cc13e5cd06098643c35463cc09867f83062fede8f930caf0dd1825b9f60d92dc679e621a326398f10cc860ceeb324a9ba33cc139dc3))
(k 5 8 0x6999756ce70d35dd0d072b3a17767486872384302ad99d704ad042cc1b325d4910ee9b5584b3b02304dd))))))
(br 188
(br 134
(k 8 12 0x55ccf15a0e734c9d1ca15a19e2b4728738eb1f24ebc23083b23e4cf2e452839cc71a60ff32c638d33ac9d0b9395810568c95d429489824cd342c73b267883ac6114a2e42b4f107d1bd254d930c1ce214c71ca1ce4b855dd93ac0c92ed5b0ad3adf90c70b932cf10e532a166166d591b1ca1ca1abea144d926432618e1fe1ce87996ad8659d60eb31c31c3110af08c218e0ad916739967881863698e0a565c65cd30eb06996e30c390da638e23b23e4529720c73fc2ccd3325810ad97717c13e7582a9c156c931931935dd97364b5)
(br 142
(k 6 11 0x34cf11bd06790a1c95a29422a568cb09d32604d6949936428c618cf034d9336a6941a6e29b58b4ad6046d70418434a64b027c8698a5142193694b90d2b2622a294c336571)
(br 190
(k 7 11 0x7287296a1bd394ad0eb37a4547c93a0f92747289206f4c8916ea92a0d3695711ca788694e696a08b194a515b3227541670c75c47128432632638ba2eab7a1d5805a525412a41839c951b46744a96a4e81cede8af0c30692bce50d59863264f8b38e56f46d70466c15e785e925464c55daf5c5a52b4c1)
(k 8 16 0x33c17765c9f31c33c6390218e4a8619ca18e0e118419e30bd24a81c8678c272bc21d50d261839c9f31c59ccf0618c739a4cc5781d09f1ce33c3267398e36b820ea734578e08216f1aaec88dad2ae210a14a39dd50851930c7c4ac8baa1c8b8885694950e09867298204cdd525472b260e434cb8b4a788182998699bd133305e92540d26984ccd3304f907c84d774e500d2c090a18e34cf11330f1837ed7b2700b221c86fd91694c10c995b069b26ab9ce0d319e608723021ce60814478982698cf69470bd24a833c690cf5dc276349861860c30c5a716a1c9ca56b3a1a61f27e46106906934c34cf91cac08d90bd9ce18131c698721ce33c42c66d6734da51c21a6b88678349860cf5dc1a4c3074e52b58d))))
(br 125
(br 110
(k 8 12 0x1811761224584882ec9f13b0bb59cc3364af0d1ae6302bd839d9d3024cc27caf114c1031c9960413e69830dcb0a127cc72442fa2eae693e6082ec911b240b823e434c6049f94701fcaf26427ca139cc70af0d513205991673902639220bb47c2fe5d9ce06d3242543693257a2a05092a1377742e636b824f84a96e14221455cb992a12a5d992e685784a9860af0fe2ec951125b8694851cd1b42febd9612bc9f114c10619421664c85d90213e204528619324a9b2cc852817f1cc1f4894dc5fcb310e5798607f062508af2dce5)
(br 86
(k 8 15 0x409ce638649a6428b08bd977734192ce88a60b3237a6345cc5cd1b1732eeabb9a0d3214324998af3059d2541860b72bd77674e50c899d0b3b1a675e9254634304c0b3a7287206490a191734912fa115182638605732ce69bd24a8dc86d05f90a7583ca4f98613e6fcaf11d1145dc4ed73734c11aa12a0e74f46d0bb9e627e3cc9f0599027390a0b32bc9f922023dcb13e3099213e5f413e2386f47445304c7065d3b216b98578e6a3e2157734d9908e8923025a85f4b50690696f5cd3057169404f97e429d61815c41124f90a27e2cc9134ce101ec59ad26386390a07513e639820c30c086915c4988927cd3039c8b2ecd5060afa2ae1cec9b4a1ce2d82449916f30cb30991224398e3681425ab0213e31cc15c40e731c6108e8af08b39cc721410e1ce5998e34c912045dcbd9811996f40b530c6a8830599fe4cbc62ee57842d735d57d0c327e216c986a9570858fa26caf5dd9d395c1)
(br 142
(k 6 10 0x5282dc9532434c39cbb354254254d307398e1ce224b49152ecd524403ad993fcbb3242cc64857972698598c90e72e4c72140bb27cd30e6b32648a504993e06f2dc39c1cec896e27d3716663867605093734c9254c1)
(k 8 16 0xc131dc11aa26bca2543243544d070b321997746a4713049573434c264d51691a616e31c1cee09766a92215e34ce08b4ae20c095e699f25a815ebbb82728fabe8635570a397e3327fae60bbb26585811ce55dbf1730bb9de1865faaed18698508a5664b882cd991420b993ecc9813040bf304c92945a8dae6835664c9f6041b2a196760c39c27c1024f9b239dbf04f9b2d1aee19328427cd91cebd85dcef55c1827c8674365a71a30d96949f5dc3657b664365717340d368d81052aee5ec32452b4acc8609f22ee0a5604e0b5e72bf2418bb9430ff1996046cb2699834d810d920431c6985f8529660fa224453659907faee4fce5264186508c9007409f8446d695990bb3e4c9214171304c9081364a50abb021956046c9432c2b896a14a2dc1f26fd7730ce52bd3d))))
(br 153
(br 186
(k 7 12 0x375811ce332186c796f01767f95e72aeece83fc3261932448131ce73740c739cdd6a404e996d79de3acbb8ff0659023e4e76755b0bb02b9ce1867fb2e6a543042ccb15b1aad3b322167282dcd33e41d6305b50c16751d0de9ca7341c81aa7f8599ced382dcd31aac7b8256863cc307392240820431c9936aee831ee0902ce832dcb735991f216e30ce537573)
(br 201
(k 8 13 0xf9122878659693ac27a2d22559d5ccc70b717e27ab88953643223e59d30424cc88bb93d09d16613a6cb3a4081a9675737a4950c91827c88e98d5c4af032ceb0bb9ce254c72742546395e17319639d713c41fe0ff2dc7d2044a8b88952bcd90f48f9674b8982de83e58119b21633aea8c08ce902e08579f2b982bcf907cb3ae0aee23a6345cd3d5c5ab0cd8e16d4355c131e182382639ce1326fc5cd9517b2e6695a920d6d431ebd9770dab2a15e42c8b0c71f5736f4dd05507398e365a517b2e66045cda50568c2deb822f65ccde86eb4ad483025b83657339dc10c71b2d2b6a8e81af2bd673cc8583557305cc5798ecbaee7fa7a10b08799619660b1eb987590f0cb39c15e638fa0eb16631c9d0c72bc995dd9d66418e63ca10c72bc16e759b22ee2a613d2bd0b29442cb732ce5)
(k 7 10 0x6cbaac892a3e56f075039d992044dc952dc7caee18631c5dcc796f2dc1f2c19772bd670cb045967294af0af04f4bb0bb60d733bcc30364a563c7590f2dc70c1af1b2bd9772e661b2e7f819965d6960c35e5a4d907cb326a4375913057b18f13d5a47c8609bab982ec598cc9423e5970d30c31a64a8b36457739d43)))
(br 202
(k 8 13 0x374308568920450e74342bc9531c08f1763e9aa2b4d32441426e9710578ad9323ea1a0af4342ce3fc8999718e579ba4a9b215a2941f45683e94ab89e21322945f47d0af1132941fe579326e82aedeb225845d4c0b3a1e26043ac610e41222fac0b2e302b789dab6e095a72834c4e9d608d98e34cad56c15e648c09a61a3302e6869b1a079bba6485d45934d9d274f916939a634192c09692b43b2c98599b23c53d5c4674302ce83e59d774216ceb824e830d9d043d5b6743915b1815f4deb82569ca0e72646489f14a18e0698e26ed9b27c34d5309bb9604c9b244b52619d62a646cb0863961236f1846df91222366c9322fe5edb70e53c41536bc9b8d1b36ec8deb82baab603eb020aa7049134cf90638698b2c986755b5d415e34ce750d69434b5)
(br 90
(k 8 15 0x1825f42e8e127415730da509934c7095a2d23266a43cc42cbbb26c0a7a1e532c698e6aea15e47c1f49e996b482b4ff302302698e693d32cc15f5c10285c16441d66190b4f4112264304488991760d0c3060986778eb2162682949308596e1b252bba21639631d777049d061aea5dc304bb87218122c5087596ee095ace8ee87f90b3f29e86185087256b1a27a41ace82b4c1302e0afa728778709d617524c224af34c15e69b1a06987d675811421de19d5fcd32bd7d3e46445a47889570c478bb1430569cd5cc30ce6996608f1302be88157d0c08da1162dcaf1e2da8364c0aee356604eb7353d0d9635710698294af0af34d9342c06c8d66197e2c231c6993e36e142ba84f9325b9d61163942745784dcc33944a85793e6c820d7707130cc73fd0d)
(br 114
(k 6 12 0x912bc1fe759321320f13bca503ac3e8ee778cf2b45b81d6569de2dc2ee7f8ef2bc4563c0993649d9d61772bcff0a515e77a6e04c95a7581f4ad3bc870cb0cb5d50b)
(k 8 14 0x458bb09334c4f4be82859912a6e88a0508cb46ceb0d318e1ba2b4af3ccc90bb0389fe1995d4579de3ccc70dd0d212a15a7790b47c4983e4d515a579a64885285297542c89811527a6a94229455143695713c40a118e8eae24344a86e9710dd4340a133d0d0509fe3ccdd254af0990af254d33641715fca1b9a12647c508142c0b3a0e84d0af106284136c099731c61024c8f96e352508aa142388858c71340ff1fcc911f34c1d7351d06589b09b4740da4da7ae694a1762842281b49f0e68a248818e3688a50b320bf9130456046b11f15e3f8bb73447c4187f95ef492a6e8e6834c3a8a147434d7d11442c17755cb0b4a648439c10a11bad2b9a15e11f47431caf6941fe458d315b32e44cc7704456642eee699130267418e34d9d19d302f487204ec9f66430885bd24185f4c71ba57b4a4a85f4450deb4a2fa3bc21cc710b34dc1735712b4c1))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x40028000500000000000000000000000000000000, 0x1554001a00100000000000000000000000000000) :=
  (br 121
(br 181
(br 89
(br 115
(k 8 14 0x61c5ec9d36428ebd98e0b618e3865a8cb51c64c3548b42c3eed384596ac18689ee1ee03e4d9594f718304c969344f770c5b5fc3c4216c9864d8316cd90459a216e70c219b27bb1e4784e8f709d22c306ac8564b508d13713c913dc17c7b982688116ac9e215964c459826a8264418ba16eb28c19a93b62184dc5f0b0b8e17b2621617c5941784cb8e3baf60ab5944dcf39d324c30e5fdc351c1dc9b97f60c5b016cbd8bedf82f6498bed48b73dcd917308728e60c0f08b0c138e5fd7b1bc306bd8e3b261798e9f85d42348b3c437423c6717b0b64dd3f36416c2fa3eb265ec21c4dc754fc0691525696d64cbeaea2ba162349166385284d88f21415a468468fa4882d97b2d42ba9b88f22cf733c2ee2e6c784388eef864cbda7e306c7860c4d87cacac982e5615ec2f0c59aa31c4771c4780d9595831eee18e389b0c724d7b5fcaf)
(br 108
(br 87
(k 8 14 0x890b38be5944485217b6fcc78595155fdeb1a137a1f25a82647d595cd16537413a7c8b09791815fdeb1bab482744a9aa2654103e4c91867147116f584609061bd63c1062f8c19674541b05a8c196720d8f0ac3069f97f1c5286c78b62ca3dcb3a3610659d930cf05f2fe5a89d93219e418bf8c797f5946f28d7303e561147196594d5024c7d35541052ac210224cd52d413a9093b0dd5bc9916c2242de6ed7f2ce2d8a38a72ca518df8b393f0e3be6bf8ae0b2afe59c7970d7b1bd870619c51c424d6113238a05624ca76fc6fc304310ae8fa37565099182448de37e42c28d6f5dcfb)
(br 103
(k 7 11 0x60c8f2ce63ce3814a3e8b6066972b08ce4fc830b2ada3740831f4688418ce46ddf17c28c8d94e0b664d675cc1baec83e48567464c374a358467431624577594326db9a15851b1c516705ab26665615dc634c0aba9f8a095d3dd37)
(k 8 12 0x7d0ee5cc6fc3bace10a3e46489928c1bc13a63c4c8c91bca35bc09d76d8f0c3b1ec991b14647851d7f0c130eb78276b0b3261c60b1e3f82f6a39831bc2042e860aca5181558705b1875ec5193a3047f08e94623c236305650cb1651ac9dac23fb1e05caca518428acb3a121595611f4342565653445ec4483e83e8dd61cb9aca4c82da31967264334b3ac22ce2e6ef9bd675414fc17f1bc9f8275c7305c31712ba22463c60aca9b85859303787f1e4a361d6f2dc1320ab2e5410e19670beb996e9f82b8bb81f5cc126d3a6e19a29cab05714670c559374fc4dcbb8bf9372d44dcd10559f21565b94ec78fe31e0cf9262b89916c33423a5a89916c2e42e57f31e8d8c785b2364995634e2ca161164539f2c7a6e479ee13722a2e65ec23a60acab488f11b11d3047f5fc316e384dd9d6f44dc8e8cb3056f0bf8fb5a433ade8c1aca9b85dcf1193595734fcc7)))
(br 110
(k 8 13 0xc915c6aaca13a6585958308b51c08d1ac324855945bccb1fc0fa5189b91643860cb79fe16f32c7f2dc2e67a99e11a2a408d15c2db0e2de594fb5ec2a4cb2bccd13706b13a5183590e17330c7d8b69732142accb1fc2ac2acac8a33fc37864c850ab32c7f29c51c152b28ee0ff22c14e2ad651fc8510b2ca7a96e0ee0de32461a361862e60b51b03790a254d529caf304504de97727e1923f8a099e07f94e6086486483e08d4dc490c90fe5590ab282d8870fe19a16c3fc67bb6b98438bf8fec399609915c3245b0648a24842642651b07d732bcf7)
(br 104
(k 8 13 0x32a3e4a308d2443e5870469fe60823cc38b79f64dcb733418319a44c5b4dcc70a71591475a437afe1ee46c51d690a728ec99fe10e2dc51cc70b2b327ba7e31a08d2441f29b9467b817c8b2ce7885a8baaca51c46c9131ccf5cc5fc31d3f0b49e218e6a89f8ccb3ea085a9f2678678f7078ad2d68b123a1827cb0207c96961ddb1875ec3dd8f09b8fe0fe608f717331d3f13718e67aca498c388f023d3f334608fe1164fc10ab79825b86a94e9d81675d4224852dccd09e94e2dcc116902a46d34e2386096a182b2ae6639ea1750c7304ab0f70bf8feb48cf0bfad2e1867b26b985388702d88b3dc8f08f16e29c31e2385b3dc7f61ccb)
(br 106
(k 8 15 0x5a58317351c2e6a398203ed3b28d472de4389d8fb1e21695958323c2748d8b98a30f55bc1dc7a88b3fcc10459967894e0ac893335370594b910a8d8f108b11b11605b5d4b924c59c9b89b1464299ab999e16f27e0ee7d859d594dd651961473067f8594692b2678584c92d29fae66387c851d7f7ac565cd1592d2c7859cc131ebd8484be96945442ce68a730565059d7132451d692b22c232a5853d16705b70c4fca360c33ab4a8e5a859d9332c14e33d1b0cf14e5182659912a3e5930c7a360f963dc318f2cec983e18f2fe29cc113f22c73c4586093651867a36378236c7bce17267851a8e386c18b6b2ae610b594c183e5612d26f4484608cd5946fc62d6f7cc07915c8b0f123c4989b1654ed9314613b15c608f15ec470be8da2de24c8d16931e78845a2a37822cf90b528c51d730572de16551cb7b862e64fd934545b61caf)
(k 6 11 0xbdace16a604564b4b1e418cb26e08d654a3822d532825dcf727e5d40bab26cf93f504930a932c2cea09772bd73))))))
(br 125
(br 99
(k 7 13 0x61afe35412a6c95e1573549d1730b395ab28d50991721324a9b269820c604ac8e3b422e6ba9460cd2b47759412a558b93642ac51c8339c326b78cd0991726c95e9f8688e701cd8b21413a5c8d1584254539326c94a10a10a6a89e8b88b4af64e9b208339c6c9721ce56830c770830835ec20d9339c32430d3d13a6c83b8379b20de26e3b9466a92a0c98fe1472548339c428d9344c1)
(br 87
(k 8 13 0x21c192b2b7e14f3e427eeb8ae21c2f6b2b7e498b987facac18169474a511a418bd986b799a0ae2dc53d0b0955bc5844282ee40ac24694e11d13a4284e881584274b70378fa2044a93216723abc899173102b091a5c82debb90215a548b48cc85690b48577224152b78c98b942d3f07d27a2ea27a67561274f932421c31a9f8f9152f386d440ac20b490a5c89b3e5bf0b942c05b9022a48920c112ce854aca47ade669a637e29e858dfb060991f44686486f274a70c114f3e409d3e5bf29c77008d15d61224cd17709d324a71151125c90213254827a2d244986ce84f4c32641f2bc846aba11a9e9824a9b208d33460c53810e3998359cb093f484770132539a616738a38899364c31a51591c4909824a843866ba629c1924db063161925757f18153d6f2a4dd)
(br 91
(k 6 9 0x10a146bf8498e753c28c42ade688a789b0852767f9ba608304b995714f24c9d9a20519a25ccab90a4ecdd3342ca428538be1262ca4ed4723c11e268594a707c94612a204a717c4790ab78ab99353cd3)
(k 8 15 0x28cdd30434e182df86eb063b9b20224571772649515207f5fc2656f3e4d90bba760b99ff224de96572c192df8be13b51c8f5fc2e40c962dcb1bc2e45f2ae16a11a2a44097242857430cf91129d87c83258b2fe9d8de192254324d09022f9b2b79a65381466a9820c128cab93b334304ab019256a8e30e5381522b48f08d28d472de0b9354a72156518b0a91124fc8f05a8a927e2248f5bc3245c8b51932d2326bb9121aa6094e9d81922d45c94e7c82ee6a94e60aae04ea8e17cc996a0ae23c5e46704288664ca72e42d4274b91732ca44ad2147302152b296a23a0aeb29812e5150a188f1925682754710e5a8b29812e609d15da116528eba9729f926699de01fd3f364b504994f3443b8a38594c09a2a78ce09094a688dd1fcc118330ce7))))
(br 188
(br 103
(br 118
(k 6 11 0x29e359822359b2822aea98664831995cc484549a6b28ab831ed497d2cea9ae60c73445cc69952b2b7a18265417520c3044766d7b6843342e67148546c2ae408a934c196fe94730577)
(br 102
(k 6 11 0x204d31462c4f517518211e1262ca479de11e549a65682340855d4d33e416a4194f08b17caf15a4983e490aca4780b51ac479262bcd32a4b907d1f22a414f2bc813c4204458a934c23c34c7d3bc9b)
(k 8 14 0x16ae181b25390a0409ea29d932ee5a839ca92959b0ab96a33a52afa1811a2638604d1152428695650f96043e5b96c40c9214d119b2a59d054b4264d7507c8c91652e4324716c43e41a638992ceafa3e8f28c99261c43447cb6207c97232c68b361653447cb4a6082a4f90af14a0af29cf9034ca70e2578c3254549b233246c7b9a20af3fc78982ce833eb98abb9aca82bcf90f97347ab7231e181795531993caab8578f159c0b51864a9b23447171408f214388abae21eadc9f2d88ab87c9b959d9d08db261a608e579f2b0b1a468136428930a92bcd3090aea2bc29c648b890a12162c2545d414902e48bea8e5a9a67a864cbd92a2a420c12a4198e2a4d304198e50cef3041ce0f2ba91b31c24c519ee3265ec59464cb0ab2ce8b29715b4c1344ad)))
(br 96
(k 8 13 0x106cd85f4c70ef32ce70c9a9e3bcd305c85499617b594d166c136698cb165345a509b0a932c5fc779670ef0ab39c472ca2ce1deb499b684d16748d0f91261926843598e2de1861aca19de698659ce0f50ef1ad570999dece853c6397229e50ccb39d7d274116b88a906192a2a43598e2de152a78ef34c32634834aca2c21ce558694695dd590692ca5c4bbada193564b88ce9652ac5a57b6f4d12b454c31eb9aca29e2ca1acef34c14f31c778b26586196505bcff66ccb07795669b4204db1620cef1960ff2642de6595651cd15dced0d30cb1ee1fe53cb7344306b993703d487274d33bccd)
(br 82
(k 7 10 0x2e65dc2ea65823caf0af70c196cc8c9aeab99373bccd0b9196738768cd0cd5844c86695a19649829ecdb0255cb99770b999ab498e6882dac0afe18e3dd6f18d04d735d90ecb9a1d913ae6b1a18eb69322361771e15a5c56645bc332b3932d28b78af55d9d068b9a332332d2b3a1f264d8d584d9)
(br 138
(k 7 13 0x6595e70cb984684913a2e6634852c20478ef64c9311d11a4284c95e5a824c951520cb29c638618b8ade24caf2b4f102a4ccb3a2e2b695a64822c8f0549965b82e4c99267782045696a2e2b79332bccd34c1710d32a4ad3c4e702a47d2647348519a15717f15eb391a3358d0254a72642d47348547466bb217319ac6ac20991f42d51d17f26c664cb674d9)
(k 8 15 0x7b96a688be8baada2c42042044c82658133a4aa3a192204ce9611f419d23cd986c56113257b261b96c57708133a33ab08be4696a0811325a8578cc8b3b023586c4b91a247b1a1a52e6d88d2b3212ab48d29812d20fad896a8e90a11e11a5783d4e299d2da3e91d04a96a2e48d64c674276538b99de2ca57b620cfa8e2ca714ceb9a3eafabb95233a2ae30255c47b1a675e50ab9732e41de5c89d8b523d8d0c96749319d5f49d34c16ec682ce578ab8d117dc526415e46ac20df9571fd8f0b396e2a4b69a55fc2fe63c992bd9d00be4d9ce11d214b094e698c918b0fe05f16c6987f5fc5854f2dc23a47829cc797f6747d2bc933640ab5948f0a79360b79ea479a616523cbf96f15753cd12dc26c2041061692148f2d4b908511e1f49b34caf024cb909364c671651521265a91e2ee618204b291e1472ca479065ccaf3bccd)))))
(br 179
(br 103
(br 105
(k 8 13 0x1c717373d9319363c29e539e209e83529c15b262e6c795e14f31e67da5165504be86f59331e67c6d4c696573d7362c15e6e85885d4832bc5d45948f2a4b90c6aea1065795a2d8665770b90931ac4785dcbaaca6042bc2bca70a770d7373c2caa085d4f51653257377c282695c753d930a794e15729da11a131abab3e1a170c74c15e7cb86d2864d612e254c2bdc35cd8f06c4f4664acb1a1262b24a8a0952b285c58b1715d42e2c5c2e2e80af2e49520c2e40d65cb164988f0af0936841f4214b909335447ae22caa095929cf917531a076acacc876b429085d5a10e1b16b2a82342ac9222e2374564ad6559b)
(k 8 14 0x36e67c2bc65906cd8c78931a13d5371590ba6540936dc6b4fc66c77db339e19927e438c96dd155cc15932adea6e15965473d1527eb9c160578cb66c8302eb7a9bbe6458c68a0b0602d48f3653f2ea18173c1b2358834fcc705a9ea55c8b4dc1a1674b6827ecebb274d655dc19d5653f63463463c7cb42b8832da131a3326a5655d59b08b1613028a81ad6108b15e79d713029e87c83e4af704b089fb02c6831c6ca825842bcde8dbb32acacab9b2618d196dc8a093f674ab8294564cb1f44981aa1d8c724c470c11c12e43b5b933a33afd8b29570ec19a458ae31c8366d7b02a46c8f516c8f0af30c5cccb13f0a714a3349f8688953046708d1e23e4374950bd92aa18374951f4af20dc3))
(br 87
(br 110
(k 7 11 0x32a1523b9923640c32546f0a920c20d4319b19361c47304264618cb0f915250c2a4470548489aa2758f74c4b0de6981f5a105394f324559f225463c2d8ab2e619229e030be459ee18618f0c09169f8ee11630ca761c30d730324852420cd2144fd2115c771bd07d4845f2ac18660863ccd182218a720d830ceb3250421469b021871a6c0afe3020ab6955963d33)
(k 8 12 0x15966c22d730de266658ac8b299d664ad0499023261565cc5f22cb901f43996a30ca706f0478b61bc9307d11a559727c85ccad17223c15ace97360d3f06f06d11c14e3792a0a722c1bc950458de2ad432e4c10498ab23c08d3e48a8619151f46f0f91151f2b08c120ca705751558450cc12e44cccb3640de4a86647d0ad16a5c8954540fa5c9f20874fcc783d4f917d455e723c2d42b5bf20c50cc7864873106df8584da97704b1dd8f0872ee53c66d8f79c30eb0b7e8a812d8f02758d1751aab6b1ee983784c89322402c70c61bd620c350be8fa4f4476fcf929c63c6042e2255a530ec7a2a0acb1e4485c8a72d4f94ccd3))
(br 127
(k 7 11 0x4582a5651a2334584548224ab344d92dc6382e6688b088115622cdd2dcf7032c733647b817317d812c26c86cb265288e9750ab2e6164bab260429b28e89d05599676b426081563383b8e6156658c336464c3691d2ea15630c2accb684c1374a70dd07a9a20d16b46196536436edf861d93594dd2dc7fcbe97331d83)
(br 99
(k 6 9 0xbe9151bd7f06997d3368a836466da15c4b0982a7811e20cd10b9b6a33611ec9ba62f6df972498ba8950f52b4086699728585583646f16e9b97360d3f)
(br 91
(k 8 13 0x34a66cd31932940669261ee6c8b668830c689b23d470d6534cf918705b1a66ca2a0b61b27b899862cf72667c83e4f71774cd1534c3442d8d306194e16c69b9637afe1563027c8668ee0d3264f519b07761cd90d085d4d31a22e26cb6acd82ca32b0e15620d7b6fc93020d652e66684984c97b1b7342de8b6332594498ce6cb0606eaca66847839e479ea24d9310669820cdd1726ca160913449d8699263861a624c6cb36386b98d619b3446c91e7ba7e14136427e6c83658370c831411a10d920d7166c1ee6e8c08990b89a26086eac26c95634263c24c374d962c9f99334d4f)
(k 7 13 0xe18789cf3862f93334c0de4549d9a61a62948a9960e622a2767c9a6bf84ccd919622c66c1063e8910931ea648464f527627ab297230cf90d906c96a21c364b9694c3a2a69b1e4781ba3b98206f304d91961814546e8219a50b6b425d51963c31e62c5f1bcd353c15c5686f067d3f1bcab079d8f53ca719f19f454172cf8cfa2a4fc6f0429cb2e4694c3a2ac78c785c9b231e9daee4780b534c528d15dc8f32cf7))))))
(br 197
(br 71
(br 103
(k 7 13 0x34c16f2d45684aa1626cd33d446c2dcd3364334cd8d30c705c8ad53c29e5c85ca1626dff34cf50a7a6e09b1f4539a62360b9584d37fcd90fc0cd27a69ad20c085aad2b29a67a88d8b693d34cd963c0e7aca326a79469b84dca366c01f2b29ea3b5df69c1813d5a753c5958f1ac2a49b34c9305681f2e68d65a9a60f72c42a4b522ce7)
(k 8 18 0x5b85fd651652bc9d82b59d27a3358f34c063d6534ca9161344b70465611526995e13b34cef5dc07396e688559aa7b83dc302264b0a9e398af2dcd906c96e31e3643d4594ef11c2ca779065799a0498c0a8e2d2604f75fc3346042dc5f6b42adcb5bc1bd5a5d30b4b3a2d26ab86c7aca13a2cac385bd9d5a42363dda11a167c79d7f0d95bc5bd4116f61c7d0498af2d415e5a89d2e51919f2ca19f6958d19d5bd8158439c778b2b1ea982bc19a5784ef38584b4aca216c798117c5a4648d6aca31a5f58164d4f34cf9059587031e5a9de579566a82c25c8c93e40fcc787789095d1816b57f31e49aca1369d863c7795628e4d95e6989085b9363020d316e7cac215623a69ad21722dc57b0e539b20d91566a89983e5cd70c5b9a631ce74540c739c9d9a21064eccd06390a2642acc385b99339d61364a5))
(br 161
(k 7 12 0x675150af33ad0aba0b2bbe2bcbfb320cc96e6541a65b8af2ad6568519029d6f2bc779731bf2fe3bcca9a1674a98678ef057883156e18538dfaba38e89dc134d6f057b8633a34aae8d09e5704d35fd650cd1ba37ebe86eb72a7ad214f342678f91735a57106c94e1b25b86c8699cea7829c29cb134cef08b04d9ce0a7254d934ccf0e730e19e1aa33c951dee1816e3351519e4082d25894e10e6792a6988b2bd61)
(br 44
(k 8 13 0x2766c8930b91267383e4a30a330429cd32dc37eb498ee582b8e70c10a72666996e31c5f0459570b9214234558c9364a70d30488f934c850a31564dc6e8374d32040892acd3344d92dc0a71a2609b26383644ec1b4518d22f94e1b22c25384dc6e88105a5c334cd13645f2dc5a48a98e37ade0851691f24987c9b22f8abb26024dbf6045f3dc1724187c93607e0dd304698be559ce1063026f42c27c8c086898227b4212a3756917c4dc5583047339dcb1650e751cb7b265b8584b49820d69a65ca2a63a9e0738a3304ab0b909997213613628cb9156e58de13309110c51d9324c4294e02e926214a70cd5a4bb91207d24c1a53e49b2d407d594d510a5c8cd45404290ea393326c214a70c08850dea396f14e5598269839ca51b9076acacc8ae97d5a4c131cef)
(br 62
(br 103
(k 7 13 0x2ba2ea1a6ceaca2fa595a10a7aea0b56755d0deb323522ba60da533215d685ed3541b264cccbbe332dfb3a0ceaeeccaeab2a822ea63cae86c8e72e6a9ae223633a33ae59f21f22bae299d4543dc428548851191c5b115d675a1069b860f534c73afa5cc9bb26c083dd7307ca7a604604ccaca69820dc32e621612a4d9a6578cc9411061ee16529d995cc0c929c810b90c929c950b931cd33640ad26cd339d61)
(k 8 15 0x2dc3645495e14134cef0639a215e6c8b0aee5282425c9a60c76648c8578595213bcb93541025a8e70408d52e4af1612e22a4b70698be2e4c736431c5785fd99584b899a8a80ab17c26c55b96699de0c0aca16117d6f1572ca778bea9e6994e05c8de699ce05f34c4f40b09a6539b22fade1b237a64cd353cb7008513c4088926cc901b49b584b50d285aada4f5612e4d305848112213a324489365a82456d1775f4b93540d52d4a709929e2249b3641065c8bb9366695e7c8364b70738d92dc3265b87ea780b08e6408d1364274d316533229ec083e453cd13656172cb71bc1f21c8b70d932453c9082248b584cd2bcdd))
(br 103
(k 8 15 0x1a61bf34c60537051a6e34dff0fc282548c09f21a6b4b8e0ce97527a69ad2c7819ab2b321f2c0aae1713e4d2853a163029b84390b77c0b1594a72e2c7ae6428d394f31e056922334a310631e69b3611628d370f91656648caae11a3e49b835248913234348689f2cdb021654dcef81a4584f95958f5cc930464b48ca518b9876a6e4584dc8b3342e6c98429162e6b498e16a04d97217b8e04692a5a9de1722545a4ad53c15a3484f46a9822d4f914f14f66ccc8468ad594b929cd33d40a516a304a32e6378594a70c730483031d6546c18eae9821467ba6e0b517ca7831c5f1f22dca734cd902b46f05c9265a9a616a34c63b260609f2464b122ce7)
(k 8 12 0xb286fd6517c73861c2f9b216510e2f9a65b81ceb4982454c704285c9b25381f255cd321420434cd1364b702dcc1364c703a85c9f210a3645f29c0f5344a30871ea698364d317cb7071d693048a98e37ade0be1ea5c8b10d94540fc24c6c8be12655d93304126b28d93dc0689825c90622a4d8182689a61a21f8688698be279567385c8811f21a52e47ab2633419a7c96934420468866b9626e5bd93364b70b9157294364b498263a9e0b90b91bc26c4282e9ea2c40ba7a82e99324c274852e4a7177224172334c092639d151692ee55c16929cd50c790e29cab3d473982698304690d12a44dcb931cef))))))
(br 161
(br 176
(k 7 14 0x2b43e4dd0f90ccb42bd86a8cf0f712a6eb1ae1868cd332a27e0ef69d995ec1c321caf17b0f912633cda9a67385946b56f34de1069dd333a16529db570c79c3a6b6b8669b32c78455e10b94fd8d6941a16759505bcf16b42aca70d0982779995ecc1ad206dd8f33ecc8678af4fc8b19f31e0cf4fd8d70c32a6359f13f14e27e15ecc99ec79a6b9863da116f07796f32c63caf80c43057b7e5bd3f0ce8d96fcd096f5dd87)
(k 8 13 0x45467833d8d6642e68a86099d6855d15d15d06fd9d5dc6a470d9d63d6566418d6a41a6d29ad5fc3442f6f99752a59d595a1464342609a32e62f6342c384cc851336b57f6745dc71cbd86fcef5dc5ed6f6745ecc18c1aded483259d0df8f7675b706499b34c39666cd330c156608d3345a15fd650d92ca5bd530dcaf61656a57d06b4d36841a6d0acabfa9eb48578cf18d34c60cc117f31a60ce707c9aa304d90365a560cc6b720d48c94fda563c33d5d2a6b88c685b8d96e49d8336c69aa5d58f03dcbab2a635c734e276cf87b4c108ab4a2f6cd9aac7b5206dda166d8f0cd9bd33e346d29a607bb4ab2b32bb84fc364b719acdb1a0cfbfe31e73921695836741a10f1342cebce0f734cc95a40bdb425b8af0aeb3a594a779c2d2738e195d674b29eecdafe1f16646746958f19f6553d1772fe37a6a4ba8668d30cf19d29dc36658f59433d835cd59))
(br 206
(br 71
(br 176
(k 7 12 0x468ad11519e1aa7cb8606cb4e67d3f30613a64d77504196e18e99a61b232c32cab057b6a1b28c83448932cd31cebb8344f9192c0ad20d368c15e9fb321f2715810e2b3e5bc3e53f6345941a653ba60cb34da363da507b9a314e5bc779f21ee6786ca7e9b857815e668d9664364d122433227e459a93266a8cd09536515066b321266894a2de0b79b24c8af69414e579aa034d3f2de60cb52bcef3e587)
(k 8 13 0x1a234c1f2ddb1e16a2deb2afa1a60d11f2bbb1e18f34c3e5c318f39c27ec69bb80463dc16943e4e08ef864cd10d93e57763c0912dcc99a21b27cb1acdab21ce09f99366cd156467c33d9b575810e708107bade1eec794e6c86c86ca7e16f3642dccd3e4152ba8664837dc69cdb9a10cd5d5d333d650d90669a320ccf575370a0c023246e4beb3215e68407cb86c795e13230e64b6e13f64da148468464db7505651151a133d5d5b46cc35466b863466cda10d6b869988a872e034840f5334f95043e46cc61dcb6843e51d36eb4aca15e0b79a65b8a21aa325155742b42dcd10cdade2883dd770d15a4890b7ad252834ca706a8d35dc6885794e7b9831c15bcf95657f))
(br 53
(br 191
(k 7 11 0xd31863041d961cd90c1465210f930e1f2f387cb4aa08694c79f2684694c7b6eb4aca1413740d1304504dd2dc990669ba16e2083446e96e4cb6e0bb94132a5b9151826ca66ae8386ccb06386b784f4d918234c9d8474b706990e688c733439c34cb73e5e70cc9823e4e197316f66d210684d13dcc699963d59)
(br 119
(k 6 9 0xb49a26385645498e266564b6873ac26996a17533c6389d9866687a8594d329c528564b09a61ce638ab20c5a473a665d4c1)
(k 8 13 0xf93643444dc688c994e6c96e1a21a25b8c339c71c2d40a38bee39a20c08c088ee39a2609567386fcd112a2e62786fc4c91d374770991753341653e4409366ca6e5b86c86fdc73445645495a63a7e0304a7364b70539b2638608ad19b3442fa1a6c794eb485a4d16053d05b8c7069b1e539b2b0ade1992045482b23b9614dc559821826884dcd984c8a713337599204548b082adc717c584608a529cd136414e6c9860a7364cd89fae6639fe07a9a61655b59b0ad39c564564752fa33426cf95cc294344b70cd8baae66896a0cd0d1305592b45f77c60463d690699b215a73ac20c20a9685655b5c70b716a16e6e8458b70f13049b0908955648c8a92b53718f1263d4182db860b42182ba812a6cab25a5bd17431c0d2ac85d4d317456982060882db89bb4220cd95941e2c787c90a17534cf50d3364b529ccf)))
(br 176
(k 8 12 0x5dc2dc2bcdd15a9f84fcbbae67f85ed4111b27e27e9e84fcad15e6aae617b50419a3559923632615edba7eb9834c6595ec388eef8699c31835043e43e5e73261f216e2c88d38ac78e2b02d280d326cf92bc16e1a6579361789f8eec3b8e27e3fc6786c8cd37433cad4dc3243e58f05a9f2b788a82744846496a579f26a82bc8114a2ba8a834cc384e8379aa34d8f2bc61c69ade7c9b216f3641f26184599634caf3741b28d84a8f918f24c19263cf92ba6c9a60d32bc15ed28d53659933ca7)
(k 8 16 0x6c8dd066a093e57f07cb36b6b420334894fc8a8334ef3e44fc8a8f95b427e6ca6eb2b320d1067aca04495e33d77326b697f34c2cabb99336436515664192b681eebd9935b461d7f595a14641b22320b76fcd937460ccf5740f96e4bd9936dcd089f8d50669ea77ae60ef61cc1a6e1a9374352d29f2bfacaa083e4ef0d13322367c99e19e1323259502bc99375c50d96855d2a6c085b8c731e1867f83dcd91bab78669de1f2254ae99e2ba1b27c8365c10f914e0d97057763c6e583302d283e4a70699f207c9b2e0b26bb838e68a7e1a267b02cda7a1f214a2ee64ccf0f73e53d00c96dccf665771a90ad1773359963d6519f1bd374332c799f3e5835cc2945043dcb7b369f8579830af3dc156908721ee334870d3354dd19919b5bcf95fd59))))
(k 7 11 0x326604ae8605d938aac85a57531a5941b233c7cae2c7864d8d6045f4c786353f18d2fa7cb02d18be98d18d594c783e5cd605a953c2eeb299307cacac380f96c5995952118f5c417261d3f02d4d31a24c9753e5815b43366842de69a7615ac7ad22940d95954716516e7b8ff8cd95e70cc093b5bd3f06358153c63cb7ab207b8ef33468b6205c9ea1ea5a9a64c86844c9a60fa334af355653e57f))))))))
(br 160
(br 206
(br 172
(br 191
(br 188
(k 3 4 0xea8b3856966688f9)
(br 155
(k 5 7 0x5b8cc85bb561ba1cbe66c8b28dd01cbe66c99a0f11ab364b318631cd5)
(br 232
(k 7 12 0x3747c9750cd13a2ce112440ad2ccd13c41f2e58155834fc15e5d5ab346bb83e5ab2ead085d45d6112440ad2ccd13c5d9078b5667c1ac3751f2741b27d8e72960d5bdab3b8659be62983749d09d2cc10213a7c9b2665c12320f92bc788e26a82443e4b534c1c4cd3bc3343e479066bba59464da131a2ea66cd097772419a7c81c4cd15a68c524886ad732ea15e196cf89b5dd990d13c487)
(k 8 11 0x60dab1ab39a70c60c7ace1b563886e8d1154386b38c1a964ec397cc3346e8668b515a68bb20cd3745d46382b4d0b56788374993dcd121c1ba688f9057aee15eaeb9228e594335a15a412e689e20a70c72b4d511d15a688dd0b996e3745681e26896a0d14fcad1f410a688dd6a4cd21c364169704cc9aa5681b25b90267cdd2746ac52c9d859d8327652c537cc1ba6684ec910ad3c46acd393b07c0f11c4cd1c12b453345d90244dd3342ea4b89f9e22ca638a59ee6890e0f113a2ba5a8aa2365a4788e21ab3345ccc707cb5664cd9704d52cde7))))
(br 193
(k 7 12 0x4fcb70ae9b223a2b4d159c33e4fcd13340cf59c39d7747ccf8bb99106cb56b3a7e1c32cc39caf03e4e75dc3456733c5dcc88365ab326b3a7e1cbe603dcb334419a68c524886e8cd0cd07dc9066856872689e2ec80f12ccd13320c759d5d1543e415eb9b92049a3a2b4d13c4710c7464d506c8e70689b2346ccb22bb8eaaf207c9aa364af03c4559a2bb84899e8faced282d44fcaf334ef)
(k 8 12 0x15a67b5ebc8336d29b2b383e5ab0d39af14eba86f5655743c5ab0dd2d239a5d4f967d950364ccb966e8eb6443fc344578d599ed799f09505799a7c82ccff0f133cd1764336d5947355935cc19e688eab560d939c365672e625428ecf88d99e4fcd10d91aa37419e6c8af334f964c7540739a2e0c22755931e52ca6d5a50d10d1694d96442f2688f9634274f984e8e76945cc64d912ce6a8438d50d939cdd07d07d8448faf791e0599128f8d90892bd3f3342b42147b84298e10a6690e08531c2cef99b210a669663223266ad67694d166577)))
(br 91
(br 179
(k 8 12 0x2d2698679f21696647c87c912276276598cb2a432c1e4224b4952569a66686645689d1a127e549a60f92245942b53f0af44ca9334dd0dd06e912bf85d5e74fc1529f8548f95cc60c9988111e4499a0934fc15ab299e6381e47d079199224cd05a53f2e64687c889334913dcd103c93e1664888905a55d2047c96a2f211a10426aba4e89f89fbca27e498c72a41066e8e094e09d6acb317908d574594bcbd2266b4bb2059b7e5487217720c9991d6942cc4cc8f03c91e448d08de12e1a26ea3e165664cf62c850d11a1374374236091376655d057b72b68688f90d18246fca95e4990d5b422ee60cf886e8f91a2eb8d098b27c2ee8f9a63387c8af183316d9bda11f62d93584d9)
(k 8 13 0x15e51aee5b435aec831daf21d730af2ea08d79c7ab5a37e1ba64cd990ed0afe33239ac187f9a15b43367f8306d7bb235e43b66b98579830d108f9ea5ab6611a169344cd1b2d0afe1ba16a1ba7b9a20893443162b88f2a4cd4ec1521526e99a18b2a41ba5490a1524c9b29b8174d913f3443642146c89f9a66891a0cf1a66895a0d115c558578eb2a42a4d93741b20e223c8934415e2b86b57f316479f218b1ac6995266a8eb286c8e72e635e5ec6bd774ec6bc1a6688699b28f8d38c70d15dcc183651f62ccf51c3643b88f06e8d121d730f18ff34ad3af602b47934415e344893343466cdbf365990771371f43648f3e5774fd6109904e93214727e699526e813f0f2b48e25499a122664374cc9520bfaeea3a3216a16a3346bcb991a3c8a95a4d11a513a0b30ce2fe4eaee9b8c586eb062bc3464c8b490abf862d6133d470b0aee5fc60df30d1aee60dbf1872fe0d125c8d7653f3655d))
(br 163
(br 174
(k 7 11 0xdeaf60dd26499afe1bd5ed8b0599d53166fcd906784d9666c8bfad26a867831c6b10a599a23a8264d51a217f5a4b50b30b33545dcc197f75462c1ee42afedf9b22f8d09910af61cc18d0b16458598af0f216a3e22da429666c85a4712a4cd)
(k 8 12 0xd935a0d9684d1031da1344684cd2a4334c38c583e58b6f439c68aeeb6834464cdd19acc8738b33e432668af2baaa60f9364364549a21743646a810a599ee34cd123419e34cd12b4132cc8598d324419e6995205f64c7c9b26e85e46c9a215e057b526a96a7c83e5b7067a3e15a498d60f972c5d59934ca9335650f935a36ed083e4af06695ed6b0e0ab15a2d433447cd128d7719f5ec15a6888585694666b0ebc84388f8ef0c70cd0e433c871043bc836dc0a93351f06a8a2214b32bc3441aac998706a98edb94ebaae60d191e6581a65a9ead68f28668851b334cd1aee1b21ea68c6999ad695e2ee1a6d9866b5aba83448d13a0852ccdd0559a266b42bfad20c59b2d6834cd69b24a8274d309d36415e4499a12a196409bacc8224cd0cf2cc0d533d731ce19a27e6995e0891f462c97364b53e418e488599b20931ac568699566686c861d73106db8b4aea62cb534561))
(br 127
(k 8 12 0xa9027e549e25a99e2f205690215a77ad23c8b49120b321c18770d690cf23c19eb2a7e779526684c863a323425956935433415230ceb0bf8872a4cd09ae1815e5499a15267a7e6e8cc81ba4e98613657aba31c09959c6395613259c6695e14e2ce6596a4086185a8af33c9509fb7e549b216a3340cd1e4cb186bb86183d4c7186bb92e06caee5ccb398e9f8548c337431c22424d19161364b50638e2548ad33c2eeb9827eb499a9d8ba8d991607923c2a4479166682b5650bbb56b998e30e177765733dd6717939a0cb1ee33577665532ccd1)
(br 208
(k 8 15 0xbd98e9f8dfa960cf29c33cb359c30c679ba1b359c5a42ccd95742ce6c8f917f1872fedfad24a9aa0d959c6384fc9908d3c46396668832c578b32f2bf8d7839c65bce5e57f5a413b334f90bd9b2d685993b0d952cd15843646781f47b8c73446a8448f93345b4bc8668cf1aab49b25986382999654827c6999a13f364c717f08747ccb2ac3643e45a5c1354af59c2a41666686a8b22a56902d22faeedf860d3f2966684fcb318742c4fc166d693f2142ccd57a47a5d959cd9574810cf13f09f9663a86ac67966b398e32619eb399603649533caf0991e2169274d92ccd50085364911f45a4244f7234b334422433c5754b15d4fcd9067ace7c859cf92ba5787c956059a7e2e83bc5d059a7e344751c4a933493)
(k 8 11 0x6783d4bcafeb48da8d5ada35e0d15a47c90a1a2c9af2b386c9bd2d2ae8ea8f91bf1af37ebcad22e6b08999ab575950b98511f2b08678eb575a70b30d13e4758345771996d47047c9996acbcaea1bf32a5dd790cdaf2a5ad21ab5cc27ebdb4e1af52cb3b061994fc68aeeb086e8659521ba0cb19a6e952cc86ea323062eedf827ebbb560dd62d8359c1aaec99a6c9695743ac1a2bc8d597966d7506acf95cc27ebdb4e37e3ac7cb06b083ac8d0eb2b434415a479520af23c2acf53e4cd594364bf983029cb51666c9d6ae8998bfaf226609f15eb3af2ca82d57f5956924db3))))))
(br 186
(br 122
(k 7 12 0x51d4f1ad5bc5b41e44f95a6785c42e43ad196b4ad01e4cf5e4ed05cb5a3456d31c164382b39f21673e4b496a0b88812e5ad2b4768688b38724f9124225692d4172d68d10a396a1b4f92456d13f1a26e9a6024da12a6595dd704774d69710112eeb82b3b325c812eb2866565342b3bba2ced685b82dd8b23c59b9a16662c685675b4f90685932fed68684f91a2b6ad21992e424cf90f97343456d5e4cd)
(br 115
(k 6 11 0x479a6b696a05647d2d51d2da1162b21525c4cb0a934d932b4f10ac85e55931c698b54742f23eada11618d564a3b2627e5b86553f3c46995a6883e85a48b1191e238269b265685a4d15b4d50b723e122274b30c33acdd)
(br 101
(k 8 13 0x1ad152dc868ab20cd21c4eb3236a64461d6d16d6ac5fd65067a9e584585ab0ed595af23c2cac89612da19a152dd89d0f22c26892e1a6345690810ad344dd14f33d1f14b2de1991fea9b221592145c96f296bf85a5b90a5a326e5d323eb6861cbf879764d68c996934434e7f99f1595bdd31d935a344374590ccbb2345ab6bd732cc5c41ba8995219b0ad2da375936d47043751f6856906e9613343451d35a3b59959c2b43accd0568f216a679da19acc83bccd2a42de7642b4638ec99a4396916d684b30a90f23dccf34579)
(br 178
(k 7 11 0x5c41e48c8a913f34cd12b44fc1723325e4a93ac1992f25490a6399e11e4fccc9592f2699da1777740610ea244f92e43e4a97343443fca905b8ff2a46447fb325658d35a5699a122664334f90265dd31a165991f21cd334a94fc8982cc851a62d2214cd344dd)
(k 8 13 0x2f23541696b45e4acb1a569a20599ba689ee1672b46a82b2da9792da3e85c9da679e20b627459c4e92e5a42d459c59d773360b7564456ec8589d4fc2b48597933c2042cecc8a94fc689ba6982eee0ad21775a4ac82dae2ad2d690207d1025c85cbf20e459dc16642e439a5c88905a4692b44fc59972fc83a2f21c8e68dd1691722b25a4692b5c13447342da59d773421def791e2d259d3f1672d26895266859835599179344334f958432615acaa8eb487c91302b57933c334b33455906795a366bc833d9136a1fe1da67af2cdace0cd0b3344dd1932b21a219ad7aa6053b36c9ace67835ae299a374374d15a4336b3a7e8f832aa3ad22f247c778374669665e4cf1fe05699ebc9daa987c8e08f9764898568599ba68ab20668d12b46eb2a3225e41da698d11badab36b390a27e33c4fc334f934c47c4fc7d0d58f24fcb335427ecc8599f22a4dd2bd73)))))
(br 201
(br 176
(k 8 13 0x8e8365b537427e8f8bfb56d685ed3f17f6ad8d04fcd173429ecaa3a0bfb56b883649f1cec1b5a3562f69fb1a4982e49113a3ac638344cb0af4eccd1a50d59662da579f2664356b698b6b4d906a8d14741f2e6b1a05c9f227e68b9a6686c8cd0c599a7c87d98b3456d24da105cd8b3642d26895a15a0c1b565dc32bfaee8664791710c7344b91b23e5cd33415ec586c9666ea8e08e844922698b296a688dd068b9a634b48d29692244ec0fa409a61225a4735d52ca689721475cc579f2668332c59ba5b46941f2e699a36ac68f20811f44c86b47d07d734cd1b5634b692613a639b25b8fe81656656739619a7dbba6e868a3a0b7a7e6acd10d93e58d5640cb344c70344c6af2d59873c40d15e4b48d20332e696668af25a4790689ad15a37599224cd0890ab344c68d68fb5b43ecdd364ff)
(br 106
(k 6 10 0x933063fd1d59c1f2669a103e5cd3346ea8e1b27faca1ba23a375a95a469c47c2bd672960af3e4738789a249b422e21e2689feb6837a568dd7042546eb5234a6f4c68dd64559)
(br 86
(k 8 12 0x5a51f34420476811d670fa2cc8b13a0cb1eacc91b33ceb0b49592cc564c3820d672d21fe599162bccb3c41e42ca2d2d6a8e2dce716711628e564e73c44fc2a5651ea32ced0418f24fc564a396627e27e5aaca1656644585fd594fce7045966659a26383b2bc98709f0facc85e4ff17961c2ca7fb32459008b9bb24e8b2a36758cc9ba19661ccc91b2d23740b75e4acb561524591b2cc664aca7e6899a2ce5a453c2f2cdace2d2d992602a5b9332c5aca0bf9b56b51f5a4bca8e0c5ade6cc35a6658b51d650d6ad25954f0559e366c715770b2b5ad9ace5b82e24198b594595991d90a93ac2a4cf5e4ed0b99f61d95cc6656559c33d79564d3)
(br 76
(k 6 10 0x1b2b398d034db1342396a39bab28cc86cb4a6346eab21c105c8a934c6c9f2d08364d13fc6847fb621ad24c7f88fa9e187356cd8d5aeeb39537156d)
(k 8 16 0xb497216a3651d1da07c8d109ab2b9a6686895919932ab49ba23e54c3327a8de9da475670e085498ec898b0ed59d710f10b89192cc31d792a40b346c69a9627eb39b2b682e6d482e2e79873527a85c8d96d49d6b48e8345cb0d13ecdd1c11a230ed6adab48da84e9baac81e4b515216a67811a599a2788b49591f20af3ec5b4932a4cd18b0ed59c2fe4b8cf5e428eb495972c0851525b9a22d215e4e8a93345a4b124c1ba5b9f6698c685a8a95b4768344790cb2a4cd31c717141652dc2dac3ad26688c96a11d5a41f2e6aca0f90dd19a18be21da349655b4a905c8c396a6587683c56d2e431a7c96a6982da3e48b165664594b6b0e46ceb05496e6e82d49f08f9d918c3c8b687c9ea4796e6999a2e8b482e5ab3327585c87907d11e2cc8b16d2d27899616d3c47698e27e18e768b69722d23b4b10ed2d4d30f90f22e23e5ab0b6ad23e587165664cd215b1)))))
(br 191
(br 106
(k 7 13 0x5bdcd5651d095634b68574c69a115d32a685d915d724d91471a1362b096766466439acca3a322ae98d5653f059d993fc332ae96d51c0cd7359931aacaee1a10ad6951d0b2b5234a6a4f5574306d29a9342b6ad22ca3cab08b0859a8e0ccb823eab2e682d4578694af2cd470599b2d0ada1597344a96d634f903193f34cdd)
(br 86
(k 7 12 0x2b261c3d5992362764e99a332274cb13b31659c13b2048f1792ce4fbb2698ac9710f56642bcef1961122da564ccbde764d31ce31a6647643b4ac8e26991b11b2ccd15dc19934c664c69a2aca7e34a3060d3235b502dcd31a2cd99f705ad0698d166cd6adab48332ac99a0ccab28f8489693327d96734cdd)
(br 176
(k 8 13 0x16931a2da5a8658589a67883acd085b9f2e68d0b6a1f23323166d44a9f24eb1a0357d413e46846b9a27e4abb25a55d039d772d2d28e48b52cd6d364332bb81b29f86c9f246b1a33212ab48b98e70993653f574724b48234d93ec3e4b4b16b69a23423324387cb7e5741b2578b286c8f96b4ae8fa0684d147c9d97215d1d4409b234227e5dd1f2762ee35ad09b23eb4af284e86c83a1d92e5a50b11c41a25c81d0759723e48d1791c4650759721b40f72365985ca7e68b4215e2dc26c9d13b15e184b93e47d7343e41f2d09b22d21b2aea3e1692e4fb0f92d2c5ada668334870af72cd887587c99a364b305b9a615e669f61a632cb28d095d191342f69b2b386682dc9d0b72ccd962cdd)
(br 76
(k 7 12 0xd93e4a783c4548d9685675b46645993f02ddcd664d902dc59cd9705991996a4dd5746646555d13b6340b3344758d36644e8299b26eab2054b522766886c9f2d086c8e48d4b5e6e8375a94fd5d2ca195574c68342e09b26eab2f68735650689baac8664598698c74fcd11990b72ce9f859c9f166759b20a39b2c8824459cd972d950ff28ecc9baaebb207c9223c4588316b69f25a9a605496e684d3375b1)
(br 216
(k 7 11 0x34cdd02cad0b763d4d30c695d1e4cb2e40f962cd32d447c32c6e9ee1f22d2764631cd0fa13b6ed6d0890b52e4f523cd30f518d704595cd1e4cd07aada16e16e44aca0e2b526e869adab482da66ad2588b5069a7e1a66e834cdd5a48c82bccd3e4a91c42e4b68f10f115e3dccb0ed047d5d3d4b90ed2c41f2c596a698409990b68dd2bc16ee08f51ba35ab69a6b4851c2bcb7594f933485)
(k 8 13 0x59d790b505316a66ab22ba31aacb923c434459c2d5c12da668669a1375690bcb9e0ea15d31ae78a3055f103b4d319a49832c6692631dcf13b28c690dd754a91a10bc9eaa787691d068b42b683e5ad1775b57159c464d48704e6aee1c1364549baccaba1721ab5dd1d0dd2bcd08734cd1ba1ba334397cc368688cd1ba43ab223a6b43283644d99f274f51a13743349d86892a13a7a832cd319a6eb5223abc86c8344d30a97b4dd6d42f26fc2bcff0af2dd9b2ee27e6b446cd16856d5a42748e8cb0c5aba6983b4cb0ed34cb51691cd474166166df8be59c134135cd09d3d4b7574d9099b5216ebb8bb9660b76dd3f1da688644449697045a5a505c90e4dcbc8ca15d364564911a50725c86898b1653ec3e579195cd060ceb057a7e8f86c966ae9ea66834c47c599964e86987b9666885646893e2bc1f23649d1125b8ab334dd76485))))))
(br 176
(br 108
(k 8 13 0x5bd910d0b32bd85b9ab0eb46446b061f20b7734eb62c08d6643e5fd1f418b0fae2b321f261c2f6d0977665a57946acd286647d19116f62da5795ad04d85b8d1234f9734cd0eb27e3324484ece6b32d08578b73e434af29cd3341592253f3421ab2ccda85992a7c93ac681ee5cb3227efc816651b324c8665772bc1911f5c90cc8fa1abea08d6445dda51917341a24689d19433228ed2aee2ee61d3f255d905ecc89664a8bd9831830c5ade5dda572462cc1b32e6b420ca31618b4ee1d12e342b392ab4aba17b47c2d2ae8d119f3e58b1a11962eed28fb16c15e668cb1712e50b0b70345776454709daf660cc58d50689122ba4899ad0966b68b398b167316c898d1832de2ee332c1ace34233eccb161a10b70990e5af2cc2ee60d99322b386648589d2dc664b362dff17c2de2ded79660af1a1764dfb2a1a15759159c28e59b16e58344c315e13a264b33ecdd)
(br 102
(k 8 13 0x77862cb3b5a44ccf0e69956ccc687da8e9f82d4374891c40fae687c9ba4687dada578cc83323eace5bcd11732b21a161c34268af65ca7e30653c59da11734fccf061c4baf2688695b93aaccaee068bfa328ad2dab4a3e1b12f2b885653f2ee27e499a2089172ee98d6642cc24cb7047b565dcaf07516d1f4b916a7caca0d68acb86c685a4b762d6f0eb07596e2bcf727e1652b40fa5cbba235995cc3746186e96e046b32b9966bd8578cc8cc8a3344b75dd3b0b90bd9871f4b69a20664795ccc39fe53c2bad0ade758dd0c39661e45c4cc91e2f2664d15dc342c38c38dd0d12b5955a4cb)
(k 7 14 0x146ae88e88e98d2345747d13f2b4d30658d2594c73446345744fd8d34c2eed895d0ad634c73541ba6882f8b111233c2548715d1c42e45657708d15ab49a215e6e9a607d39c5a4d531c910254568588c6c52158a334c0b339c2b146639aa1d627659c2bcfb34cdd27431a0b49a6c5ada7c88f86590662c5b565344b505cbaa183775ad2e239a0b9684cf2ee688b88b4b5a56868583316b68759a1634f1)))
(k 8 12 0x17b6443346e8d299ec5833579564b485dd591695b53f19931a5b423c5c4d1644c1aa62e21bab4a9e0b75a4564b480b32054b3356d7143769f9772e25a419a59ada6a8344714f916eb69326c85dcd30599ba6686c93217734c2a4cd2b42eec896d3166a8194cd05999a6e82dcdd264316698bc8d33346e95a1776443e56d3166ab4e32260c5b46659161db1594634ac8bba961665e46c8334ad47d530ae99e18b33d4b02ccd515a678ed54da715318315e47d5d0375b32cd656c573))))))
(br 172
(br 188
(br 86
(br 104
(k 8 13 0xcb30c4ecce9ce09b08739c791bd2e5e919f34a2ea768c79650ea4ec4cd676f40395d499ba667c4db3a348484f718217b304ef11b0e73dc1d4b3982075304ef6bccf0f119a1e23357523633c3345bc789ab22c1e21c8705ab21d75236598678fb04d84dbc64ccba8d22eab2834aa60d203f9563494a2e4e76f41e40cf20db7087072ba873a6634b3a60b261c12dcb38f119a0e720c8e99e1323c46696611f2d447ccd46c146ce839c7910a2d4b70c692eb38658b3334f7059c570ea2e466b3e31e3c466a3a0cd2ac9b34c27c1888508c93e30ccb0deb26738a587683a9932cede8c78cf136ce90637a33e26d9d4cc6930577)
(k 8 13 0xbe820cc10694793ac5d4c13b42ca7785d4c13b4cf0cf0eb264167695151d678855c9f0cf18cba982698319a50d20af23c3b247b825c99a9083b4cb0c123a2bccf033d936f48f8304cf07934c64aae081124334690e432466cc114a2423c8e2069305c176433c578304d355c28622a3e93e1d6408b332dc3039161694326698266c9b8a188188455f4c139d710af0eb1322e4d3026ec9b7a1576957d7a420c5799e1261ce618f12666998218626c698cf038bb25f57132495))
(br 206
(k 8 12 0x3240a21665a8d28a53e4d90b30c72540e2598b099e3e4b50f11b2529a28e8d0833caf0cf34c951a52115dcde96a16a0d32645a8fa1ee2d4b304196a679a219e0b77345986f4b50c8b7a15ed090a678fa6485dc5989b06a5a86c8e725413b32daf352352428365af3524a89a60aba034aae996738484cb1361ce0e27c92a699820c08eb08fb0260aba0498b21f5813e4d33246f4d08f91a10c70f2bbbe62ee3e464c9b196ab85dd5d1f2d29b24e870c47a420c11b2598e186c91e1b2529367c80eb1c5d92d40fb70da13b2428c157413e5dcb31f213e3dcba8499365287885589b294c1344cd)
(br 186
(k 6 8 0x34268a3a0f90c1344cd0fafe8688e08304d1774cd0305c1153774d13b4c6b6a0c13b41346a4cd0609da679a20ee9a9304cd3e5cd)
(br 176
(k 6 10 0xf9774b90c723634cd101a24d94a2e25a8e26940b573471474342bd87ccd3236c986d593695dd3341a25a83e4d927452c294618d10f9365b50d104d3e5cd3358d)
(br 96
(k 8 11 0x17f0c66985c9ce328342342e6b0269844c713641668c9ce4a8d7915191124d483ac997943acf29a921435ed28578d91245fda92544d0d93b279431c31dfd191794650d91a6232694e72547541ce6589abe93a14a1a210a1a252a860cb1a2dab264180f2429a2788294329a24c8214cf07f84dafe32bca2e23446842fe65ae2342688cae686789b03532cb88429a2dabb211f20cd08350264d16bc1964189964c0d11c4e0b9ad08cb009da0b912132d7d026ca504f90a68bbada8428428b22cc1e4b905b90a6885283c8a526c5fc3c9720b73ec3c9a23286a4850692941a2bfb8a34a172348497644d734cd)
(k 8 12 0x1533249d012a679e25ca3a0f2324689da19e3f21a23e58d6d40f25c87c9a21723287c85c89226b9a668768c911d08514a769a24c86686686898d6d40af3344d1151f5cd2d40b70ba5989318e6c81b226b9a6d40f9365cd1f4cd2741b25f47d0d92748e92a2fe07d33cd104a93a166302678fa64868836e539b24eb1a0678953c4b90f941a694172538b555cd94747743e43ebfa0f91a27e58d6d46843ad211775c4364f90f9345cd334850bf9a518d342ab88a8d31d6648599a2ae83269088aaba6c8295773451d265c5))))))
(br 202
(br 206
(br 174
(k 6 10 0x1aa4ead2365bd0d19b2e09810b30deaca1bd1e56f3745bceb0c713a063b7ab790a16f374b49af2bc4cbf2b9837ac89a15bc3b2d58485af322685bd59d83060dcb3741366e95e6dd7f)
(br 104
(k 7 12 0x2cac197f3022dec88b7b360f133c1ee34c833e57304296e079244b30bf82cd832fe1cbe655cd904f8a730c0811e4992dcd337454c5a45a42314630228c8513f2d25a8119227b80b75cd7533c39d3f1b72eab498e16f09125d3f091374d30991691c44fc393c4ad01c9c1644595831915fc2de2a63e5f939a418f15cc7e4cd969064dc163d735d4cd)
(k 8 13 0x758d316f19354ccd16f1751370c2b7bf21375bc33c6eae6e49aa2e66c85683c44ead26a83acb493a6c830ceb0791bb604d337409134c15a539e21e2fc9aa0d33c4c91691a13549e9b2ea92a05f4b99666a8b99b24e8336bfa7e1d6618fb33433407934c6c92a0c62cec08792fa4e9860de9cb5cd53216539ba90816a579aa10a079122699aa3360a72bd733653d034ddd32414e4282dca7186389b21260d930c710b5166e09aa4e814c1f657aae6c82bc6c92a1864e9a66e82e62e65d4b7bbe17321dab224af0af1a65b86a97513a2fa3565d5d91ab70c8914a6185788f0579aa598d59365a933334f9)))
(br 176
(k 8 15 0xd91aa1f23246aa860950af13a294f93641a67c8eb3241f2d58b9b326a98609117334cd50d50f9294d93ec5c4b503c5a12cc1b2b28e74fc1733dd651ce678f9344166344f903e5c55fc5bd8317f2de9b84547cb56b98e20d3814a438f172daf6ad7301e2e5b56b9aded28c18c1a6e0f129468ae61f23440134aee99a33233416ec09a60f96adcb22a1f2f69dd0d7ade598b998350c0cd6ac699f215e9099959c19963d732de0f21b25284c9b7605670c7ae660d4329c0a7264568a31e4488e584c8f26c8a185b8ad59cd30691f2594cd3440af32413f27cb3344d907c95e6684f8ad16e2bcd33ecdd0b38112b299a7da6e1672de909992e22fe4d8b396f6a41a66e85947c9711c4ee99a7d839a6cae213a7c96a0b7254528b51b5334183764712b42b4698b299a364dd345af1cd30259c68d6f6958d)
(br 186
(k 7 11 0xbd9571af63dcd382066b5ec1b520488c937435e6eb320cd374d10cd0d3374f97343b4356d79d91aa6eb520edb5e39c8586e9aaa38668cc9bab283747cb9a1f2be8e4b7ab7b82b98669a90beb825682cab99af090ae6de97d7043e4c697d6a4dd0e726e66c306a19d60c94840d2669a26e83443444d3341a2668d3374f97357f)
(br 106
(k 8 12 0x16704aace6c857ae617b64415ec1acedd8b9b4e1965ec3c46889e8d114e598fb5cc0dd6a58d0b28539b2cd86cb5e1a2b9a7ab3b260688b50dd47c374fb73447c4c8b791f2bdc15cc15a0af5bd131a2e0ace15a2fa2fa8f96733c6eb22ab86356718f04fcaf6acc7aceb88d389fb36336b38c7b5231e27ed59a16457b0575af336578102d795e7b84fcaf3341664793f1a939cd960c3dc2b4739a61d927c6e9320b3574356d7bb231ee18e72bd7350c19a1669da7e0f769cc19f23740e747da7306db830661b5e1b2c8b4218e34434ca70f92d431c734b56dc2cc53b4220846d930ad4545753f1ba4c8b781a64794e4086e8a726c27a8a8b895d3366453f1f25a95e0a72cc3453f3c57f)
(br 86
(k 7 11 0xc90cf1a63342fe6e8cd0dd36a705c566481030ceb13d34c7134a3da074ed1cd334694f15c41867586193313269876431867b02664d337434cf125413b6f57f19e1a6334dd054d67714645ed082db8b98658cd1a6b391b0cf55c5cc3256719a34d4320c31c698639224c84f5933c4d1)
(br 76
(k 7 10 0xe712a27ac68fe9a927aae9b227a648ae82695d1f4d10688f217f3dc758579a6428698811c1352ae93a0e72a64081e4c325454c428fb0b396e2cc79344d937415d34c7699210a294ae82dd3f3b4d109f9d62ba3443457f3dc59cbe857ae6186bf9a66ebb211b06e9a2bfb9a0dd64c1ab375935cc1ba688f1ababfb521da34a5fcdd645ed)
(k 8 13 0x3458159c5cda70538fb5cc0d31e268a7a0a5344ed1b5334356668d315e6eacec9819a678579ba1813759147c47c29cd08f133c14e6e95eb3aae19f34e0dd3dc4fc998af3359b5ec06696e73457b5eb28e760c3245a8e683453d0d3374344cd7e4830ae9ba57ae6a1819217cb73448a8689ba2867c8d7991684334738dd2bc59cda9831ce78afe0d59660f95bcfb5cc63432c6ca7ab382d4de9ab23e0b52bcfb5cc3444e8a5057ade685c118d6d56755c336bd86cb066a460c4ecf91b754c356f18bd95e6dd9b59c0d92745a90609566caf5cd4318317318378ce70af0dd25429c9d3e43743ec618ae96a2dee695e19a78b36bf84a8c906c94a324d10951a210b4f4c95742745a89e9a2c680a732c812745ccbf8eb0409660f25b9b2528998eb1ee2bcc93743443747b1a53824f832cb9b26858345672fe6ac5fd3b2ae0d1735733e41a2b39910e696a3457354ccd215c5)))))))
(br 209
(br 161
(k 8 13 0x2ea0342d79a2abaea19131a19ad09a270d7163c67c3e5af067b5e07f95e2dc67b5e7b89fbaecd8be84e93f0ecb3619e6a9eec689f8d1665a75ec35ebd8d78bdb36458608cd1a26186196e16e4fc182618428c12dcd1364374e68a533a19a1b2cd8d57bcc78aea7e57b062662666998f18f069b3e306345a5027a6896e42868982ccb3a6c8ea8b72fa1a26659d31e658cc91d1da15e1a64e8345832b59d0ed06895acebaa2f61b23983659b16c1a26e92e31e1a2cc9a65b8cc8569a21a27747697266869afa8f8cd9d90d319a1a69e87db4268aaebb81d65b8af05a9f22ee658af0f90c1344c325c2765b86c95e7d88f98f0d11eebb9a6d786846ccd0992cead21c327663dab3062eac6afa3523dc6742d2ce8e22d26645d59d47dc9053bce3dc33a5aa3eda83dcb70a723e3dcd32f6d098366d7f)
(br 125
(k 8 11 0x689a92ae2fe9d8b513b06892e8f99a09f5843749906e932d589e85fd3b374c12366c88f827ced27a4743723289b13b3fcdd3042ae4ec146bba3e6885d4c897f47cdd334b70d517f0c10ee77aae352053aee9eb26334d931c1e751c99b3a27a6c86886ab3669c1bab09b2b7827c2fa6aa8e13e192cdade8f86e9b2bf83365b81a25baeec8a3e1815dcef55c06196e6ea3e23e16a734ef51c34466cd3b02b7ae669875c439f230c26d7703c86d1611f4b517f11e60423ebba7e6485bc8f27e669a62ba13633a4aa7a2c2669b21f219a3e83b1571dc30dd302dd215bc6045fd9b55d1d055c8b6645cd216e45fc5fc5fdc31e42dc64b024fc9b374af)
(br 143
(k 8 13 0x6a868a7e2d234c67aa616e3346a868b8a2f65ddd955c1a2274ea8115e53965b8cd2fabb8372d796e33423aeabca5f56f67434c1a2cc808eb6a6096eecb02356c8aae0c12d4ec86eb0205bb5e6084742996e6e8cf34419e488cd2ba30c1a2678b706094619e3544e9a661847018528ae8789a26785788e8533441aa699866e8fa2420b73755d0c11a6116679a220b3a1023442b4778c78ef344c117d37431e68b7a5a5755cc1cc12e518ae0810d12d59b27c18268a3a05b66c5dc2059b25ccb0674d520412a6aa3a2ee33a6c8635151824fcd52d4af0c10dd182688ce8d48cd19d13e474b73448106697d5dd9f0b7a2a16e60813eb7b362eeb4a7e5a9a60b52dc66ccd0ae97127c5f4950c116e1a6669a2b793b30d7f)
(br 206
(br 71
(k 7 13 0x6896e1862d410a5b96134431e7c8c796e538f214a29cc71d735e34c1a6c8a66658d595d0f92baa386c9914ccaf2a609996e27a3c8c72c26c89f95ec1816ae696e584324c989b96e538698a731c3443dc69b221a2b09961f23642247c9a60bb96ad7ac22bac895eb78365c11774842eaee834caf1b2e09f22de61832d6f2ee0cb5bd9b0cd5a4d10af1477ac5b8cd5757f)
(k 8 15 0xb70c995a29ccf0b757415a6796a0a39a6bf867868a8eb992615a15a22cc98cd31c0cd3e4852dc1a222c669822dd5d0cf1163e46683e45b94e6ac7730c5ccba8cdafe0a733c852d55705cccd0d166c8596e31e5fcc34ec2665b82fe4f96e6184ccb716a1a6619362e62dee3863ca516a05e5bb5e1af2dc4f56f0b796eabafe68833c4e96a12a29427c9d30c2d59307c9c94dc4f5730cf55c10a584795bcb729cd90cd1b22542fe9fa4203195e6988e9b20913542bcd326c779f20f95bc3e49b8a50d9605774cc1b2c082fac09a6334dd0d933c3341a51e5611361732dee694e6c9f26180cb3ae9eaee644973361f21f264ccf5cc386b797571c1b2bb864869aeec88c1865ade16f24263cd90d332d775843e43646599e1f21f264ccf11d736bc1a6b99de032c69a8ebbb5e2decd82dcf91bab9afe688344b719a16e2bd3f06390b2dc6699e19a10a1ee34c992dcdd5747d))
(k 7 10 0x68b22ab8beb263326857f06653d0d16455719164e290bfae25f42de6c91b068a7aabb22e28704408649a2678dd1773425bc5bdcd0bbbbadaafeba86c8d323a4f42bc67b8634a7749e865a3a5a87c8364b73745dc6ebba1f25dc3e4830b70d930c9b4f424c65a3a68ac2326326c88689373060d136465adeb08c68c6ac21726a8cb0b08aa2c238b022eec78d5a76bf834d932de06cadec9b221b26045f4bab1e4ed7f7048f)))))
(br 174
(br 206
(br 191
(k 8 12 0x60c354b3183016e4d9b2deb369f85983306990a5b8cd3743066085ddd51d416f7445bceb19b4fcc119b0b31822f9bad4859869992344345d90b312a1344e98212a6e96e1aa34426c648d114434451bb216626c4a816a638ab2cc4d06a9c12cc9d3042cc2f8608d359c2741c8872dcdd78c9905cdcb5dc2cab985bb56d387398d1215947ec4ddab31a4cb66db86683349f374374374c17b43241bc539aa3348108d94b14b2cc60aee19b79c64ad21771af354739669f96a0ea86e96e335af60c3746ad570fb4fd9b26caf)
(br 193
(k 7 11 0x15e599826a8609a22e66c87581ce6095ed797322c1a5365912ee37a3c660ae61b211f0cf2bd915bc3ac78cc15cc5f075ae645baa2de2decd8b7b5e1af5bd910e898d37a6adaf50cb996e0745af5bd910dd0791a24185dc792bd733341d63426794e1a16ac30c33d6570c6bc116d7822daf78caf3426a84c9a13acb30853c61ee4fc609321829981861c9b2d09a23422ca2bc38660872ec84c8338cf2bc99b4a1ed304d537567)
(k 8 13 0xb311e4fc68839c6ea6e6cc6ac9bae65b89b99a0af2cad98344dd6ad670cf0d174c1d6d3aca1cb37475b5615e1cd15e9fb7609d0c92d56916736415eb3982de8754f3bf2465af0f3b5ed3837acd9b20e418e2643ec4fcc73659b0d96adc16856f6442146c93719a336b389f83453f14466c7b977057b369f9ba20766da15bd8d06bc36460b361823abaa19e376b49af2dc304182ea84f96e6ca6ebb86dda705a4713243ac2bdd33053d060aee2ddab5cc38630c1bac8a16d98196d5b5e5cd7759d81)))
(br 191
(k 8 13 0xd35f4c08c0b3627a1b2254364b57358d026e5b8cd7346ada9382cc89eb1a3520dd464e0b220e723ad39831cd5dd8d7648519f2fa6a434c364eb0356f99b2e0a7ec886c8d11193758d05b99f6042ee688e0b021a9734d966435e5f5cd635c517d0699ba0d78a3214f717734cd16341226eb22ec93239a3565bdc13021716ac1b4b388713728611d6f567805656a42e2d4b3e0e709f1322bc3451d854e682acbea862cab39ba8c8b48650669ed0cad58d3adee684e8af09b2ce5f499375c164451c2144dc59bc62fa1669b8be9364c8af1c113d7760108f8fb734d49c1715ab21560d9930427a09939a3e8b2a7a1822bcdd6a4551af33e2e639ab28b4b3ed48e693d634710cc95e3324c8ccaee4fc5dc664c8a2ae68665a91655f4dd704d5)
(k 8 14 0x8fb765ec23eddace0e0aeecc8d7b360b333c33cc8a3ed3ae639a6043ed9b0bb837577705ab27acc826e679aa1aa30260a3e0dd35420c5eda119b2bcc13ed91033c604af4f5af0d7b42332be9817043429d85edab342d983056f0cf3459b6456755c0689eed7868b3ecd82ca2641666882bcb72fa739820dd694d56bc47cd597d0e8b666dcd58eb595a760c015eddbaa73b0666daf33ebdb220e0b4270c33cd166c1af19ecdaca1aa33e6bdc36ad7d03b2d2b5e3a20dd765a56456560d671a91ab2ca0c16bce7033daf39d9b0e1b56cfafa1cd0f71cd52c1fe60b563add96947359960c33cb48911320b3b5618dc31ce344c10d1355915cd43)))
(br 153
(br 206
(k 8 13 0x1a231ec19375d4336c782dd8f06896e7f8c999f31e4f9b231e6583e43e9aa08f63cd92bc3e434aeab0663439c35e43869b4a68b3219677cd799b2056cc1f26359b74d8f50c63c3fc63c9f365370d920570434c694dd20539a6cb3208f9472dcf711f34c47c47c788ff63cc1345915dc0f963ca71a20f934caf0d132c25460a6e3860d97549506e9a610e609a2c8ade18f0665a50d5442bbb1e4f84a87c8956f418e4a8d130469ade6c82de664810c794a6891e2ee2fac796f27ccb0304951a26f4d09ba5a433240869860b324a82ada53457747c374dc86a9021ba1826a92a0d529c334428d5374f92bd67)
(k 7 12 0xd59821a25c4bab060d10af39daf0578e76bd9b0d10f939da702e4659ce33268982c7af62d209f6e4344665cd0cd7644c8689828f8e7b1ebb81b2398579565287b815adeb1e609a20af6bcc79cebd8bb96f35e0af5dcfb64d9104f9962bc0305e35f4cb27c3043825c5c3354af63c32c16e6c8d799647863cd918f18f70ccb27c2646084a8f93746bc70d8f354af64d67))
(br 118
(br 237
(k 8 13 0x66c0d5afacda860d166ccc8e0b1eba8b284c9753ed935cc2cad59770b2b560cc996a3aee478688609865dc66573008730455734d11a91a91c49f66d1f18d3321a11c411f5dd99775b5061965305a93ec27c336d0ae218204fb36d098d34cd150c6ccc78c79a11a1332e8986182664be8664b8b565bdcd11f186d0b361962ea8faee17d63c35e60b42b2b82bf8245c10488f1344990cc8f15c434c789a256834a228873442942de9b9a27d86ace18a55c42fe5dc873454330591)
(k 8 13 0xc9ace1a6326644c17e40c1594d1264182182b2b0623e18166cccaae0d31a237467868b7a8f8568dd3ed750d78b29ab5f59b1712ca5d58f0d49a2c1a86b981731e2d29822ee7daae063cc93057105dc69132609a2a1b222863ec3751f06598e2422ea688d219634c34269a863ec50c710348996ac47d6f11f685c127d9b034982182908638d31ba136302644d09f61a126d43304d15943740693454300ad21cd16bd753428f9826185c4cca3e19a302ea8c0ae2ec847d990555c4665c15d5775fdcd))
(br 237
(k 8 15 0xd966c9eade0cd364738ab8e70f1b266ca7a50d776746bc6cd1f02cccd6acd99b26345bcabb261b263424c6bcdc9b247d995ed610ab839d3f42c8faee064dcb34436423a3a9a1345d52e21cb344364364d1754b8872fc834dd546419b3459d1f9342c9b82b784fc73b2650c21660aaebdb22147674a18ab9751476657b1c314a39d7d15719b5bd9105d59b5bd935cc4fc8d85dcb30cc975236599fe3bc6645d4d12dccd0cd059a7e6e9b219a2ca2ae6a90a1aa1fca39ce19a6c98e1ce09323e68839c9718e11f345a111f5bcd547412e5dd1d0977ac24d9327639cad030cd11de4b84dd752dccd05b8ca0e7336369560892ac1ac9f06aa3a4a86a9664b812e68a3e364a3374c114710a16e21cdd8c914727e49aca0a70aee684f9321bad0a761c151c33ae09997bce184f8204712424b9a22d24784fa7e8f8d934d7f)
(br 230
(br 191
(k 8 13 0x598609aa0f923cd35f42e22445c824c95304d30d3047c7f12626e4844d2940971ac3f9ce16e4992a609a21a609a0e71c495304d54741371667ac9d982688639aa27e13e13e499826995a0bd9362cc34d212e231a16f674c68625945a8c686cb42bd9a23887781897b664584428c1345dd05eda147c45452857a7e70c5940fe60a3a15a368bbaea68b560d166c2ea48ae634ee1adee099a19b3b25f45b827cc30a32dc6b19938218cc094e6082bcf90af07c986344397cc15e7caae6c87f8528c12dc5799a13616e358d90f910e484a734cdd)
(k 8 12 0xd11b239daf60c634356ccaee0d5b4ec6847da76657b07cb022de46c1b2689716ada116f16f72cb8b1a296ccb06b0867c6846ea960f95854760c3365f46847cb06ea9c15bc3046c815e7793f72c39cc097d754f918335e1c15bd9b28635eb09a20a5b4ec187c8e993e26ed3b56ccaeece80689a6e1b4e3425c46855733ad599b5bc5bd8314319b55d7b0eab4a1821a68e834cd10d91a6ea8ea2f6668d21b234acc86cae22486a8ccb3a46426ccfb4a64aeec88b89751a76641a2b79cb2e2c185a97b60434d7d0c097d48436495039da758599454474364af051cd5b3abe9810cd60cef19b0365832faeab3ab79f230219d6acbab066441a2c8b8235e6f4baaf63221a76bd7b13ecc9ba19d754b88cfb221c16ad7d1610d11f2ce91b60423ed3869b2227d995dd73))
(k 8 15 0x5c468839c9517d05690acc8ce86330239c95374055afee582dd6f6bd1f04d8952dc9301cdab5fce7344c10d50739826898e11f2b47785b88f92e3e40c15949364cd10ff16e6e99a09f1deb984991f5fc09717f2dd9b47c12aea90ab79a616719d5bd9b3662ded3847cbe98159c6ac31d3f0cd3bc3651f5ec3446e8e711b1821fe5959d3658378c18d3646890a157344ad18309f64cc10dd9af66438ad7b1ab085bd810b7baa30237435e6c9a2b3b06ce8689610d12b43345a86e91d26e2ccd1305917e483068b3a2de4a93d0c69b28a80c73457b4f456a7e0739aa0bfb565bcc134469a3a18e34cad64c27c664c31a605990a68872d9d19d7b495304dd2641fc2d4d304c84a9829e9b227e30c528d918d11e4fcd33341a64c8224853041cc22cab4847c86984f89930495374af)))))))))
(br 169
(br 188
(br 186
(br 99
(k 7 12 0x34573214344f51ce1a20ca9a2ab815a68b8ab990a11e15a519ea39c62c744dcb3a2743a2264d13b4c16bc1b9754a924229eec8ca83359531a62c33dd52a41ea67b320ad33d216bceb0ed16f0d1304598cc876a42344cf3d41af3fca7bb228e3fc870a53bccb0d7a9e75ca39cec98c99670ca868b7a5686e59d3348eb5e53d69)
(k 8 12 0xb39a764d990d30ed33d210669927c84e91d034c3bccb26c744cf64c3acc9b1a06896290b7a7682a599060852b26e698d704cd1e40fa5a56d23a2ca55c3e460b5e0cb23c898d15a4cd0e683eb7a6782ca3eb7a764eb3b5b11d51ab59c48439ca91a216730459cd319a67b5e32a2a49081da4099e10273b5e14f22c1fe54aceec9d61020f20a33348f1ce548d15a41ce678ec99618227c598cf23a19634c66902cc8604739361da67834ccf19639dc108119e475992a414e438ed19e34d2119b0c11de66c18243b4e658789ce1a732c294e77441a6658e73365a5950c1594d164cad))
(br 206
(br 100
(k 7 11 0x7c9a619a3884e8cd2143a2de9d512a6641ee679a25682cc759fe15a2ae6c83dcad344cf04db7e55c116679d60c72b4d1105b706199a2da1f44e84d99a6c84e8cd05691619e1de7c96af187c9b913615a15a4783e98e67b9a6982cc4089b19e569a24187f8b69b209747cd317734499034cad2a414a2ccad344f1)
(br 190
(k 5 9 0x6982a4cb19e19e0d32b4a92427a84c8cf3e4b50a50dc9525686993a60815a409523e4cd)
(k 8 13 0x45456a3e0792ae254d90c9b9a68ade069069744d10f1204cf068873a6660830c83266669de0f9714dc81a247c99714dcb22068996b7868a3e0cb334ef745d70d30d325c182ec9ce1961a632ca70d798234cc75bc19a1a278cc120c2946e4c14ccef17307c96a2b42b4810d31826390667a8e054932204f10cb0a51827799a1ea6783c8c70b996633c9d83c88b14a33ccb2b4266349d1304182c9977264d11671e518e64dd90cf0d130cf285398edf9b27f88a8a5bc67343451d0a59969980813e4cf0408993e4d32d413a6985699e60830c998f13ac266479a66684c8334c11e41f247466ba21feb2b621e93a2608b49ee569a24380a730cd908e8833647899e1ee1024f87899e69b8619e898618132cc93e3dcb30811e2679a2df869867a360a76dc32c9927434cf155c1a2698cc99a304344664cd4741823e4d30cb335333bd8f)))
(br 201
(br 216
(k 8 13 0x4758f0b899e76833c63b561da11cc10609de27c3b43343c8fa679a60ef31c37aa58cc8fa6781f2539de1da3023e99e6990aab82cad792e1676ac1824bb860769823c8b299125daf08b33246c60b36678648325910d15a4970be96d3242b4ed33c0976bced0d1334c134d1f03fcd130e598778778fa0ef5bc8f0bb92e1da60a3e69a7629615ad781e24cdaf6f43b5d90ed068b5ede9150ed7648b6ac31c1e44599acc814ea39d62cd87068b7a76434453ad228e5bceb0c9454d30d12fa5b45b4668345af3b51f0d12ccc132c31ac786087d0d30cf304ad5f4e7)
(br 236
(k 7 12 0x19e3c468868bae06791f5c4710ef1c533ca93244cc47c2f94e22d470cf1a27f86c8d10cb75c364ff4740cf6bdab2360c76add706895a7fb1a0ab9824e8b8825c609a633c3c4e72a42e23887a88f08139ca97ac34c678658d33c419e54982e095abe86880ab3bc4f936608eb34c28e7586394a10b28e2c91f304cb0cb0b896a2a46490a2360f562cd32b432c0f27a8d616515ad799b47cc133ced)
(br 96
(k 7 12 0x33cb8854b720ad3256d0d133439d7d0d10d13bc345713b439c5b4ef16d2fab8a663aa6e4be8688e75c4f116d10e4c89097111f2ae4d8c599e0549e262d71242dc8458d13ba668344a514b3fc648c0820ccf2b4c75b43441a62ae678d6164790cf0cf1ac8f95a302296ab8cb31ced0abb864ec1de2cdc332c3c4859cebeb8a2fa22a2da56865afa2fa3cb8610b5f4e702ac9b08333ced34601)
(k 8 16 0x12af492111d66433c438474d33bc1a69d8f58148f0cb11b33c3d47799a19e39a474ef2e269b862fa7388e8cf07f99a31cb3344294b681e445966344cd23a19e19e689da2de62c7785c8c979447423a5a8c9144b49bd1e48a8a38d91ce6391e19a34c29427cb31e48a87398edd833d211522046382952111d19a408294cd34487022acab5ed599937aab8294cd0a531cef076b7a4545b44194ab89960a5474c69bd0cd14a32515067baa39adcafa1da1961cede9161b24e833c7d1d66998e38813e6990e1a63d46cb7e10eb386387c9a646d6d04f9a711f32dab332ab93216737a0cf59ccb634d38539e219e0e733cc719acc837a7899619666b0e12114a604cb1da1967383c46694a18e599a2458658c908f1de6693a46c69c3b464bea11f26c8eb7a5a453c23d6f3ac8a8324b518b29c62ced33cd32b5c5))))
(br 171
(k 8 15 0x14a35e6f4cf0953ac8a822a5ab5e6f48b0d90638bbb566599a4e8345bd1d60c96f4cf1f26982e6bbb4e0eb6f47cbca14a3ac6f416a358c78fad799e3c8644cf05c8d133daf0768ea1a266aee63864a2a4281a21da75bea23e52aee3e43651526434e6989d8cd7d4345bd0cd23652859c52d996f46691b073bea18d7d5af0e76f4d333c27c6648d8c59a6679d61928a95ae281da698f922a7783245a9a623a152324ed2146642fab9a362fa59cd32b4cf7643341a269b7a2faec87685a8ad6bc5f45f46451f6bdd90649a60e71f4c76f4cf1af0c96f433dd93ac8a83445399e0b50e214e429a6779f2d881a320dbd067b827e44c8f12ced786f5c528e2da6481a2e293276833daf5f5776442ce6781debb9362ce67906265990cf0b399e6e44556d0d1334386698e75f483073afa4c8689e2c7814b63ca70638f117daf33c18ea384b8c733c1f26994e77822daf17734d1f62cc1)
(k 8 15 0x34e6648a9690d90cd14a325151cd3aa192dcafa1661343e4d11ce19929463c73bca2f81dec3aee5a47918d14a325152140c934c634d945468cccaee4c8b88769a61a6678c69870679ee34d995dc33464a2a2da1e2bead256b8a32266c15ab68cd63c574c91da1a3332f1afa17d5dc990dd98731ede97d3c45a45f4b48cdbde3c8e71a3009821922d21d630e668438c39de6991ef784758f2fa19b406be8594479a6c7a2a11e32c5cc59d8f33dbd1b75a5c30de8c15dcb48f934461c3acb2b1e73b62065bae8e8bb9fe13a6488e8d193abe8b9977069d7333ceb3b5d90d106c93209963e0130436469bb211f3446bc5b4990ed31f0098206791676bb2d3815c8e99e19e3ca36e264ad3441824188a93269a3e0cd18e68813e60906264d33d46dc8e8c1068ace0c76fd8d2da4c9b2e2813268813e609060ed3049934d1f6c51b)))))
(br 184
(br 186
(k 8 11 0x196d7ade39a325871771af2ee61ccb2ae2de33c3b4689a67ab460cb0cb31daf07a8c71ced7b060e73e43d4eb2862fad7b0ea78c38b92d23e41a27f47d1ead48635b107f9ea1a93acb4996c3b6ab3819e649da07698266ccf0ed0b942c6649d34d1f17d0ef61c1a37057d53c2e43bc67992769ea15a75ca38a78998724c6b5ea7b82be9cec5831a7a8768c97341da5c969075f917d0f10b51e23d872ccf185c92d2e085a4cd18d0ed19a08b9631a39a6698e0ff28ede98d0f53b4ad0f50f523c734a519339d7d2a591)
(br 201
(k 7 11 0xe48a92d236459b821ab23cc383fcb334661cd108f3b5af1330c93b43b439c69b96e28689aa0ed72cc147c6ac35439cc12fa1924cd9b47c59ada1877145b4c91871c1654ff19907f98233da93b5670e713e1da32435653860a8e7a8a39ce7783b54b0688ed3d4344d96bc5f4689ce678192688ed43e4b82d2ca96a3441ea649da698e747d8b)
(k 8 14 0x1ea0d12a4644c947c1b26388f9a61af344364c70c934c60bf2418d78d79ea47dcd02e6678b3106f18bbb9a8fb621661cd33d1f69c2b433413ae586c8cd1e48515ae28655670c12ba1165a8b99960c1344b3060c8b2cc3649d30daf068b5e68d773fc5947a87a88f93a39a2ca668e2d686986787930430ee685cccf62ceb18b322b4aba1ab6447c9775b4c90cf1721820cb33ceb2ee649da0d333c30eb78664cf634172de833dc36bdab32c60c3e5cd3167a8316d59836bc60d8739d7d50c5f4654ef1c564419e4597d2da1bf5dd9147c06899ed7b2219e69c635af5cc1af5f4cf66c32476aeea183e4d117d6c46459559d57)))
(br 192
(br 206
(k 8 12 0xb79694cccab761323e50b0b79322de7cba21b21b2348c985dd912e68f96f26461cf906fd77326c887cae6e8a8e3a216f30423ecc9ba4c839cb53e57d0b48d21a21675dcc99b21933646974459c3640c36fd67375cb1732cebb861d6764c993fc2d25687f8ef1ba1fe3bcad61c60cb68e596962d5d0c3aee10e13b5dd1f5cc306e59935b461d6774464c0ef5cce7a321a2b695a0c126c36519275ad0f9077196196d198661d7d1cb1875dc3c5690ef0ef5dc5d4ec8b790e5984c9cd1e28fae618742c0cf765ab5cd67654c9)
(k 8 14 0xc796d17d644364678bb8bb9321915ddcd34d1f0575876443fc3451f5ccb30dba3e36e7a8c38c6b2a6c8332df995704c6b760c79a66dd1f6c56719f17d22ab68beb2219567cc7ace1da2faaeb16ab82fa8fad23821a334c34c3b4c15944756947d910d5b8a1a63324f863c789a639ca90e714f1da69b922451f166b68be8c39da2fa3b5ed069b225f56d0c3afab4b1629e61c5b4c909f19e29e6c60d0cb1a633c1826594a324872aec786659130e768c39feb3b262fa2fac896d0c3b9632aec8f691d2fac896d0c11d63e4475912dae99662fa2fa5b41a334d7d6459347c1b964cd30c7b2211f6ad7d4cc2e6cf98f6c40d32a46895a119644dd654374375b91f214f1fe6ebb21fec9b0eb38a78a79d93ac5b46e9f21873b45f4a59873d45f51f17d39d9362d75))
(br 180
(br 201
(k 7 12 0x8f863c47b3a47d3319d1666880ef6b4b2b3a165674a761c33ae29ad4cc67447c2def48c9675ad0ff192b29a2c8834c6c8cb65423ab7b0e23e32405293eee996c7a66b389999516a644eb847d9d2da648704b52cabeb162ea196638e705bcf51cebe98f7045bc3622da569a6be833cd30d698273aea8f86498f59c0e77057d62d4f)
(br 186
(k 7 13 0x61c0a7344b3286d8b0618f29c33aca966a383458329e14730664b0e2da11edc8b39d95f45b4b3b5a999ea18718723d470b6b1e1d363d674cccb05b48f0cf2cd4708f07c91e9998363c62d7d39c374664cd0a935a29e4cc818046b417d316e095a1826e8568dd8044705a99e3d83fcc30d34cc68b3258831e99b820c133c63cd319ad6899b32dca3e19163c322c79a207a8e76bcc8b1ea785ccff18b322c7b2a1912cc192c8b3a0e75f58b61d65)
(br 141
(k 5 7 0x31e6996a064a3e3d5c5344344638d307a9a231e69bf24186c86758f5951d)
(k 8 15 0x6dd73644664caaee0f522c75b061953fc19a6e8710cd1e256b8a5286543747f9956455d0da99a274334d48e2d68c18d31996e423ec89836b56d32433ea78ca96a0d368c6d0c1b4661cf1069a3e1827a8c19cec5afa0fc9b76557730e064b6ed6899899aeebe8a39a3054c020c16e5994cd8f5b46544cd7d1c30e1a666556f0d33fe3dccd83ac7ba66e1b7ec7863d330f15bc6d5cb336c3ace16f1653443c63c5c968d8f0325cf454638850f73b21a243bc60689ee34d6f3c48eb2a14e0a751cff16f47414e428cb1aa78b0eb9861d6513363c4cd4708e9333e61a27b8d35bc0b3344f75cc3fca389511d595871f917330edb861dad4cc517a463c1e2c382b58f4cdc50d10d218714cdf9b21a2568d56b4464dd82670095ac7b2a408ae8569a21a6305f91ad32a0ff61d656dc15ab79e264b221336e46fc8fb8a37e47d7d0b299e3bc2d4ae8569a28f9920f93465a8b29a214a3442ace74cd8f62d9d))))
(br 144
(br 200
(k 7 11 0xcc9ed35a1a6e2ada2de15d3551f0c6b7a6bccb1af39d7d0992e60649feec8c19876bd650e8aee1a337ee8b7ab685bd77054986d7aface819918c528e733d7d034ccf182beb7a5dd570b395232a2fa4c8b29928c84783757d39c17d30dab68c37595064acec3b72192192689a305b4c1264649dacc8dc8dc8b3b966e8b79d60dd654c3b5ed4aea1ab5d41a664864aca5d4d11d935210211f33cc90699364cb3276832c599fe0cb3fd7561d93)
(k 8 14 0xca992ceae60f559cb79b10cf1f26a839dab3065bcc1032daf59c655736757d060afa2ba6fd9d08764d6d0b7afa3162fad8834cbe9ea32d870dd654a91f21d12fad88b9b2a68c1ea7685af38182548f90c31aab998b5f462c7459b2fa5cc744f53b5cd0beb46196ca8ed1ec3fc1fe33dab1935bccb325750ceae630e55cceace3060ff474c199361c63c6887fb0eb98ceb16b2831daf0d311f5cc47c65ace61868b4639a0d134cdd6541825dc32ceb32ab3831c851eac59daba8be9a319318f634b29a20c5b26d89750c5b265d4c9193264ed5b599))
(k 8 12 0xc9183654674b398b61c0eb1a66dcc35cc30c99acebe835264860afab982cace992c5aba2ce1bab9864cad09118234cdd344196d18739d618f1dc739a630668c34d955cc6556730c63c7b9674cd7517d3462ca688be86097737ac797518f136c9a66316aeada1a26b43043459d37467430ece9baa38d79933fcc782a59506598f6544eb3a1a28e80d159cad0d16c58f0d13fcdd5d43a2689990ff3ac3a26899935ade84cce8b32332d68c19ad0ccb3ae89a2bb847dad0c17a460dc5060b8a528ff64d6d16f18333c654b29ba33a5b4b98d7947594c90d79832e6a18de9af674ff5743742bacc93a19206791e648659ba698c72a4254c19a30658e750d4f0cb1ce99839d43574c15f591))))))
(br 157
(br 176
(br 202
(br 105
(k 7 13 0x19913d764688c78cca8ed683c5ad1ad1a2cead20c90af0af6edd316f50daf07ba8664da511964431614e345935dc0ad34464c0a3861a2c5bc2b7ad24b86885b9b20af574c90b48bb9022c4324ad344970ad1a213212a5796a44a7e029c79274b5029d8f2d434453962408588c6862d672e65fdb31813562cec6b1e5a9263021b22753d19a649f216a2b416a6c94e7582c49f16f08127ca71472bc1ee29c7916f50c1026e4d92323e8fb2dcdd)
(k 8 13 0x102186324f91e20b4b16458a30d7adee199a19a3e475868ace1d6c087c8eb02bcd937475b5e0d96b468b260cd15d365c31a2d0ade1e21f2668d79b241219abc93a0fb6bcb286bc893347895ebbb560d91921693bc3e8bb9361365a8b4aba6695e02bd73335690739a20fa6a9b22fe3ecb99925981a2b499a0b35742ceec9a26c96e9f8d28166b9b2631e31ed2857b5ebba7a2e6c684b93f0b989228cb35741325b8c7986324eb0da9120ad20430cf97e4364ae82bcd9173595b50f97348d0e68fa2b5a53359907c86a8dd3242d4cd2bc39c29c9f0b1324574cd06bcb3ae69f8d59b117328d770439066845bd8b5a4d12dc2d2b98b9ade3323457732cf7))
(br 208
(br 104
(k 7 13 0x1667e4c686c99927e0890b3595ab1466084b8a31622dcd35fc39c3055d0c968d7b06c8c118f34dab18f3dc304c78c966577060aba4742942947107cc124699abc82cccc9b23dc0b36bd7f2ee5e4c14dc574b282ba46982724b9192072182468d49655b4d96442dce18619f6196738254bf91a31e6e8bf8ce90e2fe21dbb1925e5f334c6447545b8e762c32502b1e7b85ecc12da57463c5b87d96666a7e3aa16d334d966569)
(k 8 12 0x19d6c4891ba66827c3344c90257829440b5a3e427466b32599b20af0bf936608b489d1825c9f219a1023e4b90bb97f274c16b41af6acc9aee09b6957f664d30bfb620e73463ed7f1a6f98f48254d96b468c2fed7b627cb561af5dc5b4d39ab5fc2fe6cb460d31823357f2eed8b326183ba7359907d9a57343eddd3e4cd09d1921693e4cd6757904fdc30c91ab364fb06cb564fdcb0d96356f1af0d968d770dd1ce0d924dab0791ce7baf60649826e81de4e822c4c89a39c953046e9a61823bc6e99a2d2374182b685b9ba4f829cc11ba4a86bdab2ccd962d5d))
(br 199
(k 7 11 0x1733861c33e5e11916ac3565cd7f1ab5dd990699f20c13e5dd0cc9323246bc618b33e5c50ceb5235e5ccf974464c7c9696b430408b6ac365994dcb306e97727ec882dec5b8ab49a6df9a216e04792e6a8c5943364af196286356c58cb34417f6bdab30da30d31a21691f2e28f29b11996d5dd1770cfaeeb98304d1068b627cb5ee699a0cc9967583047cb86698c9878aee23ad79693459d0b99af3e46ad9363579)
(br 187
(k 8 13 0x3561a2e69db3642bccd3ec1829e83ecc16ada30c599abc832cd3025d1f05aa3e4e9a67783ed211f20ef166ae9361f6408ae87f2d4af05a9db23c658af3dc3dc15e519733641f2e6868b166994e6488c9b90b915d36416a6c89216a3456920466442c9fb565bc332d596f18b23abc8920ccaba6cb924c88f88315e12a2050b324b70579f60fb2bda306599abc875468b2233a694204af62c1ee5187798227aea8ae9b2cc8cc8909993bc0b53ecbc95e7cb7219d34ac9868b22e89921ee1b28f8aeade4fc23acc991193316b78c89d14fcd10519a21a2608c99c52ba5e4d3254b775c62c2bdaf0cd0b330435a16ecc9020a762cef34cfb0d1999675791a50bcb16665af574674cc9690b70a33dc6083258b34d910a31af34d7334547)
(k 8 11 0x1af30232668c644fb5cc344b996f0b78ef3ec689f21733459362c18b304699a21b2132608c89a67dafe16f3dc3161265a8b13e462cc13bc2f2758bcb266585fcb99fe5986c8d109f9a63650b1913266e4d69625bb4e1ba2fe6486a56f1915fc3247b8c8a7e326ccae61862cc7393707f91a326b6b22df9a21472d43253f1ba0b53e44f4b31ba6c83245986495e9f8dd0b515e7c99a27e1a2d79731992dec086eafe0c93e41cea38c916ed7b160b73c6d986b57f3fd93304fb03e58b1b93ba5ecccb266681febdb5e64d9d5e565)))))
(br 171
(br 192
(k 8 12 0x2ce4f9b267412a0fb1ccb387d9464c9b2784af05ba6e16f2dc2de5b8de39c5904f9b21b2378e71ac2dcb78ef0e7172579f61a11cd2da6c8ce97708d685791f268bc215e09d5e45916f1de3422e4af3ec1de6183456f2dc6b73cc10674f909d3043e4475e413e758714d93745e46e96d0b5192ce9f23e82dd6f0b7b3e778324f92bcfb06f0d117d119684dd1d6372694f927c2e4538dd2bd6734c33a7c84f49938a6c83649f3ac0d16849f15e09d5e45909f1a235829cef0d92bcfb30599)
(k 8 12 0x18b3657b057ace1f2bf832abf9a62ba57b16b28675b95f472417f3eda53e56d06aafa0af5b4595d93245743056d3640e72a57d6e59103b439cfb3057d19d0c7ba61de2946893660adacc82da609a6364362be8c78529521ba7cada618608698c15b4d10618699f60e73eca90d318f304d15b41a67dafac88698d91650e714ab698606849b3056d345994640c1344b704e8c12dc27432cc139c3666983adab2dc34ce71bd7f1ab1821823ac6f0d117c1a6e186c94a1826894eb78608d126e39c3b239ceb1a11e30ee2c85389350cc11a53e4d327c0d129c14ee1849b5e1ced29f269813a539a616f14e69b160529a234c730d31ce4e906609de1d9014e3eb86319f26983c8e184a94a23aec9322ba609b20c1364e72bd79))
(br 174
(br 206
(k 8 13 0x1d166cca859cc58cdaf660b421657641a24c842d7b2eeecb4218b3a2cd8c398b6845ecb9b2ad49921a63362ced09ba34466c13759cc1684a90274d3264264d16642f66186fcd5b8a68577325810cd18b304354668f219a3fc5ed471470af3542a4cd057b5a594c18046906896e06896eb7b361a215e6ab5a0c599af38c5b76ca90218b5bc1024186e95e62d7706fc8516f78c5ddb720c374af0e18d15bd8b6543fc2d4830b52bcc5aca64866862dcb0d124cc10dd8c59ea3fcc118b334790d10688ea27e2e99a1ba3fc4e982548548bd8c5aeee98bd866aee4d881325a15a418717340ec0992bb8688853c62bc8a83fc9915e60b360df9824559b0d13ae13a334345d7324a3aeee881a4334c920c2ee8f93219a57aca09b13a698204d3324136698ef33433433577166304d168579)
(k 7 11 0x3245bcbd96d364684354ec9920d5654305a1365910d50d09b2598be8b38345af5bc32469cd95eda1304192b79d6d48ca99f1a132215ecd834260b7a3dd9f5ec0df9e33057b685670d0b22352ca8ca8e18609b1345a162d6f0704c88e0b9e60b42c3ad20dfb0ed087593219b30ed0b8a0759fe342cface5bdb105bc26b861e473afa19f5bc67c67d871dc33f009a71911bf61dd95eda130579))
(br 179
(br 191
(k 8 12 0x60861c7d9826e8579aa16e2443759536430e4f86c8608ec9b2bc92e1af1ba608cd0b2b5e35ebc9b25b8342bcade06f286608e6618bc8bc93223a608c39aa23a6e95ed580af214608f15e59b35e09729c30c5b8d59bf0de57be62d237abcb66c3af61866fc0d961cb719649830c5bc06b78c38609ba32a23a26587364a73ac07591ed585a87d95edf9261822041f6b49795f42d25e4812bc32a688950688ae5a878d9b07dad25e457204b75bc16580d7731e0b51bc498588b52049f0951022f21babe84fdf3644991b132ac596e0b4bda4a8f18bb9324084fd952d4af47c322d58cfb663360eed5901b7633a132f68bcb620d15a4345792148117d3562f2cd8d5a8613ed9b3ed086548f0f92d4af1693026cc61c4983b80d8b29cd3)
(br 206
(k 8 13 0x669921f2325a11bf1fb37ec3b323421ba325a9187356ccafa03459b2a4374c96a4205995b4344df87f8dfb321ba345a161c356c8868b42ca8342c39ba354342c399534d7d0890684d370c68b1ab6a321a162c35469afa3165dc29c598c3345bf0c11aa2fa684d317d342618c782058b684d16c470c6b4e1afa3e675c3e462c78c32e1b3615eda83fdb938a0af3dccd878b86c7b7e1ba30c2bc290dd6c468b42c38bd86c4e2baecd8528699a2c582a47c9ba1f2316d98b7192698348c92de68b6a30e5dcc5b7e0dd1b3334d1685955a4186648684c10bbb3e0f9654bb96a649a6064afa27cc89f60f9216d0b0e1920b734c870c96fd953743243c44d23a5dc1ba3e4d3654d160430423ac68f1334648668c10c1264182568cb0f91824cbc618d3347c95e0c142da109089509f2a4ad3c4d31a10669023fd7331a182182658c309f2ccf134579)
(k 7 11 0x2de63c362c88d5b320c134c6ab52be8c6827cd16fc2b4d08b7b22ca830cdd1aa0d8b42b79a6bea3237e2fa9e86899518730461db168435ac397d06b5af2bd955bd6904548f34c68834c771f21a127c57b9e2def186897d1db009821955bc684ff16f3560f970c6890e0af70dbf63dc503e4b90b5264569a61a67cc3e5a50f2f786686fd8f34dc30b31f268b6208e94e2fa4fb3e0c1334ff76579)))
(br 178
(br 206
(k 8 12 0x15a6086099a39623c2b53f0429523a6d284299aec9921f20fa334c96840995ccdf9a20ff5ccfb0f90688ad51cbe93219a0d32b4669364dcc961d99011e64823587305210dd05734c478e72a430e3547f98268b221872a46486e9a20dd61c7f982d085cc6fd773ec62c354af61d994640f970c3e4793742bcd50c96543247c8548f961cb506a98205a8e6608c934c2a4cd3ec0a2be8668a9342144b708f324c30ff11e0c93dc66b6e192c586e8f704d1bb2346e826c8d3fcc108d10a304cd684d15a423ac38688bfbca1a215df35ed79)
(br 201
(k 8 13 0x34a23ac3bb25b4304ecb1615a62c304d881feb9b62e9adacc8304ed0d5187764d90bb9f618b734d6b0edc861c7dae61dabbb32c881821827dafe1a2c5b420ec95ad687dada1a2c5b320ff3042fe5dcd311d2fa609f6057b5ea38ff2da2da6e85bcb7475876451903751f316c3862c5f5b71916b5872d419a8f860966342c59a219262cbb9731d50ad6b46b46b60534c35e3e5bb192c3afe7dad21871871daec97b62c2da4647c93227e1dac38649a60fb6443ecdfb5e23ac39320c6a3e3ecd32b5d90b49af1a13ecd36c44f43ec3b0734fc25c698fb28cc15fd810304e99a2774cd0a918215266afa1d60ad344c13b437ec586fc8ea3e1823a6699debb8be9d323a17d26c8ec1e2fac8ae6cc8668debb237a7ccc15ed79)
(k 8 13 0x5dc02bdaf305915bcbb9f615a6840ff2b46aadec8b2a07db5e1ad6bd95316b7ad21995dd790d10f69524c86998716d3ecc1054932152568d50a92bc192694fb0d0a3ac3982c88362182f49f67c8634d31828c8344cd1da1b28ebb223a23a325d90fb31a5f519645211871a92da474fb13f11d3048c8b68c13e5ed16d076b760ff66df309fb36645b36a5b103aa69b768f8c39ab1a6c58d5bc61ab0e08eb3046b64461dbb6cc16ed98304d16849e847c62ddd23ac388e9f66e84d8b535276be6ecb021a6060a7ad08d0986d8816e694648c5966519820b7474475910d2bd2c58649b1684d33ec316cd8d8b4235ac8b0eb4828c0d1304a30debb269b1617d1bdab26c0a362cc14dc34c8e84288e95aec8474d30cd2bdb100ad764d362c345ab26c9b982e0861c57bb20d09a24d8b53057b5e57f)))
(k 8 11 0x68cdc8bcb1e1f61f268b5a35a19a548649a2ca8bd97d0d15dde30d118707db5ab999a0a73743dcd11045ecb9906db83bc6a8950b33e4b50d518734ca72bc324668c39f61923226e94e19a1fe609a2d08bd8335a1674be85f57917903549d15ad6b22c394e17932ae78d308fb5a0ce9022c5ad644bcb0e5a822ccd05b99ac3861c7c8e7684c10b9a3e27a479a668b260d33ec35a5a95e1876b45dcd69a27885b8d307cb0e1a67d94e0d332c61d7b0e21e2335b10cd6742cc7c8e7304d16857f))))))
(br 178
(br 188
(br 118
(k 8 14 0x6986490a1a64c832c8d98e0d1684cd1e70b11922a5a110613e4c9a6d88648a918f2fed8864890826da119254b624c807f1e5d92a41e4cb0a90a79524785489927cd32b4242deaea758194d31720d32a4ad02ea439fe2ae4f91f484cb032824c9f26c569a613e2e4cd05d4ff22c5fc3498e1327a43493e6586987785399b27ccb18dd90558b93340991949f0c60ca13e269360a920cad34c1320e68f22cb424f996e18aeb0218f264c588058b132bf97504c8ca13227c850499722645491ad089b8c5aae50d770235bd3fa338ab96d1756f4feba628e4db266898216a3245486659301a4572a51b0a934c0ec9528d8d364e012b43441a2c99063421523422a47970c3fac99a300868864cad2a414b5ecbe882d085c8ad19334423ec994379c50dab62c1726894320dd93045dcdb860868b7a15a1754320c2e43445c9521922e42e4a9174899af685b1090b261ab18254b5e0638fa372324ad2a5bd5d4cf)
(br 102
(k 8 17 0xb9136329523420b922c7da8e3fc8d045972172ee99d0f2972268652144840d212e33c7134ca92b4172b084284d89f0ec52ca33ac2a46584f95a69832428d472e4ef0b918213e698348f91727789ae18609c111d09f76461b323420ad075d905b95a8eae22c20855759d36433c26c9f0cf0e206526c5c98216e27c26ccf2b4a934c7905487110ad88bf9432b47741eaee9cd63d750f9052d8f34ccf07faee296c79d60cf0a93bc0cf34cae8fa388856c41528e96d2b43e5757d41521c442b622e21e45495a1f263d757043b07b9991a6a18152679a6a783d4f951da70678be98f60d4b05499ea78c7845b2608b7645d4f962d4728c8f046ac20b320cc5975214674b09b2898bf8ff1465a428c63d7311d0ce3dc1458f05693e3dcff28ebb8d38a3684675692cc05c8faee9751243882c45a94734c5d4d88ba851162ee99d2dc853e40b32e49f05c90a23e53c671364dcb70ae97216e55a8e3425d4ff304d1)
(br 86
(k 8 14 0x2a414f22c3c9d66583c99e0952e20f26796a6986f575106054afa639ce0b51de31851c95152738908a95b41a59d2fa6781a5472da5f41ce5b4ceb1e33aa3846495152be906152152ceaea6998205c842b3a16a30dbd25416ac999d31e6c44781d8a318c33c852a40a7b1654bb25b5713ac09b20c4c92a2fa182b38b509726c31e6757515e6795201d0af0eb19e2b952ec96d5c4d332428e6984d8b53dcb48214791670c92d4519ee678324b507fb565d44598e5982e4126b897563c2a4ff6f4744804419751a59d304d1)
(br 142
(k 6 10 0x3e91b2ea2c45c823ce69752a4376c79d92ea4286c4abb665f4b885c88f63cb534c0b93423290a0538ba214a902cdbf07cafed996e63c99674d9063c9967418f2d4f934c33c59cb331cd1)
(br 182
(k 7 10 0x24220c39c990429a616a214e780409332ca91a11ce9082fe4cb426887f82e58f39c684d18048d06490a1ce106264d32d42d4678685711f2648215a13447d0b38a38e766451c73ae2608d09a246b621b21ce3646490a1f22641f273b6e5a834231ca917f31e4c9b20d334e549921b7342428993447d0549b21ce6086089936e1a60992acc1684d12359d)
(br 190
(k 5 8 0x192d882d43c9a60e696a4c9ce1d92d43166844c9a64a89a6085a8cf1ea0f9734c90c96747d)
(br 174
(k 8 13 0x4a88d06509a688698650cf734c90b322a7342684a8d1234990318e71942d4f50d91572fe69868428dcd34d810b93a2264d09ce4a8d79e51e92dca385c8996843fca39cd0b71fed4851cbb932d29a12541d62dc991a13ca5a48504cb4a4abb2268a38ff09a1e92dc7f84cb42049685d91870d12dc344ff195cd0b3b323566cd911711e92dc7f9a17343fe010a382a557684830b89b2578a39330a92a469821721a64c8684d31a139c15e1326992a4687585c96e51cd089a608a39a10b30f733c7d03fc265e51944a982469a209934219b33dcd34c39ad08fa64b620319a63427384c84c90a1324a89a19e1326991a6082645a8e21a654822af48a91a4d08454d0b9a4c8fa09927c264659520c168495234d9033c60b9ae88990678fa0cf3641564f98246b4268859c8f04a99ee684c8f490a0cf6f4645a17347d3259d)
(k 6 10 0x6784c95204c96e30ceb0a933d213326c84c8698791ce54865826ccf3fc134ab48439ce8899664c10992d216a5987b99e1461261a412632c791520ada13fc264ab304d1))))))))
(br 180
(br 161
(br 190
(k 5 7 0x7caee5bc6857f06ab165bc3523558b5fd5d16f3521a119257afe7d8cd870dbf62d4f)
(k 8 14 0x35e60c2ba34aa7b16a58bfbb62f629e70c34c7b9a2c589e8dd5fc1baa797f6cc79ccd9db0bfb7ebd84f46a99d3458b24da10b117f162db8ceb420ad1e4684c10bb9962cccd0dd1d60d627cb799a61b6219b5ec366db8cd95ebf81d659b22c1aba1ba15e6c86199a7d83523c9a23ac6c8b99a537666b2a7f85797b2fe33ac58d797b0f75fc5fc374458d353d8b66c19a289710d12b40b36455d1f660857858b6ed8b061a2152dc8baae215d3742ea669a2589fe19d3d45dc83073116578668589baba85fd5d32a1ba22d4f62db30d10b7b16ae8bf8fb32a5759d2ea068b3a4f57f6c5a12dc1cb2dcdfb3a1bf675ed18b0d98c3255911b41aa342674674d0bda2e86d57434cfb4f405ccbf9837a5b13dad2b224f46c44582a4d31a25b8bf98b6fd9d2b41c4d29dd2ba1f22a45bcc30b79527d826d735759d334152bb85cc3c97f1832fe9faba53c6890a1776756f374c9))
(br 206
(k 8 11 0xdf98f3265ec1ba2d468b0ec887d8b50c3975345930d9b7abdafe2ea3222bc344344dd19abab0e0d15d59518706099aba9f6b98bd86cd776443ec3451f1ee1f6bd8688fb16a3ddb35fc3e419a8fb0e1b37a464aba0288c9645b72ea6885587f9660c9335750ff2bcfb5cd3f01a2df9f6575772f618f2ccae85ddaf3ed730df99263d8b52c1f65791d1a10c7952648d0b26c88d09bf0b504d6845ed1d66d7f0e78e79fe3259b11d1de47d8f5cc0bd9a2d096e3865dcdf97b3246558f62d6f)
(k 8 13 0x177306c886fc70d8f53d8b0bb98364447c7dae6d88c79af0cd47c3fcfb1870d691d61c34c685873ed6f6445bd8b08e9a661c39c4f8754d69a64a829cdd2a4334d147c366c397d3ec5f42fa685d56cd8b53d9319530e0dd19aa3a3e0c16bcc39f6644c5874c7bb5e3227d8d999163c334d998f1d535a63d1f1f6c981915c4e095a375b331ec5a9eba85a8644af57427ad08375875d4d10d9b427d8c180c92cdb3644cd9872d4374ae9873442ea685473ed3f18b06a9f60d52bcc31a1344316688374af3ee0713430e7048f89e8d92cc7d95e1a53258b2d41f66083ecdd6c51d5bc18f3ddb30e1b7e1261eca3b662de1f234c2bd1b6fd933ec192b785b9ee1925f439c688d5685bf035b7e3ddb30ad1b73ce498e194e0dd344f763d8b53d7f)))
(br 184
(br 124
(k 8 14 0x2e4d31b21826882e4d31b21b26896e14f21434c608609a24ab4232a53c39c50ca7987794ba9a63642d46c8c13458f0b998b0d31a2b092ac682e4325b11f41a5316a38d4b1eb08c12d414731e5a8fa6aada0c93643043659530c1b1214d31b232630664db1332609a21b2326609f69e868821caf3ec344c12867943eca18c16d431aa78d13d43ec68b421f630c1f4429a21721821823887ab4a68b665b8d28578ef17215e598598b96cc1527d83e986d0b9a11372c61d3f0a918653da15b4c90b3b0e2da0af2cdc3226618c69b11872dc648c683d48f6c609352a78304cc9a62cc1f47a88516d6a4cc96e68b1e0e2694047b0ec5a9e1b26885b9f6e687d85fd8762d6d51ccd)
(br 108
(k 8 12 0x2feae94e12a27a2559518b61cb506512aa78468cd344316cc864cb53ec59c5799316f16f6bda9332ca84a9996340c3174349721a93448d0598d16a4b55b4234e68468ca39a3e853c895b4cd58418b038a8641aba5b45d0890e24f442a3a0b39431f65c8cb27c286ae92a3422863ec831670b74f51d3448d3047ec16a59a8e16a7f82f6a1aba5b41f4cd06199a17b50d5d0ada11a131e19e304950bf9f6574b30ae92a63b1611a050d5d2ccb515d2e47d03fd432aeae850d5d4f4952bcd5)
(br 100
(br 212
(k 7 10 0xc5b4e36235462c62c6d3054307d0eb1d92d46d5fd5d0609aa58437a368de8fad8ada0a933c7581b4710aa2a459c3c93f854c116d0c9ace574b6bc63ca2861a236b06e6b620f56f41a6152758fae6aea76860864db107d5d4a935a362ae864db15b4cd)
(k 8 17 0x2e65fc0b762ca9054b5ef9b2a1a216733c30ca79d654b6a3260c21e4608e2d6827e5b9931f647ca1afe35ab9823e5690a1527ab160d30c09a6678d08d58cf62cc11c415a26ceb02158b21c4d99e54b6a0c10e454b22768d08254dfb163683b40da4a90a54b22ae8e682b5cd0c16d4710328ad734a93341676041dad0982388b39917e53d0326a39a6389a518b6f49e8609b10c1584605575b46940fb5ccc58e2316316a7952e696d33419164c8331611f734c58c5943215d919313f50d0a8d69910ad735d930464cb6b620f562c0ecb16e6952da81f4a939ac8aea76b7234a6f42c2d299a2ae5d4304d6b22768608d55741aa305f94f430e6a81f4fb30eb08cd9b5059d9b2e6e9b2661db15b599))
(br 92
(k 8 14 0x19a29c334764de99e19a60a9e19a7d8316458b6ace3354f0cd3ec06091a6a9160c1355671bda104f5af6c43ec3054f6cc1d63eccd0b691a334c17a4b702dd6d30453c7d99aa38b68668355d431c6595a10e3d47f47a9a547c5b50e99a32cc13b42dc304d50cd0b6926608474c155c5b5930c70ad3045b4cd5846d4b3866ac25b5b134464c3043358d2dab0b0e1820ad19a60866b42498334c12dc5b466a8e7d8c5835ad99477659157433411f64c833165d4c13b5990a90fb64c08531cd108e9a2698735752c266a7e199354b08334ed5d41dac18deb1e64db133c6cc619d60a18b32540e4855743ec9e8bfaba134b68ba07d92a6984dcd098f24c1e424c4d2dcd127a18f1a2438c35b43165989b86996e51d7f5748d15d14714f08d27c933447d99a13d22433c6591a04522432c8d21c0cf50ccb30ced305a9)
(k 8 14 0x3b4cb2c4eb0b10c3354214d134c3544f4b698730c7d877877b7226c27e8f99e32ced0f52ae5d41b56d064d67684c5a7a0ab2351d344c100d16d561234d2b5a634362216658af30c68ada6682b4d307fa3a15a59c5bada60823cc092e14f2b4eb064c832ea56a7e15a6082b4d318208729c4d8ad24c15a31c1b48f1140ad21c8f2348533ced18d1570fb64ded0c9bda608b6b620c88ff2b58d0c1a9e3b2c5b9aba99a0ba9a21fe254c147455ca1b7a1822eac6855cc15759106693633c2bc1a2368af0d126c67c026087a8345bd10a59b62b6b321da0c73442dac999a0b534c679da39a3b45d0e696d3b4856c42f69f98118f6c406796ec5aba18f2356d16d3340da7a9daa1868851c688cb0cc194cd26c2ba688cd4dd7f0669f61ea5b4ed64cc10679d91821eade9da03b53f1f41085d3b2305cd335756a4a9)))))
(br 192
(br 186
(k 7 12 0x519928c860834c7d15a68a3a0c91f60fb34d676c41f23258b61c0a92b4c11f2a7afa0be95a54859c53cbe8b794f316e69a639a67952dc99905489f9a2e6b527683e5871b93520c9b16dc95a19234cfb119344464d4b823e5cd0e69f232c688c91223046c462dcd2a5dd1193323e430e53c53c5d15a608c594f34ca95f4dd)
(br 176
(k 7 12 0xc386c9f60996646c8f93443743043058334427e688dd6642da6a4c19a25c83e8dd3e4374375f50dd1b2858d7867aee9b847cd89a22cecaaae08f93268a7ed996e07d9b29e861dab030ed29f2e5b16b68344b3057b0e53d8b0c13ecdd51c0a79ba4a8374c1344991870f732a61c996648c837e688c3b324c9b20d1474b683524a9b26e9f2c786c9fe34a0c169c3aca34641a27d8344b56553d0698fa3ac3ecbda7e296332c3b26b683656f374c9)
(br 216
(k 7 11 0x1b5066cb70dd64c4ddbb7357f2ce03692aae834ca95f4694dd644056992c8a420b3bc67343d46eb1a236beb22342b6952dc86fcc198f59c6fc4dcd7b1e0d16944fd376cc18f13f3b4991910ed794c97348eb36bf829e439ba31a4a8324fb0ed2a5d50474994fc51c6e9a611d264c1345936a41936bd7d1ba0ab9a6be8be8f73756705bdbb1a28e82dcd33757f0684d32e42a4c90b385a9f6698d12641b4c15b4f9)
(br 236
(k 8 14 0x1664282a4ad0c5946428c30665c11874fd6729e609ba14f62c6acbbace69829e429ba332469b208eb0e5dd9111f0f93c647d4f62da7034df347c0ed21460834d1f15e7db36c88665bf59c484648779f6396332d98d0b4eae8608d79b766c2fa608e09a6d3a9ec5aae3523d2754dbb5e18751c3d27daae0d147c152f49f6a7b2211d644a78366f1b5eca8768688cb4758759c28e6fced1572ce7d83051f057b7e6654b2cec387ca9ec5b261720a26c8374d91a2d08344dd3e41b43453d07ba6e6e8ed3241ea1ea5bb661b2a386986d1ea648d0b1a3668e8b38689669e8598d10b328e658c903dc570d91ccb727c51c474b734cdd09b16a16ad49da4c86bda907b5476ac735b3644093344954749e8559a50a3932684a90e0ace8c82549b26e6c8c93742a4649da608304d10d223a51c9906eb9a4f4c92b57f)
(k 8 16 0x177644a782ce5b8d62eef8811f2dc991929f977342428b39d623e6983ed3f3426cb7632216d322cd9f6366b3aae16d16d59d8707f89b5b4b39f60f95b4bea9ec986489911d3ec7056715d8641329b91d1f2f481a17cd373ecee96d16716f2ce7da3a336aeb52bf816d7cc9ea7e39a704b69d6bf95716d64c1962da649d68c8ab8e693d1213ea0ed3246d645936e40c31f56d07ab8211d62cbfb9a1a561c7dada6983651d0d90dab69a27c83166bcc93ac0d328cd387b325930c995215716764ca97d41d6648dadc95a232322685b909f9a612a6cb76099192d78f94320ba2348e8f97a57f0f905f54f69c51ca34646d4e69916e593305ed)))))
(br 176
(br 104
(k 8 15 0x9931a46851c993426e8cd03dc69b4a4f4ad1ba64bb20cd3641a51f41921bad2b2a4a9a62d4374d919af0839cd316a335b1061c950dd0c9255b134c31e8e96a02296e2f6a19ab24ccd09312a47466982f48ca8d50b5474364dd03892666bb27c83e43e4cd6c41ba698c719a0d34741f28e8dd6342e639cf9675b11e41ba34c639324888e82351d68419a499f216e11ab6824c954741ac659ba4c982342182173674b6a7e4683fc234b727c68426446852b78a383e96e699ba1d917b6fd3f0b73dccd365a90b30b933c6983698e13f2e4588598b687d0ea5c8b13e4cd05cb423e44c98208eaee6984c9821623425c99a8f815a4c9220b91369f8f934c264c71a11f20b723499304e71672da5dc26464ae61af5dc34d7365433460b0e6584a81f43759530ec793231a5b5a136599)
(br 195
(k 8 13 0x31a6aa322325b4669922da3341a44c93e19a599b207722639c16eb38898c68f2578e77a4dd1920c9b9a6e9b24a811ec7a3a19236414772cc79a6364b514731e6aada0af3ec2d45891e05796ace828e5ab3a4798b0579127d93609f15e6185796a598b68b691234a3e97266826459cb134c2ee578b133416e4c895364dd3e41a163d670579a63654718d7640af3746c864b86ce86cb1a3c831e699aa3648f226064b3aa58d0ace618668d9b162bc16e698d90cd085b90cd16e51cf93420ad67427e56ada649f60e72542bc6d18f4743043658f0d90ab30547069b2656b3a19223ea388f94763d6d022cb391a29d8f0dd6840f26e8d92dd8d26599)
(br 167
(k 6 9 0xd91d6304c93344646c4609923686bcc6b2635ac5831a699b3644d2afe1821ad634f760c951a131a182dc93703758f5d4316c78ba992c1a961ba0dd62d6f0dd286305836bcf9)
(k 8 14 0x6e96e3420d32dcb107398209f374b72659918f16e5c8bf82e64f8a71dc2d4e70c111d2e45a8dec786e8af1ce5b9f21d66740af3e47117f694cd1775b46e9920578b7334890d91824c82bccd2e43345b8b699251cb50c10669666c8304d5064982698da0d91f41b21824995e2dccd3e5ad0d90d93345b8ff0af1b234a5b42b45b8af334d332521051c31c234cd6cdb71b36bd731af5ecc181826993216d34cc90bbb5e7c8648e70bb99269a42d889f86a8639b27f91f76c36635a6ccc90ef51c33427cd93fd770265a530439c24c5b8625c83bccd4857b0ff1cec1b7ecc9f60b73344686a81f4b33649915a1b2242132cc86c8dec786991519a06e9f248499364b70d93fc1b20d96ada55bc334d3242649860f91e4244d50793241aa18b34cc887cae64aa7a13e1864a91a079254dd364a70f0992364364950cd4840e763c11ec79a68e86947d334f92d595))))
(br 144
(br 204
(k 8 12 0xd791f1f6da8474324ed6d5670768ad0ed10a1ad324ad765b562c30ea391d2fa0853244c9673b591099047c9961c1329f87f9367d85c8f90659da26c99804c114b2ced8ada3820cf1c1305bf5ec5f59119562c2eed8adaab8c58fb09f9323e4da8be9b559c31a4c8c9645b132aba8304f913216d2b415e4499a64815a9f88908d3049911d32659cc196d316df9a20ad324132609a211a6c8648ad182669f6060a8e468758d32b41f46687cb720a33069f9362ee06c91a2b4994fdf92bc63c335471730cd74d4b0d91f6344334570eb265936dc18f264d919a13268a3a37e0c119a8f8ef51d8b61d9d)
(br 200
(k 8 15 0x33a3266746327e19a3b43908519a12a19aceaba3b4a919d1ad0853b41e96ac511871f630b3a56b4a27e55cc985748d23a608ab99335422a6aa050c3a8e0cd2cd6f6b451cab9ce0b30599264cb0e3ed3f05108ea7e4c87f91d304d167412a6984c95731a1a21a2e8828b4208f2dca3932ce91a0991941a2468856751d042b3a66bb26c826c56b3a0ad674cf16f3265986c8688ceb7eb38beaae7d8ec8344513a228e4c8a38758c61d6478d13243ac684136688cb1cc126599aa6091ace83ad9d0ff2b58d0b3b3ab6b0e1b2ca83d48a8eb3043043051555c2bc67864a2a099304649d6ceaba8c87d9b131a1fe51c2ced094762c3b27fb06c38b38b38b3b3662c8f1ce1b361c7da7eba81a6479522ce1929f9f61da27ee68469196b427e334c91bf3fc59c48b421b22b466a8eceb0ec98e18e755db9)
(k 8 13 0x1823e4d51921ab296c39b21c132abd97d0c69ea6d575076b6ac98668c906e47d324669a60cd324d517b32a574196cd98f0d5b86dfb0e6c84758706191a33464bb2464d1675670182ce91a3349b23a0d913f33418266bd27d9f20c99376746691d36464bb20fb3046758d0fb5f5195fc67466cfb0bd9820d9674234c13ed1906c86099a7d9f2b683b4738d13046a83b57b7643e4608c38d1354474668ed7657f05bcfb1da1a23b60130430ee69aa1da34c52dcf35623ac3bb2c983242349961c11a6c8324ef334fb0b79d93655d1873b2464d16758b)))
(br 208
(k 8 13 0xd318e3643fc55859c5991ab68bd8b915623e4aa3a05390a39c8711f30c254429366e9820791524c83c8d9354374bf8b3ada0cdaaeb3afa60864da731ebaa9e0d6ada132254c735428c598dd8b30dab68738931662551d14710a639a21520c92a5770c94545b48e9826983442d91a6c9f63161aa167374c108e8dd3043046e9ab0c8a782546e9821ba54932167374d17657f0c5b9a316be91d64c4743b2548e08f25f4dd5d41827c80524698f3046c9a21b20f214e1a62b9326e8609a254b3ac386898d23a1991b22a5cb0d105dd67634990b135434413269952ce9751e42a51537595)
(br 204
(k 7 12 0x649ba1ba608d515a2daab8c5b2619e6dc8e98b6740ad59d7506a86eaeab394e15a35434d75345950b38b395e1a623a609a2c986c8c91aa15c3e4af0c14740ff3051d15e6186c89b0c962c8e9a2ceb0e1660c1345d10c102cce7304396e40c13bc579a67c8182355b90c126cad324fb0c90c598350cab98208d374e88c96755d)
(k 8 14 0x1222fa6084681925697d3046d6b435450cc98ab99313c3645f4c16dc1f661cc11b2ec8c61b2478c38ab8de326b998d39c72cc99d914739c1fe60a3a0e70e73ecc15f5d50488c12b5ad2541d6374c9061091374990b50d93259d01a6df87db66d5afe5cc2cebf99d61c2dc7f895075b960b32dca38c945428daf18dc30830f52647586d0d9235ad0bfb7e0b91ba61cc19737a4b70abb56be8bfa8e73982ae86e80fa64aee5a82ea2b4b31a62ea638d20b331c992446c8254dd0930c9baa4684992ae88468dd085126d98475af2eec78156ce91a1366ea8e4c98268815aa79ba1ce6086eb822faea86e8c996d3b25686e8d1674ba8d21ba1ce609621820c16745f5755bc6742b5d908a8cf2b48f1a2698688dd2da06d1baecaba429921ce344598c995d2fa174469820599ce609d61871ce344c106b0c9b72e18d134cdd264a9)))))))))
(br 163
(br 171
(br 188
(k 8 15 0x6c86c86899acc834cb10beb16858b9834d7d62ce70d315e42c5885b45d0b72341bc9d39da1034c858e75f5f319d10b26d990a70ad2d476b7ac99820ba98e77868868b4e2e6bd8b547c3265a86b744326778c88b56bc2fa7d5af1f4e733c17226ce72de03e916d78a7062c7d6bce733ceb0ef07d33c0fa578e60d929c1a63b5932e61b25c4364631f619e76bb23c86c94a39dbd0d31f619e538654e8b3ac0831c9d15e2e6264768fb304a51ce1a633a609a2c88c98aeb021b226c33cb929434c3642395e738528cf1a6304d12d437a18e0d11cc638eaea86996e335b30408a96f429634ca7665930cf5cc2e6c98d368ccb5dc364538609a20af34c34ca72740c1684d297234268ada0778af70c739a60b51f4cf5f418c898d1334f9)
(k 8 12 0x604ca86fcca9cd374654c0a7a6885dd71069b22dc8bbb32768c88665615dc332e68c89321ba57afeae8dc86c8dc96aca8c099518116f365a157460463d6132a06cd776bcb70e72a5a13445746845dce8b321822d4f93446b674574ba8aea321a216f6855d199655611a31da2faaeb021aa3e429c2dc5f5bc053aba609a61aa39c20d7731cef16416a738638690f91bd6f03e4a75bc3222d5776bccf0f90c71a6bb85a9ce778d6c58c0819e699923645c4dc8d92d5950bf8bb8c6ec8bdb861af36462cd36055d1992e219e32c79c42c25c99664136bb99269b0276834cb70d32c4664659aa19362c5b8cb0a70c11125b8c892e6981ba539a6b9aee68a3e05caee1813e43e57f17747ca702d493079302539f2779a60d530410677aee638254c11bf2343026985a8d1b2268aee0a30a334d771f218e73afe0f96056f2dcfb))
(br 176
(br 101
(k 8 12 0xd31b2689ba06796ad18c9a9ed68c0aba18f16a1ad63d4f3346040b725c67aeed5aba478344991771d634cc913d0a7354d90eb84b88934c19ad8869b26d1aee08934c1932d5a36bd6f0e70a5112bbb0e47b3a15d5fc1823a8cd61c3bc6897f1152eec3b5619529e568a78345dd61ccd0d103457775d876759347c2e6b785cc8b2e42fe9096f6545fcb7aba0ff79464d1f10b15d33aca9714842da478af2e4354bb90b2e633ac9adec39662ee1a2d089094a77430e8f8bbb02ae8cc861d933440cf345d75cc738304d31a53650b67579)
(br 87
(br 89
(k 6 11 0x364364470d91ba53b0e37e306d788dbea4fc8586c8d097218828d212de23aba1161b24c9ee22413f57415c22aee16d5bcbc9f26c808b6bd8b33c639ce19d3e4b899501f4a36755d354b5)
(k 8 14 0x3055d19a1870dd60d4f06ea9e5745f03e4b92d43e45687c9baa790619306c9aac1a9e1f25a8d5aba4d861c6e4ad0f926cb50bf9ce6055d1810dd70c5585c9ce1f22b43e4dd20c0d933c6918f6549b53c1813e4d31aa37429e2f8a79f26c94ec5826daf07c9365a8306d7936ae83246cb22224354354c39f25a94ece87c9dd0ad14ece85dccf575791f430222c63d8703e49b354c08d968cb50e715a3354f18157433414f63cd54546bc7398f5dc61ca79f2c58aeaf21aa05a9aad79360f90d528c1f2669125a9de1aa53b3a4781122e48d1625a8cf09914e2542d453a420bbaba408952e4d90b90a72bac888c86c9025a94f35407519a5aae619ec586b48112ac9829e4795a1324d85dc6a8ea538448a73bc0a75dc753264abae1773868a8cf1875cc6b47789564ca334d1f))
(br 115
(k 8 13 0x34cbc8fb0d116d0ef62c3457f34c1723e98e1722ac63ba6398479790b31ab2e55d0b115a15a69823d8f08f2f262d7f2dc5cc22ccf05c8fa15a7891e599a27b86c96d0c137427a5b4b90f15a45fcca987364d10d088fb66c384e8d482757f2dc5fcb31bc85b1613a17f2cc304bf96e37b06ae813a599720e622c598b73041727797f31cfb6441a631cb90c12b461c1727584a982c58c3837982c1aba5b43ecdd53c1751e5690952f24c81e2f7881132d69713725c81366989d67434d6d3e426c4a82f2b88f962c789a22ba4842043c5712e4b3364b5)
(br 108
(k 8 13 0xbc9025c8608b907c8f224cf7047c3364c29e3e8c1064ada5a9f2539a61f223e608bc8951a25c811ec58bb9064087c94e1f26896a6784c814a8fa3227e2947d0b907d29dad0a718b2d5770970529363747d42c810264dd1f411e4b87d6b417317c5a99115c47c26c7d1157734453cbc8c38d198729ec582d4a792126daf2f23e84996f1a605b12ed192126c53ca723cf92dc34442cb905dc772e62f94e638c88b50cd3ec2d55d062d87674668dd0f710b61d5d4842bae98d09f969c5749d1af3265cd3f0911d6608bb8f93dc2fe5b86a8375d33e4a761d6f0b687b15d136558b88572dc67aee42c574d52e4b3)
(k 8 13 0x5b83050b1792c43ecce8c5ada7c9a635e64c2bad7b162345b4f933c0b35a5ad3a227e58860860ada7c9a230e0c99956b4b50cf1f2688c3966d78ca84fcd561c3543346a8573e4d16741f25c86ab2a3bd8b07cb9a216ceaf20b733405396a7c9de699f6b9808d0b90c59102c497334891772d4b302648d30415c172c88b55dc5899a5b9a20479460b528ca70b904c9823c59116d1e2334891192d4972ccd508d96a2da0d562cbbaba6081733bc8b2c4bb85c9aa6699e27e33c29e468a7b4a5c853d930b581c1b4f1853d9362da526c5ccc597732a53c9d17f16e2eed586782dc953058b5742d4112bb9922ee6882b59304b982468ba9733549b08d1a2354916745dc22d8b0b730eb9ada15a16e40812e5c9023e811a479de5a85b49f9624582246096e0b122497344cd34d1f)))))
(br 174
(br 206
(k 8 14 0x5fc6a90b0cc93f39d830d797f60461c1825794642d795dc17f334851872ff0088cb326043761b2d19461b33650b5e418b6045e4811aadf90b69c604bcb06e286c862c64afed4839c699823441a6468d1664166f48e88d2059afedf859a7a62c993641c4b6992c084c839c9d099234c146461c46cc3af612a30e5ecd51870a35ecc11872f66681664e9b23045b4cd804690bf8e234421c3899a0cd166579aa4085fc7104296ab6992b4b5a3022fe5bcc088598132439d1964461d6965435a724d90cd192bd861d6f62c316a59876041debd86897b4f41f6d197b085b46c3b22b483dcedaee30e76ce718715e5bd0b5e5a1)
(br 191
(k 8 13 0x6e8c59821b226432ad4866f683446ab164d8b897967c61cc898b0d6b22f682cc68d7960c0c15e57d1775c58b26c5c40c132d775e59f0689ce6b4644990d28475e40de739666085a4c8b5e2e2c59aaf19ea19634c2f26b44fd712146a8b88dae68909792643744a8ef0b17b413f5c4d5204386c19360c1364698d52d4af02dc952ee60830e579b217d484254c934d151913758b47c5f43051517d3741ba4286c99f305990cf98b39c6b418273afa70434da7645210c919911f325e326613f1771f41b25a966d7869a3e578304e73322ee5c8bb860a3e64839cb719a6cb16b8b5638a0f7182cf8465ad62c119305ad0b4b5ad89c51d5d50578739666c839cb33446c4665c51d465435ed6b162fb7e0698d10d9235bf0d118b304e75c44cc325af27e1d64fc990d1242382735e7715ad6a404db5e6cae21b2345ad09f93265462c60ae27386ada32d2bb8316c39697145a5b10c7304b12dd81)
(k 6 9 0x5ec25c5e4b361c362588d52da5e58317d332172325711775e58b06e9825dc6a82f2609621662e4d569c2f2c182dcc115e1d6a7b16d89ea162764234316f69626082cd8b0d09625dd797142f25886a4bc962c59776c581)))
(br 180
(br 206
(br 208
(k 7 9 0x4a84e9f2608858f933463cc897f0cd23c3e46c8cd5e53306a8f4b22c38eab2a046b7e6caf25387383fcb798714b5fdbf1aa6c9f637e3dc32cd311f1db146bc86a9666085dc738d56441eedf87c90e3557f3741eedf83bc8d5dc7c99a18e10a69868d772f65fcc14f4d1)
(br 202
(k 6 9 0x689161a266854c021a20af3345b94635a7a4892043341c8a9324346266edaee42d790d696a29c5dcd10b3152578859ad5d573)
(k 8 15 0x2f254856866b321732b4d10b50bcb6e7d82fe308b5705338048105abc617329db717f4cc2f2538478b32d4af3e41026880d11a4ab6fce713335419a40a1610b5e40cd2050b4ce010bcbc62bcdb8479c91e55e5333e58f1791a32f6b685b4a97042d45cd872f67c8334fb266cc8578d197361c3e5791794cd8f6e41023e4d33c60d35bc34d7f0ef12a8f95e1f21aa4e8cd059879112668f97e46443bcdaae6db8668334ef6d57506cb6e2e62b57529d8717716668cf18066bbaccae6d89876dcba9a20e75ecf183a66c5915ccbd8b9b0edb861d735d4fb0ddb0e63c349b902bdbb61cbd98f2045bc26c690d915a40b223d21f22b5c10b50d23e4f5070ddd3ce47b1ebfa66d68578c3b6e0a96e415e6a9029987da7a06a91f68cb52ea1f299afe16a0e73049d0e72b442ccd5e57d)))
(br 186
(k 6 11 0x2fe366c883d4c78c797f6b4ad2fa5b5c10b99c15b41ba538d10a774c35ab98b99a2d7b0e654b30b98af2fec3995032cc139c1ba73b26a7a3e06e95631ce71955ccfb0cd03bdb760c2b58f5b579)
(br 191
(k 8 13 0x68cd10d353c47c739f63021b334d8f06a8cd15ad6834cf55f5af1f62da1eabeaf29984d8450d5704bc8354612f2a786c8d511f26ca70d6b1e06a9a69eb4661c274354ad7043e4beaf230e598304d90bb94669a3e5a95e1ad3441ce56b820cd3451f13f0e73dc3ddbf0be9ce34453b0e598b697d5e4f10dd2f20f72da6e93d3440d33346e93d3448507d839cfb814290c39663e42da1baf689a166cf9ce6887c88d2fa335793043742cc39cfb7a4166739a26a847d6d07b9af2cd3d6c5a1)
(k 8 12 0x3d434d1f0d11a611f31ed186c8c760c1b25b8c75ede320c3445b4689793046ab4229e5e4af18f0b30b336436bc62da0b3344bc9ea47da10d52bdbb1770b30d320d8f0b69793d5a10d52bdb1061dad6441b961cc0b5a5f54f06aa9e18153cad0d30d568d7d27ae0839cdd2fa2fa31ec3b5a14f14f3042346099ad6b220d11cf30e5ab5ab9a3e1ad61c2b49e82bdad332ca847dad61d732cc76433242b621a260839cc11e51ea66814e65aee3823c4e72b57d5e593))))
(k 8 12 0x19d2ee69c2fe6c868b3ad081a1344b30f562c1a66c8e73ed7f5c42fa6e81326985c966c38fb3e43166883e4d91ce7db42c08cf8bab722f6c08345a12eeceaf211f17b3ed810a91f21755ecc1b42bc8be85f5c13aa0b11f2c9b72bc83e4d0b160e0b5ac5aeac0ade0af34e23ed8857b66c7863d795ec5e4c785f4f93d43d58118169c334beb62c58304ea98f5e439cbe87a98161d8b0609ce7dafe0d4b16d7862d9107a8a9192c59836bccf0e70e762ceb0302c5b82d781eae0b16be8cd3e5755c54f)))))
(br 142
(br 190
(k 8 11 0x31e33a18339cfb5fc39d8b0a19790cf47c2e4bc9960b9304304f939d711791960c79a6c9a3e06e9f2e281ba7db42609ceb4a9e0388cad886a4b89725a4d50c08af1831d550ce7254c15742f2679810d50ba99a6ea3e2ea1320ad7041c972464d50f91873b2318675691e45282de60b3a5d581374af1a90a9172b89791a93426357517913e2f2c78b49aa3757f0b4b2a61cbcb3a65ace0ce952dc83359d3e465419abd9f66859906a9f65741753054f0699827db428c8c68fb1b92e4304f905c9f21f2635730b91f2bfb9ab88549190dd3e58105c9a60eb19e699e20656c4294ad0ad674cd5e557)
(br 193
(br 174
(k 6 10 0x688cd0bc97f365ab0cd5cc0d95c4bca8623e60434466ae6b08d591f2e6bf85e57f236169354688cd585c524c5e41a239d612542c275466926e6b42179334345810d119ab981a2c8ae25e43057f364ff)
(k 8 13 0x62d3318b07f9f6b9b6207c9a21a25e4cf5cc3c4344c117933416630cd51a2b7a3e0a55bc5e4cf0991726a8529ba5782f252aee18f18f6fcd117f3ecc3a9617933c758c78d11f615ec3982a19ceb086859d05791f295f70c79715fcce83023345295e6e9f61af6745851f0d98ff67418ebfae26c9a2df83451f0f92bc332b086cb26b4830cd90f90f9674c999e0c724c674d93458165436419d664d930c30c674d9047ac26a95ec3819d2a4f133c5fc5fcb31723ca6d5d90f91862645cca7674d917323e0c3932ce9b268af2b3831ec9af235a19e3451f060a326b4304d10689827c9ceb08688679ce3643446fcd48a92f21a2294f939c304bf9b2d986a8d11d506097218254b523e4e70c12fe6cb4218614311e9f9c32bc126295b50fa28670c4795e182294c339d8f5c54f))
(br 184
(br 199
(k 8 13 0x62d3300d16f57f3269998730461cbf993386344d50d51a26545a5875d56717934e1aa1d361c6ab4e0d4b7a342c38d0b4a60bda37a4fc7c852cb9305b150c6c42f6d0a861cec59795fc1f45699113f060866a7e54b720c139cf96d57553c2eaa783e5a30f91df6857f0d0afe0f9344e1b46e08cc8d96d543068a9e654655b559c33c1a2ebb5ebcaae30e3441b92bccd1a21a234af21ce162698c10af3340ea96ed788dae6498609ce689f23721665e48fb9a6340c12542d46094ae687219a34c0f96e4b5186738304693446645e4690c39e21ce60b72da8334f96348d2e561)
(br 127
(k 6 8 0xb9a863623547344a982bfaba0668d2bcac206c9a2df82a5992d21aa6cb2a23e2a4b4860993365871615e567)
(br 208
(k 8 13 0x7d98b0304f39a550c2f2a1b726c89998b0c15ecba8df8f75fce70c12ea8fa9e06091f254182548d9735435740eb1b2f488f8cb05bb6a294d9344c10b923e364d5068b6abaace2f20d13c41a2469825c8c383c46091a5c9960294d1304f90c10720af3c453c6e5b52ba6091a5c9ceb08182689f23ca5c8345e570417705b9b23e59b50da30d10cc91a5cac20c13641a2a18689f67cafee680e73ecc113734a68b321432dcb39b2da86e5610d9afe64db15e557)
(br 217
(k 8 14 0x18750c5e4df8df8be3357f5741f262d430635873167391f5d4bfa9e19e32c304d917964c0cb61c9f1816fd7f0c3b6abaace36a13e33c6335a0cf3e4d10b932c5e433cc99728f8344f919307c8fa1824a8721ab2ba6d4c1234b939d6107c94e0c999e35832d9559c6305c8ad5e4e71676045e43e8c11793e4d155c34c1a65c96935416a5c9a22ee36ab984557955ccd13d04fcd696a34a5c8fa2ce9e9aa6c90203e58750cbf97553c6643658706c982bf861dab2f2c9861db55d5670c6a9e23ed18664ad5e5570c6af21de1de2f2678721e23048d2e4182689f2b094a39a14ea18cd3622866acc10286da9826c86d4c6aea73a9e17730ea1862d1f0f939d4f5840cf635430d947c372b0868b621a256af214f14f35e67af20c13451f75d5713d13329e27a538b33044fc2c2bc99e75824c9999a2c2638b991f03991a294d9304d159cb7)
(k 8 13 0x5e4b499a5683643656750cc98ccaae6082ce54b6aba86891f0f939c47c658bc8f939da70e717933268aeeb084cd930b304514a5c8cf053ce72ae5c9a63341993051f05c982739a239a4f459c5a57f32633264d57304d96fc29c6684fcd12b4454b48eb1a2d88bf96f0d96d450d5d1cd36aab86bcd159cc166c5ccd886c9822e65e5570365434fc62ccf0e705289d6d4d93054f047c6d4e7304344c6b265cac2d38c38b398264c316a79ce47c5ec6c41a2d7ac2c9aae11f50c182a1aba1b2182c997559c11f5cdcd11f7055766c0c164cbaace1af5e435e6786ca3eb9aae1f234447ce7585770c123611f15a16f23ec9b62bcaae23eb08c5855d9b317008678f973439c9553da775cb7)))))
(k 8 14 0x31e3826757f0ceb1e39d8b0e73ec33c0b763ca70c133ccb06985f29caf1791793451f02ddab31c60a6e1a6344232d68699f257adeb08908714d08b50ccb1e68b5e32ab9ac20bfb4268c7d94a1a21f26859d0d147c7d96ec083e44cb5e1a363c345b32e6694810cf0b53342645cca73646bc7c86599e6896e0c7b8a68476cdfb6637ac584c8d11f6d1b5e02921432c991b92b5a50ef8ccb16ebae652af2ab8322ce91f34431e5fc63d930a709f32c32d1f0892bd9d5a40a932c6894a1a2364b760533057b3a2d28f86446bca96045cd612d22d2eb85386c9a2d096e0a75a419647981174364364d12dd8f032d99584344714ce9b2c09693fd950cf0da8265d9795c50b994e32d9d36466429d1b3457959c0cd71579199584d082bc5e4cb584354688d95fcff0d11618645e4ab823497166688cc9824c8689621612541872e561735a12dd5d))))
(k 8 13 0x765790a718e33cd51871d95e41728f9f6698c398b1f616d27d3336415a29cd311f0bc8b927cc132ced07399e27e1ce36a4799f63c3e467b460d795a6783d49d3e58b34c3d46599a15a3b439cfb0739523e58b3042b42e4678d547c6a4a78604d361cf50cf31e5dc2664b9af30e2d213e609a6d98c3b2630ecd996b3aea31e19a64816d25c4a9828f853cc9172578639966a84782b4c918d2da5ca3e5cc659a6033cd3182a79727383424e966177684635b32e403e972bda7e3054f05796e05993ae699a1f2c696d30c18212a8f82556f6ada1574d958439cc088917d078ae62fa3182b4cfae65b58147c5f45f46319360567056a3e326358c997718c2bc29cd305487892a698d6e185685b4812fa3e9cebc99e2e62dac0818e5c873952dc8d93327d8be8a7a266056703edc334c7383edc31b217d2b4e720c13e31ced2da5f4f10e72bd79304015e26af2e18b6b026997218134ca73e557)))))))))
(br 141
(br 117
(br 169
(br 186
(k 8 13 0x302bcae6d397702e6bcb36b386688c97904c9526e8ed32c2f21545197332cc961d07832587064b0ec08d58cab0eb9bbe7f823d8706acb331d730ad95730cbf14117379c3b4c903690a0f22d4a10a555c0ed44d7332d7933daf0334a71650a12fcc30cb1653341436ad713249f61c324325b917959427cf50c3b4ec0b26a78658284ed1571ea698c3866d792b2c999a332186186cc9526493e2e63245cccb1867f8498cc8c91da4285887695a4d85cc85023d796bd572e423c66cd792e5cccb14f060c976bccd91e08f66cd7a26604a133d8f)
(br 76
(k 7 12 0xbc864bea1ab59d770d364c9f63c0b39a6538326bcaca2ce66c59cd3604c724c18e4b9862fa19334c39ac9b36147765875e4a086fc3b4648dabc9670952ba50b024fa9e059b2e56cd799616635ed898e0b35cc51ccab0e3242ee6c57331c5b0c90c96046c8de0c9604973fc64c2f255cb3ab22f2648b2957181365bf0c3af25f464a9e4f8518b33fc2b6658d92ca55cc3050aca2ceab8ff21cbf)
(br 142
(k 8 13 0x152c382a4cb14a30cdd1650a75cccd056cc32842f2c397332cc90b506093e538549866c9fe15a15d302564a0ae61595cde71c434ccd8b9bbe3fc870a18a1574c906595232660c3e4192379832a59d1c42d42d4c902e6bb94e6682a4cb325c50a916a19a53b3a4283c849952152708c92b57933c1b232cc30cb1b2d6832413a19e42992bc9163a25e4a71912ce192d4986c081fec19910648431867fab6c39570c1986b391e07329c304b51865297e1933340cf215c532427c678ad0708c92b5b11573c635ed3b3a5646fc32c875a4b51791795cd410d30648dd6749730d8f)
(br 219
(k 8 13 0x1bca718ea7821cb318e61c604192c08e21597148516c3244285e573302608de7f863ca11576bc5b4868196e290a2b57916519623b3618f14174c565af284868c19f32fa6e43022a5c521417c26c538de11cc115abcae6678728e119217919269c855cc304d69810b364c5e5b15941466788715b30ccb16755cbf019b5e4a718e49a9e17731c10e658c716c0935ccc71bcff0136bcaaed78bc821d6d1795944766c282ce90d0239362ae3e4a70a73c63e41bdaf24c26c53a26bcae6678bc864c6d3fc67859cc99fe4397e208186538c753c61c21c638b30b318e32ca716c3246f3fc04329c32c4766c0c7af2cb832d79386d793629d7333c57)
(br 54
(br 241
(k 7 12 0x33da73265a86497e0ed325990c96042d4769522e2192bc864b32192c086e8648fa2ba5a8639da54b8a2823b4324bf04a91e284b50c928259819733c5fae6b88c1af20bf60cd6b0238b6235e0c9604bf1712b2049b5617ec9952bc96a2321a617ec998f5e54f17731e5cd412b431c55ccf05099ee18678e1aba09b04732ccf3b419eae96ab9853dc31932d4bf05e4cf3b433cb534cc1)
(k 8 14 0x19218f55c498435731ba6595214f2a430d8f166324a103e4dc952049b5eb9992b8864b0235e0dc99ecb9937cc3fcc098f053ae649b06bc8e20aeb023021c9920ed5c41daccaf21ba19276b0254832d0496a324cc98110d1ba18e324ed2a5d921416550d910cf0be887166b68951ea5483d5433257107cb821f286b022fa14250ced0d7ae659450d835755906596231c362d789a0ff0872fccb1912b26987a9925a8c78cd1815b413e508d489a5b57d6e409f5cc5f99617e6684f9a64d8698b98d326c2ae5f83c87c89a255732841da548c92145cc215af32ccf5e4c10a3be61eac18b69790e1124384294642f260ab23622e2a7824db930c18eb896a6482d42ccc329e50430d816e4505191416641fe7083187951c33c215836bd792a4ad))
(k 7 11 0x8c8c90ff192549960f92c46486695249864833423dbd1ba65847926548bad88505730c792635e65af21730a9744649fe33c5dcb9b1e2e8274b306499e54835e64af2564b51259d0b88bcbc25a87c96218e32ca9019ecbae2a1876af264819e29ccb18e5487690d2d5d9064952067b1ebc96ace90a1651628c8294868ed1ca3d5792b23c8166388599c2b881e4b5254c90c38abb1e4f86057312e7f86485e4c9214cf2a4ad))))))
(br 163
(br 193
(k 6 9 0xc715d0bc94ecd99e1af5e4c383e5795645e444cbf19d3aa9faba50b020bf3ec34aceaf22f2ad85e5c5179305690a70cf17e4286797217e3ec63d8727d6136415d2d2d785a55d31c53a7e14e14ebf98f27cf5)
(br 201
(k 8 12 0x2fe4b98703dafe5f835ea792e0b28f6a797ef18a798772c60476ccc98f5e4ac8539755a59b01ecc717921a5fbc606389f5a54f66c8303986b17f21cbf1791b2678538bf8bfac253d8b031a9e17e2fe53b660cc98f76cd3aca5659b5e49f34c0bf21c2fc5a4b0b0e4f8d787fa8218f2fe4f8ff70c336cc0b29cb61d7f27c284659fe319662fe106538bf818eacafecd8d30ff6bd7918b063b3634d7f5043fd8709b14e09e34cc3c1e0c714e418bc9a6f98604d3165107158bc96966c6b53c93)
(br 105
(k 8 13 0x1c35fc9f19e0cf3c6ce8960fb17f2cc9f18c78c9303b99730ee189356c2fe4f8cf04fa2614f27de318c4fc29ca30a772c05e4f84f90613e4dbc649b160cf5a417e5a86794e16e16a6043654127c678face8a784397e1872feb28bb9b24f9f61a517563d6507aaba19e6845fdd92eab2b02c582fe4397e0c7ba6c085f8a717f1dc6c8f570c1962d57f44c9f0c7aca364cf5e59b07c94e09329c1af1bc7714e5ba7e0b121465957101b0e2ae1666cb165b97e0b0acac598705996161cc5a7e0264b35942cd8183c5e43d4b344c3ec599079021ea5a90e1f6226605791665fafe1791dc5fcb363c9f0a70a70a7181215571263582f2bb98b29c7d33db3)
(k 8 15 0x3249f5fcc583fd7b31615d474c387f89732e132c3ab60648d91bc4b8ff5fd7b7ec474c398b72c6304fc6c97e5b83e4c90ff17e3b8cb0973d4870fb06cafe1ac43b0e181364bf27c3165f8c78ff6bc27e4f8ff16562c3fd773ec17f1bc4597e1652fc2ba4c93e3fd8710c192305651ea0853247d04f9b2a087f84293e5a82cac397e21c2c26c93e4cb8619805f61d3f2dc04b8a1174c9594659fe2fe1ac4b82f6dd97f364fb01f24cacabfb0e4f8c6006e4f88718d7f3ec1f6bfb5e1821925689f99a5a44f5611c502657f595e52c2aeb0e49b6659865cc392618f78c25c29e5bb0ee585fdaf0a761c936ac63c19627c192378f65fafe0b0a7e5b85b97ec3b660b118e1b21964f8872fd7f17927e2fc1421424ba9e1465f96ec3b360cf6042fc7caae33669cce81ec21c4fb365f8c75fcc7aca0d96cc5fc17e3d9b2e18364bf61d6162d13))))
(br 103
(br 160
(k 6 9 0x674d0acac78ae82f2dbab2e78b299363d730c32e6bb83065cccd0bf3659d0d962c306ae831eb9aeab29429f862d650b91792b42b4850b936423ccb0c58c215a5d56d175594a163d4f)
(br 172
(k 7 12 0x11ed7b36ab88e9b223a6585f4c104589528d1d0e6b1eba94205dd3723cd914332c1373046d17b474ba942618658c314e186db860ca76840e52b48696abab2a0a182ca9eb4203cae645b9a508da608869b72b42eead8cdae6ba9da1832ee11d5cdc5214644b988f2866085cdb71776859d5746dcc7861aee0d32e6bba860619b25cc5cda760c60c768c35dd5b0b994e3665cdaf1371a36bd8f55d79)
(k 8 13 0x675e508f14ebbaf205298f68cb51865e5710931861a6bb8364b9af2c1ab617963c5cd830cb0cb29d775841573059b2fa1a62f234d735dc32428449ae6c1aba076af24fd730c3061b66dfaae30234cc58bcb26a783e6d9af2654734bc8cabb2142d89da6fc574604ed4fd770648ed5cc6fd5b076b4a19d574769929fb060a125c09b60d975cc24c284bc986ad834a53ae69f9fe26e0c1a86cb8bba6e1372d2428cb654b505e55723cc318b30213730260b520b9a86cb8bba6ebc9da0ba92ee585c415a89b02322bc8da5d5ab0d362c34d931b166d4f63d65)))
(br 97
(k 7 11 0x595a72fe0d95c4605591ab126077764d09d366d6559c05fd7969dc30e1afe65db35945fc17e5fdc369d5956c1e52caad8538cb8a7595433fc56c29d3728668d7f5dc3fc5f870ab224c285670664a156c47441ace1420cd285672fc0e193e8eace17eadafeb287f8a704a8a93fc1065397f27c2645397eb38b282a4bf4755b365830c191e137364478771963f806c5ab1fdc307760c8359cff06c8419963f81a666d6774cd992608359d8327d8f)
(br 127
(k 8 12 0xb98cb57431e5cccd0c13645e4c99735dc336b9afa19a1b220cbf18ec1ace36624c0b36cd735dc364418c760d5b1ab0cd1b2b0a821920c7171324a160428633632ad5b26b395b32c11a334a704e94e23a5aae227a674810b73944a9b20d5b362e2c1860d672b6f79c31e417760d676057356413e668182b9b6659860c53aee25c35ac1ae65b8066d9ae66586944399a093152564cd07d8fe284c92cc14eb996e169192b998e9f8639bf0831c32cdfb1262f24745e5b73625d4356418bd831c83654d59d324d9366c2fc1f820cbf0ad12663829c730c63264987d8ae5bb6e05a9065f84998e8eb06b3861c930bcb4e2f24985e4936cd73060833460af2ceaba075112d98932d4b30b516720c5b85689331d8356d65)
(k 6 11 0x286b388f0a32863fb1e0a08fe5996700d92c25cd411fdb32cdab0b31461a36cccd9a653a7e0995e4df8df8cab16b38b39712d29f89fb1e0d7af259cbf31e15d2fd3f5642bace98b50583))))))
(br 127
(br 114
(br 108
(k 7 9 0x1763185d8e616e2a65d86e9860dd17929561734570bb1bd0ae60c930b09ba2ce15986d084fc30d7917905bb46c08ba1c59d07118303aeb82ed730a560c6b0b714ad1ac2418eb9a316d16175c285a331c16c41859d732ac498c716b14a6196e13f63c5b5792ec99)
(br 80
(k 7 12 0x56b9a644b686eb32ba95218e056aea67952c0822c29c790970c11da2a6d18f25d8bf3340a56747115a304d182ccad1823489931c5f43e85995a31a15c674c6aeb058a99430b6aea499da15326da306d07baa637ab2aea3485981f4ed1a333428245c379262ccad5d4a933d7919919d5d4684ba9aa19d1e42f2cdbc21412cd992b46085e4ad1060c15f49905997933d755cc047af2ba99ec78264264ad31c5d4cf60559)
(k 8 13 0x2fc3b4c798615b342e19732cd59152061bb2bb8b98b3076bb261ab6bc86194702ec2daa6c08c99416a499061a962ea2ee6a56d54c14ae485f8c32442cd470fb0c33b565604a90638bb82ea678d2de96616a68cde9860c8ae6bb8bbb460832ea34b7a5daa60c754c54c19e34b7a59a8e0cf5dcd0856869d5b18e1526793676860867952deacabca3e0c73b452c5d5af0bb2a5bd0c18a9b7abca8e2a6a08d08619520bfb264386089f95ac787d966ac8479a1052ccf64c1752ecad56ced02a4cf23c30e2c55b2edbd5e5650c995b5e46bcadaa619e4fd4105e575182d78608cf64c5e55b565730cf1821a41a4ed0bc99354c99061aca54c359520769326885e4d1132568358ed3055960493)))
(br 118
(br 93
(k 7 10 0x2a62b227e7d868aceb9854d67167152b882a6689820c13455b5e4f50549362a62a6c083057928256573344931991731469f89f817327c6d30579036982ac99a2f25c40c96646d18f5c48b0b28f23248114b1920da09b5cca5aeabc95267942063d795dc304adb0e20d530689821026782ca54d755e55b5cccb)
(k 8 15 0x12e02ca6ac6d5e471284cf6c42b2658648a733c850cb0b28e6ab2ad98610230c548458a9734b68458b29525399eba82f2ad8a532c0bca96658a122c192bc90209311e508e48bc926539526796a02b6844c86884f87714e37424cd11b4c30ac9a20a5868956aca862ce61ca5856d08734c90b393ec082ada9089165061956f2b523285fddb346da809f6ad711946a42489ae6ab216a1922ba3c8ca0588f2f28acb9a268f55e46d03d4ecb32a98a38a58a154d7906509f33213e68b9aac93265854852c8b1651652b249882d08c082cabdb5268422d5b2e6ac832c351cd134116508cabc8da6798223e0b9aa68f8a9acec08b2854ccf47c54c47d730fb595410c9aa62ca7d8a9acec095215b54c7d9672643ec2fe608c08619a2ada3e09319660aceac86785195a1821865489326c2b6618f501b5751c44c8a9982499a230217554ca50a303c8da26553304cb5e4c7))
(br 110
(br 180
(k 8 14 0x68c50c9b16657815a6494e08f91658aba5186ec1a2359665f92216605bb466590217e1c42bcd55749d065902344528156418a31841732cc9b1fc33c5b86899256832c3f96628ca5214594dd85190e0d60a51fc852cc354f52443845cc8f9021a12142bcd55749d0708b718316b5ccab20c594295530b3aa6b98b98d62d654c3793f1532cab9833c5527ef389d214b30b71655cc4758304286b17cbeaa6519526382a51d0a91c40cb0e4a91a21672a51d05aca90a6f9851b7e0c914cd2b8ad090a08166431ed09a2b09b22fa2d6648b10cc861b82309b16e46e45881f6429922c59908519654a3a2d61365ae010613322a5b908516b1b4ae85cc7f14e549923461acb12bc1862288e85b4b370c114d8b2e1f6b5b3216216650c451652d6d89521653da268a396526cb5aba28e5acd1684c1)
(br 176
(k 7 11 0x182cca3a31ea08324950c111205198e7d9921820fb304891dd99594177264c7119334594c132c30c214b316b5742d65992a2d61824aa3210a2d6ae99216b574504b292a2ce50c668345a11626091215a2ceeb85acfb286d18368ae86d1a2bb965214c91af0b9acebb85998e2ee5aca39824cb32578a396528218e2ca16b5dcb2b4a0992dd8f16b2ca649022ca504956642ce51c5cd6b5dc3ed41344d9)
(br 192
(k 8 13 0x15d15334415332c2a65997e4293213a12a3445990a648b28619b91c2a98665f13462742d6f48594fb15345d99153344594ce8a9b8aae90a648474a9b5223e285a30b5a3a166bb8518b354c8526454c384831461c2f8832c8315328da30d79731fc574691320b5b265cca98fe274830a71325190a5498e3421a12dc166359625488f854dab13ad485f8d61f612a664a168c15d5dcb30509962cd532149901bbe22b6575a30fb2ba5cc32d530c227485324c10428192674832144531c294182e88d22ced08b39326884c82859d68c54c1322fc5b90654dbf1673da9e864942429520618ae10a419922d654c99254d9)
(k 7 11 0x33aae857461afa2bab6861aeaa9864c61b0e182aeaca2ca1ac2bc2bdf117317e429660bf16642aceb5828c59aba2ba2ba30c26b862bacb8ba9a2a987646315d65d656445b4186b3ad615230c30d870b3b322a56b595a11530d106585298e548d954d6d17f027519152ce95e2fe6586745acb3334166214cd664166d7b52b9aba232067a7e358166b9a7e14633259ad66395205d37616e30d8f674d959541))))
(br 112
(br 89
(br 79
(k 6 9 0x122688b982b5671fc688b488f8ea24cbf2d45ccad9a11735845cc2d55b2b4344cb1a12fccd1a115e1e31b4d08b995e6a82ee66ae6b08ac953264bb)
(k 8 14 0x66ac213a1f61ec30ec997324ca98ae19a64cd09610e20d15dc3455b2b48315d1aa3025684a85a95ab08da8c86855d068bb219a449a11c4b08368368921224495a0bf6dc275a10da6aab20a1334c905a88356cea8ac9690668692b46a8dae082b4b50ac926669a20b2b3a498f55742c23c89115d1a2c0819ace86695a8cb322c264815e15d5cdf91e4c08e219ab086646d12a344ad565f11441325f82b4913443446c43caf22e6ac84599e2b65f99a2a6132348f504c97e5083d85dd735acaf2ec152504354d15ccc704c97e0ad244d1057ad60f6142b5ae60af5adb30f5142a997635e54c274a08d15ccc7068a322a43865cd9d1411a256ab266c4a0cd58430e458ae9a28c8345c30569a2b9ab22a5f11ac4f45681c4c96c4464ac8920688921c41c5f920c2ce8c82b47b324af5a42d24687359d17939a368ba0691062bc2b976569521962d22a4c7275bd))
(br 103
(k 7 12 0x54c54c5859315327e3585958323c930cb054895284a30b98cb54c1964782d553284a36dc570a195a10a5088f8bc8a3284bf0a31812f24991e2a65cccb065ac23021423c85088b1255911f14264815ab89816e42b5992a415205d95a54b62deaf2e68b996107115d584146bb95abcb6e3681a2c998324c14236946d08a389e851942146568d632caf)
(k 8 13 0x3ec264344cd32c057906b3b062b259c2b268ad6b984189954cbb0ad17f2ce2f22f27e48354cbf0d117e3645f43ec584cebf2418c1b421265797644ad21791533445092617320c232668b496a4997e15320c5e493159056b46bc99a6582f2b2b06142b9815a50ad6a99762a616a23cbf1732ac142b985f80a12045496a41b3aa99763d819a4997e0d1334cb0631260d12d2ce96119d15a585f920cd08345592c24c97644ab60a131c0d115ab38b5942c1859cad165285732ed3f0c71761695ccbf04caa618e8b8b4a82658326a98adad6c08b5ac214132c1929e97e2b56971c2b41692ec8316924cbf09305e49f24d471695041322b5d90c6af25a59d54ccb104a5)))
(k 8 14 0x325710d78fa2d65094314322c2e63e85cc7150cd10ceaba2ba5d96b13e1732ec659a2bb82d65dae61672ed5356c344c15640cf5cc931730b9b3a3e96701e5a526c5ba8657850ccf0ad167474d091265ad2059ab66856b0cdada2ba05db4a5999a19a60992b88dc835e5998e2ca5acbb684166344b598e1671668b96b1a25daea058936ae8589a24641824d96b324af5a4f504e9820af294d106ab7a2d2d184294a40811d24d8359c11d59c93146d082248356c2ce228518be2ce23c68926b497e14108acc8b3ae22d62c2528b38ce912295692b64085285ad732864d893344b705794326c2bc9304687d68432c2349b2bc810af254cf09d2da068ab2ce868ac22c2528b6982bb8579a15a4304294304af13f264a3014ebb96b64d3f20cc704089e88ad28c92d22f2528254af2da6082cab99929f9762da5a4bf3ec56c1a1675691826589f8c131c0d0b3ab49120b3ae6b5a7e304bb3d4d9)))))
(br 123
(br 108
(br 103
(k 8 15 0x26ea0827d1d54c50ca9996050b1ea0865d7919763d6b2864d8a5819d6bd792d235eb0a8e14226c35e8b91ea5845d4b50c0c591ec7a6e16962cbf5ad830ac8d15e4a082bc68982b5ae610d6f43e44fa3aa99262c21775856b1615944344fa3a0a50be26cb715c26eb589b89b936c185dcc7ad6b99432bca305a9a131647419a208b894116a8ebb24281ca3e9420fa4a8b9857b1a52cb50604a1169255170ac8fa6885e54b2d4710d794b45c52cb5174165694c085aab21a51f54131614ad088215b5e45a9414748567451c51d95147344a08bb86cd4b62d1708f04a5dd6b584b3)
(br 91
(k 7 10 0xbf31656cb30a7aca0c6a9e41ae2a186bc4f88f63c1325fb6617ed1a8e0658c7956655675cc344bc96550d770a78bf28c23c30e2ca61db373cbf2cc28c59c1396924c598b3b1eb9ad6053af25048302bdaf23e3985f88fab64186bcd12caa193615e1a256d1f0d113e384bf28c2c2b39bf35e13623d8f02fc8516a8688d099274c10b0a1a5b56924d83)
(br 101
(k 5 8 0x2ccc902b84b23c20caf29451ca99260132a3b664796615eb986a85714f47423e5a94129e4189954cab)
(k 8 15 0x584564c11615a4932b6c18a30ad87cac21611d4355a91f2b485e55b2d2316b0b3e14624d7f60d4701ecc1a2e2aca305fcc38ab28ec19733e410d6a5832e6b4926b584f87b0265e556c08d56c99384ab0474430f6ec85e51d5a49354c52c2ce29c7f05e59f59c9f5cc1326355931605c8b399723cab63d4b2b615e16923c5a44995ec784f97756db306bcaf5dcb2a868b84985f8b2b0ee185eda10b4982182e1973474c782147da2e6cc19abbb3e1f23858f23c45cbf2ad6b0578c602823ed4b72d7f18c9f062d792d6648a518b2fe4f8f60adafe4f8ac88923c264bf2ac2bc23c4c8a51ec18763c0cd16d871f6bf91e2bc214bf24c099214bf0bf9775644491e558bf85e58f52c62c4cb0e0995fcab1612fc9f6cd470df97e04f9425c4375d92142ee6dc1cb7e2859d117304831730ab23c27d8f16b16a5fa3a17e1872847657727c9954cb3))))
(br 106
(k 8 13 0xb9aba26415317324ca133cb905cc33c7d5959d0b9ada2e62e6ceaca509f231611f2ed7711f16e2fcc10cb33c63c5b8cb1671962865b92e05a9265094333c147575af0d16841f63456d06695e475a56642da4fb7260972051da127c4a98213d2ec65aee64859d73062ca15b5653e57102ee4389f1a28faa632c01bd9d3e4ad956b597e073146bb8136398a35dcd10398a35dcc793e1735acbf1772ce51cb595e5b826d73063dbd35eb99261362b4af1730af15a04895e5186bd7324c9b18f32d9d1f41f2518306e1ae6a083caba2e631ecead6508bb85cc659a23888750ccf56416d60cbf19733c0ad5d431e67b1649aca15327c286a796e7a85aca32e6146c58498a304999e33ab5ae63e9670a786b17726cb7029e3c8b9595a533d432bc2d45ccaf067ae6d785785dda533d431772e654d6732d69)
(br 114
(k 8 11 0x599565f86e8b3060ae660ca096e8f8a985b9663742fccd023d8f0ba8d655aa609b5e54305051919d175894deaf23885a95a5999e50817e5cccd3e453cb98a3b5e684689820f9161594306b2856c58b585f4c10c16f4d0aca0c16f4d7ae6368a98284690ad4647caca1c9362de9af5cc5ccf8b02ba99e498bc88f29e24c2cc49a8e14f54d1708f2e617763c56cbf29ea995618f5dcb70438a094a8c85cd7556424ca1bae0a094a16643a3217321c54ca50ad0a5942ba8d2bc8b99a10c797918575565bd1430ad10e08b18ca554da333ccb)
(br 110
(br 180
(k 7 11 0x51c33d770559922955332c8f85b9ea2861732bd0d0b747c2fc7a85ba3e1bbae1532ecb586586e1c43e4192caa1aba84095a0af45c58859d0d1665588f84a95e5b982de88f8f5028ca52cc31eb5ae62caa195e358ba8b71ea1431466788f94f2dcaf047d53162294870a98f2678b732da3)
(k 8 14 0x60aba15633d5328e2ca3d459c518b32bd6b16d2d62d66cca1acad08ae85b94719eb282cc8708faba53cab19ea9b22067aee3e56b17f29e1925f8cf08b9472fc775945dc2cc28d9d51c166c785b8cf5cd6b05acc90bf265990c919a192429f2b295e05b8ab2bc67aee65ac20d11ac16e598a22ba344e134209d1824a90d1732a61b99209d584f9054cbb384344d48608b999616654cbf664990a988a0a9ae6229662a62a659aba22e2a6594765955745948e8b2b52f48518450bb15c8eb324a8a99a2648146599921171735acaf2ec32453ca133cf921428e41853c5f8cf5ac2c2192ae95e32d4728cb9833cbb0a790e10d324cf32d5368d8115d19d1f6b082bc2bc7d67417554cab16e8f8a3857ad62daa99668c8b283e8529665785982cd652145944b976509f216e0af6644e9960852ccbf26541))
(br 103
(k 8 12 0x33a50c192569462860d115a518d6b985696114b22c1992157954c31e47b0630615acda8623ac085f86b08b2cc2b4a1856966368bc8b34742f25756508d5ad8b5cc9305190a0f2244664490c92159d0b52b42ac498a99460a7af2a98d62d654cb363c0a6a08504bc99d1c4324ec8570f2429160be8bb5e4acaba5c47c96ab9828c950429761790ae4a9468b83888522d8128428c2b25ac9b97328ca102b59729eb2a8615650c63ca192627a10a508a195a518d629616ab085ad6128c5dca585ad732ee0f6a5b3a19a1d43589b93eb08e216b2d4ad2ccaf)
(k 8 13 0x13a5083ed772d63d8428429461464e91204791627cb909d284bb027ca315e3c82b44789f3d415aa9a3e28e5796a5982bd1713e057a8e54c930ac9474f4468ad27cb308a95e53c08a578c793e9e8ad2dcd104990a04fab6429422b65684189315a5b8c791f0a215e35845d592c21a216aad95a4f9666682caad96635e20c122c092656c1f24995b2dd8317f08f5942845788515b04c93e59922c0a8e05fc55a8e2dc235c32cc1ccad96960d6502346b2cc42b023ae69c56cb75cd6b0d39322e65e5b10334c95e59d0a10b996633abc9267c83d8cf9a733a4f80da5699d22c2144893255ab60934756954cbf))))))
(br 125
(br 181
(k 8 14 0x63a9e18331d7f0335a50cd5e4f90932cc59569061cf924ce50a316113261c930a31266084996613d62c57ad26c97e16511e1269f94e1655fc28c364b31ec1a6b295721cc7013a699833e49308709f9a6499c216609928c264d99663d86e4b09f24fc60c4104eb424fc9924cd92fd4704fd7329c6dc70d7f17f60caf1c715e60c2e69f96615e27eb99466382cd652e627e2d227eb992628cbb0b30b3302182b986aaea499ca13f24c5986fcc192612651cb368411e11a388c124caf0c11462cc99364bf2ac55c24d7f0869b25fc594ab86c8fea798e05a92617955ce50a709d264d93e4b497e2ca75c2cabf94f1bc2c2161274f9342d2863b365a5bf0bd9b329cbfaee16107e1bcf90f2afe53d692ee708b083fa9e1695942ca538bb6057f374af30c3065dd6716737460c0b377d652aedf83e49337e7297e31a1ca20c69b2655c0e524c69b26c094753cb7)
(br 163
(k 8 14 0x6e84f9b213e13ecd847cdd0cd3647b08f8ceafe17f6a49f3658328c594594e50bf98b1ec559b259839416c689b2498c1848932384a318b08513e55830eb29bd3945a4585870995fcc59b2d99665f8bd98b03957747db305a4dd47da307085a4dd28c49a3ec196e0bb9690b31d4be9c24f81ac51b461611adb306eaba5858b2dc2ee5b82fcf905b9f272926c0827c0d65ba3ed98324bcb3617966dc30335912c29f91f06e92ea7b66c385d43949353c5dc6ea3ec5827c8fb361da27c394936cd7f594028da35dcb747c3048f04999b3e4bf55c2fc13f62c274992fc93060ac2182b2833ad0ad20c59663e99d5849d1773529e82f2608912343e9a95b49f364d3)
(br 187
(k 8 12 0x6cca718315725cbb18e23c04c9766cb3e4f860cbb05994a324dd0bb36460dbf2bc1c22b26c8b38b4a7eb286c8bfacad9a8619f27c20caf60c47c6cca0a7e0d967c9f0732bd731830b35ccc72ac36430615cd929c364364a70ab8570abb4634c993657f23c35620c21aac9321836841924cb56bf9b24f827cc1ace8f8528c908d04a91af283356107c8e2ce8faac816ab299217630647c5dbcaac9c216737edc8be89b992b2941374af30c0c32ec30ca0b06061b06b3b7e1676fcdd2bc2eccd9593465cc66c30d832e6336336698b364c2d4668ed5656747cb7)
(k 8 13 0x16d2d20cead2c5a966c8635c53423b430470b020a50c69f2abac231613a5b5a13541924a8d693a4f4c136571027da15fc1866c8bf1bf322bfaae302126579910af50c186bd8634c36adc30d902bdaf78dab64d67564374294478bb0cd9a61ba61b86ab8b38dfaae53d815f459c599691b237459cbf012669b5665d670182d3961684769d324d8b06983847297e498c0849b565bb423b465d7d64d4f19b15930c5d8b497d1dae18cd99737ec9afeb2857824daf33e13e19f364a331d4b05a46c926126d795e5fc0e27c9691ca1766c97eb3813eb28594d92bd430264d92fe4f819a6c8e156465d6547c5842885a48916ad189f0c914a6e8302d1ad27095ea584f8594305593646fcde9ba578728ac9b25a4bf15947d6730c0f90c32d2df8b29ba5785a4e11865f86e95947d672dd83))))
(br 105
(br 139
(br 118
(k 7 9 0xab9650c08c98cb0a73344daf260a9e1812aeb89590c594e5fd65181053afeb2b262b22ecab88905daaebfaee4f835e4d8a75e42b45e4a70b5aee2f2a99362b21752b579594851750d62ae604a70a90a96845ad570c16049b24ccf)
(br 114
(k 6 10 0x17229cf91571b26e84984996e26c2f2cd957126364a70658b09b2539baa7816b24c5904eb025ac6b2dc5e4710548d92dcdd2fc2fc05f2b57926c2f2539b20a91c4152bc8bab2655cad24ccf)
(br 112
(k 8 12 0x2cc172bc8dd1ab0b2b261f2d592651cb753c36462c36579166a38b586f2ec29e54c23458ace8a85a871146264f924cbf0bc827464d3d36465966a382ce16640996cf8bb8b35fcbb064d790830d1685674540e25f9f24993e2ca5f4356bb8c32d65d862c5ad932fc930831722fc584b49772246ea1a1862ec17c9350c2a44c82f97229e59cbf0cd10d13a5c8a79672d65f9f21a226463d6b2246cc51d9b2d66e8d6035b66316a396718c63d6b2ccaf04995715e568214a19265c854cb58b588ebc97e02d61792a5c8a78a7ad65695e0852e42d6b295a498d612a065db352c630a35acaf2cccf)
(k 8 12 0x24ca385a88327c2c22647d2bc146244cf0678fa2b228e239224f859c632d65796615959cab85a8c912216a23a6189127d7f08696d62c2f2cea3a30c62c9133c324bc8c6b0213a474c5ad25054f16715733c2654f2bca702358b3041a24998618b5a427581132354910d516b2c24c95e5f80c665d475940dece8c795e0b72a45883b0c5b526746f0428ab16e548b1705655a42d64e8b594763c0faa39b255c2c415e3c932b2ac229e1522d64e95e36414ea78ab8d92fc18f59c59aca53caf26433c51c53d6b2bc85604dd))))
(k 8 14 0x2ca1795954f2e60dd2bc1daa582d2868768b95e56553ccf63c55c62c6894f2bc2bc5e58b1791611796749d0a7b022bcdd18b336b696e6c8bc8a70a7354648538af2ac2d25a8c896d31656d3f15e0f911ed781bc429f2bca9e5b87c98b14f17f5748f15d2cc3e41a2bf92e31656cb30a713a60af24f9ea17e55c658a78a72ac679ca0c13265f45b9af23c594abb1613625c2b64f98233d793b547072ca730c53c17c245472b65f96e18b43415c5791a2f21524d8bf166b699e06b186578b3857a8e56cb7057b1e2cc26c2cc957142bc8d33cdd0af19214f31c2ce3746b28e579562ce374c78c995b53cb73d41865f95715b15608f66cb999e6c9ca0ada9e5b85482b50d5cccf3b56b))
(br 118
(k 8 13 0x29c5a829654aea5d8538368cd26c5185e55309b15ad385e5535d4bb5cc342d88ad18b18f5e57515921a1a22a4304304d114e3682a6d5b5ebaaf22cac5ae616b30454cbb604930549cd1b4c58bc85d6c4568a79c717965d7514b0a935ea98685793342b23685199a1465ab361a15e5cf0564c15e4e563c5e4324a097911c2a46495973435ea9959282db80ad54c7d2ec5716562c2e4cc9790e5565755cc1590fe4f8a58a72a46d0a918f27cbb0b596563cac979395812842b45e49705e46d54cc10c78bc81fd796bd7354cbb01e46d10d5d5792d4cb)
(br 114
(k 8 12 0x52af22da5e5471952f2ac85f8bc9562cd6b0bcab2336b5866d6b734571612da2f2ac9650de8734cc936d1a6e66d6b6842d659b1614e306f89bd15d2c228eb28b982b5ad8b16b2f206b5e5730359822b256b023685a8a91592b45acbcae6152c0aea498b28b2ad62ca29caeb321470c78d65589353c067537686251acd1ad6c082e69b98f5ad5904dcb31c41b4c10d099d1c46097582c1f43048d6f42eda35e4a10bcb1e29eb2853d8f51c5cc07f5cdaf68c31e2eab9af2565bd54ccb)
(k 8 12 0x10abc99a2d6604ac961434604a09795b47144689fb0618628c5984285399a14f2dc8d2acb9ad608d306ac829d7354c2cc51829ccd11a559735adb715c17929ccd09b137296598fa19a05b1764d91a158a5983046a6eb58aed08a58a396b5845045a85199728e53acac58b09591a32540a1354b0ada3e84d99a0d529e5ac7d0d51a3584a70bcab253ca1234af038ab5b025a48518118b5a59d0598b58b59465798b2556116b05cc7d186b5ac216526c5847d1652cd413340a163d412ecdd))))))))
(br 161
(br 172
(br 86
(br 115
(br 180
(k 7 11 0x6541af664b7326bb8b9836624b7e1c21a23c96e332be9935dd9d03dc609662758327e04ccff6bc77b7ebbb220c110e3ec6756b79c2ca326c1a2e5acb35fc6f4f699d1bd1717b4ce8be0c13445fdc117f306cca1e1754342fedfb3ac984cdc15f597)
(br 201
(k 7 13 0x1a21665a89d8b70dd0bcaea4b9561221e4b313f1332ccd50baaf22cccf0bb833d7975ddb09345c3bd3332ce50394ed1fc998ba9951da679d627e132598d50d5af24cccb3c4296296108deb4e558b30689566e81c45d5792accf17507296a345790439268b85dc9f0ef52c3bc874cccb3041ac54c1795d4ab2d47699e16a3b49f8c124cd3)
(br 159
(k 5 7 0x7d8ed2d6069b3ab58ed17c33c609420bfad66982cd7f344b7)
(br 187
(k 7 13 0x5e40e16f45fcdd1cd305996742e2c684cdb3665af02d8618678c12adb36645c58d055b5e65d7b6441a6305710b5982ccb4a0cf76cbc8ed19d0c174c3051d4cc30433cb30769ca304bb16b34dbf17c0cb664dd1aa1ba26ceb0cb3c43545e42d4b333c2f27799672872861861847018728cf08732c5f304a11a50c1175205c117517b31a8c8bd9c2728b991d19133a408305b345c304fb6657d05797607711ec7a661962ccf70c33ac3364b8b334cb7)
(k 8 12 0x3060e539acaae633abc87788f55c5d470cbdb2a21eb58ba96b6746559119d08fa1ebaaf2c7872872c022f25ac16672af6df8689cd15e296ba85e479704cca1e175394ccafacb83943c8409724ccca96a3ec5fc5d46784f9a68682d89d394ed047b1e5fc21e3cbca2e4c33ac092275c933223e2e65ace391f674176157704e5654768d165c394705c90bd91a705995fc7916b33207f255e91da344c13742666585fc8f34c39a1c459a2e2e61a2e68c195e1832ccc7aeaca821d753b4cf04a8f23324e8cc86192a1666895e0c3664eb0bf90217f20459b32344f70705950284496644563c1326193a32a0ce99966729ba17665c2ed830dd5fc2bc67af63b47d811f1bac7b32b98c883cb32bda662e65d42f6c89994ecd1305af)))))
(br 117
(k 8 12 0x19e1fe33d770ed54c0c926d5307daea3246996e14b2ecc30b71990832559509f16e33d791da42aca06096a3b48504fa961612e46930c33c33def0ef19e5daee0d327c3b4618d20ed33c8554d5705a99e0dd2ecc306784363419e61a961f66e8678c308e031330bb54c5b8ba84348517952cb533c5f15316e0e55d4cf26ca103c8a329c1a352d9730c09f65cc30b50c35e47699ebb8b288e96570c30c346bb90643d973fc322b9869b463921fe3bc775e41752145f0ff19e4db2aa99961a6192182bc869b7e4f85fc8f38665cca8b0af21ca76aca18d326bc8ed54c27c2ed6130d3b)
(br 119
(k 8 14 0x1171710f6b486aa2a15332c0da349a660834d1f14216a2ea5199667864852c9099e518678c12ac2ac235532766991e19a2ee43c558bba966583b5771860ab305cd23a678668a30c12ac2c252d171da4cccb7bca51830d31d46682eece9aab485793b2a619abb864ad252830cbb865b4ece82bdbd2e437ac8832d9f694ce8d26083047533cd1010ca15cc31ed28182e6b32b9a2a069acacc8334a70cb33c7bb4abb8b29c127a2fecead2b58344ab09d8ee584a58584233341a4d11b52661a4d330c1420fae697530ca991d05098660d21034afa28423ace97505089201af20a130d216f4cf0484c306d33ccd45429423e699561ca47c57870afa0fa668a130c2ead196b18d39a47401af21792ae5091f484cf5dc47c559a50e1275692ec0769695dccf47c322df96b0ab3fc644cf5953f)
(br 123
(k 8 14 0xa996634c1064cde90d28f224595132132368704b0b2a1964c8694c913e1964c8da0b3324214b713f27c4566415e5b845ad69084f832cff13e45833d7306789f2cc5d95e0af33ccb59c2bc668234791924296e0c96446458d4ecd13741962cca50b2afe4fc32d772dc15e32cbbaf21a22965a966679ca2ee6bcbf8e68bc95e518b59772a6153464205b579c4e9792ec5dc23e1b4cc93a6e93f19e698bb8a9a3e2d619e47d535cc1ca322689221a2b488b8d1132ccaca599c22a62bc274bb8a5ad27f854c9313e69821caf2a65d84e92117232436e2b8af266f682b8af0dd4cc490390d11c4e0aea5b8484b50af16732cd133cd5)
(k 8 15 0xbb89716e16b24cab99e19e2761b8d11711a27693e19e34430cbb2d60c35dce51771867895e013a26444b96539866e99316b3c40b593acc9ba16b27569384112264dd05b9ba7282dcd104faea344c13b4d30e69a61793365ac87068aca6495e2f22f2de8659af30c2f2908b32bc654b59790b32f21c85e58f2d6e0aea728344d78b2bf2418688868d10e56d4e0b2e1a232ec9af2ba9da67a1e15e19a6e8ed0baaf20a15d45acaf2cce505dcaf13672843caf1366e8608458c147c794728f12bcd106e942031ed2a1ef29ba57ad66182d652c793442d6cc8539a26685ad9904394e689820af334e10cb8d15d4ed0d13c4cb3fc0d1374cd0689ba6082f657aee374e509dad625c9f88f06e9865788b86ea764f9a613f29c1c2167794dd30caf2ec1ca0698d62b9bab38728dd6bc394ff0e50bb1ca34c2ec744908d626caf3757f2dcfb)))))
(br 96
(br 110
(br 127
(br 104
(k 7 10 0x214579365b811a4ec6b39cab0b7025daf122ce88215d2d6bfbca04b90a5b9ee5985982bc6b06b59c8f84632e2ee5eda50b2af643c69457ace22857966f289b30c1565d5cb0f709f47c538f211214e14e4f8f2b28ba845af6d58538b390f1fc4588765ccb)
(k 8 16 0xb4b4a1daba864dab1cd1321a5356dc89b3b5975f42d2d287d9975d459c32d975f48b1772e62eab59662e65f42bda50d918cb58b58c89f67392a16b2542665086591614239c8b96b2cc0b3214144a1824412dc8a11e41660baba9a12844900ab27c7f744a13246d02cce74cc7d8ce9735ac9573477433a44b8214232c8b0b590a59852ddd34a1cebe88908bc2a2fa43d75734b08da16b7341661c9a516b7342cc8d6749526409b1fc3586c94e2acb08538b715e4a88b3ec31eb98599ce173734bea0104fae6ceb2e9980f253996196cba2e19d214d1ad622b322ca254598764b4b2e09f7046f434a2cc64acae6b2ed0839c39de36fccdb22bd819773565764cc9a10cb93f26c2cded6442d64c8d784d85e1c4648d7966579a16758302adcb35e4c85995e1972641365995ec88c19976657f0cb9961667386946719726caf5f55d0ab11229c14e61b1e04d8d64c96b0e70992bd5d2cce5))
(k 8 14 0x2ae5fc9f17d13a879a616e4fc0c1afeb9942364242bfa764f811abb868ad65582ee16b59d7b1cc224ab794c317f0689121a2b2b5e0bb6bcbf9565b95e7d84ec15e8b97615e54c4e9664f8428bf93f26c438344bb1465796e7b8132254c329c214b70a990a32c5753b27c4fc7313309f17d484ed13f5749d3ac09909530c254bb07b13259b5e578bb97b05db5ec1a7e0c360c37ebb97b64426630c5d8f2b9a3e1a221c2dd2115d2cc27e1a24f85f2cc910d0a422d659af6bf84f86196e10612a5d8c32bc65016b70c6f2bcb30952ecd504cc439964f86192a0ce5acb32744846883b4a116613f1c4fb11f0b327d970bf93ebe9220fe618768d121c1f64681adc708d0da2f942344af2ace7))
(br 158
(br 187
(k 7 12 0xcb3b41c4649f60d378c6586a8e52bc1a26a8e559433d733dc1462eccf05d9860bb34d651dc2e6678bb32c5acaf3bc3bc4749996e16a3b4cf3ac6743ed9136e18f6457b0b313211721c33a99b1e0d1474b382415ec78235912fa8b8fb12599033cf91423ec76b9a19eed8c1868a3a2d45eccf6fc382c7ad6d28b58b50ce8fb2dcd15a4e7)
(k 8 15 0x13e1171cc9334c3ac1dcef30c1a261826449afe699ce0cba76b9839d7363c3bc67835e998d12cc619ce19233ceb60c1cc30ce713b12639cd31d6bf868469d995ec3ac344574b339d7f02344e9cec1864afeb483458369472c2e459b5e16ab4afaf28de09991e5c8731f619e7582bc738cf645730c799e45c60cc79ceb881eee18af0e6738739960e71ccd31d6bf8578cf067b2e738eb09f9ce3ac3accf60c2e673b1e1ee3ac23acc8b4b4273afefd8cc8345a11a731eccb2e1f2d481a92ccb939c33ceb60c6a4cc9e10c788d345a15fc0b35fce39ce63d717948509f0b88cf3b472a1e0e2324fb0cf0cf5ecbf8bfad67b8eb26c15e7780973bd7b2fe9d86fd912feabbb23060758f15eda53244398f8545ad9d68c34e63d9918f0eb1bf39d99694684c7b22322b88356e6b421f668cc999f674356df9a319969c15e778e763d9160c6946496b5cd61))
(br 206
(br 78
(k 8 12 0xb59de22e166b59ce0b339c450e71de9081fecb93f3ac0592d4b59667382f9deae86189b06993e12e7b94e1362c86c9427c8598d51d6142738778999d6266166b59ce2c8136758ef0b539d790ef5ad21060dbf2a67585081322c96a5acb339c306999deae8778e70738e2285750738e2285333e4050619de14a08327c619d60b24845fd5d39ccb026647986779aa0e71e52d55d0eb4843acf93644d030cd93ac2666a88f9a6778438b31aa0c32ccd939c95)
(br 102
(k 6 11 0x998f909f0cf11727c5f0452ea4cc050a119e1064f8a513413e68857aba7f8ba93315e6a9de2766645e5211835747f9d615619699832cd10a15e5750558cf1a45286791a224af3942ac528234b3394f1)
(br 70
(br 188
(k 7 13 0xb0b260fb17639c4c9a61773ecd975426419b6ada11d63b961066dab684b08e61ce3bcab4840ff3b23b9d6306d0aba1a96845dcd0ac20cbb26738f11de559a21bd3ac32226634b3ebb81dedb9332ad93394106d2869b361cc266c99a52acf9)
(k 8 14 0x36e738eb1f2cca662d2c880ef63cff4cd93039cb36accf8eb0729a3121214a59421ee3ac9b3641de4a8f90ef63c1deae8e21de9081ac2ecaf39cb33543e4332b591763c3e4ae8e22d69099e13247417642ace04cdd1575af1f2b983e490b4ab58322d7baa1d16bd9f33264d613458306992a3e41564b8b734430c698348559ce6890e22e7547c8789a257445c2bd5d21dd10f71ce0eb3fc73aba45cb596611764c5ad9963c1831d673aba342b5a42bf88b9330d31a11c4fb07790e2cc1a32bcdb98f3644ccd311599077b465ad210d09f645c1d6c7a667c83bc7f83fd331158f2422cce50ff88a3b2744791333ec694b48e8b331089989087390f04969073a3a0e763d331ac39cb30d922439c950619125a44d7940f2788e505fccb9567c834c791f65b9ce2081ee6c96e3e49b34577))
(k 7 13 0x69832cff344f10b31a209a32c2c9211f24282ccf902bc5992623c790f9244d12d43e410e559c7344a50bb9665ac7d8cf1a61a66892a7387f8d31a1306d182ea47b1e3fd333ac47c39c4fc3fceb2657f2f21324cc23edeb42c187442e673b4a67c3bc73a7e0cf694cc9d6685832f20eb264394214e72bd7f1355d))))
(br 74
(k 8 15 0x34c16e428a119e153214d33ac14b63c52d7b3263065ecc9acad482fe60dab2f6e682dcc31a668b422e25fcb9868af62663ed9364411b008b5ac2cc9ce1a9136618e51a11a15e4bf8bfb321a61a63b8679422bd913bc2e6428b99b22f69d9530cc9730ff4ecc917333c234f69b2c19d619709daf6d0999734296cb8cbafed48de8c199b68579034dbf5fcbd867b060cf60c33d7b2fe4286993b0b3132508698b21a642b9e0732e433cbb17f34c186f68b52cd1f644e757434c778e512628433ca59ce13419734621c59b9aec869867a0976579100af2d2819e758e73bb0ab3219929626d6502e9a733cd1942d483243949b3462ca1a6cc8678e71caecaee2a8758e7465911b41427586f51919733237ad4a963226657739d1d0d50d33ac354e72757d)
(br 218
(k 8 11 0x2e23e4528610738d93e4908678759b2b896a1d60b339c2cceb5c4364f919105c9cedc8224696015c4d92d43aca50743ac1990d5e9072aea0cb15e778e5664610a516b2e414a348850d40cb234e5195797742941fe7590a0cf2ae32ceb1de388645c73522ca6bcc891e14a658f109985b94e428cb3ac65734cd0890cf0cf26c65a4239435ed58678bb8ef32c73af6b882ac2249f32c2ea4494e0b59a35d58f0a55e4e50b994e1ce6586bc8f5d52107111a13f5ecfeb722ea352de86594e42ae21a8908c99ca0d2224346c79793945cd215d4196ba8658bb8a70a526dd50d4aeadcae2e681a4a5171805fd074ed)
(br 50
(br 242
(k 6 11 0x6bcc9b525e410a44b221a16acbda013220c95ed717341fd6a4d15942fe0e7171364b2af6356336b2afecbb5266409b594f3afe0d98049d0ed2326488aaf2c8aba0991b41a63b8e708909f1fe4c99676832c9b2757d)
(k 8 14 0x2fe67cbd8bda9617360c5ed8f6a433c30c9f8d16bcb9b3217b5c4cc8d16441653e490b52644cc9d608d5c4f104cb520cf6f466da1484352bc9913440cb08630637a72d8f1dda127e352d7b5613621437a658920aa64af6b89da199115644ef0d30cf47c32ed0a961964289d39c306d09991a3644eb5742ee668998a507f8b726c9d3ac2f26589d39c5ec6f4d7a421ab6bd713b57d032eb9aea1a2c880e5831d6ccb9a1bd5ecb281ca345970f164c294e0c2adeaf2068972de965644ed034eb9bb2cb81d635e738b2b4e37acdaf6cbb5266439422a5a5730c310a26d8373c3067789f9ce8f8336bd983855a36455d01fe7857b32650b2e17533c3b49b1a4b485d59731e2cb0885cd9731e67d4b346d48ee8d7a157345744cc72936e0b321d639466472aee1834eda364439c264e517733e1ce4cd933b5b95f5fd))
(k 8 14 0x6891a3ac6a4326bd9773fac8b4a1211212e2658645ed345a53b465cbc9990d7b7e66cbc8cd9eb35ebfb520bd996166689ce3945ecc197905ecb539c758e52ce150eb18339ded6455d0e713a32e78464dab3b46787d873a666aafa1a23ec1f6b88f91961994ccb59660b31560e22cc732dc6a8a5344e70fb266758694689e21af63c5fccf97b0bfb565ed4b6843445ac68b1ed28c79210c3275993bc346618fb2667599a1ee183694cc93f06a57b235a139c2445a83c91a778598598cb1cc35e6acccb06332bf91e75860da527e32e60da117f3bc694d08d29a3644eb76432e60da1075966c8bdaae82d4529d614a19f6a44f8a53bccd030cef284528ae96a6781deb98e74cc7d9aabe85dc8f0e62faba8d28695af1a44c9ed2ead4827c8f07791e678778eb32d2106194213e4d830ca11241a5124a13341a16a4790d48d2b425089265ae232e5c4bc99134210a1a43fc996a4d13b5cd)))))))
(br 76
(br 117
(k 8 13 0x136bf85fdaf4fce70bfb324fc9f05992e2ee5fce70739fe5fd73177099aeef18bf9731331af795776cc5cc73b06ce8bcac25b9b20e70b71fc584ba93ec780f7066d993b76ce75fc09d5e465d5d39d0f06e9661ee5a9fe6584fdcb1ce1972cebe9730a75fd3b05a93ea99a619943c5746e93e21e2ce63c9f54c2ba599fe1ba3b4df83b5835948e890aee5b9921ca6645e5610b95d42ec0e560c6b39c53afe1ca332ce85caea5fc7f14b1992eacb8a59761a62ee3757318352d7f27c1ca52c794dd574caa1e1b21ab32dd906e9962e62ee3759d3659705a9ca1b235823cb575ce73fcc3)
(br 115
(k 8 15 0x3542ec619421ca6585787d96e6884a8b71a209b11e2bd7d30c47ccb02bcab3442d4cb64ca50bc97560c1a27b8689e22ba27c63caf3657b07f98f6956b07baf66548b94b17931a1eebdb22bf899807d1ccaf3645acd50e516b3545f6fc3542d6578c333a2d66a9b2508728d319909d23c4cc9f364b706457b4cc8bafabb85d41f4af3c415e4d9ca0f14ccd50f11ca6583557f1991995fc9f0d12bcd90a9b2e69b265983063c9a21e51acc30b71667b8578b30af0dc95e3589d1331fc15e3587f5dcc319672815e9d96607d2bc2bca10795a12bd3b30c3563947905f2ac0f24f9665b9b26e80b64d8b59662fe1f6c89766c85c8b595d2cc2f6c88ae8c196b6fc5f2ecd508507d0f121493060c55b7e3ecaf06c8e56fc3364c2fe6c8234911ca364b32dcd119d16e6a4ba88faee2d60cc25c5996e64d7f34d3f)
(br 123
(k 7 12 0x2bc79374648ae8d10d28f213e649ba10204b8f2bb9a227cd928c1fe2dc22e428b9a76579ba0af0d1224ff03c9a21a310a408d13647296ebb99627e08f4549f97227e5a85fcdd0bfaca9f8cc82146c9ba688e599b27d772dcd30a99aa1a23542dce55dc9f9760ff27c4fcb9868b5e5ac2fe4fa2eb2812ed795e1a64f8688cb3fc34cb996ebb85cc9f0dd4545cd7754cb3)
(k 8 12 0x9d9930574af4545acdd384788245651770b35fc7693e2d63325ad770ce8921af674d912e2d66e9ca3c4af09516616b1ca5785ccbf8f25acb73750f34c039b3a25c68caf39577195048b3af285ac6b3942e633820c6759c5cd6b0a12cecb9b26e81461fc538f216e16ed589d0c997727caf364dd166659fe09e8dd12119d990688b3bca33a3eaee1a2254dd2bcd904854b2f6578dd3940c3374e52dc09f364ba8e505589f3c26c8294c3394af5dc734b5a7e5d81b26195e1b24f8578619b24b812a46b1a8a85fcb704a8f216716ebb93b344b595e6e93f34cfb))))
(br 106
(br 125
(k 6 11 0x1b53b34c27eb59761763422ec66b325d42ee12629cbbad67789f34c7298609dba21ee64afe5b85b8bf93f2ece7)
(br 115
(k 8 14 0x27e90b3a0af5c53d04085985995e4dad21766742cd7f4fc09d204bb3742ec438bd82e4bb15ec196667834c729660dd1532049b12223a7f410a59a7a5c9763785782ccaf6bc27a674af5a4734ce97f4fcb557439e394b3059892394bb0bb0b74fc12a5d9ba15e04db1e21c952eccf04fd5d1bad2869ad20cb34c408bd9b24e89e972284b31f433ac7859b2e4fc6957713d33ab496ab585a8788679ca5580f27290f2d4b334415e5d8cb050868b3abb92e07d0af254bb374069b32d386eb1ee49ab0bbb9ac18d382d5752d6c785788f23e6bd776740af5ed8317b326d38bd86357b2e6c9b1ed4816a3d95e2ec0de4e8970d92bc1d1732d23c46c90a1832bc2bcd927c2ec27a579b2394b916b34d972cd33)
(br 119
(k 7 14 0x16b0a993f0c95ac930cf27e5382ca3eaa64ec8f2d45749989dad65c8af11512e12e6785746896b1f425c4fa7a5c87f95e65810ea99a623a2d6438bab1e484cf1722bca314b2fe5dc0f9284f2844b3a268394b94f4394950af1955cc3e57f2ee3185a50f2961f2bf97723dd90e53445a42eed28bfad2698539b90d3372379612eeb9ad661833ce5072b06ae8698e50b51041f57515eca831aceb4a177675690b08a360d735acab)
(k 8 12 0x2761bab589996b04ccf96744a8618578b75acdd384729a606e95ec18438e55741a10d109257b1e70867575395950c697559469421c788e5634bab3a34ab983c58d0a73342bcdd63d6b33c0812d58f0f118f22c870e501a4e52bd7315d43cb305995e2d66e833d6b3c4cb03589f1f40d63c8917942cc5a8d13c42bc5982ccaf5dce530cff03795e2665d415ebf86eae62d815e4d97360cb58de1a21a2d09752664b96e0b708b2bcdd0af13d116342d284e8d0912649feb487f84b96ebb85b8b917d05195eae9212d4cf32c27c4ec8915327632c4d96a2ba4f4b9099aee2feb596e698a989d8bab2a5a860cb72762ee19ec68a59badf8b98cf1734eca9b2a68815e4baf604f8fa8f9690af375730af09b0972e6208af2dc67b0606eae636aa6ae85d4d29a65cd6b2ecf7))))
(br 91
(br 186
(k 8 12 0x2e48516a8691d3442d433a4e9920ff5945cc8517732ccd3ac5e433c26b9a19b382485716d44fc34ccf07917275a1a768d48cd06599a1f5fd05289117276865965335b505949133434c284cb2759d033ca17e4e0a1a7282f83ecd177c1a25784d8758711e45fcfb0f917c853243445f48106899a2148907284f8cb2ec5702ed0f32c731e4a515703cbe226866ccb1ce192e68cd83c9cecab3a0a70a76543e8ed1e43243247d0739f2ca8ed17c8527468c6546ad7d1ab2fad18395c95cdc10ccb5e1763ad8f0655af19c7c999242bf875b46e687282159907db0690b9a35e1cae49216559d284dd)
(br 176
(k 8 15 0x3ac1f25a9ce6c87599216a1eebb8e732c3241cecc9ba0d345c539b2d08c887c8d133a1f2344dd69435e7b93f6343840a710a5289d1e4dd0853241a61927b90a68b3221e634f98d2868b1a7b839cd14fc17b635af34accb421793ac5e4b58b5b324fce70739fe1a28f9eedb8ae13f13e3e4345773dc34c3dd3d0344f771c2f99a7089f83e87d94a25424bf21fedb9ca0d92945c82044d87f85ed78b591e689ce0fb0fb0fb344893340d13dc8532439c950689ce27e7b8fb294dd20c1792146599a2f2648759ab1a632cdd0d339d1d17713f0cd5943ed771867083ec9f0c343490895030d7b3065dc60cbb85ed787b82247d3ed67344dd0dd0dd59461864cfb5dce50a527e186344dd39caf)
(br 206
(br 66
(k 8 14 0xf936e5a83e5a53440b6598d31045cc3457720c999ee1a60791966686accb364ff0d10d1484cc8bb8b31a64842eed7b32228d29210999f2cc8be2e6266635771af1a5332518b9966c182b8af5fc793dc1776bcaf1fe1a619a908c95fcfb374356678364cb3fc7d8678f90f945c1babf9f66984e8c1864b326e9ee7086c86cb422ee0a779c35ed29997ccd0b062b8bca3a2ee1ba364306b9b32c7a667580b5933664492844cccb374166b5850a6611d26cb53641667b8d906b09724cd3344e7)
(br 46
(k 8 13 0x1b237aae86eb1a2d6cc81ee4e9c21211e4dd0a7365a10ff08f9b21866fcbb39c758ae86596a7bb6e0d9634cc82d4cb0eb3243ac739b2db84883aca7365a11044fc6acdd1ab13f635ed0658b61f63dcbb11622e5ac5a9a6248bb8f73062ba8f9ab19c2ee7082847919a6e85dd1f02f942294dd365cd0729fe2ee7b823e5d98673b6e0908f26e87b87b9c266860cf7365a120c04499a7f8fb374364e70d334675a3a0729b2bb90f1831995dd1f032ce564c1ca6e847d733659963d33)
(k 8 13 0x2b93a16a8e992334eb0cb0811226682bccf284e506682093a5985dc9d284e10eb0f75dc21a3942d42d5dca113331a47cb303e4b539c4cc5a9ee23a4cceb26cd903e90232a1f4891920f24a8578bf88b82ed832feaeb5e242ca8f239a654468598fa6c83923e9061f62547247d2bc59d33394a111715d68460c1f56b0bb30647cc315c22e3389b2d657859d954cc9d3743845a8eb04cceb0599867393a6c85788f87d9ba668739b223a4cceb6ac39c39ceb4fc33c5fcb59ba17f1a25ace145c7d84cc20aee4eceb016a35aee689ce698d38d5b5e5e46ac39db71b71b75a4570dd2d257afe0dd33c6bcd902bdaf375ab0e49ba1a26c8488499b30886ea42d2b062fe5dc2ee689222ca1cebf9776bd8d3dc71)))
(br 66
(k 8 16 0x4e9a68686587b90617732caf3342d6e68f905fcc89eeb2aba3422bac68e08f965466cbb8c699559cb9bf23c81a2c68cdb2a7b8579f6908d289fb2ab49ba1763341777e479122699da0b9684322634e1183324325b71773061e490b422b9330c68f23fd1d3ac121124a10b50bb2747b9960d2a42244f73442d4244d134ce704fd9b17b5dc5fcd59733e4f70f71f610d644b487fb364f866aee3e4e107ca1e16b0d12345fcdc93b2e6518d366c332b99f21a2bb9ee04e9966c82e651b361a2bb9ee7f85fd733ecdd0f915d6841f6bb8ae4cc2f2ab9731733fd1d3ac1f47d8cb0b916a698166b5859aba3e815c8e9365a9b22ee5fc578b51b206b1e43e49334cd139dc5)
(k 7 11 0x2945a8754d327447c418af3340cb15c999c23342d4c93ac13a2d4e10b5344e70a10a14540ae6e4a50a30952bca11e4668b586589a2849d3742ba7b8e707d3741dc1ce579421ce15c99833c9b24cd123426c5986ea2e04f9023e4f71ce3e82cce730c3dc7594e4e86887d1216d46350d2d4d9)))))
(br 101
(br 186
(k 8 11 0x1a273865c999ce0cb933394e7295930f70bb39652c47d7d3bc1a25987294a73aee1ce3b410d1f47697210d2e40fa2a871324b53c41663e82ca5dcf72bcb50ed294e533c13a6685a9ce10f19acb9a33c5690cf14b17f764cb9860cd30c434b565463d7902e4c363d33072921067b5e5cc1d6d431e5a8b9434ed3ac30c21e429921d61d63c839d0f214668485571767294a22e102242648921561b4ab8e2121294648539024293a0bfb5eca8b58176738f23e830daf1335cc65d7d65476b820ed1af31af083b4797250d19b2fa186d58d197f635211a3117266d7830d9772d997344347286550d1cae483e8d784289f5dc5ad0d7359916b4859d284dd)
(br 176
(k 7 10 0x1930e51eebd85387b8ea35e81567326bb86acabb1e0ff30d7b0cf1ee1a2ea8cd326bbb4616516516a30c8315eb9b2a17763c64ddd19347464d8d072b266859d5e416566515034cd1332d2b420dc8dbb6ab283bccd695995dd6b)
(br 206
(br 66
(k 6 11 0xd08b5863ce74cc3f24843fcd120c384af266caae61921fecd88ba3a22e384688b539d7f0eb12164c344aeb42bc85a8d1869ad68687b9971ce1ee39d6b027ca13741cec79c299b320bb0ff1ce14bc619a59daf34577)
(k 8 14 0x3acb31c222e558cc8e530c4cc7084b8ff30c891920d945c5ac8b0d930c1668b8c304f95e2ee998c3114cd0b319a186908f10c33648d0e51661cabb833599242156729ba3e942117266738eb2d209f45c99aee33609f45d772bc0dd65d170e74ccab0e70579ba1a670a2e1ce3e88b2cc1de668d91ca0fe4cceb30c9d0c90bf9d6ae833d8f14b2ee599ca5a8538bb0dd2ac1e23c8812cc30c384b32246486e9792422423c48b0890b59061ce43d33375990b33dca10e50d91ca4b83bc70992b48266339d330ceb0d90ff384b32743244e8cd07599a8687785ad8f2f2db877a667294a077aee0cf1d6de8a563ce52ba484b517426666830ceb3643845dc5dcdd1e27f8ef2bc374186759b216a458344dd1e209d3850f1de57b7a22e32ab983adbd12164c66da15e4beb5616a15e2ee5a99e1ba344a517910d5dcc93dc1ba2cc6691a1ce2bc29cab27439cb534c71))
(k 8 11 0xf736430ccd05f4af45c2bcc33740f72bcd90374af30c34cab3342ac1e41e4f12ccd12343642ac619ba0a72ac598119867093a0669667b8344ef2bca50ae9d65dc2f2bb8fa31ada83ad9531a8696a0679c2878648d90ab3342bcbb9c219e5acf13fc1ab5ecb999e19ea982d4b999ebb9ee05e57333d533ac1f4708b916a0d32e434c3c96a689ce0b33fc2ec5a9ce067aa67587fb5645839cbb0ff3ac9d0b5b3619e7886499b19a384789fe5785741ce87bf23c8758e75a4789a6121374374a505ecb53c42e6459ba6786e8d139cf776485))))
(br 186
(k 7 14 0xce96a33c5dcb585ad8f1422e5df0cf07c8e26191e3fc30c6bc3389d2ed5333447418627caf16924ccd3440d3484334d177421a678d30b307d33cd11c4f10d113f34c16a3443eb9a2e2485b50b5434cf3b405d63ca11a62a618619e42aca0bb54d570cf14b30ca133455c509927586485acb30cf2ed732ae1fe3dd1f0ab0f733c3acc32843347d8f72bcdd)
(br 176
(k 7 12 0xa730c7787d864cff33c334ef0cf1def095e0dd3fc3340d15dcaf3645d9f61a208b13a618bb95e669de0668ee13a6dcd09b2619d6cc83bd6b0689de3ac2ecfb5dd3f18f2f2276b982586898622e55aee31e21ee9877b7e21e3bccf5acd309db7e5ccc1833d733e460c192cc98d5ed6505cc3db329e8dd5dcf7)
(br 206
(br 66
(k 6 9 0x13e6884f93f09d9ba7b9760bc9bd384af15d0af5ac2bce11e27f85796b1975e42bd771952f265cd7ae67b99e1c20c933cf106e8912d270a1e16a7d8324b30999b25a9ee6983ec539762ba59819e419ee4fc474d32d4eb)
(k 8 14 0x4cc499de69869823c9f96a2bcef0274a130ceb33412a09d2546909d284eb3242ec618af0c326c3dc30ceb28433cb33642742748905a99e106759421fe2ba7584e9ee599c215e1161662ec830f72bd732fe21e15e7bad61a69985d9f60d93fc758579f6619ba0dd3ec2f27086e9fe678669de0eb30c9d06e87d8eb364c30f116a05a9c28795e67b7a1d69f82d42e6cb868aee5799e1ba649ee0e133415e6c92a0dd30c9d0eb2d454cc998f1175fc54c486055f415365c478d130c55aef0f88b865d730af1e2bfa762fa32eb9aa609f1c24a83acc3274344b55ddc5064877c0a4786eb2e2ee6887795622e2f2a993b2cc27e3b8bf977364b569c24c3dd3b11736427e7d8ef2bd6b34c7107896a1c2374c30eb0d96f49d0709fe3bc75b321de3ad3f17316a1ba5d8384bb166649ee0b584791a224cd0d9274c308b99a13e6c9660d91e24a89d3243ac388908d920c3ac6ca3a4ccb534c5d))
(k 8 12 0x274126618b534c5dc2eed1a2e578324eb1791975fcd34ec1de6687d8ef2bc16a2bccf1a2de8758689de6985dccf1662d4374c93dd730d10cf1a6788dd47c12a578c31f60af30c2d45989f1772bd1734c19e6993f3ac2cc31a8696a7b9b20c93746c89f84ecdd3dcbb0cd95e0d9374709fe1662f20573e5cd15e3c5733dccf0bb9c219e7882f2ab9733850f05fdbf4ecfb06496607d364b511f2e4f734c54c2f2a9aae1a760c7f8bcaa6b982cc9f0b53e45e5534eceb0dd04ecdd3dcbb0c919a7583ad3f07f9e22e655c7f9c25785a8e10d1374575733dccf1792d62ee5e4326648758ed2d5f91e4266708eb5a42e4910f73c4d376485))))))))))
(br 184
(br 181
(br 199
(k 6 8 0x27e5ece70cf0d34fda50694c139c39dcb0e48e6b32d28778608f939d8768427a634e74fd610f90768e18e132c634d533d0f1c33fd67)
(k 8 13 0x59cb906699e21e21e588459aa39cc168439cf9067a1e39c31a9f9eecd833c9f9aa3526086793f53da5065cd319732d0f022ccf16e699ee0475fc6b4be873cc15759739d6909f89fb521824fcc91870cf16e69ad27b8c682acc116218b5a4d5574a99de19233654d693fc34234a3553f061db36849fb525c8584c13e41ea2fe65cd335465c589cf304a983dd7f17d65d4f5a4e717b31a06095ed0873a7ec38585a11f2d287f8e70c168c3543fcc126c1067390ab49b2e383bcd50bc8f92d2a985dace6786787698205b95aa79ee0b50faa99de698cd86a8cbbc60c6b861da60acecdb4232e53d6932c3dc5486a95e0be95a679a630665cc119754c1f2c3ac273860da530e30e714b087d9828684fd874f419b7648513f3558d365b90c18ff1eeb38ca98331a30eb087dace9f843d67187584f90c1afe61c6c46a4d5182cb9535a573))
(br 169
(br 96
(k 8 13 0xbb3dc1522e4d695a316ae9ce06195a5b4e719a1ce688d906c8619f2d5873b2e0d2335796cca5069a1e15d5a42d5773dc322b68ad13a186669de1866b43c56d0cf3c619ec5aba759920758e2d6886b221de5dc33ceb6d43bc3bd9307a9cb3264f9d62da09f34c778e73d4a90bab66274b96a46d40ba2adcd64c61d77064dab2e6c382b4a9645bd5e4ed067a1e0c632ceb0cb877b5665864cef55c3dc778cf3d465cbc878d79844e72c462c316b68da47431634cef0d33ac7395adc86a8d68b7aea678d31790f55bc5bcd7b5665b46be85385dccf28c39c6a9660971775ccc31662d22ee2da78852aea648d97f45d039eecae639d9717d2eab4873aee3b8574eb1da1da39ca923a0ed6a45f4c917d5a4f1068b32306b487a8cb325756bcff)
(br 106
(k 6 11 0x908d790e5d46c99e5a45b4f90f10f13bc5a4e71ee2ee116678739760d939cb3205b30738c597533cb916f1ea32e73ad22ae7cafa1773dc5b462cc8ad23e4ef3241b2bb860d755a4ff)
(br 86
(k 7 11 0x3621a6344a90d35b41a4790698f733c1eae09912e6bb8ba9d65c8698738d33c434ce10f52e41c55dcd318729e1a6619d664b720c39e230ed89961da698c59b133c63434d910ea9dec3aee196334758598eb0cbafa2fac591d33cd364d790d30d36bc1a27b8cd0ef34d770779a6c98384a70dc992474ba98675b32306654665753160beb2e788de97d62dc10e764569)
(br 101
(k 8 12 0x3566342a40c93aca91b5cd1691265f4c69970d92d27359320c384384a90b5324324332758da1de41bc61c28e8768c39d91e41dac6b860f73fd973c45dc1ee41bc61771d63c8a902c4eb1b4c97342a51d1c5b10ed0ed69c3dc7b1692ee1a63dc6d78c1da64b9a474324769e235264c1da648a90759a63dde31b41a339ad7b26346bb96920c37ab78d5b2665c5e58d0ef61cf171415278833cb49e22d2d99260f12ccff1da0c39d676992d890a1a219a0fa788759ea548678c39ce3dc294769d65c8654c39d617d6bd93054b226e464da95bcb29925a575)
(k 7 13 0xd932e31a0ef34d570a93d5cd05a4cf3d46cb161de3dc6983e4d30d320c1da664d31b5cd0324cf3ac5e4ef23e1da1ee499ea3658b0f70c934cf10759923441d622d9918d3dccf07699269bb2428668cc99e19e498325cd5941924743bcf134d570769a68f80eb7348eaae47cd30c93dc710ed1fe1d65b434ccd1da6490ad883b4d10ed59466c3bc324eb68d5707599a19245ca78ed33c2d4768325a31a353c7691e698d13d575)))))
(br 178
(br 96
(br 127
(k 6 12 0x6f46944d19339c758568d21d61d63b5a93725485b4eb1aa6482a5cd1795b48682686510a768186778eb334768562f23b5bd0352f9b2ebdabad08334ef0ad39caf0d94741dad499910d5a41b53226e4735a9174ed32575)
(br 91
(k 7 10 0xab3b40a73b51734c142419753ec0f5192c58af2ea6a8868469062bcd93dc21e319cb36630c2e6d9866aeac1862d730c334c7daee7588f8d3059ad21697b42d4f437262cb90d9172418af234344ed0b90b512a688d9474e7)
(k 8 13 0x569721932a47c8ae9062bac5b4e354e70c30d545c2f6ae8bd97727a2f6ae8da1665e48d23a7381ea1662150d23a6ca2e2ba29666c9e85e57b5746d0575791665c8bd9864686947b474e724da105a88d15a2da14b6c53d69c6a9ce1736c4d28738738d16c46ad4f0e745da90e70e70e7345b10e745d9916d5e46f02e4c33ac45c0ad33c669865d9de2eb1e0eb1de0ad362b6af20eb60d5d33c19a7784f88f3acc33241ea69878cd799e19a18626d8f0e721c7a9561ce34c736a43d43d4cb18f1750eb14239db33d411a7390ed497205d8be29c4d8d79d615a284668873bccf18f077bb2bb986648c9977054b62de875bc60cf067b06306cb8d8b1ee6b261cf362d282adcd64d7720c5dcb695d16d2bae78875cd6acdeb4232636ad5869d936f4356d09938058b5e4ed)))
(br 106
(k 7 10 0x3427b9a91923e43242da669f230bf20c93dc33c7c9a519222e19eae9a6428ca98d2ba5b4cd66416e0b31e5a145c7d83246996a5683dd3d073b524a86990a2d55d07d1912b453cf52ba66ad21921ce9f8f718d07d8fab68c6839c7d5b43dccd0ada10324d33dc63c34cb339d8b0f70b910222e4a824c7d2cce72bcd9)
(br 86
(k 7 10 0x1ead8839a5b4b56c41936c4eb1e4c908b27e192ba86487a87a912769a654866cd31ee19b34c7bb4a1d6de86aceb19b15669b26bc83c87086e4c3324eb0b90f21793846895237a2243c8709525b82ac61aee649a6044ac2708648511751ad2dad8912778d29791f623a2ea508cb30ceb3359907599e39c4982ead699a7f834ce71d65b878c655f96448693d32569)
(br 101
(k 7 15 0xd90af5a419e5c90e0ed33d790e72cc3b4c907b992166bc8384af5a46e4cc8bb8ee332ca8ab0e11da1da648f631e5dc63dcb0c7bae59d9b0e705c8576848e9d63b864b2a0e734cab2dc45c3ac7baeef190a06199a324eb08b8c3334ef0eb1a6768bad88356634c7972325b106890a1fe2f2bb99acc82f2cc8d33ac2e45a9ee6cac223a1771fe758b49de6683acc93b575)
(br 91
(k 8 12 0xed1a215e698344d30ed1d643bce0f722e6c82a4e7344b30eb2ba1d6668ed5e433434ced3242bc7b8254d11921da5486796a698634bb9a66687f833d1734c7b83568799e34ced03e4b9166699ce0c9082d0866a3a7590a0458a933ced0c9342474eb175b10d30d123a428b50d89f25e41943ed0d36acc99a16a33453cbc90a7582e434c5a9f210acc9a273839c698f72d4635a119911734c25cf762c39c2e45a9ee418738f72bcd95841920f52a4c8969334eb02d51d344e7075aee152d4834c2a4eb325b93b575)
(k 8 16 0x2cc76a2e15d5e47687b9926783b4c93fc31e3b4d30bb849a2e6985a9eed382bc7b99e3347b0b91933363b5790ff1da19e778eb63c3b4c902ccd345c3b40ed6a4bcb9a4758f0ab684cf0769927fb4e1da3343ac769923d90a1923342a41dabb9924741865c861992d09a62eb621a22d431e618ff3341fe6686699275863c5c979192d88434851b50c9434cd664e11170cd3066498f061b4219e579fe6cac20c799a77863c649867585c84287b0a9174c93b575))))))
(br 142
(k 8 14 0xf91f63bc03559b24cb906ab1e678f934c354d90214956a42344e89505b83a10e56b725c8699f21a26c9827386c8d08eb0cd2a45cb620952e40d09663e9ce6c9aa1991b27583064fcb9134296d48215a92e49539cc157432e1b2d19793ac1a6d1979030cf91b2d19793accf05294e1a67785e47d8a73acb75dc0bc99e7082f23c99e789a635e3c4126679a677a2e100b36bd8d59cd63c31e60b6a1de6357306a8bd873305bf0f939ed5afe0be98266da13660dcb570787c90ec7b2e0eb2b57939d570ff02a4cb5d45e4ad15719e32c61cd9304eb59c0cf334ef1570e132ceb0ccaee31e654c6b261d6c3af21de1d63bd570d105b9a2609ce7c87d82e634d8f33c2941a667b1ebb9de2ea63463439033269c5bb1e60b6a6348d0b3384e72e561)
(br 171
(k 8 11 0x5ec2b43b4c117d6c58f06c4deb1ee69f2069b22d19b35dc0d38ac93366c983847a95e5d43c62fa61b1e11ecd8618788e724c64430d8f2ecc16bc0cdafe68dcd5d4f902bc789a6cdb26d581ce3d5991b21da3643642f0ad3b26c5791eade869b26678699931af1f634ccd5dd8d0cb0d30cd14e6585b4893557706a9a60d534d7d0ef1a6669f219a39c1ce6586bd9b28d0f0648f2073adac79aa2dcd333c32c578f51e209f162649bd3b43364d9b95f466d5d305a1)
(br 199
(k 7 10 0xb11863b43e4d502a4cf384cb0b11661aa5dccb06a5af6acc33fc1e26c82dc6a99e2cc7895e69ace0e734c1aad59756841ce69b7a35260c6c57906adb939daf0e7684c10d33e54f0c10619a6708678d33c433c709960f134cd9069860b6a326b68c9b1a5c8634b31826c8f939d61)
(br 122
(k 7 11 0x5db065dc64cc383fdb95dd6d0ef07bb06678304d11ce33cab19719e304bf996a784f8e7066ad230667b622d21693346c99e6a8c594f0c58c5b5665da917f665af18b3061cecbad21b20d933c7b1aa30ee789b1ad37a58b4260aba0d90b48c1354bb3dc35471cff17608b15e6a9666786090f04f569354f732d67)
(k 8 13 0xb3aee27ab485dd6129e77821a57ace2d2c38599a6708ed16735e29e1c2b3b420cd9c2b3b26d581d4d11693c45f4d3034c9314a688ed32c274574811b95f4684438b488d1a6598d088716911a34cb31bcb935434214a568548659727682b5b95f54f0d08b94f5610549996bc66433d796843424997d5a55d304e716114a1961ce3e434c1667b96e32dd92143e43e4b7196b08598c696d6841967b96e15e648679fe6a85a49f0a366c7d8f90c94f461c68461def1e4cb8fb1ceae982e3834ab38bda9e6096106aace0d7966cc852b26b0a7a1a12ce53cd50ccb42b0ada1c51aab3b1adc832c85078b4a29e2dcf91666a85793d0af53c73c6bd4b574c16acd9))))))))
(br 180
(br 178
(br 106
(br 186
(k 6 10 0x16b1647d65dc16b4cd01023e5775ac3e5953359d10097d65ccc83bd6b32a3459d3225685f5c1322087b2eb5995674dd)
(br 87
(k 8 12 0xd48bdb3a1912b59529e2f619d33465c26d9d2b56b0ad53dc102d8871668b83e866b3a077946ce95ab5b322fa3320588fa2d4790dd1a5c15ac2fad6837abead6e0a9e3685985b834daf5f46f03cb3a18467430b3233a5bde95ac6454f0ce9baca92a18207bb162e5a145c3056b0588f20c13fc691926e828c870e2324192ce8ef4541e50f2b4d10a31de39c2ccddb82136c88778d0b224a8d08870e76ec3425ece72cc64a7a1ce1ce4282cce726ca5b3a1a6352588a585c9626787b8e70c13fc9b3d4674e08ce9c16842fae09621fe348c93755d)
(k 8 14 0x1ad2fa02b5973dda566cccb8212a3d5a93223321ce9f82d4cb1760bb1242eded0f528cb73dc32e1ea66b521021ee64b2236b6e0408f95ad7f0b59de3ed770e72ee17f34d172ec1545ecbb81a251ad6bf8f20b728c2feb5976489ee2ba6c819965d6b2debe8d79a90e7068982334ff65d7b061873bb61ee8b96b1f4caaee15819b0669fe33d6b5ecbbb2e1babfb821bd5f5a91776446d6843047a86c8e106794f2d67aa1e69821e5988b9766085693d1d50b57057d0f517f17d6bcb3574d339c17d2acc108f067afa738df8cf1c15bd6b34cef13d1910938a46f03d57d53c2c4e796f57453cb79bf0e73cabfad6e08b5ae62d60b13d4cf0d12d60f51ac4d8ae5b9460df8aeb5e7a99e146bf8648f55bcbb3dd8b)))
(br 86
(br 186
(k 6 8 0xdd1791de37416b704dd8048107383499e3365f4d3304152ce9badc8d68beb321ba689620da4341a2778dd1c43bc674eb2a4c9)
(br 197
(k 7 9 0x8b99b7042d66e5c16941c286b2a64466439da50cd0eb33c1ba4188bbd2332b59a65b8755a505ac6d6943dd9b7057d8040e72ddc10b797f3dc33c878e0afe7381ce5d8d35dcef5ac5fc5b833454b82bea2e3761a63dcc96559d)
(br 219
(k 7 11 0x1927082e65fde9694794e16b41a2c18d2afe9eb620708b96d597326306d286497b6541e56c44359560c3fc53db35fd917b439c334e11ba0dd13b37a6099635a669fe0cd3844f4dd2de010324eb6649f8384d11927b85e5732f60f216e324f718219a1d664a7ebb9060fb1ee5b87b9c21a2304549ce16e1fe5cd793ac410689921926e8bf8778ff3344ecf7384304e72bd9d)
(k 8 11 0x6483357716e0e765d6b80435a65597183645ed05ad7b65c5ad6f0cd1953743dce107b8fb2d6d68c99b337ecc992bbb3a2f243c22c33cd30cf068ae6599ee7084f4beb622fb0088b8fb17b32e68b3a6e860d7d0cf3243ec619fe75835b009b10f717d34d9b332366c89c217d6c45ac65d7d804dd1b5e30dcafa32a645ed066a7632ebec020699225ed9733235acaad61ba32c45c48873b2a6996e19d5ac34c2eece9c23b845cbc9fe33a3dc778e75ad7b1ad3e239ec8a0101febbb9ed693f675957e41961767d83248922e6982d6b99667b8c1a1e7083ed7d16e1ee648be8c91940dacc87d9521c2324d13fcdd78caf))))
(br 96
(br 110
(k 7 13 0xff2ac6182bc558c326cbe87f8c35ae01030d992cc0fb2145996e86853c7d95611a5b9521a510e86839c871ea548420fb2ac434c31a5b9034a7d9176bc3ecaeaf65b87f8e71f65585ac95166618618574b591a7f87d8e72ac090ae844b82ce97d0c891a2fa22b4a0e72ac870e0aba344f5085a11990957a416b1b5c11172d6ccb6237a03fe0165dc15f55d2c43ecdc87589d85b90a7d9361fe16e7d8f75acc9)
(k 8 12 0x5ad8b574951a20da2e4b50d143c11a30d6b17f2ee3242d57d17f0bfabac5ad66989e83258b57471c65afa678438c909a0c2da83255d2fa7a86484286495e5d4ff674cd3bc3442a5b90549a2d086846792abe86987a8952c41ea6758b19d32ebdb42ae85b82ddb73167c86596217f6c4ae83e56b08d2dcd16853d39c2fe9d8cf03ec3ec41335a10bc99aba9fe3423422e87da7a0ca6747a99abe87d85dcfb68467873b161b12f266aea5b820c316c89a17b55d065334c93ac192418ce869192c58a5b421560b74fdb731618b2142d4f41a2ce8d0aba4687585b8eb23432495434d9))
(br 101
(k 8 11 0x1c21b5e30bbb32db82f2878ff3845acef2bc2ee758dd0da1721727bb6e054afeda866af2d085dd990bf979684d30bc9c23bcaf2141ea36a5e5a134c1ba334b116a7b8324669c236a52c9e9ba578e2d8843c45cd31eecb8bb9736bc5ecbc96f0cd16abbbf203caeecc8324b53ddb70f708519a1ea20ca916b324d36841bab58a30669c24481d4cd11a1de5a877877a96548e20bca1e7085bd6b3bc852bd9d0c921a0bc9fe7583d4b13bccd06696217d334a937575)
(br 91
(k 8 14 0xeb4fc3ac70b3227e1d6cc8ae1ba39c1a66e8cd384830738eb34d8b06ece10ff1f6649ba39caf05d8bb9a66e87f93f6dc5e5a110d19a10e324dd1ce5782ee69b361a62feda9796841f2334649eedb821a4f4d1384738cd9930d32acca9ba578e21ba19239c7749e9badb81ba1057f6d4bcb422eb6203acff5dd990deafe7b839c75aee07b9a273afe9f85dd9906c9bd5fcf717f4fc5703ec73afe5dcd30c93dc1d6648739a29f81b2738eb4fc416846bcb787f8fb5dc5bc3346e8e75ddf90bb9a617b5dc386d797b5bcf70e74fda10bbb323dc1cebba7edb90632a33c5ac8b8dfaba1467bafe16b3dd6f62c3843341a6b58cf2a4dd0950868cd5dcd11361522546e4b5b766e8e20cd34473819add9c21f6649ba4295ece8648688c94340fb5dceb3340c92245899a11734c7042e97d334a937575)
(k 8 12 0x5e4e105799a7f84f4669d61164fc579ba64811734d975ac1bacd86eb2f1286e8ef2141a2334ef0c33fc1ee6e8eb325b70618d15fc0dd16b435f30c34f57f6d457579685b10cd0e10e13356b0dd3241ee64864906db834ca907d8f75acd10851ba6485d85d9a233433433cf70ff4fcc90ac2d6598bb0f7324836840f73255d07b992ca833cf70ab3bd6b62c18c9d866c0208121a668f60951a2bb89b0953756b03dd6b2446487b96a0ef1bb38489334490dd1de4295ece81865e42eed08b13d4cd3bc2a63fccd3ac1d65485796219d214c937575))))))
(br 169
(br 101
(k 7 11 0x739eebeb2e2f2cc9910ff05cd95374f70608bb1a6cb9ce3262f2764850bb91216b5dca316b5cd9d16f0b5aeedc982fc9060caa3eda99705cdbd3467faf2db861d795d45dc30ece85ad7730ed68e087fad668cc3afacb830ed69925ac2c43342cc648dad68b583dd6b30ed69021de54afab78588c919d2dadc81b439cad2a57d5e4f1)
(br 96
(k 7 11 0x19ecb9fe5ac306418f10c190621a788d2f481ea679fe5acb10ae8ad7843bd1f0b6b62b99921660a93321ee3bc6d3245e4ff5b4316316ce9b286817c758e733c10d2a59d1995b439d6b34cad0c30eb324b59badc877830cf15bc3c583019e75b2ec59750a93c4f51773063163c59739d7d)
(k 8 14 0xf21d6db8324678b33dc758669dec5834d6d0d35f4f11b71e21ba62c788344f11c53b0f70ef62c3dc699e28fb620f16b43fc8f878ae6d8833c669de3163c4eb064b163c4d3714850f71a60d32d4669de0bb3dc75b6e33e6fc8f8be91f0f533c75b2ec58c382cccf3dc30c334c934cf167461cbc833da330e5e4f5033493714be8669fe8faea1a63ac1fec1b6e1dec58688d33c43fc24c344b31767b83457505d96a3458b3bd1f0c31a633a778eb16b3742cc324c32d61d63bd876b45ac16f674c961cbcb720f73845e5750679d63bd8b655731171b90cf0c934dad1b45f434c5ac8bb3a5e6012540c927cd32a4f514f14f7241e2ce867afa53c5f5875e41dec3b063261e2beb2e7395a0f50f51cebe8c90b31867fb063221ee34cf15bc06cb1615a789a60e0b5a62cf52ecf71fe0e0afac5853cd33c4e765cd5)))
(br 181
(br 167
(k 6 9 0x15ee08b71ee35a5f4e734c5f436ad0868b2ed69960d33dc5fcef1b20f75fc35a69855af6cb9cee38678ab17d34c33654865d7d6b4cb1b20dd6845ed9739db9)
(br 176
(k 7 13 0xef62c5bc6b4ef5dc664575a132a0b360dad67c306778c5ade1ee3fcd91cee383dda53521ba57599067b06d68bcb2ab986fd790af36e1a278af60e7073a7e67cf74f43dd6f62c0f71f65787b8ef3253d0af5bd8709f99f0f15bd7b6b41ba1c362cc95bcbcb2a17736ebd8689c9386c58df86c8cb325876859d1a506091ace87385b9b26e85ddb533acc8b78325876845ec39d8b69468436473b06caa1a0f15ec67d836b5b9)
(k 8 13 0x1823826a97b306060b16e08cb98b6a5a103fcbf9ce608cb8b30f6b2ed49aabe83bcc10c3b5232e61cbfb826a8c5afa0c17046b43557d6a5a103fc85182cd8685a9354d906945b97d70468458b526a8d497d1a9684c139dc71a318b1bf61c1a6d68d55bda94ec27a60da53520ef1ce824e0a7a0e730ecb9833d5ad0dd06ab2ed4b2ab987b8ef0df8738f72bd7f0af61c1aa7b8e762d3d07bbce66c14657b7e9985b8c398607bafe61caf0ef62cd55bc0e13d5330649c726c089214e1794d195e18213668cf75ec38e26c65de52bd876b40d53256f0e11ce26c3343250f375976541f6d1873b2e0878e73759762c1cef98778e76b443c9b1bf375876859d)))
(br 157
(br 174
(k 8 14 0x6ab4a1460e74f4d56641827f8664e107fb22db84f4e11ce5796ed6862d3d2f21af2dc73b0630e1fec1b5acd88f86dc28dcf6bccf86c46dd612dc2542bcdd3559160c1aa578408b12dc1763bd8b0b52bcc95bd9507116f3043546d0dd0dd3046a95e2f2c5afa30e1ba1bad88b7ac21ba365ed19c0ce93e70b5a1eecd8c39ce4089b0eb0cfb2262cbd9876fc27a3d4ce9c2d687b98366ca316f1bd19b1ce7baf61ce1c466d9d61ccb0d30ef1ba618e71bf3060cd9ba7face37e6b56f16f23ec38645bb0e71d659861c9f0d15ec659ea268c1839d873d439c7596633bda2f6e983ed8726c36413e7b8ff3759f305a1)
(k 8 12 0x15e2da7b9997146fcc982dce7b2668daf0b367dad0c30c93443dd9f0d1b5a35acfb061f61a2b699d0fb6b56f6841ba6b4cfb060f975462d9d35ab7b2a0a32bc344518689967b877b321ce1821a26dccb3bdd70689ce1b739cb79af714b70619de0bb3ae668d79bb3aeceb2a1f2078b3a7b8d33446fc3bd3d18b67599714c90699f63ac2ec699ee13d664d68578d31ee2943dcc9344cb1990668d9136689ee5b81f6f19f26b468982d0aee13e35e3c4af0345a127c27c5bade15e5bccb09f1870d51a2d795e0af654345a15bcbb3dc35414e342b79a66182de699c22de6e96e7d83c41f66e4c16856f06184094ed08f15fceb0374fb2dc758d083dda145cbc85ccf7654cb3fd67))
(k 8 14 0x1ad584a51ad0cb0cb3fda13d4196f386889b19e3d459ccb0f5196d99921c27f833d671feca85d8b30e72b46585687099652865832cd9384ff1bf069bb628d3d2f264b8a1b137e649790d31aa21a609b239c64c64cf1bbe192d79960d128c374c11ce1466c8ea99332d6108119e1b219e5798239e704cb59da16741fe569bf0d93e44343bcbc99f37eceb261ad21aea8869b31fec98518e73e5610f107f9ba608d516d0dd304d91ea05c99e7b8608365bd3dcff32d676e4392ef855b7e21e1a662dbf65c09527c699ba1a678ace1ba19766c366ef99f5dd4b070870acebbb7265809f15e6a9762ccf704fb2e5dc7084e9992ba6a9961f20d51e2304e399d3dc950d5574cf05699e2ec558d097732cef3d43425e41f5bf33c182df9de1aa3823c4c586ab7e6790f65c1726a8d498207895a305d55e41f2e082b5c171c32db965d4f0d49aa3055d39d7d)))))
(br 188
(br 178
(br 96
(br 118
(k 7 10 0xb914462cd88cb9b95d4690ff18b7f40cac88728a965c7718b5ec65cc59b118f5d5bd3ac33c588990f52a46955d0d30ef2ec2344c95619b10c67af668b421732acea8b68ad7f41a6348991bd5ec264ab3445ec372d38778ff5ccab395930da9d51a237272b261a2d28d283285d0e52ce754ab64dd90e52da6f43957d6c577)
(k 8 12 0x2646c84c8ef1d6548e8875932cc82645eda139c779a20720ab20c578d21995dcc99327287287c8778b11f2678739a6324955f41ce7c85c96a152428ee87c96a326728344851cb0a864864cf92d466cf50bb9935f4e56c46d0679d60679ce54b320e71debd877956688336ccaee64ce52356d0b10990679923685b91a6f4eb22a0d91d6b38758f5156c583d4c5b4a66d7b6855d0c99fe32464e010a917433233257864b6ebb813b2bcba9feb9875946c9b3a18f366ab87d8af6641a44a99969439462c5d156c9afa1ca1cadc83496216b20c1673fd7314657b3a075b1e3487f83ac6963d730349ca589b95d5bd2b419e5ac5dc3ec61b4e64864851b261a264c51aee7f8b93bc2c4326348b15dc2e4f939433c33cc90d3ba633cff05cc8526cb73accd))
(br 86
(k 8 14 0x5d4e52c463cf1872b3a10239454aea658be8ed16e69852de315665c1e4578e13a6cc870859cf734452c04dbf240a3216778c5cdf91a48315e72b3a0728f22a4394b163c2c463d67054ba22c5975cc395b95d4cf06ed8f336698c79bd36eab80793346d70434cd16941a65487444cb3a3a2be9ca1443ac6682d6da99ab6bea1b519b6c56d1b15f46d06794b2fa408e117374c2e6e88744a595270b3adeb32bb839cd303b34e728ce8668cb1a6ca82fe9d996bd9d61523323bccd0cc8f275817466d952a43bc8bb32698fa81e46b1a6368152e8aea6c5bd394cf18f0758d36646f4e569c3aca32cd930b7019ecbb32ce9921520ab6c41a4409722a4d13bd15)
(br 101
(k 7 12 0x344729ce3667785fc2a45ca9e19a879c21732d6688ce9c277a2a1c20b59a6d39ce4543fc1cad39cec983fcf711f1761fe7b9cebb9661ce4747686491d0f778c394ab6c4474d085a8728e12a4152d091d0ddbd08d27c3bc574e12159d2c25d4cf0458ed19429ecb98f0a90bfa7654cc91ddb109d9775fc63c2eebf876b1e3bb624c85a88b0c930c1a6c7872afe4c86686696e324856743b4738c9aa619a37a76b1eba8394cd584eb)
(br 81
(k 7 13 0x7b83ad1d0eb574769a619e332698649a15742bc6999a3b4850cf0759923342cc38515153153264eb34c770708ed1de679560eb33c6883ac8b66416ab68549151062fad099a1d632663cef474d31ee7cb621c23443344c8758d94743bc30ceb6dd990679c23bcaf07c96a3246883447d2ba0d12dc8d364f703e447cd164d8f1a157419e578758ef4759934d9d0d1075ae68e831ed89a61a2764bb91d33acc99ab083bc60ceb3340a96f4cf3b575)
(k 8 15 0x342578e51861f22ccd908aafe7d85ac648d92ccf71b123e0c9b6273b1e05ca2e3dce145417339d8f2da0e516ad8afa7c88b85598f0ab5f45fc57ad67383e4f51ca879666982fe9d82d458afa3b55334c166878166368ed0ed2d49f54cc90e5192619d60eb5741f2738eb474768738eb0eb57423a7599a0a933ced2140e734cb30d30539a64c9d61ca4540e747cd32cc214cf2ac39c162699320e52656d0fb08539c75a3a334f903e4b939c7687c8cf3945d6c419e5a833cab1f26888f85dcb5b6ebf834ce70993dc8f8cf20443c8f85acf75fc570175995dcff76c1b73fd770cc9f26f58f5cc5dc11734ccf17c1ca4d97706c9365dc670d32157f11519e8fb4ece86c91d1a70e6bb221e7cae666ac20c7ae6668ed5d4b7)))))
(br 181
(k 8 12 0x1ce342678699f20bab8217d704c16848a8be9f2dc8778e763c53c5786c99e1f20c3304cb1733363e4cf43c304bb86757b2ee2f6162e1b7a679fe0659feb98a797f0d92e6679a67b834d3b1b25ccfb59c3d4738baae62e6be87b8e7077ae6764a31827c83850f1ee2e677a2a0ff07bb9e77833c669673fc146335cf3bd8d5cc6fcc68674f55bd7d5dd5311d0679de618ca91d0d90b9b8a1a6dcbcece9f215a07f8ef334366ef98f675c532a199372cab3eb980ef3ddbf675a55dc674dc9a568561)
(br 169
(br 96
(k 8 12 0x738ef61cb987f87fb26c8832258b261febb863cbbae619d63d87884670ce983322d1863d990ceb32c88c7b0ebbba608f8b16f47c9775cc64cb397566c32ec98b116d68c1da418f15dd9133c18f33d0f06c9e318f1dc9f078ae6679d62ee7f9363264843fcf1852956728529f2039c5d63c7f9521fe1630a8559e35d4e5034b7a4841febb9933959d2b43947cadadc82b5b90e70c996a77aee1d63e41f2c996237a1f21d6b7b26dc8376c79936c4ccaee36833ce50d31962acef17739c2d468c7cbb21a31a382cd499ede8d88ed5dc6d78c1625dccb0eb1626e4bb9a61a632673c1e1ce0f734ceb78c990c9bb218f19155cbb1577645dc5dccf39db162c2543b46e46495a54832d930cb5dce53c57d)
(br 86
(k 8 15 0x32a58816226d737242a4d1839c8121429ebe9363b872b2a658be8e69da698c89a31911b48e8c88c8ada5cd8b11d1b91da384c591d174316699563a21fedc8708698ab3b57d78db11912e63723fc7441e490b7241b9a4759d18f32a152e88c7b2218f30672b72ba99e0d35bc3dc196528659a2196eb92e2ac738b78ed0e763cd36440ef1ee34dbb346b7839db163468d995f43bc0ff1acb39ca34c6dc33db33dd8d0ef0f71fe598778739fe758538d133d995cc19d294ef0771ee19677adec3aee1a614a1873aa54833d73664c93ac0cd3457305ddc5372b9b0e77a2a0cf0cf3bc739a619e1de39ccb0cf22e19e778e734c1960f2699de1a673c2e2e81ce65b561d6cc8758768e1946679a633a7442ae6adb133abeada1d632c3ac679a6b78cd9b95d5c910f0b523a1a67896d2ea77867867aea739560c68d319672b722debe99b65593)
(br 101
(k 8 12 0xd899d37208565c39d8f6442ced8afa1fe3ee22cf75cc199644853620f16cc7f8a56746c432ab99871e5750778cba9e3b869c4dae6cabb275819e648ce94a758f718f2e61e2c39de8a8152529de16673839cb51721ce59bfa1ce33a644ef06acf15f56d0970eb34d6f2eae48738678c3ade779560e6adebeb2ac9868d7d30e1b327c7391f1a31eeb7839cf73fc991873c23321ce2f8b7b2ec890a36a2641de8e8c39953b4857643ae39c395b96443bc7f84759963d73076adec38b783e9cd6cc75da35f5b10c39520c971411a4cba25f59918f2fa36e1c447c99294e5077956654d167577)
(k 8 14 0x47c7f8813446c9667b8618c78d1186bb99339c5f463c3dc975dc5f48b8f105dd7d384f745463c0b523cf522e3dc2ae8794f39d7d3e4d318f14a14a6182d5770b912a40827c408ec8de4a9995f4769a616a2e443c21e1cc8f1364f97630c474214508f51b4b3324eb15d31a19263db106892a30e1b933d912140773ac7c9a63441f2ab8c19915cccf6c436416ac79a611d3e4d10ff0c8ae6c799ece863ccf5d5bd0c69a661c19e758688d33bc7b90a1d632e6993230e2e67b81c468def23ccb8779a269b6209f0649a6679d62fa7b82d5cd0689a68e8f13bc664ff675770cd1923bc31eba99e19227647d6d0779f21de214cf1973ad5711f07799e3ac5f4f955db10668b55f419e75992ce88faea69b261de2fa698878688d39a6778ff0d331a33a2159933d7317d22a0ff3245f5c907f9923b9d6ae87589d0eb3b575764a3))))
(br 157
(br 176
(k 6 8 0x19319d6840c115a728d0a1eceb721d93e41d618277b1ec98d399318f67d775cc33ae285dccd6541f2ee95d685a5)
(k 8 14 0x39c33ad0825c699d6c78758f916d1dad08568d09dacaa1edc81de648ed74468c6fd997140d33bd770d1aee75b1e22a13275b2a37a3c26f460ada3aa19aca97b675a16440e72bc698dfb32e2869b721993ac7c8ea8e2264475d93621da332b6982d084a84a90a1da4c84abb212a56b2ad28778e707d8e764ca522a07daee778f185daee6985fd97176739820a563c31ef78a55bc63d9716f32e655931976cc31e1a621b7231ec6860962d59d6be83425fce127c31e3c515166578d587c8ad182698d596f2dcfb0698684d327d9f02c4c11f2d0ade7b8ff0d58c39f212ebdb421a16ad950cb1861ab654b7099065b7a5dc386b9b3a8e8c3b424fb1e1a61ab366d0b0ebf8589bf3fceb59c1a617634cf7384264608c38ff1dec19d60f7384664c38c3b462c4eb0e10b13ac364bd99719d61ce72cc39cbe9870f71fe3bc8f8768d32c59f08d186162c88b3b36e983fcd926cc16855d))
(k 8 15 0x38a6ddb90e5332ce8366e99de1bf664cf0619c236665b1e37664c39c618cb6cdd10e99bd196e6876bc2d08c799318d465b90bb0bb39c2ecfb06498669b220cd3725fccf9761a6df864ce71a667b4aab8c68699e218634d8f0c7b1a304d90f73d43b46cccd9ee34ccb59c0cb15e77b0eb0867dab33a53c0c33c45dd8f2bc1e2679ea18666cbb996b387388a9a16ad5d0cb19e35619ec58c587cb5631bf60993e4c98182699cec592619e39c19ebb8d09ce65b660fb1ce1de69aee0af6f4d0b561773bc5dce76ccc355d7d067ae60e72bc698324ad33accb4a01a266b3a6d4ca8db9f3715995cc39c3ac65b660cb3bc675992ad87584033db35cd993ad6703342b4e11e28b830cd339c15b06866b3acc830c674cb06999e569de3ae34ceb030ceb384789cec7aae0d19c21c238b622655d030cceb1e5dceb59d7d0778eb1cec383e5b70cd0e73ad995cc0d930ceb0eb2b56703ad7328d5d60d1d)))))
(br 176
(br 181
(br 195
(k 7 10 0x5d9de21e5b8618f927e4987789f864b42332bbb3a1a12ee77b1e5781865386195e7d8f73640ccb9efa9aa4741ba6a91d6843bd7732c0d90d36e5bf0f92ec3645b8365a96558d4fc1f2dcaee33a1a54fdc70f906093f74cbd8bb7941b771cbb60d8f684e7)
(k 8 14 0x31a3dc7d835ad0b1a7381b2539f639c5dc0e55bd7722ace95a0d33dc7f8e7374342cc8d08cb5bc67c1ce5db32c18324ab16515e6985799e39d8b43db919530607bb2ada88ab06cf819e77b1e1ce3fc779a703dd3f1de5db660c969d953160679deeb9ad63d65039ccf0e6b4e72cef3e433c1d73c66dcbb63cef45583664332c7877863cef6647ba2a0e74646c83bd9935239c6ab2a59431e16e729a61de668738b93326ab5a9fb1ab9827e3badfb3a0738ef75db76d5651b568434e7c9a913f0f95bdc510d16f3e5b91a7073a763766d4d4acadfb32bd867d3d01deb29eedd9a35dd950f121e3323c4ff0f90d49721a134c594c13e5cf0ce9ad594d0b32778305c707c9a6e786a4990d30d3264609f2b283587ca7e36accb4273b1e10f34c2ecb98684d92ca16533dcf232699ee3420ab80c66466b9eb29de31e05db1e7caca1ee33c63cbb684e762c3643dc6e834ce74fc990e79b2465a1635a5))
(br 178
(br 100
(k 8 13 0x182778c7860d1d6646e4691967583bde10f70b30a333c6990acc85682bc3c9ba8785dc5ab2204299e6eb067bb626880ad2d4eb0cd0f90f93bc7596a3083dcdd1a51a530ceb1e5e10dd0dd214668758ad19a5ab621ee3ac0ad33cf721434a6199acc8618f70b51867f9b2ca875830cef05b8a5986d69d6c1a9e1a21935bd730345915bc3acc89935cc352cc8b7b4ebd9fe0f97341a653b26086bb26e5b10f9365950ff1ad6e48cb220af30c4fc779560ef2bc4fcd929c7bb32bb87c86c9820791a25b8b79766e80f24f9861752142b4772dceb60cfb)
(br 199
(k 8 13 0x362bab420e730d730b3b2ad28ca866b4a6842c46685d0eb11d0bb1bc2e9ce4c860d7534a0bb39cd2bde5bb630486acbdb5e362b9bd27c86ac6457539c394308728dd7846c8ba87c986738ff6540f9304374c69ca738c98644e75d4d345d191831c70c147cd79ce19e18233cb90933e4ef0c11b27f864583073b66b98d7aee1736cc5cd7730db10d7af662cb6839c7fb4a6bd7705c88a1b75dc5d54b0e1644890699a20e521e6993304c0a0c9a966bd7b1ad36a645837a40e771cc8b065ddb145c1dd55c6dd776bc39ec5b4a3a61861ad7f4d173c29dc35cd956640d69f2878ff39422a58835466b32304f908e9863065b5172e4ef0e519619a0bb5ccd9654a79d6193322356d7b0627e0b9305175ec3e43e4c31936557339da9)
(k 8 14 0x1af0fb5cd3b19e1b20df932364b31966886bd732ee7d8c1a9e7387c877b061af3a22cd8313f35eb99ce498b798b1175ec34a7c919332bb8688fb1991121de688fb5dc0cb3dc5dcd31b26885d9f67386657702bdaf3dd7b45c8107d8d2a2ebd926d084646e6093747083dc7d9ba38422e3ed9331638bce0e73641caca887465d105d8c19467b8322b794f214fb09fb2217664cd48698e2d79cedd87b847d772f66a4e769464c232b7b2a08cb26b79f62f68b86bcf9232232e88356a7b221ce3ac7b87b8e2d7b760f75bc0e73e4d122ed7966c1bd20fb5ec1f6b797b4ec0cf6bd7b45c1ce618824e73446bc6ecf7ade7daeed08598cb1d61776bca79f614f1936bd831b15dc4fd7339db32dc061b5ebdb760cd3eccab4a1951a2728689c25983747d9828c85b83459306ddaf60c6ad7365445cc187db26f38e20c337430ca70d098268b760c1434cc8bd87daee6a468599345a5364ff)))
(br 157
(br 187
(k 8 12 0x1ca0cb364f70d11b21dec1b321ee39c3465c9deeb83dd1f11f0d95bdc52dc1b23bcaf0eb66423e478539a22ecd31991a62de7d8d18d31f6d28ce8d2bb221adc8f96bc19f665955ccf71953321f61a6204ef5cc62ccc9d116f655a57ec2de47cf70d3069b32568c104b9a2659deeb99205299622edc8c91f21a237e6553d664ef1953ad8f19907b95e3bc73ccc98619939c6ec214c93dcd11993edaf0c98c9be66983ed6f73c5eccf9eec88ca8698c59ee8b8fb695a1)
(br 193
(k 7 13 0xeb1ce0e745c325950758e7684c343c1ded38635cf0fb1ce7b8ca86b56f3edab6841a21d6d69f622e3eda764d9103bd9969c764f95cc0f96b4325b96742dc4e8739661f6574c96841a322ebd87fb3ece8ce8dd2bde10eb0d939c574c8839cf9674c10e72bdcf0d935a0b77cc8c8f96743647cb2a7283e40de609767781b2e68af344ae8bb0b730ce70bb0b75741ce2dd0f1de619d616e089304af3edab0354b728c3443e49d0f9324bb3ddaf)
(k 8 11 0x18277b5e0f91963fc7783e4d31de3acc35cdb10f92f68b875b463161a2c786a46c86cb1a1dec5aba1ee6341ee28c60b7ec89a21221866c83647b15e324c10d689973c7bb1a7dade1560d2abad39ce1ba28c658739a50e76bd5d1a27b839c60b5e68c1d66c87596e3055d6ac1828bb32bdb421926ac344e19ba634c587d877877b167c86a5af0649a6c88c8b1e75b961ba2443e5b10ae8b76acd968434ac7b260fb5bc372b7b5e0e531eb78d3bb21b21eec68e28ff5bdaf3ac3326a834dcb5bcf918d23e1ad0f9344d307c8722c4e55bd935cd95)))
(k 8 13 0x324eb19e06a97233c7c9de49830cef47c19a6e8709f622a7795e1e23ac6e4255a106a4d1684b90ff3261fe64cd11ba4c824ccf3e4c139c0bb4f42958339c33c778ff30e5383e4e70ff68c242dc9190e73e5952d45d432cab1993fc47c61cd69823325c8684c13e4e73443bcab8da85d8ff60d731830ef2ece73ec332724e516736434adc99d0ccb72332ce94ad987795707b9de6584f8af19e6c9920cb0cc94ace9b27f8664dc9ca1861767787399e69b1e1963641b25d86659d295b30f933234d8f45472461d990ff064976ce9b20ea99d295b339d830d30d311967433277b1e5783dc3ecc143434c3fcc13741a6d2ada6c8708ef0c3b3a7b9963aa0cf304f919d1a63648108e89d304a50cf0f92ed8f39da145d77))))
(br 140
(br 200
(br 178
(k 8 13 0xbb97d17d17763ce50af196197196608e1364ff17d0394b767419e64982c18cc8c13fc324c186eb1ea785486c8ae952698264b7394bab2a75869860b061ca3057f17f0e50bf90e2ccc15f43066fdaf34219ebbb1e8b8d286eaeaca86e8694c160c304c6afa17d30465dbb31ebaa9e0993946086089917d72ceb1a50d2982c197d6bd5d39c0d35dc9104cb1a0e72bcd0b3ad783067f86e82bcdd3057d6bc32c6657d5dc35e6eb428b86858d2faa78f48c908a96ace8309320770e772ceb22a34a1b41665b8ff2341fe4d9bad7982ae86e8c90ad0bab9a192ce9baf082ba42b3a6cb2a7b86c85d4ff3248a86c9a504d87f90a758d9324c10ab35e1db6ccbeafe17d704d6ade0c9304ff5dcfb)
(k 7 10 0x7398223e3fc16632cff5bd530cf18f59c0cb3ac242deb5656864cb3b565bcdd38a02a4ad3ac72c7f98f375ab2decaaa6ba83ad5d2ce075b2a3ed674ec1ca1a66e95e0e7634305a155c1a64c84d8739ba60aba8b832c608e13fc32cf70aeaae29e29e30464c9965c30dab32ceb0d51af6ac5cd8317365ce754d7d))
(br 208
(k 8 12 0x1ea55d770699ea53d6b039d755ac37404fb0e60860b82634eb4ec1feb59173d5670eb0c339c1ce384fb4ec0dd5d4e70e734d1755d7d039cc134435a665d933ac682e4e705b8c3324eb0548d1674d9033a6891a1773449539c759828e839c53ceb2a41aa36982be8254c10ff3dc3642acc139c1b27b89d8f71751aa7f94e1b261b2a17539d4f05598214f19e699ee0bb0c7b2e5fd7b304e75ac17f2dc8509910a7084c84c90a7b8d90538c33fc2ece70beb5e5ecf73051737565)
(br 204
(k 8 15 0xff65d6b0999b10dd1259d1973621bace8715e56f41e33b63ca24b8acb98d5dcad0fb0ff124d507aa661ba57982b38738c6a2e18d5fc304af3ed5706e8f945c3d57717d55c162c69975ac1d618f3acc30f734467cd7a2ed587f81766e9eecf98f60d535d43040c93748e982be87f8cb0c93041ce20cf191d3057d54c0dd214374c15cc4fc8a84db5acead6ae83255d0ff1960f92a46496e6e81ca2a5956f45ad7d17d1a63ec5dc8aad6f28d68cab7ada95a1ba0b73a66eba23e4174368dd324306aec2a05788ba3abd88baee7f88bb1e2ee33c7f98f5ac1f63685acdd2bc3751d5f6013042bc7f8c597d0cbaeeb58d139c7d9aa033daf5f47f98f45c1bae78ff31eb585682ccc7b5e764dd655750d99ee3267f8d2b061fe1fec197d17d06c9a27fbb61ff028c79832faf4a2e17d5dc325af0649827f9f60d35dc77ccf0d91827f85dce71fec7ad618b60d5d67565)
(k 5 8 0xeb6b57517509f3045d44d9963dc73afaa986c86c9f639d6b))))
(br 181
(k 6 10 0x38a1ce1963dc7dacebe865cf95d41de8aaba31e392d29750cf0cf1ea65833d7d3dc364fb59c33a6486a8674c1166c38ceb36d4866cf71ce6cabad083d4cf0bf96e33cf70df8b72bcfb0cf21e19e65ce754d99)
(br 169
(k 7 14 0xba98217547c7a99e22a2fa7c9ee2da0cf2de64aea0b7aea588c7936be82e6d899d5f4b6864aea518ba8658ae9366e42eadeb46be982758182beae617d3056d18d0be982548f95d4e706499e1756e4d4830e3b4c90c92149f5cc2e45b45749f3253b05399331e2eaa793e1ca679962da6c9d61ba15d5bca79d61b22da64aee7b8182ba860b52548be9a9086aeadc972364e76441d639cc30739a2b68264e70e7344345a304e8dd735955d599)
(k 8 11 0x5ddd16443ec2fe738fb66c725916845dc5c83759d172d086acbbb22dc8bbb32be8c38f71833362fe2dc40b427d8375951773ac1bac89993527dafab381aa8a83ad9d075ae65ed95764c90c13361aaca9b21321322de1d6bdb3a764c901f64f8e7305e9073af6ec9b2d080b16bd7d0ef0d939da130473420d9517b0c1102b7b4275b52ae8ab9830739f61ce1ce7db3216e0c393e648a119675acebe83ad953220ef5ec3bd6f6841ced4afa0779921aa265c9645835751d)))))))))
(br 171
(br 91
(br 105
(br 117
(k 8 14 0xbaae22ea29ec5b020b0c0a47817979d756ccc9b0230d8f0cf17908f06b264ba853b16ec829c992eac0b6617e29d935dc0930479325d55b5fdb308f29ec99ce2e214e11e61b1e39c3745385393e33c1ac6782f2f9975105812fc2b614e01b36346346ad85a99e3191ebba3a1a360468c31c14e3c9811a323c8566ccf0c10a719e2f2f78f21325bc5384299e4785f8e494e0c91752d42ea20a3ad1ade12a364cf60577047b5611e499ceac82f27bc8f0cab36c0ade1811811af685671795fd5b11d0c7af30194ed98604b0b2a2b62de2985bc8f16f2fc8b16129d79047ade7db269d829db33163661dc538fa366358fb0e5ae6b7829d7908994e3e93e05cb025399e1935e4358c59f61733ca385791b30b90920c65490a35866d733ed8106bd79115132fd47)
(br 103
(k 7 12 0x5ac6c8578d92d6564e50b59160816bc7c85f4f95ad790c691e2ceb595d0ad182bcae27a81ba4195e326b78c7961302302b597d62c2c415ab8a3a1795958b19a05388b214e12e42cab38c99712b22f95e8685acc09ba15a29ce51da3e8578d90af394768d68b870cc58d60b91f42b26e8b91adaf056aca5651f0cd89304aab2428f20f9564b8862d93595811792e62f2c5ad6538215c30f9172c096b2fd0f)
(br 96
(k 7 12 0x488b513a66ca70912fc8585fa262b211f564c33745c4648b588994e3457909f09f805590c9027ccd5dc2ee538d10557962c14e24c59c7721c2b2539224c8214d105890e2ee6697e332564dd5d4ed05aaca0f923d6b0b3aeab88768cd5e407c96a47a8e29eb5a261791795dd651794ec62c2fa35af23165e48f5ad0f3d420c2e58b0a79a229e16b53d792e46b0c312216b51cf508eaba5ac2d6ad90b53cb923ce7)
(br 110
(br 125
(k 6 12 0x23e2bc538bb60428eb085ac708c30b58fa4285f5bca78b595ec09f20384996051f1772d657b320c31dc7283e90a12a3345f0855fc099186385731e43848507919d2ea4484095a66a3e18619b474265b95dc9d96b2bd59)
(k 8 14 0xed18f38e6bc59cd78d7b86b28b592a37830c548d9604aca3e2ba2b27693e2ca302b5a9e16b16b0e143439b9ec08c798102fd8b21ac0ad67c8ca9810ceb02b5b322fe2d63945ac728d6ce84ea1a47d5943c2dace835b161935942a57d59c28ec58be96b59d993221751f4194e51c219d38459c399c913a4cb3246415e4c9b21326c4ba8858bb053b16b7ad607d1761aca913abe84ea8e7cb0202ec85b86c58b790b64d650d78af21c2bc6b51d6116109913abf8bf8f909d2fe322728d6ce85bdaf2fe6450d09934215e5d873057b5664d6f59d5945c2d6b38b595e28e17eb5b3234a33aa3ac210b5943454709d1b221457ad6c084a89d5642baa3859d815acf50dc952167215593b513))
(br 124
(k 8 13 0x668b22b20af24d7104eae2d28b8b368682f22756b23c15b5acf190a14ec58af4350f06045bd6b29cbf0b52c2498a39770bb09d51c8f16b16b2e62f8b591eb794f21424cbb85dad6579f617916b5bca797217517c2d6a79720d65fa2e0fa23c42c5dd6b5e50f14f09d0b593aba97e7d8b590b0c097e8b8ac84eaf28789e9b90bf2e6ac94758443cb124c27407d45c7daca2d6a7972579ca15e20c2f8418b78bed28a397166c34617c6f17f27c214b8b365384994733611a0e24eb4a5f82d4af29e29e538a397e8990b36415b1bc42af229eb582dac5823d8167429cb997d5e56b43c2fa192538b3972b58b396b5c46342657718d19a42af2859ea0a391e5a813e3ea8e29e4182feb296b56c5f05f05a95ebf8cd9712d6a78d60ae0b551c6b16110a4991e688428c30bf84e91e4c8c35e423d6b16b3560d66ac9316b56d4f2e4e7)
(k 7 10 0x1964797647c7a847dd916b5d4ed2160c8b465cc770b5ab242847cc30ae578548429a2769f61ea33276ab61863d447ced32615e2a41a28f8853b4fb042d8f23c1ad7f39c2f2b296f29e0912b4ed1ea44c11e06b6cc51dc31bd7f0bc9ef32666d6553ce756c97))))))
(br 137
(k 8 13 0x2844d9921366c97313e2fe62c316d7832c995fd0d099196324a12fceb05cdaf2bc5e4c997337e5f832cd12fa161364365796557f0b69753447683acd95e58f08698b5843ad790d910f1e599024ccb3ac6391618e17b32c639d6ba86c8364c33746ccc59930d92f22a58f454af5946fc364758f96ac3b43adb3076b66c79730d11dac9a8e2f285ae205e5472fdaf1af17ebd887885b7ec982f24dbc63564981d649af21862f63ac936fc3ad476cd7f0374af3646086888a8f92d5951da19d3657963d59085b4e62c62e0b0608f656c8b0bf31e53d7b06fd8f2e2565bd10f665935ace7)
(br 185
(k 8 11 0x5d8538ba97e2ed6b02f27297eb599608fab2768930c116b374c310f2de658668d917905396b70cb7ab27299e85851cb59821867c8609773b43e41465f8af0c33957738447c23e3d8cd182a396b057aee5acc3374fb1590a70ae3564c829cbf0cf28d1d5dc324d8811b2a5e433c930cf0cf7bc2f2608678ca9796959907c992bab020f62145e4d9294a351ceb01763ec5f2bdaf09317d2e203f87366dab5643ed476bcbf1770d987d8bf66dab5643ed475fce7)
(br 97
(k 8 14 0xaf13a1ca6e8394dd42c2f6276d78f939426415e3b9922d67c86082b8fe5fc8f81947d0bdace5fcc8bca57ab26e9f617e33a5ac6bd7b1ac63c5f97f08e915336bf80fe2bd8f5fd7b1adab0af06b5fcbb0bb56ce706e9c21c2374b893b06053d0e134abcadeb586382edb911e2fc770bb47c1cadc8b52bc9d96b5dcfb0b089719d2ea37ab217617eb7872b722de2ecf296abb84a95b04a94e56ca517b04792629d7f76417e43c4ddfb29cadb0217f1bc2a50f2ed3b3ada309d2ee3747282f64b9ca31d0b05d9322e46bc5aaca21e21eb297506f11e8eb1e7585f9ab08f08f75c3948a97e49814223d652d65fab62ec29e638ad91e2e229e1ba578ba84928447aca17f6fd596bc2feb8823c5788e8debf88eb1eb28bb98f0c8b56bfab217e53d6b5e42fc5fc230b287c9ab5657f1f41163447297e5fde56746b39db3)
(k 8 14 0x2d68a8cf1ca658354769822f2584729f27d85d404796a9ba3ac7ab21622fe4788793e9d9d609d2a4728878230a39724b8d5a2a738658878c139d0b11d0b2b424758f0132bc96266c29d6543d3b28e1b213e43d791da31ea79ce7588a8649d608d3442764b89915e728eb1ce609f60af38433c6e847aee7282d6ad9ca7385bd6b1773446386fc3f8305595bcaf23e6e815ebb99a708a79ce7d906c983026e8e10c107cada5e5bf29c3e4bf5ac5dc1fd6b13b5fc5dd1f13b2d65786e88d0d15dced0af384fb03b89b1f619e294c097ebb85d56f13714e17566cbf33d5904f97617eada767580af564dd3ec3ecb50eb43c0e12bc8599e0182b795eac9ba384fb0c10bf22c3ec382bc9717647914a75b7a0dd1c21827685acf542ccf0af2162168f9f628e0a93b4cf3ad9964ca3)))))
(br 106
(br 184
(k 8 14 0x2ece71f42d67787d9ce568c91b21f61ce6c8c906655d6bc1865c8739b2564326e6b32bf8de98d64415e5c85d8e73642e464b720d928e7db32b692e16d30c644342618b69a6f791e3442b434cf51f65d912bb8c88f51de2ea42c708b0878b227782d55d11e2e6509ceac81a6cc9ea0aea3e699de0ef11e699ce5c812a578e105195e7aa1611e284e7364cf0365cd0d9172b6b720778fb334beb9a3425845f59125559028ccf1a67a8b697515e778ae8a11f673b32608665af12a0f56343d57d7040c33bc3bdc123c30c6c9f61a61426c86c92a0de7ab1a1c11f47aafae68684579b20b934c33460b422bcef5b4f9)
(br 176
(k 8 12 0x173173744c985ccbab8ac5889844cd345c1ce499a2c783bcf931e2261f669ade1f6bf8c8aead081bab9b32ca819d1768b9a61f277b1e1f2332bfb2a9d82ea1a2ce9ded1839d3d17f2ea4796723e19363c3e5732eaceb2a2e618e8593b1ce7dab21ce42c7d87783ed7b664a30bd98b39d130c7a1639c2167c87cafe1f2375756541af62c6659363c2dac5b428b828e5b58b2fee18859767d9a60fb0ef3253b17b42c23c5ed9d17559d8f30d650a39ce2b23187787c9472767d81f6478d1665932e65188581b318cf945c9d8c89b32e68597618f0ccb16d0a2e1af6655d39cd30859f243c43c23c37b5ec7815b6bcef23c8f8688dd0f9364fb3240f93ecbb0fb3455930d77)
(br 172
(k 8 14 0x5dcc316b0ce9f216b59cdd3843e4e534c0af2842bce55745d4382cb8619a2b983c573322a985d59d2cec7b2a2ce18d30cb99676756b33c0dd13ea383e56b30cd344c3740c32bca111e67867977394704b99670579a631c59c2ea61a6e5cccf6756b0c70ce96729cf913d33a186b3834ca99cac883e4af2ea3c57333d9542c4dcba9771772ea5a8ba8704a123e61b2e0b9aee4ec7c9861f2519a21533046786988f0c3345775742e6519531860675a31f4c33e432e6995319135e2eaceb1e67b2a05d53765c33d7370409d19a618d33e432e6198226e5cccf6756b3bc0ce9ca678d1654332b98c6afe2e69e8bf97b64433c374bb1721a6578cb9772fe478659530dd44ca17041426fc6eafe2e6bbb3aae8508e0ae61a63745ccc16756b39c64c2fc85834a6097e73ae632e3042fc8716f0c10c73751f42c2653b34c23c634be97f4ec2e6778bf5ac322e983345d8d1645a30995cd7730cfb)
(br 144
(k 7 11 0x5ddc12e46c8372b5b3aba857547072dcd62c59cc5b821b9232d9865b26cead6be80779f2b5afae080c33bcf933419362d6b186beb9a066ad6574d307c9de61b3ab285accd00f943d8b6e462da55ad9d19501f23e9dead83bce6ab6ce83e4cea1eb3ad6be821e3bd6b5f45ac39cdd73468c3747cad6ceaeacc85c86c8f142c5dc2ba5c860992a3861a76778be95d39d91)
(k 8 14 0xd10d151c15e5dcd30c59a6e7839cc134419ef988707c9a6dd8618d33c2c79cab5834d1703e59d6e43ecceb36b5aea0c15ac68872b1a06191a0b91e46c8fa728d15b444c739bab28316698699f62eab5b920cd3e46743356d395b10fb03edcd7a4950bb9de7c8669ca60afa2ee63c3e4cb95b5ac31e9d87da8ee887d8182699f6a38679671f603bddd2258b31ad8ad6d0818b5b5a11bf63d170dfada7d80d359d8f3768a56d31a1c32ce578c7b16cead6b28226e68285cd342e097f2da0cd8af684d359d170ef2e6674b3ad6030cbf394f911d09b1b4c13ed7d1a31f61a654c56d7d2ca8b8898fb17d39c2ca6997734256cef5ad756642bc1f6a398207da8ee8b321773a21a6d0a8e7281cedcaa6ba81829d9f6089172cc87285c8bb975225993341ea4489912a60a2ebe835e62ce753c5b4365a12fa186c7a2e0e764cfb59591)))))
(br 101
(br 115
(br 188
(br 185
(k 8 12 0x3c51d2162162f99708a822c93186609b32eeac84545f32eb5a1e0d11da2a64583955917767c22c5f1f476c54c8b05e50b5e13e2145a8ed0ed26c5c8428b91996948e8fa1162e476887b7a64d0d65ccf0b09361825c860b6a05291641852936ce8f504194a10413e609ea2383949b0c12e41c24589b6741da4d95a50835e6cd470c71a630d6b56c679151f4ef0b908e1932e4a133a32614ace86a2b45f46ccbbab219376c32afa916a381ca6ad7d63470d951c3665536bc5f422ad9861aeeac8678c9ab6b5b3e08b08b284cf73cbf)
(br 169
(k 7 10 0xa384197664daf2fc35e182e68f164c51c5d8a38bb20c51cf15dcef069cd5aeef78372cba96e7820c8b05e1762fad5aee0e5635936bccf0eb22a5d46086091505d9160f14544727c28e458c323ddf0be99e4559706088f1063c5770c145429675cef9bb73478b267785d8ef19e08733c8b0cf08b7a4c36bd8f)
(br 97
(k 7 10 0x31e5ac80c5f57f1771fdab32e2d62d61d66ad7f5f55b0cbab22ee1d85488b69c0a95d4b91f414a768689724799e32e0b51e47285848f304cf17d0cf8feb5ab6e18594b5b4a8043b5d50609de2fd3b1772d687ba608f24c3f8acb5e45513)
(k 8 15 0x5a8a531c7589d1650b55643ac639162b23b49d6ac21663b32161294264264ad3b45ac51c971d613252972728ac8be959216db831c529422da478da1da5b49914719d564b59e2608bb85944355969c2cad7b1e51c9309d0beb4e5644e88b6ac31c31da76642b2ce82e9af5f4c11651652e4e56cc372608cb9ca21e69d994ec19e728d282e9475f4c15ac830e505c9260d997b69c935942fd473ac0ed3943b4d12baac842c42c6d68478ae20c718f11647b660ed42d9351c116be843d7d64d6b3041975acc1455130a916a16a1a254b8a13e4343bc4fb8a568b5aea1da51c0a78fa4f95a29e5cb260a917624db31b34ed7f047b66bb92e1476cc5fd3b14f24ceb0931de0ce87822ceb16121c3888327c0ed17d67db30adbaa43dd3049b4e31d9327c47046a8e2742164f9da24c8f304d3))))
(br 80
(k 8 12 0x14f704e78e52ea14f6452105696d305710b8aea0c116d21abab0211d304645755c5b92e43042b6b5aea2a431c27a56d172d6574c108f05c9365ac2f39490932cc86199d0608b8a2630ddb0bbaca132d59a145c2e2d98a9b365ed5d06e93a3959564445c65c2ba1c5bb0ed2754719522ec7a2630d7f03048b6bc5f4d299176c39ad787896a30d9505f9321cd6bcc109967433ade8ceaee9e8675bd10f6bd97574326cbad6b9ab22ba2ec274c70ccb7222e30da12b22ba4c9822b615b22c4cad6132ae94f39519)
(k 8 14 0x2ba3c47685d57d1ca3743b4b96e4584de8a51521ba17d5950f2659905d99e704da87790f0dd704daafe15ac89615646641ca528204e51e26785d9baacb3a060a2e5aca7b0229eb884c97511d2dadc9722ea3045b4b91972b67645b57526490b322d62d62d6c693a1828e83d58104cafac8aba8c8182aeb220bb93222660ababfab20b0b9a5285c54f0aeb02cc9522c229eba8bf95b2c230d990b0a2e2faa78ed6e4b9063a2e11d5f54f1770c8932beaba8c817176ced2ba609610c9b56bfab2d782942fa8b96b2a5990d105ada72344e9828c82ba4e97e19e2ba6096a1ca1ca5acc1295596748f063d171212da56d6b60463c56d6b14714a484996642d61da5add914ac085290f0c88d59995fcad64d712e45fc2d59517f5743b4274529ba10f5cccf6f418f2d5950b95742fc5d9ba10f5cccf6bc34c87aee18d3225fd1717f147216b9b2a5ad935650d)))
(br 117
(br 97
(k 7 12 0x7110e10f5e45c42f2f28b956432ef287d0cf2e452c8f595b303348f142acb46c78538ef0508cd68c8f0cf060ae24f85f5e517272af221e3025f84787d172d9acabb829ccda1e0ed56c5397e21e13ef395b32e18f43ca768d3b0ef0a5b1e0cd8ae4b82c8bc83eb9ade4f8bc8b39c91676bd4b1771af52c9733c2f2678a72fd53)
(k 8 13 0xa710e045af2499de16544c16f594698c620c872fc22621819328d59434ed11357411629c93073c8b3bcbf8a5b1ed9af24f81af6055d0d3ab6bc85388715d09911631e53af24fb666988789f09f28da30e518114eca8ed029cb12ca87813e4c91d664a31991ca41853887053a1e4f9a6bcb269d85f877864d792fd4714b0192d398f68cb53bc930d30a711eb78264bb0458c6192d1ade5f90e1de1593b4322e6aba1933fe5f8d30d3aea455735e56f068c458a734c68c53a96bc81a352d7943459d993b58f27d5301162e5a732ad999b2d4a78ac85e486aca14f63c4191ec992608b142ac843469c47be660876b32c99462de0e999d35e508aca1ad38acadecd9775cc3262b2ca96a33210d644b3ab2768645af2deae8459750368f15cc5f8521931f44b8bf2e6a38b9b2a0a37dc64c50b4617e25c8b6bd7954ccf))
(br 119
(br 80
(k 7 11 0x14f33c8bb6622e9d88b8bb99eb581165fa3a19a2c48e831c4b9163956564c930588c624c4743059333ca30b51da474b5815ccf5dd730cf067ae6b582da60aea7682b27287294a1265c99e5a88a8d7ade0bb20c8eaee07d0ae20dcd23ac98baada1775d59145d530ce93a6ac609770b9af2ad8ad9153847682a633833ae620cc133cc3)
(br 143
(k 6 10 0x41b26112304d30609a61ec67841986bb86bccf06694a5f5152de069b566cd7d0cf6bd7706099e35e688ed64c3b4648c9af2b686bccf0c10a62e2d1b2619e30d7764553)
(br 71
(k 8 14 0x60b028b96b0b8aea18645cb5b725c82c4890ba972c0b320c11343285f55d64434d7f46409f1dc29547305590ed1650c31dabb876b6a13af28ca2ea3e8679ea1472ee1ed8156c45c61afe22e3666188b95d7943268b864864b866ccc3195616bc45c3049f0c133c0a56bd9321e4984994607a93b3049f34c0fe2eeb79820cf63c33d7752c33cbb833c7d6cc33dc320cc30c118109a22a42842bb222ad883d483305cd09d1a68e97554d7914727628e4ecd108345c45c9d96b0acb465aca31a6bb82d4c689316b28d931a6b2864c831a68e86acb7aee2ee19ed9867b8641856d7752cc30c3067b5e0a51f47ab9a4191d2ea5b430420dcd1775d59154d9d)
(k 8 12 0x4e8d327c51c61861a2e1a62747893e17324c19a549863d89d92ead84759d0729721a20cd3449b6744d1755b4a5078aa622c4ea2a16212c54c7b13b2ee54c5c8f127c2ee3f82d47f43c5dd7304e8fe4198660820c9d14a3465185288112c2b8b985d8e11daa98f62a628e22e8e96556c54d1524c3041166694a0bb99ad183349364d171931a69d860915326a993e33a2b65686695b083305e50b5887aeed19535b4c311c38ac08a9ae62ee664acafe2ea1172e5b933219e5fd59704302bb8664acaeebfb6a15d5945f5770f12ea5655364447414a14acc992c081a24f83449f186448a55dc67ab2ce834c17669aa64f8c088511d2b45ad750c31ec1269d92ead854c0c71c59d15abb9ca528528cd4541860836bd53153204e51753c4cf5e47d))))
(br 135
(k 8 11 0xb3b321712764f9a605acc1564c30beaf22161a2bb85ab2aac821a51aeab599e78815abcab25f416b59d8f68415e0b595ec7aceac9ba1596aca5aee11e16145cb59722fa09364c61a76302b5b32047a16274c30c3326ca8b9ad6ac94a3322ca0a11a42e8b98c36556b5e45acbb893059d8f2f23e98605a8fa2850b16f5e573564cf3941615dcb916b22a33d79027cd15dc61ab22f22f2b286e9155644556b06991e0d332434c8127d771a71a345c30c5faef079322b21732ec66b3222c74cb586194e4e819ec99265cc619cadb83943948364c2eecc99328c664674a91ca618ad85649f374d368442c27c61a2a0d345c4f8ac9866e827c990bb45c324c35dc386418b595930c20466d0d28ccf2bce1)
(k 8 15 0x4f9da4b856466ace0691325f86689b27d793045643e8b59532c215e27ca9ab2b39ba13e13e23d4709f59513013ead8c12645dca734c30c2a4c108314630caf0c32a65cd7533c0b6cd86388f05e4cd10ec9859d59374ad93e69864cad8ac9672f2b793eb985dca722e1dc5c41a6bb95b5e4810a9864c9951c43a3e5bcc7061af6167564dd048499305930bd94f594a3ab64f92e7686c8364c119e4785ad9959c35e478ccaceb8869827cd330414734c9f56c1026c99ebc9ea0c32a6419730d093a29c294af334326cd857ae663809daf22249927d5b11f15927cdd34ce105cab60a791f24c972e6608b095b38429c1066095e057afa0adc31591ba5ddab0af5ec9730c54c6394f03264baf2a9a3e10610630c9723c53cd0861aee16f44d932bca505657d3662ce2b22b2d9afa4b98619525cd7aa62d606e2f2574cab7a5bd595cccf3950b)))))
(br 86
(br 172
(br 117
(k 8 15 0x3945d44581199a4ec8f0bab022ea17e22b323cab89421ca0cf5c47299d0cd7048f21a1c21ca679425a8678e13820dcb9269839d7d3057121a0831265d4cf39424c10c9f27609f31c5fa8e049982699ce4587081e2a993b0790fcd327c28e392a99266794e19204991e7383248f27cd326430427460870bd24a863c6362108c37a60bca1063c4b95c423c19e4983c899884230c10f2265e517d2e4e530d7904f8bf26439ca996a19d23c5c4a10e55e4c30832ea18e4c854d7517534c1a6b08c7394b5153146538be19229d130649322a633ca7064aa639cb526d9505cd7533c19eba9a66640c134cf117f5d5710630ae7b44c81caea729da0e75fc284a393b3bc39c394c32fcfb)
(br 103
(k 8 13 0x15e1260912bc5b394768db8345730d15e5750ca9792d62ec518c32bce106b0fa24c1f4af0c31265d4484af34ce543c34c30c2f8a72bc43cbb9930d345c26c26db71795d4c30832842d6b985ac6b34c1f4c32bce542c06f1b430c833040dae691d34c394324d324c3943959d0369a6394931f434c192474baae6a9831a69af2bba3e06d3045cc1cabcaa65d818e304315c417530579484c3284ef0830ed0c11976dcbaaa65d812abc87d32e87863cbbaf21ca3e88f5f41823694261854cb99935e43b45f10b2f23b47d03b45f6bccba1a32642c8f34ce7)
(br 110
(k 6 10 0x1da1132bc8f85782647710a22e579c23b56734c2ec6fc1762b8c7594d598604097630463b32176729427383ca6194e14a1426181a4c31fcc70c30d318637afe1868f873847d7307290e4844ed37794c32bcfb)
(k 8 14 0x1ce1ce394c70d3024c61aea699da1860c708bbca579867d9ca0c954c1063c5a717319769d5306744513a5da2e0a58fe0de19a34976478a163cc33bc5e42fa73d791bcb08116b0986688898d58a10af06b1e48b30cc717917923cd339c31c7784f8f11da69844c4198e126699cec99820619ca7d81424d8f214630caf0c3394ef06387130ce7039cbb54c5184c876468a2e6487393e6992e05798672830ce5027caf28c5d83e986669de0f26fc335a31bf7bc30cbb2d66991217d11f20c47d7530c47c9f023d0f30c47c9f34427c23e4d986668688618a734cf10ba9a276818e3494a0be92123cef0638d22bcfb30ce50bf9bf06b11e3f8bb30c186479a673982bb8a98b892130c2426193e39d15))))
(br 188
(br 117
(br 169
(br 215
(k 6 11 0x519ea4085c9261a6738549c20c7146478a90cf5c4c90c70e72fc8b04792639c1ca2b97533ced0c70e70c634cbf26432432e479260c923c2de478470183948f0c908f24cef1f43c4ba8a50ef11e498c92e4c3)
(k 8 14 0xc92a414af19ca0cf6cc64c931928784e86fddf34662cd310f1ce284e50b68da3c4c10679a619e5f8cc86484d92618e079a6e48b7a8ec98324b50d88dae68192e2a1e2fdb70635b37158b072b72152caaeade8b38cf0930408852a4ed0cf3250f0c914e30cef7659101dcc30b3b7a28ec99a64f8649c90ee8784f8cb98677863c8f1da72414e768860519de5a8a751ccf52c3c45a8e119d6ccef83c451b3af5834c60b62c58f18ca8a318b635c51cd23a62db16f42fc6f4cc8cc8639a607b921ce65d470ef99d7cd9564c332d99970d328e6559310f62dd95f433c878538c33bc19ecc9950bf0a12ce6794a05f43c5f9ce2fa3b443db30e1704bb0ef65dbd0b399e366124729c90c91dc19e498729da3259543c09f43ca7186284ef764334274c945573))
(k 7 11 0xd333c73afa5dc14b78cd99a614b14b8148f302c9834ed99a6bb8f18ed1923a616169db363cc3021ed39263b5b30e088799769db334c0c118f34c9369d9339d650a712614a3846499328c192bb8c89bb26ec78768648728faca8294649061de9bb1ed19861ce17d2046493e1676cc28d9324cd34ec08b6f469d991260bf66433cc128d930cf1461463d85f8cf0a71ec39b6618b33c935cc1bf3b42fc8b14e0a737ea58a31f49f0a70a71f4cf34d47))
(br 103
(br 133
(k 7 11 0x64ae21713249f08f0c92e25a82e94e4a85383c8594797042bd712d4811530b534c34cc139c0c91526695e1812145c84299208d102214a70b3afa47952699c2362284a7859d531a68b8b2859d0f1955f4ad9775acc3069afa2e62fa56cbb98634d6b0be9862fa69aca2fa5dcc99af54c79008635936a98579860e123c3349706b2bcd32a4e5)
(br 135
(k 7 10 0xd3186d78bf1935f428c06c326d39266983b5ab0768cad9986b2815c24cd3394744649da18218f15ce56dc304384a30e70e73725f5b1064b9e6cdd934d8b0e51ce1ca3b5af5d5530ed1ce3841b76e4ed1ce3841ca7a5b92fb0b8ba1ce3842a5b90ed0ed1f57d7240f215e549a61ca324549c22ea768e76556b)
(k 8 13 0x1528684b82f9360d22d65495e0d22a4933942fac59753b45cc2fa3e8a108619a5f48317ea980ba638f215331c66aea16b2a6479825181f44991f3343943e8930e547d7d0792ea2ea18e41982509861b359429d470cb85ab5e64d4b0ed0cd204a354c2fa5c82a46d334334a70a9936768be9864782a62fbaa17100ad795b2da674cd06d1af0b8c5adeb626757d0b5aee146a991d05f56b5dc28d5306d106b291d6c4ceb263e9a677817e754a1177060b22d7afaa986085ac608d61d5bf018d71304a104786b3940d6368af3057d30c1f4478768548eaea86bc8eae232eb296b6fc2d672827c49b4e635170a996b23c4f8932d40a926d8b3b59303c8c88921262fb5e2d612e24db3326a782bcd8b7a1b47d0c10d595b2ee3798d16c304f523d7d34ce7)))
(br 138
(k 5 8 0x61830463dab30c14a6193e669de1730af0a922cb584594a24cc3344e7)
(br 173
(k 7 11 0x27ccd18e066ad65193b2ec26e2fd3b015cbb99ab98bf5acc33bc070dd95f49d9ca2fa332b58da17d2767294a17f5947a56b304c339c12627c2fab59867783d49f0f531d0b0e50a9714ba8bebaa132132e2975664e709f0cfa762ca51c9339c5dc5ddb33861da2659342c9716b1ea39c186739062d6ba85adb90e75f4f1304d3)
(k 8 13 0x16f10ce531d0b0b59ca7d81ce5daa628c1927785883c4a7325170ea9711ea3b4c942c2de47cef27c1da5d847a8e739a6030d9933479028c6199a778e72bc18c3448305c9196e424234afa334c3394a55dc30c186729f62a62fa33423c8b8418f14ec47d5326c5c98677820cba9860ef30cf11ea1d128e37ab2aea769a60c78478462fa5cb722fa1a4b11a21ab5f4c730c1265c83584991e619a6738638e716b1536e4be828e4f9ea39c6d0f51ce4188b853a1639cf134d9305d88f93b2fa0d25c4d114b11f26cb699a619de0c33347685f45f5b930ce53ec1ab2963f8bb30ce70be98606491e61b9a3d47380d25d91f30c7a8619ce418588768f53258b10d2e22e46e4b895208f42cc93c4d35dcc1)))))
(br 204
(br 184
(k 7 12 0xa934ced0c322e77834c8f1f62e4e70e71753b4688ba9610d359d170738af31c39cc117d2da644b39a6de99e18e1da2ce8b9a60ef334a508f8fb15e7787d8b939cc164c07db22ba9da1f611733cd33841a62c22fbaa1866687d0c32840cf64cd347c30cfb3bc1d46987d9821f6549cebb81672a5753b439cfb0c78ed0933256530ceb)
(br 176
(k 7 9 0xeb32a0fb5ccc98698e29a2c78bf86499319ab98bfb4acaa8e1b334c618d98fa870946d1b4a5cc1a6a38c78c930c27ac7a2edc8a398f0e126464b2abb8d89951950ca9a6bb99351c35e5dc33c69b268b834c996558f1950759a664cfb32565)
(k 8 14 0xfb03adbd325b118f2a60e731ab5aeece8a385dcc96c45dc1a2bb95eceba21620c934645d532d6dcaea0b3b1e1d664b5663415b2ee478ad942778b68e0ab6634e716734d170e71deb58738eb0c32e6bb873b267dafa1ce0d79ce3bc69afa3d2c7a2e0e15f4649f62b6374678678dd2b66983259d3056b59404faeeb297d224728f51ba2da5942facb8588c95956b33c132b58ed42c294186bb9da2d66e9f616b5d43b47d8adad6be82da5c8c96c43045d55b0d314267ad6b29de9086883ac51cdd324fb1a50c923a07d9926d5bf4f56505dda36945ddcd74439a10695276a7a4c83bc75a7a11f5ccadb9a64b2a39a26456cb3b2a2ceb5859cd33260bb9de47d475ccfb5f5d917732a874b5837e54b822d6daa3a1952a6b980a939d0d56d6b19117356d777345ac65cfb5f5c50be8fb51cd184355b5ac735955d417774439dbf3443ac346a39c55dc5ccc9afa7d810b32443c9956dc515b5f56b67581)))
(br 140
(k 8 12 0x23ee888a9862ee284dcb4653c316dcad67783946e5a330ca79d616d69c70862c34c991c272ad617563cb5a9e1ca34c7087049959423dd1344e70758e51c29d869a8e2e6739f61d630263d47064d8f45c7daca07db3a7785cc698c3674e55dd6101862eae2b4653c7d3bc1927147d2763466194f3ac28e2ca1f5bf3442b6be8bab5e17d34d8b53ce7030c8f3bc2a6638be8c7182618bb39c39c1ce678fa1cab39a68b80e764c5dcd35f53b0e1873b26beaca0d35dd473ed91)
(br 100
(br 220
(k 7 14 0x3ec7795219e37e6d454dcd304734368b388f8fb79dd90dd2bc60b9e1955f4da8c58fb7357509f19e0ea2ca54cb5b9a5b4c116d0cf764578b6982e7bd215b19e69a4218244c768e14358112121ab088b9932ee18664cba8b6aee33ced0bb9f611f304d33bc11733cd33840c319e3e8a16bc7d9673ad71)
(k 8 14 0x6796b2ee784af16b3aa344908ea8d1242fa8be8b6b8a369a60da3746890d5d581064cef1d663dd10eb22e0ea95e8bb8abbac20fb08b92e69aee45408f3848b88f9de6999e1f675ae20fb1deb287a4eb0dd19e1e2435e12bc19e0fb1c5f37a43b47d851ceb0eb33de939e5490d30421a3886e8cf0fb18675952ba83d47788592ead83c5e90be9da076ab6f9bd25490d30409f7a4930fb1471477cde92a4eb121085b26152be91e1d6b390d33cd36046042ea1a2c0b2aa38d29d107d9a21a686b2abb83ada517730270acab0810d23e789821062bc7a91733cd31f61422ee30d1f0a3aee7d9de14259cbb8b3aa651ceb5c5d9))
(br 92
(k 7 14 0xb6aeeb08b5b02e2834d815f40a919aba8af0f534ccf0c71a675439c30c679a6df8204d364c204cd5dc54ceb5c42ca778e5076bb22946085d5d903ad7533c63c859a6609524840c75acc896d56c4dceb06189756c75bb20c70ba6194a0789755f4c3304e56040c7aeeb69cab083ece7167034c752fa7389b91f0fa77b5e678152709a62943b43ece73059307d876baa6fc750fb0d3644b0b260fb3bccd5dc4dceb5c5b9)
(k 8 14 0x594d33b50b1f60cd594ef1d93162bc608dd0cf0713ac27c679ba0759c25f8c30618ae2bccf39406d5f4450698c31146f07390e4dc5d0fb0cbafa61831d0b36e768d210e23a1ce33d7d42c9b87260be623e764c58759322b6186759e205b31e758c599e708679ba0698de6e95e1860ed4221a8b58ed764cf1ba728b68bb96b734c173c3b472825d5b09f16730ceb09f16730cc134c3bc0e4ed0b5afa1d6e39ca6784f86787693e3485f9326eaeac0830cc10e71d62ea7699e1675d47887685f4c33ec3b51f0eb59cc134c16b1f4c30cf18f3b265cc33accd06999e18f34ceb38571)))))))
(br 105
(br 188
(br 120
(k 6 12 0x688a90a396b6d42fcfeae22260e764cadbfa689da00e735654b2253dd52546d5f40dae085aca3b42688be9770ed64d715b405927c2347a8853bd7109f344cd0325175dc3268b8eb54cb5864c9b14e12a5c8c95c50d)
(br 186
(k 6 9 0x18f18f54c5ada10f9564868372c7b7a1eb645472d6b6830c7709f21414ea39d614727cf533454cb582159937a3420eb6a1bd199745532d6594f516b5b43ace896b02c5af21565434ed)
(br 76
(k 7 12 0x26c39c8f051ceb2fc3d4a727442c27c51c2b2cfa7622c8f39c17e9d84f8bf51c2fcb513675aba026c7708f24c951b44e84e9ce051c8f39c9d3d57d1a105c9ea39c5d04d90a39c0de3246c47329c51c6491e7a8da1d639c8d5b413a548a993e0f5356484ccb265dc27ceb29c11719451d6d21cbf13b13b73c57454b0213e1ccb126c1ce4388b9362b25ad13344ed)
(br 197
(k 8 17 0x1af63d4708699e21a5a821af0b7a0c97cdb11b16441b380c8b5cda7052db16bd8f54c3e458826cbb325770ccae6b58769470cd1da0e71cc3349f23c324fb4ecb5b422421f2b68908f93342d65f87593686b721cd2da3489304e9727383344e91e17718c4b94e254f55f4684dc8b2c022d66e5b11531a11d4274275770779363d5af4ed5d0bb84daca76824d533ad0d0930f51d6438324349522c4790eb214cd0f93ca1ce1f226b9a0e7274950539771364f87699e7aafa0a82c46910b19a44ca71a2100a1a3493613e19e27c9b3bc0c624d4706793629c65c85126a99d609db424f8d099e15225431c8f88591e539927a851c9f1de254689ce36827c6786799a77827c49a8e7584d85f55d19a678368cd324f513b0d15b42757d39c83)
(br 65
(k 8 13 0x27c678cd1af0ddada23ed99735dcc33bc17261861aee09364d3b3ac136be833447afa5accf06796d1b4669927a85f4b68da234564162bead64e9ce09d09d26c669de2162164f82d48f216679ea2ee172b6822c6196b2757d39c4ec64d473ade30669620a38dab687799a434cf04e9de3ac27cf526c0c33bc73b4a1deb9ad6fc87a8d9039c850b9072154955745d0c909f1a22a46490a0549d639c950c93d55d13b1de39d7d1b45c4cc854aca52c1f66caba15213639b3a468738f50f55f430c9b07a8589cebead64e86488d13a1b351c09323db94eceb04789d27cf5335a1)
(k 8 14 0xd927c5888589f1ce0e72156d17419e4d8eb1ce67439d5d2341ea4f8b10ef11e45ce727413e3d475b4e42ccd0538f23240d4b68429ea549da11364c1dd7713b15945c669132fc126434a934410d24c148f20b1434a90a9a1a1346926c19e11e4f93609b1345f49508f5b4c33bc30cbb84a824cf90b51dca71812fc65c65d733264daa612a2fc1a4a74eceb024ca9344e70859813b44f84799e15219e4a86388f23e539927a8678cd09d30c1765489d3d413e5f45f4c33bc18e649ea4a839c871262d4519a217633451d131de0b6b02a38cf3acbf0bba2e44c23cef1ea19e19e499d64dbc60951dc8f827c7710a4d85649f334061ae26647710a135cd06191f16b24c1d16b774deb6a7685398f04790a67829c9351c14e3ec47ba62dadca7675824cd139c04d952c893e33c2a44a8a7324f56846d))))))
(br 172
(k 7 12 0x1ce30244c77b4619e264d0aba0e71de9ead616527abf8679811de44da30e73221d639c9da7aae81ce32aba2babf8b59a34f5c10ef1771326855d2d6ce91e0479da498478bf26423c7799217729cbf88f05d93629c419750d2779867d8302e697f02eee6a1e42c6d132c89da3c418121e13666aee618ae99e77a3e17e15d27cdd1061ba3ac30c5749f13a11727c413b5a1068431c874f4ed2643225389f3c567)
(br 184
(k 7 13 0xef12a10b3b4f515d47cb38fb0f14341942ce4398f5b45d447c669e20853c49b16d3bcc91171de3ac618e72e5b9059db95b41d55d23a6c88597f11d5845f4bf96d7041de618933ec16b6856d59c3650d3e45743ed6d0deb6a1f6758e70de96d59c42d1f3d45f4cb88f95212a1ea53992e687d91f17d2dab3b423687d90d10d0c31f6b6b6221a688585af2eeae87a4d88d15b5f907dadad08868fb7348307d9d639d1d17d0fb23ee690d5d599)
(br 176
(k 7 11 0x3ec6456f1915fc3443e4b390d45d8f06958b3e4d195d1a5664332435171171758f0fb23a21a3ed17325770e70a7b1634abf839d7f24da10f49f21ce45d19086a2eccb1e29e1de7d992b28779a30e75745743e59d1ac68cae91e1de8f829cc93ed47)
(br 192
(br 204
(k 7 12 0x5ac7c8c916b7a45ccf29cd177695d10adaee2ceb5b420c5bd28b8649b53badf8b3ad61af264eeabab28e08c89f61ba785675f45b48688bb9a2ee2fae688f9676855d0931f26881f6228d107748f3255d78c2fa228d10c9575a109db4263cbeb9a36c2a0b3b7e264ed1773ec8b8685cd0d90dd2c44cb82ae843c39ba6434b996710d56d6b7141f2468e89a22fa5adcd0c8afa28e1bae2bf24c98b16b4759d05958b2ce8b9a307334e43459d655ad75)
(k 8 12 0x4d89d0c323a2749509d09d29c3ec8f0fb255d5054c9b3ac1b45f49d3bc2fa479eaae90d0474e7344868b3aba21a0f5344714ce92af987398e2ce4ec59c9dc0a38ae1873b9eaebd26c81475749d7cc5f45d43a9521ba68b420499867582748f39c9911d0ef1533ad5d325190dd06ebaa0c72166ebd21ba1baea86ebd2f386e8ed42ab78234e0ada13e6eb9e1ba0ed375d55d4a90a711a3ac6e85888b90e42c63dcf1675d4ed1171d65c8d90b53250d6e43ac1f6e68e725438af98c79d68684a86d1e90f50f57a5c12324eafa0da10d7a43e628ebabce365b92d45ac5adf91cd296dc91ab682fd1d05f8d63ec8d0d18fb3ac7387d96b2348f16b1d686862cb3a2e3165f43bda15ac9d674f9))
(k 8 12 0xb69b205f9a55ad6d2ea16b7a57d3e4674bb8ceafa5d5b919d19b2b6bb8cd8c7aa605ddb166d6b6845acc781cecdad6c5acab686e9cd34616d66d6b5d459c768ce83d50f59d6b0933ed7d6642ee26d650bb8ee7787d8e73640c33bcc90e716517d67c4d9da4cb320b39da0ef4ecfb5f5b964408f325770c5b72b68bb833c77ad6c5aca0fb1b41f636b9a2e68eafa1175f4b583756b595750951ba1f61f69d87da8e19e1ce77873b1e1f6bbad6b681cecdad6ba845cce86b62c0c33bc73ad647875ace1d67dafad08a986487da7615d3bc738fb51d6d0375b954d7507d8da5746eaca0e753c264d796714762d5d22e3ed7d64519))))))
(br 117
(br 169
(k 8 16 0xb8b22322b78e090d65c3225bccb94223c16d3e5810c95c5b130c2ceb88e698b2ce2eab8b3235e59d593b41decb96f2da10d087004324b51b44cb22302c5aba172034afa368ed1ce6385f97d2ba1367685f8a116a2ea4d93a648c584f8bf264d909f0ef5cc30c53a1e10e27cbf3342d4668ed0934346acae90d0a591e434f9052cc799359452cc79932d48f21ad78c9873b2e64418f2d48f52de30324a159429c4d98e18f16aa58e717e4785fa1adb8da39e43c22c294ed06b13623c93146d783b56505191e5aa9621e366d7b22c5816ad78d62b22da5f5712842e649a1a78851cd79da3342e66bc6f4357533d79)
(br 97
(k 8 14 0x4a8c7bcab880f91bda363c2842fe5091e738738bc877b46c78c797b3360dd1b22fe50aee19e3bd8f68c176bbae7108462ee5ec59c7895d1f6cd8508bf93d32eae8bf8c8aee2fa3b58f5e5b30a10d90cf285770dd33ac7b46f287685bc8f04a99e7398f4dc5744513a5cab2053a6e10e302479cecd85e5591da325770e71375eccdb1e0bc91e2ed8f1ce14e21c5ec8797f1ba73828487066afa3b5795dc362508bc8ca19a6c47691ec7bca11a3b4b96cd650478a743c4f8728cd1e27783348f07d8ee16d1b44e85299a479de1de2f28794e17943c9f68d3b)
(k 8 13 0xc9aca23a4f42e2394a12ce768d19735755901f2bc8bc946acb4626e23a2f2cc94607cb6614b23d655e46054f20d9363c2d42d4aeae60f128464c8f28d77020c4998e1da29e31ca110667b260d799d5747d8f18679265dc33c5fb66bcab2b99ce07393e36610eb7839cbf96f5e58b2fd130738933ec69ccb8364679463d86792617e10d20ccf6cd795cc434c581bf69cb797e1da434cf18ef1833433d0d20db302d5af33c935e59351c08f09bafe6c94e17e1b253946d1813e5197e13e10e518478d924ca764d3b)))
(br 115
(br 97
(k 8 14 0xac95e3bc9509514a6884e8bebca53c3b4574af035ada529a21da3bc2748304694a2744c8d65caf20af1ac3bcbf8fe12a5d81fc4995e1ac0dd794af29e4a80de49a9e5cba60232545cae67d85782ecaf25456c106a792629e0a56fcaf1acc705fc6b0af2ed593740c75641d97522c22c5ecb998e3bc2dab5a9e3582e46f18e4199e508588a99132945c8b293b56c63c5d5592e2172d995324c2c431ca133c5e4c88b5aca12e67814a14b722c59717d2d6ad8ad8e78b1052cb8ad9970a16f44713b15908e50b22172b2bb615e34431ca1046aca53cb96ac4313d0c709733ca121e2fe65cad8e50b933a5e4cf5f54b19b2fe33e0beb3ebb97f6ac7f0b5ba6498e60af7942bcbaba62b6179794a785b46d171475d306d54ccf284294d122c8f)
(k 7 14 0x2e56b67c8f31c6bc22ccf54c28415e19e3594245867906b981592d6359a20b22f615e399b25f8bc88f04e91e15b23cbf5f453c27ca78a62d676c51cb5ab647942639260933441ac6e95e0264348dab68a3aba275791471af54d19024daf2bc24cbf564c722d130af0bf24c0a5172364932fc42c254688b924caf5ccfb069daf33a3b43b46caf23ed590735ac2e41b4ba841972508358a1374574d954cbb))
(br 119
(br 97
(k 8 13 0x5e5592fa0beaf2ac85f48f5958f04d8b95e53b04ecbe936bcaa615e5945f457a2e1c35f457ad61e210617235af23ed3b6845acb2ab6057b5652d0f0bcb5e9d8b98bc8d20da57afabb82946f13e08d20c56414ab6af2368d22a68f85755916d294af3443325ed3b15b5ac69c8b857aee2a68f818cfeab2464a11940f2268c896119411264ada1f2324ac89bb222da4495e0a108c13e3291f19d2849b2daba8f28528c95b48323c5e48f8269420a9a96338a723eba93a0a15642f63c8c95e4f13341791b44191e2b22b22486455909b852a96478c75e5cf17d6045c4f109b99a5b57508b14b19c63906508bc97747ccf)
(k 7 12 0x2843d83191527ccd09f3442ea1da319422e425c63c4fa9620c8f33d532ec2a64f815e528b145c17ea993e66852d5316b07c8dea991e0bcaa6418565cb2d62d6c995323c6905f8ae8ed6bc2fca5b262f2b9aee05e59952c6d106b283357917963c4641a47caf27aaa65083d8b9aee1ea2b23b57954d1f33ca3))
(br 125
(k 7 13 0x930b293b24cd107c9730bca2ec99267282765acaf24c254579926c80993750b64cb998e0af2fe5acb89265ccbb08b92e29c37eb791f68c4f431c7c8d15b49903792a4f416b0bbb5eacbca276ae93d2548d2bc18e3ca57ab25f42bc2e4a73e425c5382d6328de45caf13b2d6e98b5b46d088f85d97b2bc6acbd8bb68cb9aee728538bbaea7681bc4c89b10650847d5925c2d65dc6f2fe47ca7029e6cb02b584c9922f62424dde5564af374c3)
(k 8 12 0x5cd8147c4d9da364076b5e45aa615347c57926057afad597b057ad615eac916619ca0869427c8618be95d1cf5ad7302948f20c538418ae92e086af2deae64daa6728b08beae217d2e25481bd712e5b90619735ac1468696d1931936ad7d5c41062d5af54d7911d2fa1427285192aac9e210616b23e64886854d0d32454af217d25468ab25182a46b0a9284c30b5ae6142a9829c6b23e619ca2e61422e486aa61420548d6508a7136368da96d5d4c30bc9cf2a43c417954d1f08b2846d19408d2845e46926d0d28ced43ccf))))))))))
(br 176
(br 101
(br 89
(br 117
(k 8 11 0xa70b893e2e5671653a65ecb9ade1791763dd8f16556ce70574b7bc636664c632dc6ac5395b2de61aee01f57f24c7f18706cd7f61c9918f2de5393ea385cc6996e14e3f8bf96f23c2e6538c30539a6b7853851d995cd8f27c1e76646bcd3be628d73024c9914ebc8b7a82c9a1e9d8ad96f167063186bb85dd5b39c073bca5e57f07f6bd4761db30a7199116a085bddb1161827389da1ebc829d4761d931b31861861cd33541664146a385561c192b295908751d751b31267b85a8bc93230cc15ccff)
(br 115
(k 8 15 0x2ddb33260d347c531f335664c1e2565b30869e25659314d7f04fa1636664cf161c3dd730c3b421793c464d0b2e6ca8b98bfb4e18e27c69b662d461864d9f2fe51c434dbb4ebc86457f45d591811995cc5657f22e2e65fc5cd471b7332d3af21931fed38b9a8ec3aca22e5cc6985c8ea43c34cb75dd5b064d5967c06eb32d0a820b68d3685412ca5c95969c5e43c5a12d25c42e45cc5cb525e5650e1b4264d5963c2ba5c8bc85cb0e78864d79564b9a8ea58ca8d9af20d7b2ac097964c15b34c09f7cc992edb30c68a617914d470ccaf245d5b64d7f0ad9a60a642ca3b26bb86188f8c367d7b00fab62ec304ff05d8a64fae69d83c547216326ad8c69b521a3265dcc6b3b1398f0f715b70c2d2d48b728e56cd35fc56c5ecf709918e21cb99767f8479c733d6b)
(br 123
(k 7 14 0x2826c82750d37430ebb9ca0c9162678a09650c396e2942accd5dcd916b1872d6b288c8b5b4e565771b1504dd21430ea396b4840fa678558678d216ea089eaca6c8a09ca5c8a596716516f3751705cb1e23c67863cb796e505875adc30458688fa2825dcb533c4340ff344b5aca5042dc325675dc852425bcdd0adaca0a333d7736419e2e577395730b596e47c0668fa789561411f4b723cd3)
(br 114
(k 7 11 0x5bade47c678ae86c8b6972a08fa1262b236425cb92dc6784495e618ac88929c2ca5b82dcd31b33021863c8bb25d1f15d35e5048f1472d6579322ca564354bc8a5a822ce52d6563c3265cd8f17309964cb74ec294264b72b2bba1e0a5b1e2f2ac8bf857b0ea382bd875ada115918751c61d6b64d13)
(k 8 13 0x9d82947931c46456479334159234c30aeb025acb107910a16f5cc9929cc10a70b384689d29ca3b1e2ee276c9864ca75ad6f2bc51c326a3afe13b64d6f27c2ba4c8a708b89927c5a4204992bc132ac857ad25393a1a608f34c9d31c33a112204b895d13413e418c31d92650d274d904f886a3e2bca73350b16f0cc987344342c394e14e578c3916669fe7085783685ac3647d64d7150461c578cf30c09f64d211aa364990c90cd51cb58478af3546794e1595dc9d88593b2ee6a82bd7733d0f10b05789f34d47031e5391e2bcd35ad13061d9348456571053ade16b61db30a0a1e0c176c45b5e1795058764c5d45a4af1692f260ae66882d57508d2bccf3fcf1)))))
(br 134
(br 180
(k 6 9 0xb52ea8e873b4230e23c8586957339d951a31732decab5a19345c64d6f03ac73b723241eeca9a2b9a8ebb8182bb8f737410b1e59910b61c699c209d37434cd139c33c324c13c56b)
(br 108
(k 7 11 0x1ca4c834d771865a830c4f9d64e86187b87baee4b85a99e0729322d53b05f932a39d6ec86187b87baee4b8cf053874d3b30c9d04e97e2dc274c3264eb6840833fc8d08b8a718629875b4a4e8418ab14e2bc44ca585b9df14e2963326a5735fdf314c1fe276bf8a615e1cbb21d62ee7bb4a4c9ba15e21430cbb93204cae6bb9ee11a057956859327286184f96509f51c993acc1)
(br 100
(k 5 8 0x15b05dc97182569a62e62ee43cb533c16b1b40c36e56b264c11652b613abb8b29467b9ba13a34ce1)
(br 76
(k 8 13 0x30cb512e789ce06192e1b55b10b2ee64ca505511a609ca14a70810f6e4e51773053b0c7ae62ee6dcc7b26a38708c1594eb05745cd794ec5dcae98751ceb0b9aee31e51cb5a420a517b70daf32621e2bd734ec42c2d661aeed19ca16543c2feb58f63265dca5061a766e431e4ea3a759c215b2dc5ccadaee2e62e6458c39132dc1d63049f346c9a8e0c7182428b9b46b59bacc85ace50575a12ca30ea398275845c30d6f2dc29c30d6f4ec1eecc8cc93a0c7654790d19465ccc151c394d09935acdd6a41a22e630ce5087b3215a3d9c2ad821664c72577674e5079384a50b516f0c3654d19ca2f2709d63c219d2743dc856642265ccb70f72bc7937559)
(k 8 12 0x1ceb9a8e6785cd6516a18714eb2bb27585cc5cd9551c42c73ad60c15cc69acaad8608529d942c42cf109dba21fe18253aca7582c46d1d633c42ca53845c42743ac6995a2d5d90e5294e764c2d439da506e4e52d41b4609a2b982dc971d6304d35dc28e29c6198219e294e707909d16b0eb17c6d604e11a42ac4b89d07397725c758618da5a812631ce734460442d99384a506195a19e5a86e90222e30ce1124294668f10529ce374d11a41ba69829cad14a2d5930ce8ecb2a0dd31c72a2ec983ad7922e699a36bc052b26bc9cea58528dd0a52d64586e9a22d5731e559)))))
(br 143
(k 8 14 0x6cd8f52c2fe61ce751c21614f2e4e76bc3bc2e4e7684c10bf9c34ed69085aca0e7366bc8caade5fd3b0bfb66a3ab61926ac192c3ab616e1a264873b56f182dce71de56cb3b66bb9a617e1693458721e42c21ecc885b0e31ce105049730e859ca18759469d410c3b4ead81ca305a75954f02f268a3a78a8e7384ed5b06695b61cd11472d4ef09d9ca2ee264e1031d41384ff0588ad32a5a9de0e50c1594a3a9e739061ca04496aa38182a39a24f9de17127c708e542c1a2b29470ad0991a25c92e0932e4c139cd30679fe28e28e31814a6685a9a6a392677946c98708e7056d0b3940a55bd3b3bc276729cee182b6b29773947f815ab29ca738594bb87356cef6ccc3)
(br 179
(br 44
(k 7 12 0x3dc5dc728eb574177324eb4746345acd596f20c3ad130aeaee5a45dcc79c30936cceb30c334c695d34c13ad695d0eb4747d1ad23a5744ec8ab1a32bca0ff2b232a9d9d610b10b0759938442c5a5952d61d64eb5a05dd811792957304fb1e4ecc33ac3ace147427675915635b508a9aa34c2d6878ff1ee484d69e21822e630c224d35dce50669b5356cc8c994a454e10b2b6617330d8f0c35dc17e1fe7b96f5cd3b3ad9d)
(k 8 14 0xb786c8cd18eb98669861771cc22c8306e9fe33cd51692ee6c85ad4f34cf7034d7725c8a81567f8f7344cf3c442c1b21322d6ceab2858879866e8ae8342c7ab2b799e17210f20d7310f30c69aee728d08365ad59464d7117172c23a678c32e211d33c6ccb9986b2b1e1a630d771c30ff31eb985bc9f34d3b3ac177344c10cf3845ac5ace11ca87814eb48cf38472a1611563c2ad770a533cf71653963669d83663e906bb9d61fe2160af43ce118c42c42c6c88598e708e51d64988b96b0d59c23566e9fe3ac8364c5648587fb1e13ebb8eb84faee78d7b10f5ac3c43944fa162ee75b661773ac3ada95ccc313b04c8dd2de70a2e027d99264729ba3050b34c5ac31a3726eab25ace51d68988e18e0c113e7f90b3c472827cff3ac5ac7f86acff3ac831d321e42c7086cd0b3942eed59c306793ed99d66187585a4b5817db31a2bb96e7b860a166985ace544c8f))
(br 188
(br 62
(k 7 13 0x3323948d3ada122a1e224275bba1a21a25dc39593294395a116545419e4545290e1995dda50eb2ec8f072868ad24557316f0721d63948734ac985ad1534c5f07295a0739a278824ca53948706894ad28738e52edaf0f11ca53b3a16a0aa758758d12e278a3a0604eb1ca39dc50d5b0ed0aee5c55d)
(br 44
(k 8 16 0x274e50d95741924e8b55a42d5150bb84c9ce4e98222a27414a7785a9d63c4c682c4d293611631ae622a38422d7328c22c5a9a613a45470986668685770c15c55d0eb19968434466a2a2951d1dd1772e2ae875873a2ac6822a4cb0e5a51d79413a0e517ca521c5bc87b4a03fc459062f87f936b98b29a65d8205a50b7b4a1a65d91e1fe16b43c4f88e2ee1cab591e4d8c98c99060b55a45ad150993048f79421e5bda504c8294cd13a41ae616a699762fbbe1ce384384991e213a1c2394a521c5bc294832ea1c24c9765f8d19c30b5b86f581822948b0a5344294b55cc1824f8ab34c3048b8469a22b25ab262f8234d10c3334274c126c684ac8608469a2b4bca77b3a26868870b3222a3ad1d0b8a2ac683859903ad875951d2ba1d64558d79408a4548d0a53842d6ad8eb22ac683ad992e28e8664d0aee5c55d73465)
(br 35
(br 86
(k 7 13 0x384690a5052ae2d28f21ca8c8408d112100e764c49235593941a40d2c9ab2689820e11ce26cd10618f215e4c9ca5285acd14559d0c92425c40d31a4649e53bc454e73451d09d9d627616b394cf0cd1ca52b2608594b395592d6ad8689d14558d)
(k 8 16 0x2042d4d308132616a45460ae6182699361761823b8630812ba498739a6d787095d2422047294e04e9829095d1ca3885ad5b1d62d664c5291523414a6885887922c3bc304b114a618b896a6687082946913268a3a089b66a3aba1ce15e2d45290e282564b2b4a13b0d128da308313b26d731a65d8575a50b7b4a1a65d91e2de1cab582d48734a3886959320da90d305d96b116b98b59a62dec99062f81d6395731a65d8688c30ff2d4871a72eed2936ef814a609ce384578f10528d21c24c9760d21c24c90e5f816a305a31e4159744a08f218234b521412d622c5fae6182698528c10c145c5a8469a2c98be77b3a18206091a1c24eb3a2b64558d171574790b8aba334d90609ce0d1454e1265e51341ca3c8691b20d2468528d90d2708cc8d1774132709212e21ce68a3a08ab1ea58c9a822b633275a76282b588aae2c680c971599342bb97157465))
(k 7 14 0x574395130c134c09d30521177574728e22e239456c4eceb2741fe28c898d322c2eeb896a16f5c4908e530ccd1212e28e86ad711774ed5d1dd0b8bb24558d1715743851d7943041b25290209913a334c1484294e50609d1342bbabace89a1ca5c41a48d0d92b270868bba099384909710e73451d19308d454344b5b022e2d58cca76c680e7344539a6bb97157465))))
(br 206
(br 71
(k 8 12 0x113077b96d18c7877b9614655b26068b4229d410c15946ccc9a8e326326559411935958752c19a64ca307392e1de344890e7304d30d11a60f728da310b64d3b5dc22ec98acb0261c43c1fed19861ce43cd35dc56445d930738ab51d8708a98616a344d35dcbf0654b522ec98b2b0e1a6bb9dead8c98c99950c3216d1ab211764c61d8f5941a642da304f4ab3bd9351c0eb305c30e19953440c1644c9574d30d364d3b5bc2fc8785198615b67cd3069ad2ca8728a30ef22a1a2609a6c988a9a10c310b22a304d35dc1ee5588a8c134d6f63c332565a5085aba34569604694a0b1a0e770c39c3bc5b8e770cd30e544c34c909472de56d9361d6b)
(br 83
(k 6 10 0x1022de4842765ad691213748b06cad21ba36577204f71772427881026e8f15a44c851c9f0bb204d93ac3265dcd49322ca2e6bb9b210b64c5cd77564e5)
(k 8 14 0x2ee64c5195e0eb085ab272b2652839c7b90f26515064d8f56432661d6f364352c3992d086489f18e192cc86e8d9192ae82d4529d639c810f70a539c33cf1345690a38eb16b1b731ea3ad21ce1ca85aee04fb324ca2ab988b96f04fb1e5bd472d68988782dc64a765ad6f34c4ec67c5ac3fcb574c9319e42c42c564e51d6b7b262f833c4b8c7a9661c8787b8eb28da30ab14a0e756439cf120c51b261475bc61d6b44c3acd3039d590e53c43ac4ece524c3aca364c63cad96b16b5bcd317c43c374759462d62d6b7a2615e43c4ecb5ade698eee387386c9ba30e276b983255b5dd0f0bba765787285dcd13756f0e71870c95ccff04c9ca5781ce688811cab997733c2eeb4878855324216d1ab2b790e18e1a2788679a139434c15a68ae67b86997339cd515d1775043741a2bbb46505590d11876656569456c3aca303257756cb78579990af3953b5cc2bcd32edaf)))
(br 62
(k 8 13 0xcc9690eb0758f151d691c428e5c87bad21ceccb4a1d639c5a46c8eb1ced286c8e24e822a908ee12156c81056cd13fc7b9e20d32e66a8638d3344e70c93ad1d0eb0da4540eb665a5034cb73ac8d6b42b67f8345731a67b8698b118675bba6686943dd8f1923643fc73ab268821cb709914a2ecd93940e72eeadab250420c3fca31a6a3b321594851d0831a62165181a6bfb42169345954ec365410a09ca1861ceca941345597b41861b443c69902cc9210cd1b20e634c519ee39cd1774dd0bba762eeb98d91771b228e5dcc93ac282f39ca1a52426997339c6046a5871a12e2192bbb32e685c4c317109d192bb9a6f285cd6f34251c332ca89db42bb9413755d)
(k 7 10 0xc7b425bc302ad8a551c2e2778e515b13b3ac9d6342e25a85dceb1593bc7f98666870861a42186778c74741155fd472e21a6bbaba07f95956c565c3366618b888b15d264d314731a474c394f64de50e50bfa761a6a3b320529a21a26199aac8b88cd2ba274d915d3243268b8b79863ba53c4ecb79866682b2c7a965bc9db1a1c2464ac8c9475b50b798623a1ce468c395d264459a623a61ca78c691d45d9379465))))))))
(br 91
(br 115
(br 137
(k 7 11 0x63c2657f51c61d5b0734d35fc5fad60ac96931c2b2ad9a6688264eb0694992d23c98e6e8b284c97153c13a132c390aa38c382cd875ec61d931a6b59b286816b30486b7e5f8b5a1e08f0af71d6b16b4dd8f6740d32145a9a20c32742d6429322d65a9b21bf2fd9d16b16b0d95c48d13ac68b8ababc8304458eb2fc366d285a85a9f22e43ac3b7d434c1666c8dd3ac6f5fc23c166698eb5fd8f0a39a617e43d935ad8b)
(br 201
(br 105
(k 8 12 0x13a6a8b11f54111f22c2d6608b69b2384990d5b160ad9b2598ac92e0853e4b116a868b59a10ae20c1e47c8c7ab223e9fb3a35656d6d0831664891a22a2d446845460b3222a305a926453cc39733e418249ab28e9a22d60a79f23e853cc12641664881348d304d147415914f2cad48b58857a48d3442344e932c68b5842d6b62c8fada5c82f8264b53ac2644896616b6b41bf4658d059be6166dfc221a8cc8a096b4645ad59144172d68ac96b635d9394674b483ea322e4d50af2d20d6ac8159594791f4578599224c8b9344ad)
(k 8 14 0xc105fa8ead82fd470b913f26c364bf2ac14a3749b42c2bc5fc7f9362fc17e86886b1b138a79473ac5ad0b60c730c10c5a9e0e52d44c89d26cd90ac9a23541a2869b217e3443e88f45411a6c9f202f8af3446b25c1ac5c84758b0d65f88f304ab0d51411326ca160c1344172609aa7d92602b4a51ba689ca0e51fc1ba35837499434670d12bcd908a9a22b4264dd31c4746e98205c94a374e50dd31c3446e9827d9060b597926421a4cab2137264aca762e4d105d4796345943e8e14645c9aa132384eb09f8f2564b48fb13f5ac0f2254589aa0f21624c9a2428588d51ba0b5a1a474993452111d16b5b4b931c122b589911d1261ba4e9f616b5b46e80971ac732351d344c113f027c3c8856b46e8c796b5b47d5044fc2150d1ba6885adcf3163169f91f1472d690847d412f25ad3b0ad86e2b6df9870a613f51d8b27c99364b3))
(br 185
(br 181
(k 6 10 0x3169f86eafe42c6183dcbf1b74fcb30364bf2cc618b493f1cdc316921e17e42e2322c14a13f364f926c63c4fc7d31627e2fe398c34347d9ba1261ba6195a5d88787c91d5fcd3)
(br 191
(k 7 12 0x2ba30c3e4d10d12b430cdd1871862b434a619ba3b85d8698de28ec38be02ed95484d28e624c6193628e60cbd8c1b560878d619cd17dc1ab265b11ab504ae8de28ec387593b30cb318d0bb1a6c78ccaee5a415a3453f18223ab4b6213b2b6c691d654aea3e2d23e461870c3e4d33442b23653b30d952ba04c966a3b0e868474bab561c318e599d64ecfb)
(br 211
(k 6 9 0xfb38a306d486c8ff21e72cdd0bb3067585e5f310f66433234c99316e4aee07faee72d9d4dc386598cc95d1c3356caa3e1596ac5657b3fd5b)
(k 8 15 0x4fdb35dc71cbd85e56926e4fdc363c60c2b2ce995604654ceb6228e2f2708a39eecc8b895928ed286186197634c2b26e8ac9713445a41f6688d5164ae9ee16627e3b87297e7082b4771362fcb522de70b313f34c7d8c195b30dc36bc08f9f6a3b6257434aa3af20c19665e5f30639666a8bb505b70608eb3dc5950b0db8e6316635c31d6c1860c698eb715770ce83046b0c160d6947d47171069b322e47caca17e063b525a46c96635e47cd3345952ba31633a62c9d31ea0a7e2f29bb9e31a564635951c30833dc62cc68eb73c2fc6187f966f9b060859837cdaf5dc23ed59870bb34a5742cd950caa7618ebba1e3567fb5ead818b3ac2ac3047cb164596620c14a708e65f80e66c8c71a6598a51793051f51c34c18c9b1060de13cb31ab13b069b2aa3b5e6dcbba3e06dc6b2cd41034c992eaa3b0e3b81c2399560c12646c9665fa7e04fd9d6ad774ddf7))))
(br 193
(br 97
(k 7 11 0x1fef9976282bd8634c787222a2983e4af2eab88b68eb1baa0a9e36e0bb2f67299920c154c68ccb662e461dd72642ed7517932aacab619d2f239861d0d13729ef991629ebd8bf976b585dd1f11f27a2edaf04c9d636e5d8644991af2bdab5fd3b)
(k 8 15 0xf93446e9c32f60359a22fcf91bac682e46b17f1fe47c9b08b2fc070b493629e6ea1617e09b5fc0debf97ea383165fa8e1792e4c71baa79d6087ad63e85e57f1624d9760eb282a786fc758bb14f2f2d4b4e2f2acab604f9d62a83565c5af3ed5951c29ebd8fb176b59261ca1ba638234d11ba608b59a70a7b1a01dc314739e2d6db81a2acab6f991623e69c2bc8fb1abd95604515b0737ccbd8be1ba3c9b2858b590f1fe5d9062fe1822826cb863ac458274728c100dafef98e622c2eabf9d60d5394608c714109d574d98a46f0ba9713327d9790c79baa0ab21b95dc3166dcaeb5634ebdb5e3ac17b356bba3e6bc3326ad415fcd915d16981c5746737260a762ee1febda6e1bf1164357906f0eb4ed5d06085b70c61cacaf6276459a2ad806c8b61cc8f70d7f0d0b0e2b6df97f2fc5ecff5acb3))
(br 105
(br 225
(k 7 12 0xd79b316d2e25e46bdf71650a390b2e57153d8b10b2b61af27efba8ec38ae85759132a61d1d1596ac5b41f21dbea07c87672c6b1bd8b1791bf1ee1d6a3b16a7857831e358b351d8b4fc51c31ab29592640c1755652b28eab6bf85fcf918251c7b8bcab60be30418d1ac9d3e4bc9720ee21a2f9152b42b611d56c56c63deb3dc8f5fc5fd3f2cd6b)
(br 217
(k 8 14 0x27e69425c4ab222fe5dc16b1f58b2ea7b85054f0af5ac9316b2ee79d5b17c62c2b62f94f1f42d64995b4348316b0b50e40ec5a4711d434ea796b2b64991e3ee11d2bc3e861d1d80d7f04ca3a3047c96953c53d6b0c8aee1916ad7f56c5d447c994062d64185a58b1327085adbf28e57a7e3585051f3722b20d1204f75fc7cd3b17f06f1ac1595fc9f15923cf751c1a25751f1ab5fd5b05f0f73c6bfad659862d6b0d10990a7b164e9f20d129ec5868a3e6085a57f2cd1d15b1f215b75c53cb58d6468b891d0b35ac9d6342e2a384fd912825c57f14761cbb859ad6ae8bf93f0b32ba08f51d876bc0b351d5d059a8e6886957f27eb5b169e9721223842d68a8e509f9a23544e8d3976ac9691e4244408d513f15b634ce9ca8c825c598eb3940912cc8ab32126ac9a24c813a35b1647c62c8f8be1a24b8eb2e4ad)
(k 6 9 0x18d34a5a4684f38f75dc1d6d09af13b5fc1ee479a728ebbb56060a3e2ed3b0d3a3e1822ec7ba76bb885885ae2a78418304f3b5e6ac8f0f72cd4762c37ebf83449314f20c72c42dcf23c59b160f773c71de763d6b)))
(br 97
(k 6 11 0xd65ec0bf8f969d795ec5fd591595dd5b0f917250431e22a3595b6ad6553c6fc458dfaf62ed6b031eb29416ac8fa9e17b352d38bfab24ed5b0af2f63962cc7310d1723f8c790f2fe5d95b5adc3)
(br 225
(k 7 13 0xb29870b689b91f27c2da4b84e8fa429b2a088f8d5b4e1ab1eea0b1ebfa7e1321828e8d08991a16ad870d11b22e463c3046cafe15d30e6c8e5182fa8de05fb426c84c982858b882146cc9f3645cafe9fb16a386455d32a61c2fe68ab21e961c6fc15cdb91d5fcc39a2b2ab61a23942b62b63dc8f5fc10a4c89d3be13a2c95d4fc09b214992fcd90b909f9325e4733056b)
(k 8 14 0x4fc2fd8709fa3e3dc0dc2582444ea8226423406a3afe18e2ca409b927e4dd7705f93f51c858479eeb582fd872b630e56c3dcdfad63fdf322c4fc2fd870b91b25641b2d0a762ba18b365411329fafe0732fc2fea0ab242c31cdca7e2f2604bf90b4dd770565795dd5b6ac2b24ec5c9a23545746e8ad893046972359a26082444e8fa31620cd103593a1c25593217e1ac5b11f1cc61c9736457447c7f8b5a7e4289f9726383754115d56c4fd6b3dd7b02764e9326e87d95d30451cad88f1fe4fcc701bc9d14aa08ad8aca8e4ec99364eb))))))))
(br 117
(br 157
(br 76
(k 7 13 0x235371dc16687859a7e1213ecbc8ccaba609a616a15a274ae9a613a0bf1dcb50f2619c20b28ee72829d9d16659c7d84e97e30c68c7d95d305a9030c77395593745b42cd7706e89d6945d93e0bfb327d9792ba8e8608890c11fc23c9330cc906181868693e1a640b4a5f85e57326e1a64f8bc9025380fa72a8234a6357905cc814fd5d2ccd9)
(k 8 14 0x19933430c664cd0953855907299a37415a7289538434cb146431e7285bce534c35eec99a5c86e97921a14a599b20ad14e21ec18e60c943c7d92610f5742ca60d7f3ecb302cd73176668d90bba1e618aedb819c6b481574a0813e7d9415fc29d7b0b79f6c9850429c1f7649eb0659843c7d99a32429cd924c1925e45dd5d27c58824d7f17f5bd4134c21e538539260dd5045e48694e05f9024e8c13eca30bc94e2de2de4f9f617729c64d6f504d305caf20a717e7289f3644998615864c538539462cccd0cc8e513e37459a8229cd90879ca31ecc98618f70c5bd9334c5768409d12a3c81e44993a618bf3846e825d7f17e17f6651905fd991e5791990b53324095d5a4cd02d245af230cea92a2de31e24cc34840a32fc51d7f3ec24cc36645bd5d3251d))
(br 108
(br 163
(k 8 11 0x14e23429ccd2ba06f17c13a37825c730f9274b52fc13e5057317f29ec19361a61c23e58129d8b15d132044b165a8992fc10a27cb508d10a27c9926c394a74341462f834daf0994347718b2e432438853cf92142652117327c9b0a3093146c38694c9b165e57306949913ace97934ca71f42fc2fd770dd594366c593e0854357916f2ee06f1f5651bb3064f81ba4caca27d9510d5e4a702fe37b062284e84fc811923e8a701f5ad6949927d5d0b6972294684384bf827c816cd8b2741cab681f4815742ba6b48127499504b3)
(k 8 13 0x5e5a70b9932d985cc4d92628c394cf015b42264c363c6cc27e5988a33a5b47915d19a70aee316316d08c5ade05992e2fc892e623d6760c21a334c382cccd505b30a7b5e132c385058b2b6d9b0604d96a2e48511a6dc18644d7b326d08c997330626e2cc6e9864c8375412de53d8b63c2d4db9a13fd650a72f223c8684e9660dd5042bb6e19d09d19a478c1966a08b389b8ae61b4204489f48472b3a0a7166ce93a1022ce2cce537417360d951735e50d26559))
(br 73
(k 8 10 0x1ab334d3a825645e58f0c333259ca0b061f60b933464b1e1ad3ec6b58f27c5e42e54114e678675414fd470608b3b1e0c356d8356431c14e9f85393e69816c9b0b99363e8ae96618b27c60d4f3ecc90b90f91f4cf51d81089973326b38c9a9e2e6618d399308e99a384304d3853ae6bc9196ccff0c3a261a60f26058764c3ecc78c793e35e29ccf0c3b5e9fae61f663c61d3f05e5871f6bf93e33db351c33c4c98b0cd0c90c9264c5bd230ec7a9e0ceb5ebc94f02b45d992f48ff61d5b60d65)
(br 66
(k 8 13 0xd32262b61f6ba8a09932cc17ea3a2607dafe64c3ed8b51c3ecc093f5dc51cd589669bc614e53c61c61cd318744c0c66991362c14e53d8764d4707db26bbb960c3b16a387d8ee829c22441684c5b4a234cd04ca82182539ba59856c61d3f5dc29c8e8b8aea1ba4c85fc9f0893865f8cf0bf2fe31b16a39a6d9864862d8f1925185058b2cc1f6c5ace18b1cc264c5bd263d4f0b69924f45dab6c181f6a39a62ee1f6a39660b3146bb85a864b0e2de19a519f6a38254a71fe356bb8265870b79667da8e25b960a7146bb8bc87305fcc93ec3edcb28d471ec19e1bc458bc8f6a38a085f8adb46bb864a8e398264bf1773045dc27c9f8bf51ccd04ca8e64966043aea1ad6942fc872654705f93f265770ba89f932a389669b6614137413a2c85d85f136136a38fa6485f8bcab659d130c127a282c585bd8b334649662b22b2ad82fe7d9923165f8cf51ca360d73)
(k 7 10 0x4cb866cc5bc5dae618f5cc0992cc6305c93261b66bb878cd3069b0e898e19e356c2cc44c7b06484b61c7db96b9864a030cd44c18cd309914e59b66a382ea3c9860a72cc324ba986d99fe15a3845c82de3c992c39b7086ab629e29ef987231e166b7a2719930eadb7e4c8448c38722eca796f5d583)))))
(br 112
(br 125
(k 8 15 0x13a1060816bca3214dd0bb0dd20c13eb984fa760dd344af28c59aee0b59922826895e47c0dd60c8b1af2de51a76b48c58a30ff24c0fe2745bc8b6ac22c354ff03f9660c1b26598f216623c9d5fd991ee9d87c9871ee1796c479022c3c9127fb32b28bb8a51470112d68ce22d994ec3446aade59a3e0f22ee19d505692243e4a50b4912294ad08b32630c214344b4912519ba5799a10609d24c579f214747c30c6ad7718b07f344274d517ec9a76599ca0991dc4346890a172344af16b2e647c316aea76b482756b0b790ab983345a92619a42aca10a23a5a8b92bcf916f0bfa8e29c35a2d626b26b7a7617f64ca38244cd11d2757747cb30578ca15a6683e440932428b593b16b2bc9d374d3)
(br 127
(k 7 11 0x33424ccf0b297720cad0a529d830669121321a24188f96a568b493f29d730d91ca2bc504930428bcab2bb8578b508329d6506e96f59cbc91f5057301164199e3756560cab04c97e132b98334dd60cbc82c4a7434a304989131c1264fc24c638f2688a711f2764599a14a15aac899394b3)
(br 123
(k 8 15 0x418590af0ad20c2b49323d830419a20d647cad11f13f1064294eb98c78bf14e16523a2d67c9022546b05f9f22c91f019c835ec29cbb0cd1643345948112a8f85d89323d832ac37456863d670ad23c491922d627e2c85ddb30cf2ac27e4c89fb16b58d6b9833d8b2d613f51c33c9fad6d9861cd58bcb4619e3e58b51c3e44c91d5ad8113f08b33d7324c3742c8ae85758b17c2148923d3b09d36419a454504895dd1f34c4062d64edc70698bf5ac6bc5fa76c584ed5d5e5a320316b17c4f46e85393a2d6c7b162babcae606c97ead816a6ca7ac5979164a3068b6613229c68ae619ac181a64ea2e0cd0d4274b9a7a5381755d09f09f4f41f26982d8d327c4d2749936435622d4718717eb586ac45a8e5ad730679162e428ed597b27d8324cb3)
(k 7 12 0x29c33cad0cf5740952bc79099214dd0b219e16b604c795e09d59cb59b219e39e604bc8b5b3a578d968c1673756b05699e19ec0926132274d914f16f59caf64c6b04a89d3e4274dd0ad16267a1a2de09f274d90bf14e13a17c4f9935bd3b2cc5742141e429cb13344e9f20af0af6746b02ed772b69d91e0d15949d8af434282bba3e44814e4499a2d629c9d05ad65214578d66e8d58af0ad0ad5e4930af1268691f33d0f))))
(br 114
(br 105
(k 7 12 0x1ac991594ec14f1f4993641221e5590dd264ad0dd19e14f24cf929c15a2444c93b1dc2651f0b6aca27413a4c9226c9660720af4f45503996562d6d2e419d5ac9315e21a1f49d8af3742ee8f85385c89a2f2dca76598ac99e8785789db920bf24c579f2276132579ba16f17e9d8684311476442da5caca8f9667d84653b0992bc0af29e3e9320fa4e9b203eb2609d2e58124c6c84e8951652e4af3e41592b4af33d17)
(br 125
(k 7 11 0x1fe132b98264dd099304c31210c1132b79660b36ac2ccd091617220d930172265652cd7f16c60cb985cc8b5bc5f8ee9d864ca506693b20cc114716f2ca2fea393b6846acbdaee1835bcb28345654ed932cd1f06e9822e47c85c8669f2c988c8608bd9ba4c8f930caf13b3060bfa763c8b906bd654ecd11aac982656528e5645ac4ecb315960cd1b4229e5645fd3b14f5ad933045cc29ebd9861725ccd53e493)
(k 8 13 0x47c5786e88f936b986c91f15e6185c89909747c1932645cc7b16b5956f364b313f1820ab3049b097156599260ad1f2578d904089b365731660935647ca1e6785f8792762bc2bc83033d6b3e4930d50730b913f29c7936404c8fa7cb6257815eb59f249ae62d60f910657867926c185dd1f13b2ee3e4af0b5a7e49ae65d862d470455ac282f89211412e5b30f928217c2e4265651f2504795cc504908b918b18b5dc7ccc5b42b7b0616d5dc60d6547c1876ac45a8e30eb585ad3f1f2b9833cf90b96858324cb33dc3045cca0a3e0cd56ca092619a9d89d820c3049b17932659b5e504b99260b34ec1666a8c124c590930bb2043349118224ab21820c15ccbb14131c06b374af30c9904dc732f6b984985a906c981824684193629d830990a51824d8a75ccbb0ad92e16b5dca508d14e1324d98211a29426e398b38c75ec99374c3364ff)))
(br 110
(br 125
(k 8 13 0x4c9a64541f2b799a099434c114f1fe0f933460b260c91fc5396608b1eec199328c21c669a60c11ab2cc5d4668f728c698304698deb5afe3fc33460cb30cd28c69adeb990a0a509d186698c119ab785a4429822b25a4d35fc132609fe9d84f818eb38d604dab07709931c13e44982bd8234770891771e49f2ec1691c4909123e41365ac893242ded58608c75ec5d9860c7434182448c93447cb26418b580d660a765ac4ec64d6b01d6f16b3dc3247c86091522431c9d0648c5912668b2a2a2b84f9ee2d226e4855916b3e427c4289d3240707ba7713b06518b785d96f5dc1a2b7a762ca53d6b34caf)
(br 127
(k 7 13 0x15d28c16f344d930c0d1364608e65ecc185384ab4614ec194604aa6e5782fcd12ba6c98619a12a518334af0d1364c31f59d030441acac18364d1132b984eca72ba162326b2ad651825c639b261a1a3261ee60c731830d964c830c10832bc0833447918e6c986b386084c864879334504c70a73041171a2c18f21828c868992b290a4ecb3)
(br 123
(k 8 16 0x8b860ad60c9335b32cc09929c60ad60faf18ac83e932d99a60e628c264538cf2cd830438bb6cc29cab18f5ac51c2fd6b62c27e538bb9b315626c41860ca31a62fb5e0b594634c5f0f929d8b1f42b404a8fa41bc65d8b59a6b382fe26c2fad67c95905f9464ca1a060aca4c8679f21a213a4c8922b22d64cb52324b35cc4fc0f2518d662c28cac89943427eb98ab1a6b383c9592d226821d6519219d2ce6890d564854ec09d1f42649b2cc21a5184281f44293a2948109f8fa4c96610d18c62c9f18b21ac18d30a0aee146a38505c3146c18d08b2b162656b2cdff17c43418c4f8fa09f264d307f19e17f51c9f0d12b20cf5cc69ad6bb813e8689b265652cc793641bc4d8b78679b959c8319d21a0d6b38bf8e621a306fb906b98282a79061676c5732ac2e6c582adaf04eb06c58fa28e4ec3c65fc5f60d0d28caf)
(k 7 11 0x22622643d733342d68795e18b2ce4488d0c942cd9015c7d2c40face885ace4c8538b13341744a81676c46b21c0a2d28fa4c8a396b0cf42c316b5a1eb990a015b420fac593a11322e3e8c30899171f4618f24c9b22b251c0d62758b2ceb58358d521a3642648513a8b90f2bcd3))))
(br 108
(br 123
(br 89
(br 73
(k 4 7 0xb5861d476acbd807d23d676acbdb063565ed73)
(br 60
(k 7 11 0x2e462c62c18f15dbb23d6b1f445c61cad855b16a384c84ca821325a4b284ea82698b798f61d6b70c27a5398715d03e92e15b422f614ebb90604f9a2a3867ad6c585acd08f91f452932d9830eb29415dc33461c9916d505470a0a7e2ce67ad6b984b85b17f12c8b85bd4147c18d16dc30a0ace5bdab23c316b98b8b0e4f86887d33d83)
(k 8 12 0x5ac575791720b5b4e5e47d1af335b31af60c1871f44e8cd51c19e5584c97eb5829ccd0830d127e4b8fad984e8cd0cf1f58305fb062d6b985ad7376c1476cd730cf28217ea3b06d583342649d16c2d63e8a396b2747370dff11410a23d6b1470d317e1322dad6e185acd3159086afed3b8e0d0afeac8b5a7e2d91f6cc1f46689710d19a274bf30ec18d98a0a8e3860b620ca360c2fcbf93f5ad7303e88f5ac51c17ee384c8b6b5b8617227429ccd18b0a09224188f9323eb661c320c4b8274bf12e37e41b8e47c634bd84e9462db06f28a397305fdc351db30bf1792822e62db8634221a2754728d8309fae6324264bf18b34d6b7fc5f)))
(k 8 12 0x21a20c29c19e2bd7b20c79086af64983e4730f91721f2538f210217e7c926b984185e46b2e434427a2c90d2049b07b29c1325f92609d62c282ae89d47c19eb684faba3e84f82fc9b3e50d60c13b27d8b23e16b3e50d0b588305f932319f21793e4a09a21792e49f7fc18c2948117210226c2647d099214d10f929c7904fc5b17c5c8bf14e49ae65185acb69f22ee3e4449320d9aee09d62c4cad67c813e9db162648929c1025382247d3449102823eaba4f4812e4d3))
(k 6 11 0x3c93f0a314e2cc7d13f1824d81f49b2bc26c59a160b69325984689909d132598bf9c31b310d70c7930219e5a56b29c53cc315e8b82647d04c8fa4682f2a38a7ad63e8c329c5f8274bf8cf1f4b344cd3))
(k 8 14 0x23caf2765d8454b482bc8b2ac5ac9d976c19260bf1f69d83ec8faba23e4e8ae8448552747d60ca31b30ae1820fa5c8c962cba8b586358b2ead99260c927c4a84f89578d1f0bb8c14740c95ad3f09f5dcb4b169d9a603e85bd693ec890953044d0448f926c29c7c8504ac9123e46b6740d61f4d306b13f1f23e946c585586ad772ea69ace1827d90a06bc891f45ad674fc33a3ed470c918233d835a46742d63eb162d6b39f24983e47d051ad22e43445c98228e5acf91acaf028db75dc2e4649774fc344c147d73)))))))
(br 96
(br 181
(br 115
(br 188
(k 5 8 0xd30cf2fc34cb30d317e2cc951f32f6664b48ccae6688b48d12ca1a4dc9592b4264b98c7ab26849d)
(br 125
(k 7 12 0x27a42c7b87bc161816fc61dd330c51c7c8b2b52b985785787c97eb98bf8249a90ea4889f9720f7264af2cc1fcc1986e182bc8304193210b2642bc9319cb31bf18369cac986bd833a729862cc132598be099394274770dd1aa59b523e4bb0338af18e15e3f857b06418a786895e1a25f9260bf2bc2fd0b05fb7e67d832cd93)
(br 89
(k 8 16 0x4ab42b48d0b4a4e864ccca6e216b4a3a13b134694c093b2555d0e1b1e34263d690d4b9a2fd871a16953d072b0670c362664991932bd870d089215b04b4ab6860c3e58710b18760d930475812745d84396a34421c3b86b2642bc676fcbf0699772f6cc86a4bf61c5b42fdad64d3f1590bb0ba47464cdd26464c8f3fc15e3fdc70dd0d495e9ea6e093216c98d323d8f74c5dcc1821c2b61c0b564d770bf61caf0b50de1321bc670870e613c2b1a715b3065a8699ee47b3e0f171c3e472a6e326216288d323d8f068b422ba234394dd13a4c824c5d8be2ee63d370bb2fc870bb1a15ec265650c9926132a396a57a7e0d0ad21a24849d9323a8c18d4c1622cbd8d611d264bb3fd9d069c51cb517ddf1a116d13b684b971c2ca11ddf0c3b7ee395e1f206f6fc6eb0e342b4afe2d22d2d488596519f51d931f20f71cc2d5931162ec7b1191b217664c9919cbf0930f767c3e460d3b5fc22d8f23d8b)
(k 7 11 0xd30264952bc559ba16a29408ee38ef2acd11190e51a226e12599564ad05d90624cbf09321644c31eb285a8c3aca4587330c1a2558ad34c8f034483126c98c9a162ec22d1304a9722b4689c30991163448334c11d2acd106998e09334cab09d2ecb905d90624c64d132fc59049b2642c22d130ae84a91a2d24651d037a7a4e9722b4d323d8b))))
(br 108
(k 8 13 0x11e9e96d0ab17e5cd0d1932f67285f84d86312a679a689872a160bb5cc26e4c9860e628c28cc710d2ce619ba7f81dc9907f932538468c396f4f42ca685a927659cdd2bc0d524c6194e6982e65583ba2e538344993fc23430c234ab374af2ec3244344e8b299d19215b4207c9aa3242e6399564db160498e50ee5591a5784685aa1a2746e4b2b0e2ee64c2bcf95cc992fc6fcd4885ace15ec9859cc316f07e28cab4dc6e5690dd14728c6996710b64d7331cfb055ae624c1f21ecadb061aa3e57328c1a25199e06e90d5947c8435651f2d0839b1608f244992acb31651aa27a604f90f91aad089934cf7)
(br 87
(k 8 11 0xa311e62c09eb1eb9976b382b24c9aa0cf63d71030ebd9867f8f7344f10529560ad674bc9861061fe5185ec235653ec2eeb294f5e4c33341ee5185585a98635851b166a9de1f62cc618778ad0ef1f6b68ac99a0c370c3359343db9064da14f419e46830d592b41f25299ace95d4dc1f2ce8668594bb5dd992ba13d2d442c3fcfb595935cc1f2ce88cb422320f9675995944643343357b6745dd6d6e58739421e4dcc31831835ec30d650c3146e996616530d671671667b845cc9099176558b28b99812cad482646b59c5fd3b08d334c33ecdd)
(k 8 12 0x678435171ee698e50b38732ec698354c719e0cf3dc33d0b34cf11790d33ecef02eeb39567b864cb33fcdd14710b0d53dcf10f70f733ce524d7304a9a60cd20c5e4332b68cd62cd33bc166434ab0c73ec2ac324b33fcdd0a31761a161cd30618d30c3334fb06199abc9de0ab17261d730ff2cc3bc5ccff30ce50b39ee2e628c2e6cc8e52cc5ccc33fc39418e7fb327d9ba3b86688783ed935cc2fc7bb0e72926b2818b5ccbf0c3374fb0d115939428c599ba2ecff0b98e624c3166a8dd28c62c1feb9ace13f5cce505953f5cc519ba5d863cd516517eb9847ad2699ee1f6022c69344ab0b4b325ccbb20c60c20c788d6169604fb0d117b3357930c2c455866af2087324574ab06323234ec0b3a5e48f0c33ecd33bd3b))))
(br 81
(br 108
(k 8 13 0x3e468868b3a4684edcd09b9f2ce93a22e192bc86184d9924e81a24f9f646a1a27613a7b8eb5745743449f13b30cdd026c529f63dc12a3e5813ad4704f86497e7d8f74ec0eb5743e53d0b54346ea8e0c93756504f84e97e7d84989f0c93425f9ee9d82ac5813e10d60ccf17c33c793dc27c648a53ec1f63065a83ecbc93d2d53b27c16a4a89f33ceb20c21a7c8688bf18e7d81264a8a51591353d21a374f72bc1367c82fc6509d4842b2468dd3443fcd087f8c751cb2a1a7d89d82554724c5b5830aca7651c7fae634c599ee0319fe29c7d818c9d31659a8e1f60469fe5f8a743413a2ec9f2cd3b3ac99)
(k 8 12 0x1865686199a1756747d8f7354186568d319a75827cfb12a0ff3250d3740fb51d73067ab21a6a383fd830fb56429d475cc34c0dab688d33453c5399eb29d61920f7345590d692a1ee68a8e0ff60cac8bca8eb99e249819a5bcff09d06898666ab218e2ba2babc99e09f12c559a6a39de1fe5dcb885b4ef51c3dc34466af2ac9e28f83a8cf04a9aa12a12a4d8d133cf105693e5643e4a508fa8e564d5026c8b1a20652c4a751ccd3bc51c564bb9f6165434598ac9653ecff374af0bb83ed91316b98aeb062a8689761f66987b87b886a2e699e21fe0ac95e618d33ecdd02743497e7d8b30fb1861625399a2ba1863b9ba05bda75cc64d770a75fcfb1775745ccdc8b55e4d33ad3b))
(br 191
(br 157
(k 8 11 0xef05e453344e70e72ec75847c5d9a2191594319f6b985d8b68e53ec21a334a73ac930bc9763ac3260863ab620de4797922e738b68e51730c8b06d599339c13227c67036b06479d67d9661ad6bc7d8c88c89a12da5295939c11e878e72f210d644fb3ac26e75864959169684fb68c192d88b29f6b99862b234ad08d0ade32228e7d9796ac45c7d9790fb3246954762c594c786b5a167c45c342d59f6c88685ad5a41ce73da12f210d684fb695b31651476b4b484351709f1267db2221a5e424cfb6959311f21a0a75bcfb5ccd3)
(br 178
(k 7 15 0x39cfb1d61fe3224dc9360c0434c9645473ed730c99f61a21325e4eb0df9a530ed58eb07586e9b2c5b865ccfb51c364374fb45c22eac9793fc3747c86e8d3b7e1ba7d9176a46a47d917564bc9ce5986bcc59790bcb425d45b58b3bc62cbc9d61d61a23e4933ed470a3b4a70c51d9345c3169e8c5ada2b6352a7a3a739a60d9b4ac386a4e7177324374d48d92327f82cec096f345596441373fc2b68e9ced9b422f21d6b394f63cc3)
(br 172
(k 6 12 0x39d17024c339ced79172ccb380af30cd11a6788b99d61260d317d1f22e1997341720e8b50b929463b6a2b4fb39d1d0c30428af3ed730d147ccd0e722e59c774e682cda939c1b4688e560464460d99326335733ecdd)
(k 8 14 0xad8c58e75c447c1ba19a759feb981a2d482154b664991f22b653da139c06991a739720eab4263c699ce7cae215e47c2ccad9cebba3a23e2f2738eb10d0bf1ce11d6a4733ed730e51ee2e6738b98e73ec18b364a73ac930e744c5cc3946e98e0d931cfb0c795e30e3ed730af09f2ee3e58b3426c9ee0499f6b985e430ec58ce4f9b27585791d1792644f48e83983985623c374568ce4f84f49930e6fc5c55d6442b4f18931327b9a22da1a930670d911bc6a4e1a7e23ab99f635a7445e49908d1b25e5711f25a9ce598689170fb3ac3ed7305b4ab3bd1f09d13d2dab88b69f234a0fb695e30f97142743ec8d6b499068adad09b20730ab2e42ac3f091172f19a22f21566885988f18e11e499724c83e51d16d5d42e4992d4e734d47))))
(br 201
(br 61
(k 7 10 0x27675839c932261ce44cab0ff0adab2739668b85a8d907599e2b27295a2743bc7589d83ad3b5ecb294e66831c679ca04597e29d473ad0d5e40e72ac1b2869d6a3a9e177324276b29fe1ba1ba4c97523aac86489d8e7564830dd11717e39d590dd1ce7f96627e22e4ece51d60bf354e724cfb)
(br 71
(k 8 15 0xa79d61ce14e758739f641831ce509d94e759260eb364564e744c1e25387d863d9d5e55913b29e1de538fb3243ec9334c2cace875a1a2b20e5564ad073ab24e90d1131a6d196a0e724c59839d47126699a228ea7833c39c932ac39d130e72cd1714f2ee7dbc61a63ac33c53c7f9d61593ad8124c34c778e547c0ab34cef0d33ad3b0eb1f65b407d93e15b421d641a1a0b53ad3d3642745949d8ad5b43fd1d39da7073a2618e23a274e72cc15653ca70e72d4ac88f8d9324d30ff11d1a253ce70e73ec933541f6638d30434d91a69d9d605322e3ed592da0d51345659d18711a4aa3a0ca6749d39c99)
(br 51
(k 8 13 0x2ac22e789a6276778eb0698b3594e70eb0eb16d23a2b4e75943ac1732e51d2da73ae24ec930eb0e722ebb87386ca2eb886ca765285f85593b306398759267f87785691d39c0ad2cce71dedf82ac6a9ce3bc3bc24ceb29c34c39c6c8ba0f9674d52d41ba738739a614e2fceb265870ef45c4354f0a514e34414e364364cf3ad0d0eb1775cc85b3abca8e18139c6982b4e72cc15b39cb345c039cab344470559a21744c8d61a26686c93a1ca344ad6757904c8156739a2ee9ba1ce8e885885b7e45d3d04c96615e24c2b4e739439d210ab1aa7c87f8e73459d3ed59)
(br 31
(k 7 15 0x17e738bb88fa8e69875833a6fc4db16a39a653829456a760bf3ac77bba073b429d839c2b47374c4fab25959d09d9d68684e875a1a4c8758e50ef1d64e89d889b3a226ee99a13b3ac858a39e28694ebc873817e398933fc106358af3bc4fc5dd5914a62c2b57939cab14711d2b2739a668839d650e7027cd9434eb51d4f049a160e72749e97921a69a2e2162b29d89d84356729e6c8eb24c2ac75830657ab2739061261269d90b34cfb)
(k 8 14 0x2ca7745959d0eb4342cc4e8908e52b486886b465a86fc435792ac0ea23a5a83a93e739660e751cd33441d6b2869a8ea7833c898932ac51c649a61ce59a2e15639c13e7f8c92cc698933ec3bcee8778e767486875877af253839cd30728e72b57913b2f262da32d421aa3a9e0b79a69d8699b216673a2e0ab31c3749f049966739f62e839d130e720c4985e4eb09b44ccf10d04b9ce31cfb2ac5e423e3ecdf90a364c911f51cac9a611725c364558b131c3fceb0ac9ba474e72cda707791334418e39c5962c24c638d359c8f8698564d122e739660e71a64f8598d325c1fe4d98e7d9aa2f21361ba599fe0af3740d137559364fb09d91f3c4d30d312a1566896d11f1062e41170759d0fb134b30b32551d0fb0e512a599ba73853ce704396629cff3ac99)))))
(br 71
(br 211
(k 8 14 0x1ad0f9394ac83ac731660ab3bc759a60b79753bc2b4264e519a759860c19fe728eb2cc1debb94734c77061db315b60ce518f19e3067f9d649aca0b79860ab51cd33bc2cc42cd33c4216498a59fe51ce547c3067c8b898b0c5ae2c785651511d2b2d08529f2c1a960ff59430c69aee2b214ae1859a963ad8356c1f252887849b525e47cae2126b2a9e738a384c91a12a4e813259a7a19e34c8d04c9664e8bb9b30eb60d0d0ae93a3abaa16f2345bd0d16f16f20cc5ae219960c4e8b7a7aac86890d052c9f2cc699eea3b52060c8356434d4767414a8b89905a0fb20c4c91a9e8b282cc9b51d0d034d4762c2cc831324e9f26c85e4d32b62f21e2619a30f13465286643224f992699a36857707587598131ee198628e2ba6485e4c9604c79a6b78598ae81d67dbaa5759d19d31e575a15bc67c30c3bcbb1d6ccab61d62f23486185d9aa364759921b22943acc96857760d3b)
(br 221
(k 8 12 0x3acb3b1e2de61c29ee98a7b66c7aca19268c8b8648ff0cd2b659db3595771792b659c45cc098f5bc63c39c5cb22bbab2043ceb5bd3b0ff30e2b273ab602acd93dc62cc39cea3b862b60eb1eea5b1e28ec598707c9670ff0f939df31cc3fcbb0e73ad776ccb30c5a7635a2ceae9915dc18642c73aca03dc87675794ed8f10b16f18b684c7a7602b5b916a61aca10d5e4ae8c89f60fb3dde34ed7732468c17563d9d5e55934c30e63ce718f5651304ecef1fe39cc30ff0c3a8e739661fe0a518756cc33bc57461d5b15d53ce70619de30e53c2d278a8e73c464587b8644b298677861ca529e0af2cd4739c3940af2cd4739c7785608f9ce598c31cdc306c967684bb87faca16f3ed59039cd89f657439d872cd476ac56439456cb79deb285656f1fe6c9761b239c2cc2b26199a3653b3ad83)
(br 241
(br 193
(k 8 13 0x4ec1ce8eb1e0e74749d94a09d19a7786c9d664839d1d0bb95b3bc728eb594ff09e8ba98f386cea2e1b24eda30b3b562ea5689d1653357956413e274e713b3641d6618bb63c1ce8e87d8cd1b29d94a1b209f4eceb324a38758b398f67442c5da2e35e16acf9f61ca4ec6cb46ac9060fb14f39cc30a59f6d586c8ac9ca5d867861b1e2baad94f3ac930a39ce057a8e738861ce1126897910b5743226bd473edab07f9ca2ba2d46dd5b39c8b0e52ec56cb79d6598a383ad9d56513)
(k 8 14 0x27617142c9db56b386995b33e09d9a6a3b5668c34cac9656056f073b562ec758738bb1d6c08d8b2209db5ed581d66c93e2e5b30d0a76d183429db46c88ac89d9d62b25db0261827c2ecc94ec575471476040363ed476ccd19a6bb842cb297704abaa664b396f4ec4989d83ed3b5dcc9027c9b1727d86049309f4ecf704fa76778e751cd31172de5dc1ee39dc30fb1ee39cd351cb317144d8b0d12f22ca51d4f073ae21d68985e5ab34d4b0e7042d1d53cbc9a644d8b1672ee177594a39a228e8b851c2ec618d35dd9d14b435790a39a6a7b660ef2bc28ed4851c9b3e4d968d8f))
(br 76
(k 7 11 0x1fe3dcd50594b695e9e8b296d434469ca15912631c4ecc33ec21a274b33dcd90c392a5744f426a3a0b12cc6191a0de2ee85959274e718f2ee3fc2748e9ce13a0b3434d94eceb073b1e31eac8738b3b66bb82e4950f11ce3a88b0e73e54719f17731ed58bb98f62c1a1644d7ade62cc7b862ce5e5b34ecd3)
(br 106
(k 7 12 0x31c5dce7386598276b79776445dd870b791f3bd8f30c085b5668d6f2eec887389d9262ee64b160739262ad472eec38d1b1e69873873b3a5651309d8ff2cc858738c3216f981bcc306798644c430e71cdc315937228e28ed0b221914f451c738d1675af6ac564c79652762b253ce722c11f3bc6bcff1f6618b352d83)
(k 8 17 0x1ce1671cc8eaee1a361cb7869aee36668d8f039c6cbaa378bc9e2c1a8e0f139c60c418af36421ac7a2e04e9f66c8e742d7116f08b9796cd770274cc96f6751719d5e45bc6cb46c1ab207597e11655b061ce3ac3adb32cc63c63c6ad7774cd183bc879d639d8330c316d095931e40e28e31664aee63dd318b6ccd34ec27675839ca590b1f619e759060a73ac9360c5dcad8ad8adbd63e49d9f30f11ca39c8b1650e722c564f90f133487a960fb5643bc73a76d5839d1d1791f69d9d6c18b883658331eac93b68c6ac459a918f29e5dccd0eb59db330c0c36bcd598b5dcc78ad8a795b1d4458c7b523349db66147365a334c34c73845d9d565130fc1675dc1676ad7717762cb36ccd191302ca6199a778b2866a76758498ac9472bc51d1f39417953cc719e7389e8579e72f21d69090b2346dc235a14342cc4d8c5b3e1d662cb5274d960c7b))))))
(br 211
(br 61
(k 8 12 0x4ec4ed8b17717b2e25dd5d0d91cebc8bdb8659822eb297106b4ed7b077a7668d6f09db46bb9862b21ceb8a263221fe2d41d65aa1ad181d6cc98b4343a2d187faf61c359599675791715741ca3646e87cab25dd811152eec8818e77a8ec59f6b988e85d8971ce37439cd94ec14b39d172f21c311f66439d712cc3bcc33ed590cf0fb0eeb282cc693021d65da7647c3ec274eb364c90fb0d93ac3ac7306c98e3dcb3226a384eceb07798647ce50ad05c986639ce13d2e431c9b364a50fb0bb19e7b8ac96539c53ceb24d83)
(br 51
(br 89
(k 7 10 0x2fcfb05fa767584ecbb05caca4ed5b061a76c19ce13b5e48b860ce71bd8f0b99a109f89f4f5b35949d9262ca2447286e8bc9e26982fc9f3ac3ec2ad650c58c1b424f85e5652acd909f24cf751c2f62b6c19ce06c9565f83553d15a2766e93e1ba2b4e73ec27427c6199abc8ef9af45d59)
(k 8 12 0x7b86e8529a2739562ba62cbc9762161ce5d8294e72ac39c434d923e6790615a56434453ceb33c1af5954b2b65d92613b3ec23e688b90ff1f65f9563524ec529592ec1fe564d11592765d851d792ba679260ad0a399e868cd5e4ae906b982f26c99e39d131770ccaee5bd3b0bca9e22eb893b1171ce23ab893b1bd8f0569ce31ea795b039d8b53d71276498ae86c8b98931ad8b04f9de8f824d8706a8e2d290b3ec67456c6bd8b5757951c2ee7d979564d31830364ff595872ba1de3027f8930ff09927cd90d11de09360d4f39c1deb7a767d80a53bc9b4ecee8728d10692b256b3a1a14ed5d5e40eb594932760ff264d9434c3))
(br 89
(k 7 11 0x39d3b09f1d63dc8bade28e39c9da7e3066943ad733fc1fed98c315b2e6f1810e9dae61fed985ecfb1ce34c43c5ecff5cde317ddf0e73061fe27673b6218f52cada2e0eb51c39d71575c70699e20ff27e16f30da1594a39ca179564b695d15a2b28e9ce8f82f2ac9ce63c39d3f21e1772b6d982b2bcab6b985ed5b0e75dd833fd37)
(k 8 13 0x1830ef13b30c51c9d96ad186856528ec395d03442f71c28e69a9e27e0eb26c4709b53c5962c5641756506b4ec22c68bba0cf1de4d84d8d111c2766899a0ef26c9d073ab65dc3595ace86846846b4ec605475757903c4759261476a47c9b217644c698beef84f8ff0eb1fefb8759f72b477075aca0eb26cd953d0d0bb18e24c5bc7f8ef126b98d08dd0770c1aee9b9fe13e2b56f0b9a767781f24bb06a798610b0c31dd6509709b27cd90b99de9d9a67d8684ad98e13624ccf0ae8d12ac5d839c93454bbae61a21ce2b27792215a344cd07b9560ac9ee4fa764d9a61a21872eab296f0831836853b3bc6849d9ca11d2b4e730d1f))))
(br 61
(br 221
(k 7 12 0x53ce70bc94e51c53ce73ac0e75ecab0e72ec39ceb1643ad0d063b5618e759f627653cb397921a0e72ad1f1cc28ec58394e72cebb8a397757439d79039d8b51dc302bc63b5622cfb1473dc2b6ac8d7839a3ea39cec19660e70d91ce0de648a54ed8319122ebb83acc91feb2859cb79c31d6c183bd8345c306ceaf22f22ee7db46ac9861ce56513)
(k 8 14 0x17159c674434cf1475c5730bcb5630c1cebc8bc8b39f6d58bc9d6b9aee2e62de366b38332f49f61473eda3372b9ab25942bc739ab1862ba7fc5a90d5cd77604356b38d59a35bcbb8d997734657468cac8a3ae25dcfb5cd91039d0b22eb882f264ae6bbb1610644c598678ef1ce6187d81cea79563ec8322619e39cc310c0e720d0b0e72cc0de7d8ef1ce618778e70b3186e1873b1621e59cc704c0c720c499f606f3ec4ecef1ce61886d585748f8af3947b8ef02fd5d5e42fd1f1472cce71cc33c3ec619de0599f65e54710b53ce722c3dc2ca619de15d0f75e4ab33c14f30c47cb367ce752c19268cc329e12629e619f62e628e8684ecef675793ad83))
(k 8 14 0x15939cab0e706c9a25e4ff2ec13e538a79ba7588585d9ce1ee1f67395641839cacb1e30e342c585e4e71d6c7a8e0e75dc39c37b1e1871161e2a59ce3dc1cc3658b3ad4717b0bb5dc176bb8bcaf6738eb565b30eb13b63c1e2738f709f3ad470ad9ce3ad5960cb301767f95e39d771771ce1de39c39c6f63c2bc8c868af20dd2bcd93fd650ccb0663c52a762ce3bc7391703946895aceaf218159c4ece1ade5dc1feb396f60cfb564c316f03dd8b5bd651ad1cf59cc8aee1ce78cb3839daf342a796f2ee2de6053b1671d368452dcb2ee3869d8dec78bc95b1172f2b3845d8131eb78c79915dd5934c2ac2fcb31d656513))))))))
(br 143
(br 201
(k 7 12 0x126c3849824d47276ca94e778264ad0992e42e4b539c192384729fe16a1a6394274d91723324ca8218e394cc8b9344e72cc30e7f8ca8b51a27794619212e1993729f94e1472cce761d0b0364e72cc39c930b306c96624d0b684648394b33fcfb)
(br 81
(k 6 11 0x1a627d771734fc15c4c96631e11951d8b14770c63c0d1455a905ca7e66a8e21e27e66aeeb98ac98f177275833bc33cc397514f1de699e213f34c7f863d730b9992bb95b4ecf7)
(br 191
(k 7 11 0x1ce1cead9772ac276ad9150f713b1cd772ed7309327e16aad86684fa2a7d8ada760298ea4ed3f05a9362b51539c3322bad2b1634ad58558e76cc13b3bcab1ceb9aee6983fd5b1b12eabb9860e51c27f82b24f9a6332728324db9a115c4c9b27d82ba3e96d1e4474729e20d31e44e9d50d3215990bb16d394504ae88f34cb91cd19917c3ec345cd12a33256b1aac8c68a3aba09d8fa4c8b95b4d939cb3)
(br 211
(k 8 13 0xbb455730cf30649839d150859320ab1c49096aad824cb533cd304ec574936cc1ca2654b2b6d098f0d0a826555939c3641cacc84c9b25f8264d09b24f9f65981ce8a95b2ac498ad855a2a1761768a926b982325587384c9621ce3e93e5685dcb10e772c39cab1774ec9b34c0699de36ab61de8a86994f33cc310f1873fc1a13649f04c9b2639f61591836854b0d12baad9ce598a615b24c62c85863d6f4ec3bc73a2a14f28ec599e30ead8ac866b662768c8e55dcd3030e778daad877a2a1de679863065dc684bb90b1fe7087f9e21fe31e3fd650cd51ce50c18c1b42a58c3ab6739664785757b2ee30c1ce558930364e75747d9661de61b061f618e21e618f214b2cce701feaeb325d4e713b394bb5cc7b)
(k 8 12 0x22a28e9fae633a31a2b2324637641ee53d5b6b41668a9cec18c78a38c3b1ee18b38adaea61db318f18f70c31eba9876ccb318f19e4544ed5b30c5bcb38b399e1f61ce598779868a830d8756d830c883ed776cc15b39c67b06e19660bbaca7287d9c22ee56cef30c17167d472ce5bc2e4598a7a2a4fd8f0325b134ae589db5628e59db35dcd378c8f04ed5b0aeb42172c79595dc4ec2ac9d8574ab78c2ba5595b2ced9aee479a615d42c60c2ba6caee7d8c19fe18734230eadb060ea21ead93b5dce70bba161ca2b251cd93ec31eba81d5b35dc0d91d4d4b66bd84ece18ccb56a38c38c3af6adb06738ce04fce75057b2ee14739d831ecb31150ff56c3943ece1069912454ef5dc60c7b30dbb)))))
(br 125
(br 115
(k 7 10 0x9f2ecb4825cb50728f65fb264983dc5da7e1763445fa2a374176bf8c61930f69f85acbb454935cc5641022648513e5d82d44e8a205ad992ec9913a4298e0a21329d8ae97272851cd093e1a12149d93613e5a428e4fb423e8408570e11025c58b2d407d664811ca4c85fd6d07d574b9364b3)
(br 108
(k 8 13 0x5d84e98e27e454274648c31767c94e2e429c07d5fcd327e4f83e97217318ea38538c75ac9d2cc2fc398930bf2cc1fe6187f976166638aedb83e5cd1771772e2c89835b4172b6aca0b58eeb7869a7e0d34fc9b0b793a59b3a16d1832ec930bf1762e4d30b69721a96749d2cc410d695d1f41666684d734346bb8b8b2260c306a3b561e539a5cacab68146638bb1865386483945d2444686184089a4e97e13f324306a389f8bf13e4093a59b3a15b4207d27445c4f8e109f26cb517209d6743356d04d0c94f43e56d054216684a38448f95acd313b1f227ca30acbf10b22e27cbb04fd472d64889d31c29c16a08f1f49d51c9f09f2ec1362f63e93a63828e4f49d26c2aca399a5f966c584e82ec34cb31f42cc9d02cd6d1f42fc5993acc9020bb4fc0c31f56f09d8fa5396672807d51cb327c13e3e8c317653828c4d91a274bf3e499)
(br 157
(k 7 11 0x1460e793e51ae616b19251aee13a1b424d8b5a4bf059862d9922c2eec5a7e5f8b789f92630cef0bf3dccd013a16c73126c597e30c09362cbf2cce51731265641dec997f5ac28ebb8665475fc5ad8d0b514718d5ad192b2325cd1b41024f8971ba8e87c8b505faee5fc27472802cc84787c93e3c86e9224c85385fdb324c17778ca334e34a6cd7f51c2fc5386e86ea8e1727b90e199634b48274bf3e4935ac2d24fc5b4f93bcc962cd3)
(k 8 11 0x729fe42c2cc5fc5197e1691723c862c62d7132a51a7e69a8e1ee04fcb499a3e54734cef0395b10d3146cc9f264cb497eb582744c8b599263827cd338419a31c35a499a6a381a66686b4cd77547306b59de0bf51cf72142d4264728316642d6b98668438c95cca30b51ba394c31841ee4d827ce12cc13ecc9ba3c85b4b90d106e9a67c8320c71ba3dca31843447905acc19467b85999a1923bcc703356b13ea391721669b324285a85adb916d6a4b90b91923e41907297e2ec7c87ba2a3087b8f213f28c5ccc1b4e64c4fc324ef5ad9924d65))))
(br 179
(k 8 13 0xb2817eb59666c824d830c7966c98498c35ac1666ca160234af29cd91932b23725cd6b3951333c0c359577067ae668431ecc8679ca375655ac64c5fcc30c30e533d6b44c594c9853d6527647831670b4a17ec38264bf30e6c85f84c8bb99362d6506cb26c6ae6b5a1616568470d8f0af0c6902324d964c63c5bcd9276bf861cd2b1a4f4ce93b03e5a5634575a13643723e415e6e8ad664e10cf395655ad1734c5cc72822c1e4af3343aa2559331e4ecb99e20b990a639ba09d912cc8c9ab27296616b19e578d906caee7283c85798e6e9867f83d9772d624c67867ae62d61bab293b067ad64987f873126b99762762ee2ee9d91e16545d7f05f98745c1bc5dc8f2ac126b98d933d6b34cf7)
(br 89
(br 115
(br 181
(k 8 16 0xd08c3a7e1c92b2e3b1e30e66435ae3b1e3a85f87f9df17eb68c698771dbf09fb1a18d4fd950d39772f6ef86c97ecca761ad18d19c6b44777c9b873c672fce388c9830d9172665c95b59302747d3645c8c38bf0c99327f8e631e33c728634790f1264ff235a90d30c39a68c8b91b231e5b439469a3231eac91618f23273caf27e1b2c38bf9a61696c41a6b6b4a1a6d08ea1a6394695591c75a48b6fc70c73da523a30eb6b261b91cc6348d6a431ad99831a92dac9a76f28c386eab25a461c34d8f0e3b0e63caf19933c30e5ecc98c3b8e2f84c8c3b8e3b9374fc7d02659931c1acf13fc332289a1394484394ad03ea7e07d664908e52bc9d4659d18705f9b2e1867d9930e60c4fcc3b665d8e397f34c5a415d216b4bc66985fb863a830e709654645744659d5a48b14730617e1835fc4fc812bcbb4ec2ba365153425a5a905f1c70874fcaf05a4cfb8e4697733c1cacf91e232364bf64d8b)
(br 71
(k 7 12 0x14d931832ee9d8ac9690f1159654d10332cf9a63c51d08b352b6a8218333a35ec58de42d5d0fa8de3525b4f161d470d92b22fe1b21bc2ba6cb4e3a90f116d08a3863d7f60d691991993561d48788b5048b98764d4b1691ca3325a4d10d0aea8b8c18bbb3aae83c54761d5b)
(br 61
(k 6 10 0x1592d227a6c83c4275d527e4a81324298e365992e21a1274b69caa08bd8c1977664b48a39b213b126d99a11832fea3b161731e4cc84fcc75a4394b9147365af57456d17)
(br 51
(k 8 11 0x34c264d916524db304b08b21ec186c90209d504b2926d082e54b27ec783958332a2e65ecbba82ac85f8ada7e21e52c9f8d78bf1bda131e32a3065dd4156413af983ab8618371c3b93e2bc16a7084c95e5fa8edd8698d911d24c34c274d911d24da11c727e1ab5053763c11d3446754171c374578cf6bc394c3885b7e5fa8e17b63456cceb2a17b6346859d5055964c34a3c89e9e228ecc83e83c9993529e97231a28eae88b93b4f4d91871ad3c49fad209db1aa0ab22da21e306172a3b6215edf9a228ec391779460c63d4127e13f2ed3b0b695d3654762d7f)
(k 7 14 0xff0bbb665cc5cc5f17378ddf14b2e617560d5b71c574306ac9169b863d6d23a28ec586442bd650d927c991872544fcb56742b42bcd48c1995564b49a216d5ccc18c1b3a28ec5a8245c19d63d4b2b6ef88e0789a25054719921ead8564f2ab6ef8be1593445dccea829bb261721ca17213b26c8e93257b7e23a2d2b6a8228ec38ada2e3064fc9d8574d951d8b5fc53)))))
(k 8 14 0x264950af3645ad7315909d09d264d93941325784e85ac9d394d93843642ad6b1772e615e29d870538bf10ab28d916504e9f213a334a7384af5ac13a264d90d93955d42c2bc4a88513a0b593a5785bc6f12e2ca2d4af0a3b5a4f8fa6c816b18d3d09f274d90bf13e9d8b799306328c19329d6f0c994ec7ad6579c212a36428e4aa7678a2e22e27672a1e69828c31e51ad65787083e92a2e4d904a85796a6c80f24a9b21b2579ca8982e4d919315d28c1ca9b9650539a64dcb99c2b595e85849864d7718331ea595e8799e13f31c27e639264ec12a1a42fc90895265591925a4af043c3256503c92a26573214c73742d427e2fd3b0792bccd38424c9d89d89db524c8ca96b27a19160c4ed9363559394ff))
(br 197
(br 44
(k 7 10 0x1150d94fc4fce51173c403247d29d17364f934c5acb989313b0b5a76e79461262d60bf5ac9313f1691f45a4b128d3b2ec5acb282e47d36445c4fcbb9695ad3b34cf70a398328c698a38b5956b98c99651655ac9315d0a75dc9f85384796a7c828e3c9a627e3e4932ad3b3bc2ec7b82ed730b593616b2e45f34d3f04f4b10a3b26558bb26c44cbf454e7)
(br 71
(k 7 12 0xf72ac85ad651c0b594e859a614677b1e0b598328c699de0a79565acd33dc1ee8a842cd33e4af0f71de1de8a8b58ef1ee67926b28172678c742c2d6699ee6c86bc25cbf0bf68ca31de0bbaba2ee5a56b3dc28eb588b16f12e539de69a761260d92d44b8568408952e4cf34c4545accf44ce7)
(br 62
(k 7 12 0x27e394226538dd04aa2e12a899e21124fc0b6ad65396a2da5c9f2729a61b21b27883e4af1b27299e05596b136c785ad73694a313b2e62d6498b284fa76519762d63322d649aca1726c829c9f4ecd33dc374b986790b24c2544b824ccf12e569a617617618d73029e2359314cab1764981262556b12e16b6853f2e4d317c2d624d8308a82f71c64daf5cc2045a53f19308b5accf19325cd326c2e23451505f33c31cdd44ce7)
(k 8 12 0x5d85954f34c44c2166c9460d945c60ce70af10b3656f0d912aa7902d08bb889b4e5fc28269ccf2164eca363c1ce89839d7f077b325cc42caf0cf39d9334c3dc859730689f22c48c95e4eca351c0c6b9821e578c742c77833c2f3dca30c990f2ac638cf44c31c4887798f6643dc5f90f5cc3c429cef0b91ca3c4cf1ba0dd21414e85917204374953e4af02d4b909b12ae199e7382ba3a9a907291a4f59333c22e5f8e53e4d934d6b0ef0ef51c5fcd499339c4ec23a675991a25756b5a405fad6859a6276779f22d62d6778c98d339c3951333c93))))
(br 206
(br 71
(k 8 12 0x21e698db99915a7085acd33dc156698c33bc2ea6985d4d33dc7090a3060ef51c7fb0e1371a6c787b8ef61d6b24c0a32ecf7078986778574c68c9b1eb7829cb59ee2d6f1877b26bb9a69d834cb492e1a639428cef4fc3bc7ba2a1c20b534c16a69ab216f5ad8d061ad613718d8328e519de1467b9f2578b59870e560c2659308d13a3a87b99a1a61467b9f20e53fc858699ee4d8b59470b51a1394cf22e1867f8f729cd90c99262d22d68a86399e8982b4cf34ce7)
(br 62
(k 7 12 0x16b1e4c303c94663845ca71ba10f2bc0b544ca7364cf3e431c53869a420a731c2d21e46c95e6792a344f10d915b0d92ee4fcbb3fc64c0b52bcf927eb589b04b912569a60f92bc326539b2679ca1750791a226caf15a5189d89304fc3994eb5ae60b5ae62f93b28cbb16f0ad09d97633b4e28c63c61d6f19eb59a67b81ec6795e13714c33d6b2ec5646c96a1766e8ac8b5060c4771c19daf2acd108c8a2454345692b4e7)
(br 181
(k 7 12 0x3441321c834d8f12cdd2bc344b50f71ce5d8b99872fc6641f2579de1e23bcb78b4b0e0c395eb7c3a6984dc5f9465cc699ee31843cc18b4ae6518374af30cff0f930e0ef3e4d302bcef27439cad6651905fb261de1e25f834c771b2bb9120af4646c99e04e95e6984699e26c3dcbf3e4e5)
(k 8 12 0xe75cc30d830ef1fed594b0bb16f34c3fcc30ff1edbb0bb0bb5cc4982accf44c132568bb0ad17e5a9a61b20cf2b49330c4dc7781f2779365a84b8d10ff26cbb0bbab2464ad14c0b533d130ff30c7b69c52c5d58318318352caf0c1ade1172fd5b2966c8878f71feb987f8c34ec4dc504d92ca3065dd5918310b0bc3bd1951c1bab99830224cf60dad1767fbee0ff60c3fc6990a0ff3742b2b79473e4af0ff0ff29cd9276dd8908f90bab06428c192621e3dc5dcff5cc2ec3fc9b3641732fcf74eda728c0af28c8591333c15e29c2992607ca8e5794677814c932160a395e4d89b956899ce0cf63cad96f0ef2e624c44caf0ad39d4734d93))))
(k 8 12 0x15e728519ee0ae9ca4b8c988133ce70e717630c519a20933dc0ce699ce5689d8e710f23a51c378ff2bcdd0bb0564e72ac1ce3d9732ec7305d8f6498374cf0cf3dca3045caf3944ecf706739c3dc19ce72b46e9a62f87284ecd33dc34ce70d313d394276699ee1a67395a1a630c3fca33747713b0dd3fc14667a160f60af33ca33dc5fc498bfae634c16a1a657a3a29ed6b26739360f928c618d30ef1ee1f4172e687d15a6683943fccd734394951191ee174ad63434c618698f7214306ca87cb0e49861d3f0e53e4af4f56502ba679a67b83949b3fc19e2758d42cd900ab126c19465d9ee3bc15e6ad8330c5dc3bc16f18cef1ee5ab2a574d34ec24c2e2574b503e8992e49714f33cd339c8f))))))))))
(br 181
(br 101
(br 179
(br 123
(k 8 14 0x47867886ed8594d91ba1babe863da1505c30ff14170d870364f18505e37fd771815fc70d8f23c386c795e05995b2dd7f31ec38ad855aee1815fcb72fd330bba822fc67c2fa39be618d1cdc366c2fcc78ff61d5319704596624d9f0498860fee18bb116c78302429fe242c783654104cda505796633d9963d596f4dd0af08b33d150c78ff2663f85f8ff07f33c43067b1e10a7f8282559b2218bb18d775cc1665585f4a096611219c815dc2fa5048682baa0966224815dc3d65996ebf8a08b71824546945baeec786ea9e2fcd3)
(br 127
(k 8 14 0x3325d443d970ba9e23326c99e1973f64298d1c33740f110dbd0f52ed770504851da6e87692129c6345d4851da678578375ef2ad9764c2826f4dd0304a0aca6e9fb29c5d8e60dd64c5d8365992ea67906b985f97302a4f118d30e708638c1374850e105499e78b7a0a7664f19c73b45d1770e1b36ad8ee19366cb986eb0ecaaa605d5cc4ec639c20deae663832eb9ab2609ba187264304ab1aa1732bcba99e789660bdaee56c22ccf6f42da6786e58756d2106c868982ac9ba07f3040892ac7f5ec2ea6088317e61c8b3b4c3)
(k 8 14 0x29c2cca78604dd394af05d9332b26e8c12fc4cc5391716e1d764c1ca2db360e564d7333d130b98b705b9a60a564d9b23d8f1950dd45c5e4c0aee1a631c34ce11e2e797e1baa78cd8bf0729772ec15d935cccf42c33c6341b8b98c348469ab20c3484699320c7294b906359d19363ca0867ae6ac867af316885852ab63741b94ccab05e5b92e699986bb8e605799eb88698698da972dc84546e9a62e59960421a714664c095ada83755d70418d1e5f93021a50af26633aee56c6f469b26ccb3aac86e4c08da2ca0d15dcab4542e44299ebc9c20a711e8586095622624ccf3d40c14cc56c8a8c164cab0bb982618578c69262f221a428b95cc31a6848b30ccf3c50f)))
(br 188
(br 173
(br 204
(k 7 12 0x594739de1733bdcf0f719e3362e6738baaca7f85cc5cdf539ca98d0975594ef69c68c1323056533ad99a533621633c68cd98d1bee2fd0f1b33bdf31c510099538ab99812b4ceb92bb839aec9753023b29db2acf8675c319d4cd7f)
(br 209
(k 7 11 0xff087b7221eb999e0cf1fecd8d30e143c8f07bade3fc3950f0ff21f078ee2421da6a4a10c14ec18276b72132276e2876982f28baada13210f39441072b72b68729c52da5095a0cf3c443ce5674bf0e51162ea768c33663242fab6830c8e849882568beada2385696d121674a12fc878498c934cef)
(k 8 13 0x3bd930634f773cc9a9e033dcf3dc7fb7233a6e5935bcbb839d9b2e6d3864ce50c98b334c67cf77cc594635b973c0a97f4650e72fe33c5dc738f143d0d18d0be8caf28d2a1a4c8b483b90634e266cf84759f64c47064ce51a4394a928433cb32b5d90d29a73bc156778c9a0539c39cb334c604c6885b2672866da5302336c69eee28bf8cf8b9b4acd8739b917d5cd930605cf1736959b054cef1173b5cf64dc50beb260caf28be95a37a6950d764c10cfa1e5a40e739ec9b4e3720e777c87b2acfae6bab8208f29e6786097e0c995a5d4e51933045cc394a13520be2ea6e4ce91e0e524c21c832fd9367c38661afe7380c16e5774cc3727394f64c0776e4e72eeb9a1e0c72fc7390f0baaca518372cf9ce998518729752fc4cc459ce618386d3b260e55dd8d5ccef0e72e615a1e2368bfa1a3365ccd12142cca99734844cceb8cfb862a65f8bf9ce2a6cd833d9f5ccb93ddb7)))
(br 180
(k 8 13 0x6742b45985697d30433ab79a37ccd30654ad475cf37a0cd3bc1ce569e215a70bfa1825d431eb2b7a3ca1c2294384b32b51d0710594a365cc995a15a2a4c15f5c10ef1ce23a1de66ae60c93bc738678cf8c72cce16743bc335cf05888798ed986ccad182beb2e0e79a6d98d89b764c33c3850f19336e6ccef7cc33c3850f0ce8fa30cef75d7711d0deaee1de42b3ac7aca0e10d9376de9fe1652facb9773bc3bc3bd1d37a0e129c64cef6758f54d990d8975594304cd0d30d19ee34c711a13040a53bca31415cc7899a2821e2a98708f99755cc51aca56b3a68817e33d533c4342689ce37a2cacc8d33850d)
(br 138
(k 6 11 0xc33bc7382b51d31ab881ee429bd11e7396f0609ce3dccf0c69995cc64cbb96f5f4ef54c33654de9056b1a9087b88515a2fa60ae21a2c083dd9b63d4f06182b499344e7199384186609990e12a45ccd13bd65)
(br 187
(k 7 12 0x334e50e299d63463d990679cec9a820d36641ee51877a012eca10ef1fe17634d8d335730635b92e6e087787159733ab79ca1feccafa19a304334810c09935cd0d039e64db9634de95a1815cd9d0ce8d2609ca1ee2e659828cad33c1ce5988799e0e764c668768cd7f4c110c33c2b4768668d26095668ab21a639c7f98f1b305d821e51902f9b32b9872b2667886865d73704c0830db31a534c43cebae6cc8da9bd0ff16a43db717363d9330565)
(br 201
(k 8 13 0xe50bf39c18e739de065d99724ba9fe3bd530bf1cea7831e69a1632e63c7f9ce17363d6516f0e73fd532cc384152738af073a1a53ca9aea788d90ad2ca68c302568cdb3a53c21d536341fc459a31da4d9ca6783942fced42c6e4694ba9da674e70e18d0a2ed38deb2e1de65d7b10b0879262cc4505fa168b87f9cf51c242beb2edb8d099d1b53621a653b361de1da589cf5cd8f5940d344c87b3631eb28c09b92f663ce753c3bc335b90ff14739d9b063aca29e80db916f6757d54cc1)
(k 7 11 0x33acb8ba9a963c5d45d5a95cc2e6cb96f5f4434ca98d31e282ce87059731e1c165da50e70bb42ca0b3eb9ab20c6ae2dc98f53c0a12b442b323e65f5b109b372ce863dcf2826e476aeab28c798134a3343459d18f07ab4a76834dc30d344d6d0b8b72bea9e0ed1de32e164589ce618cc98f0f7076b8273bce69aca05db4e73844ce71a6bf98f1a50e5505592cc38659843ca09c326c5898617d1da72a261b330c3951353c08566d0d0c13b55933da1))))))
(br 134
(br 180
(k 7 12 0x5dc639c239c63cf10639c21ee788e765c1a670b461ce1ce0bab52cb9ee67842c3dd7773ccf97e028ccd326cb9ba39c709fe0c905e575970e15950f5cc1e2cf86099d64cc087f8788e743d8702dc439fee08e710f19e78aeaad830ece9b10c930413a6c4b73dcdd0ff13343ce110f3c42ec6986e96e10a375a939d7f)
(k 8 14 0x2ca1ee2feec9b21935d5b90d0abad48ce8b9aea060adac986c8cf21eadacacc806c8c9764dd2eebfaca060adad09775740388c123dbb2428781c23ba1e5c839d0f19e21ebf8728ce9c254b322ea5b4ce85b5c52eadc842ced0cf3c5d932417333d0b0b796e7b8419fe6cab6c0864d535c45dc1ca67865c33ad0ade6eafe05b9ee39c8f0e71ee678619fe1a687ab6cd823accb2e08eb3a5d5970bab2e67b7a16533c3fc42ccf65d930dab8a604326e99b50265993756504cb3219ec9b2eceaee19a2dc738cf8e7216678ca9810cbb82ba85d45d49970430d9d664ff1993820dd3259d43d5b5cd59))
(br 89
(br 206
(k 8 15 0x364d68739520f75dcd107bb5a1ce5483dc73aee31cd15941ee4ec5baee1a663abab4864cd12ba0e75dc6055d073aee68ad2ac84847f8cf5f464c3da8208c9ce7f8d08d4a82c7aca17719ecf8e19feaeada0baad2738cf0cfb8616967ce7078ad2c39fe38634c3fcd09810471bab4b0eb7ab604ccab16e1332ad973dc57b1e0f11db63d97072976858c7864dbd10aef9ce67867d5b28e1ba7b8679470cf28e23bbe15d5043266e872cdcb52de8334dd1ce3c4855a43dc099214dd1c217673b325746f48e9a2ac839d93485970cd090ab2788e104e98218e305bd054a82564565c53024293b374a73fd7302dd8744c2e6a38a503345b5cc11d3648f34cb70cd1ca08729c3e9ba31a3b64cc2baf18aeb6669aee479567b81ee6eb861bac385a4789aa3842bc6f4c718237a165564853dcdd5ccff02ddc30c116e3985a8c11dcf70bb21c1ee44c2dbb670c1e2b495934c8f39d7f)
(br 242
(k 7 11 0xdc98f0c79a61fe73aca372575710e70c79ced2ab22b239470cd90cd1ca4781ee6eb867f8b2815eb4b667fb0e2ca16e3951305946c9562dc8f3dcd304e8555a4e1816c78cd365c6cce19ee1a6a391e73afe182199374f71b90609fe33d1939c5c49d98157463cc08c7a8218167d7d54d6d02764c8c9982c09ce09995623cf71591a670ce75fc11e7bade1ce678708608e1106e18604d09bac386e8c70beb42604b4959304e73fd5b)
(br 233
(k 7 11 0xe72e20f75bc6a58f5a43dc57854d9731e19722cef8e399763ce72166785643c4cf6f42b2508ac99a6f5770ccb2e1c231c60acac99feb98858e708f54c1826e8e72a61413755d3fc3dc32e7b90b5cc1cab29ce67ada17369cbb83c581242c3861cff5bc1feb98e733d5b)
(k 8 15 0xdc98f17d595690e75640dd2ac5b9ee2bc2ec73863dc70f11161bad497d65cf733c176c786f459485374f707889098e3dc67c7b8b6ed86a8e10b48fa264dd28c5a4bb0d519a304738e164d970708609ba5199351cff5cc63c5cca39fe03dd9f5058d33c63d650b999e3327fabab6807d334ab3027b8c998127673815a4ec5a48533413ab998e30e132b99826e8e1064c85276c082159730eb48c98f70c995a60ab2739fe1a6302e187f8b498145d875bc0b4b2e7bae619367ce733d5b0b722e30e1a6a38a516504e8b6b98479a65b8364dd1331ca0cd2fabb9a6479567b81826eb862de56c1bab4b66c38788e10db8af23ab485198f564dd5ccff0f197609d5a5b3060ab6e187b87b9130f72262dbb604c8ab10db30f728ef19a670c8f39d7f))))
(br 80
(br 206
(k 8 14 0x1772fa5cd530aeae6b29a10cf1ba1ba4646937205ccdd22cf71de6485f553077a2a56d65665210e50992facc8908e1121325530e51733843bcc906e992ca9a15758116d0d90dd2a433c63cdd665650ef1ba33d5d5043342ea1ba7b8f2e487b9b21ba5fc2e62e6459ee2e677ab69085fd770cf17f374f70ef3025fcc157476ce585783048315e7786e8c131d7710f1dec9831cdd0669baf8aca0c75dc18e879ba998c6afe2ee1321ba6388b17526677ae66955b6642664f5b90216c9b1e9e97f66c2ee3758f1bd42c63c8586260421e3bd5b4857339559)
(br 233
(k 8 13 0x3959b2e2063dbd3425dd5966da30c3b0204cd77665b9067a2acd8c78dd2eea0aa61823627b5811a950418272a32b2ada0dd39a1bad4b1e34a1ba121375a95d438aee9bd0dd6a45ddcd665971814f41873fc779461cd2e25b59965c3743bd152eec6aa62422423946f4375a9665590cf5056503760133c85833d150c95dcef0cf43d5d5cc2ea5f8649a53bc5b5a118d0c6b4e61d99484654382c9aea1fec686a472b1ab78216e0b32bbab236e73c43ccd9735dc2427f8c9828da9326559953bc4850f61c3bc548d1a423956f6055b)
(k 8 13 0xbf9a10cc9dea09591530694ef21e4f5972a6302a7b265280e72b59727aac85cd810c0ae6acaee0d92bab8959684c11a317d1da2b54f0729521862caa99721ca6cada31e2cac697105d443dcf26cd1b2eac8504ac88315910ddb0f7152159304ef28c564bb5dc3b49eb26b999e05d4d4b1eb28b2afe1b2b6a821ca64c4ccb2b322ca384a90729326cb02193694d1821653b1e31eee93d0ccb1eb28266deb2a0c1242d4aea18f72c1fe6690f5dc43d93665975cc44c665410735cb37acc9655cd7f564dd0ef3ca734346be87bb1a569a106a8768dd5d5b91620522ea354b1132cca420ef394394678c12a42b41b5c53b210815a728dd2a4691620a9214569c2064ce71ba6098e0b7b3661cff21e1da7391610b64cb99ca4cb0219f654402ccaee2e6bf8d29d90728c98d26eb8ac0839c64da70669023946549d7f465d215cd755655b)))
(br 206
(br 71
(k 8 14 0x3421936652128217d5dc90981193505531152eeae8365ad15230e688648c78c3a0d704a9068577234d1594ae867cd099b30eaeb022ee2eeae8c987bb3611ab49a219363ce55653d03055d2b2bb878834cef13307b956699360b71a243c779a6bb80c924cf72fc8785b9a6d19120d35dc3bcc30d339c64982266564a55a41de698e71215945a55d4557f03c5a318eb7843d9f5d41e2648788c114a5fb0e1a61a626642bca1a663afe09b3726481867783e9e2648d96841326a8e51decca421b766c664669a516f66d8d0ccb4a66d772feac861cff073b4a2ed0f0e50c91fe6087094a2de6797e2d2564649de1a64cd7f6055b)
(br 172
(k 7 14 0x678539bac7831e3ddb766433c85b26bbaca0689ce3950f1de998c7822c879362146e99e1fe3b6374cf72c0debb61badbb1ecc95d06eb1e68ad21de39467c3b6de8d36950f0dd335770e083bdef665b903946ebdeccb8a1fe23a5dcef72d9365c0e55dc890e529418f5ccf71ca67a7a1fe1ca879c70cc86e8bb43d751990ff3357765c6944744690f1b918ecb9a72eeb99dead84499b1ba37a344374b4b32c78778dd3257f)
(k 8 14 0x6c8648d92a415ec39a21b21b2548449a2b283dd7b30eae835ab2b1e23a136374af61c574334a98041b2cc87a93d1763bca96e41e21ba9d9a33fc3dc3c5bd3466786689d31e694ef2041527a8f1067b3e63cf70579a61ec528cf3bcc95cc3fc3d473a1e0c3aa67f96f71c5d45ccde832573214ff2de19287b2e0a561d048c388e33e372325970c91366e5875ccef56c5745484295d0a52a42bcd17a42bc3467b8d3332d298f204152344f531ed081e2698d6ae6448a51ba64afe342136684265992242a4dc9a13328a86490b1ce43cdd4841ee6c87783c4ff18f3bc3bd7722452857863d973fcdd07b9b267ae63322ca6e83d4d2a8e0d32bd655a57f50437434a68ad219e6c85fcdd19e5a46cb422de22a2de15e439a5375a910f6649907899e2943dcdd32581)))
(k 8 13 0x1652daa086657f56464c2fda31930f55f4c7a9e16e165335b10ef0ef0ef4130a8fa26634c8c9ea6aafe1aa19335597181326a783884ccf53557f1ed69153051ccb9cea7b261c227a429755a4a50c7ad20b4c02c7ab22b2d18565770e70ef194da8266348b1574f55a57f1715b45d463d7117d464484c0b261e213a73ad2a79823260c15a463d5968c1ee3942a46d5f476a9e18f24254820d531865c8609b2b699e2fa04c9826842a5a95f52113d0669821943547d27abead22eaac86c8beb520d55f5990e746461cbfad25653b03bcc318d09961d9948465cba8f2afe376c3ad22feacaca1931867287398710f3946d09e9ca3dca50369323261fe4ca7aec8e696d0c3b2633c2a46d21435236869b9e14a1c23946d64c997141da1da52b9a5b5750bf1062de1483b5171fe3b8d28712ac3b44e8ca1a52162744d0ed099274657940e72646d1dab68216d4932564565d94f4c16055b)))))))
(br 106
(br 184
(br 199
(k 7 10 0xcf32e39ab9839c7fae659ba6064d736553d23a34af697570437a4fc7cada6a467c3e58d32e27e6a47c942e08518cb9a6c5a9e1a130442c8b9e23845b45b58d3e47f8b98b9976396699ee0f515ac681e2de8b164c1ee578f16353d0d48698f713cd90f76656d33d67)
(br 185
(k 7 12 0x19e1a932677ccf27e738c99fe09f9deae8c98c9b4eac94218d3266793f1f2069b2e678cb9593fc5642fe3d5a9326b49ce59b8209ead233e3bc2dce74fd5d07cb3e51c1ee7cdcf0f967c3d4699decbaa6c58d689e91527eae865d1d564fb03e4f563433c7cb2e0f565da90cf1f616e0f5634cf3dc364ff4f567)
(br 122
(k 8 13 0xd08af5b40af0af31ccf3647cb822da598324764d917d5a55d0ef54d8b18d0d33e430e18ecd97d685a959c64c29ebab2e0d33d6b4afe352336b6815e31ccf3647cb8250834ca09c15b41c15a4e75fcb30174b91b21b22cc60b423369f86a43688e5f56957451ccbaa61f21f23bdc153d8b0608c69a67c8beb320beb7a678684cf3dda959de305a4c99de19e1de7cb1ac586356d18d0f9285c107cb1a27e0a734cf97358b53c4fc7c8365e9684172608c69b2e086f58317d685a90f10ff3653d59db9)
(k 7 12 0x53ca714f2bc2cce11e213d31a698f144c31659cbf09f9c2638e685996769426d9b33d0b1fe13733c4ddc11c12ac2044ab1619e34d673dc4fc22e2eca70d331c59cb6856d08176648b329c334b398e1690acbf62cfb1cd31a1ee704684fb2a627e3167caceb680ff6b5930b3635674f5b913f2a60c173da902847d5b4684fb0c6b7ec594f16d54cd9079456a8ee08599f662d6917f56415a5b5530d90ad2e54f6e4e7))))
(br 172
(br 206
(br 185
(br 160
(k 6 8 0x77b1e3260d33758f72464cbf86f5771bac7aca2ba1773bc7fbfa19f33de71bd2ea1ba5dd9963d9715d0e5b326e8cc9753e583)
(br 144
(k 5 9 0x334c99823e41ce6eb060dcb7a7f99319330426cbb9f21ee6eb2e21e0ba9ca599fe1863e430ca13bd5b)
(k 8 13 0xc98c19693266cdbd1c30e4b1e7b8cb8b29972bc1dec7a66de8db93367cc99f20c73bc32ec995e31e1f6cf9ee166474244dd5d4d11770dd3dc374266cbaeedeaba0dd72c5dc3bd9307b99a32e56ad232e0fa2049108d214dd6e43741ba999c2e48ad9970bbb6e7cb9a0c72cc2bc7b8569a6c78c90e119231c324f721465cdb8c195e1cb65d33274474475cd057a16469b2deb321935dcd38599df0bb9fe538ef63c31c4dc63c699226e81ee51b1e64d777240f96f479d9f63c394f98579d36f5934f46941fe3bcc7b32db80dd6f58f5a4d283758f664af0ccaee4c81826eb1ebaaca1de6541decfb265fd5b05797533c21e64d7713d13a1ca5698e15a1ee4e84e9826e843cc9aee0b2364c7075bd06e9a23e467cf71691b21ba60b7a1baba81ee3e857ace678ed9a50b363cff664850779122ee7c8dd0af59c3bcfb0e72ccd31b90c13753b65dc1)))
(br 191
(k 7 11 0x4fd8d33e66427e6858d18367ccc87c99963c15ede96f0f76353773439c518c3073a7e36e2bcf950439d1970c44c3ec69b461ce30c39cd370c1a23e47132444cd19c363d690374af6f4346698689c16f4705c35a444c618d35bd9b)
(br 179
(k 7 10 0x36670c3c4375bd0dd3dda9372d28678d298ec983edd70fb21ee1b321861a664d650c9b4234a63c3ed937043ecd2b326c87b95ebb837a6191970c3dc4ec6f52134272872b320dd43d976e46dc57864ccba42dc86f5930e19a703b42cd89993f6958d)
(k 8 15 0xc990f2263bc7b84fc579330f72662bd413e434663dbd18f4fd2106a4dc9f16f4d0b1e27e6943e472b7ad1ade1d327e3958f64d830af3661ce9987289998f6f56f18f6940738af395b92cc1f66c8af28d935dc33c2cd210d93e43ec3bc7d94612139cb34fc0cf68ca30a3266ae82bca33e4f71d91a970c3342ccad6e42cd2115d684e56343343fc304ef1ee39d21056b723926e41d0e7464e09caba89b8e59a30d3932cc8779650ff365216946646090f15a3826e8344c139d750569ca66468c1ce9fb8a1a14fc8d21e9b890890a7ed283648f2426859b6343326985f8cf0bf3dc7f9b2382664e75dd5b0779830ef63d6f015e59aee72b262ba1ee7c8e56341de6987c8574e0b7e15e7cb2e1a6c9aeeb487f8f71c10f92dec78698ff1f6c9aee0493261ca2a8579c2e4839d3f6858d66d3d))))
(br 179
(k 7 10 0x1fe3ec173764dcb2a2f663da14f463c0de98644d7b595a1056b7a715990bf97337413a6e8ad6f49eb2ae089e85747d12a4f48507d9b2638d28d292a31e1f6e7a7ac687f8345bd60cbf8f0a296343fd3b0699eec7865cc1b3259573375a9)
(br 125
(k 6 7 0x9d85d8c99de326b78c69a14f5971cd1fe39c684c6aca1323324ddcd4ed7f1990cc966d48cc8ccaeaf885fd650475a53bc326599a53fd9770573)
(k 8 12 0x4ed8d3361e50f7242574dd6a46853d65c1deb293b1ce68c2eadb8c6b4e5bda956c0dd485951a95d4374375413e21ba32ede95d6a5995cc56c066acad09995dcbab2e0c323ae68cc95d23a3e8ad5fc1775cd9735217f595a107c87b9bab9831cdd5fc5cdc50dd765950bbaba32e3dc64cb293331cdd173342bf86e95d715990dd2b60e711233cad0c11ee6eae6ba942e085b8cf015d2bcd931e67a6e0cf5955b18f0cc9f26785f8116579c2394cf7057342c0e5595371a72ee5fc9d97e32a1caba999169099326cc8cb965304664e10ad27a72b82b99fe37e6a4664664ef99e3fc6a58f5cc5d46a58f0ff31eb9868a7acb8c19a90ef99e1832ecff31ecb8c788d199504b4afef283746097756c34eca8678c997ee78cb8c997e2ea67b3e0c12bd8f5cc654cc9a15fdc139cb3))))
(br 180
(br 206
(br 173
(k 8 12 0x5f41eedbafe0ef6dd870bfbd24cd5d0375872fef4856992688998dcaeacc8c387ba667c8b78b79ee6641b29991d03ddad34c9f9e2bf81667aa660c96b51d076ce3bd21927bb5a0c926cd13c58710f1ce3323e4689eabac2218e26661d5d17f3443c45117d1a55fcc39020f73345d599102dc86e8b323a7087b9332ea7cb820c961c3e575175214498678ef0b7b8e5fcb70ff2ec1dec38d618e33c7f9667a8c397f0609663c9ce1332fc7edad3ca1e23257f365a1)
(br 191
(k 7 11 0x1a307f9666946b46b5993251d07b9b20f76b4f54cc1ee558d30f70f9794a30a323c79c6b0899ce5995e37e4fc6187bae668421e6e8cd0f97943dd3d07c9a644c5762c4fc3c6d29ad7045cc2cdad25412a8789e9de3dcf90739821665683e8b33ca6e9a257aca27a65c70d65073b8a38672cd993d5958b0d91f335a7aa66166364f983bc6fc9b7ec34d770b33743253d5940ff3756f27a1bf19251b92e28166709ea325ad2bd5d)
(br 185
(k 7 15 0xd13c48e8fa2cc4cc6b4192d8b2acbaba0ef5dc3bdd70c74f4d687390b1661cebb8eb9de1ce7050f0ef27ac7b161970f729d8f0c93bc1f96dcc9aee37232485b0e0ef2047cb2ef9864ccf0f73e53d1ed3ba30ee0b5a0d342c878ff30e27a6b43dcd694ec78d61fe5995e1ee3442047c99a1a23e4dd5d5650559a51923ecef064cc72ccff1874fd47)
(br 197
(k 8 12 0xdb98f11318f7a4d10cb94676c64db70d28d2ba670cd30dd19e89b1e7c85dcd306e9a64891303e9a63042ee6696a7c839cb322668b820e75dc32e699ff3bc34c89a1e0779a934cf51926edbf0e19a644d8f66421e3bcbb8738ef63d330e731e3363327399e3bd97073a1e3bc3bd970f299e1eedbb1eb2aa60ef0c90c97cd0f19b5bde103359b385c103eccd21ecb83bcd29a644c43df3376b2a822661ce1927b8e14f41ba6987b95e3656f71465c7790f27e057bc2de89d9a975ce4adeca89f8e1ade2ded48bb99a15e39d0f07bb7e9e865d0f0e76c4e1b760e75dc1b2b78cdaeee086f4c710f1ce2bcdd65dc96855d)
(k 7 12 0xc3863b8a5f434c739c10d96b51d0c71a60c934c570d10b31e4e768434c1a67cc120f934c470518d217e34cf91ac4fc8f0d318727e738ff2ccaf04289107cb6218f5ecd13042544287b9222bb4227e2cc2b5c107d0c77a49505dcd92540b42163bcd31ee3e922166134c13e4166134c118e6895eb28685bf07795e1ded0af60f53f65dc2bb421365dcaf61d5d)))))
(br 125
(k 7 9 0xc734262cdc8352bf9666e4e70698608d34757f0b79ba4f58b4ec5f46843054f65c66c65db7342bf82541ce379bad48598bf94f1f269b824f58b59423a664594ad13f1fe6eb822ba47423a5f88e9de4a8b28e71fe6eb524f573)
(br 197
(k 8 12 0x3ba6e8cca3a1653e57d0d1332ec88e85781e46d39c9dafa13b0598da73afa3e819ad29650476855d03bdd70ef7cc4710f19e0af1f4ef3e57d3d43d4b291d05999b34ab2866cd2aca36afa5681ced087a93b5f55d19919911c304a70c12fc65ccc9a5764baaca6eb820b29de2e67baba23a1ee39c7cafaf28be8369a534234a7b57d574f50574bb39c2ecf702ed9729e6787b95e4d8858579ee538c795d0eeb1e5fd651ac2a6de88990b1ceb29666eb520f568470463da918f0d310b384738f77b5a15953d)
(k 8 12 0x5bd3b5f436e24c738dba76bebca0c390eb293b2b464cc783e4f55f54f16511d63c063afaddaca63c63c10e66acaf28fa0af594ad1330b29de69815eb29e334c3dcc7a6644c470ef2fa8c9eabf861d7d18f68c6a45957d65d3d05bd5b6a431e19e63c6fdd96b5970aeb2ed4a7a0811f2345651a127615e1a6d0aca22e1ea7f8e76a57f0c39ce65c204d08f94f4422cc8f96a55b79439c2ca698be9ce2383056537439c39d7d0ff16516570ce761d5b0b706f17e8b8595873fc06e962d497d44c2facb8b2b42d985f5472b6e19cebf8cb8de8cd7243722c4c1374708304893c43329d87a8dd6a4c99ce17e16229ccf42d73704b3))))
(br 160
(br 186
(k 7 9 0x19a34433c7d8b69ce728728b68738b3395b92e46741723627ab9a0f55ccb3b3a6682fc911f62ce7b9ba2e62bc21e698ef3d56d3e40ff1de76c4fdb367565043cc7b3ab2b160f50cbae6594dd23ae083dd650f765d9d59d99)
(br 178
(br 204
(k 7 11 0x7a99a375777742b5bd70464da90f71c33824fcf195e2eedbb3a0af1f61ba6f5f30dd0ad6f5677046f43758d6a418f72c63dc30f516637ac7bc65783bcf51661ea63dd70f759db7675730668dd70463c375bd326d483d55d19a375d9039cbf1d71ce67b7e63c3e4ef0cf0cd3e50f6758b)
(k 8 13 0x376cd86687918d2448c8f48f49020cd3dc7d9f26cb3a1773641b27e47d04d98d7a4cd3e5a518d05799a0cf244244f73759d07db260c9aee3ebf232616a2e4af7a56d6c41e50f70f5175e92456d0af1f63dcdd0b910f0b694e388f53b24899a18d3951903dcf95b41f67c8c5aba3e8ae8e52345747c99a6cb4218d2e41a11756d177334d90da0d29ee34a6c87b8d392630c3dcb71741de3dc911b56d01f44d9776941758d5b405594e3ebd22d41ea1f4ef2259d3340cf244f7374f91a1043983376b6b1a72b7231a18d395e13260e71ee5c99e0f7244dd0cd3c208f0e6c686ebc2488ce96d1ba2da374de993635b13e5a9))
(k 8 11 0x738245a137462cbf9a919731a6a57307aaee9d83bd8b0dd4cc375e967434c3749fae64ec8343dcdd0f74fd9d265990669ea0b35cc7ab9a6a4b90c587b8ff664f505cd3f19ecc9a1734684725068fb342598724c58739876843dd8d70446a7e18b66439c7bb4267b3a6c8102344ae9226e839ce546468468472b720af33da92e439c7d82cda113f18e1ce3ecb37255d0c78b3684e53641ee1ee635c163c0ef5cc6cb1aa986e863c7a9221ead887b9b2d084edb165d673e56d)))
(br 144
(k 8 13 0xad9ee39de91720dd674c90e70e71ee3747cb961733e5bd19d0ce9921de5ca7636e3c4f556d7d056dcd0c91f2ce8dd5cc738ad8b91f27aaea07f8f73d56701a6d4ace7a81ee7aaceceaea0cf1fe6c83dc739b2e383bcc90c39ee26e739b2ceaba1ea794be8bf8634ae9a664d8b73433439cad88c8779f2be86c99a3eb821de21e3bccd0669de64873861b363721cee999361cd907791a8cb3ab2b420c699ae084644fc13f5cce713f3dcc12648d07b932568488c91b266b3a2fe2ca5fc1de24c1f6295942653b56dc10bb8c98c71dd5ddb7594bf8db89956d9d16519e42c394ff17335270454cb9976342699eeb3afa19d5945958b1c106eb7221ebeb3aad8b2872a161ea7f8b98d33dd675d599)
(k 8 11 0x3947d839cb356c15e1b28b9a63fc7dace0d30d361cf514f39d7d0e70fb53c0c134cf559d750b69ca0e5634b687286e9a6f08f212a5b40e73459d2343fc344e7374c10728fa0fb3948d365650d3b2e4cc1f6bb93f59c3a65996756c6743bc39b1632eb38b3ab6d681a67a8698ff63d676843fc1a6384e7704704ceaa61a63fc7dacebe874cbdace1d339cb9ab6ba81a2142599ce1867795e1de2ec2266795e72846812a599ce6e9820f56341ca3eada6c8568ce8dd8140e763caf0f522e08f5dce733c33a8a9de3e8568dd654d359599))))))
(br 172
(br 206
(br 110
(k 8 13 0x5cc998a309913a598b282657328c2cab99566382dc1ad6736404aa6ef29a91ac0d69b9732ccaf142619fe1732cc132599921ca5b81535cc00bfe70ce50851331fc5f966559ee0ab4cc8985dcff31e6187f90f27ead84dd8f5cc1994dcc7986bf857a0506f4398f75cd997340c3145992645fd5d2843069f86f59963c3fc6053f56c65ccf98f5cc60c3c9c305d8f270d730d15a57f2cce7060c951667f93f183326b78c9981306b3860ccb9feb983fc63bc60cca6e2ccc31324882cd690b370cab5fcfb)
(br 115
(k 8 12 0x7d8bf0469fe598664bf1666c8d319e0e1b029b84fd8331ed29690ff0952445fc569a633c17f2cc8d27a11a464ad344857941935e52118336a1bce50e52b5b913d09523456830c5d8ee1ca1763b97e08d2ec6192a27a57430c9d2ccd90399860915cc235692cc27a5a8c987323464cad2acd10b2b26176a98c333c0ab1acd113f2cc3446195a69aee059a7e9b8b4afe133284e08c197f1355d1830d35fc174428d36053d1993d226434834b7a06b2fc364484692845a4b31742ba998599325a93a15621c704e50a5254344692b4c7)
(k 8 15 0xb544c8d026c8d13a8991734c34c1cc9980d42d4a118ca309b34cf908f1a668811e7c92127a5748513a599ee0c3684268254af4f40ff2542acd126441830c7705dc7730c952bc8d3ec1f6cd8c0ae617331ded1930cf70c2ee42d815cc3ecc790b66c4d0bfb823ec59863bda306067912e0aee6844d57433c284186e195ed183e5c317368cdc8de0cc9817e42bdd95cc285b90c30c30059b5dc30c684579f63dc2bad08af33c9b234327018c9b521fe2c81185968cbb87d87b95615e4793666867867b4615ebb82bccf1bc30c2845799e4d87046931cad394186668618ab34c0b53e42ad6520d3b0136bb98666807cbf2d2a6e18eb99065d4cf2841569e8ad0c339430ccd2bcef0475fd08e95e559133442ac2e8cd15a18633c8d394f1)))
(br 188
(k 7 9 0x688dcb2ed2865d7367c276778b99ca1ca7046e57139d9313b2e6e280d2c78349a248439dc15cd7504d8a517333c4d1772b4788728678f1734395b5774cd1fd171734326b28c9a76326b9b7a065734ad86d5dd64e010e0b6a0d16f4ad5d4ed)
(br 179
(k 7 12 0x19b1736f59303757364e011b50fb4f418f7053d15a768345830ff5ec60de119770463cc9c026eb4a066ce19fe6187fb26bd8bd983575a10ad1ba12a31e37a64d73375a90deb1e5941a22b4dd1dab9b6a0dd0dd6d4e0ae6e2b321b51dac78d95c46e46d59f0b9b6ac98768689bad285cdb511d0d13b423a689c1375a57b4704705ed1c136a8e95d71581)
(br 125
(k 7 11 0x34a61a76c08b299b0b7acad286c8c197617139d934dd970685814dc3866856506fcb798634dcd6059b1a10ee91d2ba618d08344dd6a4716ec16e276619ba32e684e72cc374da992b4afe1de3263267fb2e1debb87393d0739f2c18ba9de3fd9f1990b29bad48664b3199325b55fd73)
(k 8 12 0x7143b47944d0c99da3346504ce0163d3d65c27ac0ab6073b363288ebca19a475b51992b57f0d08c18ba9bad48d2a7acb8cc8cc9a36055b1a51b9302665cd27a18f7343bacc921375a95cc2b465cb9a7a0baa6ecb83dd8156c6657f3742ea715810e7063b026eb4a348594d2bda2e6ba91215d19464cc7a7a2e6332bf9ba1735c5ed1997140dd65d735d5a9704a11833320244e74fc18e6e9fec1b5234a06a5bd15ec79ce0e7734d49fe9bb2e1933327383c45c9ce3dd8f0ab1ca39c5d46a4deb32604dd1467fae634a1fe3dc2e27f98f39d370739fe5dcc0ab619939c0d13dcdd0ccb6a31ed49ceb4afef286d4ae85cc854f4f70ad9732dc17f1ad37050b7ab998614219a284ab1732dcf73741ba199595733fc2ee3e5733dce51690b89fe2eac7a6e2ee33ec0ab61b564c276c099367c5785681cc9d374ff5cc70c2b46ead21a965d735fce7704b3)))))
(br 184
(br 108
(k 8 14 0x9e85a87d833cc33e50d057b4ab687b8fb4f5670b521a5b5531eb10b186d483d2469816fca99ee09d704f28bd98e73aba266734734d08b4b5a08323462cb56e459c5a506b6a342e6b02868738af0f759d3d0e69733027b8e747461cc09730c33ec7a85b8e70b9b527d91a1876fc684b77055d76426c20c4d96d42c11a899a611a07c8964d8a562c16eb48f94cc234af02dc8d4349ea3a7b8c098b13d15d234af063b8e0c32545288d604833ec1dc68846aba2ba9e91d39ded0898f74f434c7b93a39a30ed69b534a0fb5a4c5859b0e0d0acec396934af28de0c59a67b87390b1661a51ce5c8f534dcf0b4b82234d2bca4283ed8b07dababf94f26c62c9e89d0a53ec274e731dc70699ee197574a9a1126c43416e33cf71f6b388eaa632eaeb9e1934f48698eb987b93d63e01)
(br 115
(k 7 10 0x9eae65fcb31f617b5e4858fb0a10c7b7abca2615a2d2c08d10378c7284bc99e618a385f56965c275a10be9f21975f56962c5b4be9a55e4d353c19769dcf17337a1ccbd98e34ecc8685cf1e52144fcc7034dcf3dd992e43ec32ed89a162c65c3dd8b1f6d48cb85982c96a1971649d4f41a64785ecc72ccf5705695742cc326a39b532ee081a633d9773c6d42dacb9b534db9056a2a64c5c8cbad263b161975cc6e5935e553)
(k 8 13 0x42c548af12615332443c933b44dcef0af34442c26c5699222e1927b9e269811630c55ace6786890b0f7214d30a115321433c7f8a110f1f649b264fced0ab2f22bc509deb9830c4799e34c10a679da1da14277a9ec78778335530c72ac42c5e55328c176418a30be9565cd533bc18eb3863b3654ced33c1daa99a232633c2dcb3829cb708533d131de7c82a47c82dca917d3e58b04299ebca9e1660b74fc67b16ae8342deb36694378d2b9e19e2ddb9067b3663ace858cb96d16619e1933bd470cf1ee11e77b2ec59671935e55334cf5)))
(br 188
(br 190
(k 8 13 0x2763245883fd6530c332b29da2760b13bc498af594326b9815a54c6964d6531c5ccb299a728382342cc9933bc0d2778933b56502b46d3bc3bced1e22263dc931931e257ae61565cc788cc9da7a99e1993861560ef664773b5650b3aee1deb2a760b71dc59c5495613a7c8558cf3bc19e7ca261f285842cad13ade8f713316568443c99664f534c2eeb299f0e50e53ca3781ca5d986bb8569626788c99b0ad5a4372a79bd64c5dc5dd9354c67cbf8b28f9132bb8b2962cc9a60de9caad842d935945a453cdeb26e086856566453d5331ce7)
(br 178
(k 8 13 0x1a215e264f70c9859aee908a90bdb42689ce1a22bcef020c59b26bb8bd867b264d9ca073b266999d0a96e436464c618bf1931936c4b939d9b1a10d366cbd869872b36c9873b4a3ba695b11b4344694ef193394664778cd9cad881cac9b363d266468b4a6e59d2356d0b9072b2634872b7232432439436962d88394b49626e5751991a57f4d8ada1ce1de3264dcf49ca3486987395232672b721a664b3a5687d87d98e07db26cd83ed935cc9327611a73411ada83e4956961d067b16265dd1cd08d033c619f24ab4b0e864c99776010cf31e30c7fb3a6ca1a1ee0dcaea875cd2da1771a458bba1fe1644d85cd935dd9d3944dd0e82c4f5774b68419750af19e51973674ef3343423624345cce564dcd0cc9931936c59b5b4214469a50d2b6e5edcd15b086b6a2f6e6b27008da8c9b9abac3a0a96e4cc8dcb4a332372c9ab632666419256b4aecbfa0e51a4664c90c934264db10c1a6e5cd756f4ed)
(br 220
(k 8 13 0xd30739b29082bc5f85a9366c9f209b64cd1833d7b2ee1bd672a6728739e92420d20d2388a93940697a4e70d348430c46919152152108618d272b3a5686782ea7388e6983d4d318137a5d4e72a43d469844c8d08f08e699ce19d234d93e4684bb9bd2a656c4eca98c0ab63686055b2b4e55b453c7b8f115b1f6774b68f90b92a4909de1ee54cad9ca668548c7a42069a4237a72b460a91a6395817040f5775751147051756c4ec39e5d4a97046f5210cf17324c9d9cab39da0f73c456c3dcf134c728678ed0ed15b394935cc1a6b3a761a63ec7b84c8771f607126cf923409926cf705face7d96a16f264e53650d)
(k 8 15 0xe70d23c23344e9f2ce8c988a8c79df64d9b01b2999b78059d5a40cc99edb8669b75dc3bc43c77b32d3be60f92d277bae2d26f5755cd530ef04cb329d83b486b321f234acd99370573099b32042b32d390d1eedb84183dcd1265210728f9364664bf9cef0b3a1776640ef3e4b51eedb87c869b324e86495a16a7686dd9b5b41f26ca1ac0ab634a3b41cec9ada6f40e79b766d5b0f2b36c9ada435811932d26f45b4debcac7a9e33a0f74ecc98deb1e1f20f776c859b23c59d4dc1a6b699d17763d9b0434bf9935dc639b23c434d3b0f92eec0b4a0d90f76059d0c98c9b026ca1a21a21abb9bd3b57359c0ef6dcd1b3a19b5b443469486b6ec086c86c834d9b33476b9a336b69bd63d4f14f19a3b419e34c714d943581086b8a10d695d919f2fe1cec9b822d2d1a763360e75fd690dbb365a5a36755b042cd94346746753770c1a6b684347bbbac786c8699e2ceb360d9434b683dcd34eda559da1))))
(br 180
(br 125
(k 7 12 0x2766185ccc33342ea4ecc334c1731a4c717629e4ec6e43495e618114af17f4ec5cca7b725b8a79bd2de16e16eb990a0c35753b02aaba579926e84e84346eb4a1c43e4d08b2b1620cb30c58d23e49d2ac1fe13a5f85598e4d8af324528374af30cd90c990613a3449309d1a21fe5cc9f9561fe5b9662e611e24d7f1a157465d4f30ce7)
(br 89
(k 8 13 0xb297e17ead8b28372baacae0842a1ab99ba7f81732acf515e6e82fcb709993a2d4ab364f70f1063cb73d50b0d944c1772ac5b9ea0dd2dcd93dcd313f11e16a2ee688c72fc1f263caf65c3dc578365a10d22c4bf05abd29f85faa60378ab2eedf97e0d323d8f5958b13d0e98d116aa3858aca9f81ee6e9222741a4dcb3a7f8ae8b11b21621ecc71a25fae60bdb42688ce9a10c32c43448e9f2b2813a37b7e13d804690e0b6e62cb15757f0c096a3dc16acf97e33a1242ed81162bf85948b1a22d53f08b1a2116116b28b531cff56ce7)
(br 134
(k 6 10 0x67867869b024982de618f710ab29ba04e98e558c310b0a794e2fd170c58255b76b4d0a26679f219233c16a318d12dc0998932745a8c65b95605a8cf26cf90912dcd33dcd9)
(br 197
(k 8 12 0x1ba1f2858344d33dc3e4458d139c334ef077a661de33ac7acaa984889b18e34a1ce5959d0ef0ef33c73c02348739130e71de55b420cf3bc2fce72c55d0e70b29ce8e87787c9ce3cad0afaa785b8f722627a16eaea1613a3e434434c953dcd91e22a617654c156679460cd63c5dc64a7669aca7788586c95615624c4ccb70f9342f29b904196ebb8498459066382b49109d09d1ac459f2379a67391e13d0b722616e879ea3c4d306e8d92544f4f90b7344f703d55d2ac6889d99a7784f4d31762e6558be8dd54c34d4f06392a2742a4266f49563485589fc121bae0877b3ad082fda13ca17e375c12c55d39c59)
(k 8 14 0x1812ba0d3594c7b2e04e9de39c32bca2fa0d22c5814f43c41864389d39cad56c1ceb2873b2663cc086982b59739d7d53c1a6778699ce09d3bc6536a06d5741ce6993a0b734ccd3d439cf48b12b57f05a96f5f4342f293f0bf346b7b0218611c152dc97e21e71c39cbf375871a30c70cf804690c39b12ba6985ed5d33c11a778e7345a10e71561b24e9f29e831cf51e20dd61cc78374a98046906e952dc843d7731e7cae60d69a22a5008d26847c8d08f11c339c871a12746dc788688d223a7cb4a63d7f0830f736434cef1ce0d361cbe8618d09a6bb8be99331d651875743c4302cf9ce27639cef56c0c33bcd11b21ee3bc2087aa66474789a60c730c3c4d339d7f23d9d)))))
(br 192
(br 108
(br 206
(k 8 13 0x1921a209b3dc739f22e6a987bacef4830cff1f609d574e709b0e531c2ac619ba34867867cf726c5b5e50e71eebb85cd7759c5dd533e43943fc730e712a394b516f0b716623cd33dc1a2428ad9a6b38b9aa62160598e52d55b704b6aba4c81ee8e9f26642d50d0f90b5435670f916f43553183574c97142a61c15bc1a65aa7eadb360f52162b6fd93610b59c26499ab6f297761c1fe4e90b09d03892a86992b9b5a1ee42c9f83dda34dc3dc9f90b61cb38765c31a966c23587575a1)
(br 246
(k 8 16 0xe53747346eaba11a2d50d7141ce56d3d6b43ec7291d0d1167394dd0dd1cd82466cc39a507b8cf2144689573411ad2adaf4842d8710b26ea7b52868d49cd042d9f6a59b1d9073b161bab3b52c3abad081bad295d1cab68d28aeb163edcd0dd0dd57472b8215d685d91a107d91a06b59c598fb374d1046aba3749505d062c650bae29ba72b524c8d688e88eb4216d684dd57430c7b8b50953750d324099374e50b51cd11a2d4f7068491174e50c93750d6e442c61c5d08511a12a2084dc8d20c5fd3308d10a2ea1a1ee39cd1816e4288d3dd0d474f9)
(k 8 13 0xd12ba1ee64821aadb4af48e68728f719b53c386a79876d45dc8595b29ed2a1a1b559d1d0e6b0eaeb420b50b5694336a7b9a86b7239a234234cd9a50c997e53c67b161f641a1a1c32cc618d329e0d35fca7b1634a574664c9885b4aeeace6e85a846a1a2ce6ea3a3366953d5944742da475d328439c398b50dd2da474f72cc33c728ff0d319e1565b9ee8682644d0559a2468da8d29f2255ad10b13f216ee8dca1d10b61c6e5736d460cc5933342d4a1a1ee8e83e485b0e1bad2adab381eeb39ba1ba8e8b9a1a2e6326cdadaa985986e93a0e756d370e515b5b456d0d06193a234dd1a467c1bae096d7a4705991150b50b33dd5b6a49907f8af3dcc90e698776433e42c9fb3621a375876a5a1575c5)))
(br 124
(k 6 10 0x6d5b417d2dd0b27417d274d319e7788e82e41bc5b8d6c58468ce93a4782748f2ccd306d11a679ce2da04aa6ebe96d33ce5)
(br 140
(k 7 12 0x274d30c59ce08a734d318b2ce6eb3211d39c1ce46873b326e9a22da374e501fe5990a1bc8d23a037b162cc1773d49d23ce734c234619ca18b2ce10a2bcb33dc1562ba7f8ae93a599ce6e93215b39c7783956d072872be99e0e7332b685495a6985cc729320bb39d8b0d359cdd6e415a44c3ecef34c12a574f7374c9)
(br 100
(k 8 12 0x59cff0569b1594fb0429f60b33dc7dbb24a84a8fb1ee0bb3dc30c694ec1da186a7b4213b695651c534234ab2b5214e2ec3683f8aadc942868e287b90b6842ca7d9520b290a3f8215c5184710214b33fc594fb1a310a7bb52ae8594a115e0dc3fc18e509ea2bda307d9427682ccff0ff15e7d8b69ee42b3221a2e6142176b3a1e0a928d133b4284ef33c21e30d3b0ab24c56824d0d1f64d83dc933c42ca478619f6778cc8778f759459c778f754c2b41cc8f0a72cd0b3d4d3)
(br 204
(k 8 13 0x1cee2812a72a1a15b734dab8a2dabab420e543434c3dc86c12bab7221a5f4434210791b539a69886842ba8c39e536a7342b6e6b8a2dabab421ce1ce6986e9da1761bb0e8678dd1e439cd35d4b12a41664e91d0ca254b684e9723b41665955d23a0856748d07d9ce769a20d3ada3684a8d1234769ca39a5b45fc5b4ce91e7386743dd6756cb29ea698bf98b2a60ddba659ab619359c62cbfa8e56dc1039cd17742fe2855b7343dd5d17b3b43d4d36a41f65fc474b2b1630634ab2aced48be94718b595c176439a548ad96570456cd0adaba86941642e9872a469b8a5f59d37499)
(br 220
(k 7 13 0x5f4d30b39fe3ec1fce73742ea69b5a0c75b40b356dc11dd234b69ba72844c788429a686842ced21a2b41dead986729721da0da5f45682145691e3ec595673b4d3036ada2b45d44398f3b4cf0e70e68d2558a98e726456cb38e61ced397b2ca6e82cc39c8d5b41a633d7d2b456cc587face0d210b214469327d9baf4842c8799e31e0b11c4595bb21663cd33b409d90e349a63ec3625f8b298e7f9ba8683bd5b0ed0e71742b57d33c39cdd394a9)
(br 76
(k 8 13 0x19335a2a44a842ca11732cd5d09b2b616d1b47698e72839c2cd5d1b43dc7881ee1ee35966429ce4691d0fb3b4d109d31e70454885aba34a63cd113b3c423c56c5cd3f11e599ce21610a739ea6982bc7391a05128cb9b4a1673fc73842c850ba3b2348b2b627d9521f62b64fcb9ace11ad08694fb5940d64a854c7d9fe42bd26882b6399a72f6e297d2ca2b6594a915b23a594d170422adf8284f756cbe82ccb39fed09655741f6618284a731c7b8e7394dd)
(k 8 14 0x46a7e64c434bebb20cf26c43439c9d31dc50ae8c9ada435c51a4216678868fb30c434ae839c39cc373d872fa378698284cf21c34c729864d839ccd9a633c850e527a574434aeb9a3161867d876a1acd8ae8e55f4c768419e778639ce1367287f8e737421a765cf0dd39ee1859cd33ca26c234dd61c1a633c6ebe661c3755d1cabe85d4e185a1ce21a7698e0c33b49b0a796e6eb361ba0ef34c678dd5742104285759b2fa639ce0c30b45f4c38de21a1749b3943968444c478738d32cc374678d359c24c678ed1ca3750d2c4a9))))))))
(br 140
(k 8 13 0x3241cec18af19d6b56d0dd5d439c0dd29c7d9ee69dcb0f756d7d16736267463c266bbb3a62c4cd672b6dc83723dce77042e6ceaa61bab3afa3a662c65d670f52e6adaea1ba6741ea374375a92dab985dcef1ba6b59d3242ceb9962ae86e8f90ef1ba648468ad1ba1de2daf48be842dc8f90d30ff1a66e9630086e8778216e47c8568dd3259d06495a1673fcdd5d5656643ec16634cf70619ba7f8fb59c694bbab61ce1de39dc113b0d33d56729ebe82ccf50fb53c63c7aaceba872866434c851756d17b3260e71de61cc318764d9d23411a254e74740ab366598559a67b861cd98bf186599fe04a8b13fcb339cdd595a1)
(br 204
(k 7 12 0x1876755b0d331e694adb420996745cc1cef48f76755313b2e61a134cf559d7d0d0ace1420f9674f556d7515b1870ff19e9bb2e19e43d8b17d0cd3e411a3b4639ce3943b4d326434c3babbae6073932ee9bd61cdd8c3b2ed8ada069932d883943b5f55b43650d15a132d885f5fd5d4290990ff1de58912e08dc8669f20cd3bcc907b9b211d11af49ce10f43443c8d3949967565)
(k 8 14 0xc58738c58d2f49b21ba649ad18f0f9336f1866d97085992c190630e30672d972bc3f631d9d30e66dad5b439c65c1eac5aa60dd60c5cd9759dbd0dd058952738c1834cf765d670e754dcb069a763d55b5f415b5f41baadb72b98e707395215b34cf93d57510d3823264dcc3b3a0ef334f907799a32661c1867d8f74348e9b21da64bb23163b41eee686c9cd8750d0778d9234214648a93359d6e463cbd99333a0d91cec99f22f6d4864cc791a374334f96956d0334f51a3675e907a8f77b4e687a8a91baceb7213b1eab3b52be85b42759d3e419b59cf56a443439c649ba675b95d437ec582cd8b704b685ed9b30ece8316e7b4a0e72fc30cff61c594ce992ec86759b1c3336c587aafa0e71a6d9869b8e0dd70d9d61da9575a1))))))))))
(br 186
(br 106
(br 182
(k 7 12 0xd095b0d359c38a72864856cc3266dcb32a986859d13359c2ee0ce9ced6b1e9998354c18f704b30ef1ee1f261c9999a39256b3a3ec30e2ee63dc12cc7db8a1ea63c1a299b3ad0a8eb48738c79470b107799617273902d0ad21a719b2b45b8dcb1e2ced0a327282a6e4a3207bacec7866ddd342cead26883bd530dd2842cec799d2bc43c77866d4715343c2e4ef34cf53e541)
(br 206
(br 180
(k 8 14 0x32c32a6683248932cb99de077912659ee0598fa28e4299a27428e6689d4ccf51410c797d1f448bda1330911771e4d339c778f71e2568ad8b98d308932cf71172ee54cef33428e399770778f7164bbb0e68c2e6778a99ee538658a99de39d336b4810791413d42b2448c93dc2b6325171594cc3ba7b879122a08b22b651cb28778d30e093a7ba6620570479ddd50481664214b98af0af3dc5ec0ef29c71244f507b95e3d49d09d374f9085159102488c109a1195643c4c92b4d1)
(br 172
(k 8 16 0x1a27b8ef0f72ee658ea9c13327387897d1c966cd5866cd143c6bc392eab36fcb2a0bb3dc5f4ef0b719e2ee778678dd3fc85996d18345951e239c4cc3c4999662660e51e2ca966de81a2fc9ee34677912ad8a09990cd232392e088c9c168ce501ce3cb92166ec95a6899e1a23947d864dc168cc10f71a33bc32ee79a3334f907b8a0902cc921064c26c2507a264c71763c88519324415442982688274d30a13dcf9375730cd1730619ded1a420598c139c57a662b62b638267ae6ca83825a8f72bda339537073bd61ba1221e5c91e26883dc77a8e7c8e0b321ee1ba608f91ca382cc9f61ca484352cd87cae6ef83455b43c30c7f877a8e53b2a16f3dc7d877986199342704c10d1374ff68d7f)
(k 7 10 0x1ea8baee0c13741caf08c16440d359d17665651671b90d11cab7864d7d6ac37565645530d4a8e68cb3856aca0f73243e428c374cb325a9332a9a42068547334f90634853745687c99acc8688635773261bac59736641a67a877ae67caa60699ba18f264f7664334274488f7374f959d41)))
(br 110
(br 200
(k 5 7 0xd354cb3932324754345bd0ca9a254ded5a413a304ff0991760d12ccc139d19)
(br 212
(k 7 11 0x305650beaa65959919311f65cd18a38b99ce7d8245332043ec40b320fb5ccf90638f210f47c2ecfb244173214fb304d15641f21651b4d16f42047c8ca86399554cac9a2f68739b110238acc8f95f569064aa617f0a75cd9556521)
(k 8 14 0x2a6b99662ec344c139c59c609fe0b39222ce7ba823161123e4c5aa607f8daeeace48599030cff2b61736ac5f55b54c305656641feb3860acad0a320d1afabb86e4be9ce68ccaab633215a0a11e5c9242ca8cc9a31f633268c7d932242caafab982e6cab7a7b468c1e4deb2abeafeac8e28b28ad967685bd0504d093a3044d043873a161ce61cd8b1e488d093a28e162b298236bba2b631e56431ebfa8ed0bda06d1024e8f69221023e461362bead2e08264488f73e451c1fe8c83e5415cc3dd8b54d99121021448b2a688344e74cd5b0f90998fb31ebe8e4868a42cab8223e3ec5ec34da77dc6584c8608920e5f91a710f6bc3ddcb1f23e2e4b82ccae61a23328f83fc73b2ae08cc8f93ed7f565cd)))
(br 86
(k 8 13 0x2b2898ac9f61413fcf5056d532cacc9691951212844851f1f6ac9de1591162dcd11992743324e9a61952fa1f6c6ab2729ce1712825c959068ab21c8a78242789661a25c5af1f6ac8e22ca34439d59153665197341f65c9690721213fc5945948f08f62c7d9de39c50439d532ca72a32c885c5b9031e679de39d532ce594724334594e518490b228c811273d8b2e628e28ce79915dc6459354c5f56708bafa4855b66439c68c0e5725bd654cf0e72ee4fd7f0e707398ec9844b321fe2e647cef17d3dda3044afa0d19c95cce5173345bd6555b564196c7865d8f5cc2e4e70adaa61eaa3887840868962c7acad687a97117332eb29910e71713d421ecbacad6b7a2b62ca3dc3723c8b139c6d16508f3bc788a798b11e266599ce4083d5975c57d5a5c1)
(k 8 13 0x1e460ab21ce588ac8ac9ee4c810a7c8595c15c4b9077aa68c85c8a10b91427b8f1564cd1990132be9cea9a323e43dcca8608f94cc484778f71f2c68304c31ee66ab24e83462e644afaac859d411674742b636afacc88e8be839d33564474bea42ad8b895933da90648894740991de121264589ce8c8dabeb222e20e566432d711711443246d334644cc9710acaee33c1de39d191a35655b1b45641af23eac8c330eada425c5bd5f5cd1f402ec89244ccad25c490afa1534640638b2185472a6e0ad20ef3e432e78dc15a57107cad21716a4b4b0e2d2a78b48b4ae28bafa2e2c693a19956cb397715b322a981a6bb87caca0d98ff6ad9954dc102a6879a63bcf9735410112368fad48b2b820a799970459077b827cafab48274372a79922d245da91c4504a786084499e3bcf916729e5f56970571334f5)))))
(br 172
(br 188
(br 173
(k 8 14 0x17f675a1064de345c10b31d9351c0e531c3cbf23c41e268adea9b2a0e542c18eea9ce1ce76cd099f3aabf847467dd50ef54cc731ac988f9655edb3073b1a65464d6533ad38d982ed535bc6cd7b0f987fbb28699d076a420e4e095ac984847295a8c8434e0873b3ed9a1edc839e6bd9351cbfa9606bd9d33ed9b020bf6e4086baa705af6e5470689fe1c16e4e769d930728e08f2fc9810d1302788d590b5bc6cd9f0345c16f452b4ecaae60d13b404cb5e67dd96e41a25684ebb2ca864a0d6850d0ddade1a219e39c8b0ad30daf09b5fd9d0dd9fe1da1fe33ceb1ab10d31ac99ced787dcf70c93ad6f0e79d639c356758e777da754c54c47c6790f0dc1d66786891939c8b0e730db70f72160c352cff086992b79a768d9b)
(br 201
(k 8 14 0xdc99b039cb298e704c7b5e33a5ecc7b36bf86dce0b5e63c1dd6dce0b5e11329d8f6e41ca678ef0779260ef28c1c95aea8868ed7043bd8f73c3822bdaf0769827f8ef31d7351c18eb987f876956a08dc87f98e1ca2b4efb1ecd8728ed42d6f0ce95a34e3be29d8f5040e52d469b9230439cd19e233a1d9435b910d33ad1890b1a3c83ac7390a1330fa778ff19e4d95a0e73ac3b4c10608793bca531daf18f35610eb78c699e1da21a759fe19d51c679cecdaa60ed70419a4f8679e2034c39674c695a7386087d3b4d10c7b82334ce8ee919634769ca03c95a4c851ce72d427ca715318f39cb34354b)
(k 8 13 0x1ce0c321613716b1e0e70d268817424a3272b3a56814ace9ca668d49b515a76822668d8f52c7555308684d9caa3843d8f52d731b90855cd6f08b0674c69ca568729daa585199531ea9833656b461536758d5bdaf33c19e19b68cff52c4845f8ef10263c63d7f51c18e68d9b5bc39c5f8cf1ab6542ed6f31ea9865473d9b0a9b2a2a6cdb5e382cbae65ec11d6cd475fdd9072b3a4747682a68c81ce50b1ee09ca484ad0738790727883c96a31e5ca1ade9d628266cbd8bf876872b3a16686b1ea5866d0d1b91d566d9d5bda1)))
(br 185
(br 134
(k 6 9 0x7f8368c78b96f4eb19e132284dd0dabbe0d33746cccd9d6d5bb61d60f733cd110b3b442c75986d18de84c9ba2d21ba6884d986ce87d4b48dd155a90a10ed1e43749970595)
(br 89
(k 7 12 0x64c4f9472161ca3ac1a2608a5a1e73b1e31e1691a26eb6a0369326e86ea3a6d46bdcd664334335990e73459d5042740f1344850ce9ca6395a0c7394cd090b9a6a4199345cd1996a5af0cd24223272b3a1fe43c2642f0e71cc4842ec731f424250873976e385387d30228e908d20dec26d39b37244844e8996a5c137595)
(k 8 13 0xe7085ab633ce5085ab633ced0334ab0992bc6d06987f8b2ca94121c274bb3741da5283fc779da368cf121099344dd7343b4b487699e09d1b45048704eb825d9bada8375cd10b4cc5a46785d9bacab5210b394738908720d13dc78854cf709916f68c99a16728d59ce43839cad8cf394bb1690c929463c6499e77b3a1212b41de6f4ed32a10f19e758879ce31c3b4ef665cd133121655a90ad1950d79ba1cd997344cc735956a5d30eb063c6d39d330c30c33accd0be9ce7283043eb9a0ef1d6908739ca569da0739027f49d1331dae88e48729821da4cce587393364d9963c30c76a426eb8219a7241866e9a348418f375330dd5059919518f4cce5674a1)))
(br 191
(k 7 12 0x504e70e722e0dd7357d0ccb9aa099b1953365a4705416ccd3068a8235e505ab047bb6434ceb3689839cb2b5e35e8b833ae4b36ca8cc85a4dd1dae08664dd6754164c0689ce8b87397d0e7734ca9a604b8eb3b4e730db30be99b6546ccbe873ad28bb26ad873873a261ce13e89b9a1ce1ce8985dc7b58f70463d9d64d410375a70c363cff68d4b11314164c68cff14145d6f)
(br 206
(k 7 10 0x779f76bcb78d786bcc365db30e507d3bc738a98669de39e050ef1af39ddb64c332668dd17721672890833d0b394b5177336688778779af40675986d1813a6e8c30f12d50d0c0b5e18e42cb516f30ce50e72a63c6b48374c966cd165413e30cef030cef1d6d7aa6087966728d79d6bb82ee4e8b319f6ece502b5996bcd139d33)
(br 224
(k 7 11 0x32ed998632e69885885afac98cb8a9b32e686adaf03b57766421e738c365db31b91b93021df01843c7fb5ee3bee1af6e4366d79ceedb268b8618c9aa61b364c1ded9b2e366cf86e4ef33ed39ce33221e5988fbfa30204e9426e889665d15dd3303acff30c35ec9aa63fa6ed77034d816bc72a16d18fc8b290b3f23c9990689ba435810668264dd435cd6e40f23348106e46eb767385688942ce55f595)
(k 8 14 0x50821c4cc9d39490899ba62cc3442eed19de8f95a1936bc0ed6bd9332e8b8cf8a98d5b360ff26c31dd564daf32eca83fced1d6d1a1a0eb30c47c66cde98d6bced0cda3e06911f7258d0f10dd605956bcd119b34633e336d1a3e0990668f21da4c85208a2483b4cd10f374397e413a6098d07d3b4324608619426e8aa0bb9a28f8745776ac335b9775af66431acd9971530b734daf22e1bb66c6cc3fccf96f54daf6543747587592e34ca587b9b90b76059b68d0d73405c9da0ed344718547d0bb068b2a598a13741211f41326e966688d5b32e687691d195166284dd0d1332e6ba606e9da90852d8d1cd654d10304ed1559947da9))))))
(br 178
(br 188
(k 8 13 0x2a62160f6069a765c1ce8581a254ba2d38394a90f239db964c2a4102d9854a8e728739a2ca82c4c99821ceb48c98e71ca678a59971ce2a65d9d6c781e4eb0ef3041e460b32484182b99a70c93bcd10cf21630490875875bb269829667902de9cace82e4d315b31c54822d470c32b4eb0c7aa65cc19e704ad1829082dca934c7042eca92e4e54340fa24c569d10c7899215993ac2b631ce73451d19913e2dc30cd0861ab62b62dcd30b72e4e50a91dd33ab48c13bc19510ec794754c7f814ecb9132a431e458a754c22c539fe4f8a396e2962964f9867599a0857d43047106095a0d242c1a29e30ea9a1d0868e21541561d64c30419260b26678162d78da874eb018256a1a38861cc17050e823e4caa61b36046d1f55b7341ca3c92102ce569023947906d1422b5213ac102484eb0ad0d27299e0e51c4e08f50d12b4c16f4ed)
(br 180
(k 7 13 0x16627c5b99a1665682a4c90850bb2dc6199a081152668c96742a48e86758f1ea6691e0b999a1862e8b761c33a66b2a504b321a758548ad05696e6882ccad304e711d2fa07e1ec6199a0c33346881a2ca9875ccc96741c127c6199a478c995347cef0b10698da54854b3a32631ea9a3e1022c454ca321608115230c68b0e1a2ca854a82b99661172a4214c1434dd)
(k 8 15 0x1da1dae79a10dd1673449090d60414259ced0c1435710a79821671b537a29e645cd754dd0b32ce31ac89caa08e69c117d6441ca8b87f95eb386ea9ec083ad67066b1ac8ae20b35cc1dadaace0c161c4859353c3b43b4ec8c17344858d2fac89721da1da1da2a48f176c8830ed7b9a53cb383b52121ac8b022ce1cd3b5915c4c96e41d621a609da3621da60972053ceb734cd2a410b26464ab62fad883b4d10dd394434be9528b8e68dd1975f54f605a90e09d618f3ad6710b56c31ab3ae20d78c33ad7303aced6bcd0ace1a93b5716c4374fb8769f7264b8a2e0a93826a5af1a966cad875ae6ca80549bace9421ba5983ac67b5e18f6759352d7305499a6b47683accd07f9526eb3ab3a82cc88e8cc8dc8beb02664a1045d9956c18ea9854ceb1cab7b225995a1822a67b853d5339c64c61d531415cc1fec391756cb337519)))
(br 169
(br 188
(br 201
(br 99
(k 7 11 0x634e56e43ac7383ada73bc47c758e71de52b8a0d13343bd1d0791a233a1662758d39c810d140652b6614a39c39451b3a1de668294ef475471410605471ce5ab661813ac6bce766c3bc3ad9b654ed06ad019d6304f131a28c59c474de9211dad7b660cd3ac73b720ed66c3ac76b5e0ed6bce7654ff)
(br 86
(k 7 12 0xe08f152c8f98d04cb821a300b1e0e4b1ed798769c634b688fb02cd853dab1af6748f8d5b360ed14ad5b4e3321ce43873942c7a820ed0793ac73a1a1ce3bcd10608d21364c9ca19118f2ace5332b683c4990c11a5c103bd8f52c3983ac9b474a97443943bc116a39d6394704728f2ec8409211de1de42ce52941d686b021ca73b721d94341e44c9ca09939c779a2181434604e50ef344393820739d64da07166548758e546595)
(k 8 14 0x1de1daec8674ef2945b476b020b9132769ce0264d13c4ff0c09d93b472a1619e0ff19ea5853c9f34c8f0c698f80cce94a14b724a3995604eb1b91c521a1822e44c9dad390b0304993b4f10274b91da728d31e2c69ce05c8a923c3c4e71a2408528eb2c434e698f1324ef24c1af66dab1fd132484664c6c02c78a5b0223e67414a3b5ab69c31ad599d66c3ac73833af79d639ca141ac7a820ff59c53d4119d6bcc38d59af30ed38724a39d639c77842c73bd675d4135e35673d8763c3fc146a598d3ac1da7898d39d9b74467433dcd20d0ff1dad598f33ad7823ed7bb22959b2d2ca81d6788e50e539d0d6e479)))
(br 180
(k 6 8 0x8e991372077b9ed7b2ab98d185ccdcb46d9b0e0ff35e1465cdcf3ac738192dca1a344f166c73c7386d0f110d3c6758e721c19a59ceb08b39cbb02948116d2c4cd3bd8f)
(br 173
(k 7 12 0x665af5cc199322b9b8a076b32b9987745a70c696d173242d483aca3605c50789fe35e33a6a4765af73c295a73ac34c69c7881a73847cd33ddd166c33461c3c58d7041672b4eb48405d9fe669d639d0d1670de9cf2b4b68b3b66498366c899a52834d9b51ce56e46bc3b47fade3b22942a4c68a32b45bcc71b76ec6ada766c3eef99ab0d19de6ada70ed1af3fd6f5cd95)
(k 8 14 0xc8876b3617369c0ad9b744435b9191086b52cd8d99bd63e2d0ca9b71956ad671a75bc39ca58324ed0bb2b5d50e7ae6b3b1e0ed30431ed58b38459a363cbb2967283c90b1de39cf16bccf18d19a346ea9b70cf1a631a73b5632a19e458f3b46b983fd955bc3a2cd8ce9ab65418621c7397e3565bc6ccca9767f828cad33d731a3366c3bee19e3fc3bc3fe1b2941da67a2609b33cc39cee78ce83bdb333ac385bc5d97e1867783b5a933d730c319e39cc3b1ed380ef285a735eca80679ca50bd6356eab2ab785cd9559c68ce69c51af0eab46e2b66366d3b0e05d9de53da71b31de53de3068dcf7143b4d88e895af1baa1b373ce2acec7b7a33266c1da678ff6dc1daea822c6549b2b42748eb3a50b5e116284142d1b6666d871ab36666c29ed599b65567764eb))))
(br 180
(k 8 13 0x1770e71dec79e20e71d6c9823c8fb26d4853d8f5b423e4088b9872c4b883759d376cab220b35042cc86b2a0ff2cc86b0eb9a8e03ac73b5ec9a9e64461d73077b2628d1f04f94f34c61cd499339d0b6d463c39daf23e19363d6d0ea8cd63cb88c7b2ac883dcdd063c9f08c619d6b3a6629e35ac3854b2a0a9374674cd0778ab33413a738bb376012040ef45c9994f64c45d871f96541877045995232a868d21de3c43264cdc1374816e464c29ec99876a4b69911c12d4688345fd17d37434591654b116d0b318759cf518710d655730beb4661c7e459d916559d3255b)
(br 140
(k 7 10 0x2a4eb33591066b9aad8a08ccab63566d47ab22d78504cd0c799ab6b3a199324664cd1810c3664ef1ce18f5b45cdaf33a729420dd3fc6783fceb5bc63c63d9d5b463c1767f98f6ac30e374ff1175f56f6441fec38568dd7041fecc86e8c39eac8b5ead9660aa28c28ccd1820604a521c559ba7b830d9919331eb6840868962505913bc5b40cab226ec1e2a8375917041bad985b59363da739d1f)
(br 204
(k 7 12 0x7f8eb1ab18d356508758b92cdaf0dd13a39433a635c122418d6bc5dd1f7e4335c12e423e6e8bbb1a0a13759d2a59107699d7740ed5dddd3222eeceb561da1ba54863ceb225b559c3945c87a8699ba2e4b10eb2ee2da59d93085a3e2e67f8734729da59cd4b3ead93214217d45d9d13332ab3992c085cc17d6bcff56c990eb0b99675f468875986d7b6234e191186beb5ed18c686acc69d6b9b2a9088f8768d1b5ec98768eb59d71)
(br 212
(k 7 11 0x29e30ceb0a7b2632253c53db361ce71472fa1ec53c53db9162205b32e43b43c4ff0689ba7b859cb99da30ceb3240fa6e8e50e50e421a498c399b3fc51c7fb722b6be96228e5f4589723366e4be8b79d93ac152395b90c10ed39436b5a1cabeab614f47cb386eb722b6725ad64c990689ee242764eb16711d21adc8a3b5ac98484a10d6b0eb399d56cc960435ec38c381d639cb9435936441ea3b5931952de3b4cf0cd9935bc73c588c76aceb59d71)
(k 8 15 0x1e21ce608a79ba04f91e44c529d619e3bcf10ad1a66e83accd1baea8375af36a59c634e9856c4ac8859cbbb1eb69caa085f55b2e61ea0ff5f4b3973375c10ad95a0993c51d0b39326e90d764da96d0cf0c79d62e83bd9317330e74c869d64987294b01815a3d5c15f47ad6d0ff4362560461c326c68c6b5e74c1872ccad1eb12b221d6b3ae20e730c4754f086b9a326d9b0e15215a2eeb69caa085696d09992686b020529475dc50499a0364d910eb59d7105b4e5264588346bb847d330859dad1b26c8ae2e49723560c311e75b72191754508b6ace0a71ee6ea1a33a33a908655673441e2b38858f156d0d764754ce90d7258106d5d959c7242cebe90d6e5915c4c9))))))
(br 184
(k 7 10 0xe09bd21a0e74359311f21abd8a3a960e7435910eb0eb2e40f563da30e717d3d5b35a439a5c9423461b339d870d9b725a58f0f117b39c678eb1f41ce678eb285af0a935233cb4a3ea7853ca0a160a742c6886199333cf10d30d321664830c27c6398285972768cc81f4569525a51d3ad67)
(br 160
(k 8 15 0x6b45dce50c39ca54b720d13fc394d6b428c9790c9a3e3420eb19ec7b26bc8d188bb26b7a9e1ba326d69b50689ba19a77b3a0cf6bc6bd9531e598774dd01ea598c9a3e56b5a0a9684dd7041de668dd07799a68b3abf8cd97b0ef166b9ada05695278854877b3266863d6d3457919d16632e1ce5988059728e2cd9d63c1c76b58f2ee05dddd64cdd6d466ced9776757f066b2e2fed08bfb365dd6d077a8e6bc6757f0689e2cd819a54b3ac7af2a581ce43b420e721d8f1a136a31e6d48f6bc63d1f0c98ef704ea83457b6545b58f5e54f5a435a408858b6aee728bb9d50eb3747885285b9767295216e0c3344679e20a9684eb065cc7844b4240b82344549bab48789170ed16d3950b10b22eca87587899d23a3b4cf66c3b433c30ceb5cc3b50b1e2c7af203fdab2f2669d635a7284f885085b421a66cc5b8ff5dcdabba0a97041d6d991263d9d374774ed66567)
(br 163
(br 180
(k 8 13 0x758e72a46888e8b20eb1ce548d12cc8f875a1a17361c999d306eb7239d0d0f10cf3ac434e75e418e1ba609ce34d1f0f11ba29e3fc23abc99e758bc9330a953ce70e5f30654b32a415acaa1a19a21a6e87886659537601204434434530dd0a640815ad69021952cce095211756d0d0e5b90eb1ba64bb215e3244f844c7d0c9184689ba0dd1a2638d3047a66344684588f20dc91e998d11a4c139c6d10b0649a278830ec99733fc344f7374166998325330b1192bcb320cd67427cb31995e48103c90218233c69434eb21c33266823ca9179664c902e658b0ee09b503343f27c3db3a31e0f6ce91e3268fb5a1625fc345a10569823c8be972738714d15dcef)
(k 8 13 0x2f6bc8d78c9af2b7a9e3520eb5cc1b4d30d3325cd19153c6e439a2e4674c964c6b5736a5870479a66548b83746b4ed1b41ea21dad34268b521ba5f40d3655c164c3265f4cdb0e53da9332548b986b59353c35ad4b0e5c850835ac394f6a4146758f10ef34dcd6bc36e35ad4b0ece992c08cf8d7afe19d75c3c4e70e752c216dbb0e1e26f439c851daca88f8bdb72d381ce419e242c5187390b6dc47c73b32cdb26085b26ca8734ed33acd823a6457f6cc3b5937042dac099d664d30ef2163de5288e9a219e3fc1ce5f84599ed7b361626e4638728ed11d345c13320ef345a7655735e55b))
(k 7 11 0x32230e9086e48cb46266cb9876040e76bc8fa9e33a216e0ab6b483fcdd1731a961c999d6b382cc1ba73b82ad8664858a30a3674374d19b37055b0859bab3b0202a59d1666e82ccdd18273ab60a9352704dd59d6945c1ded08c88d0866b72e0ab609f186d9873a660736656760464c32e1b96ccc9b426eaceb486444641a27259d3258156c4cd6747577))))))))
(br 172
(br 125
(k 8 13 0x22a2546eb523aac8aba1ba64423e6e8ad665bd019d9947c9d8304930c12cce75f4664b28e7276c683bc374d13dc34670d472de2bac69a61f22e68a8248870d92cc64936cc82761ce7bafa635c90dd0dd64439d7d30412435660c8567c2cc9b0608c9215c56646d734104664368c9b3a6683649533a3358d0c138266464d651ce6eb420609a2704705993742ee7b8664689826eae61ee26e2ccc139d1d0c11a21a62ded09ca0914fce695a0d10b334272b3a17713f79ce6b3a56b1a12a2ee4547d072aee56afa0f70b3304e747427e6389d9a60224d11342cc6d704c137499)
(br 202
(k 8 16 0xcc873a7e45439c698f73740619de3dc7d3344fc8a95a23e284dd7043e4a08c31a230668ce7b1a2e6cf8adb32d78344dd1f20f95cd9f6744ec7f80ded7b0644ce76dc3327b4dd31a6743fca70599fe1996bd470b339cd118330da113f0d33744fc3e4d305c4d32d5cf6bcce87f8c18c1b5e674e76dc6743fca712133268b422087387f8e119d39d9305082996673a7e073aba59d3d1712b5150ef3e4344345ed0e71fe0f224490bda3387ba6e1420e70deae87b9a2d799d26cdd2bc0c6ab67289d83459931cdd3fc17332c27cd351cf715d0ccae627eaeb5e0aea7ed9859b06332b98ae9a68f868593674e72642545685cd3d1a964cc6834dcd17d27ad48deb22b7b5e0ff4f56715b1a15bc1ca7f8e72b64fd93674f1)
(br 209
(k 7 9 0xe5675470c11693840bb674c139430c51847cc3304dd3fc32c5a46097605191e344cb049b5e09f96a49b3a69a8e23e28cc18c1ade0d3146d782d4d30af28d9d51cb73dc1995cca10ccae663c30d3b6bc17351ca31a622a304c347c5a4764b7852caf51ca306091e4fcd31d90c1344c3674ef)
(br 174
(k 8 13 0x1ce66c37af1b3214739c04c966a39ce8ab522ca27e7396723e23e2648d09f9cee0b222ee0cb19932259a8e332bb8705914fce70698c31ce8a93f3bdcd0e72d20e71c30ab221ce18d234304ef1c2d7b9a4a8cc8c19776dc664c8932061b9e0e7146c198ec899931a578ccace9e805796ec8b067b8608b2b0623eb99fe2e635e8984e8cc9af2bc60860976599ce6e81cec1a7e19927e638d309f1a27b9ba2e62e627e73977105b707391a1731a67b82744bbb213a609cebb873a7e0e12745cc519ee34c704469826e9321a60c1b7a739665a416673a7e1ce0b339c7791a334c102cce74dc18e738f726cdd2bd9d)
(k 8 12 0x2dcb306e95e14b2bc788e560cc30890c16743051f3bc7b83049322628e2dc60c670af15c322c98b70e519c932cce70326e0b328e86e9a906ea3e365911730d79f219f214dd855997342e67b8c98e198f5a4e71733bc1ce698dd2d213a235d52543565782cce74fc5a46e9ee6882bd4721e28e7b8579de7c84edb70e6b06cf859a3a1ba3e4b387349f09915e69aeee88df815ee4ae6a383747cae6cb98363d996746647c9913522ee3325087f89f9ce59b5e0f727e6899947c27e27e7c9995dd9d63541)))))
(br 180
(br 125
(k 7 11 0x5b58335a9983ca3aa38a0860cd6a661ba8ea8e42834c7099a1a6304dd0698f726c935941feb28ce8ce99a5b5a1064a2ec582fc5b5730bf1732cc66da5675474ccd91b70ef2ce8e8c18705d91a2b2b169d86dc17e7ba3ab985a89f98e1a115cd9068547474c12cce7)
(br 179
(k 5 9 0x22e0998d09c23c4d905db4265a2e698658d33067b849831cdd0af3c4282f68e1b3e7a96630cff)
(br 197
(k 5 7 0x276878708a79b24ed1713b3bc5dc365173dc52c1653dcd353ce7)
(br 89
(k 7 12 0x1771e21333d4504f106c8bf2cac9a2e1ea879a619a16556cbb13315b43c28c4b86f6bc5057331c0f556cc115e788274c70d109d31c619826e814613ab98f2639c27f8a39652e20c10fa2d5c136e04a8ce1023e8ce96aa395e0b97044aa3aae8d081263c8a623caf0693c415ea3a760ad17257aca6883323d57d56d170dd2ba6a4b687885ccaf23a3c84e8953659d504e7)
(br 206
(k 8 15 0xa0863d73186b281ce69b261ce89b421993d4bb832c810a716e7c855b42a381561963dcd3724344ccbcaa38698f752d414cc1b2a593b0ff04fcd321ca58a33bc738344c79467ba8e30e07c9a689b8228c3dc30cff5bc3253b09d9de39d3f594af1e212a12a388be99969416a7b873a96c78778699ee64a3a14b266bb88e8d195e1ee3bd3351c147714775b35dc276698d19ee266ccafa27e034d41364f74cc8e8f166da51a3055a8e998f11932963399f03e5411a2578f10568ab51d3326cf508bb421ee1de9f95e0a33dd1d1e2648d19930a09a68e83dda32bc3367ba6615e4fd65077a661ce8e94152d8f23c30cb98f10e73047b84cd4734c4747b8739a61f228eb98f12bc870af2664ec68541274146704af23a4ec51d4107fa663464cc8ea8ebb84cd995f42ba6dcaf595a50778e71330e72bcd351c1de39d470dd5054b63c6b)
(br 215
(k 8 15 0x63c649721f23249b0d1005dd0595a11656c44d3da2a87389b1a221c7a91a3621eecc87b965685f113b0e7276f389d0d122e4cd8f8253d0196999ea2b5ad1a50ad6b51d0f7332694dd07aa2e2d57d08ba8e2fa9dab61ce37415ea39eaae8db8cd95e2fad0acae088785cccb1e218e6e9fe23a2e6518cb16570c1ea8b84ecf57b463c9db8ad68d13bc60c0d132d473bc146a395e0d12ecff3dc24c574d339da91712ca30c3da2353d3443dc69a2e0f55c427e57acaaeb220b11f4a08d111756c1410d381c4d0cb156338336698cb4cc9b51c13332c69a8ef19ea1462d4688c198756d3b0e7077a66698505a952d8f19334207faba7a88b9ee18f60cc9b6e6846d0c9b0e30caf5948f)
(k 7 12 0x2762ca0af352b2bba66851d8f2760dab2afa13322e1eea7b1e8e8ad858a8e1ce322694196ddafaa3b1e4ec15eae87bafab2839c36434d1d058baabea8ec786995b4ec29e579dd18f5f5657947d039c342cd9a334d4763d6d1470d339c34cada7611310e57aca5688b95d1131911ce3dc6ccc793b3bcd351c15e69913594f5)))))))
(br 184
(k 8 13 0x47c7aaba31e3841ee8b9eab3853cb396514718b15eb29676bc39d933041a551c3353f575c9023ea3aee4fd5d0c19eeb3b325c8d087d9995dc1827aaba53c11317626cc13d51705693d1c40da60b52b29921f639c1667db425dca085791d0b69ce8a8e69c10d2adae28e0995764136475cd2daccaee0a3b167d85b9ee0d30af2cd4739d3f5745b41f6d4a2a1ce9fa9e0c13b2112cc86acf29a63783dd992142daccaee8bace0f562c66859caf4f44fc3dc2cce72bcc59a17a41827658b0a79ce57b52b29b207d9a6a38669a91ea63d4f0684d598f3647aa2eb381f5cd08b9a63bd3d1b109b6a56d594f9)
(br 160
(k 8 13 0x1f63dd910fb1eecea8e28e0ceb56d98d369cc19ce6c839cb7066b9a6754766407b912ce809f3dc73a8e133224ff675c93641ce6c8e680d94cdd12259d3fc356e681eeec9b23a244b3aa3b32bb8a38851a60d31ee18ed7b524c9ba034c91375a903d2c79a10f518d1e5a97846847346d0b92bdb13346c445c9105d9227b9ba7c815ec8851d912eeecaba1e92047c99a6caca02cce56842cc1c567577575c9364395191c11ca1ca5c993063c91264dd6a41666c81662bdcb1cb66d4744c8784ece5059b426c9f60c3334594d33bc59cf73e56d)
(k 7 11 0x3828bb923043059103d4ef1ce705176655b09d9f6b381f6a5a8e19d1f25dcd09de1b2182639f62fa4ed676656d0728455130dd34c797845b46e8374d36cc1ba6983fcef1ba51b26608b69b222a374248d90fb1a20fb2557d0ff1366e982c8aca16a59c0ef32412a454e73643dc166739b20e75f4b96a54757415a778304f70c139c51c33a469ce2ba7fbb26c8634be9de29e73a320ff18729e69b6619529ca78d164da159521))))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro c h132 h146 h128 hc ho ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have h129 : c 129 = false := hq (129, false) (by decide)
    have h130 : c 130 = true := hq (130, true) (by decide)
    have h131 : c 131 = false := hq (131, false) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let fixed : List (Nat × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, true)] ++ [(129, false), (130, true), (131, false), (156, true), (154, true), (173, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x1428000500000000000000000000000000000000, 0x20000054001a00000000000000000000000000000000) := by unfold fixed; decide +kernel
    refine close_prescribed (l := fixed) ?_ (not_goal ha) (by rw [hbits]; exact closed0)
    unfold fixed
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp
  · have h129 : c 129 = false := hq (129, false) (by decide)
    have h130 : c 130 = true := hq (130, true) (by decide)
    have h131 : c 131 = false := hq (131, false) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let fixed : List (Nat × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, true)] ++ [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, true), (160, false), (172, true), (174, false), (118, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x10040028000500100000000000000000000000000000, 0x40011554001a00400000000000000000000000000000) := by unfold fixed; decide +kernel
    refine close_prescribed (l := fixed) ?_ (not_goal ha) (by rw [hbits]; exact closed1)
    unfold fixed
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp
  · have h129 : c 129 = false := hq (129, false) (by decide)
    have h130 : c 130 = true := hq (130, true) (by decide)
    have h131 : c 131 = false := hq (131, false) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let fixed : List (Nat × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, true)] ++ [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, true), (116, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x40028000500000000000000000000000000000000, 0x1554001a00100000000000000000000000000000) := by unfold fixed; decide +kernel
    refine close_prescribed (l := fixed) ?_ (not_goal ha) (by rw [hbits]; exact closed2)
    unfold fixed
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1.result
