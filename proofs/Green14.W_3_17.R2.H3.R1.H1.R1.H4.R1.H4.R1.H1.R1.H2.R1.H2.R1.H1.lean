import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
Recover the other four central colors by opposition, without a global symmetry.
The branching certificate has 61850 leaves before the three automatic splits.
A leaf consumes one zero bit. A node consumes a one, a nine-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 256 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. The split positions here are encoded directly.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1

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
    trail [3, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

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
  exact trail_sound hn [3, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h code s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x20000d00000000000000000000000000000000, 0x60000000000905d249208000000000410000000000000000000) :=
  (br 153
(br 143
(br 102
(br 164
(br 181
(k 8 12 0x6a8e611a45af62fa5b4e10385695dc22c5791a5585742f646ada2dce52ec1973845f9fe1aa5b8bb0f11533b44c410a58953604e12acc716d1c215338487026ced5d40b111a76af63849d05f5770872eec09c2579562de63ceb8579562de5f96e65815ea184e95b2dcdd0c3b0219b2de5f5430c3a86398b698eba9da2da2ee30e15ebbafab48a98d38c3b82be822d5318eb6b02709862b25b4658604acade5b850d6f08711e32c5b9161561565b8bf1fd750b688b23c6581fd7b2fd870468891167f8508baade6c84d97f15d234d52bcf3)
(br 169
(k 7 13 0xed1ca0c08c2325690cea625dc6ac4eb02be8bf82fad593a3945a5636754538413e3b4cb0ed30c0c31667fb2e68c5f47898166c1da5f59718163dab22c1856b430d8365cc7ac61860970deb9a5fb36798658abb3676aea10e72ada17d224564be969302708c30bb89b32c0da3f9c255865cb69122d42b2c78bf86ab1eb68b498165c9b19d16f63cb687cc7f65d773ccd3)
(br 172
(k 8 11 0x17b1da3cd5d0bd93e788709ed30a1864db0217b2eeae8c08f15f4c28bd870af2e793a0bb9863e4dd1451c1604e104496e3646a9e65785b8f9033ab796e6e8c1945384c317714528661b5eb18286146ceaee5585e4be9865dc5dd813842bc6a869d6f30c2f6a28beaba605773ccd30c30ab0a307913a5b9860b730cf937426c25c2eee095ea18448d29b21466896e15e143224c31aa29a63d7734cf318f14365c2da50dd766c2da5f85ed7d32d77044ada33633e55d7d50cc33b575)
(k 8 12 0x5b41126a9a62b650c69cab1f26e8444ba93e768356ce89d56c7058105b4ad7045b413a61b3a44ad27082ead6ada2ec3747098609d15e709960b495a2245399234e2257d05bda12fab48c9384d305785f9462865b4c337411a2dcbb394708d5055cd8b72b485edaf57465d755bc55c5ec34d975746a42f6799461ca5ead2bea22bb8ae9690e98ed30d6317f1c2ad8708cbb72286385af0d68bb5b5875dc186b195b31c0e55b5a507f9e61a72dce55d45dc72aba6a861d6d2ae1c26055b1870f355c3cce49b70efb7a61cdbb461a265dab5a4384cbb0219f0ed6ad97575775f54d))))
(br 162
(br 172
(k 8 15 0x2ea0dd1753b4c31e6a18e11530971c26182dee6986799a63222f2a68b7b3a05dd43354f3079384af1531531562dce115317723c5b8d53ccd30f50c58f25a462d7d3cd7520427c618336bd96e17330d4330433e33e538608ad1fc2b59d1775345dc234a712e258af2ac10abb96e12e0cc1e651b3e619a61fe0e1204b72a60bbad2a685cd8f2eea1986b182b4389861773cc15e3cc8930cd30205773cc134ed2dd753440af5ccc31e6079982d3af61023b42de619773ccb71a72a630c19d5dcab3c42a633abbb9a2bcf334d5d)
(br 169
(k 7 10 0x9f39e4e96331c6186e4b90ff1da2e408b2a49f3658115d04f8d5204d91cabc8cb8374a9262c78b18e55f5695b42ea5582a4c31b91525583224b95640b1e3165b41e6bc9aa16a5b47a9860c5b224b87f2ad7d34c0cb1a6c78408c5905b3a2ced8b561b16ac5342a472b3ab69972257d5a40ab1fccb1a61a6c785f9fe09b0d16c5ab1b16357d5e4e1)
(k 8 11 0x5c8709b2c082ce708438e132c8115d3fd7906315e2ac708cb31e2c67fad20bab72c08b909b0d513e78869c2b64d9966a9ca0a90ac0d31dd676c4e15e42ee558638d366c1126e8548548d1224e130d695f4072b725cada16226c1da63cf4adadc8768cd9773ccb909f1c22e65b9b2c08b98cbaee1b3054b66c89e60e7b565485b9ca3fa2b5c13855b0d91e93843cca30fa9aa18b2a46a9e60851e4c09c2e08658b10a32dc28cff3956d5e42fef185fcc39fe2fa79b7e2963cd9b0709861761c261ae6c78316e0afa0c316e709360a93642bc699ba395b905b9ca2ea61c6986c95e7985b8c38d32ace1205775a54d)))
(br 152
(k 7 12 0x1560a92fabb9e605657734cf335430a76869854afa057986b59562d6639c2c6876b020d534c58cb7394a5832e6082ad970c2b2e5e9a618670b1a2fa0ab3c4224c89e61a672b2e1ca2a45699d19d19d65d7d385690bc861ac605f9862ace15ad8d0799a6c0a9a0649126442b2204cb322559a6157169159635d737e31abb9a6798304c90c2b1aac9da0ab6c46b45f4a9674c69c21a621ce55b553)
(k 8 16 0x5f4c55d4699e61872ac639da153069ab65acd13cc5b45b822cab13a6182a89d31ced07d385a906a4d13cc6a427d6d3b4b90f31ba06995a6a4b69527099214632e1e92a56d3cc2d65b4ea952709b216634c3942da5f8b33b45ade90d4508b58f534415334cf31da1fe72b720a911611e6e4d13cc6c4c0863952769721e63742a4e10dd574c90469460ff2bc5b4a33cc604fe9ad384d964434cba8bb9022ea2ea3c8d9028d9d2b58134416b1a6f49ba18e284ed6142e662cbe9860c365c614cbaee5b8d3575590ab0469a2574c30559865b42acd33d40af30d6b0d15dca9832cd31a2be8174d30af2ac37ef49d561d8b3cc21c2c4bb96e72830c6382a4c32ad8b09f0a930d7d0ab3fc0a9296c6b2e0d376d6d54ce15a42a6558574659021726c856428d7734c2ad43344f31170bb8f25b9ca10e1e430c5585dc9b7d42a8c5ae6b487f89b0e55ad8d06495a2758138579))))
(br 108
(br 162
(br 166
(k 8 13 0x7a8e727c10628420c4b9d239cff1bb0e928c6f30c1722546948d3cc32212ecb91a738b88799972a458c34a548754951a52a49763c6f0970d112a5d865d775755930cd30579e602ec8d13eac9727382d2bb82e2cb95eb99fe3162e2c785c468976bb86895d1770951aac7976b9ab261a861811ce1ce729721ce1fe6182fce705789b1bcc30af18f61c9f6fc39c2042ecff27c1bc26cff30da92a56d063cac9667385dcb8ab21ed2558104d8de54986708204850811f410a4095217632e518ae89d0e92a4c309d3845745ccbf8c8aee28db718e2fe4b9722e8728729421e64e8c70c32c6069b46c899b5dcaf1dc5a41ce46bd20971345dcf33447281863027fae6d38b48af5dd5d244b7)
(br 169
(k 6 8 0xd515d30c2746eb1e1ce12e61b661812de33aac9862ba18f30d9d2a5970c31960db96f63c1aa59ab2ce93a70837ebb9fe1b7322ccb1e2ee3fcc7aea1a65d4a58df8618916a59b5fd6d)
(br 172
(k 7 12 0x1e630c45d97039d7350c08b182419e60f31862ec5ec8b6dce72dc2dc7386a8b73cc11a274234bb3046a84a9d2619a6d3830cd30608e930cb700a11759730c5796eba85d84f88b0ae9825d4a130c28c618af2dd4337439c06ab4a488355a52555d0e72345a45184ab3e26c9d30c3cc73812a17cbb5dc13e7a8538b339d7330d4304683baba608e09a511a488798af04895e748ae87726c9d2dc1864a8b787711a0c3254408855a49d3859d)
(k 8 12 0x2f219634c2f2b38dd054b3aae902d086a8599c217661b1e1762865b45b4dd30cff02c6739726a8c3afe1ceae82dcff3757107385d9feb680d296ecdafe0c31c2e09a563d9d0a936609d2dda55e41bf63dad0c79a631ec3952b6ab60f32a415e798e734c1ba698394b9072aea54adad08b68e10e139c2da5d96f05492e37986c78548b91c21862ee578ee072aeab69225bace17f5b41a6bb8bbb3ad086944e8af5dc5dd7f0714ce9e61911dce969439c3fde30e930d9769cb757541))))
(br 164
(k 8 14 0x2042fead93e4b8b58ce99b5bc8b09704b96e6382dd891872e2b697b2fca316b2da048a9a468c90a72f40ce7393e548b6863d5b0d9b0ebb8c61922f446ad64d8728970a71427396e5d8508bd17708d5aca096e09f5342dd4128c2dc2dce52ec3e42f65b9d21815dc6a85b8a35bcf3564af15d15d6f457412aa1b7acf8ad96f1755ac2dd772445a43125489d5d4312adaba16e61c0e75d58956c916a413a5484e96ec084e8e70c71fe1fec483fca9b7ab48ad839da55c5750bf9fe5acd7aba3e8b59530b73d21aad0873987624354f9534910739522dc69b02b183fd811811ed6958509d0a19ba2f412e5eb36b881a6cfb4aadaea1436bc60ceb9c1694306a18bb9a64aabaac86fcbd16a14d0d55acf31cec38638375633fc2d5815c56d30c1fe54830c7388558c638ff6943fc2a42759b54d810c334a324302a984298e54820553061ad616b6b599354b55b4e1)
(br 160
(br 182
(k 7 12 0x1860c77cc6d07aaba61cad9aa5c42e270cd5061afe61cff2ded286256f0368bb1a4b8b2e3362b6b5b0e4580c7b0e4f8549ce5d8ae9e67f82cc579aa1e631c9f3d40ff52da51ad1ca2a569385bf16917530a2f55904b96f5a55b0ff07398617e7f83ccff16da5166ae96e15d34c694af06393e7a85e4cb0af2cce10675532b6b49750b30d33d55d30d67)
(br 172
(k 8 11 0x34c950df92acc834a3d58b725890664d50284f562d89725c10b98c493634c956442d65dda505b9464e86649f3d42cc0b32559922c0d5254f534c5ac6246247565c2ced2b064e9861833326a8bb9fe13e33e16e34d677a4c8b1657b3a0dd05789d73c275bd675690619ea08d2a66a84927413ace9bacc8fa8275bd3322e659c6fcb3b3262839c9d0bb93a7f8af2dc197274c334d9d575851a50f570427c5b9ba2f42bdb315d0c72f450ddf3d618a7c8d206135431c1776949d3fc50cae8cdaee5796e05b95e30c9d17a698cf9a709d6146144e8f231c3fc2ba4e85188ed38bb9830ea4f8cb65cc567575)
(k 7 12 0x1c2c8850aeaa682458556c5ac30c7506256b30c8b57415e7985ad5d30cf50574c354c2e430c4f936c49430baaa62d6a69420ce89114c2e571574b705c9bd5a4c2837acb9895343cc9d575bf14d15d1a61fe5d9aa17631c9f05da9a1735ad5d30cf51a51a670b160912a6c28315a52ea17216edead2a685c82f8b75342bc2bc9d65c6f4ce85b9222b65cb4aae8574f31a629a5bc34d5d30cf502dcb92a63fd6938577)))
(k 8 13 0x18e095574b184596d54c63986181152618605a918b2da45aa612a27c5ccb731ce109f19212e5b8638c095e1812bc604a9066d483a4a917c5b48b1a52ba11a2743d2e212ead96e618628c717e04b952cb96d0e912ea19860ee2a4298428a918ab896e518314b71ca0c565c3156d39cbb3fc2ba25c548fa08b5748d05f1164a8315712dc22c50c9709f2bc5b8c08c0ae2b6861869b16ac9e62e22ec2e2699755640d285f2a5a930c5bac62e2b69ce09564469d7109503eb521536a56d5c581384b9))))
(br 114
(br 127
(k 8 13 0x1636942dd5d1411125a8850a707d087514a90b48ea2dc91344608524a695314d58cd122c2245ec42a9216f244136318a48c3a9ab59527082142e88d2a41c23a8b7244d10a49aa0c3ad6a4829ab595a5485ad495bce12bc5ac2925345242354d6956b2a454cb5ade28a5045ad4d141153514a6af20ae92226a92689165f8a695d14904a8913856f2fc16b2141725babacb86a89a9620cdad6a49412dd6f20cc7044b5a2ba54c65c5513614d15d505732dcc728c17b5b5493122f6d48a58a0ab6292b58b5af62b652c0d224dbd16a2d6504297245ad7b5b49b02ea8229ab98a69412de3c8b78b1524b705688d2c410eae94d17b514b734429c498498bd4d42d65e86258b18756c9326c5acb785d0bea8a15a1754d5ccb731cbb)
(br 112
(k 8 12 0x2de52c5dd695f54526a5045148897d1630c597f29d4b04db1654926a9817d4b1453440408be5495a5a83162e8be29ab18a08b1a9a4282daa094d17d4b2e415321429acfa96b682a55330e5dd6929ce718b2c614d2e43faee2922eea6b4a0c5aee5795216351428231aeeb796e16f18e5b83554d1631530ad514d11452fca919f0d121d4b39cb31411772de52d4514d2c62966a85b5411a72faa69722fa53417726abe94d1ec59cad96324ca9514e70b49261021ec2c6739260f60fe49b92548a296d52c17252c22c538a12fc875bd5316d17d0a95b5490ad1f234e428a95345bd452dccb)
(k 8 14 0x5d96e13629a0bb535732dcc702f58d29a7382d2d6878ad6a99365ec2a64d8432f6b682deb5a9234ea696e65816d2e54b39c55cb1858cb939d4d14d14d39c524a696ebb8cc84da220b34445c9ce29a0c8aced9ada0d258c59db324411e2f9a926c9354cd34c405754134cb904d9960ad26c574b934d793542d25b458ca5a9a5c85dd6326c18c534932bc53456d3531cb10930931aa658be8b10a709b52c5e55d0b91365892669aa633615e2de574b934c5346a85bc5d504cb04d4b95bc5bc18cbb14d2825eca92bc34c1fcb797e65aee5b829629a549a6488438548ce3545d85f45d95d354634b68b4afa56824d8b0a09265d8a9a96ba8bc84eb222b62ba5a58b2c62dc5d534d305356316e2fa2ce29aadb3e58cd30435b456c15261db359d3524c16e268ba8fa5086993510e5a42a4698b75049d32cb939d45)))
(br 105
(br 162
(br 115
(br 97
(k 7 13 0x588565a72b412a4988b2d44e85c869cad3a422c2e82b4e924c2ce9a82b4e924dcf13c6442e80365c8be4983a4709062b6458458ba08d2b458c748ba4989ecf81dd3515b53422c1dd6703b9163781dcad0e249b4ac3952058c7763ce902acad0ad2d4304558468952e45d1dd9f08b0ad0a909312ac08ba3b8a761cbb0e90748ba2782e8548b53a417369d593059f5742b254cc109d2865c47485489d53411a548361722ce12aac9533045d64497)
(br 92
(k 8 16 0xb88adb1a5f454c5c4b68c3afab3b620ad3442825d9712a57514d2f617d0c115af18428c134a332fdabad38ae8acb1e5582ad5966d731592ea1a22554d56c56414b23571634156acaba5f45f457440a82d88505b35d56717b14d2fa0ea5f55d0a697d5659b078ab2c7ae628204513a49b4e5d56712d9f07d1c22d404f0b50fa5d8ba498a098f29a5592a03484f12e2ec5d1224983a80ec5d1f4ab2a4152be82d9a51a75e55d2040fa10a408e107d1022e9260ba4b85582e97b25c3b069c91204a712c0a90ec5d0bb17b0951022e8764b8234cf9521224094e1bb1603a8b77cc3d44e8beb62b385b82eb223aa2ddf31d52fa278275a759dff1fc1aabe95b18d2faac8bc973574575b12ea055b925e5351bf5642a44eafaa6b3e04aa9aadb0ebb8499770cb98f24d170beaa6d885d831e49952a9aea191254a9864495262bb91753563)
(k 7 11 0x2822dcd083557704eab25dca9ac62b2354bb04d4ab0b18fe31e33926a982742744b2ac67cc8926ac9821b95a420424c672a45a5412d4f50b196a2dc2744985b8b3b3e0932c45b8be42b021622d4538a99562b212d9f05a4748be498be96ac5a9606730e1262ac568c394ec58b38b114d2359f17c61c2ad9f5dc24c5dd4d06754d632a4e1)))
(br 121
(k 8 14 0x2b45a8b914d2b26a8354a99722c429a5cb4a4b82fabf9722ee57ade0af3545a86648f06318b322479222ee5a83557d0a68d53d44684d734792e55d0568b126cf104996a18f14e23c25cb3b662f8a084baa6c582b44694e11a2dc8f5dcb9023c4f5bc2455d0b13222fe26a0be25b1e2dc8925cc334423459cc31690b90e91912e5a5575411771810c0b225cab65a54d09b0b392e31eb7986a98224b912615e15ea096e1726a833ad2ade2a65dd5d0b796e16f674a1b1e4b986ac92a2de59c258a985b86e15312e0d2479722fb162a62c49b04aade13c0950f56f2dc0ceab2b78acacec78c7aa64b9864582bc8d15b18f17d2dab8ace6182dd770c3136ad86cda134e16ebbacea086941862c58126d5b0810815f45baeea68df8644ba91659d8b0618da62d6d0c30c35b57d09b063c972dec88b530d3554ca9)
(br 169
(k 8 13 0xb105699d5642de2a4815f4e104a95a26c26ce90478a713c3389706732e4a80ead3936639aa1a717f26c7f14e32e34463ca72a434e3f98b18f34e4db02709260519673c47f069cf514b384c70789724bb1607f18ecb83e92e17f2ce1022198e5483d5810f5634f10204f11fc65d6f5dc1e25c85fc5498e70b162f83f8bf99731c5f4b682b4588fa1bd9701b43592e3787d13469c65cbb98f32c25c891e4f104487d25c1e4c73a437e5f54b152709365585c8ac82e49b16a63aba2a42b2368d55bc65c54822cc75740c765d5905a9911b5355bc1bcc78c78558b13759125ce90c705389e17d174c72a41aabe8bf0a929d6f384c3)
(br 187
(k 8 14 0x5689b2c466c2a4198de2c62b210a2a569674bf8c670812278878a6a6888105a4952ec2b27a8b93c4a704a972045091152a697274819156467d672e5b315966cf523c1d25c811a689727a85c83a97d3d4a712c3c438467cf16043a4428368810752facf9e23f8428a90a93a47891e4d82054d09d17608d2e4855642b2ae85a90a2ed410851527082ed590ac8812ec4d4a917c2f29a95959ce92bcab15d1721a55056918132234e6448f19d5bc57ab214e15967c8f1826889a95212a03d1d42b46aafab7826c6f0a7174a93845641741d460ab229a9a91e2a4e930c5e4ac9810b51026045495e09d2e4b4ade0a0b62282204bb1792ba534575412a4af0b914615d2444e9022a56f3a4b7)
(k 8 11 0x30eb3867d5958cbb0674955656f0a92de538b48608951745b42754116714d6a43459d3d2ac912159304534a96449716f2c61822d45bc23cbb2b4471596641722ed6f0b49765bc8f0589ba534972546342f2ad82dd7158d4d2a4e902e49509eb783785d14d0ba538dc8a0ade5b9527085045045f024d712b4b12e45f4bc85645caf62f22cd4b2ac58cb126c122a08d52c62e230d81030da50c36056717d58ca90b486197b5e5672c619d30d595bc10231659c935c43557d1415654b38517)))))
(br 152
(k 8 13 0xac9772a60bd54cf50a9a220bbb2eccab22a6316a5afa7085f4c0aa6798a98325531ce18954c214d2aee70ada2a60bd1962e270aa6888b76341c2bb94b07999612a52c30d6f385535f432262d4d0ab16f2dd771ea29a79830cab0c5a96534b939d752a41c239c39d7d0b71c239d7752434ea5a8232e0936355702a4c2b2e88865cf51c2beb3a18d3a459c5c58d2da5f4e7605532d4316ac81567384bb5a19744452d59675690312c0ace73ada03d49b2a4f30b896d2ac7748d39c1672e4e71ea498558214ab3d479865c970d3b16a59ceacb1aa99822fa1a762c0d55dc9b5255916d2922d231232d6d16f05c9562f5776355950459c2fe4d8bf6fc2b2d38b4b220ad5649116d0de95a274470b196d5fccb26d850b6b166cc2e4c2858cc595a4982e45f136558644630911727397aacb1a2d237e112c5972196644675970664475b57f26d7d54cf1)
(br 164
(k 6 10 0xf3044aee69c4e8449522a639c2f473ada5a9860ad5f42ee605530af026c9d16ae09861b72ae54aeebe8a68ad153214d28a09532d56d5a4e1)
(br 160
(k 8 14 0x2d465ca90aeaa67385589515e2e41562545d1867381a43c8e730c254b90738c51ba618b95a49d0c692a0c6aeede9561ce179166de956c485e58d2bad38bc8798e70bd16655b12659e2ac833aacba66142acc582e5a73cc62d530408b339c05d2e46f1894d4ab5dc0c359cb9b3e2cec58d39e6316a986182e5894d418611255ba63c22ceccb4eacaee4eaba18b16926c674674deb0a37ab680a3174b962469d590bd172d0ababb9562f25b4126568bd15d2da5cb3e17a172d49670932a61bb161bd6146f56d067da16f4565a75757739cf10a5b3a31eb68a9aea1a762c2f461aeeae96a7a831e2dca962c54c5b85bb162962555963431e2dca95b4e1)
(k 8 13 0x70aa6d685caba4e8314798e930c0dac89ea1d21927aaba2da3227a8c79771710c72ad53385692a43045a85c9812a41812f2c5aa6534e714d1e60b7254559d22742ee54ce709d3ccc1073b161e639d7b0c6956bb879aae16d66c574b6b22a99e21775344e85d8ae8ba95d34431ea9b02798bb8ae8b392ea99ce609862bd59062d8954c33e31a302c8aa65582ad7718154ce756455c6fc6059154c0b3952c898154d7902146e8618645531249d675811d537e17b22daf05eaa6c8b1aac98217b69c61862da739c3165f4ab09d29a61aee2f218ec586249d112be84d85fcbe90211e4db16c8aa6ae9ea18619d5b55338535)))))
(br 162
(k 7 11 0xc108d27cbb17b07115ac38235591ea15a234b93043b458c931532ce9a859d355ec16325d7d50cb339c15a538bf3cc0bb08d3055950c159234bb1e64d9aa2822c4282549a235456c182559520b1af2bf9aa8b8558559a20ab345352daa998e2a62a62345dd3509aaa6688c38565353040b192656952d89ce5c8bb8bb96d54c5b4d526ccb)
(br 152
(k 8 11 0x6586656b05698e748bb96b2c66a83556b296bd93633a5483122f4e754c1636f5535641d2d68ed504c50c4aa632e624a5ab216b16b2448b5046385ad590b398a73996c686a8a91992d26286655952c1996256b0285892b2cc9aa2a5495f42d6a98bd16b21c5dcc397f0b51592b57d15322c9b177189156b38cc8b515a2ce5591a1532a4b914b08731e312be820460b325ac32d8959d53314e70ab94b0b588d5246761c6085589118ab3852c58d5326d7d3556d)
(k 8 13 0x1890c69422cd591a218e16668aa60b339c18e344b6b12a983cca98853447484293a0e762474b3214254c63839a5b553644739960753b4322c695d234d1305592e42ba638305892b22cc15d166a9b12182142cc859aa6ac98a739ea30e2ec3a861cab31c0ad84eaba4dafe092469762ccd502b2ce8f21225648b6346ac079355a918922d99574d107518e18915ac6845aba688688cb09a9964e859ccb1a2ccab25c8136ae96d35426a6249f0ae8f226cd531c5741352cd5d3445a42d26246aabacc98719f12e15967c8b2cc15d664c3ace13a1e4569165d98a739eaa082b215256b0a1812a55d31c2cc2ec8d0cc98711a5d9366a86257b35634ac3858d6b2862ee5aca95742cc0fa5ea6a2a60c3b123eb522a65a5812a57d34549)))))))
(br 136
(br 108
(br 166
(br 127
(br 93
(k 6 9 0xc5025c81314b70910910c38aa2bca965cb69d616e11a3524a98a2c630e2bc499d21772bcbd96d1f46a4c52a4e70a90a92dce5)
(k 8 13 0x4f8b884b97727424d872a409b2a43daee2824985ed5d18a2d26691a30e09b07518cc55dc296bba864f95e2ee4dc56d871775642eeb49125b85b470b1650c2864f8e1192578468bb8910b2c59790a93165e56d2fc2e41d44287d01e548771632e62e6bf8db8af5dc69cb9b0e4896e758d285749d04b88b574b908b19a57af61725b49b17b1775a4aea860e6187302398b18d28924bb521e66698a3020c55d45d4336a46685ed8722c1645d431445b0e37850c7315ebb9ce197122c58bba86758578c50fa2f6314b495d1745a48d3a4a90891221224e86689d0ee1691f413656d5d1524eaf612e6288a2ba2245499219d58c5b5870d11872a5691a507a56d5d234b730c12a6284dcc3aee5b82c6a095361c2dc2dc4db5a6045b465d8b2f22c8e904f8de62aee63827cc50c51cab68bb85b4636b4c0af61ad3023584a98a7097e2ee30a574615872e23024a9ba18a18a3484a8a9234e930ca3))
(k 8 14 0xc517e2dc2ee3cd5d0af58cc319a15d13e26c0897a4a917f5746f30c166579a6708ba89f2fe2fc674ab85fab2a387284a8d2b3aae92275832e5b9d616e70873812a759860d358c58ceb39d8f23c15d50ceb19f30e7093e30a30e0a39ced492a1e668b22070b224a819a468e15e4795915c55d1d50696cc5b58715932e1cebdae2ba80e12bc5f92631e5b9ce18f23c5f98601f4a916ea39d60b339ce127d8162cb90b68748335915a4335af5dc186ac833597181296d98d22d608f3357761c384950334a5ad22f6aeaeedfb16578bf16d2c6034c81136bb96e06b06f2cc9d12a619c2bf98e17705dd8716b2bcc3604e10c332e5d415e4a8ba8af5c5a5065d7163cc096e0af604e156537075b02302b6829ceb1ce08b6046698647813a75b2e1750b96058f5b45dcc785e57757461c6acc3b1ec09c24f875839d8b1691f5605b33841c2b48cd17f6056d2fd53))
(br 158
(br 192
(k 8 12 0x2f65c9e63241ce58cb91d64982e45dc6fd592745f09d2f62d5670970b923c5f91661862cff17a1fe3cc930b69d64f8bd84984a95d30c62c4793edf8be09f56c63c27c4954da91530bf1fe618a993e459361fe2c661858cff189186bb86989d0dc98627c8b54ceb09d1536e4275770ff15e49813abb9d64f9ce5484f83e8ae9532ccb50c49ab5745493a1362b2ea87d1593aac58be0bb89b2d44e8922daa595b6a412a1658b05c93e3e8b322c2e4166638b92542e4b505789f2cc52ccb275673845fcc8809d665876243fc6756f18933a9bae2ad869d712ba2146086455d2742742de79af627cbd564b7)
(br 204
(k 8 12 0xb785bdbd172ad8368bbb7a0ad93a7595316719b2dd7724454c2b635e60b12bb972ae8b18368ad9532bade8fa37a2ce624bd8de1e6518608b1aba15b3a4a1b7ad3972b8859d5b0599d6608de8bfba26b4c4aee0c9166a5ae2b68bb89f0af0b927c61b1e12a1776f4b93fc172d285c9762a827c609d61ce5d8d28dd30c1d6176738b6b682ece75ec8d00ba4097213a579ce0b90b32bce73540fa5c89d30cd30352bb9d64f8c309313e79936050c81171575bd30a5c811ac8aba608694b79025749d2dd59)
(k 8 16 0x14332ece8ecb0a3366bc67cc594305b967705971976bc74465d6f66d9d56416d1a6fab1633abb85785f5fc5ec7083858b18b18b2fe59bd2d88708bbab2ceb36b88ab8378c75bc37ad794305330ac585fd9b5c47459d0449bd6749d04e91a6086989d18b52c15edd8ad93acd8be2ae1bd6bc5ad9b5bc8b6fc2eece95b17f1975bd9b2dc1af3845bcc59a6ce8d7982b3b12172172b88b7ab211a2b24e81d67f8f35bcaf0d316f16c5bcb59592745f6fc0eb30c234f306b28670ade4585656f2dd910dfaba1bf6f42f459c951d113a13a70b3abbb1219d18b2ee7992261458cc3adaa0823c5997a13a0c792e5e9852e41eb662de34c3fc74ac617a1bf5dcb79d55749d67426c2e47fa861661126256738495565a5)))
(br 182
(k 7 11 0x1664fbe614318a7f96f694166739aa1fe51c3fd870c35bc8b0b7aba1d633a61caf5a42b66755d7445fca19870ff6743fcc38b6d283ac314ff5a58f0e71d659b7e18f2eaac96315d18e2ea574b19fece8b49a561c3fcb78ceabaad96e16f694ae9131791ce61861da515d39cb905f95215e2a56f1a530e56cb93ad67)
(k 8 13 0x690cbb3213ac4ab609560cbb84a95b6645fc5dcbfb9256d897343fc5bd6306256356c62c30c73ac64a97220b1364aab2c8850c9518927450c3fd971630ff13a62d7762450dd11f41a61fe5baee167624f684ab32f28a183cd7f17f09da57449106a8ff50c30c62caf17e698b397717e09d5dcff2dd596743142dc910ae96ede8574b756416f2f5bd0698b76f4910dd17aac81d6c797f2f4314dd6cc2c654db316765c3fc910ff19f34dbd05b98a67c6945db1eacb3a2982a45ca96c382e4930ae93a6185c9362a42b26e98a34aea0bd1ba0956655d1532b634e11ad2abae8844cd316ede92215b3ac376adaba5c86e8674b49765e82044697a2555d56585))))
(br 102
(br 164
(br 174
(k 8 12 0x1565789f1473942d6bf8564af60ce10baaee1975dd7f07093e6ab4e0ab374708385830bf5ed470d6b3e055af26756d51c35ace8b35ad7f066d9d5b40d152cd7b3abd8674bf070868af6cea962f22f22759d66c1a22fd7b1c2d7bbe2e61ca5485994b5ec70b4ebb9fe30a1836b42acceb4a0dd6759b5b46b4d78d08dd66d9f19f061b5eb18bf9836b56b06e9bd6743843856d19d2f2cbb5a33ad08ce8336bcb3ad6ad21c25ec3b4ceb4232e385ad6bd770bcb4a35e0dd1a6d38e166c66c6eb92ceab2b781c28b96b65c77c768a90dd7259f0b7bc20f3285c956416ecd8e11af1522f25b8d58729ab31cb7c160729fe5bda728c7242a5c15d5970c296617565dc11c13921e63f8ed6bd7b5dd7d)
(br 186
(k 8 13 0x539fe618b50c332c1fe5dd7d27ceb04f98631ced1ca0c7ae6186b7ab21863556315908f5dc3cc6eb4e2e61babb93e2ee17d5dd6919d1aab1b1e2ee56c5dc48ac6bf8b1865ab2b7b2e5b84f8b595609f3b4c31e60bf3b432ce52a4179344f30d11772ece50b33b4b75ec30ede8c79872cc2de72a6217b07f32c8103a8923826e46e45b89b744791535a4b10f31bd3ac910c7aa62a62a6b49f56e421cd2ba254b3a09f3ac19215332c816c454d692f4382a9851ceb1cafc831ce51473ac4d8b76c454d692c5795b45ec478bb855a8e72821d9d17e08f704b196aa98bb8618e51e6578599312fc186186758f32d48f5f416ebb8c30d12c42ac3d4d11bad3829ceb02acc323cf52d42a63ac79b3a1aa54d791774c4cb5bcd3)
(br 180
(br 190
(k 8 12 0x50c988798e12d43749d6f413edeb4a6a45bc5dc988b7a865787085588f34c2f21f4e1275bd0c797f17f33abb892186abb561fe2ace50ab02b2ae0fa588388e11f11849d6f41c22c465ca9124abb5610834c34cb507d275bd04fa6210e2d44eb3af085fc724ceaee2485dda155dab155db0c79862ac5dcbd8b5177344f30ce9435dcdd07fb5233a50d310af1a62a56d0de9c91ab674af1a6153205875dce115304e96ebb9ca518798eb032d9d54d6d1431bd17f32d6d0d32ae50c2056d0e52a5b55dcbd)
(k 8 12 0x30caf385770359c230e4f85b858c812d670b5a1ba618dc8c308128c3ac70b6abb9fe17719d2f2d99c20bcb1efa820c69aee51b2ea982861c237427cad6b4813fc14e758ce9792fc7b4336bc8df99b675b9073196d6ade09b394674d09c26aa8e06aaf2dc8810bf18e0e7b3adc9feda8674810c7b3adcadebb8072b72b7b2ebc9830205bd5e4394b18cbb7a6fc384d56758f54d6d060caf36a7f8589ad5bc34c0b3234ff5ed6b0b78ff3ad710b1b2e1ca2cd6d54d85))
(k 6 8 0x55c36a5357b2e616b16b2ac5dd7b3fd875b418732d970b35b408d3fd6b5ed850c716e1591fe63af61fe1feb59c205f9feb687fb0a16b5b469b36468ac869ad61fe5aca3ada0ff5ad7d355a5))))
(br 166
(br 180
(br 169
(k 6 10 0xbb868b160cb34c072bb9c21a61fe3025f9c20629c25f8ff6358b0bf31e61c1865f8618ab23cd3645b317719118a384ff09719123c1024e93ec7b2e2ee1ad0a3345772fc33a548758e10e51546444fbb6d98c963d6d)
(br 190
(k 6 9 0xea96b0a92aec6afe2c6c7827d7f31e5881c21562049f76d7f31ecd863c6358762c3442ac589cab6b7e0f31d6395bd0eb27c2a4ff0729620f25ac27ceb1c25485fcb70709a25749f204c70799365742dce527577)
(k 8 14 0xf2bb8dd0599795fceb16b0c308127d7738463cc3875bbe2fe61db50c7bea77c1e454b6a46813ab9afe2e677c3843cb6a468b9861da92da1e5b50eb77c9f6b43745985f8b713e7581524f9d60a196e3c9ba13a2bce16d5770a92f20732343749f0bf1ba3addf20433a314dd0a93adb56e431ed4831ce10e11763cc8d6b41c2daaee15218a6e986b58548c798727cd6837475b1e35ec3986f69fe0bf9e6b58b989d1732ad8f0d9b5e2d676d7f0e119d5747293a0af3b6bf85797363cab66c73c6e415630cbf13ee796b63c2ac5ecf32d6bf83fd731b75ad876fc5d4729b71b336ec387095e18715e4f872af6dc96b02fc2fcf36755d0b73949d03aca96d43ac810eb1cade99105b8c337472af60b316e4096b384c75dd8b)))
(br 172
(k 8 14 0x2f67f99b0674ff3841febd96ebb84f815e23cd7be673df93c2c5861458c69972e49e15f4374a385ccb705fb3a70aee7faba1732f6c28344c516ec586898565c18f34c6916e1720c555cf327d9b05ec9b02a9da6293e31617e7f827caf63cb75dc0dd314a1027ced6141fec2aba48986ba8234691c231e3d21a461449285e1058c578e5124a1172e4817d6f4d3b1e4782cc4689b96ebb8d78b711a619fe0a19862dcdd08d384af0b71c21d62ee70b7e2ea274ed27c790bbb3a2f61d63084f9dac2834d855749163418b1a4ab16e08738463c1d63d8af3fcb75dc0f25687f8ceaba3162fc7fb0a489860ed1d609d084e16f41725e4245853157527d81)
(br 188
(k 7 12 0x30c2346184398f54cab1770b12a6ba8479161a65d42b58d17708b634bab6218a34d811753025c8ba9810d30ec5eca1b1a3c9a2798204322c791e2fcd328616270428e588329920dae0b02b69d603c93a4f8ff19f0a10ff65d77674314569c90ff18f5adb10d10e48d5bfa508ca1422759d1e58d0578c92b44eb02708e487f8876c450c699c92c454ce485acff16b44c2facfadad895616e142e4815669b1e47831cab1772dcff1e4e5)
(br 100
(k 7 12 0x54c8f2a423cf318b37461c3fd631632dc1531f43093e61c5cd635b40a9952c791e699d60dd0a92b4d4b1615a599c20a991e548479e63743725486458f1fe0bf2a4c36c419769c4f9523e9d6ba85cd770be9521d65cb022a6c28698698b3604b1b220ab1727a834d911ea614eb09d09d284dd7655d)
(k 8 13 0x1da6d41a675b0a08b62c6d5771633b4614eb63462ccb97b18b5b423c5ad7b0a9966153394d5b16b6aea0ab23c5dcb18cead6bd8698e53a615358daf65d8d644116146c3827c4598a644b6aea11e699e61560861e4c73b42eeba8a98ff2965981958522651d8b3ad811911916941cab581a6bb9a207fb2e3e9d6177314ed5c43ac5b4e516d3b46bcc59a2c8aea11a15e63c6d17519754c3d2cb9ea6159163409f3142dabe9162ee62ca99a6798a996d16e13a13a4f9860495fc2fc5513a639da07fac634c491715f41f49d3ac1221a852c4d966b684f8fa70b02d4846847aa619123c6a4ae90222c16ec08c08fa0e0adac091e08f5d4c0b52689e613e16d5d44e97e17e1811876fc798c3aeebe95327ccb0b70c511e3029893e639da098aea61ca193e2c60f65fd5d2dc7043825bae213e34c30ab196ec681362a56d27c58cb696ec0b7230a5c411a54b1a31613e52cb3605a93acb9)))))
(k 8 14 0xac8b7ad21c26bcb7afa0b491e5bcc317155c13e1ca57b1631e2f57d5658d1810e53543845e8bc959017ece8ab714810cb6e5693956f1591716040d339475adeb4b0a0579aa2acd30af162798244bbab21aa659ca0acb365c858ade75aeaa382ac7083956f32c7582acd305595e32ce509f3ad7551c152638ac9da11e0b15f4af34cf352c08739462863d6f65c17e63ce10e10d31c2ce96b65d7d08732e38432ce50c891e1c24fb1e070b1e1ca47b86376325ad2fd6d5a41693ad97075ae26981d654b5219d65d695f408726c27cb90b798f76c27c6397ab4831e4d97abc9d63b56d6041793856f0384bf31ed9827d8f0709863ad6f65d6905ac5ad772fcc7b660ed1d63956f31ecbab21d62de30a3958f5643acb881e4ab395790714a93ac708e55a56d63553)))
(br 114
(br 152
(br 186
(k 7 10 0xb1524a59762dc2c45e8296ce93a2965e8ab26c2f41425bcbd5242c44ea9a5b98e15252c2dcc704e8bb0b6afea59366a8b685d96eb799629a59c136664ab0bb3546948f67c2ecbf14d0d6acea388b8b75dd7f1770a4956b586959d0cb5b5475bcd3)
(br 198
(k 7 11 0x5096f0ad29a5b4a954c0b12fc694af2de16f5dcb727439c176a6ad6558588e10872a429a5b4a908752d7f0e48c488f67487156b7aa66985b94b14d2965580ab1fd7f16b2fca91632d6b7aa66585e8b796e0d31973125badeac82844d9fea58588b5af233a2dd59534322b68e105389b3fd4b0ab1a63856f54cc7)
(br 194
(k 6 11 0x17f04d9562dcc70ad0915b4d50588ab34c5b8b497a02dc559a646a92ce8ed01562dc792b458a9218f51ca9ad2b6ade31e6641e45a4b105e98e50a921b162d4d2ec2dc5bd530b5936558a98a68af15326cab32ca9)
(k 8 16 0xc5aee1570ad056af6f0ab2d2b221a631c55cbb5e42f4224d51675e4524bb0658912f458cad0bb912c48a9af2b7854ccb16f16f2cea9b12548a98498ab16e5d8a982a659b62df97f31e0609666a8a998e7f863d532a41fedf8a496e5db6e3163fc2ac6fcff5fd4b0698c719c1a631dc520418f8048b0d32dca70d319d1b1153674812b410e4797a5f8c78ce99131e40860b7265adeb4866d6f19f36eb58b7aa60b795a31ea1ab208f5bd472dc1916dc6ec59a9707864553153386a5bb60792b42f6a585bade60ab20e896932c790c72c454c6598229252ca99530284d832c3c91a60865854ccb234a96d5bf0a9ade0cb1e54b1530ab2f63bac89a62a665952b3b320bf2342441412f65b98e0ab5bccb1e41aadf86aad219635559224ad14d0b7156698234ab32ca96956d))))
(br 166
(k 8 13 0x2fe6396211e26e5f4bf39c0febf82cca923c5b4bf2ac0913a5a505657b5742242dce96949d0234549165982cc850598ab5b4a92fc116468b6a822f65b9766882f84dafe5045fc122b1a820a3176b985db0ebb96e639fe16931c34ce716b12216962d6d2ac0a92acb69a216e639fe07f344698c599b050ca12ec698d139cab085177574142345772ecb7564af0b71760c895e738274e75f434e152c8962a99a62a66585885ccc1afe2ba30e7f848afebb96e639d60549165987f0ab2bc166bf8af34c54ccb17f09b177062d5d2ac5bafe2fa538d616e16e5e57f2965993a0795e4ac9426382b5791b12842eeac96910ad28458951592855d1a531a17d575491532fa34ac5826cff2a65f4b35a4a92fce1)
(br 154
(k 8 13 0x196c49995b56f1790cb18ec495e2f22c5770b68c4ace579ce055aba5b59915d2dabca8e0548deadeb5956a48574bf1872ba2da538ad8aeada558ae9663522bab697e1792eaad8a5979574bb3445e4ae85eaa6639fe08f15a2ccd30bf32c2345b54705bd975b5532f417eb78bb09d16f54cd305b56f126a998e588548a3ace2de5255b2dceb01f4d0adacc810e2dd776642a56d524142165990beb920b6adea995d6c4690c70d318e5a85985bd7732c54cc7274795e4e1)
(br 160
(k 8 12 0x15d1871cc2ba0a4b72da5d9aa16e2da548bf0a90b69524582356d2fcb30156c5aba5b82d2399912ad6d2ecd10ab061c8b2b56d0b6ac65745cc13a55ade5dd592dcc70b798e2ba598bb058ada3a4162b69891a4152b6bd2398b695d6445a8a3831c69ad6558345431a6738d996319b5bcb70bf0b739c2dcc71472def48e615d31c18e50b32c88284ab05d9425b996ac95e0bb5b4122738ac95d51c13a11ebb96eb784385b4872c473aa66982ee3d9832dc5b55332c3fc5cc5cd6f30e0b6b0eb7b061760d35bc8f5dcb731ceb)
(br 182
(k 8 13 0x16f31261c5f43fcd5224de8638c198f0a90c73fd7f2ac6dcd297761c1fe2a4bf87fa8e5582ac7086a8c73fd6b61dc12cc1aa738699c23ac31e558eb3fd430449221622b418e588569a2de8152599a21525f8559764485f8f199b5ac63c59aeebd9fe30e0bb9a239b7a18f2ac599962ee0bb91a6a9cebda2605898e3983fcdd224659d61a205b9a2156658fa0b32fc5acab2a646952152136b48a597d0be91259b4a569c2ce8336a39535bc2babb9592dc09b2b45ead20792b5995f579)
(br 194
(k 6 8 0x1422a4696a43542dcc70c717716f51cd49a689831d772a67592207907f86e95e5b9425d833a469222f42bca157559)
(k 8 12 0x2fcff67c2dec482fcdf88b3fd9f2c6b585b97b2ae189274d28bc97b51c17e709fe1893fcc19730ff1d6cd96eb7ab22de1c27382ccd506abfa189675d11892f65a4b98752cdbf3fc28434cd50cb9feb985ecff19d385692dd7715d2a60d51d4354a116ebb8548b705bdd35dc89bd6488738a99d61fe4d8245772ddbd0ed1bad487f8ab0bd624274224bd34c2f46e832ca13ac13a374a117b244af2dd595d417e708708548384bf07331cab09b2ed6b6a41ce699a91872ba17e18e55ade70a260695742f43acb70ff1a5bd034ce71692dceb1691693543547d3fda90ff03d9fe2dd6f05997e32c438b72a42dc39c7fa9613a54ad21663542fce707d12a5baba70aee2ea2b415a1fe6a9ced282ec312b796e508cbaba1891aa7f8ab9ced2bc2050b82ba87f82b4ff35473b4ae486587907907fa861e4d12541c5184d10ed34a3c95a15631c2b5bd039caf2dcdd285995657d)))))))
(br 117
(br 96
(br 154
(k 8 12 0x2e83b27ab165b4b89920bf2de698b399616f33e5dcf50bd5b4c962432c1b44e86997733e5c84d99f5b4a917d2da64b3219f274b6833e7a93a5caf20c30438b72a58f0f316e5f8618b75bcd314b1672daa9996c68488b91992f21746e859d892f25eadaba860c2745cb16172b3a8e0b30b10f327dbf2fab6873831c9f3cd6752c3247f8bab1e18667410ec4ace33a10eb3af2b7aa62ea0c76bd7d0d31c117d30cc923c6bc2e5b905a9a631e6bcc96256755d81)
(k 8 11 0x13e5c9e61927fa965645b4274b6aeaa3804eafa635692a5890ceade17ac097d0b12fe186b7b1a6985e82f56f6f459cb78ccaae4285fcb79a61ce65b1a09b1526582b4548da214c916f34d815b55319916730ec485bccdb12a981ea54b322ae56d890cb9892a5535f454cb68478c76242ccb1972b885d834c615bd591670c35bc5bd710f3079b12d78b68acb2ecdaee2de0b92a5970cbaee2a46bcacbd6c48b798b5b5535741525f88f0bb8d8aa6b7b822fe08754cbbade2b6564b70adaee2625bd532a597061aee2dea9854cc926c5b82fc478adadebb8b385aadea99a6c48214b90c4ade35266d7f54d6d6053d))
(br 90
(br 174
(k 7 13 0x18165c605890d6b321bf604578d31676642ce4a8ed6bc1ce5782259d27469b4ac4aee18b6242ed7f0c5972c8834d97312cdae20c09665e4254a187d664549c20c32e46245c98e15e1776644d226709d22de5c44a8478cf89d27c57aee13e13d5c4af604c94d42a65a4548b932c1523a59d16f56cd35041422fe5baee28e1c565c6bd895dd6f0e117565c56d895f549)
(k 8 13 0x17731c2a6beb12548b715319213131cbd1472a652c9d34d4902a4cb62416f52c9d17a69a8202a454c9f1f57d324244bd4d40cb9522fe69aa651d7105bc26c548d36658956c1d4beaae0ff172adae22fe26261c2fae48f2624a902a42a59767422c618876256f0bb97131237afe6984f82ccc73fc1525997e70aa69e851cbba9619d19d5e56f18517abaaa607d3842ee59d3d056b826457d325574d58107fa9651c1a6ce8698b88a938459d8963410e62d895f55305eb0a17a54c898708bf99d65c6bcb7a86bbafaa485e8568bd6142f58d50569))
(br 84
(br 186
(k 7 15 0x29654cae94d69c2baa095329ac8851cbf09d14133a186aeade17abe9122a631c54d871310beb788f69c1412dc5893a3d444c6e581262226a097ac89a60bd13a5f83e83eafa4d8a694201b5773524c42f4f55249aafa0f55255d063c9d5f45dcff2a6a6ba61313721975fc7fb52a6b4e16d4d43d44ea9ac899216230217d0fe27c7d274c90c4ace176a08a98a152451d312f4cb)
(k 8 13 0x2a6135685991862ce1c2cc99626a0bb953604c73a41a54f4a0aeec48bb97d524030d5b5dd493844d4254e118926ac0992cc93a1962ee19670d9d0b7254469c23be2ee3162dcbeb02e49920c91c2bb8624e11c92e264b1629a6245dd495f5ab0e90a39771fcb899229270b325782ee54d973121067098e0adaee54ce116f2f4cb0638ff30c535772a664ac616719279859cd78bbb7ec58725775f4af1811c22ce5e97e30269cbb9470752faa98bb9472bc2ce5e8469c25fafe17e0e9525972261772dc8f5bcd30cc8ccafaa585e87086bd676258d197087316c4afa192b6aa606597a3256d51c2ee10aa9ada2eeae813e5b4c90e704965ce15dc15754c27577384891312f57d52431c18e5d97aa0874830d7d0c184697d5dcaf17761cff0cb0d318d61cbf54c1862dc9502dd772a67493a639c215326ce985dcff50c3fa2e91362cc953569))
(k 8 14 0x639c2286524b48d32f42540ea59c5d05b97a449a65c8664cb8ce9a6176a1ab228e65c2dcd3286a480cd97720599564c096e7480b75648934c2922c814230ab2449965e816e3f95b34c1472a65e8fe1812f55b1da659722de2bc5bc2a6598159724f8af32c5bc5bd7716f0e90748f660d97074a7ac0aee7f84faa66382ee37ade12a57856d7727cc33844d42e8a38e12864f8d899915319753459d35604135604bd0baaee4fbbe3f8a48c48921472dc3169a9720b7524e1664624645356049516f3fa1c22e854d8926a3bab66485e85eaa65d41864a86997a36219221cc5b12a9afa1ba1a65e8674da97ac685eabaa086741c25bb5abb8a58b75d408716e2de5fce165c5bd435dd7d524204cb8d304a96e2458b15950c31c62ca99a6748cb8d3286648a986492a5243fc6445f5975fd5d3854d5a49d))))
(br 174
(br 87
(k 8 12 0x65cbcb3617a79aee156385170384a92de8b97762c32eab97f0a0ad6bb8558cd8bf30c5dcf35bc44c39d590cda7a7745f9c2c5b7e0b539c31c5987096a1ea1727095209d3d45ace117773c3cdab6fd8b0ab11738479ade3a845d6f17718b332b5bbe15918b5ad3d0ccb3e3220dd5ac5a9917fd8b504ab18b0b51911692d58b0a96654105dce1624cc84eab29eb3ab3859d991670b6a82a397762c5dc79afe14733a2455905eab2798a381aaceb361c5773856f2dc39c3483549b1ba5585dd492d41567a8e12a57d)
(br 95
(k 5 6 0x8f09d6642a4ac9863a411a548269491491522e53d2d4e1)
(br 183
(k 8 10 0x488a9199564c302d5492ac0b523c910b7116ac9862c6564b93a43541965fcbd192a98bb97f192798348cf98b50444c2fea090ea3889845b1617c1d42f8cca2647ad62b2a995614e0b927421c22952cc89e9792cebf8274b914e3785a4649121826649d0c11565a91e619ea062d575acc31575dc5dd530458b916b2eed288b8b5b7e2dd9b6242a464ae2061274624a96453d14708b2fab5856d7d5dc2b2b58618b72d25f57717c2ee5a8558b72747f524e1)
(k 8 12 0x18209a9164eace332559770b59aa3164986a82d89362cab51c14744cab18674833262d3d3042acbe96a18211a2acb544c69c62c5f2fa05a99150567664504204cd8ab44caca965c8c339c2ac4e822d8b05c8a916a55ace2fabb9ea13a2fabb986798cc851cb762c7983246a8638c5b4e18b5ac75553624ab1d4186bb96314d62d7d1890b59776253d0c5b12172cca82b39ea2fa16e30d770ce95b1672ac53b6e316186a694931d6b0d551ce10b19721793cc2cc5f57954cf50932ee2346245dd3554c54c9117717216e525992fa2ee1d553274e11fd7f))))
(br 96
(k 7 10 0x4486f5bc73852c8f44c10e24c2e4ad66432c44b1214b2dea9af2296186ab8c8861ade37e13665afea98bb8bba9616f59d535e5813d45d455851ca995616954cc35bc28ebaafe39c302a98244c71fc08754ca92fcf34c417218615243b3e478988b7ab279822589089152be85eab27a85bc8f17a18e4985a85483cad6c782a46f5fcab0b90b90722cebf8de23cc31311722c42e42da5656f1bcc33cc0a96445a99f23ce76053d)
(br 90
(k 8 15 0x2261862045e855d6f1760c35dcc782eec38ab5aca9b5e478b35f4f552458c52452c8133a189224bd3d5410a493a2922fa2dea0ad617aa39ea2fa73a6216f074adea9b0a2de52c1863a430ce15bd536342dea9873a96be85d8bd073a623d5850910e74c58d5042ec5e874822cf5262568bd6142de2a45bd1309d1532fea58a95dce117f1ce54c1865e8875dcf55f5495a45d4c68c68a9afa5d4f50bea962bce717107995e674bfaee2ee2e2cc838479ade63d7d56c15229c11e54b22b5861830ca918ecc8d29895bcbeaeeab81d27085f4a93d45c4ab99d65c38410e549eac4ade1ce1870a92d65591e7a85f9c2c784c4ce9b33127a82fca92e270afea9a7a19f52c09d1f5570bf8fe2fc6757954ce14d581)
(k 8 12 0x3d46e8a095925c5fcac8b59b517b665492ec2ee9895906b53151cbbafea583a43a43c9c2cc84497a2626645ea82c685e8a59e61995bce1017a309127a8336988c399d5dd6f385495f42043854953454c54c738a99c2b68b787985596f5c54b1670f55bd5363454c5bcbfa96be85bcbb9535b44c4738d289d3d42743e96d03e93abb9c2bea920bd4c4738c69d2a08619770f31ea2d65dce162c3857d0c89ea4783849d070bd22f6384c71130c311a7a8e12ad8b0f505693a70afa57810ea99c25fa9a1672f4505912f62fa296352a698a11e17d224af17d2fcbd4c42925045dcb18b79a95acb14c45058d17b15311c1f489534e905ba9a13a34e62a2609d2e59f1d32fa6445245f54d5ecaf39c51c1563244e8312b5a625eafaa48c89812ee30c316d483eafa57854d8f1530d11b5910b92248f534f55d4a9))))))))
(br 133
(br 102
(br 162
(br 87
(br 172
(k 8 13 0x32c698638d32040d9704b49aa34d5d09d1962f22d6bd88934c2f2224cb364f904095a18131e5c82ac224d32e58b1f45dd433cc23431ee095a08d12ed798b16f2d69b84f9a318eb98fa081274448d631a31c5ecd50ceae64f94231ea19de0bcae6da8ad1730b8b6a7058b0855e56b0c350c224224134f920473c65cb18922d62eecb912aeb3a708c88ba8124a1049225c903e90222569182ce86a8d31960fa33a50b465dc5acc75cc2b46a8b70890ad124b49a632e2ec5e5751735accb63ce5)
(k 8 13 0x2da16d384728c08bf31e698989e6bb84c5ad2dab98bb9731792dac7aea32eb58124ef0810c135434c75c43996b99f23561deba9520ab32c5bcd33959d06fd7361c176ce8409bf5f45baee1a3181645770650fa0ef6b59d03e9dedcae6a38cb9870b90e551c61cbb9360c3b5a39569205bf05e5772045e43cd8b1975dd4767d6d1370f09756bcf98c0b3ebb82c46cb0230e19d61d435a5ad098b2e5b46bccfaf2bd8ba85ecb71736fd875c56b5342d2d686987c8e15f4152be8bbad2a68c78c79aa1796c4a69c2b89020c7ae2534ef14d394b70f91af18b63d692f20c39de2d267ce163d715ad6303bb021e616ec09b229a5dc1527a8b79775cd7d0e51973bcb7181177675475e465c0ce9c259b7ebb80f351d9d2045a862d9d5ad6f5a55d))
(br 79
(k 7 11 0x54c8515a17367d4d05cd7159ca99160c7b62b885ccc0ad2a68d998b54c5c45cd4d2a645b0e1de0a931c618ed15915930cef3d4564b3876a261ba2b24c42a5793bc7932c18e408a91712b232cf915933e2a65c58f3ccd95d428e574a9b0228e2a61dea389a0e10873bccb1b240ad22f618633acfae631e2f65ccf95d55927428eae81fd7356432d530dcace284186509522e62e2baab2768658f3374c1)
(br 95
(k 6 11 0x3847698e2f27784096d0b68da204890812e4548152699e618758c609de15258ce15e41592748118e2a56732c5641635ad590632d6bc85cc8b30cef0534b9194ed1870b5ab25e563384a11631861460ba31c8b384d9)
(k 8 14 0x63cd30b8959284c306d0ab3e45483ccb91522ac8132c3d458ca10699632d65cd9f0e51673e459cb9af2d387282057970cbab2e6590e0f31726c8698ed06996325cf903991a274e532cb7072af61dc1eaac95a2e415361c9732c1721aad4afa1caac96b284c70564a98b131c28e564ab34cf50ba8c756573179302574675690b1ace605711911da5f553087176604baab21a6b59963fade2f229c58cb10b59625d826d6317b2c6a689b8b4b0eb58b5853906ac98618e10e29cc308b18e2d65c4bb215730c31623945a4ac8c084eab2ceae62e228eb485c569645310a918726c10ed798728c0f26a8b196e4baf2658a69810b5986d486a858d712c4b909718e18e7085f4b5ac6588574b1afa5acc35e43846a82d69b863ae6ae97130d59284ef))))
(k 8 12 0xed05c9796056d0d31e6ba83d465cd509b3bd755642f417a44b3a35a614f50f31ea5b5c30bb97a614f10ef0ef6156f035470a260fe5bd7732c3bc17e69aee5e8152559a637e5fc22cd53cc102cea033bc5c4e12bd7d5a45f4b78c38578c7976b58c398f5c5630f518d63d590ac95e798778af0a113e2e257ab261a861a11872c6dc9965e4196c2ab20ed0ed5ccb90b99f218e5483b5732e56b057aeeacb1a0579aa7aaea0af5f47a8f10a10a15c4ed0b906395217e16ec3972b585485885796e5cac677b02a6833a63c63ad65f8b6ade61c27c54816454b3ac28698d696b18e7797a08161431ed6afa2de63c28e60881112d6b3a2c630e63d855accb5a41a67a8be869ad63b4bd17f31e0871e5631696b4106bb834c5fafe5bcc7ac6b5996c68b88b699206497a3d56f0f32fcd3027ccb61c2f44f8c92fcef60553))
(br 108
(br 162
(br 95
(k 7 13 0x186ae8374c33a413aac85cd47045ae6ac9221471bc27446aee579ce03788121451c2cc459ce6045d57416f285592a62bad68578579592a6459ce469c21661ce1a6664b19c22ee618316bb96f5a4a989aae862d5d04a9aa15214265902ce8579590af5e42ed6d177574e72345a45c8bb95e1727493a3756b0dd5d40dd30ce91770470bbaba2357b2bce70a90c09d562cbc8be18161c8b04aaba12a5483788b214a13854d)
(br 79
(k 7 9 0x5cd8728e187534a38b9ab23165e4152c5aeaa985d46755930d676bc5cc51d5d1b33425c4a3ace05c9cebd86e86e986b982359d59d5967c214608186b3ada1865c45d9baba86945d986196a385e5670f10dd2ed7356426d536758f)
(br 87
(k 8 15 0xb7ad6b18b78b7aee2dea38c15a4292254254d569412a61850996b7ab20b4ade2d2c0ad61d22ee3a44bab20e95a41ca248e90619c232cd50e90f46447312eacade2d61465a5596059d2741ce3ccb50e5171354b900bb5ac81355a51435bc8d5b4034dcf62dbf0b766d6f28206f1e6b7a8e102302a38c599b0e79f35cdbf0724735cd9f5657728631633a62c302ceae6695770b9aeecf818ecb99d5ec384b49c762d6f5ad5d02cc2dce96457b0bdb226058b0378a91cea3b2e16d6945ad8161c65cc88b4971322d28ceaba605770a907d3da5d81f2bbad2d284e8a9605af0a9171694c0851ccb68c4d8c58b5b0e798b88674d297633aaeab26057767d4d)
(k 8 12 0x1aa0174b197563cdd564c3012a6194605d30ca12eaac845ad6638274f91522e4b702e4cb35432e5d58f30c3841772cd971c23025dcc3564ba830ca1019ce1274b35acc70ce8c232e604ba84e8610ee2356b734394b92dc6f0695672ee6a85c9e616d2e459cb58b6972599ce17105c9a6b595959c66c598950d35ad7730c0899662d45c9a604e9ea5998e6a8b70b593a13ab488d0b309d31c231a716b34ecb8b884aab2c898178c2bac89811dcc35bc0b492a618bb3d44d8598b712e1771e661ade0f925c549770b595930d6f5a45bd75061ade5d43e5816b49d0b316e1672925c4f130c2dcf30b939d6d63c8f))))
(br 160
(k 8 14 0xd287cad270b160b915ecf8644bf61c3843845cb221e262d695fd6308f15e27c2bc59cc313e2ce51c136578bf17f2de63ad670b162ce14762ccf95e1734dc62d472fc05b93a6986656b31d8b5fd131910c5142bf8cf96f6845bac602de61b224a9d2059dcf2fccfb162cec1b3a2de2de2dee6b922ce2cedf8b3b3eceb12acaba2ce5246f55d0f306930c18759d8b27cf50c30c33d434a5e9712e5630629b33742ba62833e29b4a4eb3aacaea0c315d67c15e7985bd5d30c574a996727d8b3d46246e8268a119f254254509ba2d26648d0b392e37e316cfaba3c49d675596142baa996f1871875bc8b07a9e21c2a986ccb90b918e708af5a41e24f8e161c3856f6fc61cd28bf98e5bcb708f17e17e17e489661e239ccf8bf1875bc970b91c230c9f59d6d)
(br 184
(k 6 8 0x9b84dded534b68ac8bd0f15b5130f1051b3eac8b1846ab2c285eaea1bf0b196ad49e2b698617b2c6d29811815b4e1)
(k 8 15 0x12627c2f434d9f0bd5bd1309f38433e4785d8e127c18e4dcaf179286b686b4b6a263d5850f5b307318e11a1cc44ade16e17eb59af14d5a43c56d0b1aba3546e8418ae9423746a92211613e7891a16f28c234f12755930c11ac284dc5dcf12fc28e9bb3e0912f43a4c35bd5d046ab228eb48b7b36b6a2615969415e4eb020a131c11a5097e2c6565a51812eeb4aba0b59aa5a4b55b4e116f09f384530449220fa1cc2dc892742ded0866d6b6242dce9ab22b2c2873ada898274b304e966b78354d307531c4d8cb2bc2a4bf3843d6741596958917f1535dd690312312d4ade67d6b44c32e5fcd4ad65cd6306849144c7a8284b306fd6b342eb8ccad217e35a102d0adecdb3a70aee0af67c2eece97e1d23360a330d89306ceadeacaba22618609b89d1cc46b4a26eae95eac83a6ae94d2ccf561495))))
(br 114
(br 112
(k 8 12 0x15d5ac5c82da42937524d10870b51cc0cf8d259aba5783f85495d2bc1522eeae95ea49a27381565982eea48c5aae4394e2922922cd5d1fd7f05995214d344354b3574af0574af5cc2f2b58a3ae61aa2b59d5142ac2ac5795a04e89e3f84685ad77274af2cd495bcd30214ad17229c674b39690b92daa084296b5247f5fc21458c4295a16b2840de50ac6549de0cc8a4afab58850a2ad65482681a4d51492e6a2ad6ae942147564524a69452a45155d2ccaf16b0ab332ac854daf2d2bb84e8ac956ae85f4ad5b42f2ac95d2daa082b5790cbaf2d88d68a995965d9d17d1421af285795ad455bccb1592820912c6bfa9217f5cc6942c56d524851570525772aedf95e2822c62fa5ad775257f5741965cd45089ad669c5ad770b59ab03837edeab20a11664ead6f485dcab54d495bcc7)
(br 92
(k 8 12 0xb705790a3c4e70478af39c5b8ab34c6382e6509de2bc5cc5b8ab5bccb5640c291e15e31e47b16ab863d570e7196a6ac6b4834c77862d770d52ecaf39c12639cd31de0d52ecaf55c049b66ab82acbb2bcd3196c7ab29e83b5730b68e6738c89a61da638568c796f6242ecb7aea6582dd730af39c17a478f90c79ce2ea5e8ba1ce5a9a616d1e22ec634b6adeb998e18d2dabc83b57518f5b56718d17f534a132d635042543e97b0565732bd6f02a48f39c31e2b2f69762b22d2645735bcaf34c2845796f31c2fa0931f57903eaf2509de2bc5b4304ed0b763c31eba9a75cd6f32d45)
(br 87
(k 8 13 0xab34c6397d5342d6ab8b58bfa9ab4a7a15d3445f41f25f5471a95ad6f34c3445084d56f2accb0aeaae0588deb5ade63a9207d5a4b18cb0449521626a8cb0a919618f5ad497b4bb02dcad5e40926aafa0d52343557d0748a934c1cc54996a3ad22d60cb2dd4158d6f07485accb2a4b70a498e28e1776756f32cab0c11d22fa3a569024b42a49aaaea8a044b16354d31792ee6fc5dd7b31c354559960509566582857731c731470e70d31492e66387a18b34a9e9496a5772ae09b9165f4d10559a26985e45095665b3e1472dc3469b9aa77aba28a20468817717b63c812dcad1a2698285451451a26a9965d85757b196063b2ece8732f614265a8a1a201cd49674a131c32e182e18a0b125099655865855a6a2e615a698c709d14265a8a1a21ccbd8cb524b75bd59)
(k 8 13 0x18e051d7d1533866bd8f16361c7d179284ef32c29a0b332c574abb129eafe1960ab5642ac2ac7f0ab16b5a451cb5ab243996a283485997a16a558588b50ab3442ac6ec6f2cc8706997a0fa5ccab06997a30a5ccab1791422f856838846b52508de4399600e6f4ad6598de3d24d4ab0ad0de1169a96216b1fcbd31d495bc0e62ac5acb35242ee5582ccbc9595145ad4922c42b1e16a16963cb795629a2d55703eaba0a9514a4842ab215d5dc2356b2cecf966738a497a6981bd491622f4c723d13))))
(br 105
(br 87
(br 162
(br 112
(k 7 11 0x2f263cbe827559674234e08b95ac1d24e8564bc9aa3a81465993a2d57d5740d52cc8d0c59495ac1241d2c7ad2ce93a0d51d42ccb7afaae82cc7493ac089e1020e92623782babb96f1bc49baa2f87546b1d405cad2b785cb024e8c0a9a7c90a17d58c3a55d14717d58c504a3abace84e85a49d262428b195a1f274ad62d62d6c0837e5f8395ac2d2b58f90a75f4815dc5c4674c8ad21c35a4f90a75f547534a9)
(k 8 13 0xa68215692d4316a38a69595dc4b8525775741723e833ab496a47ade6a8574b30b914734a4b82047d1665d859ababd81e55d2d4e701f44e8f22456909d32c0924084a8f22457b0429aa1124797217513c16b2de469f24296a7a85bcb195927431eb5a7a16b61d4d0bb8645692a54d04e9762ee42ab2df89e84ead212a5881764884a952a685656b4f45bc604b11692ac9d5ec4483022793a5a9f2058a92c782e25addf322c7ac619d6fc2d65649d15ac7ade0b165cbc85a5df12a75456474d8f65cc5af60b167489322bb8be16a2ee5d80faa69915a42f6bbaba5484b82b49113a5d824d632a58f0b18a4ad65649d0548ee2e4ad09516a3225a4a95756f2dce9))
(k 8 13 0x7098eda89eb322b2534a0b162ae51c58cacb1e4b8a089315939c1565259914162ce92ec5245248505ea7a1c263d495f430a2f53d62d8117d28231e1c2bea92b78be87a8ee282b189aaae171156c58738f55f54d16f19d2eabe83a47a84e8558ce70b161c2be85c87092aaba7a0b5b1618eb19c2a084f5992de0ab3d470afaa4ad2548b195705fcc7ac6a08638d55256907ab82282b187a93555c5f4a089886a99d19d1857d0851566756d525695bc2fa4d5570f506109ebe867461070b3ab793a1e62da5f4e131c214ab525812d410acf870afe4f41567a8648d54f45fc3d470b7ea0b161aa4d4a08ac941292798354b328270ade1ce3845e81c2ceb522b22b2b4a7a6a85e8538e93849d0d11ea3a4214749c2548be089afe09d5656f3a4b70f50f52f22cd495f55d))
(br 95
(k 8 13 0x2f6a485a45d2f42da5348509d52465820451c692924e8c89525e90e1960488692756952405ec695a4b3524b10bda925ea260ba16d2fa98a8e02eb2298aa60b25897213a2822faa497a16b174116568bd644449266182d2a997a2eea48a490e16d16b2b2b393132c2eea997a5c84a8a91492f4c33cc0b9514b10ef95322c21c5c86048b30d7324c13a2d48706930d493a42b4e182e4ad1775246305ccb92de56ad608b2c5810b59812142926aaba48860462c63ad6a281a4810c75741eb2fab5902a2a9208120ccb2a416b1bc810d509243816721d6b5142b4b683a56b575492145b45ad450b5a92ae821d45604932d4e1)
(br 71
(br 183
(k 8 14 0x5685b8ba84690ece9d20892b42d6d384396a74a2615a192d388905685695d2d4e91dcc31412923ccbd0448608773a4c30e90e930d4955c2fa4382fabbad2a98ab95901af63464ab2c8aae54cc103258937a19f31651b22ab953575350ad0f12ba0c93c5bd224575a70870ab01dcab5d48751c2556b2d5490b916926a5642a6608b917c07751cb521cab0ac9693045c87c96a6183e5310b5ad2238238ba8a9afa98912153524bcb4e6aa8a05a862aba4395605ab92438c7ac65e869cf109528a4e83796b2d4c3504f5)
(br 199
(k 8 13 0x1593c4182ab9534f43c54105d9aa0b4ace54cab305450f11810c15642a5574f41122d5b35242342cc5d9aaa284f43c54928ade83053d28ac886ebb8a99591a95241525a822cbb355450b517aa0ac60ab5142a655a7a2c62acbb13d292504bd17c17ad285eb021672aca2952169504a29571a716aa49d20bd504a28b59a92faa49e218b0f1192305594f43525f4f116aa48b485e9e2a0846867cc5ace5582ce599e22ecd5514f544c54c1e2acaae0c098232278ad6302a9814db30c89e24a86a8b192660aae9e82d56916311278a820f967c24c69cba95612e6a9ea39e25412a27b3e32254c1756325ce7514b90645813d42fa518bd3c43c458cbb889304498604c116a3a478aae9e816a7a8f158d410892ee09d2ec2e49713535e4585a4bb255671990ac9764aac630204a9ea5d8f15acb1926a282ed451e216a3c55706f58c16a3a4bb0893c577524c3)
(k 8 14 0x2f20c20ea89aba3a633ac8ab21f221c98873a261ea44c8d0f502a59124d812e56b0c30a92b219116a54a8a5c83025e56b514515591750b5172a28628b557541191372156898468b69723523e5ab21d473d42baa087a9411754c5472f45f45d5310c12ba9e8b197515933244d5d50422c548468872cc0f521c499525a8664b313d33225ca91710799e2be92a5ca8a73ace0a953430d450a291a37a192c8a7a1f834a448a2b22ac8c89db0b97ad6b2c62da2f2ae85e5d3322acb362d8ae898a8e1aa26a61a9ad586ac3c53551cbd078a7a69c74cd789eafa118a28f10f127abe8b6078afaaeb56a48515ab05aa8a46821cc117a2d53d13d0a908c2f89114d2b243a622fa4c42cd4d2922ba2fa3ea7a8984f55929a1971e24a8a9514b939d770f105189317a7898632210ec0831ab6959644f11ab17d28d5d3d4322788648c3574575890738649ea5eb029e8448b50b544c3c4c352557)))
(br 183
(br 47
(k 8 14 0xcb5645dd7d0b90609721ea4e8304b925c274c898e6183045e90e3325caa69a8748ae97d0d61a2bc8e90ad3d42b4c305dd7d2b5313c43be74878874a2630c574e16749d13102b57d5e4f515d2f6748ae9c254a9213131a2a56902b4f56145658d05c91217a4c458cb932d6d3c41567aabaa082b4baab212a2b43e82b44705dab24aace0a98a311cad5e45f456a627a86e86946b0e14c41a75f4f51c2bc95a3025ec1c256af212e2dd973a54904b91708ebc82744722eb38354f516b3853132d45)
(br 63
(k 8 11 0xbd1d25c8514a33842f49a87359b15905c902a3ae628e32cb15142d658832d7d2f42eaa38a397a7a81a4b13a416b2d55d3854944c0ae7a8b48b598154d3107991a2ac3845e5cd0beaa698996a28748f50a33840bd28cf512c2cc3e6d7af60ad3eece97568c2bae096966d13525770ba95d524575410a3070996588b7515630cb1a22e42e4b10a99494c4bd0a396255c2d5493a47980da598215472d4524a08bb344234b92ac28ea494115d179305352f4f515d0ae97d524b50f51961ea32c4f0cb2154538487)
(k 8 12 0x789963d40ab5dc439eaa98574f502ac873d5530ac84b87661aae9a8ac82d6459861691c2599aa15930cab0a91720c1564644bead24a90e1312240b921cab186c892e7a84b9770b5a62b184b8989122c48732d450e104a96b30c30c9702756b2d45c90e7a82d4f50acada575c70e158ccb5043841c24e88b5ac619631752d20d56bda905a8e12746a4955f5771470cb58c224c325c1ba6196e16a1c22d42dc833a42a40a95ace12d4b30f10f52d4cb21d49)))
(k 8 15 0xa99ea0c5967574f5177524950b39ea4886a8a49c20753d4952cc2ae8985897230c79808512a2399154cc93d429a4285f5492825495d384a30f50b91ea035952b495d385630c5aba13555ca6972374c324c11212a649ea16b3027ab1618118b0d6548316b598eae9c22a62a6c3a622f87a8b98b58c53d55d0ae9c222549044a924d55730ca70cb2925b82d67a85acf52c6a085495d0f53c54d0cb1812e41e2c69811912faae9eaa98788c305596a7a8574d515670a92db8a69530604c33d5350e19c230d4955c8706dd992146642e5750e92ec2a69e9350f51c2a4b025a8605530b90f554d311534f4c10cc9531495f4f50a09492d41663a967274e15742ac302a997a17a4885c8605532925e90e1a22e4344570c16a42042b859d35102bb8be172292504d121c5a4504b90ad524bd0a493d0b32ce9aaee649ea05f5735345a42ba65a82a39560cb504b144cf11fd7f)))))
(br 104
(k 8 12 0x30e64804f92a44982ae845a9ac495918101d4ed0abb1a46982ac97229a0c155ca6ada0ab91a60ab26181563c99616718e4586755d6649f18716b1695cc8b0a358cbf0c38b1b3a0b5225895b416f22cceb12ae85fd69534f50a68f210a2f47a9162d22b4286c4b1a116a6ac65c83d48b07ab32ae8ccab218e2fc548c695ab1986a086383557d66439c639160a91467786391eb186ad7d33a2ba1162f57d5e4332be88b2cd1317b2ba2f65a58f0a30a35a56f0d2aae57445b561560d56a445ada15abeb3215d2a56330d49)
(br 106
(br 162
(k 7 13 0x6d3041365a99613609b0d2b4b0e6385242257124c5cc61d6b1592e2309ab1591220de97b65d5922c8d2841962f2564a15c458d492b4539860c75acc5830d790b388b2cce71775259f030d676ac1ceb49593045f4d78bb58d8f23c58cac83058f30eb4862c196b49495f53121c5a458d590a4ada989221422444b82d4930b88c22929e942459860b6ac6a48c798732c9b2fc30c478ac92e2f2304c3b820c73d553012aae9ea609875a56f)
(k 8 14 0x574c315d2ae0bd55cae94d3d43d4ab9632e2534c35a416b63cbf0c71de7a805d2848b63c22cbf0a715a77986ac8558b318e18eb78c7977034966244b6ad25f832cc70c75bc2cc6391e0b115a638a73bcf50be94d1a42aeb6ae20915b4ac8235592ad9905f8acb5e5085a49d1a4356d29695c56330d4907556919d66559027425c4e8b52f56954c67463c63d9d4f55909d065ac6d685a8bd15a0ef2043493acea92c28618bba8e33209b2d4638a72de17a17a4397eb4aa62d21de0e454ca10450810a62acb52259952458cde81966949d19f50c59665595f430461c608be30e0c7936a9ac63057d0cb0bf6ac32d8f59c6b4c49490691532e644b7a16b5257b0778ab1d131224a920ab524892d48b5b427467c34a5faee34abfac61d25e58753531))
(br 115
(k 8 14 0x27c2a64fb1211e1821162c93eac8c4811ac69821825349d564b9059b5663c634244b52fc1692b245ae617322d6727c1e4458bb0ab1691a48f0274c3ad23493e7a85d88f13e5ca820e22d6458b1823449ac6c697615963c1cca71564782a6bb96721c2d4912fc30ea6837a8e0e62ce43aa64fa6215967c5f85eaee08d18f0b4aa61536a467d7d58d8724c282c383a97d55c9710e77861c2f2ab82ae2192eb3b1e17a15959d3d0972359f17c1af08d6721c9f3d409d0ce5084090e5f8514a0ace15767c2b2b995763c671570a0aced792e4fa2608d04e8be1fc1c754c67d6361c7324c6cc5f4c7ac655c9710e778548549765f84e82c92e1571572a630eb3b1e4b83e855d8d1e64bb3e2f8b38b395716767c9744c67c4f55721c9f2e4cb)
(k 8 13 0x6156331c2e6b59672a62826245ca263fafe0b1b5e518c38c11024b8c70bd0b18989725e92e31c5f1590cca9289821cc118e2f4b91fd6f02c6c0a92508a3953163525310b19872ee4d98e192284262a490e13a4d9025f8b996705084bace3c84c4b392e2ec4c41e41f4bb59d9f17c2ae106b38f2439721813043c95726c2ae4b8a3097146b6860a8a15928a55c976041821825b55725c518f2618282d792e0b395a3cb3227a2b2a29822ba59c9d44c9f04c49b0b92ecef0498bb1669e95d30ce9))))))))
(br 137
(br 154
(br 114
(br 196
(k 7 11 0x5e8438bd32cb914b14d2c4c7056d4d0cf95ea5972738a48b117e0adb0e498b339c2f2348ad962639fe07d2bc11abca922fc34a5757729211a1ccc38af52ce705498f23c2d6b797d08f52cbd017adead6b7a922960b391e5c9ce5acaf34c2bc39229648a9ab985ad6f14b0b35bd77524c705f97f0b5a92b78e6292534a90bbade2bd4b32cab)
(k 8 14 0xbbab61452a42ad6f5ac1ce31c0b13fcc728417731cff6755b0e70ba8a295a55adeb5afa17a31c14d5f5c12cc152b587387faeea5b3ab6838463cbd5dc00f650966b797ecd80a1274c72f5773fc2e434a63d6f32c1fc284ba97e5ac15e69b1ecd831a3498e14232c74466c32ca1665495bc0a1665492fc19d665b717634ab7b1ebb9560c11661a52ba5097ebb96713d1996dd8f39d5906597a29a52c17ace97331cb107097e09b2f42f577049ab65898e7f85f85e85bcb11772f48734c16f5dce117a65a8e15e5245247097e0b697d5bd490b92f45ac23458a8e2d65a95e698a485345ad455cca496216a0d2ab6508bf5cc665495dcc703f8af3e429a52cc7afe1b1524c7ade2925faee6595615d5340c5b6e5482a4b314d2e59f23c2ea534b92bcd301fc51c6724c4688b15d0d6538b33fc2da5495d2fc1622a54d0a91f4af3442b2574e798f2fccb39d79))
(br 117
(k 7 11 0x574ac8608ae93abe8b38acb022ceba82facfaeeae97215e61c56c2bd6763d4500cb2a54d5156d0739a62e216f3057932c09f6acbca8a2e5810b78ee181515ab0af0c927cb95d56718b19918b15267d7927430267d752e42f2ceadeaea8e0d5ace0b96042e55d62d4705758b15d5f45d5cf5dcbf0be93a2e415eb385496751d4563cb7)
(k 8 12 0x61ade7aab208f0e3adead9ea45c2ce559cea5839c8f16d52c1ce9eab22960ad5ad490b6a962fa5b54939cb560429216e30c5a95e748e08b914d292c08b5854b4a28ec0b1e1671725a95e73aea17f2dc2acaf16706090a1793e4a95ac2ec6756f06f15e5485656f152b59867a8152b395928e1a52a4b7ad657861a927482d656d870bc9560b92ac5e48d69417255b02b38b59710c10852e5810cc97229c4e952c791e2ce23410a2a56b2e4af39d450a08a09895ac0febf8624752fab7aee558bf8305895bc5bd7730c2d6b38c317f2dc16e57ae6748bb8cc9792de7a8bb96f0ccaee5bc9d32ce10468b92ac23434ad618b2ac604c597d5ad6717d5dc2fab98d497d5ac18c6bcab18b17d67cd7ad6a38748b5847b3ec597d59caf39d5d)))
(br 160
(br 108
(br 95
(k 7 10 0xc50c516d26c5745a97a0ea18963c63d7309b5ac8b30cf10c797f2e217162c9baee60cb73ac2e427adfada0f630e3981545b4a2952c7856da561c8b2dc2da398b496a629ce15215208d355a55b45aca38599a60b5b16a39162ee5ac314ff1b72dd63574e1)
(br 87
(k 7 12 0xc315d09d142ac84da8a5bb4a16e32c574b565c2d463854a8ab68758ae9370a116e7f9ce1d60b7574e7125890c316e13613a5bb7a16e2f4b50619a632232ca907d0c72f4284549ba5b86a0b6b2232ca90ac9866985c8dd17618b374ff1452dabf96e24aea0a93742d4c897a169565850d3039991675591710e62d4b95741526182a4dd065c815749d2dd453a42ceae8c496d16d6f473069a96574b5046a2e30c4f4f932cd5)
(k 8 11 0x1860a915d384c331c58c58cad8cb8dd2daa282c66ea8ae49521a628ab3834cf91d6b1816b2859d5149eab6d2869834cb8a8e60c97058d6b384c7574b708b05b4ae9267098e08b29cbb030ead9165b49b0b6ab62ee4dc4eaba548c530c274116d2863ac62755d16d173106ae9c215d16331d972da6e84b8428dd0d11bab18c3ab6459ce5b9fe16b0c512abb98617739cb70598a38bbad62ba5398a0dc82daee4085c97ab59a673826cbb95d5acc367c51416e428514b71e22a59d2741a62a45daea5e82e46182a4e72dcd33129e861dbf0a959d6d63c8f)))
(br 105
(br 95
(k 5 7 0x2922c45e82c45e90ea3822cbd30c2f45b9d6152574e1)
(br 191
(k 7 12 0x5b8ab01e2574c75ac1724ba8e558c79867a85b8b39476ccb582ba5c8b53d4708a396b3c4ab32c312ae8659e25e85e80cb3c5a12ac664b75dc33a788bd1455cc574b75ac1566585a4f55141732accb3c5471fc0e92a42ce30cf55756b1752d22bacd8ba95d62c06b70d690e9574b71692ba15d1d4575673d4ab51caf)
(k 8 13 0x2da40a8e17915b2ce4f48b205b308b0955dc6e4bb9021e25ead602e5456cd671672ea2bad0aee15d2cef1ad605c8ee7a8ae87717273a8e5585dd5d30c2d617aba96a16b2ac2d45c9cea2863599316db80a2ab2b39867a9760a6972316b4874a8a739520ccad611ca482eec68ba5e9562920ba5e9860c6af25a4d99890b917ade8ba2c65acb3b4e17211c8939cf163c59c2a56b0cb96d18b5ad4718b0b919d62cab1990cebb6c5ad6b3aba1a139c2ce73ad615d5ac574b586e99d406b3956a3b3e2c618b5ac62c9d5a40ab675670ab5ad45059cc3514bb0b685cb22c59690eb167356748b18d2acec88cb514a963caf)))
(br 117
(k 7 10 0xb39162e418f2a463d4532d6d1c209331e31e5391e08b26e5486118f5a4bf15e62819d5fcc7a8a6582fd5d3843325b5690cb17e2bd5d05e972ba98aa38b382eabbb9e5f82daceaba15d67432cb90aeae663b062ba2f465aeebf862d690a91a532d4563cb7)
(k 8 12 0x17310a5fc13e618a698e214a4830c5c9693fc4f9ce6885a4b393e30e28e6649f344cb06388d16906724c618c73d422cbd354116b587d0b11126a9962c60bbabaa48d496914d2e4e73445ac27ce732ca962461c32ced0cb1dac68659990e758d5d06955b61c1896a55d58c7505e86acb114d31ac79ce478a38b995b63c9f056461058d8d29ac7ad27397e458748d995b2b2ce8664cb3b40acb2ece98933e4f865afeaeace62863d6936602c6c7b3ab49525a84580f24f916618c50638f218e33aa4b5230e63c8b26cd506193e0fede8a485502a96a0c3235bd6a4b3b0e1662fd630624b5b0e7f8bf05ccc327c5fb1e459a20bfa96d48bcace2ce1e5872c616b28e5f8bc89f63c8b32d6d))))
(br 164
(br 181
(br 105
(k 8 12 0x638c3a8a66409d184f519a1ce3955d5f43842c4f10891df13d31ce145c61c709865f8618ab17e15234e2d45eaee07726c5dd3d19261826cc328e2fa69c4aaee5591ecf8788f90a90a92d5a90f105e9e26698608530ea296e1996dc14556da567c18628a5d5c1312e986f4b6b72624bbb96c3956042b0216e5487299aa285b5a9664af0448c33c4bf63c2e26757d0d56941126942245f43f9662b5c13c4694575c13a43525dd693021692d466afa2fa6255d3851705ddc11922bc10a3f8325a935e479120851fce118c63cbc8479a1332d783e445b5e1ca3c57d6241f23243f90a31c37b4a2ee2ee538c717d0b322c538c71bc394749a51455e47f65de32ac1c2ce88d04595a33406123cf51d2ba8638d7aeeae84797915d19a708458bd3c57d70435e3a5ad0f11d2ce86f5972f6c28bbaba1aa2b42546683793a708f15f5690ad05f9aa2b59d0694c4b5e7a8f123d3d30d6f)
(br 102
(k 7 11 0x1aa1c2b4861c50aee2148d1562bc0e13545908d2148b05b91e0ed1c24d97e162579860709563f8788e52f638438472af22fa5eca12fc1567a8559ca5799608b1635dc604b4b0e1565f8aeade7082c4e107f8bf384ab394c7)
(br 108
(k 7 12 0x39cbf19630cb68c0861ade5b45ecc4aba708b69710e717430ce902bcc34dc2fc61cc33fd892a41165f82a58f2bcb70284bf32c8504491e0e14f4a10890b523c2245a8e12fc16a478c48b51c25f8ce61828a5097e659360e11ce5f8cb06597b0f11524db0e56cc302dcb32fc2fccb1cd770bd16e16f1fe7087f96e6a8bd854b0e2bc0de13a6655d3856f30cc7)
(k 8 15 0x28a29c658c309e996344344618cb2356d04791631c5ec61c61ad25f861cb498e7485a42849e9da5f9964d822c4c5a90e75ed690c319646952061cbb9663995d2340b122cb30fe162579a2028ab6952599a22ba4dc0feae89b952559c208b5ec22434ac3b1208b3c45b4852babd93605ed6d2a4b33442841425493603a966df82e9316a450850922142428e617d312b78d2b1e2fa2da5f5c161c8b384ff2fc28a1422a5b90788fe77c39aee5f85bce10579aab6a8e0695a93847f0b78df9529884c4a90d28922145bca9384a12fc26c5495e559960509662c4e11871872f49b03c4b361c166c49361872fc3123557d0d55756f384ab31ce5))))
(br 163
(k 8 11 0x29a57579166689ce0ae93e789960e73642ba9b9d65b8668b49ca16a0bf0ab32cd2ade728ab827dab32eb499abe839583017e72b36bb87f9990bf5bd8367432c5faaeae9c219d2f2668d918337a1664485dcc1b3a709ca0df8ae9c26a876d9d2f2689ca16e15e6885797e22c599b27383856f1aa15e3325f45cd6f2ace516f3645bc63c8d08b2a45bcb317d5e4f132c2d21fc7b0cd08b2a4f13ad6d0214669aa11ebeb1e0db9122ae5a85a8ae956cf91e08f6ccc78b72fd770665692ac33255b1e34a31ebc97eb980fa5e8b11fc1fd730ce90e0896c43859d7ec31efdae6318708af17d06ab3ad2839470b3ab690ecd8ae9a70e0aee3a41bce16742c46aae62ea0d19aad282d4e55b48f0429ea3a4af66cab5bcd3)
(br 172
(k 8 12 0x6bc66c619175bcd3017639cd51a2c79a6a285f5992c61861ce30c8d5ec2f463cd10ce95a1923549b6656d0d398917b30c1895f5a745d6f0bb95717e19d30c9eadebe85999d6a58f34cf10638bf38415e648bd34c17a4d84988d2ec163284e12fcff0bb96611a578508ab95d234bf39c0b7b1ede91a31e69860ce131c332708c783a59b5bcd35dc56c448bd9fe2f6384bf26cc30db87497331d7715e2fc2ee5d858d9d0f95d48563cb73641aa60c22d6d2345dc498d926c5ec2f6c786aaee4d811a6256f694ae9c25f809d26cbd5dcc7050ade344638638638b789b11a65ada065adebe8284bf574e10378ba9893723a5bd0bd2456f34d772ac2ba31ebd91a04dd77574bf38463cd339ce5)
(br 166
(k 8 11 0x31cff0d367d73078b3eb18d08b71c25ed371891a639d570c91ce1a66184e8b9851986668eb09d09d2ea66b5e4f85ecc7064af64e9630f11da384cd0334ab1aa5d8c7394ff078af62da3ad750a31e24e89b97d0b68e15f4ab0508574d52357b0b32d2709fe7285b9a65faee05daaebe8a91d60e13fc186186d5aaebe82acd319b2ee768eb5d42ae1b726d5b1575dd7d1fec099a0b68e115208b1564699a5f82d26a91a5d9fe7285b4b9ad22845ec5c4b6aaedf85f8ff05d9fe1864dada34ccd15b33e55c5dc30cbf34d7d3c58f)
(k 7 11 0x1d2548c284f8b1b7ab69e216f2b69e86c4658e12a56d3641a6c2975058cb33b4ce9575b4cd0aeb120f20b3675a95b427a5743fd970b5196b69520ff574b69c26c834258d9d3843625a5872eab699a03859b574378cd86f63c68cb1992b78ae8c70893c4bf34d7702d59d34422c3fcc72d24d8c397933a2dc1876748b0abad24e9c26686a8b50336b4b3ab793a0b99572d4af39c69c312b78bf224f134d7d)))))
(br 162
(br 182
(br 181
(k 6 10 0x788e75c467461d671670d30c2e093d6e4ccb025481ba6842a5b939cb70305b92d4c31732ce354604c15c4d907a8cb2c43d4cd07a9aa1631a63659f39da50b566d79)
(k 8 13 0x18161cb1827d9f59cbf819b1e4bfad25a80e713634b3ab495abe82fe0d32d59b604352bfae2548d906aafa07a95669b3662c336c08d1b3abfaf23163026b4b8afeae86586acd8ae218b5c5b90e51a6cc9521ce5c4d90d33861a634463ccb6cd7959c034d7d35a588d568c3d41aa69b3acdade0eb21c694e70e71a66a82acd32e6cd8b78cd6b439c66aeac781a62986990ed083c4cb1eabe82bc3c5f532c699aa15e0b16f45a9a611a27c34c6696275b360f104d9aa729961561b232cf11ea6984f8d88592c4eb6b57f5a5470b98af1ad1a23e86846adad51ccd96662d7f0f10af7943359d0789ceb18698b70d11f4c5ae6c7863cb30e762c2cc6ad8b604336bf832ce71862dc1ca5799ac7ad211e31e356c0b3ad49522e2196728394690471e4d10a3b3e18151d7f1813161ca3455b63cb119f2fe19b5fc39d8b51c0cd6458f56ca95e54d))
(br 189
(k 8 13 0x6758116f31e31ebaad21a731eb1ae20c73d435e67ce52bc6586a8bf0bc9aafd8c09696cc22c5e4b499a619fe07faf2728d339c66c33473cd330c32273ac60c8c0ebcab6c7a9a1631ca15e69b1e5d41a66184d93e11a7fb4eac815d3940de578bf234cb0539b20de579a66a8b78c71965885fcbc97e7f82fc33aae95e6c8598cb3c4142bc8659e21792fc599b25482ceef95e699ce0d93fc5f82fc8b15d19a5791a19a364a90bc85e4a73656f17e2de31c35e278a91bcaf34cc30b395e2ba2a4e91ce33430e116739fe1ce5f84d8e70c099d574e90e933a59cdd2bcd92dd6b)
(br 105
(br 181
(br 210
(k 7 11 0xe221438a579ba3a4196788f52342ce0ab2bc748d95fc11a57b1e7c96e0af1e28b86585e465ade378bc91e06f0c6428cd2bcab0af1d25b9aa1592f21796f4c38deb785e56716f5648f17915d1aa3a48909b3725a9b216a22419a2a4378d65595e618c385aa8e18b08ed38b563c214574179234f905a48d3e5b9214b52bce7)
(k 8 14 0x59cc38c59e72ce61daf1af30e5f86c87c9792ac63469db939c2d4558c32bc30cbf67c33467cc391633e61cab0b7364664c38438b713c6e43399f30e548239e2738bf065b0218159ccd2bd8f1871811226382dccb1fc1867897e1ea1ea32d810b73345c55d2bd7f19d16245c2b27a817242ab2579562b23020a91745ab9a5fcd915e61ade30e15211266b5e30e5f81cedc8af59d9f0c59793d437ab497967469c65b02bfb66032c7a9566381f25e59d32c7f5fc63c1f5592f22f22f2379561e32accb0174c794e619b2b78588c31962e2ae86198b09b2accd0cb16230c112215592ad6f2bd97))
(k 8 13 0xaf2b60471a72556f0674951bab79b22ce2eab795eac8c88645a558cad858c2b6d289e322604af63d5939c055996b385b9b23c473ae21f21122f22de59cab394af05a95e73afa0af59c30d6f565170b72de1fc31e19b9631e1ce5b8788e70b78bf644af2c463010a579aa4385758b2e673830257afe5645fd5d2dd9b0ceb3619611a7aafe0f517d29d6f0cb2c46f05cade3545a4bc91a2ce63ce723c39410aae9ce2ba2c4e28d559c5b87a8975f4af2ac3225798f1cb02bcf521d9b35419d2bcd919b3ac15ec79ce5b8ac8685692b2468bf88f1aa78863c8f15e73956d285587a85599611a2dd5d1fc0b770cc5b362ba2d2668a903e91a7a85c9ce11212a224471367495657b2e05892e2fc1e2588f91ea3f870cb70e92acaf5fc0b95e4bab16ac8156658fe0674e72ad9f23c1910e77146a8765585b8a58cd3541b2bd676cd47))
(k 8 10 0x1ceb18c6ace15b30c3ac729ce19156cb19fea685889f0e78c89ca688d939c63c2f2674f95fcae81e2335a527c57ace65a8e1b20af364c306c9862c4c70e70d93e4d78bf9661e239d710f91cebc996b582a42fe604b39967c9ba17f17f17e6e8d599aa39d60b9b1e1632e67fb4eac82fc5a58f674bfa8e1fe30e17ec78c79873fc8b18e13637462cb399d1aaf695eb59b219615d2bc5fccb51c3fc27cc79962d259caf3341d6575472d61732c6ac83a4bc916b59fe1632ceac822c644a93ac65a8e16a32d6b2bcd965cb7))))
(br 158
(br 181
(br 105
(k 8 11 0x2dac791e2fe56cae956056d8f22c8f30c1e2c781ea558e73c54d08b0f1067c8f3c4e76fd576d4214bb82d2c791e7a8c08c89522d2694e52bc34a58c6fd8163d5905c8c315e7caae1772ae5f8cf9572bc1eac4afeaeb160e72b65a8c115717e1ea56c61afe78afa3725f4d28674e56240d919670b3aae8c48ce85c8c915ec79f2ac83d59d0851820af63ce50cb0ceb1ed29e2ac8c49591e238431a5dd5905c92230454b127aaba5583d59d0549f2604beaae15e3042bc31c7d11e6c85e9e2ac85e86c9c20ceb7eac823cc116a2a5893d55d30d6f)
(k 8 13 0x1ce1862b2b69aa1c20549c2c7816626e50aba2ba15d22c55b164dca9384e72fc384ab98e17d2fc1425f9ce18f1a50e6b7ab20a95bd5d2accb39433a3c40b36f4e15bd6918916f0c796eb1b3ad28674e10bd2dd810cb18608b1711825bb162f632eb8831d8b0af4dd89285c705bd7b08b37a70b8a1fe1bd284bf0ff2dd5917b1c2b88385bd0c70ff2a44d9cac4b3a0b71c2de9636055d0cb01c2d99165f8af39c31c2fcb791615257986ab85b89b061d810c3986b7b125087281eac4b02c3861ade69d9d56cd9))
(br 172
(k 8 14 0x2da45d572bc0709ca3c4e73021a52ba6c8d7b02c48698c71992fa1a66f436599695b70e11a6d78574e11a615d364b773d9d5dc07096d73d1762c6ccc58709ce1a661aeeab97e1b258c3940bf3859d0d29cac49b2bb9fe3022ec30c0c2b498139c5f9821960bd1722bce70dbaee559a61a65d9ca0644d362d9d0d319d2dd9907c96ed2826cff047936618b72ec69cc4b026c8bd8db8de8ce957644e70ab97a619a678b1e0c49c2638ce8d1bc6698306659c20f534a196cbaee18b5dd8934cab022cc49b231ce13fc3541bc6e9b218e0de0de6393a7080a33658906cb161ea6e59b675770f518962c13a13a379b23c59d63cd330d6f)
(k 8 16 0x2de3fd9d5a436431e01aca762d8f19269baa1b22de699f2b4869b02ab862470b02ad8675a130205e9ca7f8ed6255d061870b662d460aae16f55c31d5b15b0d32da385575a4e55f41ceae8b687faba0ccb12704a118f17eceab66cae218f39c0c33d473b16548bf9d60d36042f6658618e706f2a4b89a65c8b189d1520f511e619a66486a8c78c31ce69ad2788615632da17d19d6955b2dac485f4d318e1a647863ce71fe59834c7f95e17e34ce762d693954d)))
(br 166
(k 7 12 0x5785c9ce1ce758628beada102152d59162f6116284c52745ac5acab03fb7e5f57f17e6986985f9ceb19e20b5af26385c9da16e75827ccb0853245b5793c4cd0d32c62b273869a8e1aa31a558c78bf39cf108f69c1a655cc791e14715628449ae60b134ca3aae05c8ab694e139cbf05659b2d62acd30b5956334a92bd8b0b5b1a0579735ecbf09b2ecd505dce15ccc73fce5)
(k 8 12 0x332ac8b79991b56b434d9d19ab48669590559a60d293ad6858b36758669c21823c4e75a57d0cd02d2cd8e72e4eb2dc26c6698a191714d68bfb660ad565a502bcd52aebf93615667c3557f19b5bdcf05e8ab39473aee69aea2ee19a788d50d8b02302bc818231e569ce356659122a59959c15a15a64599017edf95ad2aae7287ace55d5590cd8bf0cb5fcd30588ab34c1a35bd770bf1595bcd532ce50cb19a0beb4666d6f34ce118f39c1ce789d6b4ada0eb33433a3357135ab485fd695f419b1ce7598a0ab5fc2ad6f34d750cf98a179354e50f13ac34666d6f0d51e2bf8bc8af39c1ca5e8e70e52bcab34c2bc1266a86b56915219968d732ad7f1e31a32ad6f32d6d0af15717a17a5587295e6985f56f32c32c32cab0cb27d771ce2ee1735dcbb17731cff5654b)))))))
(br 105
(br 87
(br 162
(br 115
(k 7 12 0x933165b4ac8bc99d166cf84a8b95746044f02d95a5482b4d116d2ba4c463d432e485046ac61672a4ad05983616763ce12159106318f50c2bad783eb3e2f250dfb0ec29c296bab662ba274c362c2444a87103ea9a1aa2f97255af61b22e4b395d1812ba27824d6716b2e4234f9214b5)
(br 119
(k 5 8 0x10a5a81d41accd5ac2e4631811476fc2f8f924cb1065ad62d62d6a185a8d62586335461c2c5631355bcc3)
(k 8 13 0xc08cb0618ab62c2ac891ac3545ed4d0c0af62259d1f40fa6589305ba9a16e29c6b1664e8538cb354d90b38962c616969472c1acc35bd6763c2746684eaf21691691f2b38bbaf23590ac08bb88d1aa13a1021364e90a1ad274ad1690f22fad69aa3585f5634c42342349d066c6911a4095a19a6a966ce8c086698b0c718f30ec5b5e1777049e8569695e43e4b493518f7058b5bc6b19d06ab3a7c97d0d557411a569522ee11a4e8d5334b304688735e6682fae0a92b7a62b58b18c785dcc31695ad4933412c49a9604690a3559f57543384176988ba8fa6ac534ba85bc5dad25e4d536422454858d772ec28e5f49d1435354b14d574354358875bc152a6a622ee0b165c6894626a5ac46b1abc82ad7704eade334f95659d169055ab219162ca1ac60d9565ed2ec10e5196b2ce1121f5690ba9c9124b4ab26682ad5905dd9d5646b0ab59d6f63ce5)))
(br 152
(k 8 11 0x2b222417c3557d3bc2fab79c20e71912f6748c20ab3a4770c91ce31a7486256d0a495abe9c2b49522ee5d451c2d6a495738410eb59de19d524a38b59debaade0ab524a3b025a8ba8429721864e83082d54928eb49aa1aa5f4c69c26685aca09570cd51c2edc33545642e56d2ea2ae564bb18715654b3228e534ac8bd8559125d8558891916742accd0950a6b3a4e8a695654bb62c6172335597242ac67d7b1473845ab4ac58ac82eaacae6a09475bce5)
(br 164
(k 7 10 0xac93a2ac564cb063ac616d354cd2d43e40d12bacdb3a1af32eb4ad6bb82b59d1812ba7481f29eb3a5986bc15aceade358ac966be93a0b5ade5f5690811995acbeaba58c13620543166b69aa04aad62456f0b306a9663a8bb8b35f5af31ce1)
(k 8 14 0x6754b3023160d239c85574e10e73ea10a4e85bcab19d0b92ac5bc5e8d2bb85591a2f62ac2ac910ab7240fa5cb32739caac85a42ee74ade1d2c0808119231ad2bb85a8d95c4b78cf8d51f2bea960312b5b3abbade09533ab58b599d312bb87485b8d93557162d5d38463c658970e71ba5d8384e707130d81056bea1c2ceade074b3a4eaba17a17a2e4ab0bb19d5bcf904293a0ad10a3e972739ca1d26742f64b8ceade4e8d197729a2e274972186639b2aca7a0b78d55b42d2c58b7adaa5859c9a94716ec5aba7085bcb716f16e2ba4e8c73840a1b4a729695b42d4a18c7ad2c68448b7574b958c36631c39c72956cc8ae8aeb2215d274639c2c58559730cb5d56f56541))))
(br 95
(br 112
(k 8 11 0x504e51531a2b4ada16b16a50553634524c69350b929233a6ca8ad285249eaa617f30ea4a8a27a54ca2b86282524a29a228e31ca98bb953063979674d90851532b5495156b2a454c09b2ee6aafaa48439532d6068902bb8345772a62dd7f0439022dd6b525453340ba214950b326c29c4f4b19452a46305b9aa2ee63b5a0d92ae9e818ece9b2a2877cd517f31d495ad5d09e84d9266383a53d2e412a6c838ab3ad642859c2a579215b10a910a31d9d51581)
(k 8 15 0x1ac78a92071224498cb2c4354152be97a1620bb902ab8b12ec2a6ab95272825d53097354e916d2d252427485181085644bd3c46041dec085b8bd2a4524644b397a78ad61493c4bb24417d274f10bb2d4176b5aae1ca658a48cb0bb24cb10c3aa6152be8549ca2f62d62e9e25e9369886a8851453bc788a082dcbead6a2af228a16e58c6a85b963214591411452c4f159c10ab985b8a95ac55cbb0b11812f4ef1532d678a62126564505633a4b90ba96d5ac3c57308704dad6779962f210e72a8a28e10a26c8103490278a9210e1913c47782da428711fc8754c5acbe8ceaa63c5492f45145148d2dccd08913555c0a3605592f46049305eac6514be86c8bd5642b25e85e9469a829ac08ba644449267887885b95936415ab19530b9604933a4c3))
(br 119
(br 97
(k 8 12 0x78ab29a898898b2219a4d4f1060ab21e25bcb996d4d4989723b82385b5712245655315926aa285884e9a711c37ab685b57d5a4ae856a8a448d2a482861656350429c514a90a996351412ac3a62c6afa078ae655d6d4d43044d4ad0a2b1a0ad182b9a6a4eab27387c816ab4aa64f4a4afa4d415a1632ec9b3c45c81ce2e90e4eab25e85356d0df97d53428c9aab2b995714d1a7112a482b469c2b4892c48b0b16a54158c262548c38bd06d52417a5189b0bd635313c55314d2b21461a95b48950407a5189b08d63531187244574b693d0ab969635312a44c4c08b1aba5a97205d21c9d16917d31619cbf8b4833b02c3aa60d1172c68789620bc95ab89595256351493)
(br 102
(k 7 11 0xb189b16209b3245890a17215321cb132c07f2de43a8e0810ae3f8a30428ae4b826c7f21d532f42622fe4b8b521c26c5bc872c5450970ad12eb18ab85aada03b8fa2fe2353167d6b19b32ea993615a058b3a44ac6318538224a732403d0fea99365e8960b106a9365e9122a628c4e826d6b16b11ab79626580fa4d96f354b521d49)
(br 92
(k 8 12 0x3557d18153409761ce719638a3e41924d8b4926df85b4cb322beb02a98498f90b116b3548b55c5ac5a8b11810575cd1343556d09310e1aacf8fabc86a8b14c4cb09317b15d5ad9f0a992e2a62ba61d6b24d8b0aead619f5ad9731e439cea284e81f24bb1631e2f8a29022d662c1224b82e8cb2745f24c1e2b585149d65c5ad8f21ce70932a615726c9d324504395c90f12b4bd56422cb6873afa31a5b45bd7d54c6054d02eada5743c4ae92e1f25d85b4c695d24d730f92f54117d179096cf8a1b1e063d431bc5d07518d3e4851432b49318d1620dcbb51563)
(k 7 13 0xfa2742d4659492c42e210eb484b95a2a6588fa0a99965885f4b5b3a5aa926a8c585a94917d2f4354588514a91e2d497d5ad9f07885359f62d6b08931628d631811b179d5365c6445a8bd0f90a91e244a922a665afe1622f465ade29239cdf829258b522f85a9f214539c6a85256b28e589164881aab585aca9302a99960c92245f46a82ed7d274b55241aa45aae2ea2d65642d6c387898165d5317c1523c54928e1e2605535f4bd26d31))))
(br 183
(br 47
(k 8 13 0x214659ca292748ab85e9e23a4910ab8ab8b22c64d4a2af21632dd671732ae989ca1572c42829897a788e92e42ce0875dce55142dc2ac538558b12b4f1524cd0cd13a28a2dc5dd59364504112a4afa17a2f25186094e2e456ab20ee524344bd4d4f10a916a0b956557141181564d93a4c314106a94ea48cb0a29571dc31cd930c2d64f49a85159d1812824d47d5e41e4b5a6253816230d3527aab8588c35242745899643b3e0cb02d94e6ca7a26a352365d131ea48c78619b235863ccba92748b59492ae988b58be9411b12d6a298926ae98334e48f95246cb2ebcaee09a86929d570ac8b5959254b885ba8218f1ad4529cd962ce1)
(k 8 13 0xab9770e558c5dc324ab8316459665e9e214e32ce521c1b25b8e596b29cbb8a28355452baa48c758c063ccbad6bb94e2cd490c594eab8cb21ce104f5895645e8a09895cc29d5705e82331d7715928a10a2f58b1575dc8705e8b69b2a094558cb90d29562ae2f4b908d1ca668988ab972204519c20bd2e428c5995738419a648668e52f44b5dc5b49a87482cc69385490539c216214e70870aeeab8ac8acb3eb990a2824c4c88e52f4870bd061c6959d5142cd5d3854958c7f))
(k 8 13 0x559522ba729961e2a48a495715762cbb89b1532e65242746aaae43832c8709b15721ca93942a65e95714e0bd59c910bd08e2243245eb22439e29882b97309e96aab8a08b995769455ca9394604ab9e207c9733954d0f10f1134b98d9505630b1196365452e451cab8ab9492740e95a54931c21c2e8ad5142c6a09490c70c77243645ad49695452145243e4b4967515810a28be9777ec63141141624930c585dcd5525b717731d6b574e10f10b10b13c549149177136638a99a51767286297329217d524ab8a48598ae54c8732426c505672fa5e9e29885ccab1532825e858a8a2c60bb4c5570f15cce50a6aae58ce92e45242ac54cbd28a1922d669cb113116244a9278855d5328a7299a1691725e5451415cc3345753d1814d55715309131c5742dc1022ddc32b4cd0d2a6214e70d7921545524e11fd7f)))))
(br 102
(br 164
(br 119
(br 93
(k 7 10 0x28a0f258d69061ac62c6b4a9a09f13730c7907718f5a48b5d45743fc9ba9a1f2bab9e13e2b43e57509f15a1f2baafa30661d7152c56c9b8468f95ac2bc469ad05ba8a7cae2428b58970bd16ebe87684b96b26e5b91a2962ea61c330c660c9f0f106b23c9b9864d818c7f84788b0cdad26e11a5b4514851632b452c0eece8b250d755c42d6c3937534b1)
(k 8 13 0x8f15214e1fe174a11e461cd8854ac615211e3b8ad9632b250aea218548b197d19d5145f4ac8be959675752842a45f458cbaab2508861875c4ab83d57d17ead9360773fca69624584dd631755cc4dcb12bc65c2245341744726e479162b65cc5cc9bac6047b8232aea2184496211e2b6be93726c58cba8448459476b46b5cf16411a3187b13127c850618c64d97e1621fe1635e5371540beb36b79633fc409162c621458858d3726c9d2dc2e6a69750a117e428b12960b652d6f0ba969302a589b5f452c52d5914b5f5450c1ab258c66d5d4dcaf28c2faba9812b22fa2fa6a8a996b5d54505acd55b425c6054b564136ad94b2b254cb5a8ace82a6c385b92e3c83558715eb5854c9b162c0a6207954c2bc3a8b11531591847316b15d4505716915e589aa18510461c711832d60e6d98c311c162cf89b04b9367a8b20f23e93abc8b5854d7556454d81044b56574b895905f489275530af5ad45284cb))
(k 8 13 0x8d3b56d19d08b16458c57aee70816623ced5b41692bad6981674e128c1da3756d2ac1467682ee4f8b49aa2e8ab2345b9760af1426e85d4349667682c44f8bd3b4b701e4d55e426cf11ba09b4c41cca69752cc0d259b3a76ada1422c62859d0af17e28a5745885796a1021ecbf674b3384c71450a1aee08b27c5a57703c8c927c50c895b4d53d423c10c61d771627f95917d1924d82c622c468b12eec791ea19e20ba13a234b68b88af0ee3e47d2dc30ea28af08b0ab2bc4b9fea19ba09d0bf58d590bf2dc2c622cbf1742dc724ae9695f4d504e85f9162bd452b4e130c20428a6c8a2b2e3b4b701642bc8d3557913116676ada3023543025acbf13e45867c9f274102a58c0aae05bb0e2d8bf5acaf384cb))
(br 152
(k 8 13 0xf961caf0578c62a627d812fc5f42da5c4b151411a2c5630c91f22c56b07cb16aba9a5d80b4936bea867a86b45094308f142a68a6aae0a150c23c50a9a29aab88ec38a995717a2bcbf3bc284579c26185acd519f1812bd6f1695f40bf3bc72b5a2d23b4372b69ca17e70acea28c38b5a8a5f40bb0f24f9727685b5453942ec30e2bcef5acd55340459875acbf38416b2fce55b42fc604a30c3b6621461c9b25cef54ccb027ccb159214ed09b16e728152d7ad60a93d5635143143b42ace55b42fce154cc7)
(br 101
(k 8 13 0x3021ca2bc09b3d57f27c56c5f4a396b6b4a99de0a93743e4ef604acb3a1c20af3845b93e598ce8564ef6041b2e086cb02bf8a9854b020ef30472ab2c894216d2f64b87082a45b92ebf8548c39c2cf93e2f628e1ca409521ca5b83d9c2578558b70b73b40b730e618acb3e4585095e7097eb385785795209f16b3557b08b0811e4579362a4f50af11a18d2bca916d15e2da469aa17e3e4b739419f27c1ecaf52c0a32045b93e2bd870d12d62d6458af2fce11870be95330def030db715e5f8a9b0e2b654c976cc61c5656f0bf5ad9f3bd79)
(k 8 13 0xbc8b691a047ad65886cd871875f4ac93e7782ad692f226c18b32eba9da5498e2ee2f254c16ab49795dcff0ef1522862a41464789b3bd6904d9aa3bd795f40dd25d4316308d2ea27456ade77ab26183bdc10ef57431c30cef5e430c375a90bb2e45c4bb85d57130d590bb0e130c2b2619debcb1e2f630e7083fc305591625d8bc95930cef604a10dd08d06328ce10ac98f394bb08d1f20bcad6bd8892c414d2ea3daf64f8a58c38bf16378c630ce98152c5f937159302b78f6519de0d538451807d5a4a937472956638778b19c216317e778dd3fc58c4b96e2862dc58c58cbf3bc5745f9c2ac9865781531ac50b3a7085b97605f966708b731c5dc2fc2eea191eb88bc9770dcb3a5e56d09750c26ebb9527f8112708469bab896e14d2bc1c2ceac65d55930cd9))))
(br 108
(br 162
(br 97
(k 7 11 0x5ec538b68e12fc2eea191e1a22eebd8b68baaee11a2854d0bb85d67430e3e85091aa69e2548375712eea19fe0489a2a68674a6b7229a3c4c714d0a691a788e75b4a916907f9bab8a863849306e8c8aeea6839c59c972bc4f85d8694af39d7750c17e1259d385590ae86aae2159274c73842eaac865d59674a18b7860537274f9374b7)
(k 8 12 0x16e0aeb5a142c0b3a7087f828422cb689d2159d3842847296e6384f84f47114b15427d592bc2bca900e6458bace8ae9aa7082fc3881755d12a1775bc5acaf274d5384c72cc29a5b48d0a9296102bb93e2ee24c59c4fab21af1cc4f8aa2ce5dc4f848ada2d62d60f6a6ab2bd91a1262f6b58bb8ce5495e14219c5b98e2f20c64f84fada2ee11aa68bb9ea5482e8c3af65b9fe5d80815dc9f2a413e4685b9ca5c81bd6b13e13eb68a395206f5ac12e61cf95bcb72bc13e598b68574a913ab38a121427c574a11692f24e9aa27a2d6468428d08ba4f40e65f8af234a109f049049284af2759d384cb))
(br 158
(k 8 13 0x5dcb3857942469ce5c8f506485dc9f624a90b78a12dce53fc384b68b68509c2bb8bb0339fe2dc2746747d05b865dbd5659d0cb82bb02deb12509c26394602ed772bcb906a95e15e22cbf38431609d5757f17e12a1591249d1aa579c26396614216e578b384f9527a85acc095217727c57ace30e27c354af2cc5745bd9d2ee33a15e4eb02509c2658312c09c21920e956cff2a424c284ff054cf524c7fb322e214d5b5690b7604790b6ae25a4d28a6b024587f8574e105baba7fb1613e2fc5b87a8e722d6d73c5916d0ff50c3fc4e96e6e8649590ff19254820cc384e9815fd5b15d2b226ef187b5bcb731c30eb785496f664c08142c48cb9d2549433fc13abd85da8613e0e2579c2ac811227589384c95dcc3)
(br 164
(k 8 13 0xe65b84f8e92fc2ba5b4a92ec2a41d44f98e0bc93e549967a831d591fe5787f8c784a97160d430398970731dca10ac9429b87c93a5b85d44985d2845642b6a692274829a7ab020604e93fda758cb6952638bc8cf95d16ace813ac09752ba29a575972da7f8ae96d324a907fad207f9e2deada5d5435dcc301f4b33542ee58d892f2ad8638bb9860399423da63b1216b5dcb19aa5992a050b2e604c705ad632de2c65f8af31cb31591635dcc30b5aee604cb6742fc618cb15318e354b35b4e1)
(k 8 15 0xc518f16d18aac97205fb3aac827cb91aab69c20cb96d564e10e12dcc70e117f2c65b5ad11e1522c618933acbab20f2b69c20ae9fe56cb7ab21c20beb78af0a108365c2dab99871e4ff58cb731ca3058d5d2da5c85c98e08b1ea4f861d6d2dcff2ec19d2dcaf05dc2356d2bc5dc28e2995e4f98a7a8675592ee16f65d6d384cb16d05189758cbf0baac612eb691e0cbaee5487486e98a14d5dd4305dd5d30a629430af1bab6bd63a8a182c95245854cb1aea509fe0b99feae8a995d0b395d314f51c2c586e8a918a152314d0aba15211e2d4c55d5630c707fb3e4582d237adc8ba788bfaa6b3ada498c4865c58c59e111ba62aeece80baceb32c286e857aceb681763498abaab205c8f958d4d2da1752ba23c5fac6e785747d16d384c70baac6197574baab25b4dd2dcc3))))
(br 114
(br 101
(k 8 13 0xc4857acea08b7850857ace2ceb4a7a17f5e4ae98f5057705bcb393a2de50a7a312a085057914214218f625411774d56f05bace09eb12cc9425f9720530b92ac7d0530b78a65b8575972d65f426ab791a10e5b9565095eac856833e7795a548590b78bf2a567056ab22ba2ba6a85f4a92b579284152274690548d2c78a6b722f23547d043ade1765face1793542fc09abc9dea69425c85744d31e2da2fdb909d152ce8470574d53bc7d0bcaba14b33ebc9de2f2674548bb2fca126c2a41ecb583d83e48330eb596e0a92f25646ab3a152ba9563e85d56706756f59c356bbababc8568ae88d2ac5bab25095ea286b54729a29a2f62d2664a9ada5f8a394d3bc51c564c71aa0f239cb96948503549b2fc2dcaf2ec2e42f2b69691db59d4504d9de0ce8e6b597ea99520ef67c17b5ac6f5dc16e5d8ac9575acaf5bd31)
(k 8 13 0x2822f44d42d6548d657829a5495e68821ca90a92fc14d514bf1fc9882da5a54b0d5575450c114b345592bce713d2622622ba29a514a593634826d77564af04296e14d624142d4af20cb93ad39892eeaca6a29a1412dd592bc5b4a6a62b998e0429722822dc5895e688428a9085173575ad0be8b75e4d12fc2c42ba708d226226a4c59d2f42ba15e2856f5042ba5b5413842e4b6870aee32e2bc66577565355cc2de344e155cc728c28a2dcaf13d0bd9360ad0faa29a2578a08514af3558f3fc039926b48a182f69a91a5082ad352255908111a6a95e7389e93113509326d5731cbb))
(br 106
(k 8 12 0x17629a5b47905b4ff2ec893d40f213a15aad9127f8bd30c5b46382b65ac8d2da4d9760c72cc2d24d85b4ff234bb3d40c757450b522ba136cf9ea30e664a1aee1a93256315d13e2fa5aada61a922c6524192eaaf218a16353465cb196b54cab936c285e85e9de51ca18b1a9a2d21de26d995257d08909b09b2cc5246761c5f5630a695339c5e8428c397327c2acb55248b5b531063c60836b0e234ff2ec2b4609862862ac5d85d8d2738738234c318e3bc186c7942176738f2bc822cc305b5a963d6305aafa50c2ec4f8b55b58752545)
(br 104
(k 8 12 0x4f8490c393ebe82d2bb8c3ad625c8f0a98ce67c9f0971352ce4f9667382fe3f9562da0c3b165dc152a2afebe8fa4f98e09a92ebe8c714d14d5fcb48c3a921875049317e5585b5410c124c0ba46a920675496a57f0671826a56912418227c49a8a1875a5495f4bb3fc0ab9435b58918953587063559234c1058cbd6342ce5687f98d2b658d895b416d0855a4f561cb1a9aa087a85684698213e599cea29723022ae152302be8ad96d6254d61c11aac9820e766456c534f519d18f59d6d61c1bd1bd6756d6a46f56758d4105a54d1f45645a4712342a42b44891e1523989739c16961cb1a9a1c46082a447b221cc4b9ce0da1f58124d450ad9575cc31c55cada6a4b86a5bd0a915abeb321bd5b46386f56d286bb83fda528a9a86f4d299d1f45348d15a3c85b58909f152ce8aac3863831d6d6a563524c3)
(k 8 11 0xa495d0b18ea25d4d30c5345e849a8217a5ac54935524564a09721493fc3fca915d29a2deaca6a6182d4bd8c52f42c65eb1a126a6a626383b83bb120b993eebab20adabac4821c9f09f2ac59ab25c84e9812da045b7ab9ab216a65cc388b16d2b2c791e2fcc30d3af213e54d590b19672ec61cab2e421c3a8b68acae631e31ed5ac64584581d4b392e2c645b1e4786355916a5f986a0858d8d0deaa628669454d995f417e3bd53635590624a92d4312c79536f56d0b1b1e2f2b584fb0a31a2c6d389f2a54d4c4e7)))))))))))
(br 162
(br 117
(br 142
(br 160
(k 8 12 0x58c549590275d95fc204458a108b2a59d21433a166285671dd4d0638ae89b364a103e9b24e86395a74850828cbb2141e45dc42ae62c69d95a31cef09317316f15ac895e1791d2535a502dcb32de398cb1f42deba8ad96317f52d9d2d417e0159d0539ce5bc578b791e3e9526c8568899526e9a61a55e4364b4b5a0d92fc63806a2b59d5a5a518d52d991630ad59ca581b2618b3b4ac7adeb88e6aba13b2dca38b7b1e0a6af218eb4b3a1947917913b2b40d32b5796748f01dcb4b5e1631fc49afe5b8cc99d51c5e423d6963ce72a4e1)
(br 174
(k 8 16 0x29a564b70a69592dc8b1860d32dc6388b08930ce117929209d2dc13a5bb2e17f5357b364a105b90a1c2b08b0986668116428722e22b25c5916941b66c8b8ad22ca2cac8ab2469820b0a923a49d08b1793b21795fd4d23409d95925da70bcafea696e2de2cc5f9160a19fe5fd4d30c9d364085364b71861865099a09f0cd96e36c8d5c424c4e9d20b70a119646af637ea1ab260b9a06985b91642822c852842dc2922a4717142dce9274d905493e0a190a6c8a91125b82c2448a927c5644ec8b1a65b94e362534b0986668ca14931c284618d318eb88349a11971af2a65dd8717734c710618b75c44e8b89427485484f93a2f62f2275973fc2e21d2cbb525e57f534d91f424c638799b61a765c3bc69ae6d482a58106993ac89610a96645ec5a8a38a6b2e2d5915a41616bc5fa7630265d77524e10b49712a42e25498e2de69869a860a12dc51c2156f34d7b30495)
(br 188
(br 112
(k 8 13 0x9d0a68ad36c274b73341811fd2846553431e4984e83289310da32b4a90668695711c5524850b78cd5c458cb0b32e689a0b75344682c54915242b3a149274334c0842a925082fc8116e274468e9058d2f32c5f90a548ca25e2147482f640893086d1832c8126c51c698978a132c852a4ad22c035585b502c936292508a486a19ab0b3a0d371459c0ae3a9160b7126479a65495a5a82342925a8e211a2c25a86ada838a42a9208f55cb48b483b8b7b9aa990a548ca10a08f3021aa921532ca6f4590b12d21a9616659d0cd0cb1a6274668d228623ca92b4a7)
(br 108
(k 7 12 0x658535712844e84eca6b420fab89521362fc0851442aee687d2059909710a3a549274186a194205b90a0159d0798e90b71964290232865ccb1021a52e2658409665b8fa5491604297529a3e93a2ea16ea49712840fa5d4710cb1475a432d53214234176409711f54d2a4a7039db5204428205b55d40d35245105a47d17e29cb728634c2dd491d11d1177764490f4c22284852a481674b5)
(k 8 14 0x498b79e616e14925c3cc7790a5898e0395240e62eda55c427c10c5c4c72842dc6d8285a72f61c8498d318eb895a549860b152410e4788d1523b865c56cb72a4cb015a778f2b88638b10b150d49171072549422c21c41a85884d8f2146a48a967405ccb727c810815242cad386949f5cd711e40e40c71e49f204a92b4b50214b16c45842fc508ca2c2e6808d214816659d16427c2921a96234834cad2b214218f6c4ad5cc26c5682c4850c334e5ccad0e4d288d66434ed89c91b1695711e40cb2dc651b505088127c618164cb2dc655341dc2844093e0ee0ee7996e569524582c823cad524524a10568391dc42821450cad5cc34d595240d41b45ccaca9256ae23c855cb48ca1c41a41a4790348f2a188f2b4a929ccd)))
(br 195
(br 90
(k 8 12 0x16f34d69046ac21420b7765812a428602eae256afa6182b57d1024f8224e091e50cb75242a42a5c10f316c5958f15b32eb1869869b1e58c6185498f27cad5a4cd024c8f2b4cc8569996046042fa5486bcad33ac094218639d430a195717d28cad1811d9152beb3a5848f524152bd9c11b330239d8b09e83358f32ece8f215b63cb19524785faceb49c20e10d296e34c70b1ece83b87093e177764a96042ea3e8b797717758c6fd8f675691431812de21459c4294b3024f98216f6a4224d49d96d5755c4d9)
(br 83
(k 7 11 0x50d61030543332ab8284a1ba2296a6aa635267489b02548152d297b1ac2dca116150c184c08b093a10a2b4a93842a4588ab8594ad6748f09f28415abe96150ccd5241975bc1deb28334ef5bd8f29ace87796f62d6917529a0db62ca199a07d5d4735d928414327c8530408996e50b3a286b8a920a91423bb020cbadece98b5a4d9)
(br 176
(k 4 6 0x950cd22ca686083a58f664a4aca19a5bd71)
(k 8 14 0x374698d903a9121741c25088f2b4cd0e108f112174cd068ca93841525094311228617c8f334ad0d295a1b91c224d5b2a4e95f42a4524dd03c877254a18a93042a41f48d1ba6c8d59970d884488f704a195aa486e9753641b2479ab32e1b25dbfe668748749b21d2568a686c5492b4cd1670b396e498cd0b70d9234bb3041973a47d0bb35604322d972b4a969459c305651430a93a437428ccd6c5490a91975d4609b2b7ae21c22b46086e85099aa48384a13641d23e8ad1a63bc12a24c5f384a906cade1e64ecc7aae1713643cccb952385676bd8109315b13ae08be8dd94d6e4b8b2e25e31e334e116f34c334ef070b820e2384364669ff2deb8b2e2ebfa15270415a668b384a9d2549c20c79d2548cd3bc770604936cc63c24dbf3565bce10b79c2334ef1b31714bca9b2ed782facb82b6beb2edb9522b66b432d9733463c7f81d2f6ae21843647d2dcbb5ed69))))
(br 97
(br 216
(k 7 10 0x34c708b793d5c41a6608b79c24a8708b19430733857102ed710e4ad0b79a612a5c543304e905cd6550c1dc588b99630b1ae2a1942668a181c95a74a920baaae07754d6f604197292b7aa61824f4cc8e9292b1874863c569d24980fa509d26daaeb88b98c78db8cb65d531ab32eb196f5a4a9)
(k 8 13 0x1372ae2e26b41e4a75fc047a6e5cca1286cb834d431971712923c94217555c8f29c29250ab6668b995b15b5ec284b48e93bc55cd595b15762ce10df8cd55cd360415729c498630c7ac631eabb2eb8870ccb8af63d6917517f5a4ad84ecc79420a72766c8fa62d57604a90a18ce9652bd631af55c55d7305495e18e142669de9b97616a17650cc100bb254b7304e95c454c15a2a4e963d570549d25eca1a921536b45d4a90c127a6a42fc36c431372ece95c41d25d5715643844e8b98b9916275ab2c6a49421a61431424a85b943304dd02a5492d21d3018a49697958f384af02859d524284ba8e95c414227549175182b89b618154c1976d5755c4a93656f))
(k 7 10 0x2d211e0b49fe1a9622e611e50d99050952ba8ab9164f85bc34d6323ca196e668ab8675996045f4275812861995dc584bbb021996757d23d490b7aeeb49c21261996e462ca1ae21696e4b895216f2eece8595755c45d45dd9d5a4812dc7145a4c095316f4bd9d38463c63de715e12663d5727cd9))))))
(br 160
(k 8 12 0xe72a41e439c7a93a5c81dad5ace58ccb0b91d26381471f4af5742f25484bc8b21422d612346746b45917f5745493a6c8b38b3b1e0b50f25c8b0af2c385c8b13d45ccdb0b99d2638ba9591710ceaceba9526ea6a1ba52c12e1692bca96cc1022a57f66cb718f0a5bc631e162a3b963c6d284b8a930ed9afe73818756d9b0b917ea3afe08d2e42b659cb1b9e34ac3952c79b669810a739a61e26586596a1ba35a5887a96ab485b88d062c971765b9020b75fd5d3641ce6982cc126ceacebf813cc39cec79961ce7684098f15e2fe63cdc8fa0a396e6fdb962c63c675a91630c72bcc7b72b39ba36625e458d30469b32dc1632360d366428745872c62fe2b6c7ad21634bc61cb1b1edc8bace85fcc7ace18f1f5fd5d4d92a56d)
(br 174
(k 8 13 0xb797d0cd53433ac386c8e95ed651872ce2cabf96d1672debd865a6a2ca1b22d56717e19d59daf0cb1a61b2b283057b5657f39c2ca61d7f07aa6a19d29d655bcdb66c13e3366ad670d91a6c595e0a599667457ace0739a6d8b16d78674b391a0817946e96e36c364608af3a25c466c5b8db34da50811a609b15e69aae1020dd705716ad9719934a112364d5b5a33a6ad9b5b57f18b16d3b405e59b3164294e699b6b7a8e0a6af24081cec3afe5bd710c397e1b66c56f4d455c5e56f1790c15c57f5b553)
(br 118
(k 8 16 0x18f5d5531af0bb63d730750ac8bc962a9916b78c085d8978fec38dc89d0652c40bb2964f9622d479025d2f1fc52c9f2e5792b2b384f88d06f17e12e4f8595792352f1670a108b142bc9361655e431ecbab2469cebd8be825cbf8fe5996709f097b0e4584bc8b09a8ca4f9822de4bc4096abc82dea990218722cbe8408892ccad1c52f22ccb15256d06ad630b959d2f1662e62f212e5cace2cebd93e5b854c9f1651631522ca46a5ebd8b785bc7f11e798478974bc152bc91a2a64bc5fc7449b2242ae4da9214e5493eb6822d6503d46592eb39634bc664548664b89722a5ab51cb7334214608bf2c217e182176b38a127d590bf0bf604a937451cc38cc8a92e2bf8594594bf961115992e22e254b1e1795fc5fd4717119a13e60aa605cb824c4bcafe5bb2e2e62b6c385f8f5292b7a6a0a4966448a495a2f2608a69472e20852fc9b07382a90a5f8bb204a95b4db)
(br 90
(k 8 13 0xb759458cb7a5e06596227d6d26aa9851c335652dc6987156d0d35f5490d34d43a4182b683c8592dc2ca5b9a6cc85b8c71a6a4869a6ae88638d31351ca468152468d339c4bc5496e1cb720b69963348d09a89a96d234cb1a67382a4cd27c2daa38b29473d451ccd2dc8109aaa610a152788c132c2de2fc57a8e698a99470b70a9664b1a5e66962bc82bc658234b9304e70af19631e2dcd90c791a18e5b9e6b28b78930cb2c67389a8b396f32c669620d91b32ec66c31e0324d672c65ba5e12f24c32d3554d87)
(k 8 12 0x1672da19a102152b693532c8d0cb05b48d2fcd906592605b4a94bc5f996469827384bd35054a9a15e17c850851526085357b18f5b4f132c2da7981fd7b040b0eb6a5e668739a65889a8428f10f12e41e246893304cb0b697b204cd27c37eb386c9ce1963165fa8e1b229a17ea395229ac08cd63c51c5ec18e49b56b39634bcb709ab4e5ec2ca7395355c51c4d4a38bdaae5fb7e0bf51c23c65c5b56973c2da5fb6ea982da4d862d472a65486d9a6c88668c11a6beaaec7834c3da8e2da196469e613532ea9869975644db5bc31e52c7982fd5705a58f34d6f36d6505f96f4d55361ca7))))))
(br 120
(br 143
(br 105
(br 174
(k 8 12 0x4a9722c2578c695705ca82c39260e92a41526083e8c396322e1f45d2e493049afe254378aca2e2e2b085c936469ce1590ea1e6b395e0ba0e25795204ab024d9820fa16617b5dc7d11ab0859c8d3042ae3787d174b917d1530a75dd4719d08d11660ab26699e0bb1f466845c5399a5988b8930bb29c2fa8b9532cc9b1590b89d233aac94903cab23648d254564912bcd501c495354608bb837a7492a6a850577344af052d59254548469824d82e87485d25434a5e4e91411795dd611f4734b682585b1665e561234b900fecf97b5a5470d51820bbade52c8d67559334ab)
(br 160
(k 8 10 0x1a25584d5772bc5dcc7ab62f2a58b48c7ae6c38565172a60d1585a909b22d8d06788d0cf11a729520cb5e42ccbc936588228ab0852c42a4890349262c4cb06a5352e2b091a1261712cc549562e972b68ba85fdc137a675692b215919d56d9f15b26c09b56d8f28e1a2acc02458b68c5b4e2da5a5972fe0b695962d4b18f56d9f1b316931eadb0edf81eae0ae21ea5e5a71711a22a5750e90e95d463c7a8af5a5ad0498e72a42e5790cb5a56d0950f32bd9d59cad)
(br 104
(k 7 11 0x2f8a711e5c91a1660cf96332cad1692b21616a424ccfacec691a5c9ce15312a3e88d0e72a62cce68bc834ab25848d16928e2a6b886348d564ad2e451c2c2a391a033ab24886091a067234a711ebb81cc53a96a999a0388d2335772bcab)
(k 8 14 0xb1aa62f6346258b0b16a382acad07395a2385eccf04d95a73a96ac82c4b9011a5cadab0a6a2fa196644b78bf8cb52d530be8738af17256ae21362ee33ccd52559045ada1572b57d0cf335475e4a70ad1710b11350dfb722f658da95c5611f45c41169a9715645c43b21957156485045b9a0abb7ee69795c56109a9715856d23412aac859cb1b1e4982556909528e08917c39926b896233e15c2cecf97763c33e2f916254ab2b4b905ed612e43557d1630a92145ec3c87529c5991a17d524ad2bc0409aa5886a8bab68244d50d5116588fa1822c42c2588b95b413508b5c4cf2f2608b96348d0ac8ac8ba4682c6c79724981d57d073524d51692e254c524811265885ed5917d2b2a59532acad26c14e449790692f25646d2920a32fc224225492cc8105b4895f42b44d840a92bc9aa18f2f2525771692f22bd472c45a4368810bbab22fa56473524ab33517))))
(br 189
(br 121
(k 6 9 0xd99960c133ca355c0956b54718155c6b453b0e33a334568d09472b2e18a4b02bc86a89f17d2e2df83462ace1b5abfa8e0ab60577574af)
(k 8 14 0x3645f87f8344af2764f8bc9620af344ab32c4bc8598e25e42cbb84b1fe1574d40f6ab91a5799e0e70ff5bcb3ab215ea38ac9470d115931c344af59ca5b665983545d47296a159354a708d1aa11a4f9a25d8398d51662e25642b2469aa5d9ce08b0ae9062f8ff2ec4bc3347ab162967f9461462e2564d11595e4ae95e678be855d0b5c416685ab263ae6040959081364bb39c564598ae85f465d596fd173364bc3457706f3365dcb32bc22e5798f2ee34e5dc17d5dcaf7ec7b097868aee57956518ab8bb95e2ee2f22f8af1ec2ee579565d99ea1897863cac8af2ec136234af12f25ccb10b31cd50769965883645f4d54ec2cc1069d854a5e4d9960e95741364b91a22e1365a9aa1712b2bc8bbaba659767385a4a31695f41525a57d4bc39c5d50b17d4bd7110b15d1462bd770c76cd5933d63))
(br 182
(k 8 14 0x352bfb466cc316dc9a969c2cd9b1a736668d7d17f19e2e6739175c40b328c28c22c579665499e17f68ccb51c0b51663164d946678364a90c0afe316182395b365c9b31c0fecd831d9b6cc66d7f0871810c117931db326d9732d5302c2469aa2e66c88b8e184da86a48c78ff364e709f1261462cc5d2c2659762ce2b6d18b8ae663b0e2a626a2eea99960a998e589ca36454cd55bc2bc1364f84d5c36445dc305711473345242a5795f4a30b51711435f5172eccf17d10b5c432251aa6638724ed28e19154d670a4b0e2a6bcafa65aae1a55fc30e3b4cb63c2d2728b4b5a0e55e53b5f432231eb4b5a0d699768cb50cb98e1527faf2dc8b48b4b5a2a57d54c0b9584cf1b211a2ec5f49b3542faab9611870b92d45f4c38c732db142c55d535c563)
(br 161
(k 7 11 0x6a866aae579e60beb66c383457d63c61d4b05c55d58c17d26d4961c2345655d364bb39c12f5a469d712b2c58386418ac8b9aee5995e0932bab88bc8c7ae2be85dcbc8cfaba2e8dab22ac9762e222e42d7d0acb3ec7834476b5e5cd770bcafa97946b18798799121e65a8ac86684d8bac88419122165c4345772a65a9460c8a2e2e25dcb520cbb55ccf)
(br 154
(k 7 14 0x5241f42e96132c3fc5c57331c3b42ba798c683049b3b408d13ed79823a55d1495f4a30a315918b5dd732eccf062ca354cc7026ced2faa481da4d982ac813e7995318e28ced2ba5c996ab879854ce90e92c4c701f446956688ac8519772e4ed32d6f)
(k 8 12 0x12627c6c8182a98b352c2c65d9b273851cbeaba28e15e59ace146a9831e51aa6b184d94755ccf0b19762fa57458c4f95a5c8b19362c65799615d0ff59d410769822e2b1aa66381ccb9ace1715ccc70cd0d52bc2a6bb8b910e2ec0de5dd5d2fa564af32c15eb995331d6f17305c89b25cb9aa617654c30462d7d28ccf06bd97060b2e5dd9154ccb09f19e14e61c2fa25cc3b162b2b9aba579e6ab857810e5d9025a8b10be88121c4eca49791024b9da0d69712e4cb11716a6a83b5532fa5898e2fa172a988115212a2928b8b508d2ba6c85a9965d9ce31a3342e466afa066946c78548b90b915b5a5a35f4b50cd0729716c419654b3abeaf22e25645e57d574cf58d0b))))))
(br 137
(br 105
(br 97
(k 7 11 0x15728216f42d71054a8211e2fd7115711608d0b8b4a54aaea682bdab2b6a08dec78458b39575342ae2bd6f45d7d057ace0af17ebd82b4d16455706c9491a2c78568af45d6f5641b22e9a70af22423c2bc4708b1522e85f81bca92bc8961c15e3448955c172c78244af34e238568a91741b208d15a3795e5488b2256f053ade2fc0de5482a4891acaf5ed6b)
(br 85
(k 8 11 0x73ad61613454722e0d1102b58b58aea8231e8b81a561345472bc2ba102a096b59c5d4b58e71412d642873ac2a391e0fe31639d470b3a2e1d23165cc35173225472bc065ccb3447f0b9996224af51d7f52c11759d7116717f684c7a82057b2e31e5fd5b08c6fcc78c6b5b0e2b209515abe9590892bd1705c8a71a22feae9ea08d3442625e59b29c2f2d18de658584d12bd4717d07aad2ae95b042b360852eadc97135415ed88c09bd17161c852c549149056b7ab48ceafe11215e6591ad28bc86f1a70b1225490688871fc379960468fa658892bd975ad6f)
(k 8 14 0xad0950c79522b48f2cc2b4254569a25782ce598568febf8bc85856b2e41d4a70a763c8f0b58b304e166379725791a19155cdf8abb1e09b1fc644af5fc8716f0bf12a578b58ad0b7ab2095122378875acaf1f43c6b58ad22c61c1a467cc791eab94e30e166568538ad1824782f6378d629c504ad2bce706caba0439824789897e538ad0e710b1bc4395ea38364568be8a488d2d2b582cd6b1bca75bc5245e5572fc55ca386319f5acc88c797d2d65e45acd95ecaf45cd50578c78a4916b8af231ea081fc4388b5bc32cbf0810810d65381aa3a84aafa3e8de57ad607f0cb0fea0afe29a102a0829c7308114ebdad6579ce0ab9672bd4d18d2da50458caba9ac78668b395734263d6d2822ce09b152bcaaea69021672e4bc86688d524738359672bd6b45c196b7814ebc99628245d7f1fc55cbf0cd06b0891f5172821ce55c7056f5acaf51cb1)))
(br 182
(br 84
(k 7 11 0x2ae09313eb387f916a599629655c559ca08d10ab899d0cea8211a29631c855c56729218766c58d8f0ad0c10f55348d685690a38b387994b51d9f2d6d083b49d98f2142359d50423460858d6b0ed126cf90ab8af2688428c79bf0c359c58d531bd08d6856b67420439c8505ad6730c7d5d4d9)
(br 108
(k 6 11 0x1366180458face9366a9222f22a6a485a428eb49161cb721a235aaea821aa39c39c7f204b50a700cd5e4b39966a95e2ec810b595e1492babc8d695d59cb515d0b58fa579361ce0f32d46595e2eca722c28c5a8bb3448d)
(k 8 14 0x5c49d96b18f16b61c54d6f16f30e63de52cc31ea9831d975ad310c7a762de63d5306e4e58395b96f45ed312bd975ad9d14b147149176c78a3ade1492bc504362d6a9a5d91a30e0b1674b51311b4408ad85db0ee08a9a922a6ae9366a831c6ab722c439c668c745c2b49db0e15328ed69a1574e50569662fe61d41091112d08a39412192242c6a089d849b560cb68ce52c6d08b2469a2b486e47a8bb354ae811a1c5b92d4608739627285a8705410bb19a4eda1234d10a59661aa2142ec476a41762bcc30a598711c6c46ab9a6599a0cb136b88d09b90689ce2fe63ccb5c48d3041960a4851aa1b41ab53422c2c982658e70cb04d26cd55c431ce52c4790b88f22a65ace886aae26685ac9db7231e4ecb59025a84285bd692c61b42bc5d8578bb65c9b354b152579)))
(br 189
(br 70
(k 8 13 0x14d0f615e1624b8b086905b15e6a93e9d81bcb90a735415e6a8d12ccf306891655c5981365a8b30b51668586c834966539aa579ce13e5bc14e55cd128c3fc3442b23b9aa4f976052471284d916b2b237a0d92846f5c427c59a926a95e618b096317f31e0d098f5e5970ae9028595e09f25c13e3bb1e5da7615d5a41766ac8b15e1ce72af2a68978d99021575e58f09f3b5710a10729422fe599673b42fecdaba0c128c182328da3d5795640d566c2162c46f61caf5accb)
(br 84
(k 6 13 0x2966582b455d8f1da9d87681163e969344dc8421da34a9a2ba1bf21663c6f1daabae205356927a3e8ad2bc0691061bc912bcc75acc30812e232c5c467d690b4a9aae8b895a1712d2a68b895a378b89da6893e18e32cb1)
(k 8 14 0xad0b5a92538b582f8d78de45ade1165f98e04598e40976116244395b90f618f1d5590569ce21414d4bc8b31c15a5383e92214e4a9e6408508b50c7ad65985a9e616629a4598e15d1ca2b29e885284cb1bcaf35406f01b0deb59161027995e2ec668be96b034ad22fa2c6b5a926a98e0b318e508a332cb1029a565671d731eab9da6593e09f28431e519963a40b9ade4598e2ec1590e4292568de458ac8aca924895e6a85accd15904895eb5aba6c9861960ad85e4a732eb58b59027f98e1fe5d84587b07f99639c7508b0de08b1bcb518e358524bc8fa0d29894e2ecaf3540d6578bb19a13b55ccb12f22e26ecd98e4f81ac5395e2ec668b59491420b196b5c4a49161aa534815e4cb2c411627cbb0972d62d6978ab93727cc730c9b)))
(br 133
(k 8 15 0x3946cace045ae6b48d92fc1af10c45ad65785c5610658be98e97ace5d86381da658cd5e432cc1059ced32c66aea17d32c5c4c11b32fa36645d7128ebab3e4f815227cc35e40c36445aaf2c597317d2e2c38c3ad6049b1a186c8ae618e2e661b2e081126b897d2d6c3b7e29a5f45f5710bca9a31a575710bc9aabe9261e632d47018ea4bd67cc735ad9f2bc32c5d8364204cd3cc2a4c31791796bc364bcb0e6595ec7aae022d911492d4af35411a579b202baac85a8de4595e15a564bb35431eb88aeab25acd930c0509aa408acb862e251dab2bc16a7285e5cd179204599da5185c4ac9da5d9962d6382558b59b21ab12a6c9690a9a2e5741492848b14923d7908f12ab4afa0b634e2d48b5ac2d6378c8b7eac9aa63ade2de2de4b8bc9020ac94207d2341f4364b5284812bcd50524a12bc5496216a05a56b2bc6f61cb984d8508d22ba6c97e0722fa5ace52c4c70c88b515d364af39d63)
(k 7 13 0x6346c8579570a395ea58d939c1ea2bd6f05c49f5e55705c4b595eb78ba8af55cd930c1795fd570d0afea584286d13b0851648d06d15a1164696613e3ce2bda559c14d59c535b51a1675692922763fc55d4734abc8fa688ab94b1567282d657aae6c9962e653424c126c39633fd531635ac12e7f81d8de24c126a695627cd107d364c7)))))
(br 139
(br 105
(br 87
(br 68
(k 6 11 0x2147d11a548a08a691a09a1f4852e42d64699a0b496330e19a42ad6a18668d6040ad2a684389328c1bc4990a3e9620a310ac79492ac2b42a5350a924cc3)
(br 189
(k 7 12 0x4687d2f208d254d904a9b22ea548e20b92ac6185c9625184685ad792d2738c32b42541564a88d0b92c4a30d103d2e42ce588fa234564cd214254468d93543546195a1881aa5692a19b15978d6f25c204c08d7ac228e6a42b4409476fc186ac94710266af215912e56ace3e85bcc7c0604aac259c51d7980dd302147d2a44a8ad6cc63d631ac2fab185dcab186c09574c41b08d0539621365590a2b415abc8d935473)
(br 200
(k 7 11 0x2e4214a909a14d2e459875085166b391a17214d2345dc85564cd0a92b411a214b912a1525682b56f0536036add319b18163c59d876cc6b468ac63585c856952988668b19ce354b306c051cab70d8b2860fe179234bb166d9ace2ee1a1674172365b91b36ad7159d870a9172564354d955c30e5dcef10b16124d9f58c73)
(k 8 12 0x2ac62c1dd7d58c29c334be97617231a6a8b142d6b28e2d62f23343557d62d570c6b562fa17d72cb5b1acf8156a3b3e366dfb16b3815a2a5a11632ced9a9a0cd2cea698d1ab75c29a409356fd71085b96386dfafa2162ac17642da16bd6b61c31a1b2ce98b5dc634c5ace58c2ee68d811772cec685dc2fd7d3bd8b55c5f4634176d78ab5f5770abafa6056709aac22aca3b16cf87742e4d972c2d249b7e2ae58cb3b6629a63429635bae0b94d41f4a1926dfae20aeb42409355dc1dc50cb3b5e29659cab5f4b5b0ee9835458ccfb1612e254428d561c7d1ab2f215651d8b15935217cb3b1a46824cc32b5bd))))
(br 108
(k 6 9 0x29c49afe0ba089093174a923412a59ac203e8be5389516d024d6758c24c5f534a9214cf029c8d5640be5399e2fcc3)
(br 164
(k 7 12 0x2445884d8ac89330cad063ccb979354569360932b4c306aad656456833d6b2c4cd0b10932b433c5884295a66862d3861c61cbfae25dc15a61afad582b55906195abe8588619de2fccd5e4730b198716d3523358f0c30568f22ecd55f5ab033c58ad65f4cd0ad26a61ade0cf0b4aea5c4b133433433c558b64082c49b1bc2b49365c89)
(br 171
(k 8 11 0xb3986061afac596760416d4c5bf19a5f4186b785499e1625face1c3534c09613161635c5430b6b7e33531724b905399a28626cb905f58b2860fe2b5672e4e705391a11a688c10c691a5c8b38d12b4c356462c66861afa34a6cc2a5dd1af34a5f5c35fc5f811a608a926c26c26c499865684d86785f9266183bc930beb42549ce5c8618cd0935f45f8e6e98538b90d51624d8b8ac60cd386b88aeab2618588d5214316538971862b21596cdbf26ce75ec2b430c08533dbf2fa4d95204d9ce24c751c314d63c8d18f04d952678b1214b964579)
(k 8 12 0x172b3858ad62fa162b58bcaa6c394b02344995a16b5ecb126c0ad24d53024d7d2b56330c0fe2fa1fc174d4926c3a862fa98862c61ccfaf20871fd975341522e8ac9795ecad1f4b90b0b0e30eb5821d4309733e0ce5db16b1b1e02c47d262d4824dc7376126d5afab1812eb1b5630ecb8de0b126c37e352d5ace5c8febf86180dca926c2342c6a690a15d10a12656563235910beb7a0932a56701f4a1952bc833966a58534a92bab18ba0951822154303f9562147d5ecb933ce7)))))
(br 97
(br 171
(k 7 11 0x14d284cf1ce0d51b20cc8f61c11e2a46aae24b8a48478a9364679461721422b45c8a95e4286ba8112dc9aac3a9204f9422b45caf214611ed5a9225afa19e30e304b90cf08d345494d40ce2bc16a5d9062fccf0568b891abc8bea9268842c7d1530b6a9ab891a6c9260b915ab88569a20cd28431cad2bc284568508ad2fabdaea0bb234234d112e11a2b4e730559)
(br 177
(k 8 12 0x169364146bba9208f61c3645f9460a95d42e56118d2da6a92eb88738738b95e425c738af5a439c286d0aba0cf3d5711757d023c509535259d0af0a1525791612d22ee54d7909730eb697b234a1812e7a825c7d15a579a20ba5d41423e88d534d92a4ff0c787d18e1532e2469821de1cea189b9525a99e16a2e211e858fa04bac25c8a1234d90ad0af15a7786386d18d2b4a90282b4a9a2b49104b946b091a68926276276608364a10cd177234c167405d1372359d33456a920c133c668508b091a6cae20af3bc25d4334559)
(k 8 14 0x142524292ad9fe2860ee23c13e8586cc9f11e468b8ac249972216126a19426c8a189f14323c7f9aa0ef152ad9670a90a1ace244b091a498b088d08d52535344346ad86caa6638778b892e14d2a4b899e13e3542d27399ebe84f81dc4d9ce116304b933d350bcab659c508689771872a4d93fc2b40cd28439c8d33cc106899e56d755642f23643fc4dccf2855b31c2242f2ae84ba861a22fd673fc9a89a9610d10e6a1868aceac95ebd8c38ba8c13446a82e4224c12ea5599e2ea1521a29aab60ee23c4bb56a485f4aeb0e35619a234c10cd5d4cf284284548549fe564d9169292175565370538ac91e7a811e608aebc609a982acb1e5589a95d0c156537284cf1350548fa2359d07d11a7a9a22e22a42a4ff2b26c94611e0d93fca90ae9423453531c3bcbd868a6a2f6ac8b089a9612f6acb461523bc564558d14d5d32bd6f)))
(br 99
(k 7 11 0x2bc7f97f406b58be93505f57733d6d52c2fab690b0af0a12f616f56cab162bb8609361ea3fc4d82e4d11e46095251b462de2966086cb0e0d90d92fd870c898728c28c2d956b7a161fe146ab8bbadeb6aa625e2def586a97e1c715e2ecd51792c58703d96916b524d5137296679361622fa292cb8a097b4dccf2a563)
(br 103
(br 81
(k 8 13 0x18d0c15e45a45a95e0beb56cbaa6bb84d4af06099a0c13d43946099abb8ba9311427f8509351315b4af68c2cc2ea7a9de14e10659ada2da65c1755f4f52ac65daf5dd535bc5645d4609ea364162bc9310a6ab25095e18f17752c106df81b2a68f552d771ec2ee7f97d08120d9b0ac9ea2b2c795657a86bd82ea304f519abb8112588f2394564c126c524bd866ada5787a979057b1e35ebb8de16a3044885e4c126c5e4254791a257906a18305592fa17930444936a9aae0b78be7f8af34e162bd855c9b2a62cc5d16a1a214254cc118f10b2bd690ab9821e57905e4a142ca19b21431ec564c78608b55f50b75c83067c2bd7750cb6b3a05e5cb67d432dac68d0b2ea58524ef1715ed3710b0cd36454cbb98f52454d572fd63)
(br 93
(k 8 13 0x2dac582bdbf55c4d40af65d8b0635ddb30ff09a90b224af5bcb305786b497926cfb161a105d4815a45255965c5658d6ccc5aee3160a11ceb59362d608d304ab03d9064495ebd8bb8af1362b22f6bca9605097d3049b0c691a57906aba860b904316250a161720ba7a84095ea18ef18f0890d51759f26c59c59c5e4a15ec2f250a160a11627a858972a185e59f31e55c9b75c2a42c450cb31427a84697b2bc1da2baac91a5ec59cb50609522faae8ba5c85f476952152574b90be8ba6a93673869d7709367c08367db316f18cef1a71675c43b58b05c9cebeada29a3663b5771771deacb2ea58a08b896b22c5085e5b70ac9495ad6f3bc15eb88305795ad7b4dc216c788585c8b32a4524284598930dc9b6dc1de26c830ef24d9f05dd7d26d572fd63)
(k 8 13 0xbbaa650cb08a98574f550cc11770cd17726d752cc5a4bc8cfaf662ca4862d6d54c096c58d98a91b350d6319b2a6292449365991615d2fa41811a2493614226ce71df2de0952e42249b046b222fabc942e1906b1829abb8931712d432eb48b5af22eeac8ac82582774c218bb906738cb8a695234232e67d6b5e59d0ac8d6c7af6a19561df5b45c4b48b550c07d345bd3a627c2fa584b8a865ab160b55b4e194359c42c2e4aca6ab783e88d3221ce2964481ec710710de4696aa185a94b5b5632ccaf)))
(k 8 12 0x6cab606cadac3a961b25182344f9a2161234d52de5986894b0ba166b08bc82b4d52bd7b152b19762ae03e8e65d8be95e54ca30a99ea1461823d43d58750cbb05aaea30416a2b5755254b02f2be9462eea18fa5795607b26e5184094916b5e4112408c62c63fca304b902a19761571372625795328c9f3345240b5525632bc559aa7782bc50c9b2ec27c27caf2cc2cc50cb197629632e57810257a8615e2fd632ec695a42eabe9571530bb32e59b0e2da32eb582cc5db2ec7ac6a4865c7d1530750fa57a960a92bc1ac4982a49367d4b2ccd10b19760b191a13e24c2fd63584bb2e417eb182e4234a11611aa4a8e612f1ccbdac65d84f8951aa52c2a5632ccaf364e7)))))
(br 177
(br 118
(k 5 7 0x159284cd08704b8a321d6f102658ab89b19a0394b94bc9332cc7)
(br 97
(k 8 15 0x588a49c328410650ae62ba5a4575593341496bc5f99e2fa2fccd28c31e126584830932fcd516b08d5645655d334af069ad207d24ce916b36424c4ec7aad23686985799e19e34de30bcafad582344995906795eb5b72342d59b21675f4acae60d8ace2e45ad593d42d6ac8e92bc6c4564d519a508b68b0975334d963d710ac94216b2fd872deae85d4d49591734ec27ab8b621b92e25a8579698043546c8d36a56b63d4922c1de5cd690a1364368348699720b934de30b96ac1f40aaa69426c84b8b39a661d570b92b212f284935cd710b51361735e4ac942ae81a6b58508ad56597524c706785695e698634d4ae20d95c58718d5041a633dc31a92f226c568f219e34cbb5f434d6b1742bc5f832d4d17229a3625058f0af5ac8d16a678c78ae98f65c6cc1f44695eb59b23782b4af24ca9)
(br 88
(k 7 13 0x6f571342152be812a4199e14920454996040af667819ebc8da6598702f99633ce72ec0cb2a44a95e6986998e17e3d45e4beade2c215eb8815e6a57b4f466ad2c78c7961031caf6756961c8b5ac62c3781f44495eb582256d0af2358f0d495e6985798e33a5e4b3996a08a98cb27a2e2b68cd15304595eb892629209715e6aad215b5a5870a9196a0b1e0cb1aa5dc3e2ce873b6256d875a42a5795f40d526c6697631c33474823569524af5acb5)
(br 103
(k 8 16 0x16d684a98b3ab214217228571152be8be8c717d19a27a1cebe95213609b5c41caceaf22f2be90650976032c9b1bc6306582e2d7bbe70d7b28431e5e4be942728bd92a4182557b1126995e0d7b3abd8c697d5bc1a65d81ac6f106224af63c8b5ac34ab881965cd9d5dd590c5adeb58286508a95e57d5742bc254b906f18d63c32d6b2a5411710ba943352335710af0af28d4163c142b88a918f5a4ae854af2be8298102509760aea925e4a10a13940e21bca122c304952bc835acb5)
(k 7 13 0x2ec579490beb5654d7106388f15a5d81bcc70379a6bd81026691a2921cabc9426595e16f30e63916b585644d831c8b2fca1037b0e19d56437aee57aba049b66d6849810e418935ad492bc142d68c7b2e2ec0a15acd92bccb14931cb504683e8be8a12d49305e450ae2c39412ba4b9961412e48f026cd522c26cb52fc35e2fabdad630eae824d492d419d1f4a116a05aad64681025d883126cfaba4a82045c8fa548b58b4b0e459b20b91f4d32bce7)))))
(br 183
(br 97
(k 8 15 0xd92f65ac8b08b3cc28c5ac558cd2ec5ac8b50c63cbe8284bb565731c3060942334bb0cd0aeab26c8568ac8ac8d96f4a12ec8b033850916b998e3082d24598e159284ba8cd18e05d5a48b2ec0ee5a48b34c0bf2a4d30a110e3bcbb034c284cf524b49166385a19a15a2b2509160ac8eed182848b5ccc7185e705d428447937304cf19a0cb33c6c952159284142ac99a31e564d922ca302848d304ba8ac99a2c211e2d650aba1356f55922c364a92ec1726c81726c91e2fa5acac942d18ac8be95922d7331c2b45c856a923640fa5c8ac8b909111ea495a63874856826549a6e6834d6b0a926ab3a6206aabab88a48ab952c7815aab8dfaba2ba25ae2be8a48a4aba2922a43a4a4aba334cf02b54922c59869952468574de90634d690a90549691f55d15a1421822b4a90cf2cc8d1bc34c524ae91625ad608d16aa482ba548d31f4e94d42bac897b1960fa16b2848b08d2cccf02459d57569564af)
(br 87
(k 8 15 0x51cac8acaf62b2c88335612860cd5ec449a60469a6bd8469966a85f4669a65885f4cf0ce9bd5e48d3cc354448604d79c73cd7b22d6b0cd03a56b2b2bd8bc8658e95645acd92842844499a0d35ac9a9526789a8e90e92a4284cd2ac2845a4ac92a31c5d8ac8679775aca3af6142659aa1372842c26c8c1254558bd8be859a6e508a91560d319d5ec9517b244d51f40cb286159284b370c6999e3cc8d1bc31c558f31712b25cccd83cd7b5accf22d5d0ad0ae86f34c33cd9224162b085f0ea65a8219e2b446868d7d12f2d6468be8cd51d691472d6ab81d2b8afa51c2866785f5493cd6b574b5)
(k 8 13 0x2ea1165c8564ae8ed0cf504bb1e6b98b5a8618d78cb985c8ad0cd57423d6b1f41567a9790f55042c56b22cd30d518f1696b42d458b021a6b599a12a23425c458509571963d8952c4b912c2a6598bb0588fe23cd30ab055aa66a85599aae8678b91753340cf2cc55aa63ccc71765a831ccb0cb17e31ccd3b577059d57142364b9050af63b41b2ba96a66811e5d8ae94667814667896699eac581ea284ae94107aafa5a99e13168c5dd5332ca315717512a22cf51a32e6659761ea67c9885f4950a48f55f4a90679ea45ad60ab35466aba1ea32d4134c87)))
(br 171
(br 87
(k 8 14 0x18e2245b4be8b118753444996159302ce85e57b6fc2a4b8814444b5e65d492f2be8cd34c2f2524b119a31c3025e4752fa548953cc39c6783a57129265c285795cc12a6a84499e6984d8549967984a8c11a12a45085ecc39e617d3a4d36fc6f574304644ce8cd182349490cb1493161ac2248f34c564c59e6b5850c50972c38698d519a1aa335e905688d2a5910a68d631e2f9bf19a2857b0752fa33428ca132d7929c5ac284ba9b23a43a46cb021970e93cd6b5242baa3824ce50813cd6b04f8f319e31dbf1875f466ae2bc96a0bc9595dc5f4bbae2524d50b111a2baac99a1593345649a99e01bd4d28571159574d927c3ccae828571038942aeab21592e2509b216216a478a10d32b54931c4f41713a535032eb8912678de3e81bc499a65685685099e3648d2a4c3)
(k 8 14 0xac8baa922ea6c9860d529c2b415a5cb66619a618e1967680baaf63cb7228ccb1d214d03665c8fa634935c587364c301b2638932ed730d90d9604658e73cc28428ccb1d20b6b66b8959364c367c9f05a89f3342c4ae82e4a4942366bc96a658136bcaa617754cb131c1dcb59590ac99a518a48cd31cc33bc29c2e2564c32ec32c334c328c30c30cd323c2f22e4668c39b26189d85699a02c2305715e5d330ccb28c2b2049ae2c39b2619764fb1e0d35c4366b88de2929a8b89491ca1b70a30a330c5d0c35ed593042925389534d5d05cafa171564c11ca2e22e2c78574c156429a0fa4f8cb182d58e519134d7d734394565751ec30c9b9730419865d8548634b894d5eca734db35e41865a97b17517530cbb08f04aae24485e4a75ecd35accf))
(br 189
(br 105
(k 7 11 0x575770b319f29cc7ad6095574116cf9775ac61ace6781aa2c45f22c538c32fc0fadf8cd0cd5d43355d0678248750f52bad49222b231edf95d09ea92be92a3da1aa2482f8e398f125bf0813348d1f41776e4c0b7e346cf98f29c0568de4488d2a4c35acaf)
(br 87
(k 8 12 0x1354dcc309dad25858717118f4ec14d4ed69204ac872836453a9ab48b88e5565475e45e4ce879aee1024d53706a96615279a8eae861cbb9bf05389614e51c7b67cd5041b3e0a127a335af4dccf0c39bf31e364e71af31e67b8609519a054962c0b7ebb835edc99d58587066b86c79e6052537284cf18f2ba11a5d54935430e234379426c85897509e1ac459de12213d19e508de1061f4668d20d216a334cf234b306f1492b42ba458354a115a37922638dc8a4c021b24193504699e0cb234d91bca930d6b)
(k 7 11 0x1791dab396b38628c26aae8cfb6625e19a778e618718c39b1618207f334e518f2d2c3a76b98769b314e2b229cef0ed1593649f1730830ee09e45b6e0d7916418565675cd9f33cc317726e16706bd755dd6b33cb306cace5acf304585f67cc585e4cf0cf62cb309f0ed4bc735cc284524564b594d2845ac911494bcd50910489660bc9562f2b9ace2d69b9424599e0ac96b2da3e97216b61c5ac8b284d930cc7)))
(br 195
(k 8 13 0x2c456cb393e16b1dab889f3342c4e504fae213e668589cad48a90b11522a62a5971531536ac2a66a9ea2a6c08534cd14d0a130c578e524c76ae63caf218609b162658b5ae6057b3a5cd6b1a4d5026cab32c579cab485785f8af35430cad93e2ba27c810358ea0856042e4791741723c8b3a5e2bc7d24c15e6a8c35acd90d92f209d9b324d730c350d690b49af2c46185ddaf2bc2ccbf5ac24c668d393e0e96045ad69244558382b898613530caf1732fdbf061ad677aba13518d15e30c931793b417261a6eb983bcc31cea186a8e70ed1aa49832d8f0b95c4b10d915e61ad6b083649f03993e0a125c07d2da499b24f986d9943015a284c331d2f13503998e30db305f1351da61ae22761b261b1e4f849831972334bf5cd672ec02148b12a5897233415ab98d930cbf091169186d795d09311a1260be378a72542547291232d612bcd3)
(k 8 13 0x54869c830d3906b99661816fc6b43d5a35f48f0870831ad6fc5e45e5af5f5bd08d32caf0b4b822620cd20dc15cc335a3089244b094e11e15e5498633a5e4658daa01352a48538cebd269c658e1bc2b0b1e11e1526184786cd7922c3225f88f0bf2a4c363d5b0354f518208d39c394459412acb923c3025397e055b4662d5d08907332d6b093039b1623c7519a5395ea382e439db30d578c8f02592a1ce5885c8872a4cf0679692555d1712fa1cc1ea31ab9a62de85f5b32e6d3856495574364668479ea18d2a5315e48b0f508b1716b4a6863db35b4b95040c72b48f1260bf2a4d930d67)))))))))
(br 143
(br 105
(br 77
(br 139
(k 8 13 0x54cb18b189d5842c23c8b68cd24414658b022dad48bb94b724c7838458ac24e8668bbac2b19722a62eeb185354b2ba54d4114d2ba16d534ccaae2aea9b02548cd82a4e498166d7b0c39b62babea8654c17d2757b17d29a13a3a654d4d65d8b52c3922eca5926b1ad20b1152678db0c5a8e28ebd8366bf9775f56372467436c6795a29a172c39ce2fa1b362c932ec2ca58c58db382d9752c0d24e8739650d51a4b9073a9a674a95741265c81742b99e2a649952051d6d1c5b314754cb160579)
(k 8 14 0x26a29c0dea588d08d08d5b4be96215b14752d9b2a64585f4c59b32f6a3953061d656cc5fd5352ca75e4366ad9871b30bc89d15a58a8e2054b50451c4086a8b912c65cb1aa6ae8296409621cf2aea995207915aa583c99a33654ca929c28e548a3a96a086684a84099a258abaa6ae99e29a28216ac3ab609d69cb2850ca75354b15d29ab18336a5a826785b57f0b4a8257597033db3604aeaae2fa5756354c2a4ae85a4ba93a5742d4754752fabca963022faaeaaea392630250c2c2a6a9629633452ce70930669722a4756057905f3520be54a821772f22745397214e5f81746a8fa504b3574db))
(br 87
(k 8 14 0x16558c17568d65161346a0ade031ac5926a5a8228216318d5d5dccf032ea697d52cc08de2dc01b5bcb766c2340decb9aa1222541a48933c2826e4b92dc4b0d98d99025f587197040b425f57758c29a5948126a5f5571632d25e45944d57778c5f49a8b766d6f18c1a4a085b9652345941c4518a589259c5ba9a589268b833c29cb16045f41d2be99eae86a8ad16a196aeac6096096bb8b294126a1aabe8de0de2ca5a9410a097d2a4594b09728b96eb7a160cd604ae8c09171b30ee678c08d1aba49b3e2fa2dc4b8688e4af266867859d9d2dd8106316e3555d5ec59446865c6f3541c265c632c41ac534bc87608d5e58b33c0d55754d17d5e45f5c90b12749352d47)
(br 102
(k 8 11 0x8f36c11e5999e17b2deb296e2a62a4598a396e1472c6588b70bf33d7922c342172b28b291a6d8234db19e2dd5d03c91a02f86da9a5482f8f2469c21476043c962bc94e0b4aca5ec812de316a39a22c654c275470a9b325485b4971b628e588b296e5c822ccf1622dc0b75b54d2e58105497e29c28c5385195a678b29770ad1632ca4bb1e51cb10a308d29cdb0b7b1658cb75a419ebb85bac619e2c429c56b162fab19160792e4072dc8812dc0e2688b728e5892e0b167c16e658bf2049d0b71a207917ca715d2fc8d5e517)
(br 92
(br 91
(k 6 7 0x6cc6cc970972a414712d8b2eeae8a68a69772a45dd5d58c5dc282bb9aa3363362c2c7a822ba2da5744d5945957762d6f)
(br 88
(k 6 9 0xa345c28ca71946e4e492a0a33440e617c6709728d1713409129d4b07351c34409152c5f29ce703c8a75e4a0a163322c6122a0ada2c62965b54d5a41675b56f07308117d4b5e5172b40dea08b48a345c9d)
(k 8 14 0x17e2ee5182759f1525bc5e44e8d9a9aa594e2a61a4594bbb42ae8568a696f42c0a08a99655e55d23c7d0ad1468b81897706312c29a2e8ad17ca736c5b45855d14b176569ce4082786f32217e23c1d4a71742f2a5aca22e50429c5957952c296d9b0e2f8a09870a994123d4b1cc2ea27465cb0af2d98339673525d58b05a45d17328625b16179594175676cd870b3839a9a29ac08bc94d52c2e62eaba1c815a504b569c69cd994b1ccbb14b14115a23d6702b45f11eb3bc615a19c53ae6c5b3e15d1745688b95d15a23d8b14d2ca5dac6738b68b4a9a0695047554d61cb18b1b921472b43454d15b61c17d576042824e853a9a14123c534a72b54b3849302f97d45c17d45c9715729c0e767d4124cbb0970e729c22e29d4d0a711e25d7962c16d504b311708bb66a0a9a1876cc98af2398a985849745d6352c1bc244a72162da1bc2eca745d6f16103792a2e85dd611a15e47d574d5)))
(k 8 14 0x2a614d2c5810cda82a582b54116945c970a6a2e15a535412a40ce2a66392611a5a8bc94914116a6788b11e5686cca98db1ccb196608b1792d2be84597d62c4b08baae61c1e4448d962c2f2a694167c5f14d13a13a5ed1714d24c7329c2c25a4ad96767c2d45246c94e0a751c2f258a9acf8162a689d29c56b16a5828e388ad2c451c5242d456af2a58d99a761c9316e39b020beaf25381ccbb9668584e8ad36c2743996eb788b89d18722e0d9a966fcabaa62cea3af216e2244a93a2e8a08a08d15a433c1b25390205f29c688588cf12642c8b67d7953445c33e52c1091a1a411607ae494b674815e40e65dd7b06d91a08b5e48167c0cebc99f1875dc056fc0e72059f0b75dc29a5f48158c391532de2eec0aae2de2a6b185e4a094e0de2a64096a2dc5f09317e2dc7362cad2a4e1)))))
(br 99
(k 8 13 0x66c42c7fb0e17b33d4b0e12161b6a595701fe4bade5b946d18322b6a2e08b972b6ac219132e30e85b42345690b70eb96e5183845b9725a52f0176cbbae6bcb71c27f8b4876b5e61d0b5942168b85b4a309730e85ad2beac6028449aca5b849a6a1424d42824e8931e42cacdad2598282b796e519fe0e13fc5b8708931632dcb91b216f2dca305ca6a1a2334b72ed2f0b28b7a82708cd9414d4db02bc8b2843347914d2cab48d908b0b62cc2ec932e50b5cc36428c245815fc2d428c9165c5a4366cb98d5e46a859b3a70828c85b16070b02bf84798162c33d9726d570bf1b642c14636d3506a966709feb7858828d9726c5f45e58d0c6926659c20b125d0b58d53)
(br 93
(br 109
(k 6 11 0xee9d8a1aca2ae52c0eec394b28c52c126c394b2e54345c197684a900c7ae6b394b6cc932e58718729631e5985842e8d49695958f5cd6f50452c52cb30892ca42c3fc21cb94d57302f82f93b204b950ca7)
(br 103
(k 8 11 0x68413649a9a25e26d7d0931fe2ea1fea697d2a44dada17d2c25e58b50c28642ccd15d19745c9b16d3fc534534b2ada1462dc5e50b33457465c5f58b0499521ba2e4db6e04da165e57d25e0b49368b8d15359f0bbaba2866886c96517d386448b2a968b95eb185f4a326a2ce19c5ccb75945a422d79051acaae99a031ac667d170bbac6ae93622e5dc2e6408b99feb295ebd8b69650a1af2be81635e57d20c2f2beae685845c9b08317e5cc810bf0af5cd355dd57)
(k 8 11 0x16315a2de598568b30a4166b186cae6b08b281ecaf0c7a764bac62922cabc966bd89b022c8d3340ad2357b0a495a9a9a2588276db8af5cc1972fa5947b0b096563c635cd6f191146174574106b2af2d7818c5192e2cab9af62e6b6ac65b88582d50b20442c9302d42055d20c75c204831264bac65b9960b95cc5cd6d18b136a1859db30b95cc2c26a8a695d2c23649b50d871b313b1b22e5430d9172b9af608132c524d517d11616e5cc8585b47332c45acabc850c42c951b25c8be8409724da2e0a9684be8b90bf3fd5d58ce7)))
(br 81
(k 8 13 0x5dc5096d2de5b8342ce87a2e6668d098f17712642d9f0bf1533fc2fabc8ed26db71651735dcbeaba0a98faae8cb9b733e769173356305d0ae2fa0a15e48105f9423049b57405d1bc5f93654845c605992a45ec594695e4a499aab8d08448bc96354ccd15326c2a65a8a391218b32ebcaca0569fe5a8a4931224a902cabcb16a996326d6d1ad09b0d1af2f1aca5f57b1650b32d25e57d50d4b33c112b08c104d1121e49b15724c21652cabb4615d19a2e50b58c870a58bc8a9abab19360bbac6ae94b2bccf32c5045744d8a097962d530cd05e4a6b16a993605358b6dd532a56d16550c0a5aca4d8cb08594e6695a2a61363348f30413561c335430a1b72b9aee14b50d650810fa3b4204dc94ea9972ab821c7faa60a990e62cb95045f43fd530b905c90e65a82418a98a9286a583345dcc5972d194361c18b63d650ff54d735bcdb)
(k 8 14 0x15311e30458c66d9f16323ccf0668a9136b697b15315358ce132c5f458c58d5332d5722c5845e4b0a762f2b296d0a19721471b32a6379aa4d8b298f2ce1722a6ae80b92c5ed16aa181bd2f2cabd9a215d2dcd92cd6339c33424ca919726c05ca1626cd554d57097ac25ec2d4568439728582a42ea5aa165c8548ad0392d49b39c13b2d49b04d96a859aa2160cb9af21d0b59414276a5e2c25fc595792fa2f2b4a765bac66592e1791ecb18438bc8e21ed6f0d10d1524d515d1795cc20d7b1791792a45dcd097d575630a39655e45cd5d2c61772f6ae86ca966a966678678679b320427642d795f431a688e49655e44ec6bd77574b708d172216be93528e0de296a39aa33cb332caf)))))
(br 137
(br 105
(br 103
(k 8 13 0x57857ac61662bd7b33469c5248916958c1ce234348812bd7b2a423419a558ad0692a5491b21520fc25444b8a1523348d2bd6f09b15610b2bc5983c8ab1652f6579aa4a8b595205f4e92bc5982c259ace6c92a28e5aca906aaca668faae82de6d97610b5bcab02a4ad26ce71b212a1ac5947d0e216b2ca2247d1634c49b0b18baa960378d6c7adeb4852c7d564ad2bd1708f0668a969c334ae912b583358f5ec62ca3a9626a336bd8b591212221c63c7d2622f6574b3594152c79470549020ac31c5a4549020db361f22a4b28895acaf16b0f9204469b2b794e15e2de15abea6a0d1adec78b783e4448811dc738fa112204af5f5650a917d5742f2738d90ab2bd4b16915e3656f51c11e244bd9632a458c158815743e421d7d04695d704bdaca0a73e44495e3656f5acb5)
(br 85
(k 8 12 0x336a3845c9739c15d2e49707d1725494923c1769a86fd5d19ab585486899a10b1cd810ceb86aea8e5782f2a391e05dace8b8bc9993022e6d787485487aee97551caf52c15eb382ed672b69a839d671792b6bf98f5942ba3347f1490a963c8f15d19a31e3595eb5b0e11a3620f22d45883e8ad2e5810d896222c66da931eb4b8216ab68448aea1615a10e378438cd23c5f5355ac36c22c478598ad1bc9a8448870a91bd975ac6952411a11a6883990eb58439f70bcb365ad7551c2f25b57d26a2ce5e54b09aa2e858be2ca52c63d0b05e57d68c63d7351c1652cc635312256b1bccb0b517d05caf29a8baab28b81a2375c331ece8bcaea09ab36b38cd6c41125a8d52ea4d4b6afaa3814ce91c55d43e4bea6a11a334574a965d6b2bd6f)
(br 109
(k 7 11 0xa4b0e5f56f5ac2b406cb824d56f23cb917f2c60d951c3fb3e13519d2fa34a920ea6cade598b59470730b332e4a859acab785d837966bfaba3e809b2e47f5fc0deab8d95bc2f26c97e8b85ac6ca8e2d6ab819ac3ad619aabb1e1b25f844837aae18f2b45c96d5945ac17c7c902234d95bca7)
(k 8 12 0x5742aeae95e31e57407d2bd5d5641666385a98d2fa16629256b824784382747316a2faae8de57ad6b78ae86c8b916a0b52ba3795eb78be866caf52c64417e29c2d2be95ed1b822d25e56d5bc8751c17d0cb2fab594e0b4b1e538bcafa2fade1b21769884eaf25f8be9470d605cade584a59023185bcb094b2048715d17d0d618c584bc86b262b5ade3795e8b8302bc9162de3b8344a5b362d63595e1472d61bd7f19b2d6b7863c632d615216563ca396b5e46955c10614c8709a94718c5bd6b4c40deb582a4d114e318d657a2e16b0b506f5ad495bc2d45395e8596205d14752c29c14eae8a92d4810a71472d65a91a05a902234a963c8f0c39661c15e4c39b32d64d85754714718c970ae9361622b4971fd7f0bdad625c2f661c61ca728e5fc630c394e51ccf85aafecda96069152388ab90ec08a688f0b30a38a71f4b93555d2bce7))))
(br 189
(br 103
(k 8 13 0x9517917d5ac615bc284cd19f26e12a2856f5742ba5ad350b59523784a837969234d5031acd952b58b599b574ff2cc5742a4811671422622842845b2048905e57310b2d637ade2b21428ba9615966cb5aba4699626e3025846743587f9592854b2c68b8674b29bf1ec4dd9b574342714608a72a43029b8813340debf8c086bda1525375756b26caf00d2ae9222ba4a9660a159419a14eaeaca4082d657a2e34936638b385e56752c26c58819c830fe4686626a196254509521da34e7f9b30d153422e57ab2468f6095081284831614dc6fd5d0812d50b2ec2bc45dbf08b962c785792f0b29615bc8b92f6fc284db8bcaded38b98978cd2bdfb1ec1652faaea6e2ca137594ac91a2a56f0578cb53415e9b83fcaf2de46aca11aaca96cd80d9152ce8fa2b6564a145c53463d652b2bc89b9bf16f66d5d42ca3)
(k 8 13 0xc14ec6685097e25e16d0a1564ad78442c42d59304cb059ade05b17e9d82bca6857ab23d861cb30d929c57a764697612f29c2fcbb04086f45c0de9784086f45c8d06f1612741791f4b090216b5bc6f2350b2bccb0bb0459021bcaf0b308b15e4082b48b0b5a6e598deb785a46915e1595ac66d4b0b2a962cab59027f936639aa06626a11ab28f619a5845cc4dc7b2bc4ba7616f136578b089d9aa5d97e0973fc3fc8ba6a2922fa0a4a6e45ad6b785195e8598e58842ccb0534b59521bf14e9d96b574bf12eab87fa9609b284538b90509824681fc589826e82a4b1344166538df98d2b24d8b599f10b14e4686c85a8d629c9b574d52bce7))
(br 182
(br 171
(k 7 10 0x63c594ae8549a214722c5ac93304af0b5aba1313222d4a91a15748b2fc15a5f8a69652ecdb18f3025245243359904696a30e15ca93e531199049952c0ace0bf33452ca996b3043b47385d89d8b7a16579aa5a86d85f9ce54af2658568b785788b97e4d9aa22e42c42d492c4c7)
(br 177
(k 6 9 0x658cd10b2eca696b15315334463c63cbeb3a31e5f58b45d6905ad876754904d85d97ec78548bb2d4524ed2d69886c82ccff6e432c8bafa30e30ebfaca5ad79)
(k 8 12 0x2bc5e457b2e1fe1a2704cf9732bc658be8d917332c4c4c595e67a8e0cb5e406796632d9d5e48d065a8e54c62cbca9a54ace0639fecd85996919b5e476a9a08916a5783445a95e7386787c92e16a5e4ae95e65a8e17d5e425c63b02a9afe1a226abe8344ff5946584bd6707fa962d2196bcace276adafa19a3644d8bc8d92341793b48d12f24ccb0ad36d652ec292b285e4ff2ce56d7d1495acc761c36c19e0ad2c4c74d4176c79875945f42cc989121b919ea9b4e1a2b28d2a48302a3af20549a25597626a1662ad470a3112be8a4aca678558be9651a4c72bc29c638a98688b55945e459a8e678db3643546e833ca311a8598f0ad0f92d4870c7987524346c783358f6e56904d48731e5a9f2988558689da57442c6db0e598dc854b0219b51cbe9535a56702342d48766d35051b36a3866ca30b5182438d554d7932d6f)))
(br 154
(k 8 15 0x2c40b35fc5745fd592bcd139c54c5e48b962638b38674bcaa615d25d4715ebf996197564bc85ab0228e1f2c09265243025e5730379a354d7f32c234589172ec5e46045e4a15fc5898e2fe1ceae8bcace5799e1793442bccb06757956cb3833abcace56d7d1672b6c79762a6182348e9097aa6a48a49812161795755336c2925696263b0e05a9766782acad17d2c4c70db058afa638d20a48ed03e96abc95b1171daac95d28c1542f2be9591f4bb33c1ec5cd5936c5e42ad5906459d34ebcae615a08b0b11cd6b5f54931ca104e83046912f3a4ab31c57463c748a96441565ad8f2924482ccf92925a99e578ac885af201fd4725ecd811d9b42ca3176438508b595e10e10ece87c8be8f921d792622a657454942518a38675790a71bd5352cab0b986d04f15d2a4a10ae8d7af2a990b21ca305aa165d8509670a95e42b2248575792a48114b2acaf33c284db32d6f)
(br 133
(k 8 11 0xc753431d6b09b976c785a83055d3642bab99961626395e0b598e978595572d657b0e31e1da2d22c4c74bc16c378a118e39caf0a90a91672f25da2e17d2ecb50ac97d59d5d33d630ab982050a2e2e6398ae912ac89b9a731eb2976159284524b2aba2fa21cb50568d906eab250a2e0a15f4b52ec0debe8468ce95a575592d65799e2c60b296a3b5731652b2234972ec11c2cc9716112e3866bc6f21c2d40fa8b85f5536bc6f33c284564284cbaa6bc9565185a84717910e1662848d1bc16a5185aae61592e6c796b1bccf0cd9465595e6586758116939ec385755908b5ad9701f4a135428c2d437966678b115415a4585a57d0b588622c6f2cc1bc5f4a333c5acb11c42f25a5171691695f46daca2f219b316ceabaac81bcb308f1cc1662b46f1872c48b5adc131d6f)
(k 7 12 0x22c5598216b2bc32257aae52cd11b60378e89da63ca11b2a98af1af29a0895acaf58c1261666ca8e126a6844844a9a57a96678a996b05e4cf0ab2bd470598a133c57a9aa58b5ac61b639d5732c2ce574aba7618133cab963534bb))))))
(br 133
(br 183
(br 87
(br 105
(k 8 13 0xb498d342316d68598c618f5d5970ad5ad4106a97d2cd5d1bc18c1225e4b496118c13a1b569092439022f22c2b4831aba08d0f42bab289d11a2784a89d1cd6b1bc15d354951521aa598a08be8cd5acad33c152658b92ac2a4569752c215a5b54104e8a93a55d04385482b1bc2386b20c39ad65b8fa19e354748a48beaf21792bab5b922ca5e42fab5a92248748bcb3a6c84789d6043d04688f3542dce90449d2ce8725635d45245f4b1aee5741c48d5ac4f17d1495ac6057316b392365631ccb5)
(k 8 16 0x38641ad614722d730bc9492b241ac66a85645b8fa08e31e4185c9aa2d6588b722ccd0548fa1593045ec2f6418379b24a8a91f55d0378ae902278cd30215d19a3e8ae96a2382d48b0acb86308ac99a604574a09762820ceab2e1aba31ae62e633a518748bcb6236465c385c316a6a906b185ac36afa5e543284142b98a08bca8616b5640c26a88d5e56320c604282ac979124669465685ad5d16b564575730acaba2b25842d41e8de1161bd435acd52cccf0a0959176b98cbac615a172334ab03549d17918f5a48d20c39ae630e2b2ce8b5af2b18fa2ca5742d6bcac626a5646c5410732d5732844d45a811ab59aa3785a8234d51bd732cccb0678ab1f45088f1810ac99e59ae630e1bc61ca358cc7))
(k 8 13 0x21cb5056aae1bf574d908d0e21411bcad284142548598a13b410ed1854ac6379965185a84e97d0d55e45f55d5240478e64a84d5744e9b21772c63b95a32cd30cb09d2842eea98cf98b5ccb331c22e568605592d22eeab8ee2ee59c2c2b38304b691abc9da1751020bb20438ad24e8558a3234392ac9692242eeb4828d775e4a91f4cb0a33522d608b5ac15660a2eceab22ba19122d8d0b1117116568da34635eb1b4216b73458d170bd99e45982bc942668644ed0ed60436c6383551734d790bb2860db28c68ce39a643831c8f1d235e3a4d3286bb83a5b158cab8ee0db05058b5d45496e4e850462d612dc2c25e4973556d3643045d86a9de31ca109d0ed58428c3b49708b953161356b192e22e518fabc82ac438a0ae6cf85d84b8f6b1ace0f615325c51aca5984384399a354a132cb9))
(br 177
(br 102
(k 7 11 0x5ac768579f22e40bab2e2ecef3b46755d1611a6b5ab20b74ec26c5c95e14314322c1ad33a468b93541c4548b92dc7d2bd6b5a455c17641816e5d9dabbb5e5cc196a985dacac38ab82ec3043c91641973284cf0971a612e34cae855c831a6b58fa16e31c1822a4a133c8b2bd79)
(br 174
(k 5 6 0x5dae6bb85957961c2f2c885e57d5dcb399e05096a708bb8ceb0e4d8be86a8e761c5f5772bd9f)
(k 8 13 0xb718f0bc8b532c639de4d85b8779570d92dc5898e29a5d4bc8bc96a65972043aca5a9171870b92fa5657904db3e6c9ce32caf01426c9ce34caf0cb4bc0ef2dc659360d345c769720d345c34c65a8257b1ee48bc8142a089b32c970609b62826583846f33ca30b919e6985f57904d9964b86d82ee5f48f05d26c6f33c6594609b33c1065b99657b6e19716963c31e678cb6bc6f0db1964186592e11e698a684587d1695256b17715abc8c694d504af724a906a8b5aae05a92669b1e478b08a114109710e76ace2c22c4c74bc2f21427384598e498b13bc16e1ce2dc7d0e716e5085b98e7780ad1423ead617928517282418284be88b5ac142cfa2e31ea09ce6793630e1aa1b75dd795f42f25f4cf28465cc789317734c61c978e65b83be112e199e418509ce19e61ce4af2458284bb8b498f354e708333c106678d372414230469ab2f6a2e020c8164462d6533c6983e97932d412bcbb)))
(br 189
(k 8 12 0x19e2ee2eeb095d0cf56cc70cf0b50f42f2574ac9422ea584638cf16e3e99a578c389b8cd5ac678978978cf334bb13728e11ac38334d518e1aa73829254a6e67ad65784bcc7851cb59aa7385acaea6e6795ee19660ef12f0b11872dcef15d33ccd2ec62c1da978e6638585870acaae04194e67db723463cd986b33e2b2e48cd9596048b5e41cecf9871bf55d5d2bd730598a90568a755ccd33c61c5e581074b7eae8564c086b45c724162cfb02bc8c095733eaea8e13d5241022dc7d14e08116e3ebda5d8538b08fa66848b021811d2df99f5756b2bcd3)
(br 195
(k 7 10 0x2e6668b381cd6708cd18668bb8bbb56c0ae663a5e0a332c26c112284b10cb2dccd2ec302a98c09c22a6668508a98a333454c9b1a428c1f4cb0a993649ad20b724c2a6e696d5e42dc7d1425c98e7780fa5c8b28a1ac26c9ce0b75cccb0cd0b0b3a5cccfaba0fa24416e568a724d8134c177605732d6638b287096157428c62cd997324d8155caf)
(br 171
(k 8 12 0x2e45da8603856b604b934c1722ecdb00be5c926c09a6c7831e658a318ea982c4bb50c31c334bb5ccef015a5491e0ad2a4a16042925f4b55741af116bc8c78e760439d5d54c2faae8564bc95d20cbb50c9b08b95a07d2f2538568a75cc20d431dc091574b5ab211603b8e122c69152c8854daf59579284cd33c5d45d5611495ac0cd5656b078ce750c32c668c88cb2ed735e5b7032c7d066b2262d7904e99ab59a612634c708cb034cb921c458c58c724d795cd81067afa0ea334335910bcb7e28ecfafa6985ddcf0e73361a6bb96b67c1762b2e1906091284e71791d2698c76fd73574af)
(k 7 10 0xb3966ae8a919a67821cb30b56042d45985a8ad6047303656708d5acb316b2b4a90a396a1f216ab39995ac29a4083e9266c8504b59522da6646656b604e72e48f01c4876045a85f5a35742dab08b0ab22fa3355d62c29c3e85f47d14e1411f2c7bda5d811e499f21962d4398a91d581059b16604604a4afaae820ca70cf1f4cd5acaf))))))
(br 105
(br 87
(br 161
(k 7 12 0xac8b1b221a2be99a2faae85f5792b2a58ae94b2ae33eef81655a4815f45b87614b33ccbb160cd1fc53806cd8b1863d6318f5ec59cbe99e2ca5b976112564c78bdaca668b48d9197674b2abab58ac82c5637242dcb0871574594be82b58b5654b24c2b22fae4aee19a2fa5db1e15231e172b299a5759718d2b219a518d50bb63d9f0a919a33aaeb0e1616fc6a8be9596745656552cab)
(br 152
(k 6 9 0x3e4548b487c854af6b58cb97758dc90c3997594594b7032e58946bda8e1876340e24685890e10267912b599a17b26a18d9b1a165c594559762ae2d2b2ad6b783e454aea1972cabd8668f955c2dd6b53581)
(br 62
(k 7 11 0x1792b418cd50e71f22de5742dee0b1619abc9aa3160debc9592b56b0b78cf2245bca59460e72a451af2089335591c10a7364bc9aa16306f5bd8f0a9146bc8738691a2225592b59d181141056acaacb1615213a2a5812d2b386c85a4692b450473952bcaea05b996224bb15952cc08205772b231c575635ec141574b94d41b21f24496a1f22258b5b561)
(br 53
(k 8 13 0x35649815d152df926c5ace09a9590f46cb3abb8a38dface63d7b0bd8935e4638d78568c629649b16ab8c08d10ad040b365ed9d09515ac58c62ee5046446a96163cab179316b5ade18151c2c2c0ace0b5b02b3b0e0c70e2c0aae2f65dc0ad3857730e2b261ca3af6bc8448b50a6ad25657730e37ea3b161121c41c4dd049af256acea5b661aa31e564ad1572dec884489510e1b228c9d5842c2438738b15343e45bd693541ceac95a2d62f6b086c8a96047162c6cc5ac2c4d153419b12c49ad2388d515ab3852c490a30f41b4f91471026683557b0398e11a47c93629c9d0712a40a3204498d256af2e9863c5dd596442c46aac209624d6706458f16f78c630ad16e4996b62c3345483989b2745bcad5e563)
(k 7 11 0xac8cd0399bf21c254cf52c2e58104a96e0863442990e08310e4a8b792e0db36122122b18c58cb8d15bd9b0a38cf52c2dd816cc4b0ab90e244574ac839b024aad612a2b2224d10a595d1346697216f224cb2ac09aa68565b32544182a4731c45b85054b2b493)))))
(br 77
(k 8 13 0x35a574c0a8e0feb5877b0e2ee1a12b2bb99ea583f83c94b162678bf98f2ed630b10bb5644c4b90bb0d52863029897216b33c589522b8ac85c9aa16b5e4b170c0cf2ed7905c8a95e55d18b17256428e5899d0db19edfaf2c08d2ab855ca718765c16aae8d592e2c65acbb1fc19c1c4a71760b2b7e58af214b181296bc9620f25a8d60772b44682a6d79415a4b51f46045d822d6b2a5313bc102548389620815f467c5e55752c67cab9525699e7381f2c0943143584b90778f22865c82d6c7b027c96a2ae2c65a829a989ce778cf2a41572ec7f15716a2625c82f962778ce14b152588e20d22b2488ab85cafa5d83bc5f4cf0be73952569261475ec6055704d05c9aab685685d95215a6a82a45712651cab1f4126548d5156989de0a93846a84705d9aa385312fccb)
(br 102
(k 7 13 0xe8859d6f21c156338ef0671de1fd7b0ef61c5b56f5dc37425c519722862d298845af256ac617e2e47c84582fa4bb165dc22c3b70422c5f4976345dc588a930251af215a36d5917d2ee0bc8c6589de1723841634c4bc8c6588fe14e678eeab8b494b0ab59c5659f0ab11a21d771de10e20410e539c22dc15729c5908d16b3559f08d10ebbaf216b2ed672fccb)
(br 92
(k 8 15 0x58c16339d313925483e54d6042c23e96757454c5d8a6b021ce29ac095d5e45845858105d1632b4bb59c7f5fc25c604ae86a58b50cb599f05f55c18f635432c22b56324c5848709885dd4358452cad39c31654d87296b281f5792626595613a176604a1a9a1165696214e286a58a18bc8faae9aa778b39772c61623542dabcaee0bc92e6a8d2ab83544e82f956b38c78be96b3542f2be95917d9f043af24c57732c2da6d8b70b192e16525c63c1f57929c5f354d95bc5749a84996e2ba6a97915d09a2c25345d0bb2b42ba4f56116567016b2ca2ea9ac09263022eccb4c4bf)
(k 7 11 0x5346a8b495a4b8ab81266795a739520931525f865b922d25ac2fd6705497eabb022ae16a65ade438a19790932b411ab48678b597e2e8b49c90932ae6785accb2fcad2a45e462cbcafe32c59c2c66cb5a2ceb597eae85a85f8732a44e859d692f2388316538b725462cb396a27a5889d5858113115a0ad1dd570710b763cbc8c58d66c82b2cf97717ccb5bce1)))))
(br 177
(br 81
(k 8 14 0x1970cb97b565911910a15bcbf8c88dc85955b5f5dd3bc1c2a5b2e1de2eca58e995b61c35656c67af665c61d6d1f42b67096d32e47ad20af3bc5356d0bb0fabdac2ce8645750bf2de5785b4ccb22ab8cb8b6b223e415e66ad2b2a6236a31ab08ab85497e5859d0669b619a6795a2ee36eab8478d159430eb28dbaaeee9de1a23425f59d2ea2ca72436c772b56d0b499936e33a61d5d5957b0284c399a0a14dcc3aba1dea5aca0578e1674a136436d3b65d7905d9de0cb9827f85db1e6d8ae88319f1772bd4b33d43)
(br 109
(k 5 10 0x5dca13fc5c8b728629a0ee56ada5d8126609fe16e0cd1dc5a4912b56d25c15ab682dd61384c7)
(br 182
(k 6 10 0x2bc8d0368b92049b3541ce4d82c46395a354b976c3645c98b0b958415a3bd3b061d9d362dbaca0d526ce75e5a713b2d6594584568ff18f12e31ec396ea0b1a0bf296678355c914d276b09673fc89)
(k 8 12 0x4c4595790c6588ac96e0b72bcd10e4942334262738508c10c11a5650a1126449366782c4af13b15ebc818cb116e668ad9571ce67b6627624c5785b99a14d09735430ec69652bd2f0ef15ec79ce2c231e55ce193639c2ca57a9667a8611630e5b8d90a91de9d833c9b39c1362965799e093142679de0bca76588579ce548861591915e5c31b12d21362bd9139c16eac8ce8ce93b2d6608b2b62bca6ef18778b70cf1de1b25bbba143262a68b4b3a7b45e4b4b622a8a693b2ee29a2dc67a8215e15e6c8cf39ca972437457839ca5936679f2cb83546397e3bc63c73878d8f55c55c73b6608339cabad66786789d957142ee85b85099e4699a09b3543bcb12e431eac863dc315939c9b99e16e7795e1aa2c45dd910d976c2bd610bf59c1aa9d9655e42760b17fd655e4a13fd7b))))
(br 169
(k 7 10 0x1366796f1cf09b33cb78b7adaab8d794b05bcf955d6d25c131274354a1384c705bc67ada2de77a9655830e7796d01366599ebbb2ea583fd971b20a59c2cb96d32d6f19d1315fc19d565775e4a18638bf8beaee67ada0cf5f4c38302ea8cd5e41ec67afa1c233d595dcef55ca3)
(br 161
(k 8 12 0x24c6aa5e25e172b08a6b5e578db0cd3bc1fc1fc354304c6952cb9ce0ac94266859579574cf0ac95614d33e67aba518978bc85a4d5204c68234d9564af05f4ab16e5784ecb7334ef0a11360f663ce18319ce2b25e41ad8f2acaf33cbb5ec19f19f62dab17d0af39c33cdb65d4d02bcbb39c9d16558465c19e0b2b7e7395ecbb1615e0559ce57b2e17632e08c6c8cf8230bb365bf2bd9d5dd590bb9de33c2b21cc5d95e7385c8c5997564385773643163165f4af65c65ccd87f97d665775957952c2c463c05d5dd4b5e4cf0669620acaca579ce0be86cc9b5dcb2a96bc99e5d82ee5db1e14b5e4cf36d57)
(k 8 14 0x2f2b68b6aca0ef26c32e5b5651ed504ff0e11fe63ab61526041964ed650b14d4b6976ab8ad8978638bb3fc57b0e18e1c22ec5799ec5a961a75b45b5652ee13b136c7ab62b663824c778ce85daf2b695b0ef2dab0b0ea58384db1770f92ea0c1674bab1eac8564e11deb29420ef2843d6b69971decf8dc8708de33c61cef5dccb0bcada2c22f22859d384d90a12620baab250a6e26a14270af226a142709962c22dcc706314b1a23d83e8cb2acef2bd6f0c0aca5bc594cf93b5e4604388635792b5c1057aca0b788f33daf30e17661ddd5dcef0bbb321af5dd594d40fa6059d0cc99a3e531051cbf334a587cb0ebcadaab8b093705b9764e80b7365614dc1b25b93ace8594dd9373045942dc678ef56d4d0ad17715edd89d29aac9420a695ea38578d08ed5dd574c4594d796f0af19b3643ae9b850981176a5aca7f99f0b28d92ec2bccb4ed795eca3))))))))))
(br 165
(br 117
(br 142
(br 174
(br 90
(k 6 9 0xc195304eb161692f55357c1c21c889073afe1ce3855f13e54afa2fa27c57c57d831b1302cbaa6648a98a9ad226e0e13646493ac08d4ac2a38b381826cb1650ca707387d62c4794326c1b249858ca939c2bcc9314ff)
(br 83
(k 8 12 0xc15f4b08be8cb16126e738b0a8e2ae13acc8d30519a624d870d93cc1b22a4c51827391e19a196608668a18a9305991c131650d8727d9f0cd18218226cbdb1650c62cbd8578c15dc182c1a8e1892a587314ff0f332e60ca3834cc10a933422413e608c2182b493abe83cc9f0c59a668cc1926638608f30a18be334bd3fc2f42f4ff1855f55357c0f35643cc3765c2fa2facb9e634c2bd8339c24c2c2c19ce189755972cc3042f53715f1c2a98126cb9526381b6cb9476042fa798ff0dc1829b860c933fce731426e40879827d8154c18a6d89f5f49d18e59b8218718234ca38628c160ce70a98d351d8162d7f)
(br 62
(k 7 11 0x4d97a58c5c4648315893522ca5a5672f4af05e94958c2f6594ff28e57a6e0c514259834da92f5530599b213628e579921d217619232caf12432e61caf59cc52740db142a49691b25e86c8b39d2629221fe0319fe5786b6fc39c30e519fe5d89b8beafe2c67fab61a95a42d25fcdb31c5fd370892fe5a57d0c92d2a9b2e15e1d45084aabe1ce2facbafe1e62927f9531495f58760c39c34cccad21a64dc3845d4c919973454da92758151ca9)
(k 8 14 0xb09c70ff5cc24c2bd9f1fed08bf8ff56c3fc578e71533d5470629fe1c72e6df8615872858d04f9b6c18584bd51c610c519231c61ca3ac22c251c0bd1823258728eb085a4a931ca993ed785783158351c5b41b6518b995e62aee08f3025ece9023c931965185cdbf16160caf1531465498ac39fe2fa0a136cbe8fe2a61fe658e124c2ee694d39d2312694bb873b4e62ab634e16617d25cd362c2dadf97d6654717d2b22fa55d89063baa5989b9530db126384c70af2a62042bcbe93a1b66398a0a10c15f49d18e59b8228e25c2cd3718e302a99d2cb82cce70549921425e8b189d314971611fe5783854931d835fc3245e864825ca9314cb04f93a0629265082859727cc109318160c2a649b2e5498e13a192a9854c9331cb357c6f))))
(br 160
(k 8 14 0x35a534d283a4bd0c7385a906997a3845f0cb18e3a873862ae6b38a69a50c72bc698638e909e93a5e8638bd1545bc1f4c293a33a375997545f1532de376215991532de2bc38599074b0a4e8be08f34c496a434c51ce11a5314750ccb7215e28eccb3a312b9ace54858440859152738a498e2c61fe4e8af32c24c2debfa8e6996a1d22f45cc31c675671426e851cb7ace13a31ca12f4a90d315f28e5e96aba8b9858cb39b612627ccb0b990208d2da548b398a6d8b989b0b9b0e59d6d27cbb3fc0498fe7089f32c664c698a2ce5eaa61c21891872ea398549125d9b60be59cbd5bcd9)
(k 8 14 0x1431426e9310284cb224634b697503793e2be604934f4a930413aa98a49fe2926d99a2ca286182c58a1143665710ff60454c102629fe0c53fd8905d93ec0a9a19613e5d8a197aa49b20d323c57857a5e19a4f8ad8c08cca926c83165d4c757da905795f3844f8ea17554ca138a4981bc4fad211e21c4faa60c1366b0a5e0c5262a9b520c727c5699a648b48b498d32c648648509b29e8649690c56a450c6299ab09fe0ceb325496d2ea19757cb7ad22a639c5a5630e70cead2648a18a9b8660b329e8af8b4ac65d5610af9535a4de8ce86755360425ece99acca92be8594d903fcd9635710e70a93fd8101263fcb13125482fae0ada64b022be6244bc60cff325754c45f4366cc9b22a626e54c27cc96cc70497864b120d332470b3abeb02a484485f58152426e304c587fb5e32c24cc56042f5753256161cb5)))
(br 137
(br 160
(k 8 13 0x93093364166628d339c1990a993a63b7ebb8384cb51c28e708639890aea8e70b32cf93e1b21b24d424c6f61c312126c58629b361dbf39c19d67d852e6332574d78628d367d8b51caf0c70af62412657ada18b2c215e6c834d893c5bf39c2dadfaa6172067ccd9967895eb6833aaeb32708c59e339613a3c48734d475fc5840ea2847094e09311e739666285e823ce71c22ce2ce4798a2f49317617a1792e4a129cd90d918531a7882ccb519c1ce18d1fc933c43ce788cec385382f43abaa59cf10b55845e466d471765caea1bb61c5dac61e22eabc98d0bbb32126c3b7e1755845fd9951c284a719d30a61c2c45aaf21e25485e4f12f45f098b0a30ab4876b321da29d7527c9d32c2c45e8102ccb7e59c15d6a4b39020fe5e8f185387f6cc0b8245742f4d9734e734d5f)
(br 83
(k 8 15 0x204cb8c717b574c39e62e61971a6aeb16a38d98c38509e35dc8f0cb27c5dc32d4d26a7985e444b161313346593ea3b3e0e132ebc83147b07b15303f9963da6abca8e0be2342a49e8604b50873053532cf35bc1c2b7855c8f39c1bc5f5bf24c4f84c4c483c59909330272a9213a3c55932c4c4c5065c2bb32a499a7683c434d8b1a9142cca7a2a65f434d8b4d41977057d5255d0cd0668f27281756748116acd833accafacf8b7b460cd4443355716d0d35358162c3345b4ba96a1573349f65d310d30be05ab02e785f6fc175315536a4274674c119d17272afa9a8c28275111b2057444cd66417aa99ca2fa69a92bc823db30d9b52a9854c7f65c54da31612a6066dfc061b232c4d46c8218730de65c0679832c5f0a98decb83655368c9361d5f)
(br 90
(k 8 13 0x6655d2ca0a96641a6d68af13eaea8e0ceb125b43249f5fc6256f54c172ae85f5a35a45f4c38be8d4b0ece8698e6966c5ac20b3584364be8c923c09323c4fb5e1a6c5972c4abe04fadabf96f16d03c56d16f5d59b2fabca8e0648a99964b9260d3176d182cc40bea2a42f4c95e48705492634c2cc4f11e7385d93eafa6213e5941891bc438e15bd530c919a13e2a4bb02f9261264b83890e658d357d490ae98a56c79854cc917731c9f0574b93142ce499e62baa395e05885e658674af10ea38604c917509710ec099679ade05c88f39cc505bd7554c4f992175324bb0e69ce6985bc810b790e4e85bc81172278204871bccb57d35)
(k 8 12 0x19a19ab48e91532a4274698cd2e41723a85485e8b31472bcd911128e1d4b96fc624cc8c7147364a14f419717a2ed7d57d490e709d27c32e126df9e60c562d472bc06fca932d5309d5f5791532facc8ba972afa6a13561c5f43158b51c24ca383c4cb27daf0c7065d532ee888658d351d3d5fc0492f4698c52cc1525e85e9e20bd24c2a65e92e1352a49f2e4cb57c6f0b305c9ca658658cd0b699615328e659821e666a621969e8fe0f187b1350fecd90e2cd470304668fe599e6b78262569e23341262de4395a1265c9ca0972de4384b8de19a1e2608a493a3f97a0a91ca4b87890e0f121c6f054c930a1093274f109d10e2a649982658a499a3f96612e0a49e2658fe5dabe1961e60fe2ed49334136788a499a338af8c909a99932d5d1310588bb57c15d6fd5f2cd493349d0cd0a9abe9a9495d45b415f1fccb3cc31aac89d1923883c45c9962a60e2afb469e832cafaa60ea59cb94d4c127ced))))
(br 160
(br 108
(k 7 11 0x50c2f4910bd2e5630bd56433224457461c97b325cb1615d2e45eab21762f41e46b4739a611a2f4af2e56d0b2b322ba5c8aeab20b90b31725eb4ab6892df8468598548812e4e70b695d2e49f1d41522d45e9a617a488658a997ab682f4738db34c3fcb7a861661635748d17ab68b685b5e91a130e56d89574575991f41d96653d15b574b52e567)
(k 8 13 0x4497a65839c7493a1125e9a613e2ec274c71a613e274284bb18e7685d97a54874834d7531a6e85d8b3aea5e83e8d30c68ad4c4c70cb04198e5d97a548b28e917a17a6582ecbd31cb55a418e5e85d457d993b4ad8b083d4b1bfec4b0e31c2ce2e87517a6997209f2be5d854ca49693d42ed592f4564c48c4b6218e34cac9221dacc9724e861c274c71a65c8639da1765e95208f17a39cd30cc9726596aae8574d48c396f17ca90af8e6594a102c56f2041f4ac93a6e82b25a481374bd09d2a624c5e8db06930e54cb09ce6985e85eac217a0a7306af9cea999610610629c5d8478bb4bcb10284b11e44784d9764985e8b395a284db31ce5))
(br 90
(br 164
(k 6 10 0x5a57d19957433abc810e27dc157c1db6655f1bd12f386ccaf2b4afa5d53104f8d33cc594bab6a25e2ba34c4bccd23c19757cf331d7d1830af0c923cf35bc27c728cbad25d5535dc2ee24d530d339d63)
(br 154
(k 8 11 0x196ceaa65c5812ea0325bd54cb8b025d47515b0c0aa66656f19957d7d054d6760427ac0ae217d6a41f5cd01f91f5c9325816757561c18d4c431ce11d27283e99d5d41f459cad0b96343845bc6355f6fc2b56716f059cad824b9aa664b3ac0af218e0c7172d38a9b122b65f59905f4cc992708c384fab65caf2bb85c8bbb3205c992cbb1217d2e43247d5e58b09d18e2bea98316df9674f44a82096fd8b2ce9e9660390ef1a62bd3d2f2648fa5c8a96055d)
(k 8 14 0x4389f3020edb3258d5f0979c36645eaf2b4866872af230e25e39c7116f17959dc35c58d12f0beb2eaf83bd2f05eb3aafaf225e32e68cc1abec3aea04f972b886256533231254c66470aca35e1545c870b1ab8b0e6c85fc38434c5490eb7aa60e12e4549da13e07332458ca90c7384ff03b95273b0ec08364649c21d562cd68c58a1634b90ff1531673fd770cbace1776fdbd62d890c3b1658d6118b0e732ebb8c58be13e32ca118b0d35dd676641533245fcb92cc0fa23cc9187364594e902e5d9324757541d23246086495ede8548ef66454d871831c132ea98be1892e42ae2bdbd30e648eadf86657759d815753d)))
(br 83
(br 195
(k 8 13 0x6cae21b24d498b122921fe5dc3fd9f6255d0bf96f2a477aea1ca334292ae9e61ce5b5a91a9365990c093e35a1351524fb027984d4a48f20b95b43bd772ec1f45fcb3604db04c4a69721a6a9afe738ee2de2625248114d292dc8c08beaea2ea988c0a7a6081c2bc8baa622fa2a54d17d5255f0bca6a19619654a9a525533946043fc1f4b90bea69b21ce11e7f8a49730c1172365795dc6642e57927ac58cf82a553306ea854836c9d1825c8ea5f581575c916d0b6ae6228b6b9a1763e88d05caba1c46c82e55d18b5d46cbaa0b929ab68baaa62a61c2c182ed6d50d5f6a45f0b10a931c312ae9723047515d17613e638c12845247f8549311535249f33491057d431992e20cda93642c4604cd079aba5c82e2574b917c2ba4f99a6ca9a0b10bb3356d52561)
(k 8 13 0x17231ca48638b69495bc1266584998eaf9ca1e61529e9822be3325d451c7b10e3f8a48cc8ae5d49f3345d4604d305093a13e668244c7164244b95641640d24e99a1c3334a90cd5856917519a6c8ce9430deb32c59d51810a9bd6c48ea060b16c49992853d0c593d604286be87984eafa5cb323163165f5776253517d2da17f60c2847257d65d590ff1735f5775255d07917a0b15a41c4ba8751423c9ca13e13634ccb30407954c871b63525d49f3342ba708ae9cf0db34c5fc26d5f5d4cd0334b15a433e2b8508b114c768f2728ba86991a27413eba99a6ca9a05339427c6597d2ea60a6a2d20f213a2f45316f04db32af9da72833abeabe1622f46dade19954c13e3c9fe17613e47852f1827c791dccd52579))
(br 118
(k 8 14 0x5e96f065942608cd0a196f305710b904fb32ac8b7999153386b8982be858859ab212f2f2b1827c591973a270c810b312e1763cc9f2344db325c8a98c739426c328c7079b325c4b93056d0a90bf95f08d13618eaf82d8b327cc12e409f36cb916318263952aea7a15d61c09d18e72ab21753346340f2658c77246fc66b0272af2af82cc5d93a15a6387286fce50b1335815e4244604cd2e42cc2ea63b7254afea6826cb10b31362a56d0274b32842ccaf89b2c42cca95f419ab684e8c75f4e50334812cc5482eebf8bbabe4eafa5855d0b11972cc5fc9b05999a31ca95d549)
(br 55
(br 190
(k 6 9 0xc087386393e709722f22bcc91ca1d2302e09520664b927460af26041976249d182312e697962d3505e93a5dd49)
(k 8 15 0xce9a707fba626d6315f376183675871b165c5fda760426c578c71352f460ccb972c58a187f9992f29a9490b9292ac86981e64e93e638ce9d31d2c38b095ec0814649b0e28e1727995ec5857d89286189332c1aee1896f4c386cb32c586249d0a904d9524e9823063ccaf6040b93fd830d8af2a98c387fb125e56d02e4c7192305990dd9e6c3b1616668cc596d0cc89b2a59d0c15e5814d41522e4c709d1612bcc95342a45dcb097aa4892df8648bf95f2e4172479fe1922e4478af84dafe59aa636e1d3605870b313e638bb8d1857b3abf86758161cff0cb96d2b2ce8d39a30a9182ceb02a98324bb8a6afede8364e9b025e58762dbf0639521966c8166c083374c2a65489d26cc906cb16704bc861cb8b1632e30ebcb029a8725814f4b97547515315f15f69c36cc70192ccabe9eaa6b195918709f126638c90578df982c48638c96653d62ca1))
(k 8 13 0xd69bf153675811a1034cb96fd8105cb4213e67c34dbf605f93a45dce083aa6fd9754c17565dc1152beb02585c90af2a615ec5869ac2b482ee6c4c09c25c86fd810b9aee5d8af3241664e851834c468e161dbf2ce5c9b209d27c4787f9761a65d46c869b025c99abc84485c9222e60b31a6ccb3e1ca34d8b1995b432e32ec498154d9d2a41922e5890b9664192c4864b32ce8648c08c099967c30ec08beb3270972bc93a9a813e579921356043165ddc936237e59d8162434e64b325c82f4b906d8bd2e4d32441a67485c8e96041963249d15e37e54cd36241b674859cff09b54cc9664a91890a96645785783625cae2316c0baa2f8c09890578b31b59959cd94f40cd2ed5f0cb17a1d466aee5846647f8e98549e65cd775f549))))))))
(br 120
(br 137
(br 160
(br 105
(k 7 10 0x2cec2b66408685771611eaa39561bf2ac1bc55912055b424095939c2dad8862cab67d472bc32c1bf1fccb5645dcac9ce0870b99123465cccb2ac7f05744e8ae86a658e29125595ea3afe16211eac8d896720451c8714945c17a8b8ba8ceb420bd6355917f2eaa39ce0fe2cc204a70588e68b8635e721c0b8255f)
(br 101
(k 8 13 0x2ee61c674a68534988639ea7faeab3831c751591752e49f1472bc59c4585d99f34437e5c9a95fc57952cb859c458e72e46c85785e4ff61c19d7726c6fc2ce458ab02f2b38fe3e93e36422ce73fc574b389f2fe49952c482f2b39161755dc3cc624bcb666a4314bc89897922dbf61c19b5d4c3b720c3b7a5d579674116c29876ad673fc1692ed671873cc59d472bc28e17caf06ac47674628c6af2d4854834e49b562385a5ab1ab77c356bab6a32acebfada2ce1e439c6c839ca919d870b51ea71c39aea0cf9262d5671593b46c93a3522ea2eac3a6256461c4c58518d27a2346a9b2e38c3861cb365cbca9237e0a92d46c861c690fa3f92618d412cf94e30e67c21d6365d9d22c10ed98664ceb664f83f85a8d91870e63fb3a30e30ecb979524932ed5f)
(k 8 11 0x292af8198d49264d824d6731418ac496d04684698a559ea2ba5a54903e8ad2a46295e6885784694e6c8a4823c8b016a5eabe458fe6c86284483156d2d4d92bcf301d4c51a2af8629360f20ea5a8b49a9274314d4879344ab0d10d90a93446cca389f3159f0d506b3441daa9814ad262824c65c8731451c8f2cd5f22c0a6b420fa2b589344a91bf11616a6c85482a5675a4d15b42ba635bf15d14722c0e22b47f0712456727c1fec496a6295e738a484997a15d524524913546c82bc8105e9722bc931a23643fc2ce5e9260af27c499a2365892a42b42f57531a15ea6859caf17a17a6a8549a20acaba6a8bd3658903a8de2bc664ba8ba97a15945caf27d973140f22bc2f224b521fe459361fe6c86a8b497f15e558bf8852922fe45caf27cd15b4c7)))
(br 158
(k 7 13 0x6498b5b55305f4cb5b54708b04f073b323f9961b2262284cb2ed5f0d52ee54c2c25d81fd7d32d5f17b16f1aab69530469aa0d93fc499960ca6986582a5992923546c91634ce757ca761c1823242923f96629205f5316ec598feccabe2bebd9967685fd77065ada15e0eabf9a6a38b6aa617b6c43a2bb97b67418216640b522e432eceb5a0c139c65b42b48cc8e39825fc2a434cd96757157d5d)
(br 164
(br 175
(k 8 13 0x2d4d51a212634447866866b0e0d51a211a23ccd61c8b3ccb30215bf0b15bc0b55f4c2aa65a597664312e09530508b33cd6f08d15730aa9b2ec38cc8be8919536fd8702b83e9fe1cd9f05a9ce2a63fb0e4981fed989367c2858729c56461cff02d5533b5850715f56f18930e5e4764b4afa2b236266843966c28e28d6b3a30ec4abacb9166583456f0e517d5a5790538871262d24fb2e3120ff334bead23957932cbb1972f21c765c29c730b3225170cbada2baac97d39cd3)
(k 8 13 0xb496f15d33e0ed6156f5dc1b2ad8578d939c2bc22c578d527c1d2574bcaee2ea1aa2f55d61cff31c3fccb8578575873fd7932c166688bd1da04689f5dcad87aaf291aba2ba3b45bd53614a96245dc7985e4ff13e2ba5498e2ee1975748d5657b0bc97d2e2c38988c70cea465d8be8cd376bc8df8918d93ce1795c4bbb62d5b0e7f8b184998e65c598c48bb93ebc8192c4b0e11ebb9790cb9aa344c703f8af61cbb99691b3e2fa31c1fc1da2a48b0bc9a25f428c798df956768fe6585498ea986c8519a219646ab2b7ada0ab57430e918b895933e8b95e0892e256434e5599b5f5175bcd3))
(k 8 11 0xba9722ac164d51472be698cf98d2d273851caf9962ac2aeb484e9926a85b4af822ca927cc501b59f57c5dccf850abe3f99673848cc916f2ac10232d5f39cd304895757c624be8ababeb6b0e538a98918afadece98d0cb1472be73afa19a63457d7d5e415ac49470cb17d39d5f5d418e11a26ccb3540fe2bec48c498a54857c3f996449ceb696a0609562be459ce185314af83cd7b3322f6c6ab22f62d431a2d4ff2be5d8b78459fe11a4f9463125e4665591fd6d32ced))))
(br 143
(br 160
(br 122
(k 7 10 0xbd0b4b161a76755922c17ad686cca39a6c5ace0d91cc1b2d68365b32b2ce98a18e2ed5f0568bd1476f44706a93a2b47334d8515f05cb523526fd8b62434d4717f30662434cb9983069b3a5d58974c67467cccafe30abab4eacaba0b934c2e4cf1e730a2b2ae859d855d5a705797533c6c96a1aa1fe51ccf0cf96951cd36f56d)
(br 152
(k 8 12 0xce8cfb1233ab485a8c38af524d6b622e62f2698be1876741532cdc362462c2b259b12b482d4cf1a619e34dbf076966c487fb0ed89161c333ec4837a59b12d88625531a6b4ace2e615a6256d16d6c44bccead20e90e922cbd1daea85a89d0c4b7a5eb521695b417a2b5696b4312b68579a6deacec2834c5397a15a3a855810e2ed5f24da306798ab98c589b34c8b1890e717a698625b35b42e634d6918ed6aceba8624a91a62e61ce32ea99a62da1ce33cd3125bf1690c498aacb5231215356597068d8b1fed399b19754d6d22d8d)
(k 8 12 0x28d8928631250c6240a333d43635bf0c4976b3b160cb27457cc4aba17f21c28c2f2c495f2ec2e4cb2344eb1ad48678679462ea116c28d1b0e658658b51720cb2a4717443545cc5199e13e0e754c8b32c870c3b7a30ec68d5ace18d62423433cb56746ab52bcada18e2be28ca99962be28cb99760ed34422cbd17517f624d4aba19619e6985d48b31422c32cd4867916438bfb7ec4b1a31621caeada5c8a39831470d32ac73060c6745591a17c45ada678c727c51ccd96f07560ccb2bd59)))
(br 164
(br 102
(k 8 12 0x2b2b683548d2c6af82051716d1fc2c68b8be95927c2faaf9595ec1aa8b8ab1790793249f5b49b31c2c629c58cb30a30d52cc7150c2b2bd8166ceab2ae860ca316315e59ada4682a65991625e54ca30cb9592fa15ec1ada8b8be9530c1ada4f85d5595ed7917d2be13e14e6aab2ae936678ac858c9b0c3936be891ab21812ea584559da08b27c55af2a9ada1fe08758dad2b22c633aacaba2c20ae9aa2eba25656d1b31febeabe658648b68b11696b5230cba4614e64aa606aa2eb6afa3360a755d53564d3)
(br 152
(k 7 10 0x1890e718e34cad1bf1895f4204c49525e815aea8c4856baad1b0a3aaba8cc9bd5f45b4978d683fc8b5b4beabec394e09b38aaf97515f1c52be45ada2be5e4578af97926d7d2d413aaf8871b131217b2be658c72b49b17b3320ad6655f5f42f64584f98e0458fe31dbd2f45a8c95b4ed)
(k 8 13 0x8d67c588ab058c72b1269d8316d5fc162c0af65199e19e32470c5689a15d5ec2b454ada3c83c854d6d04d6249b28c2a445854b125b4ab31c15a32581054d7d3443455d2a428d7b0c394e302768ac9815f407f274bd0d4981624a95755f054d7f664c3857d5d6a43b57d0b0b5a39c5d458ca99ce568b10dfaf254916b69960bf98748d5d15d2e2b185fc396aeb0e919360a75d42f205d26dbf6255d068952be853946bd829d7f0d561cbe9711a35656d08b35a30e394ac9815f4ae8678e55b4362352b4b46498b48ae952b1abe5d85757b1d15b41636a461c8b57422d6d6245ecbf83556d61c2dac396f45d7d0d10b695a8bae217b5a52f18919727c2344f9811d55d57917d3445f4cb85b57f2f6df86259f13e33ebd84f8cbba6638cb60d5d564af)))
(k 8 14 0xdc98d17b2bebe85a57d5d42c6be99905c8ce952ccba22c62245cb7218a2a46a992b686a4c2abe1025a8be8648d562462408b745992d55f5b587011d7d57cbd857dd15d41524085cb723256d058d752fa2c654d6d0a9624e70b318d2da4682e52f0c4a46564c126c2da28da119d2da5f4813125499e02349b304cf147316558c48a9936739a645867d8531a2fa35abdad21572b2bd8acb12352674564cd57d751233ca39ac581a6c5abe54cce98922c234658d32b235a6499a1872d26f4bd1bd6b4ccafab694ebc858cc1163624bd866b3209b624ccafa32e332c48304cf5ed8d0910b918a558b18870c48712449b2cc314564a9936518629ce10e2a65a97d09f33454c07948d9f19a2a6c68fe5ec5a91628e54c54ccd18910ebe9466585e57d0e56241fe1924daf2192c4aa60b3665590c913e6242c66299619e24cb357cc75b4ed)))
(br 139
(br 164
(br 102
(k 8 11 0x6748d19d053b3a46abe0af2cc4d83245a49b2ec29c3f966af98e197057b2ebbaea2b25dd7d03f97128c55846845956538bb8578fe17158c5791a5985dcbc99703469d8326d6d33c2bc13eba858d232c45f4b50b51232c41ac9f2bca30ce97527c2eabe8cc975564a317750c16a57cb10c915d67cb4aeeb1976778b89532ea32e33ec2aee33a65cbcada2be58c2cd7715f2eecba461972de07f26d5f2e2b680fe7edab1cc5bccb9b322491aee6486a83558708934ece8b7956bbafa033d9d67d77564d3)
(k 8 13 0xc497760c31c14ecfbae192c18e632e2da18e9a8ef60c9f05e9762ea558559aa0baad2be8578b3344e70ab0a95b46c85f49b354c705988b6143bc2d2cba8619750c8b5d4306bb84596617515ec1a861896f5795b4624624bb9921892f5595742ba4a8778c497550cb51bd15e1de50d752f57d33cf50a305a49d1fc16f17ab495e6895608b15e5582bcb1a460c4b025e8ba16d324589125199e16d60c284748e23245b4c4af215219e4d9462b62b62a44db120549a2bcada5598e1de306ae8ae8c1aea30661c61cc1b522488b0a32d2be86a563024b525f5831ad9d0919876acc18bb8d9704be8678d91244591e1bd5b461cb1916033d9f6f5895f57905f5891b43b45eaea364a12ecff))
(br 160
(k 8 12 0x6c87560c33c314ab166b993e1ce1a63645e8ae88b15d6a4b3926d086789f0d333e07334c2da3aac69a624b7e09d634584912d2d49ce1bd5b42ad5d5cd592e42866786794616958cbb0519632ecd903c98e1120fa5a99e1a20a69125799e0f20e629a61c93344c72ad733fc0a385f5a4af3442d46a8579a2738ba84487f96a45824c892bccf0d516d344c706299f2bc26c2d42d5672bc26a448b522ccf09b26a2bad4867916639660ac95631cd115903cb4e2385891216f3fcb533ca31790ff61c61c3446c9125786a82bc2d59d33c688d5125a904d4ac99e61d4315958c8b0cf0c499e9a8688c53fd672ecf5)
(k 8 15 0x688cf1770cf28d7316d16d28c19eae84394d5b45b4bd67408d29a5799e31c51ae6c481522e4bb3442e615c28d771625489b94d2e4cf60437a634ab0428c132410a469726786ac6895210a234b939c29a588bdaee05d534b907b25e688598a939d810b6856cb691a5d82e9662a8bdb1a0ea2542e8bd574304c901755d2e4634b6822caf534b115d3048905d2f634e5eca90af0af1623048933ce715b15e1bd534c6ae20aa2bd6d345893d434424c639760c133c534c70e187933c63946b982e6bb99ec0819e73982312324608e7664f505d99e34c3a45ccabb7e4f855ce90c71a6fb95b352bb8c0863863b865ed731c355d890a18b319e5d8625a934ce72e433ab78b7b121cabb85dcab1ce398534cf0cf04699e7a9815dc11a678d305eae663b121bf50c214d339d7b0234b339c6882ad970498922e4cb9835743256d0288fa1462f8609165e860c7d17322c8d33c9f2bd59)))
(br 164
(br 102
(k 8 12 0x57c3bc9f048abe2da4db2e2fa5b5830be9754c457c658cf5b439ab6846b325d46c8ef61cb51772be2c2be8a1aea07f27c27cb31e32c25385585dcab1775ed9d65c61cc0867aeac1ada768bd8afac2306a18408af9777445fcd1ae21de2ec5988f65cc1b3a15a2d2ceafa688ce86756d61cc08664768bab0e1b21fc2356d1de34d9d745771871435d4b0afa1de33abd85ddc15f55b19d0ce9467782ccceada163192ce9debb80af5dd9d5ecb684d8cb3bd870d50cf6741c326d9d31d5f60d5d)
(br 122
(k 7 12 0x2fa6aa622cca761c2b4c2822ccf6fc3557d5e45dc2fe61d9b2eeba82c65a99e12a2a45386796a64b120912fa558b302549b33c5f48f2ec2ac24d872bc2cc254b69432bc6f14e3565f48b3555d02ac56cc18d2c48a18ef3555d187306312bcada0a90cf2d5895f4d1)
(br 87
(k 7 11 0x2da1aa2fa5d8b69895e414e6a91eae8ae83e99615a4d4bb345770ab18916d60d9d19d34458c5edbd302093344beadabcafe17d5e4b0868ac63a25d4c197d0cfb562dabcb12aeb0e2da3065a8c48eab0a1bd624bbada2865b57d5e53106fd9d0bb2da3bd7f57437e66ccfaee050ba25f5892f65b57f5e559)
(k 8 12 0x8b07d1420bd6755d0b6b5a605795fccf0d935e14e5086caf21a30a11b1312bcb3eaf8c084f87f67c6cb0e4585fc574d782c56d5e5ad1f45e4a128ccb05755f70c2b4d11751ad57468b5e3a45082a55d2ea30e5ddbd2b217a5ec754aeabec08674c4b0e5f56d5e4c70af96d3541632da2dadeb3a3e83e8af99e509da0a706a94e09222c9b1f59d0d511629c8f5741ca21c22c8d674d115d0bbaba4d9591d52ba33e5657d57c60467d595ec312c381eaee0cfb12deafab6af25d85f4b697535432c1924d98e18931c5f4b196d07298ecb936c396a1362fa1162b464ada2da57c870c72c65b58332c614be85aada2dab199e768c38e50cf1ca12461c8b26c5642aec4baaba8af86790e2ea6249b0649aa1a66f4ad1daeab0a069afede8204d56657d5e531))))
(br 154
(k 8 12 0xcf1a221cbd0a9050b565c9962ba29a688628d49421421f59d0628c3aceb6b7265b120cb0a99da574cf08f344b9059d531626786245b4ed59cd12a5810ab0328be6482bc174bb33c2bc312b6b022eccb1571cac396a2ce185192c08c498d2aeb3a9a15717a5c84f82e49b2ceab8bd33c6243245c8be0a75bc6258722cb3996b69da98815c6517739a558bb981077ab6325890c90c92a6c499eae814610abb9a625e5799229a2a417a51992c08608af15d2e46f42358d1830f6ae95629a1a62bd5d32589344f5067aae33ab68c0b1608d1ca5e8cb0cf3d419e29d7f2bd8d0cc97f6fc15ece9cac182de57b3a16f1c35fd9d60417a57b1a0c0a9a3a88b68c2e4c181a4af6355d34559)
(br 158
(k 7 10 0xcb2865b45b57f0bb0a132d5f0355ab5f41deb496d6e531051d6908d2e48b0b691a5782bccf364f50a12da15e7784c4bd3026385585dabe1b2e68a132c3242f6649ea1926a8d929d870b6996584c08604c94c4262136dc83fabe658166b69362a5812e4ed0c12c20a19b232dab0bbad250c6a46a56957d9d16d604ff0af9837a42bc609920c13241c1674c97458105dc5d67418d54ccf305713d55d)
(k 8 13 0x6748d03cb560811e4f531457cdc9690a9a9ac09722ea3025497a0baabe6582a431c9b54c17a2859d234cf3941561ea2f4cf54c2acd599d234d319d0f5164d50cb15726c0812bc75324664ba8dc98d09b5ec5b09b0b35ec4bc372bc0a9604ab8fa25e26cbd31c324608302c5ad2979466782b4324a90649020a654b7e6a45f0f5196458b7afa698578a308d0cd0cd194c915339a559a616d12a664890cd0ca649aac394e306674c685d8cb19d10220ccf5f46e457cc4b3a1026241aa65bd60ce902b7906be85f57f635a30c195f744c4857cc6b12d18142afba21cac4b0eba821c32dd122c22421c608af33d7d057b723a2cc99a0a94225e9991aa312372b39cabc8c08c70d52ec39454b9ac3ada5a8c48c2abe0c49ca1925e58557d8104eb0a13672aae1ca3922e4bc97a0bb33c1367296719a63aae0696f4c08614c3916e481fd673246b459ce55e4c48624b907f14620c89664cb5b4ed)))))))
(br 137
(br 164
(br 103
(k 7 12 0x2be0ea0a73857d67431c57c8f2545bcab16d2fa0d96fcbeb3a1c2558cb0beab650857c334830669469b8bd828d535bcaf84ece8214ba98e5594ebc85dc2eedf8face82eeceada07095aceafa5986756d0711c22c57d5e4d113516a1364dd7b0235592ca7f84d428589755530b29bf2f27f8df9792ad7728ced17b2b20c766418e624e15f45d45ec69b9e0d32f4c759412a6c97b5657717d04d9aa3fcbb57d5d)
(k 8 13 0x2b6558be84d96a63a4626a7381b24597a0ab34453829c56ada54d35056cbd22c2f4a726c2ac2f45e4a726d7731c136234345351355f45ec6f4b6936b2b0e0b491a2aca75dcbb3fc17929c379961a64d4c703792e1a21561bd7921c384c754c2a6588ab0588bd5e53508d08d152559767fade065b7ec382c455ade2f62ca6cb0e09314eb29352de639fe16561ccf837a1b2b6acac3b7e7395e09311e2f46891632e5e4c38d10c39aa4796619a34434453af61851366aad217a6c9761aa13a2f85a85484e96a2f9262ae2d4870498e627421c2d49313ca70872ec5e42a6498e61ce21c3649309e4e92e6585888f1aa11e2fabc86ab2e2b25842c57d29ce734d5f))
(br 154
(br 99
(k 8 13 0x674ac9fe05c9267f9a20ba97a2ad7945c15a0c25e9d22e43fc26c578bcade8b85e55d17945cbd1a5890ff2b22b22e59904d89d3fc13635850976106b788f45c1362b2de97b3fc572f43047485e95b15ccf16f15d1a45bccb0509c2142ac8b78d2c08284698f2142748bf8d2b9956bb87f8c388f24c2feae826c24d2316a7faf25e806f5e4475bcab065d5957409b304930ceb025087497abc99ea98534b6a2e61c2da8881e49d6745357317f13acc8b68688d22e5815e4b1)
(br 101
(k 7 12 0x875e437ade33d53068afe1753b408b8be4393a2ad9d5bd590575230cb8c0bce67aa6bf85e4b6a460ab10e33d8154d6f70c15e3457f0b909754d5f0a716f22c21c564bcabe2bc9d037ade33c5795636824d5304e90e0d10a64395615637ade2bc10a2bcab33ca363451c408b915608712e3325e4a754c5e4c0972af8234ab33c2acaf0c6b321723e58106357538655b1231a3a2ce977088b3ac0855adabcade5a866d6f1ce33d7b)
(br 105
(k 7 11 0x15f0564bc902738b102d57f6342f2b695d67cab66428e478a395e2f244414ec683396a7386e95e67867c5e91e2ea57972073aba564af0539ceaf93ac582e42dacfb920892ac568b10ad9ce5cb32c48cc8a30a30ab17ad288899d6659f0368f22758d5e42be5cb02be82f221cb119e16d45ca3956888bd9892ea578bc8b52f56f)
(k 8 15 0x9724c5597b07d1265a8564af05ec8b2bcc105a9562cc56ca383594e14eaf9161222e424c5c8ab6245ec5aaf2122ac95e689ce2b22b2152a99da1f2608ae95617f3fc7c9260a69628b86095b2d42b2225533b42d4234c113c102a995b1822aca90768768c1234ff04883d234ab24c1f2c08a98f911aac8bc96242ae616a56c55857068ada58a2207d57423cbc8a987695b0dc54c54d735bc5f15b284a915315b2344dc468a9ae6db83b47b1535cd6f564bd0bdaee16a5bc28c0f6bb86e5bca96fc16a508aa0b79733fc2bb120ba2d411e3d8ab67c6cd7b5dc56c575732347d0768d128c24c23cb315a5a90e04f05eabacf9fe4dc9b2ec2ce1d22a59d1827f8d98c14dc14d62439d59224224d107391228c1a96249167cc6aba2d4ab2bccf))))
(br 152
(k 8 12 0x2ae2daa38312ce98d5a431c10e67996b6aa60c4916ce86259d5b4baabe0e6b12302afada2ee57d751530c4ada312baabe53b0e24618b34d4718d1bf6245b463aa62da34269a8eb7832d472bc31cff017a919662ae5c9a61752f468c3556921c73996af84e8bbb1a0bd57d750a995f24c675471530c1152df8f926c2be498409b951c51ca9c1237e3e42a47cb76e6996b696a0a1184608a395f3aa3356915f18d2dace975055b163fd4d1e431c31d851c234cb917516d0b797abaabe1895b55319d0a6a695253af205386098918d5648d5bc2e42e58109b6655f32c624bc87f8ab56426cbb33ced)
(br 158
(br 196
(k 8 14 0xc0b76152095364548face81849505dabe3fcb909317d194a70a90a92b42a4a71ac664594c0b761235bc7c834cb95f5a51f58b05d99e31c8f0c58b95f4595991971c22de54b02508d999d1612dac595732e0ff2ed5f03a88b0af9bb5a57d1f42465f55f23c5096ad18d185e8a9674595af06385c96a19d57ca723c594af942dd8738ab1652be498af94e59b0e2fe1966755f1650b29122e55f68431c31cd517f2ac62caf8558e88ab6757f33d23054d7f0674d96a5772bee882a59d2cad29feae82a45d99e0e12842ccb932ced)
(k 8 12 0x3322a61ceafb0e57461cbdb3a0d92cc678364c73847d457d8705cb4a665172ba69b162ae6bc57c578c709534c34d4d0d317653455d7d5858b0409a62ee54847b5219618e32c9d079152d29c2ce8384af91e2f65f47d0ceabe08b675650bfb166757d2d5a315f177166f581ce1aa59b3aaf84a8b5595a9575690b30cf5ec32c66cbb86931c5845bccb2e42ca51d61364e117d0cf45cae8588b217a6c82ccaf1770a3b3e7391e5c9a60ceaeed086583299e3b54d2a581))
(k 8 11 0x57b02b08c70d333cae85988f0ca16645c76ba219e7484eb5254834d7706999e738ce8a157433ced0a318e31a1e4c0b162ccd15641526782c59d8145dc1acedb1632e3343b6dcadab39a20cd62de90e915f23c234549a2d18254e12f619a0a7334b3bee0cf335c317b05db16af916ceabab483fc1fe5859d634790ab5a40f21feb49566683c8cb06931c1563859d3349d031ce1724a117b0cd392ce857cde8638d33359d1db33a2ad6d5a416133c9b16134d812c579)))))
(br 143
(br 152
(br 118
(k 7 9 0x33c18e70baa1626687155f6054931a18e634172d9863abebc8172639c218157cb1936c4a9a15317265854c5c9964b8678cb054cc115332c8b19a4d9461896043125c83c94e7082b4b90126c0b125c89a2a60ad2e5411e49b31d6d)
(br 160
(k 7 11 0x18e122b38639ad2de1b334d671676646b5696146ac244b31897242cd2f03e4d52d45481c263b06978c298b0c760db309318e1fecfb0ed2ada1660738bd2e4cb1b65486385a9661c9366e1ada5a49b1b30c5926458c387386d98ed9ace69aea32e5bc336cb86fd7f32ec4ad234e62469c2e58912454c2f5113423fc8b06592636cf95b58d)
(k 8 13 0x57c9186e59d31ab48afaea2461a56fc7cb320d354c34d476e474460cafb4ae2ada065a5eb686757519938ab6abe1966243726256d53434c598ab8c198e49abe53b0e0a96346357519d2d219e17a638639961febdaea33a55c1545e98eb6abe1231fece98d0cb182182c499d5b55319d19d5b43fd7551c32e4d82e4d312331c39d8762c31cff5341826756d0cbb3a634182bf865dbf6756d54c5d46fd6d60c2a4714bab3a062d696fcb3b8ab6abe5a8b798d0b50867256d1a51b31c962dbf19a36668cb4b0a0e896a5edb35d55f0304cd5b426c2c4a91a6baa8e19638454ca91872e54d29d79)))
(br 164
(k 8 12 0x33e5886055d2bc2f43c98131c54c17b1a5d9076b1254d8133ca30bd0c094e14e4d98e6d86a451af65b419ebd836468a46c485b4a35040cf625632d25ed5f2a430e31257d7b1890d561c45aba919365d829cdb17616536c59433a678ff22d790d50539aaafaba19631ced5b45b43fd6504d98eaf8688ed54d633342be123674b50c73b466463969595631791da2f23b5531872d21da2ae16263b0eaf9535f581048c638e72d58717d5e45847f8db504162724ceaf2185585415a41ce1ce5ab0e33a724bdaf232e76b3230e5e409b2d4c73b5815b4e1)
(k 7 10 0x67a2e2a6548a996917d2a6bcada16507926ca70b299e518b196d2ecff0d90c584ab02ce8ceb46b48568d103cb3a5382bc56b16c68538ad6057938429c6a4b69362ca054ada5a99e31ca316d056d8d1245a952152518d48172d4952b6ae65d81e49309329c0ed534479260a124ca7056b0a2d2a685848b0c2b52d98d49b6c69a6c58c58ff28e17231cdb1830ed30618ed996617f68c584d3b6669b4a0f92b424cd50c71da34cb56356d38541)))
(br 145
(br 152
(br 90
(k 8 12 0x1892e4304c48ab8c49965cada0c48922beedb0a5b4c0a9237252457d750675d16642bcdd98d62415e65857b7e3a8c485787115f695bf1a50ad1362e4877ac8b09b05bc6f21c579967cada3366ec7a5a50bfb06067aaeb6aa6dc8c686755f22c32c756256968c6246046e5855242ec525990b1b12c082be6248b6fc32cf97356d0b11f280417ad4ba21f26a5c50e6adac4aeac3832c2c4302fa8f2afb3a31257c6243b4ceabeab86e59d5a5850c199b6741523e55f0f960cbd5d41975a55331233a59c18241ad2bbb1a18d54ccd9890c09362e435460989824172ab98973426c578ee9762be6248b20dbf1750bb302659f22ae605675b579)
(k 8 13 0x1361827785c8355471762e454c598ab97243abe05cad255cd51562f48f0d5172779a60a12ac54c305890bc55cc08a495765c5705e9365d87f8af15f2842bcb324cc70b910e31c312b18348bd21d6f1de2de17651cd52bccb028c69156b681946915635660410ea98f25881e8ab2a54d0564a395ece9491531aaab91a0a167460467585175034691431825d4a92f4cf0658ab98d5b58900ee63996189665575b462425edc8ad0cb2aec4ada18e1b6c48498cb5b4b1a9ac0972142092e48398c71fe6085889a942c08608639572b4508608ad32c790cb19955c30454d4d604b95e45e4284ea8c19b93342c432c5d942c4b0a19d3356d0b10c7674ab9850b15b581524ed))
(br 164
(br 102
(k 7 11 0x5dd7d16517707b664c71fece8c19651572f6bbaea0448ab15e4d8b323c23423c892ecd517d30e2ca1766aabe45818e58cb6b3288818ebb863ac61622256d664c0b3a2861fee195718e2eebdaea76831d9d2ba1522b443afa15276831d9d063b32b286059d5f4b105888d67434cad2acd1)
(k 8 13 0x67d772ac6ab321aa33c44afaae8558489aa6882bcd10b10d102c650b0276946bf99e19e4d42f2688508cf0768d15dcc3ab6779561da4d98e2f67dcc48bab0e3120b621da92fa179354c3916ae8c495f09b31ced046b3a1817d4acaf2689767f8c48cbafa162ce85b4c0b3ac382b56d55c10e4e8cf0b131c28c6782ccb131d813b416623cb1855b0267812647b0e33211ebeaf2698312c28bc85e55f2cd6d1795dd9716d33230e2491e09b17438b026396a0459aa306a1835645b46352c38605bb1836940fa63966dfb3a17b1c311655b7ebcada0bb946dd856b4a3464394305898e33cb30518d231254af2be9a217f32c638678166498f615e3498e478558c70e89995dd9d0ff0cfafe2f6bb9561221223498ec48234b31772acd53445fcce8d397d19921469c156df9a96659d5dc342df8508d90cf2bed398e3fc6857d62581574e1))
(br 154
(k 8 12 0x1f45d85b48d33c126638589530589766397abc85c813649833a4594234af22e4c702de51aa62c4a933c16a16abc962179284c7058af208eb38af344bb6040c731ace86398d5b4cb0b3ada15d6a54d0b6b72568b68ad1a9534a91f21da7642742b55f08b352b6a9a05096731ce193a15a196058abea698e4e8d2ceaf2c09c216f2bc18317657b3a605770af2ae33ac0b120c72eace9810bab3a33ac0916bc8638609763845fcbb95e55c18233adfaf2c0aba11632cab82b4558f61a4af34559)
(k 8 12 0x699ad0678af31d9b62c1a2b49790c71ed7d06a55f3443bcbfb0216631d7954ce10a9ada6a433c2dac5bd25742acd15a4ac99a19e534594d4b3a0d295ece9c21c209b6a470b3a2fe1b270b465a8c5862d7f0bb936ce9feae85a8cb1770c72bc65b560c6969224cb1b215631c33c8915d3658b6741c226c890a113633c5d9b22d2b29fec48ae8ed02acc719ec482bac499e548574cf3bcff0b929a2fa3659d0c58cb5742a6498ae95e0b12bcd31965482bcd318e2ce659722de0f657831d5d33cd9624e16053d))))
(br 136
(br 152
(br 118
(k 6 9 0x1e57919f0cd10eb78c7063982bc82c4668695e581153146684e881363c95a2c5490790a9b7e6086799aacb32b68c4819e63aee1dea986383bc9b54c695e418e67818326d5325c1c226dbf19a63afe1de3856f5658d)
(k 8 13 0x31a19d57d750da8dfb7a1566583c8b117ad68558524b48f2568b4952d2ada29a1d22a4bd0c70b7b12459675b5750ff04397a6d97f1a719631230833cd3196bf86985d8cb36c284cf5bc690bb0ef31c65a5e1965b454c54cb534ebf86585693a1a643ade55b1aa085256d06256d31d750a915e31c65b1a34a604c683fcbd31aba96a0c116d5d4890cb12639c7f9520568cd6956d2eaa494ec385686a8d318e29af48e618d5bc3fd876f42f43c8ba8e68ad634a132c15628e57d9d2c4214c10c10a108d304495641992c56d19b5d5490678732c426c5bd8d28421432cc691a608d2036a9a334a10cd0ff5ec19a638e6588669820ff0e65887f956568f2458ba9690b1142cc85b5990ce942305590b11753056916433c608cd0c119ae9863863ba63986796f32c18e1c49d3847929c2840e1b7e22d5f2eace83fd7702acd365c1161960926393ace8ad4d553634792d579))
(br 102
(k 8 13 0xff2ac19e768be99d5759b023d972b619733a3099e8b8ceaba0c733ced5dc069aee5658d024b1a5b45b4b115afc8f20ab0d27099d063863aa6b696216229c2ac8b0b11563495ac0af21761792b4cf0ad2c42a65e56d1fe558f495d067867946b68ff5e48b00ae3382767457433c7faf2558f25381a44695615e31cb1345690ad05895362d6d3521537a4ae8a98ab19668ad25483c8a71a209231c5dd7b66468cbcad20d51e42aeaf9652f25384bcab3445942c450cab3446f4599da1651aa3c88d1652c5796642acd18588bd1b954cbbaf2b4ada0a91fe5e4a70ab1526885587f8bb8ae22d790870a92ac34cb13446742c443aee5b4ed6642c43fda316d2eebcad2be8509790a9af26985dd872a5750675835fcb2829c8f0d51631666399e1767fabe0a723c2b6674539aa31ccf0bb3fd7757549)
(br 112
(k 8 13 0x17b1795a42f6cc8b4b3a568639da0568cb8d13b59956436c28c598ed2f23d854ca333e55c871532f2b4aeebe86897905188b2b43b4a966450c5dd9d3465e5695b404996663ac618eb2831cb32ae0ceb2e638af5fd590c71fe0b51f4b9afabbaba0b315a6a56d059b3e0bbb3edeb3a1872cc684ad5b59916d5242ee5b5991c90ce98e32c56b02348638194302e1b3a6393a3b21b4b51e5794d42cc6585dc9d159284c70254b360418e4a859d8b0af93ac0b3ab495903496628456af24581162849d6742b2364c725433abe8d91422b5790d90e493a3657961ca70cf2ee04e8795ddc9302bc9da1460b31e42b5815640b31e48d5e42542cc224955842b56d0950812b45848d674ae828c5591ed182cc795e5693454d)
(br 87
(k 7 10 0x18231c5fccf0b39ce0a959cb799ea18345490549a2a6b0606906917718326d6518cc099e0779d24d58131ca305b4deb7e5f57f0d961c57433c68a92535830a48c5ada548ef58cbb06cd171a21a2cd8d20cb234ab0284dd1b25d8cf1a2738a19bf1c95e41a670c7f9835fc5f4675755dd5d5243323fd772de1835742758d1770c1956b7b7a398d989516f2ad65060ca12accb50559)
(k 8 11 0x2d21c3302c68914d4244c10c094e1422b453a6a0a160ca08a726cc70cf04997b2ce5bccf50c2dea18609ce352304db25c3446796f05094e2f2535830df9835bc833bc18324d7f26cc72ac054a6a2e8c136c112b69490c6af229d4d03bcab5945aa82678458a70795043bcbd83c9d22853518303594ebb9366394615f58c28c2857929c30658d9d0ab162235793445dc5657d116ae85a5bb2be5d4134564ad63422d5d0a30b115abc85fcb98a36fd8b5b5411652e606961cc70ad2d20c75dc83146678c69692b260c3446a58b58d5f173146bd82fab495a33a3722f6b4b1654adaa68b695f0bcadac683e8af99e5a8c395d2de5183443e95f6a40a32a58b15d5e5811795b58303e83eb52ad8bc97d57410e3e98b5b5734d4bb)))))
(br 154
(k 8 11 0x1670cf574344678a95b4146bdaf22ea1b6478bb0bb6746a4bdaf25e8b784499e1d26386b5890735e4db02e5a90b95055d2da51ae62fa61c624608c717d1425db0618e36d730b9aba2f2b6946c08c48638891825d98104715619917a304cf18e51ae62e633e604abaee1b55bccc8b7aae3ca6d5816241a66655f39cb90b795618e34c234cf1772ac32edf99f0ab172cc9cebd86984dc8d33c1265586358b34ce72240a165c2856f2accb2bd590ac97939a0fa2c45e4a95b4735d92142dacc8274af56418e42af2ce867579073b3a6941dadf88b635592b4e1)
(br 160
(k 8 12 0x5585859f39c18e34450956b28509960e657c0af39c932ec1ce594499762be2ec24cb3849b164a8b9b0e69b42073b521cc50d6557c5856f36c312c28b08ad2d2b684a8b9956ae813a399ce32c58565635592e431c33ca316d0cf2a4bb0679672ac18e2ed5f28628da30bb14336d6359405aa86678c72ac286594db18e077956b28b533ca35ccff0b99672bcaf9871670e757db328e3662c21616358b255590adab265812a6783c98e7f9470c692a56d5928c2e428424cb919631ab9b1209510e2be23c932e56136ce1)
(k 8 13 0xd48b90d4baaccaca0db50cd918b1651652ed5f14660c15e2ee5199e17a25cdb50d691771b61b62eca90db0a32ec1526d8bb365ab0c69bd1a46ec3645f5c37447d6740db50cd92d2b2b1214d62c146142638cf3a414263972c4834a534a317629a6db125482ca5197a77b020c198728cd918d5b42bc6c816aafb92364e70b936d8b02cad08db34d8b0a9aaeb68c18d35dc3643fc59d7d5dc50c54d675b58d0a317d5dc24c19e739a6c5b4ac4850d6d31607d2de2bcd321c3640fa5f4d362c62cbe8684be9a709aee4e8568af97d58415f19e69b16c485185697734d9d6956906585a89d5a57d06d8ff3643fc638d31961a834c65b762eb1205aafab481e59d1966c8c59672e561604e1)))))))))
(br 158
(br 137
(br 80
(k 6 8 0x31a535b9342c0831c2e4a4996c086595d0c795eb5ab2858a48574cb18615d32ceb0ae99630cbb5655f0cc8d96045f4186a6b02a484689b0c157431d6b0c893132ced5657b)
(k 8 13 0x14929ac08ac8c3ad2366c0b3a3029882bcaf8c734c5a86495930276867559060ab2bb8af8af86ab9eacb42ae867569061ad2d095361c1a6af869b1e24c4c4609993b4316d083426ab16acaba1923d43d498b4254d8717dd50a6869892c085dcbfab20e542c5acd36045ac302b59a61a6af8d6ce8b5817aacb2261831c69ad6858644d357c0d35ac3ab02e08ac830cd360457c496bc8f0a39531a12a599069b026486085ead6ac8ac854b023a8c08659da2d4494c5bf0af0ac8b59b2579ce2b22beb4817a6656d3b46e4b54c4cb02bcd556412e4e8af36426c5793e071364a930d3b0a68d526c61cad2fe30ecb84a8b7b025642d2564354c942c254e895957c30cb59a63eb3a0e767cc786056b34c3d4acabe186186698b5abed781a6c3ad6e091e0b48bd3940b529d693550b16930e19217e74d695acd362d7d))
(k 8 12 0x2ba284cb0324f3574336db83e8748a1685c3064b3a698b6a860bd8fa35e3a5c36fc095304f32856b564af023cafac6638ac96732c18e2d56361c1af5f46bcc7942c0834cc298e25434c769caacad65c81a6b494e067b42b48acaa615937ece86a8c58acb3a648ea59cd35741425f45aac605ec952bc7d17d0c9674c594e69ad67a82b24f92e16a2ba24caf1812b24f9d216b63c574b5aee15d52423c4b8af5a4bd0b1a922dab48c2857cc15755931cd50af9592f6cc96315d16d159574b59822d6b197635e2b29b94605a93e418aca6e5799e0fa2fac583e9722b41722b4730ad6448f0b919207d2e4c096758ca903e88f2e4bd34cc3))
(br 152
(br 143
(k 8 13 0x1772ce4699ec6811a67b1ab58518498a332ced0624a12ce5eaea1e60e51c46598e2ec6985dcc92b222e3b58912456445c76b12b3ada029cc1334564ed6142b2508699cd335750cb1a61462d66588b9a666adaa3819731222e69b3ab4b0a1892d665d590b5b12b4b1a07319726cc7027ced32c58c6598e1ca5dca30c0a2e6999a0c532c69aceb6aa61da0b513ac0b3a0d50ea16a45c13a6a8ea568658f3048c9b2b4c71a32edbf67432c65cc086395a4d9da0ac84d992ceba21dabd8539a666b0a177744c28c3b121597559d15917734ccd5d416acb8bd9961e6578bb061ca993663833d231e65789217954c2ed770c399b32e6149b332b582ec5a8ed2042ee408870d375cd2992e885dc6a8ad66466d75564cd5b549)
(br 137
(br 166
(k 7 12 0x1770bf15e6a86985d9aa1751aad593e63827cc515934ce70d30a918e1022a4af1f56b0192669aa698699ce1520d3274c90b995f5d475054cc91ca2fb7e0c514c3f9423357906a8e72bc192669a6b594e0625bf31ed5a9213a13adf84e8a611a18e69b3ac282bce717f0bf15e11a5fc5f6fcb39a65498629218ac28af93a102b182b439cc48bb57c3124389326ccb394ed)
(k 8 12 0x5ec65c54b126742466999a0c52845dccd51c16f32e6259d5a4117304cd0c13b54705489d11a5a8ed0624752b43244d9daea8332c4875abece85d9dadf82d55f0d332434db9335496142d6578639ca1822bd470e50c13ad531852f2564a982be565a574418e72981625491246ccc79232d62461a53255f74427c6a869aeea3817a60992192186ccba20fe27c3043f97edcaa6668628b7996b3832cc10cb66430c6645e95e6a8579ce0bc9da152146a396a659ca9dada35e0769422f2625676bcc5061d67625690e50d5996b38dc99ab683b4e50b59592bce74ed8d))
(br 145
(br 97
(k 8 12 0x12e13b2ce5d9aa37e5bc3145695e6985383049b1425d8af33c1a61a6b78be16d29a25cd523c6d09a8274a119aa4b0a16a071524cd5b45a41a638ab23a58d066ab24d433c564cd525752f40cbabea68af96f0492bdbf06f0ad2bd6734c6242f4690a69890f45e8ba98d1a42345e8692edb30bd304cf2a43a4668cf021b2e19a3a47925c578668538c50c126cd50ccb1e2a42ea3c8249824d99e5d93e19a152df833d9757c2bc678cd5b419ad7aea15216a65cb4abe34c34c5a96719ab6819a2f49b33cb7b1aa985082bcad34c0b965d5f14933c9b0cf15a54a9a29a2f45342ead98ed1823899e2da2f4d34d4c7)
(br 105
(k 7 12 0x5342bc568495b467d6714d3342eeaf82f57f33cb7824c5e4c699e4d8a68fa99d234648d52bc0fe1812f4cf26c1c4e195e2fb7e0ad1724284684d9025785c97a6686a9790af1722b56d0bd6356745c2a42a56d38e5dc214c6be61b35e5d70bd9923582b4c91aa2a632e355b32eebc8366a6992c3baa334a7)
(k 8 12 0xbc853ad6034ad608d5e5c326c26c26cd519d62458c304634cd0a6af2509368b8cc8c118d0a126d890c127ced0d516310ec496a5d82ea5e94d75467467462a9a5084f9533345b426d493b42ea63454b1213e136a9baabc946678674cf0a916d19e7295e15316b1672ec8d33c26cd52d429a5d85199e53826ce893e13b5b45b5495dc2e4a489a94927d890bb0e19815b59b09b54c1dc4fb124b85358926a2fe172524cd5b4a33b4cb05dcbd5d421426c711bb192249675b42ea0a7335b5332bb98916316b15927c19eb1b124db2e0ed19d2842f476815dc35b5bf26d7952461c578678a7066b0e76ba218a0fa19e539366a808f644cf26c19e509761b315e6794e0e52e4ed6254d15f09f2e433cb79460a11a36fc58d9757c36658d9733c9b54cc7)))
(br 81
(k 7 11 0x5bcc714d1da1362bc25454982286ba97a6782745698615a1525e54d3245e9a61da1ca07d2a4cf5341da18aa699e1dab7bd63a8a6a761350ceaea5e8ed0891523154d33ca11a118f0a69a168cce8c1564c31752da4ec13ea4a9acd8192dcb02a98538bd89f33c50c8f0c96041921de19b0e2fcbb5dccd)
(br 93
(k 7 13 0xd58e502bada3462fc635b517970d4d34c24c648698af2a408d2e462a9a30eb6a6a30e2bd4930c0ae63d6d0578ad5658d50c35436ac28d558c614c30afaee15f324ac9861862d6449a6a484d861aea0ad2ea1a6c6986ac8c798d0cf159635755dd4333418915aa4b0a19133c286644cf674186a199aba8bc8638cf62c39c18a73b56b1867986a694231a175634b6a6a18d34c33c2bc4fb0e61a9ab38668e70d530d3b)
(k 8 15 0x5d40f2c282f5356842bd6f674126e9861454992ce8cf85c9ce1926ab42a682b49319e3a6604bd63439cc686458d54c6342fd6d4d45ec6cd7317e322192bd85c8a9992c0af20a933d8d53418e3954d04d99e19e7395213635424ce72b42daa68152a690a11a9a8c609ab12c392657892df8b794704294e2bd6b04299d29c09b6748d2bccf14729a14e2bd6b04093610e53aee1360ee53aa66484e8b91810cf5ac9b2f4cd19107362467cd9af2312644d5b4a356ba83025fb225ed6d02a65fb225ecbd0af33d8d59c5d4614564c293613a9ab3a1520c926c275356854d09315a3024eb1a1522fc3225ec9b3421362a4cf1812fc13a29d355bc5f6fc0910f2ac94e2f4cd0cf0691265face0d31ce4985e86d0ea2846694e0c954c34d355bc970a92761ceac8324a48a95349d88619e14e64aee0c51bf17cb39a60a16746099e9a95e0cf26c6985b5490a7534c90a124c29adf870d7b0c0af6b999e34d3531cc3))))))
(br 164
(br 102
(br 143
(k 8 11 0x48caf8ceaf62f628e1622f52334d750d31925ed85091b766141765ad855edb915f2861a20d52251734d7d0a18919a6bb96b17b16b6e58558c32c19631c69b36a981369198e66c28efa869587225b357c3366988f1232ed7706997938665d530d31232ed770cb1e613663867976b5b721125a42e9610918f361c19634c79b0ecc9aa19d30eeb86a8b167cad5f56d1170a99364f8578579462eccf0af3cc0bb1e6cc96357c09f235992eab69960bd3445dd1734d59)
(br 139
(k 7 10 0x31c31ca18b18bf09f2bcef28c12327c9b19e17758cef2ec5f4ac863d771925d85f95e2de30e26cc71632de2f25dcb1b565dabe11a5bc332be9232dece864af2b6816291ada2beb1839af2a198615a34450d4703eb3a50c50d470b11aa0b11fc354ef0d52ee57ba6bc8e62ee2c65dcb7b3a2c651d43224d3)
(k 8 14 0x30258d9715d0fe136cb84d98eaf83f8b197728e579a614e34433cd307909f2ec7f0cf58c29c688468d32ed771771a6ad8c08cf2b23325d45ac568a71a2488c7af6b6b2e0d3344b195b1ad9d06384d99ecb9c10679760bd26c4b8c718f12e1c5ab30d5f0ad2b6574538d11610d109d32e4388d2f4c334c8f0ac91a2ee51c58d9757ca117d197564bb86986658f2e21da61d7d6ad6d50c2fc5783c8af27c614ae91a0b119f27c13ecb9361e630c8d6743cc4f8c38c3b2e4d8c391abcada17a27c04fb2e5bd5332c6192e1621ec17d26d9927c2744699930cbb57c0fe2bd9d16b14e47891823d232f4c334d13)))
(br 190
(br 122
(k 7 14 0xbb18effb6651cb781a49d0cf067b3ecb936b595d1c918967dab08908bbaa2c5696643129197732ec38d28c48ad2d4cb82ec63ad605899eb58922decc9870c3861cd348d776adaf23c6accc8cfaba1a6c382d57528e6ad1750c36656da51c12ba695ab06ab82574d2b0e058b0e56cd566579)
(k 8 14 0x3322f265daf08f1752bc2bc9b0c9246224479a6c78724e0b2eaf8b78b7b3a33ac782b6c495f26c5bcaf9a6ccaee3ae2be7283950b0e92f269ae61172ba34ddd08b93624669b12d5b3e898518c79af5d424c344d785bd77284cb18e7285685acad7659919930e2165dabe31e5ac63d5b32e4d8b781b4bd1fc578af96f16f1ad9d0c91627488f34c2b64d8d33ad810e730e5ac15a7286886486a8e729a3c95ad28354578e5144b48812d59d0d51891ca58861cc9332187355692d5790d532e19950cbc8da11214c768bc86a8cec38648711125796a0ad664e88c90c916a2f45308b9796ad710d10c715e286688ce9977444717ec3b4a618c385aaf275ada15a26c0d1674574a11a55e4cb18e728bc9a62e61da575971af5bd990bc9362b40d25e93a14627457597051996b7aea2ba3b45ec65adecc9861a67582b5991732462e64fa2e3c2bc95d2bd59))
(br 80
(k 8 12 0x5c419e9188bc02ba8eb061ccb12331c5eccb8c4b3e2bcc7936ba8c484f9475dd5d44c6143ac31ebda26ba85d5231d61775740c367d2331ebaa26c48c2857513625e524419e7685dccf2ec246ba94d31c1ca6387299616f32e32e4db12ba8e88cf9976255d44c1362a4cb18e75b02057d9d34a7299631c65d750bf19d0972f417a72976658c757414c76900b2e5bc5d421663a0165d630c2b3a3b4196faadecc986136758234cbb0a32e19d6057953427c468e519b2864a86bd8934a665df046ade33627d976755d2bd59)
(br 223
(br 36
(k 7 11 0x5ed131853d466d6d6c42f663c2b5715b5a50f52261a22467a8b698944cbb1d62861c948d7904d48f30c919ea3ac67058af22be5c51307395a2c4f51d63cb0e2b20fe3e8b69592ec24cc739422eac8ac98161411a3021caac95ac2b3a122146c08eb1810e723c48c33c855e4f506195aaca9a2d63d43127aaee3a26258104a9aa143674bd5655d1132461352d4918d61861a29191e0c348cbda860e570c565a50c4a46c39695e46951f5b4af)
(k 8 12 0x18709d0b50a92f4e55e4cb15f16d09d28c24ce55e4bb16d30e2167298e0ed2bac08674ad13aac85d8918531da3cada2be6040f22465d8c75e56d61cc315d1432f2312aeb3228629a34448ccb023c9b09f32d232ec324c75e5873d43b42a6af93a2a6c39d61cf564564c0b0a0bd5645ad8567467430c8b9d21ea5a432e6750b2f6c0af2a687a8b5b025dc50cef8cd943675595745e4a191f0565a55e48f93e18e0a1b0ebc8d130c31ccf48c2465ad130c39231f470c91ad6bc91f32c534a191f5ed6d2bc6742b24e8759592b430e395813b5851871ca0e544c7a94630211e1aa11e152bc87aea8853d433c72ab2578eb53474434a625873d41d6488c28c3b127aaee1ea39433a66cb5b12c3b021a5143674af0af3955957475))
(k 8 15 0x688baa2e12a77c65d9d5740c727d4d1811972dec4aba0cb2742b415a658d32e2c08c38ed0ed7d5d15d409b31c6596a16f5acaf5759d0c73a413e15a8598e34c8f44c2a4af8ed2ba7582b48f0c928616f6243548f28657aba7a832e5e4ed33aba95d1893a2488ec8568ed61468cad876b2e28e1c316254db32ee64af2a695d60430eba95d1220548fa658c91a6c09d63023020d332ec0b5e47834d9f0d351c6c434cc3b0264af231251c312c08bcaee64aba7a8428618af2745e4254ceaba6a829a234d329c244ae95e6885e4d2b9e1861da22ed2b9ec2838866ced625752b5590ceaee0adb12a6b3e33a1b3675d12442f2cf8cb9da57430ebb97b16f54c19757dbb33e5d5b3675810a395f67c54c29a648d357d813ac09b16291878db32ee24677d8932424661cbab66cbaf2123624bbaba7a86cd791b52de30a5d579674324728cf875b36ba9993b4674785a55755917dd5)))))
(br 172
(br 139
(k 8 13 0x14626cb385d8a30da508bd33cc10182ae94267b327a84ec5092306099ea197618e51850c2f51f194574a68fa0ae3a4634468e750c17a2349b125bf15d1d43245e8d98c12756734cb90d11921ce19e518c58751856fcb39a608534c1e463946d7867839c8534c51ae6bd8648284cf192a68284f298f33c8d18d33a2ec24c2f93b28c366698365eb2204697a698b79c30ce96f70d8933d231a12ba142ee88d09b0b999e518e2142ba93e578274b90d291a2759d2da0ceaba628ae8d11422ba15d5c4d32e47d13a3666745744e9825eb4218f2344e84689d048cc52bc2bcd3125bf2760d119e578579a6b3b1a146274284b9a4605e9a6c7834d5d70d911bf2e216763470d5d3057b5bcc3)
(br 143
(k 7 9 0x302538d128c5759933c3245e8d134c17a6986099e5ac13a1464f8c732ced18d2ba0ed11aae98219b7343aaea689720f32165dcd304fa462e632460a161a65cd7733c0fa1ec2461249517a4699eb58216678ba93eae8bd344af)
(k 8 13 0x33ae18a6b4a1462bc234578e20d30c133ae791ac7b1a1760931a210e26c9f32c23c629bf2ce639720e1b0abd8bd8b389376d8f0c528c1464685bdcd5d4d130ced0bb0649a60ba19e5084f93a609ea19613a4f86789f18e6084e99213e11a4eca3344c30b797b1bc61850baa4ec644cb93b19d0c31e6c8942db8609730cf65c5bd9d322d28618684eeb221e8716fcaf5740cf29cd30bb0a131cc3063d672ec284c72e432eae8c89730c730dbf0f31865095eb585d45799e34c05eaea5083c95e6793e18e0bd674322b78ea17230c674af59cd31a30c3322b98578c35ec54c609891722f63864695e17a61ade15e0712f4c3634cf5741866382ea5e9860bd30cbb07d08117a468c32bccf0cf3945bc634332ceb225b5bf0af59cd35ac31a1f45e8c71962ce678e22bae1815eaeace08d30d3b09db1a15e28d5d7ccc10c31672e417ae195e698e534523)))
(br 117
(k 0 0 0x0)
(br 122
(k 8 13 0x18d0c2a9a5f434c60aba19d575771772dae499231a574224739423866342859d2facf8a199d2fab6b320c15b421462a9a2ba2f4608a68a3aba698a68d88d15b47557d724c9019e50982ae96d2faccb0208f8895749f17a07793e5d8b399613e31c11edf97d182518bf8d2b1e2b68b92e61b0e0fa2f4324448bd27c2fe5485747d224c32bc2ec658d102344495e61a2e73845cbb15d30453468891aba286c795e0a35741f4af3242e418b2b6618a32da3698214d0a69223e9a214d31e3e93e254af224cf068b862f46781cc6f15e11e5c815e3e9a2449861a25b456d5d324574344bd08933d1f0518a715e448a18b69812de378af2a46782a54d3252334d89)
(k 8 14 0x56ccc9c96cc06956d8948c32418d2343e9a673c574c6b0ec4860b32ce82bccf08d17a69a860ceb02648578d31870c128c324c69a62bd430b51d1574c6b3ac48923320389525ebda1523326796abe8648b50c1172c681c4baa2e1a15d4b91753258105accf2bc5d4738c515d31a322ba9a25d8ba88d15d1a22ba5d4c548c42cbab22698cb82ec69b1a342bab1e2eaa68699921a238663861c91aea304bb1752ba644d32e40d17518a39c2e4468478af314d31cd8959c0d13256d0e518b5b45f432c649dad285dd99574b90cb1a20af39cccaba1a21a2ae9220c331aa6839cbb0e730c304578e548d5d2e425c2e4c105a923574c695e0b5172859ce3956d62416d0c3624d112332ca905b5870509da919962da2c262c7d03eb12b385791e6897217f146146e7987344c96053b))))))))))

theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro c h132 h146 h128 hc ho ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  have h129 : c 129 = false := hq (129, false) (by decide)
  have h130 : c 130 = true := hq (130, true) (by decide)
  have h131 : c 131 = true := hq (131, true) (by decide)
  have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
  rw [h128] at h150
  have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
  rw [h129] at h149
  have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
  rw [h130] at h148
  have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
  rw [h131] at h147
  let fixed : List (Nat × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, false)] ++ [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, false), (76, false), (202, false), (82, false), (201, false), (159, false), (123, false)]
  have hbits : (mask true fixed, mask false fixed) = (0x20000d00000000000000000000000000000000, 0x60000000000905d249208000000000410000000000000000000) := by unfold fixed; decide +kernel
  refine close_prescribed (l := fixed) ?_ (not_goal ha) (by rw [hbits]; exact closed0)
  unfold fixed
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h132, h146, h128, h150, h149, h148, h147]
  · exact hq p hp

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1.result
