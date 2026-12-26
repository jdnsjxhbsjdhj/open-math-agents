import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
Recover the other four central colors by opposition, without a global symmetry.
The branching certificate has 25525 leaves before the three automatic splits.
A leaf consumes one zero bit. A node consumes a one, a nine-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 256 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. The split positions here are encoded directly.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1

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
theorem closed0 : ClosedState 279 (0x10000b00000000040000000000000000000000, 0x440000004416c401444400004004444000000000000000000) :=
  (br 154
(br 182
(br 94
(br 112
(k 8 13 0x55c1eeab95335454c3dd570a9b229fac21871eee48e90f7042aaa74b320711a689828ee28e20fa3ca38a467bb02ae8ab9910c5b0217f6055d030b521ae6bcb5b02aba4615314628e38b0287aeade8d48715a972443c54d8d038c851f5a9322064c0ad489214655c266c8aa6e486b8215791f42a671849194a95d4184bf8871460af8851c4e9061146215750492c5a909faba55c27e748bf962afb1a9c8a18194d754c54c2a6ba85d22c69a260af2cc619461232be4d89f9c113f5fc4fcbaaa66b962c08da2aa34c10ac78713dc1c4e90abb92e087b8389d2a98a307bafe28c54c2a6af9ee6ab0231e2cca18749460749165ed575fc3ead789190f4cc0b2f083a8dc8e2c08a95e5535d5a1)
(br 117
(k 7 13 0x13ed5857513234574c88998f29cb5e57554c11219635c5f0b724d531810bcaa6baa262be15627d73018e27d9930557046b329f9e215f2e6a9aea07d0964f857d47704276cd8852346649f97554d5d3a43a45cc87aea147574af1734fc19420c71304a332427230428d7532cc3)
(br 97
(k 8 13 0x2beba84489115f32d6104ed53116548378ab9612ea548fa0a9aaee48ab953484911c427c5d55d09f136ab85f04fad63a8aa95f4ecc11530d704693638aae2761c4438baabaaf8aeaaa6a85488715528c1c4bf1210908e2c49391475d4b3062d572aa32cf717e6a9e21571c4091b76a9aaeba826c3e9e2112308255744e47044ed7f55c2aebaaa617528e28e9c8cd96b55dbf15d15b4e42a6cd96b55da91570b35753b57c2240de388971555535c04fa4657c9b060a422597f55c2baad9332feaa82242de635232befeaea11e22448caf8fa60aa6639d20e211e36851d7f2a6ba82a4488e21ec0e2a991e4589d8589220b12264692e6085884597e07b0e24896667823c9b34ce7)
(br 157
(k 7 11 0xae91a2fc6ac1165ac9fabec08468bb1365543055f574d715d038976468bf97e0f72fccf3c417f554c38c399e9c8678a98d50b333c91067bca448538b33055d0bf099ac2c08c38b117933d39644e70c19620c791eaa95f1552bd131551570e49aaaeabe7b9c630e55c6253315e187322044b9635947664d74e454c608af8f105f8af554af8c2332449aa1552be15e42b326a4c9574e9)
(br 107
(br 116
(k 7 12 0x5cc3dc60abe48c12e27d5f04faae918c2147224b99231430adb1ea38ae82f9976353f57c13e2bacd9331c425c2bc2d225551231362aa2423a827e8146d57c918fa4f8c2d58af899aaa48c48c5745d5571623f866c7122c55c7d27c0e75d4750ba8ea22419091aae51c7d25d7f0b583eaba4f85747b1164b857d3f2662beae936a98af9231165ac332448c495f7955d045b160f648d5b4e48d)
(k 8 14 0x54c8b4cc3025d5a1182bc860aba07f1764b8a91750af2ea38b423042b645a26136304b10a992224650ca9936152478ad88b44c5f82423a93658856e585d47b05fae62ae17e9f8ae93354d8b025a722725f97556c8b054a425d8be1131ec2a6908bf15362c44c5fab64584697f2a64db2e2ba15321c26c4593eaf81964b90e32e2ea3d93e6482be5756b51c242afa8667899861d9f0890eaae872da32ec33d6b55ca9a467b84e4a908b1924f8ab95315343cb9826cc1555210af93e7b8b991917331e5e55f2c4e3))
(k 7 12 0x15506a97915eb58aaab62720af8fad782b6c4b1eaa860af2aea8e0a38fabc8c09752f29082e657cc133c4dabaa99c6090b4230579060aaa9981f4c157423c2ccd519228e578599222ba4d83e89b0ae99e355a108f14e2ccc1045cb147056d7951ca98fa1a63249b0cf29c5f8be179166a383055d54d9739c15f0855555d3542fe5798e0e75d4112cc8afa8654d21324e9))))))
(br 70
(br 156
(k 8 13 0x332b28c589d8c88b2b0ead9ce9f827c36ab61ce3cd552bc057244e70da459ae1ce2dc58856ce744c35c618770772ba2a9126982b6594f30ad8adba2489ce1b44fc2b6798e72bc8914604515f45d3f15e589ae112659e227e2bc67861c699ce899f232a2aacc89095d224654654ad95566462433cd1b32389222be654635c13125c8798738ae44c1ae2b9d20b43a413b5fd5544c7d0f909b1ae4883882d44c456e41d26985f8b119935a749ae19634c34ce711f11f56cc368c276618cf37d650cf214c1)
(br 174
(k 8 13 0x898b911312430cf12c21120f25c8449ee44cd515f15f1bb664c4b9a7241ae37a61b3232e1e5a18a42bc3c587069b52b9955754e90d08ccb5a748b919509f8cbaaec38abae6d4848c8c9823d21d2f09721123e43c25c982ca85cce96a5610e90749f2304910c12e58975458423e4ec584e71e6d68c4baa60be22281216bdd519b0b975466c9dbe2d6ac20df0ee3e8bf06b8c30c38a55f0d69123e43ac2ac52aa9d2cc82245c98204948caaa2913462c246609ae5543dc244249f226be20e9182448609221d224660972eab12f285547255f1552bc898649d67488986f8eb30415e6a8a39a67492217e15f3a53b2e485)
(k 8 13 0x624a48891490f715c749221b90f7804251f5551bb2463dc5fc87b06a9a6618321ea987598357d3f0eb06130c3248509b1ce3ac39c91986dd8dd8e4a760716ecc33dc38cb58718cf22c62cb588b30c32439cbf16275b3eab80fa6096207d31227e24609533354d701224d9aaab9867b8bf8b7aa6116ad830c23cd722403f3ccd708930cf70eb09f1e639cd704f99261982ab86a8c9044992758e599f35a2d6af8a387764457c27d5761cd74fce901d6c587b96f35d5309d9d2ada660c906bab6c39d29fb7a06b9911823dd534cc07d35c619d20d52ec5246b1894ec6a499835e6795f35d3b30cf755d8d3c464434c324df16f30e554af9cea187b8c10e71beb7aa61335ac2b64cd992ca5acc10bbaf61be332609895bd5306f8d3584332b588b41a3160bf48d5b08f2b644baa08f34c48c2b68baaa246c4b7ab29d21722c2624245997543cc7483a523625653055730d21)))
(br 54
(br 112
(br 156
(k 7 13 0x1ab26c6e55b10f06e49f3a44ec0771ec9f136d5962afa7e08128c48cb12bc61c8785e4dc9d2af91622615f56d7533c15b61c7915e638af8dcab615f302a395b165302c3843c38a5cd9b2b6afa8eba8f20e92eacd9650b11d2af9162bcc3)
(br 174
(k 7 11 0xe8887a76246116b993b7244ec1475d4e09663a5d51471af1d242b9202e5756bc20c57c611727490af0b520cdaead4af20d754cd4861cba8e28986b93f1ce17228e899aa2ae51c0d71f57505cd3f60c7128c2eacd93b44df571581)
(k 8 13 0x1f455ce90c3933075d56a4266a988baaec88c1887843cc34cd916e46e4353028fa3542e826db90e36441f45cb521c626d0f0b909b34c6aa7e4282920e3324851f5a90a9baa1d242b22248d48172cd95f099bea27ed7aa6c89a97544fc38d5b19b54cd4b723cbc21ce51c246b5a9216f31e8c92354c6fc35c63d8b4ccb58a9a9251d0f18f177634172b98b5b2e075986bb96b61da91d508f13642834c7b90a30851c26cc35dc4cdb91e59155dc907915348c54c3c9ce063d232beb0b721ee0be2c8b964557057c73b726b85c9a69f9522ae6e409fabe718ab8aba4627eaf936589aa0b91ae87851caf60c16b22d3344c2be618d31c61a66b962b080a31ae61af231eb5aa616b5e5471ab1af0d760ca1887a8eb08618b91c662c22cd754d3308787390f644b9aa62d6afa7e13618b30c62cb59aea98cf08b09b1e426c5d2e40e271847cc59864d9622862a663d8b28d575d581)))
(br 92
(k 7 10 0x24637c2ece704f9829087397e28c57464a0509f2423a9d21ce10a0a31ec4f9d2649d60cf0e762c355791ae5f857d5d3a53b0c917e1ae37c5faea13e3e4a9a424e437c5f9aa15626c5183aa426082be18aba4e50284f8ae9aa3c8815572424e4753a4c3)
(br 62
(k 8 13 0xdf0ae9ee2ba749aa1ee15d2fe6a8c960caf0738a9a1e1f22a664a421825855d0cf1829cb5a15315f3a457cb15e4a4b1a03555d62cbcaa610f0c157daf06aa1e57d7951c2be6a8539926f86485898215d54c594b31366a9cec0a260a9aea27e7042ea4faa65884cd132cc1532beba842aba4f9d2649d609a146238788f923d0285d4e70f120444cd52cc0e90e4df07cabe588aa87b87b8e95755f09d9d27883c8ca594d526cc302ba78912304f72262a62be3084f84fb9e789d21123296517513f15e3dc3dc6f1531ee15365d3f21c9715d22627e574e91614840d63ac5f0c0b8ad484fd730e957ce35d49f3244840e243aea3c48107b1d6594605490f128c22e15e739360eb0f727e3d93e0cf27eb994626d9709f31ce318d3024e53b2c4d7)
(br 42
(br 97
(k 7 12 0x3220e26a8518c11d448404bb52afabae28788a9a422684791f06099257baa4485488b0a913b2c4970a90571625181ecb125c4587890238830447ce928c1168f90f25c890608ea2048f35c2921554ccabb820e93ac9d8ee1d2bf9920453a4d5089204b304384534c644c08a937c37c224e91d447c3046f1a60c11d2af9be588ba95d1d22ea3526055d57c3a4f13549b)
(k 8 13 0x3122048b1ee27258828c1492ec970f12724d9ce589d208711e738cf30404fc7b2c421c5d47b3dc9f5ac1d2584bab52121152bab22ad992022ce4b127893e1e2748ba83592e26c8709b22427e3d85d92e32e1144644fd5f38c9b2c4d506a8325492aa8b86255539d3309cab619148433d395545bcc08cf57d430bca1e1c60c95ac73a66c09390609ce33c57cd557547181071af2ba86486489a5ecb7864b02908304e719e21e57cd55755344c4fc5186ab060a3634352305c9574f71d20e93cc3ccc10788ee0f12beae9d215f634c09626a936155574554e90749923558332257839d8106099e9c82a6af9aa2be678c49ceaea269d811e6b98214631cf305e4a3126c6825c449d2ae8a18439471ce3b8a48b31e651ca30a308127c4b88954d75324eb))
(br 22
(k 8 13 0x2424e4611131920ea618a4921814790698c90af3546118242835a3caea04ccc31e5750e71869cb720c944c324eb21429043a2632424c1ee6197e0e71c6c09361aa10e8986049b30cf91923c87c95218614e648f12046505f88735433caf0c907b90e136499aa2760931ac4595e15d4ec870d526ce744c27664854c87354d70e7043946649d60f91025182ba6e4e924cd30f92a44e415d21c909a67c854c6f16621cd526cc3224624648604d5039d813553b181067a72302aea76578eb0354570ea478479a61211be7c8c09aa4d9863c835c599aa32422630cd524c0e9484c31923a9121810d75d4c92a459)
(k 8 13 0xc684848b60412122da920422c13e4599e1ce17e2ca90916408b16242c41ce409169c8458ba8ea09f22c449ce1532b6ea8bf8a345cb13a4112ad8aeac207493eb58a98518472bc69ab6ba9922ba54c15d3a48b1a91a9574c69ee7885f8f709b09b3dc87224124604e32c4d518d2ae05d1c44b864946ae83a4e70b11d26487b8c093e302589aa9f8678679ee3224084f88915d1127b9aa3a48b0589f21d227e739ae0c48f13dd5d27e1162329faa6302bf9aa4d89f85f8e94e455474874b5a356c1aba57a760af1a67386384d94734cf910f1471614cd8107102c8b98cac08f20451e454d812255d354354524ad86ba1eba82c26b8e950ca9a4264a260b14fc22c748c73cc1661665781126b9629f95d584574e90470f20f21529f94654d75324eb))))))
(br 46
(br 112
(br 156
(k 6 10 0x10e33c17364c872ea2b6899a619e32a6b8ab8b9b2a574d31ec22c3896216231c0f66b91638a2b6d6873b72ba856d130875d456cab8f62c4d38b456ce0857d430dcb32605476ac44c2057533c5ec6e55b31cf9)
(br 174
(k 8 13 0x48854cf71d23c891b9a65431cf88558ba99e31c2690acc832ed7816626c79172d79aae28a993f1ad3560960432a0d6aead78e92aacc848caab32bc90b1688c848de51ad3541873366b848cd517539daf715e10f727e18f10ecd98b54d1960402c93642aaa0790b2aa9ee042afeaa9d2ccb7a2765e47c59907d1af2263c975604f91610933a42eacc8917c42260abb363caeae2889c12c08488b9b921ee5e4326af9d2f083540ee6a8a7164f71573a555215a1)
(k 8 15 0x185b95240cf55d231b92d6af843a1e19410f35c3c8656e4716640f25cb220c598f585c9043d9b07139c6abe2cc81ae2cc590afb1e3284cd8f7741ae195336b59902a6d7a1edcaf2f0854d0f10a1e5918b41b948ca90d77242a46e5c958417243c4fc28cb90b242837c8f1cedc8f22a5916f466439240854c9b0b23cb222ae16428cb96e4a49f22ae08b55cad8afa86f08678790699362c833c7915228cb921435443cad9ae0811432145906b8457b413625cd579419e33e25cd5794191c59915315304d86233ce71f41f243972548a39331731a633c870710fa518f2dcb42372026c6ba7eaf9ee1576f4b13540b94fd5f0c98cdb42bc96b0c5af221eb5a7e0919366ba66a980ea519ae37e37edc9dd0e3b7ed089713351c9b15309726d8b173033daf22d475ac75aaeba82cc28cb9122c8813339cb36e47b8a995734e2d13f1662a672c9706aa3243d476f41e467862ca18ca6996b09b61cf958581)))
(br 157
(k 8 12 0x931ce0598e26083a44f8b126c2c42a6489265f9f26f89c8c3a7e64455c61d3f0c38fa245392ba748438911d22725751330404f8d62ba3a9825f805557471304f70b71392ba4f9d2799ae0c4820c9f146609ae7b8226c39f206b1c45551330539057cc144c0a3304d73dd5d33c2aeaa95f15544c3dc9fb062b618417eaaafe332122c4aa609f12226cc69ee13660aae14712e1ee3e83893637a48b329f9e217f5245fd53035d230b5b5eaf9eeab8304d715f2c42a6244972fd3f60427c27cc11891e20e22bed58ee4d8788de90a748c081c457c3f8f24d8af88530248aa61822146b4792e4bf06648555437c7ca1e57d13574d5)
(br 117
(k 6 9 0xaba6608b0ea60aaa18227e28c5f15322cf10e913f63c65c8713f1d228c9f2ca5b8aa8bf31c65821c771722fc5985f8b113f30e2a4286439022c5750870389164f8898b9244c135ce7)
(br 137
(k 7 13 0x17f585330999c633e6faea0adb7acc818f6f599554664af9ee39d471bd342a984294708b54c6f922ae8698b1054caab326f4853541e42b6459ae28e699ce7486f82155d09b2a6af84985989b27cdf0ae92622ce335454c2baa991614e2ccab022c9f35c1166b97ead9ce60833c748664c08f22446f065afe33ddb0304adaaa71946ae839d212d60930e966479189754c0abaa987393950cf9)
(br 96
(k 6 9 0x27cb720c2dc8707385f9aa3584f99e45813e5b90621e2dc8715410e106ad84395b1ac5548b27c25c27c16916738ea1aa05b8cf39c8b28c2a61c67b8b13549b1f405749f464f31cea9839c752e412122c9f33c91)
(k 8 13 0x27e17e45a7218719e2dc710dcb3240aea0b97541224589f93e738b107113f26c4589f93e5b9d21722c413316e43d993c4c08e20b721ecc87bb02489aa1362c44cc9c84e4c3b969091619e0e2c49ee09f0552dc22c22c9f33c7109093e40aea0bfa667b858822d333dd990788e2ba9aa1ee40acc9570e59ce2dd2102e4e756d393a62d18d15d1212ca5b8ae99e30e73b0215d33c18b2baa99164fce7624574a986055d79413f2058909fba219e90890b22ad8409812d6a98caba854c25c2a64b89f22cf71532fc604b11c41533c48b1621167b9226a85fc9127e2ae908eaaba74b7a2a62a6908bfa7e11633cf706791609f97e738908f733c7162422c1167393e1ee38ccf1a305189f45c21c552dc5cca19172ba678e22be39c32e738fa0fadc902ba84584586e53f27ce70a99225b9d215305215322cbf0999167b86e4f13a47108b08b3dc91355a1))))))
(br 62
(br 116
(br 175
(k 8 14 0x1c231c224c90d722c574f70c7116608384d74fc30c16e3548913f634590aba461aea198e2ba186c38ae9ee1ae9f93e3088984e54318351d9b03848557490ad63b822c618459829c89daba09b12e22c4f9ae9f861835c0f6cc992448f916463827e6a8ae887242fa8a213930cf927c6117918e324618458bb18326cd70f3a725753b1ddab075aea4842aeba92137c6acf08252f26a4094bc9a90c409d93e718c73544ecc92155d54c4e41136658b0c196b70d475740c322c5daeaabafe1e14841164f8c71829c8d489fa29134324855746a408b35c5134226860de52aedc8855d4b9)
(k 8 12 0xba9e150c5d53f5842bcd69eb17632a27d7556c27c13e6b946276bf84989f2e55713f0e12155d1b913b21419330557524524b11c50a3b8a618ab95d4ecd50bf98f35409f1855b2ae2aea4992c39e2113085574d518615333645827c31e4f916708ba88731ecbab62ecd703c8ee31c2243b82a8c131c9711329c2a655c27e3ac8557490844c758f22be2d1449f32412e27cc90a991613e6484f8e32c4d718678ae607f5fc19930e182ca8b931d3956c2fe5bd750d74855309f17604daea639c21aa3242a66a8e22ea70824221d9f23c5d51f13e4d9861a12ea3a8378871dc1bc5898e13b13b26cf727cd755d23))
(br 186
(br 112
(k 8 13 0xee8ed839daf7bcee86bd5f15348de560415f22c8782c862cc9397c5b90d71922b63726a5571b954d231b935aaf85accf17226c6ba1ef086b45b90f60448caf8b605cad6678a48811aa4e4d721c1a955d81292598c79a91997c4a4b9a17233c6a887b360d516e438ca19e18e4d90adcc2210a124c982149f1e4286c99472a62ae5dd8739c31c5c8d71572cd5f07857954c35ca30d519e1162a64d9ae43a1efa8a197731e2a62a6ab823ef0b5230879060d5d4fc63d5718b2baa9b028c85bc31ec0abaa9868cd7b720c322cb5b020f2605a955d2308708731e458d49b91e419ea3822c390c91e44fc458e24380f62c9ae51b0287b7a0a990ed794304d9ae4fc18635d5319e2a65ecf7146aba3218351c2e53f0dfaa63dc75aaeaf8b795d06bc30d7b3ddbf1816a55748da1)
(k 8 13 0xd611613e4399e3e22925185d997292439ce6b8438cb0c59bb32e524872426b98612112138cd718658822c6f821e4594621cd739c37c32c45839c8b28cd730c0b735cc32c4c11790bca1ea98a994337c2a6bd95b10f26ce717321e39c21ea3b2a13e2f24daa62a615d1535e50f1dc27c305952cc6590e13f096ca84f8cb14726d532c4eb0cb16228e2e443c9b39c26c43d5307521eab97937cc31bd15307b3dc2a4cb94921c1d631d810a9996a4c0a2462b6738c30490c0b7a38aa6f292e15332e2a63054921c2a45b8e32c49b03881c54907113f17dc56a43acb71441472aec085ac7b17c21048cf755c9f9e51c5bd27cd732451ca995f2461363782a63d9924f8a982e48b25c33ca98a99921165c93e4382b6ab93e2dc7196204faae8c8a99e213e6f891826d5757cf730c4647397f15f5741bd27ce30e351d0f44cd5))
(br 144
(k 6 7 0x1ae1867b8604d750c39c718f754c2a657c739867c8618f94e437c38c429ce16537cc30739620c96656535cc1)
(br 123
(k 8 14 0x57d3b186abb920d748caf96204d986ab8ab9920d732418651dbd3856106b8ea1ae6498206bafeb59530c32c22c2162609ae07130c6b9aaaba460679aa3056b0d738267d87026cd53841826484389f354d74fd5f6042aa54dbd10a1860c91dcb130415726cc309f2fe09b3424f8b155c9f9ae6a9e21c913f2762fe558aba4628e55d19604e102a6cd8abb0edeb026481a11e49f384850f2b3630e28e55daf71451cd7b5a65419ebf8d7b021c26ba46b08c08c08ea2be4ec30cdf3e4c106b58f0d6b1eaf9233e2cc8918e08d3b9233ed6abec08f8844c6589b0bf8459c618665bced6822daf15362dc91833923ced6bc2af80e4d73c58171444c06f2ac4f8f2708cb0771471c2bf93648c3265e5131960c11dc9b57c853555d)
(k 8 15 0xb08788f94e43e4c106baae4fc29218d55e013046a9e20e313f35cd50618eb55cc109989fb0e73867abeb0b020d72ae918608cf57c0f260bc210e78a7212360478838a64d5f60457d8d4fc57c78a72c196206aaaa998a3835c2e66ba8e50d614cd8118118e30c342619162140c362d810d722c2a6c59f2b0818857d3b08b54c35e17f6bdad2446bca39531e5e16041221e5991ad1122be39c7960465038ce122c03897938c6fbea39c38c6faaacc8f2429aa0a3953604e709330215624cc09ce7c8718df0ab1265e46f90a1c637d5f0d7166739aa60aba10f2aacc85898e27656c8b061943554718c3859986739f202dc8b6fc56c8739cc14e513)))))
(k 8 13 0xb719e32c3a5530890921a923c23c2d11216b57c51d551a931222922749861260913a4c30e31ee2fccf4ecf905d4a31d21ee17274a76288aa8750b086b9613dc54c61aeac08e20c26643a4cca7642b7a10a1663321ee3ad81025cf760421d991c4d75d405794675b02b082a64ec229e2d48d4ae20972aaf28850aabcab8b3274912648429390618e2214af0c31e45cc638c30d09864588508b1a69c96144c2cce49790a3b5e24618eafbeac08bc90a2460d326d8b19b2cd613dc55c11e685551a157cc305791e24cd30618836650686235238c598a989315f23cd309311e638a20478c7332d0aaa09fb424fabe388b99550145a95cc13e1560a9f216631c5157e0d24413ede8b90e709354c23d9b34c13edf95731c853a4e1))))))
(br 94
(br 62
(br 198
(k 8 15 0x3ac50d7713944d530d49d6ab89f89d862d7503ad7343d3944c44c2268145fdd962d75384d4aa6bc971171177226ba857d434e56502bebc857c73982a98ba898e10224eb26e74b52ae86053f17555c286d489c93b2ee6a415f304f76057954c6a426e7b87157944d81576150ba89da7eaf8b88e88bbb52baaae0708eb62da92ca13944c070a1ec5a26baaf2a9bfa1d63840e14e48b1bd1d613937ae59ce60a2617919e38d3b15d35c709ee0611ce2a67598216b37689855d771995ad3b3dc685bd72555)
(br 174
(br 170
(k 7 11 0x1790e73041ce48839d8702bc59585bd684ccb9201aab5b7a45835473ba260b3216f22c60b422ea260e31ae898cc9a10608babca760d50cf4ed99177685bd02eb32684e13dc54c718d09ee1a135c718bc8489bd684e744d21)
(k 8 13 0x4dd5314613f2a630da93a426e3a45d4e70e93553f06c5753421296554ce108f84dac27b8585a93a454c51851c9bb52749d61610a356d751ee70aee1751376843dd771376f547073b0e0cc8ca608f75dc04ad09c21c96644dda16f55344c43caf8e111356c2f27b8685772e20af3542bcc96a4709d29b81d2bca6eb0a762423a45e4b09ee1a93a4352ad9615d4eb0f73840738eb30599342a9857cf73842b64dd9934202eafe56d9954dbd44c4dc715731756a44846c4eeaeabc86a5dd1af1aede854d137156160457c5e5371131a93a55b02e9ee0f763d375853b854242738e91233dcc08b08f70d49bb55c5d55362c5858138426ea989b98328c57c54cc5a6e749d60324af1829b9d21ae1c69b9ee9d82f2719534640e7304a9860a76bcabe18231d3744de5))
(k 8 13 0x2264855b15f2262462feaf9d24856113b5c40e16641c21ce38599175794e42de5e4e716b26e2fe1aa11d8b665d1485551b10ad95ed48b08e12f22fe5cc4fc896a4e90579875e5131794856505cd3f21ea981929faa6d48ad84dc6acd7ba2cc9a9362a98ad887887b526c5531b4e1071ab60e727c5fd9f074abe39d3921ed4847d5b0ad94355da93ac50c6c5530595396a46d3857717715f21e316dc82183b6655300aa64a1ea98d88da70a26ba89d83ad5b5c408793660aae2aa56d87071ad659439c51d7f5851348426e50d65051ce11ae48c9b9ee60c15348cd7485616045dc55c78a86246ad856d775c450cc08ab86edb10c2c5862d5709fa6ea1b027089b9d6d48459f90a9a26268598899921361513f1136e5cd07b8e154d231134dd615d5bd)))
(br 170
(k 8 11 0x91ba24ec35d330ccb7a28461cbb9ae9085acae97e33cf101fc998af4ecbf09717f0b2ae8ae8890508ba60b966c42ee9c860abaf282a6c3a423422feccabadea267380eca98cb5747384597e75838977039d875e45cd991741422bd7902858b5cd990b985cc8b15ebc8e217922ca1684e90b9a260c3142c58af0b99771c450b4274b1a0738d517428c16b22c711420e22158b5fce9664354e08f714621418b734ab82bc4d10ad88519534e4713a5a1574e1)
(br 50
(k 7 12 0x1373040d623cc11422242d0718e7073ac29d8eb0b5bd1530eb50c224738eb584644bcb1afe8b085fd572a626e0c2ad8c082d54dfd06d585751432ca044d39765535e58d15f2b61131d2bfac21871a689aca1ab1395fd4728600e2ecb62bca1e6f55316113956c4dc21d732721ce9989b8b108b44d0f54d8b19928e50c4cd535dd75734e1)
(k 8 13 0x9b14243c3a55d0b11d29c84fca19921464d8ba8e735c0e2ba9960750e2baaee7582be368748e243d750710e926456ca11872ea1321daa6ae854cad9ce9ca262723920c94dcb09d2aea760b29611654e412423c249bd1755d44ce7044d5d35c659d6488af95b2c21d22262b6cf962b280b324423c5bcb991638a262c27bb92069a26d08ba02bc8311ecca6e284e9574e109c8eb0eb5e422565244708226508ab96b1c5751652447081d661aae644a1870870a46b0b02de832441a6e2841d23c419074a6e3093226e48c3acf11c40a31c4749d60c94dc7ba76ec8bc96160405d272899ce08b44ceb24405dcbf8a1664e94dc605616f4e1575e5))))
(br 174
(br 170
(br 112
(br 46
(k 8 13 0x13b0a118e2a658454dbd35c2762ac638509aa15b31c56c9d99ec3b4227254c54cc70e29a10e0ad6126bfb7a509aacc8f216638c2e69c9611996f4d722c332342bca8e4dcd344c0a982adab5dcc71e462c122b79ae458c582ee888f2147444a9922cd9a6d0834c388458d324431c698f2d0af21531e408f38ca10bf95362c9d9166a82848b35c2a6c59a6cc9d21ad1f2bc8316bc8c5ade0852ac9daee3cb422d64ec33cf90c70a135ce913304cca15adbd0559af32eb5a7605921433ca162cd5664f7)
(br 62
(k 8 12 0x1ae04edad05fdb11aacc84f922de9ae1420c5aded6b4216b245bd30c8b0852f213e1361c66948535431e678bfa7234a142e69aa7c8134c336218e4280de1c94205a429aadeb3218e30c33c306d58b330d11067b5610ec9828c6f85a9c942d08f2898685b10853624ed993ca018833d77205a16c418b5bcdeb621426ab32d686b4d890a5e4166285bd1bd1f242842b6210a18b5fc3e4d29bd35a429c637a509aacc819e28a223062be60cb7b165ddad044461936378a30b5a11e4f7)
(k 8 12 0x33230c2bcd704e49115313e388444910b7b5a3426c423d996f47130c8b13734c0b362dbd3625e4186de9b109f0cf3e4d890a4e59902cd610a3b4a66d1130c1874e55b31c444d36847944c17f16b27dbd06f3e427c266bf93b0cdbcac5b7a38b3206b89b316bf84d90accb620a38445fcc58cdbf2de979362b09ee1991e4122b099931c18b34c08a488228f261b327c8648910915843165199519b32ab58284c71ae1663246bb16bfb32de8444790e22de2de24d9b18d2443891e1223562e6c99571e4a1054d5b2ee3c8bb95e638bc93909f2bc228169226b82858b051c791228895366cd3684e9)))
(br 72
(k 8 12 0xf106a9be3c5211bf0af182a39d23065ec0739aed0aee5ed9b0c1057aee5acd765430cc68739ae11a6a8a987391a998972fd3b0c10ab031dbd26446986749d634228e2848b08b174468df0c305d6342dc3fa458b3174469ce0469ae739d66081f4c11a67c8448a38c71ce7c819e6bb12142cc85e4cc9ce3e8c491a60bca1ae2ee66ce718211a748a38b09bb0a38cb34c255dc60c444c19936ec35d8b5bda118b32630661cd786795362d6b051ca99aa304e709904b174e95fd996f513)
(k 8 14 0x7498d0749ae9d873824ce73a5132842248d04c8509ce898c913b06187213b664c92244ecc4844ae2186485f12343e261889a42184993a44d0685bf1c601e5ab63d610c5b32b5813642ac21be38c6bb42bb8304d0ac2192d8af29d9ee3423324284ec429993dc26c718f2448ec83b27b8795ad99342508cc8af17732c638679ce3322241665e57f284d53e429c1d42eaf2684136071b5a149f2288719991990a71858d174850d798d5fcd0849821cd50b731a2ead6cc94260a261215c44847bb423ac35c5ec30577078aeed08c58508d761d993dd3b03c9aa30414e60d7706ecc5b8a6a8c18a73056f6845fc738d698231664c142e69c105085a2e85bd8b30ee4ad61be07213637c2d2141be3794207b942168ba0a135c1264584587244b5abf9aacca26de8305210e33dc35c077304649be2ee31eb59ae7ba761827584f8b719633c33ce70b08498b719e739f235a3a8428c69ce2e88d305136547d)))
(br 62
(br 242
(k 8 13 0x3dc3dda911f5e4b082ead4a8e1ce91ab609f982bc9616041992f62ad373a46a4b0856dcd352585bd5d415348d613dc3625d5370de8abb5e17b55d231ab1535ed373dd616043dc738ba8e954c56ccf0e91ee33cf907116e39c6b84dcf7376ab84dcf71cd5d5536f58b38409f9533250f5841af124599929b87087398227e43c78b0651808d3242e4c3134b2a6e749d60a732460827da92f65c4c584f8c11a964cd8af274806493ebca6e74ab60c09ae15335ec0a6e7bac29d8d28638f95e435cad860af20d89616f4e154d1907487cb62336a384587c9ee3053b5e55f04ec54c716f4e10f90df1d26198e0df4ecc14dd13)
(br 254
(k 8 13 0x4444f95b15e1ce38cc11472c27b8342bab520df1ee8faf2585811610d756c5849b9d213713761ce915b2c2ba8f22c27b85e451aea0baaf29b8c38c7a462f29bac27bb0221e24643d5305e4e75d53f04fcab3a47b8748f732455cc34dc4fc19ebaa461860c939c61aea9bab6c59c21961791d439c5d3045e44f8cb09f35c306a38b0aae599920862cc619c21ce32c618e1035cb71d42e98227e43c78b0651854c215950e162d373a4eb0c783045d0b0b02e4a6e7b8c396117919230c5e48b03dda9354654b0986578c14dce94ec2f6604c58187715c16846ed815cc61c8cab634210f62d95087b16c0ac236235661cc69b162c68466cafb62c0af2a98ba8758d71d2b095b03a2d8b3656d9f17518304d66dc56057951c26eb082e822ce13a5794ed13)
(br 266
(br 137
(k 7 11 0x605790234c138c63c459c28c8182182bab36bcabe0c09566a8c30ba9862f22acd566d3751c0f9664c10c131a142095a12e4025734215dd1e47b9c22c2684232ad8e68464857057f665bd0116b9942215c12c2ca8878cdb5a0fab8abf8e2ae6e08af8d69b104a21e1aad6919715d3060b62e088cb76bcb02a98b086641bc12b9a3dc43cafbb6708cc83b66a8f2d886ad8f30e30f04b5ae88664650afbeae285d2096b5815e53b)
(k 8 11 0xad8b98e105990a64b521b118264ac2352584c19460854dce91211d20e356c5788f9792c27b84a41a1d23dd111192e65e4a119456c43c578c158411f5d4c128c35237a608af324e93ac3563ad612b626e7486bd751373a4791472f2246b09ee70aee1791a1095751753825e428e55daf0d7aae91ac22fe2ad373dc05d1756a4f74642ead4ae61535d47b87ba3ebc89082e69f8c18a31eea9b36d6ac26b854d73032daf10f35cc95841ae0ca289920ca60af227e54cc194675b021872c21b115ed4842ac23520d5215615c40af6a5615ec15ed4861b5abca6e7482f654dd75e435c2aec085e4d515e30d7b4dd613dd3b))
(k 8 14 0x1ce748f70f71ce6482ea8c95f27c739ae9f8e48a70c1a2210f60d750e9306d084a26eb2aa627e19627e27cc91c2a98174c11c227ec19460ab9928f85c9651c29b9d27581ce6094618b176af9613a451ca997923e584f70b70c96a43249332e18251826ea989ba8e649d27582225d4d084aa984dd750619367ba8e70aee0bf843ca15e4d50bcaea5c833c2b6499862f245b3226e7b836aea7087090f26ebb8362cca321869bb7aa38cc9a13923a23282520d0719f2e88cc9b13922be284252ca70b1619b62cd089bb32deaa689813961ce143c35462c458f73855f0748c15e4b885c4bc9d21793a4c31346a4b887b83dce11a965db15e5654dc44d5b0c187ba46f89115853b))))
(br 50
(k 8 11 0xeb2f204ed373a5611a55e4b91370511f2bc9222262e447cc90913a43e43e49103247cbead69a52e57979437a4c89d88b3c44ecf90d308a1a625c99177276648bc828474a26c49f25cb9a17e3a42fc74874b1675831abc84dd97625531891892eebca8e898584bf0d71428989b9d29d8da054cc1465131d61823124dcbc873ac23a53b0b09823a4eb0c6af21d21a6378d77943e4c489bb320a13047cba21ae665bd7351324431abc8c6bc22268c85e4585ad78444d1979434c608eb0698c131abc860b128989f8c14edcd2e45d)
(br 242
(k 8 12 0x2ee4843852356c5dc54d1309db125c83a4b797f664e14dc3a47b8cb0bb9e2c08384a113b2cc2f675863a2618616664a76748749135fc37a7484ecb3324264d362d370a39d22444ec70a460bd9752ee7582bc9f2e29d9d21c2c5a6eadb521397d4384f923e1ee6a4d88758cfb06a393b23eaf83855b48c1e12e45d13b3e40793a4b93243ea38819b6c4f09227c9d270a6ebc85c8df175276648899c22a61863253b0c93ac2f29d8912263021d430c713dce14dc09b3dce148d61)
(k 8 12 0x2b6648f71d20a33243164484491a3364c9d2758b082cc6f986584e94ec0c2224c3023d5f30c9918b14239c31ce93e51302e8491a6898265ad0ba484f10d306bae6d08d09323e42769bb7a7492217528c7482ea6198b3a4eb0e3061aa674a261920369927e5373a53b2e4316bc88c92356cb08a9830d770c9986bca762762e454c6991ec5831ebba760b95cd8b13711e31c69922b09d23625e41ae1aebca7ec5830d791b11d2c5a6e27606b46d1c5b15e5613dc0a124457cd71c91791e423c2a88b2442ace930c15656d7934d4718709216143c66d5f1874dcc30afaf26ba760b91421a9342c3874b32618b998e3c88c862c4918b464c322c664af9373dd5344ce1)))))
(br 70
(k 6 9 0xa480eb22674b52488b99729c82866b8c14e457c50cb9aaeb889995727644d491f40aba767b84cd8344c7d15f06ba767b8e91134cc910cf1f244c0c154d133a43e8749130855dd954e555)
(br 170
(k 6 8 0xf92bc174c10ab26e1862feb98718c31f2b5a660cf17339c5d15317738cf90b98a997330c8b3853944c30e4ecc11bf1c63846c4ca83549b3053b55cf7)
(k 8 14 0x6e5a950c1c2c58ca8c3a7289ae6a986a5430654c92e6dc9113ad57089ade2269c8758c386081c2ca8ee50a1e89aea2ea062c639c2a19d29c93f57d791432e62eaafae21832869d8bb9835c462c785a9143226d8aea0baabea1a72b288981d6bb8654c9064b5e5e4e144d535d40c95dd754cc66cbf8bab2a2ead4832622ce90cb88b35243e11412bab2a75aaea489f89b875aee137604f706198210f3053944c192bc89b89fae6a197706e5955cc3841920e719260bc287b2abca26baaa62ee60c6e41cea19376a45fd775d5578540e90b133c8b07bb029fabe27203253f50da95d427e7b860860a728989b875b161c23163c2cab5e30e9ca26baaf2a98a1850ce95c4362e68708d88f13ada95d557030cc144c0c35dc32470a260d8b2a8994ea9aea0d4aeebaa662e66a4c08d49813841a9655753ad57525fd))))))
(br 106
(br 174
(br 182
(br 157
(br 91
(br 102
(k 5 8 0x5f81dcbb26c91073116448b48479120b19124d97e7b8619c22aa177136e1abe21e5259508954ce9)
(k 8 16 0x1c621c1ae3c83c9c639d130972be15f24c214b092e1552d257b5a688ca8d38e4b8a7c42bee2b02b49367b843cafb0252452452595694e90749226b41ee3e98b2cec68d68c6b5e0b2f0b020f21223e81d2459222d83dc79122438aa8e21a84b96716733ca99f1187605bd04d9e217e738f730412648826c7939c05d8fa1647926cf71131ee70ad21362260fe24c0b2499165f92209b2fce7057c7144ce308704fc795a49b3dc650e28f20cf164911d51c413e3c8bd9221a8d586797138ac0891941755bd11317e244738f702c93639c790d13856909421c4d826cf73842fce707b91357ce32145d0e69c95541c43cbe21a22ce3a4917542fc29238c7d07d5545a58b3dc63ca49d2d287390a46825c1f43d88b2bc23c579c62aa11246870ad24d9ee0aa8064e35058f6ac1eec7aa62be38ccf44c08b244f10891167397e0af8125c9332d28e213644b56089715533a4bd))
(br 70
(br 66
(k 7 12 0xb49721e6668b38b4b5a6d45a59518d55438417e489a22e243ca086d3a45c9261721711b4b499a64b1e0b90c115e5f9e639c1991649b1a92e4f748c5542aa7b9130cc96674aae5845ecc1b4ea380dae49d2071172e48244d10713a5bd6d443c392d2a8217a635554cc55448d9559d6b)
(k 8 14 0x312e69951bd35a2e2da9957c45c4584b88a26f4504f90e10f2b4baa34e58443c26d5f6a4c483a50f2be5a5b510f2d2ca8c48c4a92aaa8e062caab1ec4867b762aa38857c9b58cf70891726686643c9661e659cafac65fa461bb3e2cc8d4ba217ab88c6aaa155525955ac19958da718f58431eb0a8e2d62d2316cca460f15c4a4992dd8b896960c48c2bd4717217a71869cb5a821762e52323c55c64caba462aea385ad4131e71aaa0afa4638d9962c376ab9a70e79bb55c15e708e21bb6356348c1ac4b83d95e6483c87d2662bd6b35cf718b3066b458c5dcc5b321265dcaf48c2e49982e2da9eedd8d1b06b597e0bd0e5927069493525856b0b4b0663d4744c17e3c90f1e22f43ccb08fa9711713ead597ab58b898f112524c93a5a5))
(br 112
(k 8 12 0x1672aa43c6b42cce9068c795a5130b31beb3abe1be25c598f319e1c637c1eec699e5581b55f0d18f2b38aa96919e898af8b93a443c43c33d411b4b490a0b49c63c8b916919e898af8b93a5a524d8f1130e943c6bc748ab8cd9a3625130850eab12d1aceaf863d693321ae2d25eb12aaa8e1ae15624cb90afad225c6186185dc7b35c5a4bd2bc10a2e49333cf701165599e5999a9186358703d8b39564789348c6355f1c931aa082ac63c933dc66874a1e30e3dc7496750431a505c918d59d5f7141c96bd410f719a678b08afb923a4b9694624635995556b)
(br 77
(k 8 16 0x37c1415a4bf4fcab8608b91d21c33a45e437d531725fb5a1a35a4a9a26af831adaa82332625550c16543cc57cdf0b197e358a095f38d530604d69be035dc5165813dc16c3467b90e5d8f2b48a08748da8b1b4ed6abe5c860cc583c9333a5412aa282ca8478590ba2aa3e8c105d91e0da6f912376624ab9792aa8986b55b2ae15ea08788f757cbf5a42be6f8e685eb325faa62be5c926c785242d21f41e4cd37c891692f5550e90b48b93342e4e96b4312d196944d5f51c2e462cca85c97632a2ec8f63c316b48b957c035b1e1ed6932a6b95e0f26541812bcf32e4cd01e455c933dc1d4499e6c7862cf757c335950bcb4e15e479725fa4615e32a54c9f0511dc0eede8ba0892aa2922e52303ccaf21438c795a5bb0c39be2bc9f86f8af56c38c5a4df63d83334c9)
(k 8 14 0x2c97712e6b8558913a41d2a39236b410a4b86f897245671ad16968cb5863cc4b46a3a260caa26ab865cc58f744d5f15f05fa7ed18c590a1be3c42e4e4abec6ace1772aa34625d5f35c5e4b90af1662be5c99a2f22cc1ce0af916489e24f9ae8985790f17721e2bd5502f2d193e6babe7486bd5f07558957da310a312bbacea38bb8d1abe1471b55dd550e943c316d198d57dc90bbb5e316a087998d1b55dd556ec31aaa832e558e4926c6abeb3ad607b0bb87b1e49f12e08b15624ccf2e4f709f1661ee5c99a0971d42e4932fd2315f3021c6aa8688b962c6044b9ae15f3dc578933a408335c5c93e2ac0b91b42147d27ce90ab871b860e35e55b27ccd6ec10e2149706d24d673247f)))))
(br 164
(br 102
(k 8 14 0x4f88f12313e1f457c784493324696633211a2fea3abe32a5fce095548c9b0ab0b70cf2fe7042aed29997441a62dc856856b17f0de06a6ba8eaa864cb70c0b4e5fd471831836845fc3f8b70b760df51c31c36840873a5c37d4ab5ad5f02dc5797e11a5fc9b3dd231e41ae2cc9f06f8f36849b07181116e0fa4693e15f352d09363c99211e38c31ccb0e30d091a2dcd708716e5f93e04697f2aaa39233e423eaf95505f88b555ab1472ae58c91b2ad093648823e3c48b9921335546855f2dc2ea234ca8d29953126657f555470bf95f17f2bed78b1a3e7885fd633dd2326c89)
(br 70
(k 8 13 0x22cd71a21c23882cb323041ae4897e15f684a38af9615ad130739ae2661f40deaa91f32c5f89186795e2fe67c26d8327cd73dc1a16ed550e8ad6686292c2898f219608b0b4d71c211230c4897e2be51d136b413f60c69c23e498c964d5f68411e61824c592bc30c6b8fa2263426b92212666457c913856b3a42f660ce492218922cb3b321f21e41e4f70791a1199384713a45dc3c58944d4701363444fa366b9ee11230cbf48c1991227095608b8fa9c63ca261c2388342389227493e0f23a4af5ac250749220713a43a45938485)
(br 62
(k 8 13 0x5b8d599526cb381164f8fe2464d9ee2825cc6acbfabe748ca8cf09f09711b1164f8fe28e48c9b3dc5ac648b596e74b4a13e2465d87b8e95fc67857c38aaf9261af554afa8e32a13ebfa467b864822d5f714e926c1475545fd232be12e659ee0bb2d6a085d96b57ce92dcc305589306f8356acca8aaaae57d6b19519b5e4c097751c7f1a10c18c1a8257cf71cea39360e91cecf8ca8cfb0609b3dc73aaaa3867abe5ba261955046acbfabe0e957c48c3dd5f1658111b046d7957ce9244504af8a386babe7b87bb5a099a82e49995d4504236d597f57ce969425c3dc6f8b726c57ce9214e1)
(k 8 15 0x12e3023c8389672442cecc9c50cf064344750cf07f08aaa860d6b236e28d587726c79074aaa65467922d08b58b702bb364d82449b114c10bb09133c0d09ae3c93e24c51c679223f81c4a0a8e28e3b936067922505470cf57c59c168911943047190a5ba26033da108aaab3238a27e33cdab4248d810116af9361c581044c59604251d4344898af9950aa936bf9d24882aa249a21d22c82c8a2429c211b57c2660eeab8fe34d6b0afb4613634c66c136c1b4a2a84b70434dab03883267a8e08f8c75ac9f01e257d6b2461e22a8e202fe7bb8acf867aeab58f24f8971fc6accd8c1abe14709f5fd1b0224755fcbf48c9b35c1d24981dd5f0cd9771e43063ca8257d470f748c9b09f1a62be0e92feafa8e11f5fd2326c5530c1644284796708531a2c8af84cd415ac2ad231c415f5ad131d21a23a485125c90af9231c5813846d))))
(br 159
(br 102
(k 8 13 0x5ac8d16e0cb176c5865a8e18b2ad530ba95647cb08bd04f9c6384855ac654b18e10e10e117e4f82f8e12ad6b071b2aa3b4a0b7156b5b0e8788b8664853cc4883d8bb05f9227883d8bb3249f03a56b2e459832c913c45aca999255ae63060f2a98c69831ef6b40f2698e171458442b2a3066ec1e6e2af2306c58dec782f48d17916756cd351c15326cbf10a5b8b39612ae09b37c1664d9e6428b09c5604c95a433e2e4e08214baad64583848510e306c5a362ec9f0793a22ce67c1c2cfb1a2f8598cb1cc2f4c68658de1be3a48521cab065ac618962cab0f7b8a5d5530c928e31238a5fb561e1214bc96963c2fcc99756058326d5f)
(k 8 14 0x93174316af93634a46b1e32a34c26c0c48d1e43427492209b57cc121434c0da4d98d57cb9b0216b27c17ac49692be1412be2e631aaf9ee31657c7927d6b0870f60b61ec9f3247f1691535041c6a9abe03caea1831e4488ba2f54118357d4703e9d2649361692bea396b09716b27c5f8649d2d291a09b03893648811a3c9367397e1630f2a08d5abe11a5782583d8be1c50fac08605c50fa188f24f9d25b9ae21e2cc5cc7d0f35ac2d65c8998932d6a9b1631656cafaf21895041c560c9316e0baa3ad23165ac2e4850deaf8a08c5abe1260e31bcab68c15e2d655972428f2b3857d4716e1a567cddad60851e40e2e2b021c834c26ce70dd9ce558bf8dec79470772fe5b8ae0d5abe5b8afa8e2ea694b99411672eaafad63f81ec34cab43c625411b50479a62d66bb8aaf8c2748c59730970870b4b064d9563c2b5a821361262ac0b963c9326d8b08b0d1172498ab5ad5f3dce1))
(br 160
(br 94
(k 7 12 0x8d0d29d2388d281f4933442ea44bc224831c2e9751c4f103a49f12643820c599d2578c20351552c2d28e772455468553174910b49532442bce31ee2d6224309d26b8788f703896b694e930c214356d28322d60f74cdab16b1ee468a9aea2c82cc234e96940852bdab2a668818e13661b4a368e22486106ac46b4a0e96944916430bc20ea8d5b4ae4a26488694f75a4e1)
(br 66
(k 7 10 0x1ee34c2347912209b0d162dc903c972b38248e483e8f24d83c9727b85adc116b28e6a5e100b228b2aa38ca95306d34c4ccca95331d8f0578da23d6b724e9384384725750710920c727c498c27482c8c7068b921363c9ee16616e4d9ce0af39c13eb58c7926639d23e85a5950612c21c2b4b1a2e87b8c696b37c34ce923513)
(br 234
(k 8 12 0x4d82249b24c1fc698598e926d4709b0449361d249b1e1d2584ba874b12a3832034ac18f2a392326cc307b8f2324b906a47948c1e5c50a391e1131e5af1d2d29c203508a3c82eadeaa62ceb48322d259c91048ac65c806d624f12d2388790c68b4936388aa24513044d691c43c8910cab1e48c45048b2a1675a448b12e29c22e8c1874b120e92ce45846cd723e1727493e3458f02d9633dc5fa4606edc935d6908fb261636bda71e4244bf1771af63c5854744c2de998c78b956ce96948d)
(k 8 15 0x6348da260e163cf70c79c639cb3826c6bb1e7b8b3b523c854dc932a6a4e9067cf10e31e5a15d41268989132a328b58e49c12d23c8b5813ed7b0635e5a58f1e4f71ab2b62d6999d219572575694654b4826cba8e224427c4d8f212212b420b48e21c61361642d1e408f326d5b4262491715130af848b2a625c53845d057dc13922be63da90c31693842ea61912c4b8a0b5a66e4832491b263923a56b70464d696946d03e513634e0995147048c999ee3cb2606b9ee44d7707942ae4ad6d291a0daad2388b481eee2ad24d8f22ce03c93e3f827c438f24d9ee3e83c82d27b8f2d291a1e77046948d2d216e31e2dd1756c136d59950b3b1eb481eebb8bbad6d291a99868863da51e46accaaea12607d684790f12d2388ba3821c1694c48ee5a46d07903e9611e5a52354744c2245a44d864c591ee4687d1e4c3033e3eb8ae084ccd48f2f08c58705a532a3823685ada5235130d73dc352655c559dc9385f1))))
(br 153
(br 169
(k 7 10 0x6b0f722c234970e90b72465f93621e09343c35c2145eaaa43aea17f08763d553dce11690e1123235d5048c9b1b581074936384bd30c38c244555bb22c5542e5233dc1c2879555d437cc78bf823d8b10ec79ee1ee30c8b0c91723845baea5585f95508905bd8f555bb3564581db684855557526ccd)
(br 170
(br 94
(k 7 12 0x4d88b112304308a38b3865a8e3be59d8f2dc4db562d60e351c9b09316b31cb75fc244c491a17f2345b83a56b634638749366b83dcb49121363c4913341ee4d9861ab68462461026c46b42d58af24416728e07110a57b1e0d5ab11ad083a4856f59905799a09b1c4f75a4e1)
(k 8 14 0x6240da1f47111a79872cd0ad66258d1831831e49b17f31e684c48e58936340f28b871a8e4da261a173426dc10f31a12d24db8a18d5a418326c792ea0b49363cb8ad08fa1890f7685cd18d136e081e4f76948d3843dc3c4b70b7079235130b33841827259508999563cbab4207916e66ae23426ad891bc2de3362e266b1e2dd172460e33dc234e10e344c5c4cd51c0d597f66d8f16e8b870cab1891ab6859b51c3852373c51c51c8f0f70d59c63dccd1c2c796f7ec9b04d8870da1f47119a07d664e13cdf10a39362dc1ce38d471955ac7d0a39c639d690cda8ebc85783c85fce08f22444b1ab5a49b0684793dc1e62c9713a48d17f192224b733401e4f727c7d38c147664b48420cc9eea3b82306c69360af3dcd138485))
(k 6 9 0x35c35cd291a0b70bc9366181e47535cf70b30af32c26cd72ce66a463322ee1675dd6b2c2578708335f56557543c0f213661835caf384f70e744c22c5fc35c9f1367b8af33569)))
(br 102
(k 8 14 0x32c5c8bd1130428c23dc0b31646f1e4e116e079122898c334c8f0790e138c34cb922c48c16c1ee5cb4a1b445bb63c41844897a469560610d72aa5a4790918ab34cb923c2e411632c6b8b22e5a50718cc971554e91692e485234af06f9722cc5ac3a46fab66b8488b90910f20b3165d517ad2838ce92148d02adaf2f20e65e55f0bd554e30bd16b236af966708244749ae5b93e08f30c664c088f3dc32cf30af1222e51f1ae3362cc648d718107930667c852ae1be3ccc95e56902eac1b560d6cc86bae23c8718d724465455c8d3125c456d992243cc7b88b0da0f71c63c8c908437c37c7b16e4490a01945f32ecc96922438446c449c64897aaa8b19832362fe3122e56317f2eac1b3617558c63c62411f7d5c36057560dab57c9b)
(br 137
(br 175
(k 6 8 0xab33d7566cb585591b2c6352312e08eab5e07f1eef3afecdb9e1ee1ee659630b488d6240c11eef3b9ebfb364d8e19d52fe17926ccb1575ada3)
(k 8 13 0x605eb2ee2f849849aeeb38bb9a52345dcc18cb1775ac1a2ca9c12f2d2874838c931a6ad83f8af0e91666995611a65b368785d5ab32a1535d58f18f2b60fa4db320912ee498e16241c455c8d18373c32a3e838425235770cdb9e3362b64d8bacc86acd099b2b6e7870aeec4be21d23843084991211235c65922166122658b21e76ac4681126fc71b32cdafe19670d5326c5d4c78bfaf20ca385895dcbd066dcf5fc0e326d7f2a656d8f17f2ae36a15326c164b76ed8f5e4855545dc136d595b39c5fc2dc7390a605ad17710a1bd356e28718b7694e71e40c126dab18f56c2fec18eab362aebc9811e41ee388890e31ce4d8d36b46d1953e2312ea8376684797c4585d56943848523416e7b97710a13611b336599c26982dd773c418f1664db5631ecd863c9b56ce717569))
(br 116
(k 6 10 0x15b11a604618428c1847ad60698e323cab66ce143c6241bc8507111230c664e12f555068c429a64396316318911a5fd8326c21c4d84d842966b197230613eb59ae17f312e2866cb58dac08b5859a3658cbd30d5f)
(k 8 15 0xbc9c28781f4619e237c236bc81724db060ea936c1b365adaf3855f0c49a1386d595317a30c664428cc8fa2f4e1554172618554bb95e6b8604b915f2aa598234619af2be554b31ae378d09811a77547c4eab8ad19770498468188fa55972429c205e9e22cc5c9860f325cd70429720852e50f1a310aaf85dcc49995ad553848759c26caf832c9703a88307922c9f12e3f8578970710b20f369cbfb5a1a763c75471b0714b4a468c183523c8ea91838d8357c9b35c58c5b8af0ab2e46b823daf199302bc85fccd8ea6b9360b726c26d792ce1366b85c8bc93669ad20c4b065ec9b1833c262466cb5b32f883c8bdaf22d6cc90a09b11442855d995d4bd554306e78b58ab68c58c16e38c6f60cd185a5835fc9b57ce10e11a3234236d192e06b9556948d32c1795bc5ec9f48c5fcab98117f09f6bcd719b5e55f02f91230470aaa4d8234d72ce604b930cf7)))))))))
(br 170
(br 112
(br 157
(k 7 11 0x5e4695690f30e3215990b719a0b2468831c615e688af8af2cc3b1990b596765c32e50af2695bd0bb81e48d3dda55a4d701265adab2a6718a99867c82441d2428c2bc84288d2a6ccb7a2c214215e38aee16e2e85099ab497a13e1fc4980cf174a166410a6b5991443ba734710b38ba509a55a4f709b11a2143e4b48fa3325a4a13358d)
(br 177
(k 6 9 0x33662d1318b2dcb5aa60a118f26cf748c2be6641672be50b32244cd48d490af9362b62cc5099a0cd26c19abbab65b80e2898d5aea4d95b68537)
(br 197
(k 8 15 0x2d619776d8f05fdc51f5e118f2ae65c235a57f4b48b59cf32ed080e24d8de05d684d76242d6468389970c797f32ad28fa39e2ae7b91acc8356d0b06245610378d7235897c40668fa488a985ac6b30c7122c2d6bf82c93e7b84681564d88d3a4712bcbd09f18f0b644cab0af3443322c83b17a6349b214244d59530a98f2bc848b1231e6241a8c4b2a0bd63c2f5a5312bf8c7aa6cc8d786f55763c2aec7c026256928455ca982bd330e2867942215991e5671a50ab16c1bcc68bd23c6f4d71572cc116e798d31250a2636274a821b16ac5ec8d07bb1eb48b486886c45907b8b21d936428b48bc9691bca176c3dc2ccd32f537)
(br 187
(k 8 14 0x27d751892fe35c5d4b35ac5fc64ccab820d359d890d30cd2bd5b0e305099a57af6358a98cf8c4ad2c18ba8af1751f55b05e8d66d471af61f217a6683827bad2dd8d29b11f21eeb49060560d767c4882f4cd6c5cd1c61ee0de6695ed0b364d83e82344f936345db38209f76c4690a1362443e868485334312684591d24697a558ba989042b2a6248d31aa08bd8d5b8234c1bc5e9d22f261c284d30b4af6312ad95e668215b13421b16acbf8de2f5754dc2467b84695e0e68b2668af24549)
(k 8 15 0xb5b32ab813eb5aaea0855823d5b1567187045eab65082ac7d1d23825087cb9e428b485a48f0ec2f2d08c484fb36b4b8219b5bce7834c913e4bd26c342cd85e8ab2d6d28b4b12b0a8e12234a5e435c4d84d942d08f218331ed58c1afe1672fec6b122d62d6bf983342e0b3299851c49b363261c11e59b2ac63d7b4dc2f24285083e99b26c66d6169460c43c69ab63426fd9b73c16618f26ce31ae06f26c6380d46f3341294213e1366f8c721479026c7166417f26d9921466431d69284f716b09b39ec79169981c131d6b664baa822a62de362bab3628e10aa99561ab2f25a58f5ed376f41364288d1b10856648b0851a6308d0866c5ace2b826245d0599163eb3228e4dd6928595)))))
(br 102
(br 157
(k 7 11 0x6ac5dcc690654c0f2324af085084448325496343a4bd04297731a4f85e956af91a2c61e420d470f70f320d231493242a65a4a106f912a3817e7b9122852362430e1224191a0893255357c9b0a492211644823c890449365f9ee1ae1ae4885f912524224bd3a4b7)
(k 8 14 0x3125ad7b0b5afe59c5ccb59692f66258f2dc5ec26d5306f57c5ba6e2be18eb59955245d4bc8448a13dc1367b96e16e17a11e4493658422450b2ac482dc85136afa8e35e56c3dd13033d7522426c509eee382ac4d9ee5b8748e3860c5e95e21c9b34d9708909f122192ed889214324449d15d41ad785930d31c63cc5eb62b48508dd99769446ae2bd832c9b037c9b224224bd6c42bc658788e92dc32cd365d8900f6449c63c49b16e0c931e7184291a246af8b71e438c7486f8e33124d8b72bc2464480f64d912428bd14269a6e1ee1ee0af6543258d5ec8d1952be2b615ea387ba4628e65b124d865d7531a62417e7b8e91942fc852dc1c126c791471ee38c3c91224621ca106f88d312ca877244d3525770c496e0af9924d85796e8d8af83cc9b324b5817ec19365ba3e0da9750f24d84d8d3284f70c914279a4607926c508509e61af1a657c9b324122292449363a4b74dd63))
(br 72
(k 8 13 0x624af86254914126e61ac606090a718e709b8e72dd7b067a8251c9babe14733cbf91113718331eda98d5ec4dc888e2a92c48ba1ab2fe5b8afa8235631e15f5e4c496ebfa6e5e82c8df1ce0cf38c7382c9a62ee17a4dabed085ed3302c9c621537634524266d28b2c491a898b586348d08d2222e86ad332dd890e309b61c38c4458b2dc445770dab1ab5abe13620c26d8705e8d5a6e7196ebd862c182d8b1aaf85b8bd11ac4ace16e2222dd7b07899e4455f0f11ce5e86f8e7234bf4ec51c17f5ad3326e17972c38c930e31e54744c2ee9bac613739c5f8e94ec2ae4dc39d4744cd305f93758c2ce5ad992f29d8d365c4cc3a53b0af35a4dc6c53b5a415363c16ec7a668987485e9369daf2bdb7a0e923448c748749412921a5525632dcd708897b11a11a749360e72fc3124588d3a4b74ed95)
(k 8 14 0x28460879177484e311339c63c60cbba8e0bfad660d4958c23467a767b8163284608b08660ee0de4f8591e51338c0af28460a267380b255a8e58c38c50a767bb7a0c1142718449ce1c6285c9163276276285c93dc44d2165439cb18136cc8bb8bd5e4f74ec1c94ecf765597031e6f4ca88d2bc5a43c57917918f635d10a1112ca9367ba76276276c78c691a2d663c9d89b9c639cb70bc96963c2d2c796b4cc2dc6c5690b75e53b6f418f4cc2dd375a42dd49655135ec1429b826ea09eea485257735c5acc5842858ce32851b0b58d0aeeaba9217966c2dc32dcf60d470bfb365ecc5a6e898d899907396ebc817a6658b63409b16ed8bba38a38af27b8c586b5b1635674ed5f))))
(br 62
(br 112
(br 254
(br 178
(k 6 8 0x56cd497912227e5259916b27e31e55d376045246a62d0d4bc26046d13728226ec0b7aba85acb39a5352ad859d814fc62c39a5e4d4926c782ac4d8515d4b74dc79)
(br 66
(k 7 12 0x66462cca98d584a4828ed8a1e4dd7901e5612f2878d89a11b15e53765c664d08316e2b3213b59c5d5376c5791c55255f15f0ccb8ad0851c3cb62bc99570459ca483a5376841e40726687973d7909daf2e283a491362cac12163316d085dcc5b42188488610f20a826e4d84f942668718c73a43919b17759c9f858c15630b16bc8c5b529b9495d448c9f937655e1091ab65849f848d614ec1af51c9d89632a3b8b94dc2dc334cf2460ee65537525a5)
(k 8 12 0xbc860d47292cf85d5996542ce0cd7d5796653b035d994ec16757dab32a2be88a7e03c9c1834caace5d54162c4fca493717503109b9c626c593345249b9d236860d6132e7c9a119b2761233cd8304eca49372dcc3b9e31d5f7d5811a91a95ec5d428258d832f6e08bab52ad89fae618b09fb16e689fb82ad85049dba62764fd8b585f10a08a08ee22d5b1c13529b87b8e917326e3c9f250822cf71222e6ca84dc7b1411a72d6d086689f9d25d5e11242be74922665630cc9ee3d26685b96b3a53b525a5)))
(br 230
(k 8 13 0x1e8493923322447905c862124e48278f27b86845fd5f1372d6cbb5e62ccd137346584a486ad372b63cc2dd610ad95f4dcb0a7e09b16457ce9525810cd2c22be9bb1613716ec08879375e4cb8c68604f74dc5e4c0a92afa76e289b8af9a32c2cf8ad8a10585a1234bd58c1375fcb497abb839cb5ac21ce136afa6e332684684bd142b1a7e2b617a9b8bb8b497ab0a762d661c488e88248da392635a158c5e448d834ed496943342dc3355b4ec2b69d818ea9926c781264daa60e958c69c794ecb74dc1d23e49152565)
(br 266
(k 8 12 0x4ed7759c7d49db022ee7c9a11730cdafe9b89f93b59d5f0605376bc4dcb99d211b302a393b282b3b2e0e95cc46d6735258426e504e965d950b3a8251c9b89b8558df59d3b13713b59d630a0858d415cd990b0a824ed8d14715f4ed7944c5cc46d673520e92456113714159c5a56109b94758da965c43c51d411a14ddc165485179161382ca87b866cb59eea38b38b3b820e73cc6baf25853f6040cf48ca0ace0adb0e878c3a6ebc8226bca1e5045e53765c31a6a5670d89993a230e635817d4346899815a57957d3b7142f29d87254126e7b84dc3826acb74fd630bcac29d9d230e20ca3855a6e2fe5cdb505049f35c4ece95843b62ee5ba7651d7944da5)
(br 210
(k 6 9 0x5e8878d0abea39730871691c4488388910f24296504984d8de3c8b49ee16951ccd285371751221f534218be20793dc6683caf20727490ab08488668b59d29d8724493321a13a49158d49)
(k 8 14 0x1991ad604a0855887a220b911e284f748c0f2cc91a14759c5dd4918b276c099afa8a39230a3afe5ad149b1784635413e448c9b89bb2e362af857c9face123284d68e95249bbc2d08e48b0b5a2be4dccd5a452463d471754dc26e50b2a0f351c59d3f039122a48a49830f351df50d596b4fd696041360b49162ad5f59d3f059d6931a50a82c58505673021e626e57d79302fa8b09232824dcf91612925e44fc48d870610f31e5e16046d09b31a22c9b87858d59c5e44d9615ed694edc510f0bc926335672c2179334748794dc31a2489f93735216724c5ca822cec681c8cd1d2bc8c236833d412ce5842454914114159d990610e90e59502ad371e15ec386faabe30af27c859d4715f4fc0cf58d5f5243dc2ace94dda10d68f21161e51313f11666ad24282dd3b16b15f16e5ad3b05ba769face2762822a6166c5926c781363ca263346a463d812827496e9b83889152565)))))
(br 175
(k 8 13 0xbca3e4fc5ac12e27c3f89b3dc66cb59d2e2a9226e2ca11f246c38f707970cd487b87bb52b299aa4aee1d25d416ea99470bb2e451c5955330d370d48e96943dcd4aca1b5504c0847d656a4908e930c34a136b2b521d24599aa4ac638a1ee55db517259c1e23dce59632360f710e558cb1d11c44db36bca8e17518b55d81071aea0bb27cf70dec78cd98b24c504b70ab51d370694daaae7b8d2861c8b6d5632ee16b2c64599a0ca33c33dc56054944c7441662ec930e20bb20ca9936ab8a3846dc31164987115326c6043dccd2ddb10b29925c4714d48718e96d5810c11693027bb161d20fe26cf70b733e3a426cf769c1367baaebca6e2f260435ccc8c3af21776bc6bb5238ac09ee1c51dce90e8b0216eb28e8b4a66a921cf1b168dd10d8b1ac0842b521062dc3898f7f4b2815439cb706b9ee3882d6346648d8f7123222d3aee0499ee4fddd0e71c65b871215b559d3b)
(br 189
(k 8 11 0x7484dcb19d26684dd4944c39c2ce5856926e718878c39630e30fe57a6e74a7628e11148d4917515e38c51cdf4dc246a48a99474dc1be9b986b18a485e55315363c112a996e9ba260c799f5e451cf72269b8649230f75a444c7b92318f5a5c505b8ee5a5a558448c67cd7a6e35e3a5870cab4afea929d9360b4a8e5249b82bd4958c525130b713754d3b6d415b58d470579fd33489a921a92f43a5612929db4a1132ae19248d3b4dc19ae89950cd6a5490e89a9525fd5948d)
(k 8 13 0x13e27687856c9db2aa0815e27d3b4dc654d4a15165234c6a826189b949113504c73a40a9b2a898ca96119559d3b504f709f0bb9d2a08ca93744c31ab085e4af0af44d374ece30b4a8e1372d2a39410ada8e525811610c688d584a4bfa15662db565513022caf28261c61daf21e7482cac0af289a76738ad866a8e13f3a426e748a39ee618748a393726ccd58c0f258d370e71d25855b13752438c7b8558b087956ce751d1303c9ce0a1524b09ee352292584771376ac30ea4961654e94eda5))))
(br 50
(br 254
(k 8 14 0x1952840723c8438d31dd3124d9428980c79362dd53625371895042a69f9411411532c24db1257cd719518f54c8897b0b3916444c0abe15f2ce46cbf15344c7181fc8b13744ce71952a67496e9d92210a1e427ec089b967624911470a3926b19a61793dc6256109194158462c50a6eb186357944c9b2e40a3932899a60e915f5e5130584893a53b26c27c042a8eb193269847d61047d5f51c91af24d97236832c8b0b19163783790e11651c8f9730e34dc19e38ca15249f1472ee1169d95614744c1e4af0478af08f1dc17c899163d83cc8b21ca134c54c61d5b1920e31e2bd878b121bc1532845caf2a38c94dc3dc524798a99e2bd82845c9e618b4dc285493c58948c51c8f8bc8c59796043b83257954d3707b8df4454957c9b0096a48c5847ab6096a49164483129b8a48ee54c9b244f10bf1367b82cea394957c27d3710f14957c9b922224e92dccd)
(br 230
(br 175
(k 7 11 0x51cbf91144c51c8f8649234dc51c8f827623af23a537174b9050a260e94ec136292c691627d132440b23a5372e430c1d29d8bca264d89d8d706bc9b24d1315447c32491a6e5c8da28e09b44c24cc34dcbd6044445b84da8e47c38c5b8718d316e5582467bb161920c5b02b48f22457926d3707496e1c632cab1471922c6bf83c8914449b12317f224a1524cd)
(k 8 14 0x5a4b28445657445a4b08e098b4dc0d7265211d21751d24485a368508888e9169242584d70e944c911758102c87492211356ca1174b911105086f56cf10719221bc5e5474dc122292509e604891e9b9493c5233342cabc8cf9651657458909b1420b444c4ec8997f2445d0f11d228416844ca108b1694ec5a4b09ae488bac4b020ee2d23c89b8919375fcb491216309b22cf11d24884dcc19af08f22c8908b05f8d722c9f2447c89b887937244449d22e65a4f765c08f0ee11e2b66b93e489e221e4dc449d2c499a5b8584ad93751c4dc285c1312a483a581028e48d814dc9b15b27e246a4942668c589b8c7ae69f87491f2222b650a8e5cac60cdaf218332ebcad24dd4744cd3))
(k 8 13 0x50a6e246a4819a91a9251d6313722289814719266af21eec5a6e12333436a9218f5e474ac29d87c98d0c6a260da244d76045e4504c0ace47c2ac4f8da5c81ae3c90628e47cb9058c6f2fc6586b8df1c64f94228e5dc2e53b2accd06b8da276488e22222e44dc05a36a92c0820d4723e1421235a4a9b162a651c64af29b888a9266936af81614ec9b0af89b44ca10b45a4169774a144c604af8a382d25fd5f51ca0bba898b09bd2f657d3b2445d05248913f1161492fc6b93e489e204d91611f2fc9f1e4449ee0ee2be458a39371f25249f1a5244449d26696e13628459c9ba8e246224488a152413726c2f259ca113726ccd16112359cb951c2d650866d472d65ca7e1f53a428e48c9b03b8f65099aa4ac616b1811b549066af21d22d2b3b2e2d62f2b198157d4744cd3)))
(br 218
(br 26
(br 112
(k 8 12 0xb4b5a4b844cb309b9ad2d2c09263c8638d12442d2d099513b13b5a5ad0771672265988d98ee28236d0bc25a416b16c8d8def688a508bb81c8de016b921842845d44c9109b8b0a760de5853f6b4712f42c251c1853f2cc3a4478b327c09f23ce3244122276c08525a11a1715e12d22e81bc9f13b33c4ec2cc7b1fc79284cd0f702ad6151c9192e1d24f82d8b902fac2718302b0ad626e3027556151c9f1671d22ce5848f1610b2a76898b2ace599263c8da1220b3bc2d0888ad23c8b38e91c40f20f223b4209228e44424624a92cc81e4ab14946da17d4a08d08bd0d0ac288ad21280f23a5a14dc2c6cca920d744c1e4e9585a51371671d2b59115948d)
(k 8 15 0x1472924dc30c59d470cd525630488a9b1e9b8ca9a952513091b1632aa48b1ac20b948cb4ace9d8378930e61471b4d71471ae4ec9104398d2ee8985e82eb1a1323689135d8114724613e13e488ba5c82265dc524bba76418118ee4f88909f9564884fc610612ee0f716c9f10e27e1a1605491bc79284cd0918da0de6184ed6729230d8105d2447117305e91109451ca48a4a7626e525777e4cd1a12821c42feb38e91541bc3422a9e21289b92359431647c74bae67c59513695a92355f05d18614223417a5090e0832f44849f35c224c315411b3024f9ae0aa0f62f86117b14928ec08ba2f669420da92351308984597e2e811b5e55f26e899c617e738469d29d922022cf10c2479220833a4791566696e123172b396126e142a485f8a10a38798cb64cb5942668b5859ca151ca0972b185ad5718d16b55d490b74dc2f2c18b3981091086bcb462ce695610b399e3365ad0f5dd4744cd3))
(br 102
(k 7 9 0x23e4d86988f936488188b88b3ad213e488ba4681b46b83586f0aa28e36836ac2599364485ace30449ee308551490f706f63ca3a6e27647c51c91a6e28e4454957c9b05ac4dd4758c870390c21747b34c302654525a10c726e1ac67ad22e81ec37ad217448cb396912485384a1)
(k 8 13 0xbd96e34ca10b393f292af8af89b4ec3da8989d8caa262dc4905a50b023065ac908e309b39c29228e4fca16055f046d7b2be5fa760832dc3c42fec0abe13e31cb71a650a264884988513f2444ec51c8fabe4d85e5471790cb59c2cd3f0a1122a0ac6699721a11c45082acafa7eb381ac5c90a0459ae4b8b08458d64d8e21f22762e416ace1a631d37284f70358b921418e2ac6b244149735a110f13b12267857d47282379f216e24c378df19eb4942899c21ee0d71dd492ca09948434c44c9b0898d757d75225810a393f276b391f1472c247c9b14713f14747d6334cb9097059c931ac490b390a5c85a4c593635c5ac2154721c713846d0bf1671ae1061ad133444fc2be5a5674ece4827618b923682ca89ad20a61dc3111f2ce488ba5c8688b90d70d1172b39ee1222e5133848d)))
(k 0 0 0x0))))))
(br 182
(br 180
(br 157
(k 8 12 0x5dc718bb9b935c7909b3045dc625332460ab17f2fc9998726c932240f2708bf09126c39c31e7b9be1ce31e7bb1a3c407963cdf1ce3ccb30428ba3366551b1861e139ac6889624bf165990919662fc1c67084231e48d8d3e46543ccc6bc2122c88ca9891e6f885b89723608d1c24992307d2dde102f9aef8b720894bc2345797e429a20cc95e80438c55c25cc4b1e7b93604bb1ef4989635330deb1e31e31e97bba6b4645c50389c22c62bc63cc69773dc91091306015e462426cd9870897312c7926236624b761cbd)
(br 161
(k 7 11 0xab3443e8578e72f42eedc8bd17738c19b5ed4726cf70b996e51c51d9b06896ec5a5e17a19217766d473dcd701ee5b99316464c7d6643dcf908b3263e4b3063b5a6ba261911e46486f83dc790b72249b664066cdf1bc7926cf90448f351c5986d2145dc35cb7026c8b24417938c91385472f4cd)
(k 8 12 0x63c428225891fc54c3358f26c18e8986247f0d73cc6249189326c4d079936324c7b7219a42b5a1220792cce118907d30c5966456cf885bb721260c710a248fa1ee469c26885f8e31ee05b89b3dc9133454c9189b0933c4c312f0ba92f1c44bc9122c334af0d718d3444d9ee7097a2f23cc2367847d0e312f11266c524d8334658b203c8379126f8449ee2c936cc826c30c6f37c2cc4d9c2304f909b03eb3226d3332a0f726c1363cb821ee689ae09b66426c6f8234f33460d384310e704487d382369c638432c798df0da6690a04db3617cf70cd96604db36ba9ae0e366d2f0d72ee16e2f6bc89126cf7384384b392f0bd93617b26d793dcc3063cf722463c63c9b09b2aebc81f42e936458d3244cd2f547)))
(br 186
(br 102
(k 6 11 0x22437c7947d17f225f10891e538655da1215990cc8f2224f90611125e8685990c49a1332cd9f20c22a64497aa18224bd4cc3a26e438c651e43a26e4793e4324665470bbba22ee918d68d6b32a3afe1476255322549)
(br 112
(k 7 10 0x429a2525e104d8b213628826c591e434437308a921336d44ccf8bca6e5a11c5990d12920cfa66c796b1b90c306f51c9b09314717f2a69986268b42cc8fa2fe051c9b1d22c8a9826cf71647d18f2ce50ca38b982cecdbcaa3afe133795531c5a1664bd)
(k 8 13 0x292664790999a52f2a487c9497246d04cc9b224bd0a487f0e24f89303c471182a48f921c28ebf837d1b54c9b1791f22a633d491b427c60889093184a98cf17f19e578a19472660d6a665e4cca8ebf95326cbd06417f2a6d0854da12242fe9981c624936bc9825e87b8df04cce31ce448598999366097acc87b8df0ee54c37cb30891e265a923e86f83c827cb59e208b26cc11c5491a22f23445fc1765ac717241d24f8919363ca923683a49f0710658de448fe2661791d2a3afe1d2a99365e81231e444a923682467ba665e85a1820f30dcaa64392e68850c26c6f21c7183f8bf9367b97a09722460826cc11121534cdad372e28b5837d330eed597f09f33da55247d35c24c0df5247926c5e81eea98d0a8ecc828ebf8f126cbd1b91822dc1dc51c97afe1e237d5326d491f4c3)))
(br 120
(br 222
(k 7 11 0x16716eb594316b2f2a381228da8e0faa1ade16b112898cd04897a5c45acc9896d58b384499aa981364897a19a42afe2e206d44c112b899a42830c71061326136136898c35fca99225e9ee17a2244644d8fa60a661c126c2f2d68c796b6653b16b1a131e4d8b750d63)
(k 8 13 0x51cf70b89129d8e097944c748498499361685e4e097f2763882c65fd13684912f43425edc11d1193714caa922663822fe5eaf226658d496b40b2a4899979292d69ee3e8ab89b0a19335c4a491204ccf72c6d097a524913342ce5ad492760d09362ca2621406aa4854d4944c09b164514ec9109b09b50c32d472762141e50d42fc4d9475fca98c3684912f40b22883f8d09364884ec3254926c893343163887f13b28615735c7f1367b813e389660ab1fccb08b18f4ec9b44c31e3249b3347d6642ca898cd2824cc25cb28b2a766882443ea263343a23a2b590a99846c7b5cb07d19aca90a5953b6640c354d631893ca3a4305c11832d6bf8c301367bb424899a998c784db8254c66a8631e1b41f4c14ecbd066b823821d244c930cd2ddb35258d))
(br 198
(k 8 12 0x32e488244bd08d1c226c2fd1b0890e12448b665570c7922112244bd0c90891924d8c7922ccac60e32ca6486f831e429be3427b9360c78ba324853a5990309c20e345c5b91205d0de719225ea860c79120d597f63ca9854d6b09b63d79153624f7244bd4cc0ae4d8b1b323242dc3dd231570c49e618b32449089b30d2c22918148350fa0b70fa2b8921be1243e8720df4cc21c8b2360de2dc45ac62eb4248a9214944c4cc35d231a238826c738e25e8ca86b861a5e17a65513664226d98f6ad66840f746da1525c907b89b35c1664986f936898ba3e87c80907d07d7944ecf913b3448d0d109b5243e4a4a262923447ca762e839d131793127253b0c793639c2dce34ccbd244c1)
(k 8 12 0xbfaa616b2f53b2860f70b337c572b6a3854da1286116a390f5bc1a150c3cc6f4594ec2dc9d9a123caf18f34211712cca91211215f2dd653e4234bd05fb0e2febda761221d25f8624d767c3cc895249b58c0852f435c47c42ae61c2244bd51c62c47cad88b51c22d8f192a18dc9470c90f21bc1e4489ae11b7bcf3ae6d0a924f864889091afe5e8798e088d06b1bd8f19f06b5c4c950c63c1b31bcdf0df5fcca9121ae2fe654895c45fcbd51c2fe625c117932a6b8bf9bf30e17b51d952254926d57)))))
(br 102
(br 198
(br 157
(k 7 13 0xb2468679c2070922ab8c4ad2458c3ac606b234448bf0a188c8e17446b1331f2c482fec499161d7b1332aeb397a1691128c88d18f2ae7085f9f23121631c650a32122468718c3384bd6656b046827c8d2d20f6448a126cf707b14279830ca10a12cce148c2664591b0592240fa2d22b9360ca449ee1ee7096e2d233ec78998f3524c9)
(k 8 12 0x22d531667c82448b15e3dc5ace32f40bd90ae08da1c231e5acf73e460c62497b1e31e59cbc96e0a1166708b75acbd44c33e30ec49570b7aa657d1b44c1bc26cb712f2d62dc8b16b312ba8b9b1eb1827cc904f992e08da2c64cc1c64888945c5dc684c3ac6c786b8e92dc312898508b31535dd6906b09118f124bab12b1ad65ea860f92445087b8e311a378369921d25b8698b70af0bd18b65c6adb534d695dc5948b826cf96545b8c958d37059ade6543069996e2665d4c90c90c9195224508dd923244d35dc22e1e6cc8bf9956c48919528408d8b26188b26c910448459228b88c891089342cc848b62caa4605d9164885d4459e23dc8915e5b8c958d49))
(br 222
(br 157
(k 7 10 0xb7232b8834abd9195c5330c89792f56309f1be16e1b127d872cee185b97e1361422ca1063257126c8901844893e4289b2f5570b71861861085b9e216e448488893e42464d97ab1b3228e35c4483e919046af6464c306fbca26c79a8ecc8618e117e7c851cd70b7147284895c43dc1eeb1af650c3dc8908c89b58ca106184f9c64881fd77284e12f569)
(br 177
(k 6 9 0x1696546b490b6212126cc90448e126cb70adaee19564432abd9876641c64d85eccf1e6358dec78284285b51ad6b04ddb307e46c9b2dd43)
(k 8 14 0xb496626cf900c32456926c5a4b33e5db17503e89b2440baf4942b497a0c916ec185bcba97967c5a46b63c2dc5a4e15ac5a46985a5175ec26c708de13634cc918f09b60ca996e9b845c6784d87e2a633c6b0ba95319e358dec78c78c7b3e46cb70da81bcc74cc6b5ad43031e60c6f2d6ccaae23211b22cc7b32b78c19db0f7224484a11991f242838c509e969438d192420de7cbca1912fe45ac2b4850844b422d2285ad0e13e57551d1306c45eb225c57b0cb2325ecf11af18f65c5c57b34a1532f4e15d471ca988c9db32c65c6f8b8b2ad582f5ad32acd96b15305eb5a5c5b12d6bdad21715d42840c2d895e16e34d874842e211a38c708f20a15ecaf1f432abd8bdae2daad29b86857505099eab834c911ad2f234ab89429085b817adaad63585bb3e2d632abd99b51d6950d77)))
(br 230
(br 177
(k 8 13 0x3321b12cce11922c8cc9d20c22865245b8f24795e0da1229085b97a2422f437c468908dec78269213244842588d8f65ba860c7ad25e832a9187b96e448488892f5994ec11a648789232443683248d15315b1e6c18f20b735c56c2b8cb3361f46f244245216846c43762dc9186f8c756c79b060798de2dda1246bfb322fe54d752254926c47c0decca461861fc54cd319948c89044a461c218926c8caae378718379362e6708bad08384698242ec9a16658f17431255d990bd5a41ad6b157242c78dea18b48a48bd5ac5a5234eca1)
(k 8 14 0xbd0a143d7518f18f1b9245db0664791f4b30910c316650ca12f56913315726e1922dd4331c234b489096e3245a416f664912f42dc8951c9b0b49f22d2d6834c914856104897a0eea49b101a6d29223b250af290850c69a423e56904497a0f2224f90a1112a4aead98112cca920c21793a46994290b2a2421751c22dd8f03e8892cc46dcf50c9b8de12150d6162d1307baae0d362433cc4a861420e127d3743c312a194955d7509b09b3e4b8832d712843c4709792d65e85e86996638c5d8e08684bd54d6b1530c95c58b50c76cb28bd0c938c2f4bb0f917ad585e98f1895c58b4dd695dc16e7b85bb0e0f75c408c8f6509123cc1f4468f10af883192b89124db32ab8448a1989232cc85f9f20b759450ae21422dc61d430bf36a1c299b12142244b09162bcbd5a53b))
(k 8 16 0x50c5eaea14311a909691372865ecb49332dc5bcb4a8e071ac245851d1b12f28e30c5bcb4aa645936d984589993ec585a49b2242ea99949069a42c788c8851691753a47b936a39420df2365249b11264a262de03a83b8fa5793628e34c910a3a8646c6994290861d371db1a604d8da3cb621711e450a868daea0d33626f87baf21a65c5951b50fa38c5d851d8318f54c54c598e32ac624bb6ac1a6368f91872f4f481b479079142578fa2ea6bdb55ed371650c92cc718649762eacd8c39655ed435a5770911e216e998448f911914335c448da0d892f26c7d09b22c12f4ccc39ee448708f71795dca12f5694ec11e324af01f46f50c0deb4b0e13b48c6d06f2eaa481762762b916342ad96e1694dc9da4630e6549db1e488a48c397b63c2ea7b91732a918a1835e459e23dd4917a5b91207d50c2b65d489524c926c312a4866521276c78cc97526e6552328563))))
(br 94
(br 112
(k 8 13 0x4fb1e999b10b59c635c498c244451d7f0a9942266735d913317f286c6b42d9863cab893185bd0a998d1845fca98a9bf62fe54ce7b9a2a65ad8d66411e5586b8cc94245a1e018a666b41bc5d284f91530e33c2bc957362deb1626e1c6344ab2aebb850830b7a12618935a3e4d0b32d5a864dd6303895e2d6bf85786f136c78a9a861369b835c5aca1136de8b597950d7713758c1672dc0f66b81d4972dd8f23c055aeed6bbe4f84886b8e2644af4ec18f5d5330f74dc2ea1565adbd51c9baee0af4dd6321c3322e86656b31e54d750d11660ab3444d92233238b7a1bb166a1b1a0ab136578f75dc3360d6b5a86b182ddad0e31ce3589716b30d3b4bd69)
(k 8 13 0x4845aca39eea183dd43186b1860850a421e28c8c796b07196e16ebca6ebd826c33ca13dc0de3594739c2cc509e2a1a2618f2f64bce31ce11a1c4f716b266136b19e21e22869784d8cc8c3b5aa1830eb18d6b624daf67bad29d81aec6826cf74dd6317f24217f3c51918f18d5ad7b18d504182b186085baf2bd87b8bc982afa6e89855c8d92f38c73846846abe2c646cb73dc392b59e29dba216951c1692a6dea42a1838c7ba861360bf0bf26cf74dcc358c26c739370b709f12cbf84d91a998a1947038a86695792662fe61c332bda66e8839c713a2e685ad331a61876442dd791994cd7b0a38bc94226cf709b39d436f52118d0fe50c32c28e1ecf72365096e26650c4cd7f11b54c9b3c51304d8d8aca39c71022cb74cc2360ea4b96eb19e2097266d68c89ad1ad24cb181f46b12e97a862c235ad880f76c49b58cbf5ed6907d08d1ce38825c5ed1b2dc16e2c8c68b191b2dca116326dd93c5d14ec91))
(k 8 12 0xd70e23e41671ac3dc714ecd10a1a761332762c9f21434ecd15a42cc689c20a496e508a49362821495dd4335c1d9664a1b1619950ca4ac6286b49c228626c6945b87104d9f23448d30435a665435a53b0a19ae1692aea186896b2aeafa763840f32d22d678a3257d3b59c1495dcd70c5893156249493857521c2be6647c9331435a53b13b1d92c6525753852f04d0cb1261366485d21413b1668da86b487644cda13857504ed19286745ad1b44643dc22d3b38424c5b84d9ee609f215f15f684c10e187391660b2a3854944c7d)))))
(br 186
(br 94
(br 155
(k 6 10 0x63cc99ab2fe0c1af6e88648a96b451d61322de826c21ea99a630ce1064aa675b1630e0e145c2f6c7b0eb483c4550f169469470ac21c228ee7b12aeaee1992f2574384538a96b4c915d48d63)
(br 161
(k 8 13 0xab2a48d8a319e18f584d88a9b121126858d0a3236d6b6619e54dbd0cf2a62d654c5ac5a52f2a6718d338454c0ea70a5e75b1609f0cf31d870678c38c754da145c0a945ccf55c30ea99711532e2e68a9b1a042992c39176b5695dc31a62463dad45cb4831ac49ad38ccf1ad3e433c2d6da99b6252f58c80466c66ccf2a6c88bd87959125ea9ad216345cbc8665475a5ad054b1e0e145cb59b5664bb8c7b5a0853243ac63cbb9c62d2708752a49f1f21775a55368426c6348f1121130287cbca2ae634204c71cd1cd1f9685e509b18ee2b8ecd8d08408897c5b51ab0c76b5336256d)
(br 153
(k 7 11 0x2a63e88b13612f5a4b30c79674bcb581923f95627d5338c61825e54c9b2dc5a4e13ac624e486b45d0718e1634612a42a41363084d9527097b5fc2a430c5b9d207d27c619c251a260c92d21693249b047b1e16c4bc2d2fe93e6495271822430cc89891849b062461224b73a454cb4826d692dc26c5fcb4b5a0da5bd532a4eb03e88168430807d54ca707d26da12a41ab63c408d298f2a5b907d102d08428af0af63d91085345693856d)
(k 8 13 0xc7936584d6869838c9f18670830ce12acafaba1123e446dad6cc2babf9530c7957385b30f1152d2b7a1c20873a49b1a219e322a987cb727356b05bb76186cb8bdb4a58465c33da56843ac5ec3c5a52dc69ae20ab63c225e515b196d2b12aeaee0429fd5a4e119f0788f969459b96136cb86657f19eab8718698c33856945c3a45990f2a61c667ad60e31861c269aa633c5ed570438eb6dc67c6ec758cb6dd830f2b4abd8698ea8dbbcacdab6b4af20a9936448cd8f135abc8204f10eb08111267b4a18f54ce484f9536648568420478479599225895756d))))
(br 214
(br 22
(k 8 13 0x2f24dcb70c325e57cc913363c1525a4e8b4a625470f91922842d27090228e6c451d1b2a5bd08b8cf19230d47067a36a186487cad216e30c4595299b660c7b12ae8618679a61d646ca937c33c5b8c90a15a5430384a16d4cda6e362464c48ad92343d49056c6596e34d5d0548cb9a6cd8cb37c34ce7870b369b8518cf0a15a5436942841bc449f2204402d89b93e2362e884089f1691a62ddc70c926df90e434c6f937071d9b5a54369406a205b12d27090abb85b8e139213e60c30d7f14654ca90e11976d4cd870a1e1525c43cd894cd370a317746d4362c6c454c54db32dc366a99923629188b9cf1696d41691bce148c29c549929b818b4bdb145c57d7950d63)
(br 46
(k 8 13 0x19756cb18b6aa65c448dd90793e42a6548649893ac1525a58f44c63c9186f0f89924d8785693cd6d4cc2a64388bac61e60f2438bcac608f2a4518a1205b3081097936548b697702a5695ddd727cc90c4a66c7a8606f384385230549e6384b7027cdf2a458c2a5bd38c2a4a7325370a91d609b0e5bf0d748c3cc6483ac6b9363c86f8f32048705a4c919e6f86997b2da6255d5dc2a4df8a144d470810e128446ca39332a42f254838c79079b4254a662860f306a134a94ccc4be2152804c49008ddbc2b4baab68648a32a6333088999e61532a4a1ac2c5b8a0811690de3caee44c3ac5085249b324390d10689e6408598a394926cc95b426c5389b9491f413321cc589228cd10a4aba204a138485)
(k 8 14 0xb49a646427c37c8906f9861e8312a42862a699af622ce10448b751c48c2dd475243cc7080eb4cd832a44d12310216e44a923e858cf31c20ee23c448798e11f60d169112136648316998bc9695b4eb1c65489a0bfa8eb68c4ac6a4b4a089344224a90b726e51d5d0f90b49e63e41d65b9125489a2665b428c9b844a8ef889995d2f22bab8c1a188918f90b7225491944905b9d61522dc40a26152312ea8c7b72b687998f10209a28ca996ea18708758e12dc385234dc3cc37c37c9b30c266549f1153624402dcad2b6861a26a384214626c26c35d7f14954c79051cc326c5b912748798574a49366487596e1f20e325e599921c8224f30a493664ada38485)))
(br 226
(k 8 14 0x16963c7c840826c50a864dc5d66425ec78f96cc3126ec1d5a51ab19ec7a8e0c795f3849f1869baba10251c34228ed89c2ae8618891c2186384a19521863855d0bf8f22fe5a4a1861a8e709f23a85b8551c219b25e755432a4ae82c9f22eb7a029c4d8ea7c8519a2708b48d10dc9c27c9532e2e683a4b71d631270aba332584758e10c7b361c27c92f2a6dea8616e09b32454cb73ac734ae9c29bb163aa6e4748688a98a98f25e55d21430c2a5890f923e6e56903c9795746890a3a5470429a2754684ea9f2a18b48df0f12d2bc8590798317c419b2a6c8a2e0f31c6c8af2ea95212f3cc2d2979c268827c0f242aa6d0989574322ea82a4e109f2ae1c2439bedc9f21e62dc708146d0b1e32214659da17c418f3859b31216963cc48649af54d91754a90b70b4b121695cc519674bce13441ab54dbd04f871aa63cb426255d4cc66c3bec7b426244bcd110a13318f0e151d9b64431d89755431756d)
(k 8 14 0x19245d711a532e14713728e648c318f45d775c5b5032b6e8043ad71089156385490a91343e4a98bbae2108309d21c217752428cb4b1ecf8bb8a31775a59717717728c2a569695fd02c84d8ca708bac48bf86887c8d138489b1e1c22a46257751c624748c4b26a4b72372292292dc9717e45ec525d11175c4a914916316364cc5b7231e379c22fe5a4b88a48a1ae274b4a1f25c4684b88721a27090ade80e12158f5ec60c34c5b9375c5a50a39e218b54daf0449e2d283ccd1725890d2b9e32ebb9336855d))))
(br 176
(br 198
(k 7 13 0x2486884d96b2a65e88b24454c2f4cab0e3dca90b591675b162ce192c1822cbd5ad1308b0b71928987987584d9e65b8bd8cb9e664ac69b8c78a9b42624ca8594e13442a63ccd1099baa54b5a1c22a6c584bc67b1eb197aa18998c19a1312ae81c21c2ae9222ba46baa07b9227090ad687cb2a1362a463cb583dd8f324e31d61571d958cb48921693dc2dc61ac65487b859ac6489c25e86c5575953b)
(br 174
(k 8 13 0x3565e4b595312215e59c2f4f75a45acd59953ac2dc1566ad7f17eb5a260e31be1536b43848f97a10aca9a611927cf703ddab54d8f1ab2d61a62d657b2e32a235893cd77055afe0624e12ac1a6bbb36d2b1e89a8e14731e8985ec63ce16b43243cc5e99563d870708e317ebd95e1a56ac6b45eaf669aee1e654c6492358d3718918f18f36231ed591b5c4c4baa0892c61e657b1ed68b196b1923a47597a1be3cc918468bd324186448916249b0b38d13cc186468269922f4e91d65b8356bbb421cf32e1776ad8b684c4baa15e5e463c63d6976c312b48bd840ad257946e283062eed28f31481022dd7769463d2376c59c57946d68b18af102057aeed089215e2056908b244bd3853b)
(k 8 13 0xc715f0d363cc905ba6e51cc33a4718619be286286ab8bd94361c286578579435edad5dc5ec5e4d68678f310acaa86b1834c759ab1890e11f43e5194ec654d29894dd8f0448f9312ea8c79631a61953dcb1b12dc850c4ed83684345892f5530a99162fc2fe67d7b4ec784619430685b159ca9a76c587189d9775ec4ec4cda159c6e4d0aa65e85f851d970709f242aa6147384cb87ca32b3b2ade8d586ad7714358c2eec988c8e160c3848cb1e9dbaa6e4372798bb89d8b767cb99c2040a7651ccf147324df07591351c5ed3b30db118f28651c6f49b8cda86bb8cb94358c366d08d0b0605eb664094766c5eccf8f763d3b5e45fc578bf9836f4312b3866cd591617e3ccaf5fd3b4cc28ebc9730d58eb51d97068a8ec4828e38cd3694204e1215956b569)))
(br 196
(br 116
(k 8 13 0x1220da5e85eb621220c31e65248d17a1222356d05d11a173244449f203096e448a12f5b50e111a32a3cd3b59d630618f3234147234892f41477444891ab6aaecc8122654d8a460896d417e5b8c348d3705bb6aa1ac60d09224693718f50d57045d8f16e5ad132da99b1a070b1615ebbb1e091235490adada08d56c558f7236bba8e0f34ec2f47088d08d4dd8f08d5ac2245b45b46f73c5b4578f726d4766c3c45e4bf99324416e30c890e1284f70234d7bc23095e998b58b727608d3dd3319516d32a2c85e99506f986d6aee3cd4759d5d)
(br 26
(k 8 13 0x448911421b159ca4b7203852356cc7922224c70a13cd631b51874ec4bd4307f0e31d6dc8f322c1129d96316331c0bd4ece11c6bb8469e67b8a39a6b483846f0c750c2d637a8e2ce112798a3966ca86386549107597a4494e0b231c234f32a56303dcc72a44ec54b5a1875dc2a4f33724683e4b18d36e59515737218ea198706f30e3dd332f5695b419e3e4ca8ba0d3244448a186992213b10e1d63d92254850c9da3234c6f63c2f64ccb3871a322a53b0cf25e4ccb4a86b583ac911125b97a2c63ac3cc510cf1d6236519121f25ac3acb70189e69195219e0d08ba679c63ac912358d034ce107899e3e434ce11742dc99937037b9e5dd472f4910a381eebba8e8c8a39a65e82c9690bd244e12842c6d09b13322d21c928e4cda53ca1885f879862289a219e3ac519120cf38c0ba699c23ac912355d)
(br 46
(br 174
(k 6 8 0xd092228e7897a1027c84888d0a10f765c16eddac6b382dc9132a235490bd0a11bc65cad98f5dd4733c1167b84088d0a39a619e459227c86b599073cbd19e48b8ad0808b2cc91134244a15a4e1)
(br 198
(k 8 13 0x58c4ec22ca1ac6cc814450c59384d101881c211bb3028b21a23682ce4788b58c0eb1c24788b58dc10bd744b48ca548708bd2d20f7384f906fbaa342a483763728bac706c0a3a2ca8684b4a864cc4ec99867bb23e6052f433c75aca2c8cd9370f74cc5a42866991b5dcb1b5a1c252595163266277009950942f47caca268096708cf7641c25b87091634d69194910548b486f8e32a53b16b16363d4333c4ec5e42767ba6615248d951ec58c9994921c4bc1465a46f4ecbd384a1)
(k 8 12 0x27613b2f43840b2678816847cadaab82863797332a6d4cf0590dabb2ca9c227618eec97a1c26847cada0b309a342509c236a6e465195795ad58c1e21466f84eca1464cf07baee7c89982f49b0a90f926c650bd284910bd372689c226e31e9d89d96317f1fc3849b0eb6e48b035d00922268464cf17b276709427b89b94734dad0488a90a926cbb8ca18ee28708eb0e134c7b8caa761ee99b721730b24886b5913e25489a1572443dd330b21a63dc31d877141c254881194bd5b569)))
(br 174
(k 8 12 0x51c48861a321e65b89b828de12d29d876d3b1db62cf71a5122b19c212214730d190f32dc06f29c489a2708224a39864642444096e18d2441462664ed69284813842d6b43e451c9b0798ea204b7078523102244f92d270b2a22631ef28204e12bc0718ea2446f0af1a523cb4902708a99692dd3b0b49c22dd3704daae01d48f3858f3dc38c6b871ab657a8e5e860c538f7384b49d90f08599e61019475dcaf2c6d09c2d282d65f8409472d6ad8eb30c3acbd2248d)
(br 198
(k 7 10 0x890b2ad66f82c65942d244e10f11f214205a489c21430c311e9d83d245a1070ada12212c5a48f4ec12c47a86b5826c2662c8de488892dcbd0df1520f631e1227c89793b0aed08de48ce10b59861c65e8b188f1d515717f58d4935cf32248d)
(k 8 14 0x2f4ab8c782dc815245eac60a48bd1025bac6d68408bd01024496eb1b5ad880aa2349d9371d66186183858f2461c25bbf64d82da56d952ca7089b97a638448ec8f91c2ca965040b762dad089b98f06f3ac654d72248d3cd630f90448eb30c2a42765f9127991a1d65e8a19470c352450d6508ba862fea397ab6aaecc8db9a116369460cb18449ee1e82c6c7bfa3e4b889a04094737cc318f3cc09d947224c31d6f28b2468b88f91c21a63cc70942ca83cc1d59431eb187b8b70e11991ee9d9631bde518e0b1a5e2b8698f29eee18bf11926e51d8f5dcbd07b8d32a47c8244a93843444ecdf8a70893cac19ee1863cc8d7543cc058d5b0af1469d8d616902709421a231e7b8f28af26c16e4d8c758c4dc2bc2dcc3b1e9d9475dcbd6b41a21a27ba0111aea99518f26631ebb821caf1ee5dc2bd33794bd5b569))))))
(br 116
(br 174
(br 163
(k 7 11 0xe293b2f22f24ec2f5776845dc27c51956ca82dd3b04495e046b42654af38454c468324892d6ca9a6bbb2e0f963c235970cb9ad36a46aee146bc82241a646aaed89716557b05e4571ab63d3b57c5e42a642b4209110abfb5a0855fc8d0e49a1244342648f32159505fd992243dc852f56d)
(k 8 13 0x16d1ad17f32e46d9556c226d081e630c8d1c2b5846c8d3259555c34c22662c62d7f6645dc2ac5d5e4e10539a610a708655b115f6645ec75ae24699217e224518cc97164c38446b6212211e2fc8d171225cf0bb97132aeb857b1e17e2242a657d992e2c9846b62f489208d1e40de7085dd49234910bbae244b6a5ba6e08d5dce78abada0e16c4ababe06f3cc3cc8d05591e29ccc97905391a35a2f45ec8d6c46f3858f0bd2ce17e30c798428c31e6092184bd6d42f6caace4682cee2b322ce6ada13856b0ad93e10a17a449360bd214e104914910a3c8b6830a92ca829c490f2b891a6484485e8bd91a0eec9b9e1491e44885e912da8bb8655776c5672dd3b05ac8d2dc65c2e63c84592270832a46a922a61e64690a1125eadad08168a985bb1ed685097abc863d7b04695e1e24485b88d1e56d5c533))
(br 198
(k 7 12 0x5b8c958c54c1226c52358c34c708b697b5dd5765458c3ccc9122b2824858d99079ac6d8846d57079b62b1a462dc6111b0bbaae186b1a462dc912340c344d571b11920911125396eb1a6e17732408b91a2f56b38425e1171648d664c908d3cc22417a2485eb6a4696eb1857d171e6aba8608d2f41f2488c7a260c91125eada7b8524384f92448b03254316e898224e48612f56d2bd33)
(br 204
(k 8 13 0x2dccd8648b769434ca191b5ec18612f284bd192192d28e144d6f0b7192142224bd0618765cc284bd3843243248519b0f90a4449361122bcf323563143143037c8d17e9da36bd8a38a396743d6f0c317a2ca2f5a50a316b192b28bd384286c585ed9b2ce9d91aab83b8890c9142ca8bd0bd694149286cabb62f4e1030ce134a5eca1b360bd0bd2249b1e6da89dace46ac6de8a18c584587092163d135bc1f2a184497a15f4ec8d55c12f50d950892f417a524a193628627650caf3cc8d58dcd16f2c62c62c6a49222c6484850772c66fc5ec50d6345c4eca488561c8d0e10593424687c81648d0e11749108d225b90b19c21636841ec89324856540c348c56cc955c66c7cac617b2354902dc8d0f9645630f3192aba86b281bc591650b5acaa19471f2308384590a38a385228c51d7f6f46121455c428bfb0e2a615e26c8d50c5bc5fd5751c892f56d)
(k 8 14 0x2b6c38c39a650c0d3645171372865b84cd832d661af615f5bc324558c30c71365bb0e16e34c999435edad149044b42ca9797342865786986c5910f3655470ca9cf2bc8da86bd831ecaa86c3838659c418b765411a9b82359551c2f5432bc5c4ca94346d7b0b72923ae1e6caa86c3b7abb85b967179195524a19cd154286c88d88b9a9250d95235630619363224685b854c9b2f44891617a10a2f48d2bc654234234c324464a921e655c11a798bd1911222eb1e2e64cd6b044ae64cc225b52dc112b886996333ec88d68d32c6d0992a1ada17a0b697b2bcc91fc2f44cc0ab4845d3cd8f11b12f58c25e6387995e46c8512111b5c4893249b0f72c607b9636f549053ac6bc8c22421168b9220af2c690899ae2045986155711d4892dcf1))))
(br 66
(br 236
(br 174
(k 6 11 0x69875abe1f244c7583cd57064a3e48d7b038cc956d195dd950bbaf60648890919c1655935ddb534c192718eb57d3726604f99238c5b8655672357b08d08d19e718eb57d3b)
(br 198
(k 7 14 0x50c59c8d15f2864ccbd0cda8626655d491632fe16e539f2ca8286c794e0af26cc918f2442865e80ae5e936648911941d65e912da8246325496543dc9b97a2462ae648a19372f41746482664d87b922248892f5ad1ec1d62d63ac892f45ace107597a324276b19c2e5aca05d37c26ce13e448c708c92346b1230ccad655c33ec7ac6a18c587cb2a99ae60c958c37d3b08b50d1b)
(k 8 13 0x286c899517116326e50cbd1370b7232a4b2abb89d93327c0eb2f565050cbd3844885e9121f82d6325951122865e87ecf85083849f44c9d90210208d205950caa864ecf90488810e11223e86487597a44b6ab2ac62ca50c524b1a768db322763362dd430bd0fa2441d65e912da815e9d9435dc6d43853b286b28d617e32c4dc5b8d30b350c59070b2a50902b4831ea1aee26650ce30b709b16e3d84ed7b27cf11430c928616e2fd3b46c2cad9845abe1922dc638f34dc2dc5edfb17b3cd3b057d7916f31eca8f613629cf911aa1ac6cc840815e648b71c2cf8fa079aeec9b6a32a9985fc3ccaf5ec2f4e14ec2dd435a5ad)))
(br 216
(br 198
(k 6 10 0x26cc9097b1e5e86486787b0570f69d97a0c91648d1ac12225e2dca750d7358c2f4468bb9430e1292cab6a5cd570abb2a23411207b26d953253708d08d1d6384bd4ed5d)
(br 174
(k 7 14 0xcb95f089b3616e3cc3ccaf0f33dc37c26cf334d7765438415e3dd7b079b2e698798e1059ce11e6ed88934c3845ed8f09b3ccf765434c63cf72f5770eb0a99792f42a6c7b2a70a26a3827ce10e12a6c5858cc90bcb7a0fab49c2d6879858d7b1a6648a99771473dc1ee2bd7f16315ebb8c59575edbd2d270b2a9b828c648f31711d65e91a09b32458c7597aaf8b715b2f606a1d49f0a70421a229c6f146d68a980b24fb1e58c579c63acbd3853b)
(k 8 13 0x3dd3b070b2a28e5e93e0e11169d82cb2a468205430409c29daca13b234a98408e14bc2f26481e632dc11648d1370d6204e15944bc1c2c7aca25e7953b2f5630102e098b2dc8cac67885e8c78d120417a70a3233e2e23c8bc9bf17e3ccaf5ec2f43583845ece0b36cf85eb6ab585e85eb3e5b8688b3205431bf1716543847d4dc1d45ecb8b2a2f5475a41d65cc25e4eda13844684d9e2b182c64d99216350cbd1029082f4344b767c1a25bae61a2408368d11021c23ea6e1a21c2205e10bfb3659d9f4ec204d283c8d1235475a5ad)))
(br 182
(k 7 11 0xc90408da15713e2cb425e8b7845a66de838caf0df1c63cd434841021e49f2a6070ad61eeab93e54da10f32a6bc846d830610f2b88de8708f22457951c2a62f5e10da3921e57106496e244384796853b5741d44589d9436ac698d585787951c2bd3b0c8a8ea1b5a10261c3848b0b30a39c27195e4f8758e311628669aa61c20d1384af034481385874bd69)
(k 8 11 0x9d827d1326e0a12047591350c17a4d85ea3210251ce14ed5716f040916999e20b39f27093716b50c072898688a13840e470bc240870861c5e9c21f28ca762f63166459950d9f03859b09b09b384f94ec1d61c240b321a67ca26a3ad22ca6f4909790718df485990b70e122c69ad234a3ac70b1616e4cc50c3ccb703c8d607912f28ca1204e15a53b6b428c2dc9b14e2d626c5393e2be9b8709d616e5e43843acb74dc60c0bd26c7c9c2bf88cad22326957951d130bf1362dc1227c8378916842f47c9572ce5ad9908b15e0f32bd7b5a4e14ed5d))))
(k 0 0 0x0))))))))

theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro c h132 h146 h128 hc ho ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  have h129 : c 129 = true := hq (129, true) (by decide)
  have h130 : c 130 = false := hq (130, false) (by decide)
  have h131 : c 131 = true := hq (131, true) (by decide)
  have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
  rw [h128] at h150
  have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
  rw [h129] at h149
  have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
  rw [h130] at h148
  have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
  rw [h131] at h147
  let fixed : List (Nat × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, false), (148, true), (147, false)] ++ [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, false), (90, true), (190, false), (152, false), (158, false)]
  have hbits : (mask true fixed, mask false fixed) = (0x10000b00000000040000000000000000000000, 0x440000004416c401444400004004444000000000000000000) := by unfold fixed; decide +kernel
  refine close_prescribed (l := fixed) ?_ (not_goal ha) (by rw [hbits]; exact closed0)
  unfold fixed
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h132, h146, h128, h150, h149, h148, h147]
  · exact hq p hp

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1.result
