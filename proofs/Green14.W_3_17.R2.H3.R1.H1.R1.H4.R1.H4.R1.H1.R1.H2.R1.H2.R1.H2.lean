import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
Recover the other four central colors by opposition, without a global symmetry.
The branching certificate has 60767 leaves before the three automatic splits.
A leaf consumes one zero bit. A node consumes a one, a nine-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 256 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. The split positions here are encoded directly.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2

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
theorem closed0 : ClosedState 279 (0x20008d00000000000000000000000000000000, 0x155d241200000000000008000000000000000000) :=
  (br 162
(br 182
(br 188
(br 124
(br 84
(k 7 12 0x32c669ca11a08b39c174469a65a86588d394990db0fa19e2ae658cd1c5b10618699ce30234cdb1f41b65fc36db71bca591a18636e52cd88659ea469c213618626cd31c12bccd05c8ca082468cd0cb19a235b9037bba335813954d0698da15e1724591a334c108d03345d0b71b60b48d6343342dc8d0d30cb15c478babb86a0cb1c23345d047aee0658f534d7769c3946db1a0e623c6f23441065834c6f0cf09b34c5d39cb50d38cb264e51f59d)
(k 8 13 0x469663021a607f55ccb0d33547d2e42ac704af16b1691c4a71a21a20591f42d26a91a53972668164c088d0ef0ea68b3a0dcb02738cd16b34434c689990d317466902ba8ce80fa5c865902dc83ab3a3083bc6e4699723e88d05d8cb1843bc66aca40b622d634446846b3a15e1262bc815959935439404787324cd354cb5b0235422c66454cb5b0217616b7158139cd31990b5b8ac09c22e88d264b50b78a717482414b39cb9174b50bb9a607f39cb506049b1dc36c8f1aa1b63082ca699aa5d8da4c828c73aa615e1362bcbb19ab5832cad9763353b234c1))
(br 228
(br 92
(k 8 11 0x18f25e0c7ad20ad145917a44caa65ac63cb484cb8a132326b4b6219a102cc8d10ad394d55f4157196b595a15af486f56b18f32231eb4856b7aa99cadc83e8cd0dc991175bd36208516e16a778fa10a2ec3847796a2e87799a6aae20b59c22b4851331da668c78644850ab9a62d663caf2b4e1032d8f1a43b434b720692b4322c790a70bfa15e19f39c68cc8aa669bd2548346deaae2965ad9f19119775c6fca9bbed5ae237e19a6a8334788385bf6058f54c1da264690d51da0612b4996e5773954d)
(br 76
(k 8 12 0xed05d3625a8698ed1e2394ad02b4e534cd5033a788fa214d10698fa6a8214d115a356111446acc79d10d11530d272afa0e152472b722ae3c434c5ace1524ae854c6f1b62045fd6b34419631cad1a272b8a1861c42aeb595334c30c394cb04f1e4cc9c26a8da1a2282e8854ca96e434c709aa2b615e64d772821ee1aa344d354c1a23d4d30bf9a27bad6e2bea0cf8da6a81b676863d7d3ea70836ced085385fd6ac035644850b70da322ab95a699520ca3541d62bdb90871aace831d53604ad3954d)
(br 84
(k 8 14 0xbe863da76e42facc98f1636e52f0cb8e52c6dcad60d3870b268faa61ca6acadb1ea082d4f10cf356768678b71da16e335693941da3e85d0fe9bd3b42e8a9916d58af0e11a26990a11634c2bd2f2d60af4bcb5bfa01a2a9b1ea0b7af48b59531535a4e52b5c50e519a1ca768851b91b954cad1b92a619a32656afab4b620e51a4a083b6bebd206d85d54d7d38454db90569c231e68a82b485b8ef0d20d1057384750729261c26d8d256817ef48a58b19fd6e5d10c79cec89c22eb7ace817e4282e8652b4e119f1410cd19670b1e32e0ca3c58f7f45dccb8186538cb55d8f5c40568cac79c245b560930b70c324dc10cb10a2b46f384af0998c35dc08164429c3521430ccd1e90817040d2fe8da322ab95a709a60ef32c768cd0c0b7e328678e70b73bc334204cf21cad3954d)
(k 8 13 0x10a372ba8688812e22481a23b57d11c1746e4394c9a82ba8dc9aa368dc81dab8b724282ba708bace8a08a0b3a31a2ec72b726a81cae8a821cadcaeade8ae9711b917152c4703520c384574ed1c41a2a0aea14b5c40baa090a16632db9355f51e40d18148108125ee885f431ea994d2faf48a20f574437ac99995f41cac7b722fa6e4c7a5e1971cadcad631e0d532ce55348107890a29a14d63dbd3d431e41a409ea368d11b90cb3ace5504791410cd38419ac89410cd5f4810c710a2d66e4e105ad8f6e45ace086db3abe99aa48578698c796b2bc850b59b6669a20c09263f8a48cb28c668af0a9a966045057526ce51a4ad))))
(br 85
(br 84
(k 8 11 0xd306715e1c2344d31b42d64685d6843c461ced1c40e114caf0c70e132c1c2339b6c38368b59c26990a1da0b3b7252c8d68437a52436d3b23461ced21439c61ced1c5b114b05d0c0b4a65865ab6b5866cc3b269d81743d22eb72d387687699a0e77a45d64436c7693ea99821ce0de788e508b09b30411634c3427a5bd164853845d0394cb16e24c6d9061c22dc1ca709b65f91a1ca384cd6740e730ccf09d98f3021bce10e16f4af1671b96dc788c78a19b36dc59bd25c58718111a06d21446870485604e10c31c2669a630233c658ed1811944cccd0cb0ca1d48d3954d)
(br 92
(k 8 12 0x2ee54c768699c21a67383354d16754c9f17129a33266d532cc2e2a68d88408618d32d43860523c34c609cea9c1a2d22960cbaeea696b32ce50d28c59bd1eea5b622a652cc116b1ee29ae78e2b5278ae2dc870c7a8cd6647082ec66ad669872836ecda6664d6b56c19a6883ca3e1e273aa619a5c472a9ac7830426c990e76e5531a51676e56b16b1ce1cea9a9ac08604e51990ef1ee5fc3dd77395530394ccb26c7836c51b26c3ab60bbad2685c55753b)
(br 76
(k 7 10 0x3c432c31c9b39415a234788579cad083c5c51b4d106d2ba176688851e20c738432caf394d501ccd33d4578699861492bae28d57d43842964d9ca14934c184c09c218e32ce57142cc34ccb3546d2d439c6d8468d33542ed990f13440da2349b394c1)
(k 8 14 0x788e2675490db1023486e4a686d26c53853869936636090d50dae68f22765241a4684796c42ecd53443d27a8cd05a5b9354068da102cc89d8cb043872204cd39439c669a20e28da708788e20cd19c459020cd204490fa8cb9b16f4b48216e4296b28c09e909b11eed86686f7856b684334811e5490cd0d3384266669020db1c266a921ce334d107307334c518a597526c28ccd394692b4574b88708dc9aa418ce9b9076b62b28744a0b3a2e2dc8d89935947315d0b2b62b890a0d13d4bb6f45f4384cd1751aa5d8da1b53321cce28cc9c52eac98da0cc902248790f70f2e28e8863cb59e2dcaeafa867879064c716c5710791871976e5b1089aa6ba902385bd524b50594d109b19a728334e56e46641964d9ca10852db914b326b2ae23c87780d1ca19a688335711ca19a36cd12340a456965034cf51df05b721ea64c36d4b5c4851a4c1))))
(br 137
(br 84
(k 7 12 0xba5a9e210233ce5072b426f4ed0d31e202f97ec38cf3b436c7683c58f50433cb5ae26890a1572b69d9530e55ac990cf2d62dc66816c7399e2d4669da0ed2043b5b9076b7ab890a1dd6e42d646b424cb620e73c420c788a0899234d113b19b5ace505d3359d0dc89b31e56d3b0ed0cf24c26c478c736d530d38cb6943c463b72b59820cb15369c578d333433c33cb30cf1b65f8cb3954d)
(k 8 12 0xeb5a4524f10a74121662bc17442872a9a4d88e0dae68f205188e3c839cb88f21a5b10598d21648501ea3c9764f9aa6883c48d15b0789029d9530e55adc50f107891ad0b3a1e215e728739a66a9320b32ba1ce6888e0a9ba2505751aa368362b29026e435468a82de8688688e21daba8a59cd355f50e718633a6c45bc66d757d479034c797141a2ce975744510ed1e2078b72b5aea1976e5b1205490f11ca11a3b431d936c46a86a8a2181524ae8d57d452439cf11ca3546d264b5033476ae20a988ee89b92d4166728d10ab90a6e571234790351a25c452c768e52346902358f18731eada760e7332394b50739e265ad60e526c166728d123553264c1))
(br 59
(br 92
(k 8 15 0x1c25688d0ed3345a829ae691a1aa568ba9da1da2d4cd1e43043542041895b0684c9ea15a35452c234bb30427c5399ad0b321967a43e8fe8ba6c437a709b913b68438250420db95a44ec23d6b686010658e1322b49a11bd2d2fe8699bd7a5c52b43846583b47099e458678e12bc3342b446981384d30af18134c4ed877a42d6998c7a8628634d670bb11e5ada37f54d16b0978e7644658216e414e738679da34982548ba852cc09b626650ce753432c36ccd069b36c0ad619633478873b029d9ca19b3429daba0ae9c2548739e230e1f4d0b621ce3c46692f2d6608d8861039c8d1dea595d1e411aa58cd304d50fc8cdb62e08a317f0e6b56cda961431cf18f794b333cf153571)
(br 84
(k 7 12 0x3b4164b73accd03994d16497828d3b27c1773bccd0a09775ac779ca2d6164e12dc1cce185acbb9c29989793b2d6b19ce6584bc604479467098e0ad18e4980da4c92609326440ad60811264d9ca30405f24cad02e9264d8b594e14e2e249996709ce2c61335357716331e0cb4cd775acb734c1262cced0cb3943025ace52bc668428ed9815344d855ca72b458ccb384cf)
(k 8 14 0x2764cc0fa3b47926c27cb703e8f20b74cc769365985b8812665783c47929c5d42ea408921771ea1aa5989b11c282ba8598579966a8da2e220416626c471443b4710669daba82bccb1666abea1e12145042ba2e9c2ce83848d0c73b5b116b5d40d6579aade8f25a8368708e21e23348103c4cb0ed33c27ccd204490ed16a29a2cade85229a336fcbd25a41aa378da0ed1aaa58cd0dacc86786790219e768f103910266a923021967584099a728f21aa2666686d0998a7335490c093619a408c08cd384e51a4ad0dc86042b565106e89a16642342ca4d8427287687392f19b5954b1e2b88f21ca15e19ab88669ca468d26081b6ab9ca34c3c45798e0b296b604ae9ce0732b4b70469ea1b420478b4a3ea394b732c384c72d434c7086995e6a8b789d873ad6e28d506112f2a6a5b321da234e530499)))
(br 254
(br 46
(k 7 11 0x33ced042ae21de3b4a93043042d415a518cf2a4609da29219e549e26188f86d8a713e6586919933aa489d8a68c13b4a93345241e4b51322d240a13b6456908b1a60ca42b7ae28678c794633e6442b4a35a59d0cd2d22d2ce86acd333a3b44326dd91215bd534a93843263c4304789961823c5575c47155d03c8d3169215c51b9352067644429b71e2c38669a6a68428768d25c4c12a4b9)
(k 8 15 0x33c7090a2ea1b96f5b11c413e688978e8b62408920e0bc2238688d51dade8668d5332fa8744a0aea3546d1e43445a4e10cd0659c2335f70cd19e37afbb9a362ef8669009c2cb9020ceba2288de8debee1bd745df1d165c811245a43c5491ca0871d6728d15043c432ceb0b533481033dd138a10ae088e0ed26c83144790ed0f23343bc6a8e11b41e47085399aa48102708709b63b4a30778db3349f34433c6d8ed0de2964989b394692b439474451075a96215710cd0ca13e3946395a3498206d95732c639ca0729e23687295a3b4b50bb1a630c0f26646d384d50511c51b4d107f1a6194cc8d10f1394769824c839d4129a29ad58b594d55c3527299963c362e786895d714305cd0b515a18c1a1aa07d344ad06c5c56f4b494d394394569820ef27ccd1a4081132a99a2276ae8b58ad19aa688f9572d61e2a6ae2428f0969034d6f2966d93b1ce7286f5b11b13546c478a9a305716e4b9))
(k 7 12 0x2d62d6538d27382e4a699e334ed15727630e58ccb043aa633cd33841023d4d50e1132ce8608cd33a604978c0a76e88e88da8d52041a63b4b51824cacacc82d4cb01e4ed2b45499e18133c63854996708408b71c22d2ce8b5aea66a920d519b7153b5742e46683d4cd0bbaae524a97142d45c9aa19e3c455ccd30571)))))))
(br 180
(br 160
(k 8 16 0x156479de1f256c5797e1a11f2ce9048bf62ca70c78db1b433a9d8214b72bc7d03dcb7134408214b73d459c1aa7a8c32cccb234d113b1ea11ac982ba42afe63c06890ad09874ec5bd8f7ac15ec79061335fc36c0f2c79a62dc7d18f1aa08332c85235c12cc2045dd5d04d0b71f4e547c39c688cf0e536c1771ce5d8c7afe55824c7d2bcd304989a174e119b30e10236d7708b63c8d59c089215a10449a62dc7d13b23e1226a8688e12148d0bac59720cb1ce0e759d975341ce658cf3c42a68f9670da1122e8ce85d18f24c30c5c91f19732cdb234e10c78db16e4282dc44cdb11a42b3a688d886a4dc91aa69ca548788d28da0e11b5ad0e09ce04fd8f7a485372047a7627e8f9b62ddb108fb1e31ecb82dcbf23d9d384a90778e163c1c2b38b332c36c268814ec05790ac797720c296578690db16e5488e739a20a96e436c690c59934ec730b916f0692a5b13841b41ce49ace2cccb394ad)
(k 8 12 0x7057d1a363c1527282a51f384b718711315e58d8f05cb72bb9ce998bf8beaee68c1b6668b90cd0f112636cad1b5ad0cd1727c850c61d6766c6e465c59870a3eb196763c384b3aee549862fa3342dcc797d2b41b750dab5340ceab6e2b0e1931c947dc5342bbaba16e18b31e37ebfb42f6863c63dc50669c2beb560f12cc0b364d7762ca1b42409a211f58c2c6d88c591f68d7f08f8c791f6ada35dc5ccda8a1a7a0e15fca1b56c39869d8a48709522fe16e326d0aee2debe8c78b7afadf9a218606195a32d7d19363d6f17d65d874bc2eed98c596f1491ea1a673aeebe81c22adb934c30466b5a156385810604d32e4599cec78bb98f08136c2de3e4db1771b663c817140db674ad1ab4ec5dc999ce3d57d3442ee0a939c23ebeaeed588faded888f88faee5bda30b783859d316bbafa09b0a9535e9054b3a708d68e71ad152a69756e58f4ccc317757553))
(br 164
(br 206
(k 8 12 0x5dcbf8c7ac60d1b1eb78346be9a2a5a5e1ee6f42fabbb561b6d88698c30de9635fd6f0bbafad5b4636671416adcb1e31ec9836668d8f6e4070b32e8b7e0d37dcd190ebeaee99aa634a66c5dd9919b1860d166d7f6c42b45fcc796333432652ce51c25a85fdb13321d1342c7a8623cd168c17663c5bda568c2de5b9d72fa1d15bd8f64c69cc7ac6c3aca1e21127099b17731e695c50dfbce0f130d7f0e15dd7d0cd8375bb6fd870549ba16e668ab1e2c78c7aeedc8b18d485d8ab61d8f06fce0afef983986e90a1f23c27096a1c23747c99aebb4ab28b18bf9bb0deb26c7b362ae6ed7d6846c4c397d0dd1ca4c82fae499a7c8729a718f3c4de9776e475c34c61d633948f65d6b)
(br 143
(k 6 12 0x70986c7ac61a6055afe638bf97134d33015c5688b2ea5299e0599635fc9b31c15774575334ed0e70d39ed2b4e130d530c30ed0896c4cd0c9ac20c33b5b12d434a7cd8719330f00866d7f0ed61db12b565)
(k 8 16 0xa91810d364cb50c716a2ee5c4cd6c42d40d5b26b89126685a8528b5605c521434e384a908d16b11a6986381e8bb8de699362fcb526464c1c566d532d6c084cd772de2de64ded1937157d0b59b16945ac5b16b3d5872b433264d531b95ad750a916a2e20e73b4b50ed335b1016e3b571224cd0548893b4b50b5714850db065952728a99652d499099aa6ba863822cdf9da1a699aa61ed61c366c3b62b295a07696a17e668769a216a345c521403f9025c426deb1c371c70d7f224ed16330c5fc4883483c90a469a20679127687689b1a6c796ab0854c639da0c7394b50488e510a5b8a90ab234d1265e52cc2642d6cf95a1ce4bc9d8ab868d6f5f55364c2a6b79651c50e55840c32b4dd0cf2145cd61345bf05a99a0872d4d316533c55cb18979655bcc368c99866cd31ce0ab234c31a55941ba5d99b02a5cd37466b4ad0ad6c789d85585d9ce1b92446f4ab30d6b61d43)))
(br 124
(br 192
(k 8 13 0x1656cc5956b0b51cabe9c50729723447d0dcb667141ce5aafa14a29c6199a608b5aea1655ad4d0618753043447d29a2a6f29660a53429d834654b0ea68c99b117d68d53068cf2b7eab87b8b517332c44c8f61c69447b1a336d0ad6ce86646698233e4c89d96558454c54cc36c44ec2c29d8b08fac789db4a1362a6479ead18b2b0e0abb721eed28f5634b2ad6c586d97d1860993740a9264dd6945d430cc118f2b63dc5d932dcad631e4bc5956b61d67)
(br 184
(k 7 10 0x19ad894d0b50f26a85ad572ca608a58c9aa616536c2d4609cef29662ae0a5345930c315768cb5b1e0c36ad8750c5f46d836ccd165694c302e470952d5863ca9326cba820bb30ccb8cf889999344694c36356b065b72594186dc9762c6634d59656942d66eb26c3ace2d616b3345db1e5942a4d88b28c33542a4c13d42a42d56114b08d2ecc139d8b)
(br 176
(k 8 16 0xd59935fca58c7ac613b16568c165664bb5ad8f16b61d43015e9796568c342c9ad62d65346fcdcacac3831a97863cb5595a319b372b58b294d0ad99a5bc2d43485cc6199a1aa5a912f8b7274587185f919b2d617736c6dd6b61c5049d9772d6c9b6216b6e45ac3aec3b1e064d8763c791125a8728b5265656642ec669650bb19ab5982ce864c34436d6b1866686e8630ef7a4bb4ec29ca585a976738ce9b914b16b335a119d0d2aeedc8c20d0b469d85dda330eb28d0ad6cc85b8f398d5adb113b2d6594c12bd8b)
(k 8 13 0xa98bbaea0b51e45488d63436c6a8e706947d3556561c2965bc52d651f41b6a59532340469b6549722d429a549ca355e52cc0b51f42fd5b244c683549115b2d42d46164c0b711a489aa35211ead96a5d80a99a60ae33c491f4e72d4a967433a11ad08c398f6e42ec5c98f0de176bb8c9a9714922057932688ba96a185f90bb1ca2441ea489721a60cf3d45dccb234b56c453433c2d4bb2cc2e4af17f06d0e16958f29636664d7732ca959c0c31b654b563f2b28b785c8d52ec0e48ba6988e5a9ea0e2b92186dc93216aba8362cb9523e8549a10356a99a65ab922e9ce0a97e42a5b939231e15252d972ca3e86982ccd533c8d2bd8b))))
(br 204
(br 192
(k 6 10 0x52d5347c4bc99ace055d7d64d530adb5ab5b3a0ed31e6e53b2d616b62d6558406da96a9a3e08fb664cd53167266b59a15d41b93b464d8f4ecb5ac25c84ed1f2ce1936cc0d1294608dd264374174a53857d674a9)
(br 184
(k 7 12 0x1da5a8b285acaf50c31eb2b1666ac20ae9265a86185994e669aa3d274470db101b4c3136c396b0cf2d6c997617e58464cb091e354cd0d0a5e2fad4867916a59820d8ad61863b4cf865d675acf5052c8d6c5b9304a90334a591a2d7068528998bb2344d1ea19354e150ed11a335b130430e739530d98a9b8ea191f8542eca59b16e4334f535433462d6b584b9)
(k 8 15 0x1733367a48119d38437e574cd336d080bb5dda330c0e162ccd3b5b91b90a198b4ecc7b42978c78c7b7213b62da15ac31666993057b1647dfd0ed0d6be2286f099a23e16b7cceb91f61c6acfab16dc8c5b4219a70b4a3ae2ec47c47c811b51e566da11e51da7099ac787286694b3b4b35944bcb58598d505288d3449114b305a11772d6ce8c783b4bb4ec19c234bb5adb918b0ed2d4694598d288fb1e30b2606d1da608739aa344bb296b293209b83447cc998f7c433462c66b36d08bb87697611f3167699adc830ec7a860e76858b4bc11e7393b31a18f685435acb9)))
(br 212
(br 84
(k 8 12 0x18714b3622961dad890a16a4c94d2cc33c29a6d8a999e768d889908d534e547c6ac738c38cd8729962e57f47c34adc8fd9cf3d242833c871868fb1eb38658cf0264a55fc73d8f11a68b3a173534a595318723c1ba163136428b189b1eae49daa695347c64c644c9b4e29ac383b466a9ac7a860dd39c7a8326d5a82326b5897b0e42865d1f0c9aa6d5b6219a34a76a9a23e3229992f064dd765d6b305675c434ea994d1c529a30e4f8b596a69c8f0609c919334ec8aa60cd1ba7a8c89da10e72a9a8f861dbb15b5f43754d15315b5ac2a6adafa2d6266f48e55349919b296d0b3a1726346e8c398617d264dc97154c3627696b19761d2f59d81)
(br 92
(k 8 11 0x2a6394ae811abfa9610e2646aaa609163d4d50454c54d3314b685711710728fa14a27c5a9da15e66b024783b48715357430e728aea76b083b4d68f211a3b49106a8a9966362354f569d5d1bf10e354e550421452d4119319b326bfaa6b8a3e18f4eca696b13f16b366c38b1866a9a6cd8f5c5430bf30e63c5fc7f072b1e2bcbf9a608563cd58c988f8504af63c8308523e5f91a0cd9536adb116b3047f1932fe326644ab0eb1ce579a6b88b58b8aa617154cd360567)
(k 8 11 0x6d8cb1ad2ba1ce2cccb0e73c4594e52d417617e488da5747286755d1ca469aa1b654c3e87a99f2346348f1ab2ca08573d8f59c0f1224528fa0f5684488f12359d34457461cb29ca06194e6a8b58394af186b29a2a186a8b59ba09d9e20fa6e9461823c48d34416b2358d16b63c4bca6b0e72b3ab08b5839d6b7141652d66986a608dd09d96b2c260b5a2d62a65acd09baae854c9b18216a698b3a7a0b534c873940da4786e87b8b5953714be8face8b595315334d6734581)))
(br 220
(br 92
(br 184
(k 7 13 0x1ab505670b5b1a6055318130e1ea11a1f5bd342c59430b5b1a2d6d098b0f12ee4fc36c89342cbaced890a1571b30e72bd675ac47c59852981854468cd54cc103bc7d2141e4608af2ae234bb06c460b16468ef52c3d462cef334d519130218f58c58da10ed0d339d330bba66e09661763b427e6d8b199e3d4a947c2c6c78d30610f26aa860a93226c430d876ac58c5487896b0a930c8d0af34d9759d4d02d657b1ea191f0af1a13567391f62d61)
(k 8 11 0x16a0ab5d47918732211a4f8b524416f63c768f21a63b4910b7aea2cb5a0ab32c32c778e152c3626d8b70b332d6f3940fa6c485047b163628f8684d591f80c57ace5682c6598c89a559d8f11f19159d87534a908fa9a13b1875acad0ad0cd12f2d676982e284cd3f13f31ed5a9a14d2d67392f0ed73c25e5acc129ac3bd2548a9847c5ccb3534ed15725e23ea6b0e14d34cc5869aceb59cac0850caf32219a294245f562c182c58c58f652c590c7ac60b730ea694147c63d4309794163cb585cc69b1e2cd7718f6858b39561))
(br 192
(k 7 10 0x55d874ec59d2f2d616f4bc61d6b7144cce783c57331ed5a9a2d62a6428335a107d3743422a66eace42b6215369c659821661da8fa9ab889d89e9ce4bc5344f4609dae78336b5ab623ea6b0ef4852847d4d3b439ca692f61c62c54d675ace5)
(k 8 12 0xc306758f1dce732c58ccf030ef48856c447c645ab11f28d4d36c22c6acb19ce679da18714ace854ded11a4c836c8f0d31dc7b42259d244ad0351870a358ca513223e1ce65d6716b1cc34c8f2b5fd06591a0cb11a30e52858cc3ab616363ca9b1adeb3a2e85ac7308f97e4788f8b7ace3163985f91ede95af49c20488fa685b10cb11a4c8438c386acb7922c587258b6340de34b22de834c678ee0d31c491684ad0b3b1e61c1565785905999e32ca51672b591534e514b097ad6356a0ace31aa983accd16b374282b59da3882d6679da3741dab399a0d330ea1875cfe9ed63432cd08dd15ecbace31a6acd08dd14b2c6b98b59eac590ad880c347dab0e4b56359b6055a3e6ac8b0c31ceb199e077226d2876943724dd0b30ed59ccd53454c62ca185f8cb59d6b30571)))
(k 7 11 0x644d28b30b1840b4ad6b1e163574575a56842e6c7a5e1913954d18d316b58be94d1612ea16f1444c8fa2d654c64cd09e721c38aa99ea47b161ca3d4152e2b1e31e9d82b4768698b9a7ef49523954d47c266a68510e51a629a5b932684b360458c33c62cd1ae6266c8844b621b32fe699aaa985cd8b18b34e2c6c7a86b583b463d330ed0bbb1e99b82598604ed0e11ce428bb85d14a30c0c2c087d3b4a947c5cc2665ad6363d4353571))))))))
(br 161
(br 97
(br 172
(k 8 13 0x5ac488688778b91a2d486356b2a6458b58ef16b2549d0dd0e764439d8b24465ceb0b9b2e316ab84589d02443d22cdd66c3166e98d5acaf57455c698519630a32c6cb853aae9d8665730a719e1a6cd88fae6ab96754c14e6e8d12ceb58ca877a6632a4cc9d1561464cc1462eaca9ba7c8b18eb2cd971611633e56b015ec594e69857ac613e22429c43b4e2c65b9461a6559a2c799a32e5ccb38cb86e8c10dd3e56769c19f332cbae69d8c69b90ef90ed9836ecaaea5e58b15733e1952e26eb66b38d29ff3166dc5842bcdd23ecfae6c78c68678ed1ce4d869c6956562cc68b98b99655a5753745e411a305b963567044b4a2ea34ac5bfe1a5634664bab16db82e8b98779bd6948967d8f5acbb014e66ae2c78c6863ca15c426c644ae9726791618f2ba6a84599e598478a718f2f21a7322e7b2e3783369db4e1cc264529a56458d0c7b4e6441ced3af21911a42359d63561344f1)
(br 184
(k 8 14 0xbb39c694ab96f0f93da634cd63c2f2b3861cbb0342cb99eb19521ab2bc69b367387c9c90b93c41e47c99a1734ccd1878b9a172d48cbbca372c88bc8d5b0eb3952c7a9a0688a93c4bc9956ac3163de62dc52fad5ae60d13c4585a561c24c2946bc3d473b4ebe99eb18c783846eb1e5085b8bcace594f55bd2f11f0f16ac4bd6f15730e3461ea3adab5bc6f08f8f219a478ba15730eae86a9e2498b79ab1750d16a4b90cf1a23921e25bc8b6acc38668ab305790bab0ea49da19a182548335752cc35661ca9534a554c5cca4869d7359c6945d5ff63c31a1e2dc8baa92cb86799706a9e2dc8cbb4ac7ac634a34a738668f1161695490f936a58432ea68f576465cc6b9ab98dd8b3bbe7bc284cd1cd3aed28a49e2c7b0e18f17531e61ca15245d4dc8c68b1b16f18ba96363cf55bd6b)
(br 180
(k 8 15 0x15e97828c5391f356c3a762c619b53439c78aa6b39750738f154c97865478a5e2cea9b66b981766e8e14ec6acd9aa6c39260871ba61cb2b360d5b366b5874ec276524f10175ab59cc39ce9780f139dab59c29c574789261ce33478b56c38ce8c39ea47d6f54d7d1872ca3721c24da761c215273a5e5b833d6305db16db8be8e167c15e668b9866a92db8688e73c452439cae93a1bf7cc9d86e9cea69631ad1f23a6559ead0b0e0dd52433cf50a939c0cf16e5d8a93d42ece70d13c424c2ecae9ea0bb3e4e7175bd0ddba62c42a5b90a91a27891219a176334d51d71d719a7c9ba0f92ece75943741848b09d34c12633c2b4af22ca905495e669c2cb8be9870bb18205db7a5758b78cf55bd6b)
(br 176
(k 7 12 0x29ca31e22ed8f5cc05194e688cd1672e65d96f63c5bc1aa5a976076ae6a499acaa5e07c97963cb38c78ed5ccbb0ed16e6685248fb1eb7aca172172c698f04a9721ce7cb0e30e19a7caf2a68688768e122c1b7336ccb1a5e5670539a63325d81cecc976db96363c332524ca95e2ba3c45d9ce17215e2ba73b32c6b0e5bd6b)
(br 188
(br 124
(k 6 9 0x2a632ab5861c63dc939c3d468ade073b4ab396f5acb2afa1872d6162b3952a68b58d18d208f68c5889b3d4cd)
(k 8 13 0x52419aa48a90d41263b553054dc52a56b1532fa3b5e71b44ec33a738f10c7bdeb7aa65adbd0739520d32a56b5342c42b46e4a11e45c855d3b2a64f85785899a598568b90791725189f0f1264d103c3bc384cd0e119d33549075c8d1729d85a8d354d5d0cd1e23bc59c304bb16b58c699ce3a21362d6509167095219a0d55942e53b17d0653b55357438466a921ce63c3353b1870e11421a673acea683c50099e4225cad654bfa0b519a3854919b29a2ae5bd535741a4788d319a16b5345f44598f74421c45b2270952e48ba2de31ab39650a986561cb28c6ace0f523ea9ade2ce2a6b7896be8153575871535bd7d0b39e22a6b7b1e37859d4d0679162de1eca354c59d653b42841a65d8e16643854916f3bc292cf96f165694cd9a20284cf22c5db7a2facc8579a654ad6558a48a496a1da2eaa499a1da26459cb999116b6841a426da1804ad0739a20b5b425698f3859d2a595))
(k 7 11 0x1636843749961d6b075b4632e0bb2ded6b1eb9aca2de57433e695972deb58694cc8d29bb61d6b0695bc30eb59651759d0b50e73445bc1b4a9384574116ae96f274dd2640b155c6756f54c70433da119930e34aca8cf65c34c7aadeb58d58f0adeb295abe83442e613e29d8731ed599a1e70eb1a66b478b7ac7adea983759519a1e2162688654dd19a7cb2e33e35acb8375b963d6f5ac63c6556b0b1b2e1636ad8f1736dccd0d897d63d6f59575))))))
(br 103
(br 85
(k 8 12 0x32e6541bc3721e2509ea45af22f2b5ace32a5e58f0c7ace17963d4d25e2f2070af2588cd979634f50bb2c21e22a45d8d32c5495ac5ac1a6b5a9247c4b67c69ccb8bea5e25eb78b78d35ac31e508e705daca224176335992345b8d33d43715318f39c5ac63d710c7872aca66af2508bec580c79daba99a2d6326c79ca0e53b4c110c63c67d6b34c9b0cd8cdacacb8cba5e19b31e2d41f4d15e4296beabab385e4ce8bcbde6bd670b51ef59d8f08b0a49523845d8d3224172bc9492d59f5acaf)
(br 81
(k 8 12 0xc58a4b2a163654b70f515ebe84d8af16f29dfb1ec5ccb18525616540f2224b70b99ab5e4ed595cb16324c15965caf07887699ab08d58b280aee0b4aac8acbb6c5b2eb985c4689821c219aae83d9a2578be9715955766c67c62cb9b362e6df85cdbf3445cc7cb2a32667c2bcc5aaebc8b78b7b2e2de688c98cd66c2c6d3926b28b19795358f05a8d115d22c344650d59161843d9e20bcaaeac82f27aade1ba1e2e2aaebebb61af55c35eabb1ec590e1ea0f255c35eabafac983d57d0a71753b59331ee383b4c135a2958b26d53)
(br 93
(k 8 12 0x2ce498b28b56cc0548fabe94d3a424cf10e70f1172bc96a05947920454af2524ed0af3452f15733e1161162face0b3b6609f564c11b35d4ed05b95921c564af34463067c43ace55ced16a49b1e0675796cd671ef316c781995f4c5aca43866579024da75e48759c63439c7a94931a08b5257926c5e47a87a916c5b2eed8b9826d795242b2c687caf2b38458f107cab21f2bc9ea07b62d730f505a962bca92cb8ba8acb1a0b56fd7963d9f03c663c875259f1650873d58b5bd6b)
(br 89
(k 8 13 0x14d1532d42923e4b515d15d2d4d139c574e91490b79532c6a499a2c6549da0a5091344e70a515d1da668d166c15d1dacdace2b22cebcb1ea68574bc90e17963c9b54cf10a111a0ac8f2ae9a610a27c538b53342ceae82cacb845acecd874a5e19a3c58f5e4af3542bcd3865d731b91a75cd6766c2bc7887699ac785486cda701e48b66d6731ebc8b1821c57acecdabaa68768f514b15e05358ca939d2f0334788f711646845952152cc85bd5d2545647b21c63c9b54cb9)
(k 7 12 0xacb1ecb8d28a939c292c799517d29262d532d4079594ad04d9524582a6548f209b1e4e5026d532a4e729d79024d4d0fa4a8b501221e4872e4b2aae16a2bd6766c2fa5aaa6ae8b18b885359f5e4a919f1a55945a85259f29ccd1790d3926cf8bc99f2bd6702bbae524c68668a95e41ea4d87a916c584988b1cd83c17969c930a922c15a3e8549164dbae15d24cf758c1167a85398b5cca4b3ecb8be85399a31658c66aca16e2b4f55bd6b)))))
(br 105
(br 169
(k 7 12 0xd5861d7d10a2d6199326bcb1e548c3aba53819ad58575c766c5e58b075b7e0811a47394ec9afa2ae5243547d0d10791dcb11af5ad6f0cd1795bd670539ab5e42ae7b4a73345d4bcb261d65e56f63c8718700f579d792a5db21c2bac38738b495216aaeb8e4d9260bab1e1eac387a86f0f52924398f5bdc708f31e29c63d1f62cab)
(br 181
(k 8 12 0x18d19b5e56702a42ed690bb5e5d765c1c265d4961c9b049b4e2662a58f02d533694aeb0e2e218d5c4a90a4b0eaeb2eb185784789b65c538731972a46fcc399716a2e65caba1871cc5381f93616a6bcd398f21cbb62c072ade5885899a10624c63cb939cb287b8548cd1721523356965cb79eab18574e10dd1c2b2829d5d0a72e4e709915923423cb90aeb0e37237447b2e2cab7ad27ab160bb62c62daf06b152266668bb63c2ec6bcddb4a1f3674c6abac3823dbb65caf2dc65cc78a4b0e0b9634bc8acad21756d45f56f32e30e2dec792a665490344276742d4998749764382a466a662ed8f2bd9f15d169023c9b65d593d45a4575330892ec67d972bc5a56562cab)
(k 7 10 0x5cc13a598b75742e2cb82e56359c32eb1ae6498ab049ae664c4cc55976c785cda717964c15762c5790a0912e4e9136aeb3617d58c2ba49ae617158c55b0e15d59c2bd8766c2665e4a90ab2ed8f53465cb9875ace1a21b1654bcb2616a2acbb63c1a257856b2615765d5d66d65)))
(br 117
(k 7 9 0x13b12f27627cac8a93b408165c7b06fd6961d3b29c61cc10b2a922de65c5b8b29492ed7907b93e13e1ecbb1652dcb50cbaf232e5984f9910b294ebeaae2f216e2ba4fb2eb985a4b70bcaba5a49f61d3b1790b521c0d6136235ab3b45a93e0ca94a438524ed14a033295571492b22958f27ca754ccd)
(br 119
(k 6 10 0xf51652bc27c27d8f4ec2d25896517931e9d9a25d816b2bd870cf93f5ac16aa996b61c930c393b31e5c94e0b2b16b5ade6a8c685385dad6c78c68c6ad6c38a498b08754d6f344ab)
(br 115
(br 93
(k 8 14 0xb894903c9364f8398a1136524a91491022a42e661d3b5741522e9655ac7d04fab22d2b581ccc5ab2316b594a17d59c13eacb1e0a91cd6b2bd33061c9b6cc09d204a51ec182b9815d6961d3b05ba7e16ec38528ba102b2ad653847ccbae661c5ac5ac2543049f5653304fab24c9ea12618f564ae96b1f4c88b5aca25e564468e631e11a1c8b2926598264b306329c2f21549914eb29022ba266264950409325993e5784c893049a7a4089d93e16a0ba24c9f07d1824a8488792048d2e4d5)
(k 8 12 0x26660852c469822e22e24696a5c84285356161c24c1ac4696a1022d4a75e413e63d594cc61c5945a87a4ed5d2bc15a608a90baab2394244c10ac8d6578ba8e51820f10e63595f0389a31e5949788faa63382ca4ed5d0428b3a963595a579022c606f21c7cafa2fa40831ab091a5296a688166438b5a760913942e4c116c1227285c96a3985c8498b72540b94cd5927caf3542ce61db3054cb596a296608b5952d990e1e22965acc11522660dc2d4608a921c670b29ca27e5a8a91cd8b16b0c8ad2c3a7616252c2c47d16b574af344ab))
(k 7 13 0x3d42926e90a2e616365c655875753b3440c624cd505a5b3654102438af344dd0ac8acb2e0c662d7d1b917d574356a6ad2c38be9652c25a409367da90e1a3e6e597565733540a72bab4b0e149654584b495934419722d59575733753b069cbcb2e0d2ad25e5654bc1229d83448d3d40fa2b4792bcb735414e5259706895e14a53a5e0f952414961c7c8e624c8d05944952426cf96541eac39972deb496e6ead65d82bc21d53344b3)))))))
(br 105
(br 203
(br 181
(br 188
(br 102
(k 6 10 0x4d8728fe1651943947d29c169674f517752426cbb9935948f0234e51fc234830f50852bc8f2dc0813d49b16a1ca5399e0ad524428524ab91e689b614e23c5947095e11e1822a49b3d4c3)
(k 8 13 0x17268874a922ce344595496746c4674d889d1a25c44917f3058d0b2a923442e6468d10fbbb6a4b3a11a344b886f5577058d64c5cc5dd4905c8f522630d8d2c65b8619411cd1412b59d1990db55d7d19f2aea68c68abafa31a55c5cd9f5342f0658a617230c99b1a5246e4c699d58cb77242ac724cf0af0e719ed985e177524b764c6bc2e6bb8408e139d950d795a2ae525995f46e4b1b1a13a2826bcad0bbb3246b3ad295215a56421454a9a396292d99a32e6cf836c62ce72e467aae1bf5cc0fa618b9b16ab8658b54cda518b057316b981f22fb1a0a92dc16c5b91ebb9ea11e31e2ceb9b1a1723bcb130c6cc14e7a8e730c1f46183eb6667936ed8478bb86e19e2f8ab8abb325c834442aca32caf16919e4db265d82e4679ea1ca33d492ae2923d467833cf530c471495fd6f))
(br 179
(k 7 11 0xbb9e1244344c10991a234a345bd64c3d4618850389a91e462cbb922578cc972ae86785798619333219964da55dcc69566683058d19d19d64d77039d9976ccfb5e1a518b64d996e439c204618af33d732ec0d119e5db3a0c999e5daca5d418b30ee0aca11a2ee67b3aaea823661ce618af089bae3045d8cf8a69860cf635132a5a53260f52ac3d48f33571)
(br 116
(k 8 14 0x5fc67aba5d40e15fd5d2bc6a44c8b515a2bad8aca0a0952708a08b122458d8f031eed95d175bd02741bcad0ad7059d2a457485384e705b9ce2e4574af3a615e214e15cc57439c1c175c810f25797608b102d68dd2ba42acab48608f0b1e057ae6deb8219d705930c69a563c27459491182e0839c9b1932bd992ec2b4abade1732745c84eb321a5594ab97f05d8b7172d2ae648abaac8c79570c59c244c2d4af5cd7108b05f2ac2dc830559162ca4195a0cf2b424cbb1632c419e5d867962d382ecad5945fc2a4429565a93604099e24c5b8fa1bc2ecaeaca2d4af03d09d19b2d55d05695642833ce70dd2c4a938549)
(br 71
(k 8 12 0xf505690a2a4e10568b4aea618329a52ac346619772dccd0af09d26ce50e70e524c0b7335870ad5f5b90c331c1c23d4390b49ea558e716ebbb5e0e7274b1858d652fadc86198e1ce2d2395fd0d9b3edd87296958d776740de39db31490e139d771652ae2925585a9ce4d834a524ab1ce4db3aad81c2ac9562dc5745648d1bd1c2b481825d84d8af2143dccd564ab0708f19eeb496e7a85481c2b4b3aae9ce1ca33265472ab20bb19a7a8f9b4a19acc87aabab4aca55d8b)
(br 62
(br 197
(k 7 11 0x810ceb1eb18176335991d737ec7b3a2eada83d40a7334f9215db0855bdc15941d363d9d2ea0e71eaceaba0d55746743d5992b5655040a72dc8509b2ec29c08133cf515e4d99a1aa7155d0375c1057b82bb9930f772dc90bb09b15e66b320679ea2bc890335bf664c78d296f705651eeb4b3aac87a8b50f569d71)
(k 8 13 0x1ca7045485958f054a9ae09f23ba1c1534b1b5216576d8f2c41ead9834ae0aca8982c5db32a1ce3d5b326d5b05b8d576c2ca36cc306e9f22c51333e2b8ae8a931d731750e5366bb8489f113a2ee30da705919a1ba3355d0b73e4688ae06196e2bd5d31d7319933e2decd8de9bf31e37a6fd991bd33e5bdc15a57f5643deb4977068ad21a25d8a901e44c98e15ebb9aa3455d5fd410569ca1ba4d8688dd30c33c394b73345dc778bb31e1a2335a52ac36cc705b8db33455ce52754918f15e0d13bcc703395e39418ed29de558204a91767381ea394ad20c1ea394ad26ccf0dd1932ec375712dc594264394ad5f419a58aea1752445d5c905c9763359956408333ddb06aa2667c570cf08522c4998eb4832d131e367d715cdaf))
(k 6 9 0x9918f214172458cd9367a83d4b714e6e8b2971026c559ea39d330ae9162ba4db36acb9a1560bb22c950e729c2bacd8e526c235410558891367a8175bd15d594e75a59d))))))
(br 187
(br 166
(k 7 10 0x5e411ed98c8952695411b106dad215ebcae6ae831ad9a82ad86d85b8db2a459c8f8cd30c724b88ceab2aeac631e11ebe8be9590bb3025a5b317d2bad18ac88f1d2ad9561792d2be82bc4792a2ba63ab26181caaeaf207090abc8c88911568f90219a1aa7388f9ba395b90b904a972738548bb2bce92dd33)
(br 160
(k 7 12 0x36c6184a9650f43d45a8488da16e36cd12142d45a46d05b9eacc8d12ec2deb495209d3e4234d10558cf1b6b3b26030d6919eac8db59c5655b2ec1a51bc384db59c59d792a59d0bb18f5bc6c4c98c359463d6304db3aadb1a1660da738d09ea051b8e6c4b7b1656dcd0d13762d23a4b70e736c23c74837a27569122b39aa345596755d)
(k 8 16 0x7f19e2d25e4f196e36c2dc6db2610236c3665b96a0d12dc6d986668d7830daf6846daba31a65464d810e517d2ba4c8c98cd2ba1b663d9d2357959c6745d58156c3467a86dac61c4525750c8b62c7ade09110a32c3d43884ab3634ac595606694631cf530c6045d9ce06a8c13e4a490a1b323c5799a2ec6045d9ce0e53347496e0cd16f19a1ebee176335dd16f63cc36742145d83dc8f15e668e716e05799a518b7b1661aea9985bd7d31a173694b7963734b28c69816cc1b62acd164cbf875c72b961cab398f675790cf09930c64cab09919e3a4b70e68b1b325b8cc9562e612a665a70689662dc33c5b8890e9384af6743d7dc19e3a4b707a9aa0f5354850f5334ab18638839cd1091264605c50b93a5dd57559)))
(br 199
(k 8 13 0x16935e47c1ba7cace3da3027382cc83146366559b62aedf9a20b730c74b4604aace604f91d22ea2c65cdb1524176335732de5d439e76ccd2decead2ca8c08cd0db19e1b6c0aaebc8ab8b98b9b4e6042bcbb05d8af59c3d48fade61a6631a6045d862d5719e5385b8bb08539cd105d92214e47c5799a61b2a18159c302335c3316ab8618f90cf11d6f5e5591132b62265c45c4a958c16967573054ac68f83357159cc30618e18cd1ab2a5c91a360557033cbb76d675e54d015e5caceb8858da90b1b3ab4afe015ec5b3ab497158cad86758b0b1ae2d2ace548316679a559c3a55b2ec58c3d4c316913ad698d5bd41)
(k 8 12 0xb395b0ad31ab28a08b19675e559165604664b895b2ce548579db2b6167282cc830cc11aa2385c89b32d5906186a95eb3aca5d830d591a11795f4a685e4ceb66685410ad1812142e4c585c9865d8758c35755959c5645649317918d505930b8a9a548264c317924c2dc38e5ccb924c2e65c986ac8b8b42aeac607c8e724427448986ca8b78605b359d790d5042972172b39ceae859ddd15d2cc2cc6185b8b35756315d0853342cc56acebcaca1860c8ae65c5635754d36da7026c856fcd38d38ab87e1722ce55cc315c8f0ad93623c30c9331c0b31fc4790a2de8f96e2e21335c4bc9522b6c0836cb91791d2c689b5745c4bc8adb022e6aeaca14d5ccb397104f2e2c083ee70cb955d5d564e702e55d5648f8e91791412a46682cd651732542fa57b8655d5d59c5345a83d5135055b17d0a75642d4a083194e3425648b62c59c0668fa5188b3d55930d6f33d9b))))
(br 210
(br 181
(br 116
(k 8 12 0x2dcad03f96f2acb55947702b5652ac8505688f2d422cc10cab0e5fcb739c0e72924e96e14918e4e9560da12a31c9d177374a9039ca903f8de4896e33cad0498a21b40e24a93a1222a4ad2d4e114d1792b456c2c25a86f6358f02a4be8fa16a384ad39d810bb19e0ad354930e10e60e65d869c870511cc9339d730d52ee39c2a45e49d3845c4bc96aab9721522ac55c19e568b5182b28ee1320fa678b29564285a86eb0250419e56aca49805b2047d2a41f44987300771f481245652b4bb09d15a5c810e4a8ad952bf86f0960fa152569265a9ce4d82a4e10852d42441ba449760ad204449525b8a494d1592d263ca493a558b89610896c42d4493020e75c45fd412a58d07d19d2741525fcb70a939cad5e42645681025d8ad1f42ec992445fc3f83e8ad24cb5594af)
(br 179
(k 8 14 0x3025659d0c6972bc8c08b9025b8205c122ca302c686686698d23db5060ab26059d7ac31c2f299aeed79ea0ad24c2e4f51961771cc548bb98f02e0916506319d1fd592c260411a3359d1640de2a49323deb0f935a59430263d335ddaf38419a15a1bca93845d863c152468b974c31d333849315d19a17215abc9523a62ba2a53324c30447824d7f2bcbb3d4c30ab97237415a448534ae90a5c815abcbce634a93840ab254f90c6ae2564890ab0ae9022f9727a99e1562b462c89aae0b92ed730ab9722b4770731ee132708b987098774cc324cdb0489aa3041aa344609562c823c6596a3042acd13e42bc1dc930b556c5742bc854cc2b4bb26415ac083d470996344384d79952b5792a4684c697f3325841c323c23caf635b504689d2545e4398cb1f4332658549c2569062ee585af0164956342bc5dd994cd732e4e7)
(br 188
(k 8 13 0x19d067b66ad8604b932a688b98b2afa36a2c67ab1a11a33d9d3e42e67c8b29a2d182e6e6ab6595c10cd0708cd7cd733020f92a44e85491a099b5eed932ceb32302524292708f518633c475bc2d4608cc9930cc9f2e69af3824681f57d059634b91af6545ccd188991a09d23c2ece70a924cb907395aca98615a165332eb91a0cd15256b2a17718d68cb8b662fa335992e4db05a8cd204608a90669022a43dcb91f4cf55c0e72b57d03e48569ccd0d1b1ac0868d635946ccf98c6b4637e37eed870d6369d996757f)
(br 197
(k 8 13 0x2b263411e26cf707d33cc0aae1613027c86e85389b3dc1c136af0922604e15643bc7045bc8f3856959418f6656503348933c5c8c689211a2e4704d099acc8334b919e60ab216363c558f39b568463caeade2de37ac78165d75fd655a43e46b565604f517f1635a44cc4b0de1363d45d9561ea07c9c2224dd4ccb702d4f9081224f517f384cf0ac9122d414e2ecf51deb28fa10e5dc4ccab16e4795e0ad2ca181264478cd9811658d734635730730608d6c687c8d5182b29761f21f4cf0b4aba09d385594cce7)
(br 206
(k 8 14 0xc398f1871692b2c7a265dc0f91a22edbd0cf6658f17760435e64d770ac8f395b7245763d695cc604bb8305b50b7bc2cdb1e1ce5a4d12ba06688d6d56566561061ba634ec097d073b363a61ef74dd7595875245746a565079d6576c5dc39c382f9acaedb7e0af1ce6185b9a2d7ad26042b6595db2c6a4afe1ce5f4c38c78acb022ee1f25658f5a5730990a93025f4f95fc2d42d43e46e47cbe62eeac99a448249323ae2eeb085a5f30335991aac7ab2b981a2a08669f2b48d98d9baea4afe48aca16533461830cf9584352b49815fd6f0505c35fc1ee5d85496acf9130568bb2dec7ab219f604ab8b49495fdb30c09f22c260599181332acaeead8fa2fa1c2235870bb9132b43049b039d492b421c5b99af68c3959292eb85dd59234b4ab630e7b461cbb860bda469695848f)
(k 7 10 0x1652de3342fab7b46073a2667c55c73aee3e85dc559de18167cbb9c230e67cbb9ce56ab619a374be9870f50f930d7f0dd1ceb98332bbab218f5a57f0b495a6c5490dd5856505b9f259461cc30cfa926057f2c2b78b28334f92ca558c398639c61cc083e94d5956123daf))))))
(br 187
(k 8 13 0x6d94630cb78384d11615c40812dcd116f30d692242ac584810911826183e86757d0f52dccd2d4f905f4ab0eb15e5b96a7483053d0d137435e59d990b53a58115d049182beaf24c8b39651672cac98738b398b1bc2dec59612dc39cdb5742a41331eed9ac634666c558cc8a92cad9ab65b8b386886a8d1245650d139cdb6743a43e4d117112456cae952c6a820375612448133e03846895a4882ed5b2759d18f6354102e4d1092e4866b020e22641726d99f344c15e40d12259d33216f64d6917333a33ac986791f2dec5922ae85b8ab0e90bb6649d0891a2668708af0579d25b8c30e139c910749222e6604850f932c10a5c99b11f62cab021ccd3d4c308d09113a5c9ced3a66ac87c8adb022d25646346f132ae87385d8e756c2ca3222ecab6cd67504181384770af1967c8749222e2336b48d1b221c23a465ab6558176c7ab269c3855b0549d2c89ce9984a8a90b70c8a66ac95e0a9384e730d4d)
(br 199
(k 8 14 0x5247c96a34e1f213d24cb18fcb0e749692141362bd872ece70f9332122a4816e429c21462accd344db0bb0c0ade2ecb50b70db47ccd0bb3545bcab30c17d6755b19d5bc674c8aae0f1870b36b990a1762e65bc91163334c30669ea24c2e6429ced3a661812b4538568e73445bc30cdd27a488214e70bb30c9d0619aa14e30d61335955642c2b482feb4b5a568595870548488a92b43a49d5a57f67413ab795b1c90e9352b2afec6a820e111f1665c85c9762d254ae6302ad82e40e76d5ab2a5670b49aa0e15a4b90b49725d833ac89d216339ce12a57f5043024c87485cc56d81214489721d2171302749c2549cec385481ba99ae63e8b1a3e06f2a56730d4d)
(br 205
(k 8 11 0x8d2641464283351f1b32148d34423c4998615757424cc35343342443546090a4c811ec5a3e0872044790a6884d89330d6515b2ce2b659ca92de0ad0e1344855954114d2821792d470c3d5135057f0a48d39ea899812823166043a4ac8db44d655bc30c565c30c3605570b9ac270c152a088b15930c630b29b60fa30d5944d6733c2e62f2b3957214122ababa18d07496a9e87495a428488b557565061c91574354574c3972428ad85fd735a42fab99675c4a9534e7)
(k 8 10 0x5e4bf8bfab61792b56713f1b52f2b399304e88565431a42af2abab20d513d0c3a7a2347f264b501b4992d46097631a0e92d53d0a09d25690ab28525b302e49331630d595cc14d24c99b0e29a049a8254b56bfac629a2ca408675791b3594634bfa9a498d594d5f42e43acb195a33a2f2beb661721724e85d95a618c08e99336bc2b44eb2255ab2b38604c695d07c8e76cd7959c0953e46aae647d6f167073ac6c395d5345cc2b5630ac97958c2ba59aceee86185d83586d214992fd6536da7)))))
(br 217
(br 93
(br 181
(k 8 14 0x730851ce438ab93a2d226c18c4a96e7a8558e72fe1a95a4b9843a92b283d4a6aca2fe0bf9ea5b8e60ccaee7a956adb3a1ce5dc199564b48bab027aacac58fa04993a778345691650ad1772ac5b99ae09ea1495dcab855ccd6755b0c69773d4664c3aca1b6abb164784e8a699e099634b295e2e62ae2d4d4ab65c9d20569ea5356502740eece9eabbb3264d591a15c41ce3b6bb8876ec374704ceaee7ab02b38df8cd08737e6182e6be98d2e4469ce1ee3a4c599e37207718c23c28256ca917cb90b50a930ccf72c67da318131a31a14d6359f18b64c6d1bd2a431adcbe6e08b98a49656f45a4d3973674c68a484e86787aee8bf1ff1577255b5f5995dc0cf674dcafa33a5945cd776643d4668acb3ac998159c18d2ce7c8d176c34e2ee77ddb5f476d69524b28ce854a9a5a5815fd79)
(k 8 12 0x30253464cedacabcace08521c21c992821ea26c5a99e0565651f42b27a8ef5e55707a8be1263d4870569ba57ace61b1e18631e2fa302ceace9982e23c9aa17230cc15e416264c5d464d790a9674d695ab3833ab398f64c35a5698d5fd5b50430e76dfb2e62f21622d49b56c61cbcaae17d1822f2264d56e4264af0ad30d67594e70ccaf264c1326db020ce8bf31eed9935e5670a49a22fe3b6ceaf2ad836d7907496e9985498f16e36cc353410e14d2ac810c336c2ac6d99d64d6705c9562fee4ab6a08ad86d88129216e2ce559a230255c55d8f30d7905a4cc993675675040724485d1d205d10607e29a5d58f21c224af3d4c316e0f53024a81fc43972d397539d3356577))
(br 102
(br 181
(k 8 12 0x1565a93314e42830c55a667a830c9b13a0e129c6d8c307a982133274d504ebba1a2ad8bf67577060b021ee564c6b3abf8b2bc82ac870ab674524c08b4b3abf857b16061cf75d54917f2b25259d0da8e23325a4c09eac5aca0c09695fc60466d595dcab17f2ee5bab610e13667829ac097d69cacafe1c15f4ce8a68d577419e728e2336674cf99956d775e47d0f714e0ccaee61cf714eb283d4ab16e998594850ab3d43d53315729d8b0c310e0db6fc55cf70558c33d5335dd790770b52cabb85c8d155d5b23c5cc326ac82bc8f6046d8c35dc56c394604f54cc870235792d42a4c333d67)
(k 8 12 0xc0847ad22f2302dc96e29c2ee1ea47d8f1745b8db30c55cb382cc1e4812d426c3e45d16e61b1e0f723e56c8115b2ac2f256cab08f1796646055b2dcb502e99e61aee1f22b4558c336d6501db1fd5b2ac1ee428ad1566d9a20d12d21f2c09ea33a5a4ba9ca0d163476d811fc4e8ba9b92dd330db14e2f267821d670449a2bba6661ab214e20423ce10b5047ab2539aa0875e46557d03c9815e5591812fa1664096a678728a909d1362ca6345d5f41ea4787d0479ea5a84387a91e6890231e18163d7908f302674baa661ea0ad1fc81345592ac5e4e19810538f53e454853896be87a8604a73bc68ab261856821c9106723c7c96623e558c336d53))
(br 84
(br 181
(k 8 13 0x15b33e61d490bfa6607ab3abfab6b48674b718d0b16655b19e0c6ab6e59495fc12633cf9b3a09319eceb32b3af22922fa2aead91e1690bf9575f54956ce931633e1492c53309b33c33ebeafe0a98f51d22b57d664ca85cdbf635575e5c90d79675e4634b51af6fc2aec5873af253829c5f4ce8fabc99e2ae674c68bcafaadb261621132c55b07d0e716e4794e14d15a478ed95730e7492606e9269982ef02af2a6833d8d56d9f13f2fa1d26e82bc499d219f81579535c90dd0374934cd7d59d81)
(br 166
(k 7 11 0xbb98d0c78c7b1a19ecfab611e56c23c9319eb3af20935e429c499ea32d690a997f4ccb485dd9111f5fd4107a83cae6a98c78e097732263dab0cf1b6cfab62ee63454c899c363d575e5c913f0b4af26ec5e4c38cead2c8aa630e19d31ac8863cf97257955c2c4498c791631e5dd3356d81)
(k 8 13 0x356ad8c38e8b4e6c461c0fa2b4e76c57d0dc8f569cd8b1a32263c63c5d06193611e4684795a498498cf36d9d5e45f4b98beb1e5dc6e4678f52fa5ccbb873899956c7b3ab485fc745c55e49e874855c932b4b8b1a11f5dc23eb1afe07a93a1f418c3e95abcaaebeb920bf98f56c2b4935e433c56c6790208d08f2b57924cb50be90215a49849ae25a4a71a2c98c88568f90da2ce55d915f423e3a8a70be8ea2d253b1e2e8ad8cf36c1b62b65a5bb08fafab395a32259cdd17107a96ab3a7a49b0216715b1d2c9af215b196bf8adb260e756c59d1f0e724c39c8f89364d7967417924d63039c932b45dcc79936755b63541)))
(br 192
(k 8 13 0x539ba4c84a87d2e40b72642dd6b03b932a99ba588b48a4b8216e3895a1672ca7388f8e78d156d7705e4935fcb39871877dc56c3451f5dd5313f30e2f2df8c383888b0faf3861d7f6fc9307d11e5381f4659722ee4dab6b59ca2ca38431655c7a9c2ce8619ba0e961cb39774f454c2e6adad630d4d24459cbb83a44ca7a2b462cb388faee61d7d54c2b61b57d04c8e12ac594b718656ad65a824c525e90a711636ce10e9594524748a49eab58b48f50d15e470470aa61a2acb3a1597a47046d1a2c695a0b89d2b285a8999873045645a8b93d5534f436c678264f918f594b73742a61660cf8fa7782e8b33d5793e4b90ac97947c2b48f38447cdd53485)
(k 8 11 0x7396b05657d31a73aae3225e4b38b588707139d5724c156a996b0db1ceab8ab96b026cc6af2ab9ce538ab8b287ab0e2f2abaa65ac936fc18d2fab29ce19d5dcb29b60a75f4264689b6047baebc8bcb7e17969ca724d5347c1796fc5247a90ebf8b39575ad5b0204a71a2b8868ad210229c688274f91a2ce85386db863458d5e42925a4a709915329d870b71b66886886899d2b5795945fc5395b1690a73459519d0d1635795643445a47c8bf9756b49d1cd36212a4eb1a04898d1b5c11696b411e2e4e7344ad5045e4b38cd98729cdf82b57914e2f23e99e1575e55b5ac85)))))
(br 224
(br 181
(br 197
(br 87
(k 7 11 0x3febbb262cac38224cd18159c18130c634e759c2b2ffaeeaea6611e31e1bc6b05746b70c574c339ca70b70688a93d43d4ab074952204e716e39823c3905c9ea558b722411a39d57594bb0cfb1e16563de71bf5dc634c999f0448812ede759c6046057955ccf)
(k 8 16 0x32a674b28c68f3acac0830c472cabc8bc83297e2b42b46342d79c634326bbaf2e685bcc097936c67aae0e90e119a2d23a5811c5e71bd0dd6058f0cd5e56521408d13a5a9c239a67c67c99b3213613326cc706087126c2a49921c2345c8bb04697622c9906d2b48f15731e0d68984488f3e4a70e429c26c56b0209b4cc539522ee55d6f1bc26c1f4a712cc30c7b323025bd651690e1afe6658131e182b28ca07b93326c8702b46b0fcc71990f1adeb291ed78bf99917231a31ebcaa634213aae87b99aac8489592f260565734ab0204ad2ac2dec795705aaf22de335651f4a70408c115a3587d26ccf18d2de326182cc9791775bd591e331e5dc5cd871e35bd652dcf507d15a64c2dc5aaba2ce0fa162634ad60459c1a2a0aeeaea6602d79cbf83e8ad2ba2a4c315d70ca718117906f634a90f5574cf05c8e631a08b2b5672ae5a8204ad0ad5cd652ece7))
(br 187
(br 188
(k 7 12 0x1db1413b65496f17364c157595b1169362428d50f530466467ceda6631e6045bdd3326cd8c999f6e423430c9d5cdcd33455c1656c5db66c63c76ccdae6cf839acdbb62e6cfb02a681736bd9976c665570cdb9ab78578ab8679d35259964d7d0e99db81467ccd9b97cc66ccf8cf88ee68cd8b9b3e0bb19ec9ace55caf2fe6658d)
(k 8 14 0x1b130e16568d6f1991761ca43a66302292186c0a66bf82bc439ea39c61d655cc524ae96f1862bc156688b50c71567087398618f5ccbf95e2f815c55b1e31e10d5b07b9bf16963de3266bf9362d2604f518f05658f7356f0334ab63d651692b230e565655cc6c42d2eb9a737e67d335fc2ac6d8b730215a2ad5918f29a1bc2b4db26d5b1f59d0ab1ce13a63d9d0c7b9ab785bd8f594504ac8ae981594ccab60bb326c7ae63e61b1524302595b1182738dd8deb1e42bb667d7f3a42def186689d0b53d53305f42d5753d4b2aded1866839d331dd3a65bdfd274685bb67433e66d490cf99b7f4385bb2ae16e73b9a1ce1ce4eb323b65356556c8f0ccaba099b3e64d9d0c1326ccab231e372664f560567))
(br 207
(k 8 14 0x1870e19ceb98c0afe05699ea4ade2fe5245fd6f063c9b32c67815a2d4559ca4d9ce29239cdb0dd24d5b67439c2ac2acc0ade3ae39c79da1266c3a92478558558cf1813856f1491336057f0a69626e4534375716357307ca92193604b99260ad3845fc4996a73ab6748504e93261736f4ed8578d188e1eeed97607bb3644ce1b9ac0a9a0b9bce804470cd8ca0e926cad56d8d0ccbba2b2e68b99991641864d89d11ccd18d0cda92e6ade19a29ac0afebc8ba8bfab2173372f68c6b26b8863d8d14d0ccae66e58d76c79c2ec2a4cf2bd935e41f53d4c30dd31a7c86355d18d2b4e760567)
(br 247
(k 8 12 0x2f2b79670bc98159daf07d16967466ceb8857ec3366694d6e4292b78b3b026eb1e2f22aee483d456c7ab0e5b8b38b29ca558bc8d136ccd1875745f436d8715756cbcade898778dd18f3845e5570c391e1870b4b0eb28fab98674cc9656056718f3365945f466b32bc9ea09915ace8ab91e05daca3eae629a55d790ce8bcb321bab2b02b39266182ad8f18161c61c47b4259461c61dc3187595730bb18f2ac2ea575a133d670ab0ccb92605c318159c63d575e4af)
(br 237
(br 97
(k 7 13 0x17933a708cd97903eae6181534c699918d6f57963c1991f57361c3746384db5e1650fc6358f5e57f05490e10e5d8cf59cf50594bb5cc604594bb5e43445742c87d6742ed795fc11e538bb61c664678bb59ce705d9812ca3e8c0af20deaf2548b282baf25db1e0c7ba6a497361c19e1ea479762f25486e87115a0dd8159c93)
(br 77
(k 7 12 0x1813a55b1b10bb0708f7734b2b02a68558db2b266866c47332c6af2c78d7847b4218f2ac33a4e98f39d5b61c2d499875dbf04cd6975d9b78ce182ca4cc233c6df86693366c3aeadb861562b244cf1acad78fa1533c6708ce8c7981634e70ab2b6a48f1aca7482b6eb8d7a66119c35e57f)
(k 8 13 0x60431a605791935256f0b284ca921e77243345dab2b987a8face8214549ba2e65c9d20b1604214cd06514d3d58d5e58f1491de3843d47d08917e2e6604b93a45f45359b19b4cd791af342674c685f4999736fc54daf18c6646fd9d1d2f18ce97d18d63c39d9570de70548a499a1ea3eb3a31abc85c9d2ebafe19956464c5cc7ab1abc8a997f0e72a6cc8d7acac0ace2b635e11d791e733266c66467b5eb3863423bce16ae687b455b02b28bc8bcb1a64c66d6f6f4337038c096f595e10c08cd2dd9963c39c56cb70e68c7aca558e71a46059561c21c1ac3986385378c214658f518cb7036d9b19d2d25f40b824336336ce8fa3a5cd0cb6bcab5fd13)))
(k 7 11 0xcd5e5810668adb0255bfe18f6bd6704d9ea33a3a407d26daf3d4ab1811d25bafe35e36c61aae15b5a4a48479676a41496ed5b0b9ae2dfaba1d259cb282dc5ab7663d5b6058708f13259cc68c68be8db55c33d675e41492758708914977c224ab63c6fc11e5a9ceabab6c9833c479ea0ad2ca558cf39433ce90e92aead8b285a4ac9567aafe2fa1f33cedd9d33d42397f5e56f))))))
(br 169
(br 172
(k 7 11 0x2f2c78e697f0d3b1e6747970c122ca99d23c654be856b3a10e409a217d5e4a083d56f0db1ce429a2c981864c860861932539ba0da2f2a48339a256b0217209b30c599321812645c90a18633a30cd10ab3545c9221aa0bc8f2429362de5a46fd993a49d5741ea598ab0e107b8e1734ab4cc3726a85999e17f26c1727a9665594e1770ad2cc21ca336c2ee7a956688c08f91773445dc595b919e3491f30ccd)
(br 190
(br 192
(k 7 12 0x4c8ad18211e668548cd384724dcb2230e096bb96a06daee126c389e15a2d47307730e5488e0e15dc38a5aaea16a385870b41165585a58f26c10e239320993442a44c89b30cdb0adb0e0876ad6724de70d5ace55cbaaca0dd19a1a236cad1e416ac99751b40da5683e4b53a47d063d5b64c1f4164dd7342d436c1b4932a4ad26599)
(k 8 14 0x15b030cad0568993d4b50f5724795bc195665750db2b4cd07488f2d4998deb2a19356cb7b0e548ad9873320d111cbfade1720fa5a83e86a9ea4eaba35655c1f41a4ad6c46bc3b6d79a35341dc29a2d601725ab16761c470c129a0e7805875fc1d23d49d0fa0931ccad664a909d11e0c336dc306d95a304d1335790b79b12d46085bdab30e548b78c9952182356326c395216bce1d6173173322cd9861ce75aae1d26c4334c161dcd0c58eb5e40f521dc71d6b7afeb886f5db070952d58b785e4932a5af16f16729a64ca907a9121865bdbd0c5b62344e10b5e70cd2ba64d9905bcc3b3a5d4cd59569))
(k 8 13 0x66cbf9871670e771c39ceb64c1f41b41dcca952568999871866eb022ae2f2c38749795fd5d0e69720851aa598b89810c0af2bf9992e47d0644b939d4105986eabac0873a821c215ac084e87091a0731b45495ac685c8d51c2aeaf24c82b4930479811795bcad0bc91f5bca30c0922654a96e439c61cbf9260ad3851f26cc30708b362c5e43342b4e147c7385485691e2cc8519c3344c8b785dc8f334ad05dc8f2b45990a409a26d85fca4aea31abc96918d1b1023873bb6d5a9a04995a5a81b49929a36ce1635790de9ce37a1cea6bce15b674c9b32b49520873445245583c96a10e6890266861cb9aea5043ce33ab2b5ab49790b29ea3ac1792fc5990e408c61655a4bc9a2b7829ccf0a930c33c29a549862b8664ad2e429a5487a90a558a682ac6b61c19a339a22de5247391f30cdb06e90e4f471c4d85c9d6428cd94d2d21ba4f5672a4936058f)))
(br 187
(k 8 14 0x6ad793b66686d8d8b362fead957574744bc8bc99b2b62ad8f1575f58119d03a6c7a92ce99166cc58525d11751495f4f50f92d235a674baa92c7b46b7864d672b60db326b395b67456d8d19d1651ce6d8674b7b1656cb7575410bb0bb2ac0ada6655b023786ad6516531a6ade315d1522f2b2ae633e31aa08734bfb3e6ad7956c6046197955cdb0c6bb655c7bc66861976d58999ab5a413356dcd6057d17928211e7c4428738ae95e749b94ccb75345bcad8d085cdbf2fc5d85d9ce33c5ccc30e7aca19b64da159c33ac5adeae863cc09a766c69cabae639e3e4e483c9812bcbfb26bc8ce8ae96f78c2ec679792dec9a82332302332d38c08c095eceb362ea6645d4af62c664c599b06b6045d9ce0cdb9a665a716f302dc8664b915e7496e3221cd5e4c8b4e16f302e68af6745bccc9a70895d58b19f33a15e7c8c75ccc34cd59)
(br 199
(k 8 13 0x5fcde95a1b62ac64d7f6741932b58d5e45e42de2ecad0850e90bb5a4ad5d5ad17f342326bab3ab3847c66c28cf9214d12823020369492b44709b32cbb39c2de22d790b396f2b54133c2d2112ba857ace55ccd02b42bca0912c5ace33a5d4b3ae65d87a91f0ef19d3c25d4f523e23ade61ab230e2fead86da7e55c56cb38b3b621676acc6afeed81ea7c96a08521cdb1590db59cc33341d25e4cd836da362d572ce56c69c2ce61bc60644db62d572b6d18ca2b655b021492d4a08758d197550476c674abb1644cd136c2b2ab8668b52ae16a5b9ea16e8f986b7aca16715955cc30c30226d5af2ab833e739135e55b7241131cf30d335cc1ab39d7956c504bcaceed95215e24cad8b395b5042ae156adb920ab56c21d6776d791590e4af2ab8b9ace6197606daf2ab81cae68b2b222267dd9b5e55b6054d)
(k 8 12 0x61ab2b98574c9ab22b2cc8d5afe356b2ace11f0f9214c98d1885075ae659acab785cd9517f5e4a68c5856ae6b2ace6d8574bcb422ae22630d6f5f45fc24d670d0acab7a822fe19a126386beabab385f4c3302aba9a0668b9972aeace0b95755703359d62cbc86555770cc08538c344d6f5642aec08bcaba2bad08ed8abb02136aeafa2e656cb70beae66056519d09e90ac08ab8b385caae428ab936aeab27382156f2f22de5e4990bfade6187382b4cd47c5e45bcabb9a15d5e57f214d10bc9322fe55cc353455c10ad3ade15d264156899a25984c8c35345fc575675e565030c67ace5496f16f5954136d9b)))))
(br 231
(br 119
(k 7 11 0x1af356b98c08dc8f75658b0b9b3a2ba6057902e55d1c56046f1ce6db0e0c3316eb82e6df9815642e6595bf36c6f053bce73afea981d6bc98b54c292674bcaa6c9804d8fa539ea2bcc333456c30cc0824c6dae673a9a1bd5a41ce2e8ad9732d4d3af2a9952c783dc5642a58f0c0b1ea9ab6558d598617250410abc8cd34439cc336d77)
(k 8 13 0x33eb18534acbb6b38126c3ac629a5956736c59416ee29595cc5945755955c2b25059f1591d2ab99e2e608526468ab618633d5736d9b15b19d59c5a5651412f2ac837565179535810bcab633ab384fc6fd9d5a439d7905cd9d5a43a5712f2e48c88abaf2c0a9a54847c579861b630d650cf0af30d593358f15d0ab2043358f16e1a215ac08558c33345e55d36c2dc678cb39264c0e9674b757541073a661791d299b8a1411792648536c39c30ccd1796058f53410aa08df9a204c8852b57960419f15e558c34cccd074a925e42dc2ac2bc3d7dc724cca8216e36c6197eceabaacaee1561464282f242902568c58c0b4e15d7ed7726417e26c3348f47c5749330c29c39c5e4991a24281a24295ac0835ec6afe2ee5fd9d19d5e55d0688a72ac6199aac8ac9692015e4634264569ba53581062d9d5a46fcc58738d17242acdfb26bc81326d8933745e54d604a908f97e15215a5a99e2d21792ad5929ccd63d53))
(br 169
(k 8 11 0xa48a491e2e656ca08b9b4e0f9604b51410932c4eb0d4ab616b6057f2924d9d214e2c4524c31b62d2548b4b262fa334dd8ac9ea0b9b4e54a9ac0b3a029cf51b666ab22ca37a594e75a42aebe8abb760f930c559ea1a95f58f6058b0d198629c62cf70b287b9bf69cdb0df8e72a4326e6baebeb0e37e37e2ba604f77343dd995dc2925946a8db1866683a42eb321ea23952c78618db0ad9ce1ce5387a9a2c995d0d10c315d1fb62ca709b2eead9ce549815fd79)
(k 8 12 0x534be95958c2cab19b618b1b630cad9762ae36ccd0b917615b5e4a91b633a5e4c35343a44e8d10c33042c66199aacb1e3560b90b93dd7936c6185a8db04797661aae141302574db05d8c3b02ce8b2b4655ab6bb8bb9ed0a92342ec53afe0932a462ca71612f25a82c649af26597217207d2a4e50b916215233e498b12d4e926c1f4574d116a2ba2ed652bc126334a90b91824d9b61735fca48668bb5945848f16929216ac083049d14923cbb152ce82a4738af4cc3d44496529c3042742e4f523cbb62c1825d8a499a0712d43345d2a57930c59464c2e55d21416a738c582e4770b923d773d429c479860d1224af2ec24c524bb17f31e17f70c9b14d0b537e5059d2f2cf97756ca92ad6b)))))))
(br 119
(br 169
(br 217
(k 8 14 0x14a61c7327c5fc7b33429427cb501cca129ce12fc56c1da668504930fe549721060fe769820a12b603caf23395b0fe54852ca9504b90c0ab660936085304284ad9525f9b619d52c2f2c9b7e2967b8605db56c1ee5d4549811cc1ca31ca70c11fc37abc875d796455b64d7f01f75e55b64c4363c1490d13d4f113d2f2c08e61261260935e47f6fd9361cab050a9229226cf10a16041424d8788cd21c3c45a4a919d8f066af219a2ea439ea0c3a921f98f2857f18707d11eab8c583caf219a6a8ab91e7a8788a939c3c4384a91732fe55c6e408910cbf19d8f334a129c31c0c75ac3c9aa7886d87318e1ce136338c7284a924cc3)
(br 238
(br 199
(k 7 11 0x1a25486657d0bf0594b1284c35d4cd0f10c318d266ba8c58a1304cd5645cc748618c9aca1a2adb3a19a6758b5a436c36c2dad632a2acd10e572421c6d8c30eb1863184ccc35ac1466d9a2668204b599a1462acd13c41b628c36c9b76c1b668a765dc75b26bc86d81b6335e5292c39420c35347685d46098636ccd5e45a479d7d62d81)
(k 8 14 0x18b19552464c3dd8b604332b58b996b68c372d186d9eec59935e44f41a2558d39a336d7905a9d92d6bc85593b055af2a49ca19d2763d5793041726d8cd06895672836d793047f6fc0c728c3845acd52ac10a5c8c136d793dc1ce5cd6907aae6c0836cd10ca99d334c0986a4b56146332d19cf06d9a2504bab56adaee13b6341f4182dfb5e1a7352c6b1618e748b58609a2ceab21d26bc35eba8e96642fae89636754907baee0e9635736043043447baee276152cea821592d61563f8936fc5ad336bc754b29e51a9362292cc8b28fae686a833487304f50b18ea0d12d4548fa16a2fc2a4a72759d5f5795fc5747a8ce82d8b597d1b627ded3345f4f152439c6747886d99aa48b58db5cd690c30c98adb32bb9da352674362e6baebe8344cd1a75746fd9336d790ce9ea0ed0db3a5c55e46a41db6fda95fc34ee2af2a683d56b6b43d43e5c50e93165257d5d43d53d60587))
(br 231
(k 8 13 0xbc9af0db186d5ae60b9b2a6e5791b96058b18d13a534eb8688eb15b1935e4ab186ac8a495b069cd15e4282bcb7e56cab0bcb56619da19d6ec274608305791fdbf0689415e4f705498130c2a4bf1791fc504519eed58d5ab66daee0db0399264ccc31411bdd70ab0cc9eaa08c68acb3a3a5736fc2c6618a739c15636c7f19956c2acf75dd7f0c318117175ca514910a24c604cc8ae9af5e4c302ee5c5492cabcb261eaae8a69c5604ab3b45e4499bf1791492d2f699a09317e30ca919aae8adb261ad5342eabcb8ac09b6c383b6e8af22ea5e5b90c15a42ca6e5792d2428ba93d1796e4b486d8519a242b020d69866a808d3d4a330c14ebc95b2acd13c42ac5a40f2e4af2604c30c09412e460828439cc0af2499866d8b498b0ad956bc9a2548c58eb09f0c593e689b62e62d2c5855c6904d8f220c7c9ea386604a15e4c33358f)
(br 109
(k 6 11 0xc095d28c2142755d3ac7241261e4ad6640ed24d8f61c4e9520c0b0e20ca92fc0a15bc4994d2a4c314d1361425181f4519a25680fa56b563565bca130ccd0cd08f2b45bcc30ad27a768428e76d4c1)
(k 8 17 0xb504784fab2294a73340d11a4294851265f8c398e518c398f1ab0d5b163597719d2d6c399a30eae85dc8f5bc68c5fdad16f0b53c42c4ac99ac78be9990511aaba81ee48548448b508916ab58bbab2669f230e1dad585f4b5afe15215921ccd63d330ac90e32247aded78a48d50d516f275ab0d12ae6c4292b795a15729cd561c19cb58d50dc96b1ac234c897923ccd304691991755243d41e47d5e41125bdc318f0bcaea5a8894cd6b06ad75524a519916f266baab215a30eb59593840cd5e56b16b564d52841e2608998a72a4709ce19930e5742b4a938455c664c398e3c4d524cc309109d30c56c326adafe2b624d870604ed61c7b89d384c709d95a16f1f40fa2b4b539d750c0b1a52c9d8f5304d11c330e1ee5fc5ad8757405a5fcf52cab7831d590b524d93354ab)))))
(br 181
(br 97
(br 188
(k 8 13 0x2c61422c5753342c43048d34436c689810ce975524cd6641161a25db7a664b195208d152634cd1da1722a54d0a91aa13a6bc5598219a74cab96f5d4f50deb6237aa68b78cd3540cb7d4b299aba8fa0e12dee181962bade458608b7aea1a2de8b50692aeb2976152564a4a6656b8208b55cdf8a71493023023eaa4afe9986086883d282bb9572edb308b08d2ca5d8334f904e9f260bc216f3c42deab9521e22a4af0c71762a49d16f17660b7a2c2176bb97f0b2976abb32266196b7ac6d28172304db0ccba66685d4cd2d42bc60957594bb0709261a233e2b8933c45d96f22c634ce832d753345d54d0cb1366e463a9299824c3e93369409336cad33ae48ce98d3c40b722ccb5bc16e4d8b896923ccd58d97)
(br 197
(k 8 13 0xb4ba645874dc329c5845dcabab21690f6e9b420cd1825cc66557564b4aca5d82bd690d11c263d594cc04e9eab49aa55c5bc334508af199384d3a66ac83056f0448b48ab63c9b9825dacae0831ee1ba60da5cc2ca56833446aca1595946d305d32ec574332c7ab2998c08f197731e7aaded28594c3875d5955cdf9761993d457a66d982bc548b95743e56505d9b675c3d473872c3169c334891c2998b2b6a19a69c2ee669121aa2c666aca3eab22ba31eb1ae22ca674384ff91e1aa2ca668fa1c2738449651651f4af5a597)
(br 80
(k 7 10 0x6d86d8baab25c5c10a90cc91a2eee0995564655816742e47c8acbba6cc266668b109b1aa63b52181574b295970416aae8a93025659d5fc19acc97719f31c6e46398d60430ee0ae2b98058916cb9e26582b4a936c18e278a9384266c38998caba6b185dc8d18f34abf8d08bb99956458d651759d19d1876042fe5bd63594ad063c4b704122fa96507d0f6165976557533549)
(br 71
(k 7 11 0x1761572765c8acb2add9d717527659455d712b2e087c9810385817046348d32aacb3a17d0e114ac395a13315e66aea0cd0b499a7aaead4834433ec399ad88654ccafa60438627873b7667d872b418e68870c69d33704595690bb2665799abab5e09d0ca9165a9c205daee31cad34458c58c690b118e176bb95e66b3aa482ca669765bc664c396f67561)
(k 8 11 0x5245d9bf0bf08d224334b2a92e9817549070a92bfa6611a6045dc5f933564a497f70430212dc111a52458d61057a66bfb4a17563c2b4bab0e176b296f0c39635bc63c6c42c4ad524c0a66bf82d2ee9b918e99ae62ea3545dc59575564b8832a5a5636c419ab28805ad5a45a57d2b419a588b1aee31d7552411619c37245c562785a8e70835dd9f5cd9702bccd61c2d2c3ae60af335371812d23446aafe16a335651872ea6956f0cd066b82655732fe1651635657f50426658deb06dba62ca32ddd18737aedae6b482c6bb8c7344196b48f909b2d4cd525976747d)))))
(br 109
(k 7 10 0x2de13acb86959d5841bf1a965d992ea66af20e914a1ee5c9760ed4ec2eca964c930bf0b285dccd1f4771771ecbb1970bc99a294bb20c0ed4ecbb24d7304d8b79972dccd0a51da608b29950668c126c334b765c830b903f97932ca924d63)
(br 85
(k 7 11 0x1af18d674635b569561072aee68c395bd17d3464dcc7b32bcb7e1a567c3041caa4861705775bc2d21824d8b4aeef981845dab21a231d4916904338431c9b06117657af2eb86bcf534a1961ca5d5495e59f65c17f4ec579aa15e6384ec5799727e0ae63d9f354639162ec19f10e4ecb50b61612d4af3542d43f99607d2bcc764c93)
(k 8 14 0x2d424d6509f8c115e5cc26c57a665b99a065c359069d8b29732665796e68849814ab989365c14ab1a66738b982ed972de4185cd9724cb70930589262c64d87289d294e7133133049b76cb96f58c0c67b8b19262d23e4a0a66bf849ab6126177565f35ccb76740b158c6f0d5181152709260bb1c1366999630409527091619758c9b04e87d65c64cb99dd07d65c2d44b67c15c3e9361992e2cbac6499ce09d384668af1631772c65485c8f52742743d9362c818d6307c9362de5fd634cc2bc1765791a3262ec3e53326c830b90c09ca4d9263e96ebc8b98830bc8de58c5fc0feb199365da70d515c930529160a5136cb8bb20c69c1792e45f67c0fe13d970aeb18b1936499ce13618c2deb185e59718f4cdd720c18e5c82821ece513c9b24cb7284cb))))
(br 187
(br 97
(k 8 14 0x2ba2ba4ed8b0c0aca2f2ab8b28bc9db73c5e5a51412a5636ac6645cdcf0c78fa4f45e5690b718e4d86853b07e3ac8f58c564ae82baac946b985657367c9d817919aac8db17c5746f28c31c9b05355d5648f58c4365c33e63c57b460ce9795659f30eb98d583e4bcac209b3565bad20e627c2c24e8c123cdb0af18268b460db27cdb84f8af67d734ec5d42b2e993a30411223cc127c5745295e36c74cd155cbb0cbaca1592843b4f532ec5819aba8c12d2b2b460a335a7a8d69960c720c564a49ab23d9758d6f)
(br 185
(k 7 11 0x3e9a25745843b54d2b2ad94608333a5e4f703eb3a0a6942274735e55b32c3441cc3d86356cbb1ce07317e668cb99d15d28456c2d44fafa1a2c7af26585a8ed0b532c1691f4bc96e689769d856c518519d25c82ecad99a0eeaf2ac9723e85184197e1462dccd051ab66083c8ac93a09f2f262c50972518608e92f241976768b495919d0f71f58b03048327c5486096528d79344db)
(k 8 13 0x3341b6cb9aa16f67439446af2688a596f3b4060ab257af22ec2b2bcb2e36cab96f5942bae08749792d21dab2876abadf8594689b61a239c6d976d586ac72af234a5f55d65d3b16f0f1ab62581755947d3446305daca0e15956f0638cb534b2ab65586582e44aab6a68568d119a3056536c36c1820ab305db5e41827a86095edf9a204fa96558ab8a136ced063057b2e0c739415e68982df8608e15bcab068aea304db5959328c2f2284cb15b39c16a66857549041b762d2564f76742de3987b9061595745ab3a5086ed5b1db3dcbe9cb15b6cd7932c3dcd286685a9a219d34466bc62585e4d118ca32dc64417217e54a821422fc6ac51982769d215215939e65cb717eae851851ba667cd16741723e8739973b432a548a33440cb674a95057936d63)))
(br 199
(br 157
(k 7 12 0xbc85e5610ce85db66bcab605d9f23557955c5a4b082f26596aad8b085daf2abb26498b08c08758e498122cc586a8e4b16d58458430f16ac334a70db2edc317f15ed1af2ab98639e66473c73d935e433273d795842ece485dc0eb486589b9761761965a86d9da49ab6b985a59d1423a406b5cf366a0ab665d9d1d2bf86b5695f563)
(k 8 13 0x564a6b3e99ab61331b35e5595cc24c24ca158ccb05d4bb1cf65d590bb59435ace9790a706328c7885db72aca662f212629c634bb0a72fdb31710cb8bb7ec5faf20dc8f9285710e0bea3b67caf2d1a9a1a328c564bb0f91b3564cd595571491462b2508d50cbab2688b4870a9a54835ab4868ab29985793365ccd58c74c5d5732c63165ccb188637a58d8d2c22f232c50a8214928468cb0b16b2ade618b98b993e39c65439d8b04fae628d793440a13056f19717519758d6f3342c2b99766185d82ec17565c5daf2d1aae58cc35343042ec224b7334058c8562ca3334d105a56f0652ecc109f1962ae21ca1334c359428c21c61ade2de1976745fd4d2a563504db))
(br 157
(br 185
(k 7 11 0x1a233e2dc4fab624cdb0c0af2618594ed18604fb3e69d9933432a70579344bb0cf850b1aca8344bb06895a284db5953f1592d22cace8c6864db12b2b29421762d4e95fc0ad28474aca1d2be85f55d6045f4675632cabc86586d96e0eb36cc315d1bc6fc35ee0af2655b956597)
(k 8 14 0x36c9f5e45e46059756c2ecd2874979302b28769795842cace9ad14eb4afe09f6043564f8689b6bc8be8ed17d2d46040fabba7059907eeb85393ebcaae0b732c594b09aa29c1766d9dabf926c982fa0f92e5a16ec13ed097d70c27da35e43e4ca8ac9a174c342ebb46172c08e1afac58ca8bcaca39e694bcac217d5e45947d5a57f30c594d39ab0bf0a932c292b296a3443c4685ab32e61b3a14136ce919f0b71ab36c1e4c369cab8684345b356c684d3b56bf85b83c59515d564304ce822d99285a132c172334609362dcdb06d95969c26c7881f4ad2a595195684c365d791691a72ae5fd7901e2498db35436ce704799ab2af2d985945fce75e5a55f563))
(k 8 12 0x32d6f0cb98633a2ba524dcaf265ac612615d1bd971796e4b0ae62c62c60f92e4428a15e5735341ee17660ae6122326608518ad0479865099ab18d19730c369408f30d9758d6f59456c3b43c4548788a9654ad58c64cb1824d5b19d5cc52cbc8a5b321e2b8ac6cb8608bb0c31767ec3c45db2eca8538c994b1e2cb8bb5e5570c98736042c6619e231a5dafeac855c1965aab64981cccb58c52c6d8bb5cc176ab986b281b930d595cc32e2b2ce8565732e2342c3849afe508568ae97f564575655e4cb1a502f9523c45b9260866ad7f0a90b8b422ba5c5593c59730d6369ce7))))))
(br 112
(br 203
(br 97
(br 84
(k 7 11 0x578448a1274524b48a123419cc396305093a458c09794ec978b488d1695754117455c505631570a0af2b19422f25051f17925e2f2b584e85a46f23e458cf09d2bc9559cad09b1572c6568468aeb162c8a0ace47c9911f17130259cf91630c79b125458da559d691772d238663d570cf5ac2bc2bc830931464688b0bc5acb75e54d)
(k 8 12 0x9902b559316579220ad594b5045ace2fa2b45659d6642fa5ab0e278768b1969374374910a4ad64e84e9d617211618e418bb96b23c11e7c8c20f4f509d1da5096ab78cc86889b0b2bc832c6895e34e089705776645dd690b95e56705a9d622c3d422c7aaf2d18b7b8614d69c26c5caeeb191e06e991181674af1911a7675992d2b382d4f533abc87a1490a4ad6cca6614929ab581425349b0fd7758c7582ce604996643029daf213216b26d9d524b513d5d08f1962844ecb5b0e09f3ac4cc27ceb61c29c3e47114d70c27c5388363dab1e42ba13613656a92478c709daba15aa493e3e49d0b494930eb582eee7a6611e51ab22dcaf08f1f231c2b226d8f0af5ad8b58ccd))
(br 81
(k 8 14 0x5cce09810c70db215d907599a31d9d0c71321321a47109784fa7636c8332c33c162a68851322693619e19a408378cf19a13b204d11a42c6679525687347aa9a18e2ac6889d94e18e4db3a2caf204d12a5b8a68ed13a3f83b4b507696e0813b4ad16a2783788b0ab0a7204af0524ed12cb5214534a933c3ac2b44e89e08b12f204af21436c15aa099e15d4eca72a4cb0a09b60b1ae61a4a089936c574998a093314c4c956bb98e0cf3b45a831ccf29ccd2842744c82b4ed2a42e626cb1b4e08509d132504a136c2665249d2ad7731c1162a55d0a93b42bd4133ce9008515cad344534ab8ad84e8abaf2c98bcac69d9726d87694131c8f)
(br 117
(k 6 9 0x4ea9a7693e4985b8a733434e16ebb85ca76ae8aeace0bfa764989d89d82c48b276d3926b982b42b55939c2645748b4ed635e4cb)
(br 109
(k 7 10 0x17907908f0f2548bb98ecc82d8a0af27282824f99613e5c8a098e4e8594a0a964ec2e46784f8a097233ca917931d9324c64c1522d84dc5b0e53269d96e0ed15b2657731c8313b24d7302188f2b4694508e90568820cd13c9b5e463d8b2dc29263823cad0a111e5b8c767431d670b90cd2dc70c2a5412b57920c067a825499607f39427663d412a4b91651415acc724d63)
(br 101
(br 80
(k 7 12 0x5e59d16b1ca4c84ec4f18e2a431c54b2649845845a5e3665754b00f25790a2a48b20c498c395d09374dc7172b98638af15239a152ce8578c70ad33a548dea08578c7264152b5826ca939c0ad5e4a94ec8b58c2e6a58a68a6ac65483d81e1394cd564ab5dc16369ca90c7179292668328a0b3a5495618e2142f2b18af2a4b75ad33)
(k 8 13 0x14124c2b2bba660bfbaec7868aee30e9dac619a0710c71e49d09d334b7039c5b932458cd2b425ea58c9906276b19332bc3d43e42642919d0d48304988d2fa4c84690a1264cd4d19458c16eb5a660ae26615c8120c276458d2a824995a548534b914d1332acb598e26614e5899a0f505d12646a9a06a31c2d699956ce9522c80cd565774cc55c9317704295e342548cd4ed6347d7915915206043355b675592ad770ae8cd04195ed28ce8b255ad607f6cc31ccf86795eb584f8218592ac33c0e2578bc9ca179394592ac835dd9308b067ad6cf831c9f5dc33caf14b16b67c27d770cf25e5786a1262d6cf977165730b907f11654809363d412a4cf58d67))
(k 7 12 0xb506694272828474aee1423a56b2bc13a308a90d12bce70af1ca1a23b5590ed5041d21d22195eb598e11f33416416927559302524e915928413609a419d219a508509ea1d2285495acc707f15e33a2c91f15d29608b5acb50e9142579aa73a660b51932bce707495e0e9142a086926cc70cfad60e55ad9333c93))))))
(br 217
(br 97
(k 8 12 0x47c4f85ad950715a4f91d624429217273ad647c2e252418431d995e56b24cb509903758b2bc910ed15a5a85a4478ab33263847c509ba5789104a81492855324c8b2b4b51cd81057ace1061995649f28432c1815ad672bc50a66011231c655acaf23c5241e49f284a70534795e45954909d068aee579635651f33410ea69632a62920cb26d635ac29a3283293614139cb595a498cf19d06594e2ae604b5926a698b1642d6be85e56b6746acb18b188e678a09b71ce08b056b3accaf2b585696b6049359c02f88d19abc9811759d0caad633c604a096b24cad0b89813e4157604b59260c719cab96b29c6ac4599ebca9a508bc8b1833d675e54d09d2c614d5044e96331d5347ca9)
(br 101
(br 80
(k 7 12 0x19d1322d614ec9859c73af2a58ad96b326549261797342a59d1ab0a956c6f06790a52c5e4a922c14b394730af18e42932b18548ad89319e2f8a697210a0cf5e4ad952b581e47315b214991791260cd59418753466866bfa328c7b3abc8be3a6e394eb98ac8a90b714d2ce0cd395592ad7709d0c72142eebc8bba926684294d33a5482cece9527387289d0c72145dc5057f2a4b75ad33)
(k 8 12 0x28249819d2bd595dd330991712b268ac6063932ad831c45ab611a67ae609b1cc4bc6db560b75dc73ab633d630e515216b15a2d655d4d2a4991811ce5ac8b24c5ac2a4e74cc0ab6748d04298e172728b59330f55cca953416e5ad3302359d5cca7334590b293213b1cca58ad95764c93033a57ab2bba660735dc394548469a29dac68faf22b619e238d68ac977675410dc96b674d69320a61ce5ac9924c2b26882e2739262eeada8233a36cac92f5e5631a70e62d64985488b33c1323985892633d65059049af24c858d95345ab5cc0e55f4669931b96755907f17952c549ce0ad6046047a872af2ce8ce8b217d0e5674a939d6b4cd67))
(br 85
(k 8 12 0xa714b050af2b58738e515eb399e31e31e1ceb39ca2755b08b0db0db0e914263ad63994b0bc8732967285c9b61bf2b6b598e14e2d4cf64c9308f99a19a6b45c4ac94a6040cd28549302b597e2f20a93d4a48b22ce534c082149d524e905493a292669421491645646054d09d524e90b10b59593d4a493a50aee6384685acb52b452c59caf1712d4d539d3304589160410227c7309f29ccd027d932965a814b524ad2d4549a2738728c087288f8ce5497214215a6899a6d82845a88631e0dc6705f0a7284e51ee0be4599e0ccb8209364d590c9af21dac0b4e2f23944599e16552c3d44eb261dac093eb38c08c09ca3029981420e649af272b26bf809dbf13e76cc6849b4ec384c856c5093a0850fc3baf2a4856c7b8b213a504a13d57731d53)
(k 8 13 0x27c41a76b984282dd5b2a56301da45b024280ed6057929a4f85390e39856c7b90a2b6548c6a983d8872b62b65b8548b72d410e0e64faa65399a16356c5c86054d0912b4e5020c49b6a302569722a61fcad85c48d18c4197e548b199a04e8932a4e90c097954c2947705c8a51523d83993e49a9a09b1060d4a91492948531c29a428ac93a0832a4bf0a50bcaa68f8a996b0a910a19d2fea9b26bcab60bca9ad396514d0a51cc5ad631ec1bc6924cc726439454854b1e0732744285a4bca9a54a762c61fc7280ba3fa760a554d1f2a4bf04f8c9afea996531d4101a47310610a0e65696e668a98ca8d2054d631fd95214a9344db))))
(br 210
(br 97
(k 8 12 0x5648f2b433aac8bb98b07ad083756b19d5dd3357422c2844dac61baa489931c47cb589f1770955acf90933ac24c5383589f2bc63aba5bc9d0be81b4ad60424c99abacc8c7858cb092a5753b1610a1136458c75acb916b16b2b42fab296b5bc15ab582b56b5f4730ce9615ad5d52412a5bc9d3e4b509f19618e508b9b0e1420a131c33936b18ae88f8a15244f82de318ad2c227d492247c93a15a28410e1ca920dd274f90479a213a4f9125799a16b5f42245093a2345fcab9631632ce9781cecead2a08bc8d1845936a48bcace0f562c508d78610dabcac6b595a11a302c584bd6315716f126b1ad6bc86d89359c9905c4c092a7c863c93099ae658d1f0e759d69534a9)
(br 81
(k 8 13 0x16f0ab1127b8bf874aae57858d8b1d214118cd69812858f0eb1653dc4e85fd3f141275931790a113a768d15cc5cc1eedfade53464c27e508ad58d6569c1412e4e905648d3b42a5412858f36c28466818c991421592146e9a27b8b18f705b1421ee19b362b658c2bd331ecc71590d116a578f70a10ab8c657b4615ec983d8295411793446358ccf06713a0ad5e4509ee2f26acb78f713ad185bd8713ac984c81bd411323459d08f0b919668af2b19b615e1ea638cb05093a2bda313316561c4e852ccf2bd932ad7715d15a12a282478a12742b4a919a3563560855855b2dc6ac22d5b10a4f83982f2cdaba5a8bc9630a11815e573214f72fc17e11670cc0af2ad9969d81da479795845fc7698f5942c232ab4b16149594a10ed5e5731790d116eb4b261612e27c8b0b3208f3456905b8ed3457958d2f)
(br 101
(k 8 13 0x9d14e49b2604eab6bba66177345630af19a3e42bc9904115d0d40c68ee2093a2349908b1634bc2dc68a821162aecc8bb92f039b3aa0ac6b595a548234a91633345909d19a1412b4a947d79055aee03f95e164ab5ac152bb9870bb9b6564b593a01fd6b4ccab1772d66795ec9813420b3a152099152ca8be5682a4ad3d41d6c386795e1a8668ce9522cae60a08a0b1e499520631265499e06795ee5a5e1412a45dcc736d6359c092b18b5a662fc204eb1b13026385c93a2d629ccd0c094d3743742494d6741ce5ad3308d22cad2a4a1)
(k 8 14 0x15222cb70c39162d49f09f20d3b5cc21497871c548c69dac616e2e65399a18e16b31cf705093631c9d13b14147c1365c8c727412a4e82d6a0972548c724d930b7050b9a5c82e4b88b589f6053f13a7680ac90a528ad27e5b99a10a549a20a92dc1065497e0285773dc8312663932b982849d18f2ee20c26c49972274eb0214d12dccd055c9d90a285770d58b94ed412a459416eb2ad6106142b2aee63ac66d89d867d7f1794163988b5ac1fc538cf063aee1fc52c184669bd5ac19a6f56b59ccf2bc31c9d0a909905c96a6795e0ed99f5046aad663926c98204cd0ac92214d204af0611122e46049119ab597e0bfc0662cb718b1bf1eaa093604e9d2308548a52140e9534af6042a4f55dcc70b596a2a42b2bb96b2f259c5acb5354e74ccab))))
(br 231
(br 97
(br 84
(k 8 13 0x60427446ad20cd11a26c6847c80a19a2345903991a1aaf21ceb48aeb022e86dc97ace276505630930d13b46daa62ce116a9b0216334447ce70c5ac654d9d5a4ad0ad11a2a6c081266d92f59c36c9daae58c36c54d572c6e48b39576dc2bd816345e55d264604142c09f23b235629863d731635fd1f073b56685675a47241e88b05c8a7175ef013a50b3a3d55d70c1b608b11c1e95a3d5d907aabae18c61bb2ce6846f1a119f2cec79262dce70db2d212622d870932bd815e54d)
(k 8 11 0x9b9a22ce4dd710b70b50af225713e415a6d84e9f21c366427c6d863ca1725711a23caf20cb36c47c658449b92bcb75a41e4b189d0bb8be1f2133224d162caf5642642642b25695e488b5059c9322c5cc1326eb3263824cbb9ba578c59221da5a8e61f261c1a2bc848ad22f2122b4b0e2b26b4ceb323c8479592bccd6041da5a8508931c32c66686355727619e4cd772bd590498a7274564f534233ab28b98acb3a99b322fe1ea5846843d5336757717723c31699aceb48a696103d2641b45dda129ae685789d16a7a82b24f8db70c2344e8b522d9d5e55d))
(br 101
(k 8 17 0x13b14b14156d9326630e152c7ac608b39c2a4d104bc8b2a4174349ca1cc6a8ab94b3260a655c731aa468394548f21527393ace856c36d632a458cad8ada76392acb262ae5658163436cd59333345645dc4995b4ed5d0ad95715654854b1a2c2674998a73342b2bb86855b1269daba2c89d93314b18f2fe9db26342b1a3ebc814b5e59b31eb28ae8a94ec55c31eb2ab6518575cd0a92ba2ee4eb3a2ca5dc2155b17752c9914ec98538acaba25e27636ca31261775646d8548cd63c5f172bcae62f230e5e4acb3a33a0a96742a5791bd4115d22c0f2398ae90a4cac62b22a40a5b3a322c9ab255aee99942179564b18a908b282758db0d68bcb3ac984298119aac8b9acac78d581525f9b6b1867ae60668284af332c9ab255a66bb8669734bd67)
(br 117
(k 7 11 0x28c4e85695208f274429320a916164d3b5041fc5382b6cca765a85e53b15e15e5a8c214e0b10a32b4693b43b4b56045cca984ec6dae61ee07b3b48b54d810550b708336d6315ec990a1b62b69d811e76af2a98df95b15b58c630c68aa08e4583d8b72841632b4ed1a4a3052a762c66d9065497e16e2f20a686754dbf1ec5b89f2fc31e4f8a91632dcb5052aae0a163c4329ccd)
(br 109
(k 8 13 0xb1aee18135a51861ca158c5ccb1b4e6385cd771cd1772553b2e417928cad15914a5f829a3faee3021815357954cb917715a15329ada89d9812b4b90b1aee2e6a98630e52c64197e548c995306d54d54c28cb726ccd1650a32e6cd8b1814a5f90ab9aee0a3316bf8c59775cc56c58c9361d5331ced0a32c62962a4ad072863d930ab54ca947c574574e518f0ad91e295772a53b2e45742ee9d8631065497e052afea996531d4109d0302a692a3f89d3942b6b1855d6320cbf02fd6569c0f75cd5b5dc69c61cb393e2ba6046646059d56d7754cc726417211e569460c5a7647d610ac94a28c851612ac33a0a323c395240f75e49f1a4ad33431e4f8b1aee276a08678bc8a48d247c2fc8519d532a4d1)
(br 85
(k 7 12 0x1645699a15e524bf0aeab226ec59490d11ad214549ea6382b2bbb1659c689ce18e18f56ccf68c4cc26624caf16a6a8284e514b05359caf057af20cd106579a352cad9460e556cb392667833c19a274a48429eaaca66bb98ec986055905358121466b1e0b5152689ce0ed5e43358f072af23260c9ace5ab725a58f5dc2a4086c78a13949b33c3021d2cc826c68a3e316b28bf9876057909b2eea49da30233ab38df8cf5fc09d214f55dd5931d53)
(k 8 13 0x302acb164283164fae6266bbaba26619d5e463cadb0216e564565815cd3b05dc855642158f54cbf1330dfab658c52457a663d81ee5b8b29dab99634bc3b462c3b5870534f5292768428f55657727c2feb1926a998e152152a08b51a22c63022c668a923d47642a4231360a61eac6ac615a10a688459362e6b1af21ee1813dd730b53d58b1ac2c6429d2095394458a585a92a22c4d05aa96116428a91e42b41632a4ad3b45b8c6508ae0f92d2b28ae95e3d422c524ed0ed18c3c9422ba7483b454cc7b86318548b51e42347683b4692b4d15e48115b18b15e58d2f0688ed2c63daee2f23a433a3a57f5655331ccf))))))
(br 97
(br 195
(k 7 10 0xb395d0d23e44bcaead21a21a41226e8be8b73342fa31ccd5c5691f2d886dd8d2fa1bac08b58db16eb7811a2759d524bcaba4c8bc9690b55bc669aa05ad4922cb50245492d56f0488d22924499a09f3b45b8b592631e2759504586563c912a4ad)
(k 8 14 0x9916a08b23cad05696a398a4899ad25e42d2b5899aee39824c4591a15aba1332b2bb967068b8608934463a66b599a1692341575e4b48ca4e83988f8c78b7037ad6498ca45829d6b274ad09d2f22f20e62ee999592f23c85a49113a638b53540da7a85a57f6754d574122b49791aa16a23e16e329525687c85495a07a8f2639aa4eadede8142a68d55e45f43558f5a463c5b95e27431e386ab85bb5ebc8b99d95a416e4e9ce0b7392bc811c9d5a422cd12b455c5e4dbace4c9522ee5fc70d730dd26418e245691c416ea69652ce578c783b5535cc2f223ace45b022f22f2638f938a3545f4991533d62fa15a7688e2dc8b1532756f6ac0da448308db172c085e44ead623ea98b5aae2ce11f1bc631cc5b95231a04ebb22923286d2b57d0ce95a1226eb021ba6c42246eb3aae9321162d64c8c716a33a2b4cd35599))
(br 185
(br 101
(k 8 12 0x9929a3289d8eb0b594b7ecaf2b45340e5534a91872c433caf194296e99b717d2b2e48cc9bd654ad17c332548af0d5a9a0a9534c7067b5e578ca055c8b6bca92b4f5029ad79527a8b20af32a3e44cdfd1941322186f5792b2ca95a15219e579ea09912633d792de4cc31c33caf3d42340fe7295a5c86a3326747a8b2b385dd4b0a7334548bc8db2b285c6c45e4790bcb1e14d15abcad654b7a0e63542649995acc85958f054b2a3e56b61c5f07c9812b26e8ad71c29a5489d2e4a1)
(k 8 13 0x2ba9d8b72fc1ac3b83315b0af4cc7b09354c2dc0f2bc9da9798e0d10d6284f70e96642b45a4850790ad34579054b7a6642f2428f2508e920410a689eb1771a2284b731ccf05085489d374b71721722fc2a44e98e18e27e14a6397e4287253f072972375812b20e5725795340e628ce52b4ed05299a1122e4a309132a5485b8a32b4d10b90832fc24c2fc470adaee5b98e4c9b60a115a7684f8b72642765399a1461066d85e5c90f76bd3b0ac8ed1b6c085a8a3295532fceb))
(br 201
(br 81
(k 7 13 0x11e5e45e4790ed2f25658113b2f223d690356beb16b49796c457414e6583c98e4e856d7911a374578b493ad5835ab4b6a2a632cf505b9426e823d69675871714fc850acb6a67418e769ba7485785c9b60bbab2c0861c52aa6a498e1ea276509964c827cbf17717915916a509ca2bccf0d1142658768d136cad)
(k 8 12 0x9911a2b40c62dce535424c5e42bcd50ad24ce50bcaee2bc19d53126cc99e1420ed19414213a748caa482149d6740dac38508e27a93613624c4196e638508851870e915a5c8e633430e2748511f264c70c70a098e18e4eb5617e2e4668b397731d990acaee50431c993948302b5412e417e33ced13272810a4e936639266d8cf81711fc2c8cc942ac956bb82f22c8bb863d5b2f24d9425585dd792dd6b016450aee558164509562dd6b05688e2d6b39a213a2f22b69d84eab2729320bc95e3948d0ac8a93945795a1365ac9d504830ad07f16e4e8538ad15b2ba5041cabcad64c9522825acc724ccb09f0a733410a318cc9ab19cbf0ada761721ca5f9b64183b49f1792824eccb24ceb))
(br 169
(k 8 11 0x9f1261362847b874b3205096a4389b204cf1eb18762c14267aee0528f2679366384c88b07f24429ccd06a96a73828c33854b1626d991773dccf18716b1dabb85e4748ce1ea1da24c218cec38284850855242951f2749b31cab0b901cc672fc21431e3b5ab534274ad2e4a9047c47bd65699a11f292548a493a30e274851ab5345344ea8208e29a4d932639b613e30255c9b0a733433418f2146303193e36c6761c27cf70ed16a2b20f627ced2148b2fceb)
(k 8 14 0x204ad14d16e2de769422ae664579d21491d262d6516555c1576056556d8f0aba9a10e2dc56aca2ded38a68b7acac79b607299e61cd58c794156c36d5719d5bd6515d2ae2caada9abb8244cc9795952f05e4f75746ac7baca19a604b4afe18f1b6bcaae1775945e5571492fa2facc89bacaceab69d8b495b2ae2aec787595b2ae69c604abb1e6d8c08c799f5e417ec3b3a18f5e5571812ca5a57f4ec2f218e282659525745fc67cdb16df30cf99645ad64984083d4d68acb024d98e1022f256d5932c0cdab2c098e17e081214cd0688c2604a498e558559ab04e90aad9965b80a4b0e42b2a5082145799a149204bf05096e18b1ec34e7aa8210a0a11958114d13ace8429eabb936638604f50fe33259c590bc8bf5dc5b85494930210ace8ad26ca132cab5ac2342d4ad0c685baeeae9aa2ba18f0475ad9f0ab16b2dd772a4cb39d33)))))))))
(br 91
(br 203
(br 181
(br 188
(k 8 13 0x5cc226db8394cb0c3524a92de4585645d16a594332b2bb61652de61b4618612620c668b28acb7a61bb6b99760cd0e69f234472b1ac7866ae61a23959d0669ca3a430ce7534196668e90af18673a929987698d173066b3a729961762bdbd0cb19d7cc6845dcd0beecc82bc710af7ddbd0e738abaa9219a1a236c8d1db2fa3356903c9da182748f933c5f45f4af0658db20ccd3956564c5c46ccdc98d07399636c8564c1726d8688db30c63430c39d99674cb2a430d6f06e4ec8d5394cb0ed30c0b6a482ba7622620c688c332cdb33563)
(br 116
(k 6 10 0x2ec2ac2bcbb3540fa58c3049b59456464d132e65082c6b287b26d490ae96a0a096a308a924caf31c2a4c9859469cd2a92c99560af5cc499766780f65285653b20d730c113a898574608a918c2a48358cdb)
(br 197
(k 6 9 0x4ecceaba0e5112cc8f95941ea39ac7ac6b886f43dda1674b9818654b7a3dd631630cd44c3d473986b2ad21762c644c372332daac62ecc35940e75d4c317131eb1b4e3dd59)
(br 80
(k 7 12 0xc9a76ae85daca0dd2641da374bb5943b4654dd5d5490cb0b9aba186b7a6607c8f26e8c12ec2662eeb9b325d5935643742ecc30bb14964db30549ba196c9a26b8864c58da739458cc98caaba5d4dd0e706390a27419e274bb664609ba0f715e7c8d4aba6a8b78d4aba72ab20ccab20af214f9355416741bab986180fa6e82bd5d394cb0dd30d4958c31c5c5730659ca3754964daf)
(k 8 14 0x3267282ee658f74cc6f5933741ba2ee73a663726956369c448488a911218e35aeeae638237a5486a912108b295b054a260a932c7ba6664dc11db5ccf90a693a176738899aa58ad21f21ce6885d86390a3342649d37420c498c989b2c6298c9b7e728378a71a219a448344738f95cdf107c92209d32c6887295a3c87b912e09aaac8688db0738f72b6b48738f7564214f9355410ed1ca22631c58cc356458cdc98f5c41da898bb17158c44c5d45d57120c33c6387a99649b26a4830cd9b0e0a930cacbb611332d9304f25e3dcbb5cdaf0db1262929987a86da9261836c72ab256c39c72a92ce839d636bc8f)))))
(br 177
(br 157
(k 7 10 0x6bd931d21912a4aeaee5fc1a2c98d79ad33464cb98b98674d8b42d7aeeaea9233265437467595574bfab2051baebb95902e55d19aec8a10b919a574d51741a12a4594d099acc8bb9a17545646c4ceb42aeb5e06a99d724cd0d295a674a965579)
(k 8 13 0x36c428b89522ba214a483e57932c32d4d16f0915742bace98b0eb0ad19a3eaf242866996b28e48bc9592823b642b2633a5c45c54d2a42d404999672ab275aba73b4e0ed2e6c98d8ade2e6186d7aba0e93b461874993362fb87499319abaae20ba9dd204cd186b48c98d7aba35e0f4394768e266af22e218e32c6d88564c3b56f0e517139cce95235e3a4ceabaa08675330ce99abc866b32074b4e998c6af2b88668489a2091694991af07d0c33d5793543ac274488e769ce90db0db7dca08725af282d0b3aaeab21da34a68c644645a55c4a90c889b30c7699a2b2aea9abb8a4869d590d5504282ce8c6f186585a9aa33c9319d3166d81d2cead22fe33a69569061b9211f734d2b22b8a9a548999910c359429a5dda515962c62d7126c30cce851a3e1aa5990666835ad2a9232a5d430da75645d5415bd8f))
(br 173
(k 7 11 0xf9292b29412b264cba832299aee5645d43b4e56054d0bba6624c8f032c9960444cc9868ad2b284c8f95341ca658e709d889c0e268cf3455906d8e75fcbba8215d5941caa6b021ceac8bba825084ed9323d9d075a2628c28c4d99e14133d8f0c113673828d7326639d770d5041ae61821065da2615d27ca08a128cdb4ece9)
(br 183
(k 6 10 0x7aaba0eb30c36c1b6599ee3ac3ac51986cd8758ba986c78a48c331607290665b26bbab21d60f92848f9862ea5a42cceb060ab25a4c35cc0b33ad2f0f50f528c2ea769412cd7764d65)
(br 187
(k 8 12 0x7699aed99318f186b4828ccd17917969468d816ac10abc8748c3366c0bb61bf2f2d29810ccae6ed83a4599db3b433c75af2505935645e4cc8f53021bd565730729dd28dcf1991221ca31cab0f550593575370d2af21a736251b321d25e461b56179334edae62827f42826d9221ca2cc6946694655b2602b97234466af233261839499302b981864c946e7819636c7f73c342a49796f4394ee941665935753b026d9b0ab63c6ad7d0c718632db35342f24c87bae232662c73874b3aa0aba1aa15d302a498e39c3b4739860ae0ba244c71a53020e0abaf9b32d38395b91d2ceae6175704ed9811810b91cac699ad9826cf7066bfeba873b4ec5826c729422bc2ace70e709b17920ce532d9356533)
(k 8 13 0x1d65a42cc0bb594a144cdb0be99137ac98d5819a75966d98a486d9d21d636c688e55e5a31130912262b82cc519b615e65956c9aca9d83b4bb16619a664d886e8ed28459b5e0b52ece90579f23622d4609ed2ecc985998b33571097afa0e72bc7590a27615e30d2f2ec2341ea2b5d95247c99abc8b2835ed48e95c4bc89facacd9008226e0c02bc8d78e90e71866458117d2ca66d792653b574061a66c7a9a2f27ecc58e78658c376d8f4bd690bc95d3b6518574dc9cf1cf215a736c654dc9db0cd73d8f0ed18f05d986d39ce998c9869d997345241cae5b0237a382e7b26bc8e7872872b82c0b2a1ee34e3787b90a09d36c7ba3e17d19d655c9137604dd5753b56573))))))
(br 181
(br 116
(k 7 10 0x14a0e64e8c10b50bb8c9ac2489766a81763e8ad2bc2bcb1952304cf13315e1652845944c95e4d82d4b2aba2a43747324c1cc2d44e8c126c1826785487324c2d5332bcab1331265d98e1614fc2b25098e27403e8e65c8b1a265085d9ce54873965304db)
(br 118
(k 6 8 0x2e6274609b6508b98665650e723d616bc6043324c8b95842bad38b18c15955962c274275991a716a1a2b298258d79)
(k 8 15 0x18d2f231e9987c8892f208d1f45095e0e6334b932c0a733457ae65d8b885cdaf1652dec58282f48f95fc62dd717f56cb7b3ab482ec8918256c304adae61864fd8b564164334b904e98632cf95e4f50a695227e274cd050b4e594c104e8c58a1244234cd1cc334334c599d734508bf97918d633dcdb0d11321366683dd6309d30d6f16317633230456d693027a82342bc8933415e61899274549f20ac8f92742c27c99a4485789d26408b2c665865b027c9523eb3a1735c430454b021eea48274cc8c156429a7c9596059d149099182b2861aded79422c64cc1591692b2b7986d79133d41867a82ecc32bc214c09427cb166e86889d0910d121439b7a1a21aa48aca13362c5645649d2842b2489aa5d86582648d0cb2b4d106595b1f42bc659426e9521635e47c822ccb1332acd11aa5a85a9650d167422c498c3274274dd304e7)))
(br 187
(br 177
(k 7 13 0x2f27c8bc8748a93e5a308513d29a334f90992a5d5133282cc8ac8cd1aa1aa74aba1861ee7587b9b61aa2b62767b9b6ec91e16f3ac768334eb1bace91f0db19e7494a1d26442ded791f0b53a5611335a5ad0668a337432cdb0db2ca32c33a6e95e7c8598ce91f374f51791b13d48f9da6882a4db0cb1822d51f0cb1869981d88f56ce7)
(k 8 12 0x152302ec8548b0bb27c84ecdfaca56c594ae9612442ecad952cc83a4b5152bc8688dd3661323441026899a11f25e689222d57308f99a1966aa667b85e55b1b118e342bcaba3425045cc64533535690dd18632c56c3627b9cf4ec97ae61410a36ad3b64d610b7b262b6b98b991f19639d335649d074aca0d11ab62cdd1d2b083a434474946678b98c32ed370354f75ccc9a760e95fcc8839d4157409b3e4dd1ce18e748b9a9a0bb39d93565332bc5cc17f3b5ad06dbb668cbcb329d85f57356c2ecbc8f917122474826cc35a56507aa6e0ccac2b99933b439e56d7316f64d79564c1))
(br 183
(k 7 9 0x3dc305930a10f932d630eb32658d651411733dcb285cd6562c2ca609862ca67b362c63b462cb199e1a758cc315b2c2a08c58e5ac61da19a304eb36c6f4c38c3ae616ab1986b2b1e18b075b1ea48618eb32d610c318b186b99935942a4674f91d20f53457958d2f)
(br 173
(k 7 11 0x58c60acabf86045957f0668eb5958744c1ee4d8a49d65184d97f33c1d6b294d39d9b13f1d717972c3ac5191366cbe94d0e92fa5e45e59b64d8704699a39c58c2d4a932c674594e91655e4594ed0a32c6a09b6bfa762b25946041a23b573584c98b2899a82bfa3e16502c9762a4ed163152a09b633ce90ac9a24cc0ad5a5415fc14a99afa1992921d2525d1595876758f)
(br 177
(k 8 13 0x17f05e5656ac2cabf83356561cf717f0b54cce769c0a930d7f023da75e44fcd68e75fdab05244ab5e5e5873dd3b0758c30669d632c7f0b890a19654926d78658758c31ac2f2428be95249afe2823a4b485f4b8bc62e2e5b561d21a22a4ed5fccf0bc9aa19a759ee978d591f0c8ae22824cd7f0b50ae6ac354f76bc1593443e4a4afe1a2c39ee4cd9d1731335a58b0e747c85097ad2099b92186c8a9ab88c58c89695fd412a46ac3dc3dc99bca59899b3a2b25958b0619463dd1f3358f)
(k 8 14 0x23ea681d25d88f966d9993594182599ce18b1d2d18a0ad21a2366a49690b33a5654bc0db604e92f20cd4fc57a921412f2d58c59790db3a5a31cf0cb66436d1f0c896536dab64d610d09861aaa0ad29d874979062cbc98d3e474b8a1d25e5710e963d610da98d2f2b085e58d5753b0c68e966c3b41f2ce8e96342e51f58405763d335a54d0a30c136c2c2d68ccb22c78d98eb1bf44c6b4c8b1e15e73a7e0e9132f384c8774d4976fd8ed06eb622feb49797a5f307ba925a5ad1871872ec69d1f0993dd914ec3d40fa668c13745242ec5a8c1264e71793b418e5a8b306396a304bb3a52f594574ca8aeaf24cc2f260836c9d0ce9bd0cd73d79305a74dc37ee791f0af1a737a334c34cd8f56573)))))))
(br 181
(br 74
(k 7 10 0x728679d20e536c3c474b3aae833661d956746549918768423c2d4d388f67431c679d2bea920e534219e78a92186b9831d131863c43a57316318652430d73175bd02bccf3a4895a436c749490b3b3231e5256369c186c39632d571)
(br 210
(k 8 13 0xe734edc9691d75c415a3a57d28232a0e92bdb93420fa32d570bb0c322c18e33d13186f382eccf19657acebc836c5e4a0bb68997307d11268c62c4e8c15ccbb1130659ce61916b4b7a1b9634266bea9218e30c1ba6bca10609b56e4d4ace65ae2c386694108f1410ed6bd790e75a4ad17d0ed5e4991692e2608304db18e1263268999e74b320d388926ccf05e4bb9e26785a59d14219d664b8af27399618218eed9a711233a5e4cb36c2bc29a3e8ab9da678ce8a116962c342cc9715e4e730d63)
(k 8 14 0x1763262ecb199e0ce8ed58ccf30c36c64c31c50ae65d8678db08b344c31130cf1766d8678db30c890cf18e17231cdb1932ac1da4997618258cc3175bd0638c34cc5e4ae81b65d8c719ecc8e5525930cf1b619e31cc358da704991333c163284cf30cb50739ea1c43d46186795e32839cc30a68ca5c82ac58c9339cf516426624c6515e1ce36cc3284cb0c31a15dc3957d28208999e729631cd0e5524ceb32bc858ccf186186b98be861b3a73ad232a204d0823cad1d2be9410bf98e0ad24c63c3b54926ccf5e4176678db0db1a261ad205d91e6d816344c7d5a42e489af2678c71790a13c45a4e709317631cdb30c5d6f436c0af39474ad25c4cf2245cc1b675d995f4675410db0c32e6186a499e2925ccc75e429275c7359304988b33c63b92b18b1b32b8b4e15631c22658c9333c39cc32d60b)))
(br 160
(k 8 13 0xa52cc55855831e3e8b496326c1263c972788529a2738bf826c529ce2d297be615624ca1394cb18e15a2947681bc59c933c42d2568568a5674d139cc315b1132e2b3831a5c5d7534a50bca9a15a7385694d395a10664bcace12630d6369c2cc61aee0c359d1f3b41861716951359cad8508c895e3221e265bc614d3c4284ed30c3a46445357169c9358d8f33c6c44ec738c69792e23389d5342b43f9a236209f2f23ea9a1c95e4ad3b42765d8c70b199e4d86794a1936f42b44e85c46713a2eb220a32263c88993a4f972748738a6ba61cec88b191f33c33615a534397cc1632b49b284cb394db)
(br 166
(k 7 11 0xcd8768e5066ccb6758756c69cbe85dcc73a4d0aba2e65dc19e23e61b360d7b5661b1eab825e61b0eb38618c799635e1a930d6769c15d33ce71b918f6a4c3645635c41ce998678db2eeae832c49933163684be9ce2ce334eb1b661ad218633c36cc70d097230c5d1771cf356b3b4e0e91ca334651eac887399b0e55dc66cbb8c7ae6b48c7aae658bb84cd775a406db7a6acc363d570b9aee4bd6782d79)
(k 8 12 0x32a1ce30d8f5cc30cd0861b1eb7868a961ce19539cc30c313e186bb8d7afa0ed63db11b361c2fab989e8be93d6e5b365581039cc361c2fab9b2ab88688d98458bb5ccc98c6196418678769d3078afa3b573694c35e5670cd1d230ece81966e9a76540265b15ccdb6546bccdb42bb85dd935f55d02fac891e3a42d465b3aad86d8bbb8a1991b46eafa1995dda1575810c9afa1a536c64d7d342bb87a99d15d33ad78f90619cebe8dd8768db70c2bc2f63c6741b6ce8695bd35661b866cc2b5a36555702b9b61da34a6db2a19d754ca8f9685635e53b))))))))))
(br 160
(br 174
(br 157
(br 187
(br 118
(k 6 11 0x163072a9a584950d103155b30aa683c56313ace92a54b520db186cb8f12c2a482e4a918a17e709d21de57c048b3a549b60f26880672fc61b3a549c2e799b0d139599)
(br 181
(k 6 8 0xcbb32ce99f067d990ccb7ec3be607f6fc6659764d130f705bb32cb8cb58c0468b94dd6365c67c275d32ecc3)
(br 136
(k 6 10 0x6d8c58ad8ef1eacc9720ca96a2e4ef02ec6896aca8ad972c496d5840b917a479b630c30cd154c57c3a4b70b53bcd5)
(br 208
(k 7 10 0x5997a34462458d6139e62873cd109530e6c9860b18f61cacc97234e664f10c5584cb15f2da34457c47d6d32c71469ce916d584c52042ac2ac7b12a19756c314624d12ad991631b23953705d986186c199330ec58274c50b69ca688b68b6b9236ead9b2b096e40673c728624b92da1de4aac2306704c998762c6c41cac4b7a2c2ca850861589364b9664db)
(k 8 13 0xc31932ecad8d899d66461c1d2c1b9e64d8b038599306e489e98367417628db756d610d88708584e5344a368c1766dc9d30e89866462ce719932d9764dc518519d4f43145fab63622b6d1856ce11eece83847bb3b0d8c20e71ee4e85c8e7395cd19d1de57c950c38c3aa60a36256356c346c39761ca33ab1b2e9b8d78bb0d299f56cc1ac613e1a334aad96e0c50952e48f1764e9ee1ce72ac20cb85cb067486958332e70b9e05bb06db99339464d8762c1e4132629d60509726285c85c9d67093a1960468bace98928426ec48cfb3a688ce98a54856cb913e07d625bd2ca0d2963624b93dc2445846255b1f4eb0d296313713ae2b126c4b09c26c8c48af8f20cb624e70b1b1212a2ad9365ce5664db)))))
(br 193
(k 8 13 0x30c65a0b14616630c51b6e70c32d9306956b3141da61a86cf80b71cd6b39c0732dce536c58cc28c4ada2da2cc2b2b69566ab4e3463ce0bb355b77043559d05495623ef499b6143bc284e1645990ef1591896dc674c4b4eb69e21721a2728bb0b736c36c348f28c52ac1c255b0ab486d8d899d79c3923b5b1312db85d8b3146d3adac5a7e1993121cf31a629c2e089e8d3acad182bd8907a9636245ace127a1862ed436659d0704f2b32624b728633a332b282e5a7332b59c2c88ce8c48e4bced38f15b58702d59d132cc847d990853465d9aa19967c42865b26b58624f1077a7ed38312674db4fd8b5b469c31442862b323c5e50e716e3c416a618a369dcf58d97)
(br 194
(k 7 11 0x67d892cacc89fac2165664b094619d664b0a261615b4b2b262daa987298718718d664152c6b16b48674db5955f0bb0459de2ec6db6e16132e6d82acd3b2e6586a8bb16136c61cb08c3b4e65926c98a6826de918b332549b630e65a2637a32e3a6156e1bd215665b3232e70d8730d6b)
(br 195
(k 8 12 0x28649b4218956d53067467dbb1eac4ab60b74f42dc88b1a685436643426186dabe3858b16308996365de519d0d92c630dfb11356c3269b8b1993664c5b2e4d86a85a98a34e1d73146a9ce5d87685d9ce70cc31a764d1f1430cb314c88e199104e96962c6ab3a708684b4b3a312354cebc218aee9a513714d2e5e56a58d5ac0c21ce5785adc927a1721b270b1ad39aa057b520af70d895ac674ed3c431a644d51a72d6e496962d6d1a319d1a569d630ceb325acab08516a3a4f486189136c3856b35565)
(k 8 12 0x33a7bb4eb1a7e34666d5f0ce95b2c66a86756369d9713f1376dc6655f326159724644d91e2286b08af94337658d9967c674285a90a118a5c88994317658d9965c32658ccb0ab3843b464ca19565c8e185c9117a4658196afba6376724d8b2eb1986d3ad611306dac212644d9967d5b2be1634fc69ccdabe2b658c58ce19e22c6d3b2eb682ece1b7e6dc77cd29371376dd9335e0e11b2c68ad9df3c44fc729635846346fc89ab66dd9967c3d432d630c99630fa5ca6e05da8644ddb1c933ab1993665975ad8915f030d1f0cf9663bc6194e1b62cacc93f2ed5f5a436e3bcbb045b2e36d130342cfa3e176cbb7a32e0f550c3eb3e09d57cd087a55f47dc3664c35ad8b)))))
(br 117
(br 169
(k 7 10 0x2da37e57c376b42cc5fa266d83155b04998a166314db60c2fe53861ca76345dcc4ab61b6c1baa738365593d42da6c8709da0c19b2618a18d32f55902ccc5059b0661860d892da5f9b20afb364e97a6db3a152152274b916d35a5e85383f8ad9366d8ad93e0c68fe598a72f45f9b217a2c65b4a19b26182e45e8598b917ac6b7e19d346bbab61b630d6f34d11)
(br 175
(k 8 13 0x1870b71666286d9a616e66cdf97f29c33a6d97622229663458d911c2ce8384c33b5830c39b232c18552dd51bf71da114d073b7ee38658d94458d05a58d342e391106da225d876b06c58c49831431e724c2e26c8f529c64430c628f53b58371c17f77cd90d961c27c5489d3b511664b90549260b92d58305cb4ed08c682f59d56471cc3829cbd18627e5db3ad09b20c563459d591870c5675a132cf103867290a635432c635a70cb30cc9752c66c98a1c32cccb0684bb91ecd8598c6698524ed2b20de1dac28b52dcc30e196e16308970cb7176888d1a921765d56536d6f)
(br 193
(k 7 14 0x5c8adb42548e10e132c152658549da62858cd91c23b458c2c6b8bc671c1968885fcbbb1258ca1b8ecc98b2e436ebb8bb8d7b0eb187099550d6116333259458d710e13b56f2dc16e3bdc7076858c70b12ce93ac58314e70c51c22c62cd6d365611710b76b416e768ccb0e8885dacab79b60ed3843c42e478b1a0e73b561078b1a35eb0b0e2c2bbac61435856703846cb5a70d6305b93a0f51b25bb86e385b8274b770ccb5bcc3)
(k 8 14 0xb39e30b294b5fc50cbb7ec61c58d7f79c5fdbf0b32ea444c58cc89129219527433ab3b4a5b4d958456d3704496e16e2e48f0b90892dca30b730c5fc2cd6d5243822eac5b5ab2adecd85e8b298a2b68986c834d6f0708ed5bc5b2fc664665a32c65c84c9653148f0628f1946d18b789d3c6c9976072b26df830ed19b65d8385370d35855b0d90c4ba678c524db1c166d029a62ed6f0ada2616f2b6d28b78ddab6c491eb196e06d96764cbb05cb3216a3156156ce70e9b3614978c59bde16f68cbb30d77))))
(br 112
(br 178
(k 7 11 0x6d33204929a50a92316b48664b1b3a0a130c26e3e9566aab20c7674316564a707d2dcd534c06aaeecc83556962d6b19d19d355592bc1f4332d89422d20b49a91f4ab564d539419e3549b8fa06d13e5f82ee9b8fa5b9b61aa4dcb1833a4c8e09aaccaee0891aa1c12dc46b3accb16b586a8142264c316ee089b858d376648d675593642923a47d0639d2768369a9061a6e2c66a9b205dcab66458d37675490791636c4e95acb5)
(br 164
(k 8 12 0xce861b5e9bad60d3ac663afe05095630d3705acab0b59563b4a162421c32c6396b284e4832cab09d31dbf675995dc392625770b53a417731c2d663b12508c49c109d09d73c265c15dd9d6655b0b1b3a6241f4768ca97f177626091242c6bf96b052cab285772740c9b12615590deb12b1ad60142deb12ce8ce95f048284c71864eaee9b8bb8c2869d635fc402174a12c637e3bc3ae7d4a9285375dd9d023c37ab194263ad63ea6bc3bc8f0c70e50bafe96303b5d72a537285776259965c2b2332625635ac14634d9f06bcc7624c366c1b630d8730aaf8c48326c4b82478cc833ce0ad618639a614a965d89284614e95dd6f)
(br 206
(br 193
(k 8 12 0x15e6584e9861611522c6639860b731ccb5ac2fc2dd613166d8b685fcc758c31ccb0afac6a98274b196e1f558cdb62de90a916b16328caf3a47244c862c61099112e493a24458c169ed0c31964e9523864cc2c6c5bd218531d6b0b1aa658462c9d36cd962418e585630afb165ddd70cb9877043d59f1a530a37a614ab62c34ed2ac6b58ed09907d13a5486381f4a99a55dc5b0a90c52dd630659522fe5b93a6c9b6cc85780af58cc3254a982dd630fa639b209f0538ba4a8af30c65859c69563332289bd0a59b21b212599614c727559)
(br 203
(br 204
(k 7 11 0x5fc678eda6e09d1ea55908a6e4d8bf88998b5a41b23e99e0a10b71f4d91692fe4eab20b51b21b24e9aa265c131c35467c31c24ab22d24cd8b274b1b1a1db0c297f76cc35ac634bfac6d386fd6918d35470c5fd6331d5f1590b539ab585a9da08d2a45a85a9321b22647698e159234d569469c2d6679aab1826658cc316336cd915e9b834cab1861522e84f86185095663ab20f6114224950a12a430c9f2dc7684dd7f2d2041b2658cc732cdb27577)
(k 8 11 0x5fc67ac605a9a658cc762c186b18af4dc196b1857876857963824c762c050afe6cac62bd3712426658d6b1bf0c32857702b2e08b1afe63ad61560d96945098636d774dc16b5a4c716b1562dcd30d30bb96e11a5a56b30c15cdb36434c618eb96e1a630d6b2bc5a4ac8e09952d25b9cec593a19b16357c62c64dc55dcb706388b2842bc950c715f34c579220254d362cd3aee4eab21de38275c6155931c31c2bcab02549d2bcc305794e39a458558b708d2bc9534d8b065ac61335dc2d563215a75acd5))
(k 8 13 0x1af6240b70ab26dfb09b96e69de50b49863825b9a731d6b5fc316db9a70891aa5b45d0a10af245590ab07d31c3549b8c627cb71dabb8b585b4c5ad6bf8664ab3263aec5866469b16ac8ed04e9991ce3dcab1961a72a6bf98b34d6b5ddbf0c305a8d930c34c31cf50699eac4818e769eae7b16bbba61da2da44d9b17f0f561c61dbd1991993d59f2dab58c48db1da1b29b8698cb05bb126cac21b27347ec659b638a704c4ad63b5995dd5b0490af2544684c85ac872c62e85b96b2bcb5053953284264b513316a18b2245aca72dcd30ac99931614e58d875ac16b4cd8b5dcaf0791320a969c2c6234a9664a132c9d0dfb1634e62c564c5b86316cf9a619f2d24eb320c733d6306194e18b2beb59aa16357c1a658cd55acc716354d7f062d5f2dc316af95336c584b6839ca762cb1ad6c38c58a9a2633262cb708994237e3dc8f56413a254d55ad773658d)))
(br 122
(k 8 14 0x5c99e11619130ad892a618578448c72ac9109b18b68c0716c4c32540c2b624a8c5b92618379566393a1856c45c4ad83d624b50c73b41a64489916a0a192a4489927458cb895b0adad6459b25b83f8734c325408b2ac30a3c889254d514b0ed15663b124eab21635dc34d5f0c556c61c7d56360c18eaf95b1432be18b7d56360de90275892d4ed0a10fe185734950284ab0c28f22249535431d892755971c2ee9b85c56369c69d8316316360de91da0c892a6a9890615832de6a86c9696249d565d5)
(k 8 14 0x15f18307d62c1964f8bf31412a5c58b099099315c11cd1af3164ab22614a136c60c4ccb1aee18d18b65d772be2c6c1ae22be332c1b0e1833155b06184ea26332cbaee2e2afb8a0b198644d830a6ac662d5f7a41f421426ee08fa0fa6149d2841365dd991ee2ee4e8c1ac6629b65b85b8c597f734b6865c2fc65ade508fe0c364462cbf9857149556468ccb8cbb4e0b8b2eb187d56360c62d7701d262df55fd6302e59758da70c58b1b2e60cb957de902ad8b2b6bb829d8b32eafb8a5b83f83a4b905b9a66a92a10a06193ac195e2a660c30ac5aee72956ac81a63225c97769c36435eb1b06b096e18d1b2d3860d7f54d59754e7)))))
(br 97
(br 122
(k 8 12 0x2e44484c84c8e761c9319d02bd773446a9322e5590cb95617a4d8265992ea18a265771365d8cb9772bc63ad61363141749304c8fc9a504cb4ace92a698ba84f9324dab20af172264d30509162549b0174a115e4598ab5831caf1165b9b205ac5d8ba264c539c1c44789918a08b322c38952e4d30af0a116434c34c62ad23c8a18bb05b92a699120d356447c93264d5062aee12aaf8af92608b19d254d317526d590d31362a62e48b18eb585989f0270b19661eb3a08f2c66388b13ec396e6c93a03c98a1c4cf0ef00c589224664991992e4d34442644584d8c532c0e2a18c533c61ca184789d3324485e89d09b2eecc9322e4d30c502eb2e5bd7112a6cad604a9a64c8d92dcb5)
(br 115
(k 8 12 0x19d62d335dc30678865cd362d5f05dc8719d27599099b521a6de96562cb0ad6306306afaa60992ea78861d6b5845dc266488488b5784d31776f4684e4aea4386458705c8c517a6c8b55d457966b68578bd04a9a65c8599b205d1f44c8b90c18915d4bd3c41661e84d8d22542cc4a97209934cbd275590d396d1432dac387894333aafb1a342312bba6617569c4456b0b89a63c6286e3b322d671d8b2e42ee24dc717f32ace9e2cb82a45b5710ac96b65c2d58d0bd6859d3c42a42d4534a92e2338cb2e4cf0b5069cb29b22d48f05c96a16536cd924c2cab595e628b58af16a5b80cf32ac4999674f10338cf2cc2cc62926a982feb69cd62471d992e4a960d63)
(k 8 13 0x5dba22e4d31532ee2bc5ac5acb28e24dcc73542f4579a2292306ce85790eb685c85180bd25559284d51a2638c18c1aee57ac615318a2bd6b0312d4b3ab585ca226a83544cb125256d2d431c5c8444579a24382e46dad63142a6889a2b19521760b958c5256d2d42accc86385ca22525632a42e42e4bb0bd274524b68172cca22525632a4db11f05c96d444a9344ed059ada2c6d08a1ab20b35b432ab18b1adad0833d632dab582749b11aac86c8a90c1ac65b4931da2c62c6d486f563352b6ad62d66141646c93a3060923a2b689d685750dd9c36242347789b69c684cb9836f563564bd1890cf5dc4986f5832eeac8de8891596342d597306b595e046b12d0858da92dab584d8b38b32355932d9d02a45e9a27686740a358d77234d1065d9d5dcbd5645dc61c29c678d167426c6891e50d971595bd6b524f1)))
(br 122
(br 108
(k 8 11 0x31c33e539a6af83f8298bb18926c50caf8fe5087e4d29a634ace92a0851222544d6840bb214659360594d52bc9516a2ce5c9a6b599e19e1771fc57ca9936ac93e2de1634fc58c6393a226126b184e9872e2c59a6af82c67b8488f7163274c72cc5d85791309d58ccb60c34cc19630d362c9b86986989a1a6226264cb275a1031d8b1631fdc90638fa26431cb193aceab2bb82cac59a6177314cb0c59a612c62c2759d5648b1371726882e8508fa22617223cd3274c75acb7)
(br 90
(k 8 15 0x65827c54cab344ef0bbaa62a6558bfb122dea48488c395b19e2ce33ca9956cc97269824cd30a19533bc3521125bcd3b3e5b45bca98ba8bb665777ac66459cb906b11e4cb22699560bfaee2ce5cb3232e2ee99b1654c1726985dcef2acd10b90bb15659c993141365dc102614c52e59909b3c4cb39c50c628a48b934ccf5ac2bc7383165e9a64e833c58cd108ac4833d8b2ee75d7566416f34c8f16f50d4902159b196699325b8624b905b855b124494907f189314b933ced)
(br 78
(k 7 12 0x4f82e4bb17469c990629e26582de44b6215e5fca49222de5d8ce9490d2912b48c212612a738af96b1962d65dd9b2dcb902e5a739c7245584cb3ab598a69804b68434a4aab21761675dcbd5ace7057d9f2ec579260cf985565772a60d662cb3ad6559a616b2ec15669966a183c8cc8698bb5ac993142266384a87b94205998e3dca1125590b5b1666462ded18b226cb85acd358c892dcd5)
(br 72
(k 8 11 0x12657827c558558f2b498e16b16b2bcab16b13e3165dcb72ec3b4b589f05d2922e4b731cd102dcab2bc2dcbb02ad6b2bcd10b315e0b7354bb314e70892d61662d2b286293e638286b59161aa6245ac68a922e5752ec2e4224b59e21726a95e6785384c8892f4362bf9992e459cb786656739c35431818cbd33c332f588510255aee0a733c49abed08254bb01f8af176559a218b5945d8af314112264d50b7a924097a33256c2f44a850cb39562ebc65cad616f524264810b7823b164a82f495224d519b3ae04c8faccad668812a268bd2242be5ade916b2eecd94d174b92dcd3)
(k 7 13 0x779561de4a84f8e70658fa0bb1162bcef664ab05d9324a9a20d49cd624691892acce869575156408248d2b3a4a84f8e70bb354659325e8735890738aa32c992e43bc314d504998eaf86586292622c5dcaf39c354628a69721725e99ed0826ccb0cf0cf68cab06295663809a2f5a1143326cb8cf8c723ec1956578558629ce15626ccf2ed6b)))))
(br 137
(br 115
(k 8 14 0x6d9a61a334c5a8628d90e0afe50972cc8ac8172d098a498499972cc65c08f3149368ca73c42dc2cccf0f4ad25385a8628cb8a7275e90539a614e4eb22ce96562c35ecc96119734630ec6865dbd35231aacb3216365cf29a30ac96d7a58d62c61d6167435434a5b8cb9a6c5acab589995b0cb0b318a0913645a96e6a84cc732e416e5a8a4848b3a5485489516a31416a26448b3a594d534cab66433c2d434ce956d610c396b34c16e558de9662ea34c156274d36f59d4cc2ac6999ec5aee13a1421e44e8e619613a3996a2bc32c4885996536427cb295e05c8ba26599039956c596a628628c49a22c65a4cb15f2c60b72ac4eb3ac58285891bd0f12459d664a960c6f40b360d635fcc38bfada19e0cf3b46db1a18a36d8357d53)
(k 8 14 0x4f8524d12ac3543449f1590469a25256b2accb0bb8d32dc1260e64d98e18358c5855b2dcdb0afb226785d8cf1373165b8498378c5b7a644db0b189d1f4b765426c34cbb13f1321324e96eac86f4d907d31654ca90a90b52dc4d98e33cbd1670c504eb5213aac96e2665845b9a633d6b0c50acad624cb719ec195ece8b580c765cac96eb582d454b2ebba6e585490cbab22d462834c8f19e2b22e23e96e16e5ab16b29d20b727424465ccca92548a496533ced))
(br 92
(br 177
(k 8 13 0x3a44a95b0e9564cf07b0e957c314284e51872cd832dc5bc624cbaee2da65d830af8831265083f86f2cce51910fa749b616e34e62c61cb89cf0fa2ee999d2314d303b58d33c1daf189365c15f255912da34e2d4c50a91265bb062ee9996618a306695af32c16ac18ad877b06b085485a8c48679d21cca92cc5c4e585c49524cd369c0549daaf966a9baa7385a8664a934430e56cd3199136306c39666c82144e9b22a436c698e61b631c32abf9a62e834ce72d4e90c59a63220db2f58933254832ce72d4ef00bad0b329e8b3ada1bd5b4d119e2d419e26c274b72cc2da4f4a936cc73b511)
(k 7 11 0x5bd935dca98136678fe16665bbe1aa1a67492a3063ce60d530d30bab2ea183b5a133ec1abe30633c1a760cc596e34d335dc2be60cf10274cb3c46c8559a6d38bfaa6ea9ce12a0fe254e7013e3f895364e71da4e86a84a84a9b2738639da48a220cf2342be599362a62da3e8c89cd27432ddf1fc1bf32e3e9a6136789563425fc26c69834cd939d9125409d2dcc73b51f))
(k 7 11 0x17550cbf863ace2ce1ca2ec394ab0f73c5430cc82cd6562d971de738196cbac61de15663a7e5bb0608d31ace9831633bc326558789b2099244264e5111254d11852c63bc58cd3355990749a62ceb2b160cf16318e7496e3bd375dc0f7354b707b9e26783a59d0ce9aacc813a73b3ac59a602759d354b732c50c264cb09d31c26478839c77aca48834d850732549d3540e27484d8c196e638c59a65e87384c9ca3c4d12ad6b))))))))
(br 186
(br 120
(br 182
(br 97
(k 7 13 0x18a2d4cb0c53642b42cb0a33a166a18ad06c93650cb55243d465862ca515a15e32c7d3bc6341ce3d42b4af1bc2cb7aa18365a7314d1050d590592d4710a4b4631cbb8350b18b9624bc82bc490d9155490b91b21abea1563bc1a46c936de8af95318f2b2de8cb5a47d05dab22e40c21a4210c5174d9294564a48564348de164164ef136de87789b05931626c24d436f45d04998354c35623abe4f8b5244bd)
(k 8 13 0xd10d129432660ccf0a199e7b89f93e5e8ad0678cb2f43bca19a232e3bd8518f1961ce32db305a9ce76ac65c8204c529218959d8507a1ce2a64f8b78acb2e55818e52ab25a462d897f4073b7a40af2a48ba0b31162eccb185354ad067af2102ac856481067ad2488b202e9a233c912e40b3116738cb3442042eca533c692f4f50d50538ab1fcd107d0f216a6c98a0af3446c89b31c1a24f85256b2ac16a0e2225a51aa459ce65a260ad172d38a98a488105db4e1365a97a7382f45d8fe4f9b217217a4f849824cb50b396320444916d28314792ece732ceb))
(br 175
(k 8 13 0x6586283a58571c2f2d98d9936c7a261b232c31ad98a51c1199615c70a50cc93a3a4bcb66ce826d9d0a56346359f63d1306c8ccafece81d65eb3abcac6e880c31d6d5af2d98e18274569967596363c2f24e85e49d31456b1a1a15e409d364c30d932d1305e9b21b21a4cb3ad9d65409f30cd91962d25e8bc89304988132ce72b40b22b5990618cb1645685ac692f5690790b330a6caf2ce867d79102040b3ebcb0aa69ea30a1a2568bc8bc93e3a2d385fc6144769c6149f06932ddd0e488ed297a19e0c3344e70bc99d69c6149f2f4ed04e86595a3665eb0a05d9964e8ad7745e58963559)
(br 119
(k 7 10 0x658d51d60cb186498618245493459d58c39c19655b1e156a487398f6340f268b3aac95a0d55ac60c75aee292b1a9a0b954c345491d609118f0b2a486597261ac614965c3a5850810b90ab30c7d5e42f2d987f14b1761a251956e698d03ac592459d564bd)
(br 161
(k 7 12 0xd119eb585accf5340cf63d530a73ad8b065cc79667385c58f17a2e4cf0688bd4bc3546785a97a15e68ad61663441a244ba629205d1aab89661b2174bd0a49466cc579a2de8678b89662f4b563cc358c0c339c1836cce70cf04d97a18d674bc9a26188edeb1e0e730c33c31a68833c472f4c36f42f4f765d59)
(k 8 12 0x15319605e9b2a9a261495e42f58b58c0a553432cad5242f26585c84896b14a3499e5e9ea1b354c32ed9ac6ca8728cb9850568e91c57918b0715e458c58cd9a9261597734c682e8693b4bd5642eea99a506154d59c5e55344c372bb8bb824ceb0eb0eb2e5790758b95e5ab44d5304e94d294748b903a4e4b5abf8498499862e5796cc2e22f4b919e3565fc5c83b59d5e4c365d637441ab0c697939ceb6cd531a71ee6e4d087357937217124c24cc3675b30d69b25c4d98b88b4b3acbb1eb1b2a0ceb5619567579312a98122ce869052b9a5c97ab18618d51632e2614d90d92f22e2b4b2e2ce1b354d856254d3d4c5)))))
(br 90
(br 117
(k 7 11 0x14b54cf52da17124c5b4812e4c516d05b4812ed8f16d29427c528bd26c2da498c331402eb1eb0ada26e5e8af93a5b9b20a9b2649829c438b692617ac9aa642817a889861865bade6982ed5f29605dabe4e96d584163274b75bccb)
(br 137
(k 6 9 0x18b584a9ada2da2d62d62dd632be699ea2d62f25ad6d16d17a2a6db90a2c258d9316d0afada4984d8b68933140b965c9357db352ce709b16e3542e4c50b734c1635dcb72d6639d20812e42be314810792ac314b933ced)
(k 8 14 0x3e51f306584a4832cef1dab781f4725e757c2e42f05c9ce439760ed39c0fe5690a3a60b339d8307cb1a5b46116d21593065a5e1da67ade0e7274314ed076bd63666cada28c16d39db332d4b0b92ca2d618abba663325c47cb0602858f59ced5bcc358c05bade618cb36410216e108e62be5d9a605d1e431654cf934c34c2e94b3659d0674790ab33c659ce14930c5b8b18fe1727acab02ac79122a485d033c558f2bc86cd531655bd49205bd33a6995a39252c5d86d0ef16b2edad02ecd6922698b214b176de82eca5b7ac49122a6069ad6deade7c97a0812e4176af8afaee16e2a6a1b160c52cc51ac6679da31269464d632962c6c58d38d138220c33cb1868af21dac49722f2a498e1de2dc60c4bcb9156c785c855a9276ade1b2372d68d12920f22ac6ccd119e3654b058cc59da6781e4c50cf18a559ce31e5ac31e39db310e499a6c98c78a4855a0d14ced5bd535b4f5)))
(br 114
(br 117
(k 8 13 0x13a4d94a2860f71365c9535b426d4b2f40fa27450d9303d983274b6ade398534a50b91fc3165eb6a17a3e82f5a512f62d6d214b714b0bf0e72e46447b936b685bcb297aaf8af83b5632da57c850ad17a2b2769891915b4afade5b9b615a2e454ce9b2616d5841722c4a71b32da1745b5a7322d5aa6316585a51d30b96ac36c53073aa653b264285e8cd96e1c3644b29b6b79a610a2c6c9877a9634a1932dcb90af96659ca55842f20b9694b3163284b75bccb)
(k 8 11 0x2ee36ccb0ed39c1ce99b8e2d61bd2dada85b8e769db32141b62be3dc36c73b2ed98ed26d4b06c8c189339c3725e47d214366658c25b85adb30cb14c7693616b6cc0a6d996b1fcd364c0f76c4bd0b70af96d1fcdb09d34cd90b596e4bccb5bc52c6259305eb1a166b68a58c486d9da0fab68e6142659cee381b67bada18369c76864ddd174e70bcada65b721962dc698c685b8cb5b4850ef0ed2dd6f63c172da86aa9626e568615dd0c7af2c4b1a2f235463cf717932d6d2bd59))
(br 108
(br 94
(k 7 12 0xb89366d9590749368996f0e6ae239a6d4b6b261d2b783f864dc16cd59026cd3316354a99ce3a51316d26e14ec5854d43029c5354d6d64c2be62cb926ed2829dad0a714309d0de5996e52ade7590a1361ee59826c3f9721126dab219e1662a64d9ce898378a73161b629d6f01fc428de5983f94ea99d6a5873857ce944c35473807f194b744ce956429c565373acbb)
(br 78
(k 7 12 0x30cf515f099b8e4456329a1637443e4af9ea0d35dcafab2ce83e57718a1b669847cb350c44c2c2c1ac6d68ac83e4b713e29b1ac987a9630e39d6c6ade3985c86598926ca18bb9130933d4c552c34c0fa284c59d6116294af9ea5b81632dcf56b48107a96e7c81ead285bceb284b752485)
(k 8 13 0x10a17e08fabec394329cd507389f0699ea6ab4e04989f354f51d665830c4f84f9aad38f7244c506191e19e3141a4c354c13e1647b936638a19fd584a5030ca70a730ec29aa14e14b24c4f9ea3acc502dd8b0b490262b0a5c83d56f1ed52c30c186a98e6186479f216e61c47cb38fec283f8b795350d492945d05985b94a3151318606970462cd29a25c834a689727b85bca51ab2de5e4b90a994a3685bcb714a3148108114b5bc3145caa6e09493ac7d5b413e0c517452986c3897b6e17614aa58a99373ad7703acc552c16e18930ec298a7a98e0c3244245853542a6758629531640bab3b0a5cada1721712e48505b4b331432cd50cb9366ccc704d86598ad69712e54b58d4d)))
(k 7 11 0xe919315e7397203e4b934ce718b1bd6545c9d2898a598b0a998b3a5951850b22965e9727585aca9b0a01d2f46cd8563418616b6147c8d3286579aa3165eb3aac83e4d517a15334dad07c85d97a6980b3164bd15417a449a6162224b7079314d5674f5)))))
(br 180
(br 84
(br 182
(br 183
(k 6 8 0x7b9b65d85f85f9b230665861cad5241973655f0ad524b70ad312c79c206934c63d87070956a48444d154cc3)
(k 8 15 0xc33bc09b6954d0da2dc57c2acb7069abe2ceb19b6429c216718a73872b8a5342ac29a625b3085674558ded08ce8ab044ccb57dc50534c3364728618c539db324c57c2be6c8a49ce3940e732d7f30640b66276196af8c48298ab535830cb0e290a2b439d4d70460c56c5531afe8e524c0c539ceb17f4ec8168429a618738c36cc57cb185688524c39c6f4c31759d06f4c359c1ca65abe0ce9a2618cf58c6918956c56cab63ddf3c42cc6193f13e0c6986ed9a518ef48d282dd1f31ce10e709f18a36ceb0d93854b067b464bc6acb3b0625e067b3ade9e2c7ac6c58c689f0d31caf48172479131a26d9c21131ab39c44c73b8a498c58c30eb226344d917a36652ce736c30d1159c33a0f66cdbb29a6d8758c3445770f1073da36f42e5a90b91c2c9bce226308618b90629e238461856cd5b125c9ce1c222229cc31892e4d11ab44db363d53))
(br 198
(k 8 12 0xd11759d3c430cc5a7604e9cea996f1e275861d5f2c60eb2f42543dcc5275531bd0bd1a26db1618aa691104443ace92758b2de04e9ce618274e73ac33aafa26a98aad481d674b5208d1d6748da80ceea8e93149d0af92f2b69d95ae2af2ca83c4cb0e9364214a683162e9d25349d08f2b4e70bb8bb27e2be2dd133642a689b1e3122b40ba4e953534e73ac5aca68afb320db2b58b0c99b663d534ec2f43994d18f33262d3d02e9d2bc8a18399d206cb66f49b953465c3157f625b558cb908f8ca1d247c950651ca50d5309d98f2e41565f88f98632c5bc2ac61aa6c78ba2a62a6c5830d5308f2e4d915318611e5ca7623e659b6047d712e461aa64991a1970639d2bfb6a6145dc112f6865892cc8538c754d9d16f11f31c30c5b94e13b47ccb0c431c618cb2c49d11f2860b19864eb1617747d6f0b5b160db3453b0c32d619e30c9339d532b4e1)
(k 8 12 0xb79533164ec316758a9a761223725c8a99c28995a0e15ac5693b04e9ce4ec13abc8c3b5689aa632e1ab6f463c6d93aa9870a96c5b3a08f3ac3c51311327630631e788c758c5bc58d8b1a40c73122e885364916f407d32c6790a3164ec2de75b6272862cdaac63169d874d8b674bd0b78d33ace96a4196af805273abec5863c2146cb16afa2618f3321b6c5abe9d828656b3232ec58c7999316d283f82e242b06d8839c733a5b558cb94f452433d5f16736cb58a4833ab596732ce144c2441ee6c97233a30ea4967385630c7ac61963128985acc319eb1b7a1a130e5fc93163226c789db822d6bc972113276b58b19b3060cc4ac65dcd96f4910c3ac62fe9d8738d9ac64ec9313b5acb96d4f105248f36cb583648891e39ceb0c318a30e478e74ec384c796758c04eb3663ce15e51354d4d)))
(br 78
(br 198
(br 112
(k 7 12 0x2a662de918b3e462cad0b09ca32e50c956d461418aaf857da356cb1833ad6b08758d30c1a3e2388fb5ec584a9610ad0956bd8b215a50bb8d6afe298bf94e1960ab31c17f24db52e4530b5ac254ca721434c6396307cb3a614b1b16172316bbaa630b261ce58c153674c7196ac8c58d91966da961b630cd687498965cc1860d1f32c30c538b587c98a614b73656f)
(k 8 13 0x13b0b79a650ceb034c63aa65e8534791e2628628d51d22240eb22ce92c4556a41b29d91303ace913f2f26c8f7314550c515a6a435a3e4c55846965413ea685d19616e7280c3584f157ca18bc897ac2ca9b2093316d2830b2614d314bb36c15b3156115a2be2b5850ca98a614590e92f421414314ee39ce1612dd3b1cce53ac15b585a50b08e932a6c8cb57c3e4749a613e534c544c774c488d07497a628352d992636d4b09316e32a30b2607b98eda8bf96b31eb098b695632e4664b798b16f316f8862ce9312fe8c78389aa0af34a6a92ad48332a1b2e0d32bee98e2911326f4b1632e57c6cc8d312bfb6a0f93540d22bc6192a10a7c9b216357c225b51e90896dd8b14354cbd674176cb854d9316b2ecd30bb1e25fc7a4239996755f61559))
(br 194
(k 8 13 0x2a62de5b8d3032c733842b65d96f2dc2b25d9a65682becc8afb16898c48664bb57d3b0cc98b73c63ab29e83ace918e2760c544cf1296a9863d955bc31e468d31a54ec2d664d3b3842de2ecdb31ecaac2d6864c6cd1356c4ed8900d52edb327c0f16cc5932cf514b3855f052c8d0e7244d51932967086a9b2ac8af83d4d309d98a2b2639c2c9818f6cd9531456c61d9557cf154c4ec0eb3c55f655610d513e27a4cdd332a3d20ad1f2e2ba67a9bd1ab3843d4ac82dc399eaf489d8eb32a0e73545e8d956457ca59eae99bd0a5b56296cb9c22383c5530d3564bf62d9d)
(k 8 14 0xa18628e52e45acb18d31632f25b9a912210a70852513149384c706ca861b2488b93c5b50728f93544ecd698a0a717f6948529670830eda8b198a7c8e50bb2960e15fda5254b958417231ce10bbb12a583147297278aa62ee19d6655b0f552c0eb1d26d91a13e32df90d51993164f82ecdb18e1b639cc374c59c2e4b332da906a8d963c32c31c6ab6a1aacc9267a8d099936a624664695636755957c2b23d4e7039c932b2599b21e25645bc2f4f1354c350c172b086cb160728c712f3658b694850c714358474d8b0ac9d6354364db0bf9772cccb1cc0bd2e4db0af1ea6a8c2c98638b117a12244c31d591ea6a9760d9292e298b1773d465c3d4c75656f2dc2fe62d5f2ee2ee5843a6ce96162c5dcb08448afba66f58b694851b31561723dcdb64c1b53daaf8bd1727a83aad99935dc33a64d77172cc8ce9672be0bd57de962d592ec36c5dc5dd8f3d43d46958f5656f34d3d)))
(br 114
(br 117
(k 7 11 0xad296193634a58b69c2057cb729cd91cd8b02dabfb26196384ad850c5d14d2da70b6e2dac990a1b6a5972b083d832a56b1a35ab6b66039b66b698d64c3645ea96a989e82dc6da7a1a70291e14e32c568408b92f44bcc78518ad36d956b56f)
(k 8 14 0x10a4885b98e18d52d990e72cac582ad8f1bd39cf1032cad0b7244d518d09115ab6b262b22442ca36cab62c1b6e98cb58464d532141de488b307bada688c49b50812b45799678a760c9ac26583bc4d996788b68d99b61267781de26cab32cf1014e5994339d3d0c5ada3e86595ad281e53d1615b5931cc2b45bcde8354c49ce398f70698b72cccb4f434a428bd1432b58d1b90d53649d8c78d53dc1aa624b332d6d5645842d66d857cb707d36cd906d94d366d79ce15b584cca76398c685189b16d584cb05331a38eb68e6c9824c4d996788778a98659ce1266d936a5ac65c8c58d52de3165bca5b0a6b43445888f8cb0af52c2a62e51f2ca398c5862c47972bc821cb92dee290a56b1a0398852ac2dcd12441cc20c9d8cb21434ca70cb28cb904ecab14b08529cb962c63cac8db54c16ea48b397932d6f2b56d0b68b6b4a4286da962da52d53534e1))
(br 108
(br 94
(k 7 11 0x4a9ce5d8c70d313e31d8b0e71ee27cf10d31b30ba354748852cc2a6448a99eeb197212247c2dc4d90a04d9ce429b615e0ba789769d8b78598d50d527c27c5d3c4c30a5b122149f82cc4d85d6f457c17442ada4f9e214eb786f464d8d10ad6829c5d16d214e754ceb)
(br 166
(k 7 12 0x724d2ada5c4c50dcada5c4b91a50e16342cc9d9a11b6ea83848d0e11ea4a8539227c852d631eab88af96b0e15dcb68c696b10a52d6331c31a5c4c516b2e4f16d43ac2c6d69720b1b4a4294b38435a628b95b56103d4952cc6b4b90b319b3122eec6972a5830cc69713145c4b93c553)
(k 8 13 0x709590f25792a06b29c628ca95937a0b2d292ac280db31e32d611a59507492aac8578b08618184a732cd5314e10af0d57a463c62cc52c21e2c282c8d15e59b0585e547c584c532c286584451a22c20f27492ada972c682bcbf06d0c3b16c28369f25380f130c7d674b08788f50b1a76b090a1ea1e2618898479ea1e26194e469a206dac244463cd29853546d09f0da0f132c75b4a4083847ab0a0f162605070ac20e13e42bc6d355a50f10f70b41aa7c8b0b0a70b1a4698a1bd0deb125848d61458420ce720417427c53b120fa62ca1ac268972b682bcbf18f1ea538a186a98f3d418ece8469aaac92a37a10a7a86a8c78b75c4c288a12229c1332143e96e36c730d53dc2dc1547d14b1e24693e2c8748d291a3326f4d5171214810599360af59cc59a61632764995950c952e53d)))
(br 182
(k 7 12 0x1764ec4f84498604922c22c249022240d24597a2e42bc4cd3f0349166598a738e48a1b3a0e2166489ea2b22441a47130c23432cc331431eef96130a196214bd2e4cf0488b21222041762449310244b8207a9222cb0a6a8674bd0a32344487787f11a5c838ad9a764082c6ce9de31464c39c9d8b1986ce88e33a1b9675496cc2b455830d6328d7f07b9165fc578de27640b1e1ee1222359d042b3a624690851432b4b9564d1)
(k 8 14 0xbd0852c4cb0c195630cd50f5276112618ac99ea1833c6388b6643d4e98c704596665b0e0b11726785999618632cc758d5f1492263ac0aa28619ea490a5882446d3141123695a7a801647d5e4cb1aa778b18d550cb10638cb12240819d58c7d32d492b5bd032c8d0f42d66590a2d622658d8f5c4b953417256831624d8f2d65e85c95a7a824cc7996758674bd0d53bc6655f565850bd022d5f63d610851892f4163234c3345bd074b1e0d1584696542c24a88d0920cb3bc851131990e76cd632764985d8664cb22c33c9b1de1960944a98ac78b18196569a29dad65c850cbd0d504f95e5e92a28633a618cb1720c295e389aa0d22e4d12346147489e9852e4ad5658d))))))
(br 120
(br 183
(k 7 11 0xa917a6796619e65832c8d0cb3bd590cf1aa5646b4deb0a0d52ac3dc2acd50c7b1211ae2b7a6c4cf5b4f51d60a1b126885653d0c3b4a18f189294476f56d3d4177372c4b7a6342daa480a92d56d58d8933c564d52f42c65653d0d09c716163d632b2c68de8d596372463d875b4d90b6851ac629c2fc5d63c6156b0de8d22ad5932cc3)
(br 177
(br 198
(br 172
(k 6 9 0x1975e463de92f44ece505e8d163cbca8627619e13a31cbd1a2ce869c65b3acc819ebfb4e32d8f57c5e46386195e28cef)
(k 8 14 0x5c58f0c51a20c363c2d6f4b3a0d1054b3a5e986b8b7a31eca8d20cb3946e4a90c49b26e5b5074b1e14363c29a598e918f1b97454365cc5b6a1896f5cd5c411aa18b88d292a6289d873b065ac3158f3bd610e71d6624768366b5b129d9b95e4b90729ce27662cce95f684067952619ce4eced0bcb2e6756b16b1a23943ea76abea982e5971ce0fab2edcad6042952739dab88152235bd342c482a5cd0f72bc6259f0877240b8952fa9a1625e531428c468cf0b32f430cd102bc61952c18deb12b8b3a09996673839d3330c67a86c7ada1521d118af4b3a0cf63c06ca9a61a86cb867b161b20cf22ce97343ac624534e79b261b3ab88748368e506cae2344c5624394469de1ab19ec78344cf5ad4358463c314d133a0d119e31e5c4d9675b9068b3ad48b8833ca36f4d086c88b1ee6285e8d11bd5c59d1a130e0e533d8f50d895b4a5))
(br 182
(br 222
(k 8 12 0x599ce19e312d98d58c9af2a98678579861ce33c78c4898654b06b3877d9d2ce16b2ceceaf235a5ad8b033c2f454986dcace19e3bdad60d970cb05fb4e4986cd830b95acc30cb0932bc2d6578a4b66f59cec3814a6c93634a684a91a13662b45248d136d3833c548de26d890eb1ce2661b2355ab30c146b88b90769226199ea1833ce19a7312cb8c4b52b3815e6193332e10e2bc598a313667b12c5865ddb1831ce2e2344a4bda0489c9164a91ea67bce0c32345182a4c333caf14931254db36758f)
(k 8 13 0x638cb0d91aa1aa65a761831265a8c784718331e1b2314472d436423d970a911ec1b4e5982a48b0ceb2e56c9b0b90b92a41725489e49996738ce8c78c7a9a5c99e17e0991aa5e863d9d524d68b08d55c4b50cf1b230663c830cf2fda71ad044b3a0fa1b49363c12622cc519d5e56b32c6e46ac34e11a65b1edcae20c7966528ad5254d0ed684c30a1ad63067687698318361c7b8b5996a682cccb1aa1aa408a198b5ac2d45c9da4480bd1cac1acedc989685b1))
(k 7 11 0xc187b98369464cce877b0619d3bd7f6641992c439c6197256430d8f3bd610e715306ab0e7395f24c76839c67bb22242e5ed0a932e674ca96a3da1a91eace9952d5990678c350dbd63d710c3b4a29235a394a48b90e5292528b3bf2d287698f1ca60c33a54acedeb1206c972428354c30b91b56accf0d561c61cc79de15331e3562ab3ac4b7a0618cf6f4a90cf0c3364a5050cdc90ada9cd2e5a55c54d)))
(br 159
(k 6 9 0x226b886a86c9ea05998e33accabeac824d8315f364eb61461c2ec5c8599a2354e70b91592ad6b05c96a31c6a84ec7390227610a2d55f24cb59b2d88638739a211a3bcd56956d)
(k 8 13 0x5b45b44ab7a30acc8738c716b32d8d0cb068996b5832ca90ccab6629ce898c282acf75b418a344ab1851b35b4e761c16b3bc5ac1de6a91a2b59d615993d444c36426d4333a1a532c2e2bbb7aa6ada056aa6565856641cea982865ead6274ccab2c69861b2354a68deb0a053af2deada1672bed9854dbd0e737ad9ada4981727156d33c6ccd10ad664a50af02749b634b91aa0c4952c69a20af1676ad850b55b42dad5b1a0ad6159931416d2f25fc9354cc70498548deadad9ace2da2dad0aee0c6926ccabe65a2615e31acc8b085a89f31a578b09850a5635993645b430acc9a120419c624226ccabe4e926659d61776dc6ec6dd9d19d65d931772da1de1976755f665850579855b45e597026ce55b477afe1ca0e56dcc2ada3bd770c58eb19d7459957d8d5654b))))
(br 114
(br 204
(k 8 12 0x3129eaee03165796ebba7ac9ab2065ad67c9ad1da1652b42b6bbac29e8d68ed0ac95a58469943143197286695590bbab2b28c29eb262a5630c69960ad96e6c8508b332c14263d896355919108f9f27042b224a92de8524ad3b462c54c8f8a98a36f4c59dac2815a50aca0d336d1f16309d34cd90b19425e4cb634e106d9a60b74f55f0888b936c444d30ed0ed59434c3125b9b29ebde4786d8538d2989143634b73642cc6352f32ca50cb15f312c68568d9595ad3ad6f0a1ac21dac29651650d52ca5e58d5dc356bc86a8ad594634b958c3642b660ce712f5dccb3ac5bc76831ced6147f4d48c59436d435ebf9616158d5654b)
(br 198
(br 165
(k 7 9 0x3c8738db3649b1de1a229a624db1965481e4e709b364156678559ce57ab20cf56434aacaca2b25181b25284e942638b096d0c705d23cd92e4db0ad1aa30a508b0af2659c213a1525c8ac853aa62a65847a5c70a18ba3841a4ad936dc9726c82cce72de12f2cd6132ceb)
(br 183
(k 7 11 0x564ab0ab17e6d81a65845dd532fcdb47c2dc2dc5f9b66c81b66cb72132d4856ab2b285dc831772dc564b198f23ebc8b19426584ccaf83658954d7911f2c2c596d0d90a1adac7ac60f20cb7858f0e11a62b65b9b2ac9721a617e32d2f0889652ee69863d630c4ac20f6af8b098760dc319515f58dad3642c6bc863c9d172599965b8ad9632a62bee3815a284732dc5fa220d914270dcd0c2c796536ceb)
(br 177
(k 8 14 0x3a59116d6e42f45b4708dabc8354688585b527a4cab213270b921f23a43846587c8c25cb620b726e528654ac93a7585b8bf38414a9e87b97a0a60e11246f274b93643a43b4b90b91a632ded0af1c22e44906aa7604e9967393b385c90990f93843069d8dc8c25cb620a54ec254b69c20b71612953d05290a4e9726c8e619634c645a50bfa7a0e17259154c62c62d535b4372694b90d2a767c8a9b121b274af2548509111a23b4264578ac9c2248dc9791b52da6bc7c9617e41da70b923c8b096d6c42f45980fe598cb24cb90c70509d63844d96e4c8d13642bc3e4e11c716d4ec490b69722c2708f219626c7083c972d885b8ad9361ee60caf04e96e16e4c8b53844f42c2bf8b5274b9364731790b693615b1ccb72e45e4c59c21c91f250c7258b3845842e8511f25c9a61a72c2bc9960a617914cd19ce0cb14ca53ac6107c8d59d2625792a593)
(k 7 12 0x316c19c234d6b0c5ab2166b0ada02cab2188595590d54ec4906a8c70c736c75b0618b3ac62d5934c610da96d7a46a45b4c1ab2248b681a6c5ad65b5597241729d96d6c48569457ca916d26e16b62c16d5acb914662c59a76b08bf9830639891a67498b5ad5964c5345e454ab62a6b68196bb9ce0699ce70831eb58e1725a52142d616632d7739c39c658264492bc32c5c8f2428708c70b59775e4cb1859356533))))
(br 216
(k 8 13 0x5356d0c59d618558464c64cd55953b14d0b30d5535871872be62ca902b4e13e4354991a914d6e4b90b921454b4a16b316b0b26b6a7e0b969c2fe9eac21951c29baca0b3b06a685c9832ce62da15b45846a8c48b69f229a5b4d93842c2a68d09835b4b91cc0d96946f5531536254d1671a1624d298b0deb1659d535b4a91651671ab62d6d64d630658d95b43b437a7686996162d850afb8a2b4768569651b232cdb5b4e10384bf19697852460dbd1ad316d0ada2da306afb0a0c39a64785b5e91d2d6aca5b8524b283b5857bc8f18915f32ac285c86c966b6b8634a57cb69896b4db3ad6f)
(br 183
(k 7 14 0xa48e0ab2de8ed06cb16c28ac8772921b68f85b8db3642dcbc8b1ace65ada056cb73655930a15f0d956460d632dc2442b4a9161364db5b4b907097e14a65856840862cb19594f4b694a0b35b5c30b309d10ab1b5a6c827429ac61725999639a336bb9a65b85247bb12644584528c3b16c282fc810bf23c364b95b46b56536ceb)
(br 165
(k 6 8 0xc2820cab5b4372b686585a8cb39c5b4549b6b1972076b16b28bb98b6142ced39610ab0c71726db16b69c212f5841da56ce72e4eb)
(k 8 14 0x2dabb831eb6ad618f5b5772dc2ce316bbada73ab20b2ab2768a48b398b5656d1591da1592b42d6ac9dac28b29615345242b24089913b2e4525e11843e4568997242e43725ca9a316b089d8569726a922b68e6159070ab2f0aca2920599aac1832e2fce118369dc962d59062d5912447c9d85e9ee48972b690a18b5b4a94fc1d15842dcc1ab29e85ad8b1b55e56d0172bbac29e8b0a9a15b2f25cada2c253458431c6a932b6b921661874dc63a923e43b4584c1a7aac8a696d2e49102e43d25cb4ec88e685c92ab0a9a0b96441e52dca5172565614f4166b08d51b91aa584b95b4d92142e44f49d18e2b66989e96d32c26e32c6aa7635e1aa62d6d385c9036daf316b293b1832da35e3553b2e4910c88c8b4e17256d61534534b2856d770db7ecacac29e8c58bf9332b6ed82cd8369d6d3647306c98953459c6e54d5b4c59372a563))))))
(br 198
(br 183
(k 8 11 0xcf1b6598678b734c2555906999736c312cc97f2dc16eadab27b8b095916316372435447b0eb69863121aa7c9850a51b41bc33ccb0bf36c19c564b285e17e23d6330c8d0b90b196e65818ab196e0733149936c564c18acb8e63cc3274e10c79661326d862d43047b260c6fd8db58cb70b30c78990de599b63c61612bec394e6185b5870bd58c3dc5c5631ec60d7f2ddc316118a3845c8bc9b5624af84bda50a72caafb163361a6888bcb1ecab5a06316d1e5872eceb)
(br 165
(k 8 12 0x16354c5858b15f0cf18eb88afac289836ad58d0ac6738c28b1aa675ada3321eea985c49fabec58dc8af0dc9669fada1d6161274e744c36c24c678cb8d136cf70584b69265985797a0de6d9d619e2bc16a67826c5491236a5a926599ceb19720bd2e42945c9535b41727b82f4eb57c8d09d2261975fd630639532f5890f90f72f56d26c1b52e4e70b933d4356457cb685b4ccabe18ea9b6618e33c7582c69798e584cb29412a5c8cb56423c1849f09909d14cc708314232ca90a909f0de4683793a534b936ce1)
(br 177
(br 201
(k 7 12 0x284584a518e0e123495024caf354f902e49b22454c224b91fc2642dce90b950c832f44f418cf713a172cb87585c4e93165e4b934c172b8a8613a708da8c5bd20a51662982e4b32d5710a53456d214132bf8b88d69ee2da7ca7a1533e49d07c9262dc6d91a398734e908d67432831646b9a4f4b905e88d2e416ed395336ac4870b3abc8888b8b1262c10a7098e33a63d535b4a9)
(k 8 12 0xa992a2f454c888bcb12fa8bcb2a0c318ea694a19d31c674a9979274e117137a6c4ce87098eb68638de8d154c1bd234b93a43859d13d31631c1ee222f3afe63d535b45fc2859127a1ee33a7085c8e16d4c70afb2219e3dd7f54d4d76c34eb587caf226e12a344b91fc32c9797756c36c3544e8b698a738654d53e412a6a8c731670b061aa5842e4670b96c4f70b6ac22942dc2dd952da2c22c2ac96d26c09d1f25bac252a2626e17a4e9d639a254b69c211a4f42b24e8286dabd2a692a2b25b4448d89ee5e8d10a687494a46850db11d25eae25c90a3225b4bc85e4b691a1d25eae214d214748b69c2179385b531cc583a48d1792e5372a5a5))
(k 6 9 0x385650d35ac1aa5e8d15b457ca90599ce0af11ac185c9a6ac9130a696d2e4eb2ec4dc62463c59adab08c18b698b14ebf96b56593))))
(br 204
(k 8 11 0x19358c1c26aa961ee2a67a84dceb1ea9f8a98709aaa5b0a15964c5493f11314a0a9384db0c75654b2740d307bb262ecb75dd590ceaee18eb28bf87baeeb08a187c8ca96a2c2d296e1613dc1eebb9a650c7364c54ac62e204d97273a2605aae25c9d619e7aa962c2564584ac9862e214e30c5b9b91895dd8f189186177724ad96eac9ea1762b26182bec2a222eec482b2f6993295612dc13a585a50b8b16af8548a10bb142468a51852758936ceb5bd3d)
(br 183
(k 8 13 0x5c98762c62c6545d937186b297a1ad6e43dd590acac261858c564b1abe1a658d7718760cb71610a9444c30b2b162caca9830a5176bb8b19952b62dc58c7f57cdb3ac16e264c4ab27aa7a0c7932132529963841164088f3ac0cb234f50bb96332ce107517a684205c507d11e4c8458d32c688862dc930a286a4ac27596e1b11aa7a8e133c060cb32ed870b33dc2cc5844cb5a699d615258423c63932709b62c60e158d2f1612fe111264444a75958730d6d)
(br 165
(k 7 11 0xa958c58d7153456585067ac6b687b89f15f24c36caf9061b61ea3798a06d8de7b9132a43dc33d6369cc7089aca0db5c45e86d9596159d1635340db1b4c50af1ea1b67b91a0e725e578c1ac6e18b1b4eb69aa05991f5fd6d2b216d31297ac6b0897836d852745dc5958309533c1d6b2a5e57834e60d9d25eb696558d8b)
(k 8 16 0x2da0e15b54d2b602ee6395e16d34ebb9eeac96e2da73b2617a2862b2584b74f4316d18b91a731c5247cac2b68b886da6e12216e70818a70ab6b0859c2946756b5fce131c35ac88c395b58460d712e54d1ad18e56436c2dcc75945dd614f431669cc707d4af5c4d515b5856d1cc6442dd8305c8d798b2dd7f2eeb089e86a93b1d65eaca0b9171171384c76d404a89e8738e1255e92e5ad1f2c8832ed7972b8b4e07596e5286b4b8b725c863cbfb5670ac2a68b3873ae20893ad110bd6c4c58166d3ae26a8a68f506d0d3b3aa49c2638688c7ae235a5c5c919d525615b48504a93d312322b882958916b0deb88678679d230c2d6ce9c2d398ea68b382ce488c57a54d0eb444c58b38b8a9a0cb6741963e967534e131d6d2a563))))))))))
(br 158
(br 174
(br 157
(br 175
(k 7 12 0x1892ed8b1bf176bb8df8618e72ed7b17719624c16a6a8f165d631532923460e729c5db16b480e72d4286fd976d39aa54d8961c2a66d8598564a1166789960b3196df9260c597216e6ab12cb85c953159354a73940d5704a1b462da1aab48354286c38fa0f5674cb68c36d8b2edfb18b31a3165dbce30e1522cdc10618db70d8b18959466cc59a35a4bbb7e18b5b458d7765d99)
(br 203
(k 8 12 0x50d593120c1af606f5ec9f73cd18ca864ca1af6ac8b184f992c0b86788778c4ab61956142dc30da1605630db06dac6d499330239e32657b12bb861864b3a64c192d0b02bda6e064bc21323a4f10c6b5e6a861a926057b1891ee1a564c34ac9946326599cabb878830d375dc6bc6858356416e6bd836446446847385b9860b76bc73b225c8d085baca11e2dcc34dd8158da715b064ab6558d19aa5b468460cd0bc61aab29ad58c64cce9811a1624d286b59d6bd776645dc5b43dc30c7bb5ebdab22eec485497b6058b)
(br 195
(k 7 11 0x2920c8b3266cd0ad2a186a8b31992d2a18b498162d6d0d3a920b29a16758b5a57b0e684e9920e92dca19aad387482b63e9967281d2f28f2ad2d18a1ada5c83a4b716d31aa19aacc8d1856da3326bb82dcbb1eebda6e2223244d96554d89)
(br 187
(k 8 14 0x56c326f29633dd610455a43246a8354648f2326a484dd49137604b4b9e6945a4a486d9f70bb6a4d2b3ad78fa2c6026daf58ca90619762f49d36c584b49aa478548b193a15e54cb1992354e93bc2ec674f107bb3ab48ce83245cb5ed39376042dc4d8c19633a46fc5d8c1b5e59868430caf2ec7bb161aa3259d5857b199149199794b31a50f7222cc83dc55b8ab4b16b6856cd90e91b25486a8618c1976648648d515b365990508b3664cb1c90bb3521d25fb3a34aadb9e4e81adbf1231323521526c9865d873877b3ac195e1ba64ca986a85b85c9b66ca467b8519490d2b3216e5a460da57ecdb1a51a5265a10ad85c8508b332cab1aacc82ddad62d2339589)
(k 7 10 0xb1869d6315b625810c90cf9865382dcc30c49924e830cb72bcbb1eebd85b5891692dac286188895316133a61b125b5810b4b0a13e3be56d896042b66a9435b5930bb02ec50cf75a5c90f7675890c3039dc91dafd9763927badac580f727c1aa4e9ce5da8614e14265a260bb18b6f49d0df94e09f324bb2bcc35ed57)))))
(br 97
(br 120
(k 7 10 0x50d6f2c20d95bd771950d96345583254367467433a6c9ce4c8b68306cbb3a7785d88b0de32e55d8d50cd55640e773d9d055d9962d6d18750d530d4ab21aa1b20a1234d55659d1a93860f4768648a916a159674d55c5991a91da1bb3865986a8349325eb3a0bbba2386cab3aa4870d6f1bb65c2d45499e159284d55c5630c91571a1674324d09aab497161d5f)
(br 84
(k 7 10 0x18318eb1860d635bc13e5c830a6f5992e4e717ebb844d6f02ecf55bd7116f5dd231890c95bc292768389ea638ab972af82daeeb32166655810d93321c43bca196d445710ed2261a661d810b32220b9126598ba264e762553)
(br 90
(k 7 12 0x32423c9b16e0953162e2b7a461890956756f18962d770c757c62431cc908b18e88aa6698bb8df9531ad5bc5ea462be5dcb789996f54c57cbbac6286b69921925942e5112da6a9de17232c09f2e48d364364b711107106994354d1168c624365115dc1b2bb849aa6b0992758558b897254c136b19b22c25b9ce05ca861572e48d33ced)
(br 72
(k 6 9 0x2662b2b782ec8f36c29c558bd126222638bb95e6a813ac49b616d54c2744aaee88811aceaeeac84e8889725e85dca9a220c4a22319811c454d61374eb0bd1611872c6888cf2e4ed)
(k 8 12 0xd304594227c34ca754c5c8375430952c64d815e6a823ca715ece92a69ab21420793549519d11e2cc2bc9f264c904f95e22cb702847354c9b8234a1057a8634c9523c1164684596e5c9d6163166a98255111632ee54d612e4e702bcd32645e83c8ab91e18367455c8f65cd51a517a0af56456511355630584af95358c26c0f45fd536744aab26c8a98c4834932ac97a7382b23089934c30e19961d11187264d32e42b23c8691891c44c9ba1230bb22589062da12ee625235a41e45d8388992bc0f22259f34d5935404d62523034865471254d531216e1745dc9967559364f505c97e17b312b09993640d9634bbb1204a9125e8b79b233207a6c9728885e81e9b238ab211a33e31633b120ac9893658b1c55f0d32be50c60c6156f625533ac9d)))))
(br 117
(br 169
(k 7 11 0x5b4af96613a1262f4b339c57ca18bd0bd2cc5b4bf27c286538bf3742be508b18fa302518af96d2cc26e0fa4e8c19812cd890c0966b682749f1112cd5f2e45b4bf36c0fa598748b30a31663e97217256ce706247d36cac97a698a185b4c4b02548b50d3966316b6ac62be0a923d8917e4e8c085485491e152598fa02048f1f4a90bb84aaae479812d48707d1d215230e5a8604b506f2a44523c9334cc9)
(br 175
(k 8 13 0x1a61924f818cd31113242cc72987364b7197306183624b48fa6d8274bb04eac621c5946c91e598bb8d8aca1d2d68bb0e910a08b66c598db65c5d93a03f93a61c7296336458cc90bb9a30c62b88d34c8f2dd6f0bb0bb56417a4982cd8727ccb05993e649e202ed8b71cab83243658b71cab8bac48b19432b25bc0d95c4b71b62e25a5c562c850c188b66432462427c64b323ea86332b384d88d13e2dc3365b9a616e6482ccb18d3922768c49991f4db62d1109f16e1a724c5b8598d19b63249f44427d573a4b9)
(k 8 13 0x69828c478d799b65cd35bc2decb98734ab1878d6f0ceb2e33ad2ac63b55917f0579b2ce8c9834c8f6756f5942d4172579b22de332b1aee12a1da5c85dadeac823ce5595830891616042c65c8b1952768c48ce869987624325995bcb08cc832587624b91f41665c85b4b91f46544fc599632e4a95c4394b186956369c2e42dd6f60c0e5624b93b5590ef13f0d3b2eb18e50b18e5284d92dc1666983944097a0e5284d92dd6f594db06595b16a0d362cb182dd832ccd92e4584ad85a9a731630658d61365770bd1ba30622c60ca73647884e86c85393ac48c590a5cab2594e7)))
(br 122
(br 169
(k 7 14 0xb69433247782ccd539c3bcaf89f156638674ccabe18b22c7bb12678ce84c99d6041812a4ab08f2e45bcc38afb161aabb966c482b62acb50ab2a450c275bd2e59902cd7f244244b90b502b96a558bd2a5894445dcc88445c91116657104cb32c483865dcab987624674c58aee48e0b7ec084d88f09b316538679666c821488ae21322ee5bc8f624a93241aa33cb317217726c9d564d3)
(br 175
(k 8 12 0x6786791326c1b20f11723f96a0ce8de6c8b558ccf0cf06c83e9aab196e6396618b1aa2649515967431ced0d50931ce3cb0e18e9f86a93a5d86a8d18acb06cc86b5690d56258705eab2b18354cf977674296ceb3216e67c5bd7761c13a5b8a958cb32ce658c49711432ce0ce8ba678b196e6385c8991232542dc91059b3e4e9aacc8c48b297a18961c34653b3a6a82cca733c2cab182b242b3abb96eb780bd1f56f23c166204d529c2544d8b28489aa5399e08711e16a2baee3da12263aca1022442049d354b70b50a70636fc2d597274e762cd3)
(k 8 12 0x2142de6994e16612a6991633a78ab20d32f42bc699aa0b70d52cc3d0b722c34ca73643642ac5bcc734cb5594312c5854b320b934c354f1564b285a8bf86a9e2ac96569ce70e715219e3bc374674d92dd5905799e3bc354112cc8c92d418e579b25bacac1832c6ab3219934d8b2b613634c28cb533c34acc84e8cc9a6b78ceab65b86a834da90699aa5589b86956f26e665632dc9d0d309b1bc5c47258908514226426c9b93ace96e6cab21aa19d5641226a96e6c829263a225aacabb82e59b30633235433d8b6243066259956c2b26a96558c336b886ab121996755b2c6c386581aa694355896759956c196d3ac6bb8374bb06259f05d8ab354af50ccf19631218d2ee558c68adaee6ab320ab33d8b34d670ef0b51b2b281a523c4e9a6ceaee1772cab48274d31deac9aa0b934c6c8549ba19f2d46c8d56343542cccb5dd895bd23)))
(br 137
(k 8 15 0x524c09830cf0bbb32ad8ceadec48312b780cf3559d5bd9b19d12a1566759915762d7734c0995dd9926d59199013263b12b7836d6f66c332ce84a8ab2d26aaee69aca17774433cb30604b336ca92daa985e8cb05088f2f45c8b283495906cba21aaac8fa09b23c99674b336c1666a99eaf85489186a86a92627d5f32cf10624b78fe5e84d97227e5d8af82aec497230e58cbd54ca90c49492a41492045c96ab18508c09527299e768698698d96242dc33accaeeb19570ab0b7156c5aca1a60b52dc5cb320b335428456454966659e216e16e364679661c360cdb0cf05b9aa538678b894e5c9a6c5abe152166b68548548b521c06733ca92cd8954ce7)
(br 92
(k 8 13 0x16e34d8b03fb125085d89b10aa18ef846ae2748a98bd94226654c1cac48c48fa69b161a53644e9d20c59a6af83658b1a134a2289d65d4307482d91a694d90789323a49d754e708d015b360d362dbb16c255a51710852dc4d9660fe5c4e90cf0ed0d32ace91431a53a4ef2440fe254e706c8fe7493a88839cd31da3160e7724d357c724c9aee2da1b65184a9a6a9aae1322fe74860cabb3639c6649baeecb8b3af61373a4768b398b1676ec59ca99667285e8724d31f4d9625811531431e23a57106f5713a559057d535c4365590679535c4196d3ab2e39ce05aabe6a86984c9b633d772a61991f4a1854c9316e36ce93bc0cc9975dca936c5dccf3b430e56cd302cde92cecc8cf067ae27495219933c54cd31965a85789b1532a416e3e9b630634ecb85496a1522dc7d0a916e999666c9ce888b882d46cb4e34eac9ce0db3a469cb0af61373a41b6365af33288b2ebb8498d398b5b55360563)
(k 7 11 0x50cf118e1371aa7290a2ce0f165d4322c55c3c54329c33c33c2cea19aa5982758b1c331a6a9a6738302728f159d2317b3262f633d630998cbb4a5c59319734ab1b320ab34cab80bb3546c96e34d9d4cd8b058ccf2dc77a6ebb81b25b8649decc8364cb8cf50c28c5d96ec58779433c583)))))))
(br 97
(br 180
(br 153
(k 6 9 0xc7ac616360c0f11f4c95ddb5031eb197739ca95f417660478ace05e9e2a1869478a86b38364c15bd8319d039c6e97669ace0d934c635895bd8f0bb1e25f439c3042bc4d89d364d36745bc2746c9ea39d895dd59)
(br 195
(k 8 15 0xaf9ea06ca8659c63abecc83b27a8eb1e45b59709339d7d029cc10e77155f62c0e757c2e55762c16d24c7a8eb1e43d4b6b2e12673afae48af866430454afaaf83245babec59ea0a711e7a95744c55cc58534d937255d4315759d6d1433ce5ec57d8b3069d81ad57da90b97a49d0afb6a62c116608d57a4f50c70c71aa2e4d909db524e88a0d513b2745dc7393b7e4b90c4b1ab685357d07c91ebb9653d4610639ea172548648d52747d76c50c7a8c70a19521526a47a93abe8a185b49d8d93255f62cb0b925d82ae31c55952be89db165858103d58b07aba6bb8316e398f7b4c6adaafade2fa2be59849ace1526f42a49d3247384ed4317157c535b317b0f557ca1a462e23d4b68f49715ed8f07d0a9274c936417157c8d0cb8fa0f557cab91e7783bc5985988acc97108b2f543354f1)
(br 209
(k 8 13 0x2da3d43125385233a624b68c49612e5e919d2c2172c48c20c12ec7958904d84d93e5d8a74ecb2aae15a44cb18b187885d99f2755f2ae7a8568daa9a1aaabb7a163116788d96044ec624b2aae2ee5fcab8498cf58d4d6bc2e25c86794e26c1e24d88e0a91e28987a9763282ed890cf3a60c92ed8957cb2aaec58fa2922eeb196f0c5ada1823c4ef0f15341b6b7acaab86c8758f51a911660862cf5364bb0f50d89ea608324a73656f0c11b12aec599d3c55f23c12a6c86a8b907a9aa1ea5c9821ab4ec0c22e9ea4e9761ea0d92ec2dc2e9ce5c9521aa17616324ce72a45e86c916788c49a118b05d992c4abe59557047abe2beb1b2e02c57d316af9ea0c157d6d5bd43)
(k 8 15 0x50c871ea5bcc08c096f364664f106089daae1812bd4d1bc2b4a686c8b326cb9156163534c72a426c6389d83d46dabec597601827aabe3787aa46c58589a14ecf10b29c557c162af85e8f55c58b5bc5c462cb0b9e2fa585636041aacc98104ab32b7817a2c55f2ec1ea47875966172a1ade6082cc9b0ef31ca902a45eb4217b71d7158cf17b45514d15631c182588ab9aa316ed976604524abade1631b22c62c6c7860d6d59c6f16724d4d0b1524f16f43c4b082be5cb161527896100de5cb165842f4f157df33042e44a8af94d2a42de11e5c8c757cb29826985f4a91e23021c8724a96840e72a4b93e5636940db2e42c5a957c06c91e2ccb90f90e72c5a957d13039c9b162548d08b13c430a6d9769d85242e4bd3c40c16a57d17d534a958c31eab92317d18b0dd5f5b316f25432cbd91312a0525ecbd0d93e4c10639761ba31d6f3555f3d49d))))
(br 120
(br 183
(k 6 9 0x324b0a8648c3aca18d88d8b02b6aa60b35b46757d06b4b3525610c2b0e2c65a87a8304f5754284b56642c66c8304f56658d5c55f0c10cf08b182598d297a4686a99d3bd59)
(k 8 14 0xc39430c68bf9676056d54c5ec2866a8d79b337abd93a03bca197a6ab1a604c109b1de67436473a86ccab2192362067b72bfb1659d6d0d1b2e1b23257b0649ded6876b0aa68ce96d0d79b124c172be99ea183465a9823540d9354b56c40f53046ab321aa6cb1aaf86ccc68c6b925c826c54b7a64859c26d7b18f50dbd02e4a92358d3654d5c43246c850da31b4316b689da86cc8a1ae2b082e45e99e05e99e4d9437340569aace9de50d330ce9de2fe6755f655590c2b62152152c2a9a1850c95b54d17b58453418719565db16155f1615edd32cc2e2a68739de1b239c584d19b133d7b6bc39c678738cf2346946948d57c324564499ce778c08deae254b3aa4ac605daee478ce86755f23c9315932c0b2cc9aa16d2a657cc08caab2cc8c0b0a0a9b0e778cb19e1532ee299873654927c36457d490bd8af0afb2e33d63655592f467450863cbbac61263246ca7654d812a557))
(br 108
(br 192
(k 6 10 0x1856315334c53458d370539a6a99520b92a64a8182bbab21775644bc8f58c09ea9aae4d8ac8529163063996f2dc11318d6558954c4dc638b9534a93d42c6478b68478a734d531530b70d31cc54ac614d2a5572e4e7)
(k 8 12 0x1671bd09576d775642b2de8b502249557c59436d5f6c40c926d6561ded55c1715b553088ada143445c958c05cb12b6b92ab95212331eb2861d8952454c31c5aabeb88699955645b454d7105baeeac8594acada7545649d584f90af9522cc65c8b09d14215f65c8b15f2864a8b323c2dad697e1a650c5485b966539d6b7833c5349b8c765d710a6b12ab8c48e4ab231eb09763122be54d7115f584ac818233ac4abe54d71171564f517104e88f2daafac22aeac9f2b7b1a2ca614565831492a40f65c85c9372a42e49b8d185dc9539ca485655f3e5611cd570c1873aee2ee18ebd976aca661492c2af89b8649e923d650c496165559063d65524655593d42a45988b17e1c52b2af94e2c230e368c3a9215934c9523ceb5bda5))
(k 8 12 0x5f58f18f0f55dcd3143143734dd0c7ac216d5855f15f6c42c2afb0eab85b4d305cae2b18cc82e56d625572a4284478ab858caca2255c8f16d50cef1532b211ece9573ac2eec48cc8599432cec4ada2a604794a63d99312afae219d34d593d56f09dac60e75b458c739de33a39c758478b3afe2dec48648a9132ce9ea69aa60731725487043791e32cef08f03d4990f53248f5943245bc679eaa99a6ab860cef1675b42da1ce3bcb534c316699529983ad8908f17a2ce11e6259d3d4d30c908f674ef5bc33c14230b9a5bc0c697739c779a63085dcd32ed33564152698cf14259c285370c38db3244d856425456aca12a5a8c22ecd323c61cb382545a9a6478a12e55730581))))
(br 153
(br 169
(k 7 10 0xc75b4778152c495963421c559bd17f159675911b233a19224c73b122c6638624c919d214136c49525596ac09a60b8ac65486c567316c08749de0d36340d32d599604364c6821cd35bcc0ab2c48b797718f58c64cbf8cc8c4b02c7b160c72cc394c097d34d675b4b9)
(k 8 14 0x1ca34c5f4789ea11a0af1d2638312cc942659361760f5674c10b916f15e53485394d35642d26054d2261b23b4304196c79ca166166728e9364b90c10731766c8c58658e618e073284cb64ce52bd590749135340e53163a4c71965c82eec998131c394394a132caf565832dc17d605711813d4354152be97734c1ca1ecb332c1ca18f3c4a932c69a261ba0126b195259996789eaa685c85c9b21c92e4354254b9304226c19770cb9726758b5a40e534c2e4d962da52143543e86a89a0d51bac795e12632cb90c4afa17b34cd51561432fa6a95e31e5dc234d50b332cb90c4972b49820d3169214b9364bb03d4d32ac166659720b317a5b9b2c08598cb2da0c12ac13aa1966199234bb0b316d59ccb3d459c234d92e4f1564e7))
(br 118
(k 8 13 0x2be4d8b72e432eab8cbac60eb60c215570b75bdbf56462c152ab96f44c5bd596246145bd6d09d8c5ada57cb95845bcc58ab8599b95bd13625b105bc7f54c7382daab96f1fc5497e2ae08f1664d8b758464cab96f564b96641491492a59952c57c54ade678c709b17e15f52423d3b2cc63805d63cb358ccf3c43bc3bc0eae218e23c0c2558c76942ac6390a5e823d572f60aba76479de368c486f09b2b44287591336c54c44d4b2ac638528694a11d46385099e5c95213b5ec10aa9ada31c0b326d6333cf109304ecef2e42a64d83d48f2dceb3242e4b382e5132a45b99e5a8ab854cb39720b958ce098b26d6d0e71561d6478a985ca9ab68a98b7a26c49522b205987339c535772e5632de5b82de549566781de2dd6324cc739581)
(br 90
(br 202
(k 8 13 0xbe8d8ada0cb2ae9d8a498b5b4226ab96f57d6116f0649d635e6c4d5867b1e5cac6b882ed650152ccb6e3c4eb4bc1d6498a90eb33278abe01758d5c4a9b922c20d88e92a571724f11431b15b5930bf92f2eeb0b4ab18192b6b120b6b32a9a920c91677642ecc994accac2ab83c4cf226362246c49ea1832b61831cc69abe5b9d6b79b2161364b88b0aca3121236259d1d644c1d669817734cf548d8954d6f01bd765770f12c26cb3a1d624669ace0d32e411e5b9d674ab61d62e434c24663c93366749dea98bb8162789963253b2a6a4ac62ca3663bc1bf10e6485cafa758b38beb3a7a9a6a985487599232d3b55d81)
(br 195
(k 8 14 0x324eb625611615c42dcc98e50e55b4664b0b02b287885c5b362c362b89ea0c924c69a26af8ce856d77039655aeec4aa6c089186596e6c857c2be69b3660cb73ac1a6285230594f534cab44d6f089850d6d57c2dac48b6b029d9261432a67582bceb3246a93e10a1b2548bb17d3c454c6581ea47aca54cd3604e755c16eb785c5c90f52da254398a99772a5931230eb2dd6f054ca55c448c5badec68b0b4a6c8cc96d16d594b09ca1432da5f5611b931e1b2918c188f32e498354b319673ae2788698a98a51622849793b1bc594a992f24c5b42e4cb1652a6699ce08897d5dd9d1d2524b760563)
(br 192
(k 7 17 0x33a624a915334c276ab96326c444b8813627d7b1533bceb15334c1de88b92648be8be9715ec69a92088aee5c57b1a66c89f8a9aaec483ac5cac22ca4ed576bc16354c4ed572a42a66c93615754cd362c7d0578b196e648126c488895209358cb73acd9088aee48c0bbb3a3adc15bc44421cc955d5334c8f12303ac9f365891713125485bd5b2dca104995339c9d84d89b84996323cb70a90932dcd908f09354cd33ace9)
(k 8 14 0x1890af86498f5956f5242e42be5287d2dad68648a533a3a5495841529d89d8a5a26738e909b14a1924985c87d10224c58ca539c2749f1631835bcb73ac2da192abb1205292633d4b05da46b7ae27ab323322c4dc96d16d2f65bc5bda50b796e48d99594296ccafa0a955c10e898595136954b624276528b7b1e296be863d9318f5bdb106e4a575d99584e5044c7aadebe96d0b198b16350da91990e5332c5adab08a995f1d628636475ade1962e432c649d6b1ae2788cc8ad854d5714b50d6d62450c74850d8f1635f4b90d90b266444c9d9ca528c5adab08b682e46cabe316b79ea11e5b425e54cd93d41aaaf849a5e067abee59b339c6ad532e5635c58d))))
(br 83
(k 8 13 0xafb3e2ae2bc57cb30b896957d9f157605c10b4b02ce839cb30b7ad2699572a6c58a98a99360b31235bd5f2ae6582d27a8366b48813d4b757cd3023db3316594a9aae73a260d91cac48b6b020534dd2ed430c789d394599962861a162d9139d694ec50cb48a983c59d57c9316d0b362c9d953039a866e8599964f862ce50bb36462cd98bb5a4b78bea763721433648160cb70f1062cd92e478abe59450d610c0b3a2a6c58b6a86ab8a18a198b6456939ceb12f0e4abe6f4bb1522c257d8d16160431e5d8b92ca33c50d3b18d0fab16d2abe16d63433a69b02a9aae0ac9a633d13034c978cf44ccfb826741a6679570cc99eacb167a86c4c2abe75ade0d556444c31cb357c5b4196b0abe11a0cf2358b33aacade05ed932bccf2a62a61ce32d1357d573c595)
(k 8 13 0x5d82c26db0272aca02cab0b4a729b6af8739ea1432da2a66c8549cac486085c9ca2ee5496d6041964f8789ce7a8498585a50b291e729b634a3c42bc284cb1a6c09ce89aae1232dc5b4c08f10cb1a66caee2bec589187ab3231258434ac4836d5f585a90b3316b69ca3c424669b0289ade0a95f46c864c3d56f664b68e552425ed2815b39d4d2a67282cce73c4b95845dccb8c5ada1969d825e5dd4d2dc39cb69b62ce658535772a6699721a62ee6d8e72761962dcf53645dc74ce70bbb3a59d5b0ef54cc116d0e73bcf160563)))))))
(br 164
(br 174
(br 183
(br 175
(k 8 12 0xcb14218e548669132ec2ee624e517766c3866c4ed3342ee448b1aca759660e50e520d63041ac6658bb9a60cb2cab1861c61d7934c59aee7a8b1834dbb0d30e4ac6d48d967434cb1b62bb99a2ee2ee88834d775a408734cb1aee2c63d93a072ac6bb8698ae1ec8f3acb70f51d20d3116888e96640b35dd970d8aeec2ac619a78869977066966b198e678388349872641425a8c38e20d261c9912c33a1c2c38cc9da4e83b5c13c48d09536234238acc8685871259d5a43b43b56303eac634cc733cc3)
(br 181
(k 8 13 0x67c1ca9b85f8cb4cc30a67421dcd12add85b8b484390a5599269aee06b5a5594b70ce8a12dccb031d892a42ee595971c31da2cac3b125b9b6b1866d9f17d0ab4dc1965ba6613a2ac1965586b47d2759d11e69aee09d32c5942859736d633342c65b831269aee558382bb9a60c4b3e0465a57734cab23c33ccfa867a8cb8a90388d29427099618935e3e88f0d2b3a23ce10335c123cf51d2698728284c99ca558d31771777141873957718ec49526d82ac2ace52c670866c5ed7768431d892a4156ce8e934ccf44c31233c47b5e2fa375430c485f89b89d3659d384142d18c7196d48df8cf67d130be99d34c1a667b121c25d4192cead214267b2e1110ab2659904c91e2acce9a661c2dc77aeae0aee33a0f16743c4ed6241e21e25589d6248b1972fe13a3c45f8d9625992ea07788f2adaf11109d18e77b3a69ab232e0d3b3a74c911ad725a50bb97f6b45dda16bc65cd29af17701de323e0d261ccb58cc3)
(br 187
(k 8 15 0x2fc5d8658c717e7082a56d08f18ecb99a2c61ec2d5d11221a6b68122c996336c34c778a166c65c34dad11458c7b3842544e866cd323c275793d41a64780fa6e8cb74c1963e9024e81766b5875b4cb9466696e1a63d4284cd0509c2334c733c2f465cb50b51a6196778cb9c24e8c28bd16a1c15f4d093a38861c6e93a18e5b8ef5d416d66c8f2fcc30c4b52352cb833d971976edcd0d3ac60ed6257b6bc32ebd9935f408934c64ce13de478ce8e144c714599790cf6756d2f6061b8ad38778d31131c9382e9b7ace8f08d48d4b5e675c95d59766d590ba8ba9566759919d61c30ece9c2069bcad899d66c1cd6b59d0cf1db36c674ba9b130daf0be8d35d45a5b168c68c778e51b11b12ea5599d34d9b17d64d970f2b624127459d5ed65)
(k 6 9 0x6b4b71870b365ccd06f18e618b29890dd1932c6b299a0c75ccc35642cc708224b334c5e5e50eb09d30cdd11318632cc70d133e30c34c63a26678758c31bf0ba9a968c34cc733d135959b))))
(br 190
(br 84
(br 157
(k 7 12 0x30ea18d399f5ec3946eb52614274668d79773467a8dd9e333617647ce715f5dc950ccba668c8fb0a0bb3a42ed37375a11b71a5074b463822ddbb6258756c72462448c61da3775772be30ead8c496929afe81a7795896f4668ca05f91e39ce119ac2861d4d0a3624f55e470ceb8618e90d28bb50cbc9ea615a318947c5ccd185ad730a368d9f2f63eec9aee0c3b82624611a53943a53737597)
(k 8 13 0x52d7948c23c65d435ac1895e4bdb0eaf839c724adb36b58bf95f664c38275d91ba4c8a188f18765ceb65435e478af96618732e6bc8f16b2be749c22be75b020cb9a61a211269b5e478cb876b12534266a6bba29ad49663121daa6af2156222e4829ae4a663bd9701a64d8faad9971976bc8f0ad8fa1a257d890b993339ccba9abc8b98ad95734ce938447c598c715f0f52b6cb91e11e66ccb8cbb7a2b626608f34d5b66ccbb8232e32e99b52a699a32e15b34c8f06d9a90dbb82cdab665d4d1bf17365d5f3ad77))
(br 90
(k 8 14 0x1862224d9432becb8a1818e88b0eafaf22b614318ee495f65c75b2a2ea17955d230deb121891876a4cab82478699d2b583a4c489d65d5f44c1de1d27097b15b6256b0a5b2eafb02075a223a47d04c911724b284caf27a83347d1793d4ef06fcad8fa749c22222cc8f8d1ab6382785655ec5e468c3a59956d891c92960e71f4384e956c664e4869869a66326e091e47c74ad61116f464de10b5bb61c2c9b32b2b2e2f61d67285e4cbae616532eedb46cc82ca5d91f68d8757d771a50e91e5332c4aca1c911c764deb9a5ccbb888888b0e3955f5e43a41e23a5876255b047932336888bd9c318944c39cd6a86fd844472b322e6bc8e968c3845acc4b3e5ec1ca558ed64d770af19a30d1f65d3b)
(br 102
(k 8 13 0xcc8eb6546ecc99ad19766c2d6cb8d396b61cc34ec32e23ee49baac8d7838abe0ed1c4adb2e05966456c79705771c115b2263826a5771f42ee8f84fa866e86a4d2bc23c4e4b0aa68d28b328656c5dd1f584226d685ad9766c4ccad8ef05ba3ebd88f8374537641932dc69b825d8c99decbaeeba84e84e8578f64081e22d65ddd93d4810a19c93022ee5acad9e2de8bb96b0f16f4f51f5752f43d4f28dd0d230e6fc2bcc3b364f8698e48d23b4c398632e32ee08478dd0e095f23de56a577019e4dad689865d9b56426656c478ef7046a469cc9b82bd8382bdb92cbaeeba8ad9a158489)
(br 120
(k 6 11 0x4ec7d14d0af1d4f503bd3b2be7593a15f3ac9532430ade8e5068b0e09dbcac38da197064936ada761eab5b7a1963249d62433c44cc73a466cbb819e4d88f2867aad622648d5b5d4bd)
(k 8 13 0xd31a50952ecb765c8f82beac8535974ecbb05b89922cc350c2beca81a4b4b2a2fd3b0cbb32ac9d20654acb325a5770ca9ed2dd5f3ac1f41f4ac8ac8c2f0861ad20f606f2ee7593e14312a758ed30d994ecc91131b61965d8bd95f03487a388ba8739ead2b920e92ac7346530a2547a87a91f1d2e48c22be1d29d8f55a4bd0491d32862bc5e4cb0bb8c263b0e2467b8bc8e90cd8e72eecb8705775e46134c5e4658e90e91245e457d97068d875e41d2d2b2e9d8d19971895e43a5c15dc6178433e654c319207131c649d2222534648648c73a5795a42762b6bb992286c487a80f4249123e861d43374990e70ab15e64856d7731ce9664e10ab2861ce579130ab1773425b8449810ab4ecaf048cc75e459a260b72bcdd26417e9d85b9d605b8fa658cb88f2f2639c24e81586113a1ba0f40f581050dd939a328dd184990478fa374892f4e5)))))
(br 176
(k 8 14 0x6b45ed773346245b5770c9aee6257b4ec16339c3b4c35ac5ed7772433ec48cd19b0cd0246c09a6cd8b18dfba2c39c2bb9a51875ec1bf33ec0b0e1bf61d770b517730e34ab59a2898bb9d633e9db12ce83840e72d4e1445770b505b93a2d4e15ac302cd9890ef312cf9774ece956c36418769d635340c4b3ec2ac632ab9839d9f059b521d270a6ebda7632a614bd9890c396e0e761caf58c312c38ca9d28988fadab583dd931936fc58cee9de33ab68eb9690ed3957b1af62473c334ab17b3124e827466b9e336d791e1da598668ed47d23023ce1344488ca8748e791e7093a1a25b43457b335111890e9b925b4c488f674334c496d47c15b274e13a56b5dda1)
(br 155
(br 181
(br 203
(k 8 13 0x19b19a1b664aea7ec9b02a4cf1a461c5584c9a2254c331c44c3ae2bcc34ccb1aee1b61c2619ba061aee1db36d630ebaeec9870a264d889833d137ec1c28998e5386d8c33759d0d89871635d4fd93619530cc70eb8db58d771932c63ae1c236d9530d9d15919330e9d8999935ddc123c29a5487296e30e352bb9c20e55dc30cc7072aee31c7d7f430cdd036d133f6186638664e51c9385770bba7632bfa1b630cdd7042142c63498e175132728e15dc18e728ba99a3282eab1936c286d8b19366eb5e17b5dc31c06c9c2638af30d774cc3aebbb260cf1f4384668c336d6305edfb0a91c23957733c6d83846931d13674a10bb05499e31d13067a26578312e698e18e2a5dd384e9)
(k 8 12 0xcd2ec15e3125ed77026dbf0de1cabb9c23498e558ca9730dd1da1c25588f70425421cab07090e0ab0fcc70c49c2579420ed3bc8f6bc2b2778d91ba2fe18ebb86c8365776649d0caba6b18bb8bb942579c2ce9862fe0996658718717f0748ccb3a8997361dc13841d2b99633bc33c638bb0b1b3a2c6c39b2070a7661863a2630eb196ac4835e67a261fb0cabdae9b3a1c21c2678bb284c35ed651930e161c38489813a7095e364c35ec1ba234a908d1777049d62468c694235896bc326708d7870b3ac38548ce9b2c4b824782bc76b120cf1da89af60c336cef0d91895dc2a45dcbf19e3d8152ce97e4686389d09536419ece952619c2508654bb15e18e8985785f8cf2a4e13a5a1))
(br 157
(k 8 13 0xc4b0e30a60434eceb12d08779a5312bc8c2828cc0b4e30a34ec0b2a619ad03759d0e1b3a5094630ecab12cb8c38326604dd704748d186db9ebc9c206daf2e79de06eb62ca8b3032a3290afe861c8113a6e8b37043bc30e4f9b67482ca66dcf7f41c93bdcf7357965d730c48af166758186e08ef1936246b6fc1a1275a71a164c685892ec15e548c996e32658cef0ed176332cf85b864886b19861861de5d8cc8e567c16eb9b9e1423bd6336d975dc2ec29c5d9da1f32ecc905daca66c325895e414e618ca9130c314eeb96e2ee19530dd732597065c5daee2c62ccb73ac3846759530c58cf76857b)
(k 8 12 0x1ee61d730b718634a65ccd59416e33461ac61c230c76ae6ac8ab8cb8e15cc0e538430c5e51365d730d0b2e342c0af6a6844c70ae60ed44d7b5945e43ad972261790dd18ecbae6ac8332708759dab9aca6db3619d0815e4cf1813322ac7499d7046fc274bb0b9b4e156c9af2778c98c319d1b22664eb422c664d7962458cc9831cab0b199a619c216330cef0d3ae61869983bde31b630d6319d3961a9664f0956c996ecb87097b16e31219d7057b30c2665cdcf1733bc61d895e431c5b8db089863a66ceb7a2f65cc1bc99864986de95e35e2f65b8ef5d41da678bd9332dce565d4d02267492a3b5730c319e0d8bc6758feb18c38df85796333267b9e06d8a158d9d0b1b3accb2e70861d730654c365d633bc1133ac59b2e2ec558558c90cda26166b19da0e1675a133c10c32aba8af2ec3b4cf30d7b59577)))
(br 120
(br 203
(k 8 11 0x18166c3b577023cc33b475c1859506f0f627c2a4c328cc94ec394cc827dc334e29a40863859881335e90b697718e61b1276833d630c0bbe674fe8860cf624e28ba30e376186e1ac6ca992af8448cb1955ec3a466d751872eb0090232a163655871635fde916333615268c639866484ecc918758c33c638b19a323ca19eac481d2d69922c644cd78f091f5b4286679eac4b3217512a11e50cab3d433c50cab3345ccb197513b2c6f48bf84e88f654c930da75ac34a6557b073aea3c2c4ad657c15f44ccb2f6cd832d4b0cb26c5cc39ecd9955ed3b033ac4ac66589f57dc30deaee1423646486f4910469b25086ac4873989077b5ebbaea2d65dc36464b7a1924f9d2cc8688648cb26c3125e84e956254f509f27619e1969db360ed33c55aee668cc9632ea2d658dfb05e8a15ac16633a50ac6af98e30a2ac58d9d5dcc369d59)
(k 8 11 0xcf50d6b2ee05d9a2578689ce059af6579969d830e5dc7445fd592356d0bb1962cd5f674cd0618cd1926245ec6756d5657702ee689ea1bf69cb6943334ab0c70c4b32bb986b5a6603359d5dd230cd1eab5833e654cea46bbaf616b31c7a8eb0c9177064936c3ad69db12ad8b68186e8a260b50bb2a4c35b43446489d17f17f364a93d5890e91d12da19630c704c961d890e89923626756d1a71c1325895dd3b0bb8a93244eccdaf650c276648649eac4a9a3025b4186ce83d49f0d130d8748c66427424c67ac6ce8759771231664f8a68bbaae61b0e6483acc91895b4669daaf8cd85fd93336e18c999b77c31269d770e2b26bf95634e7685fda7050abec086f56d31228657c37a5e8d9624a10553124e8a195f08b15f70c491c30ab166688f222650cb695f3648d7459d56579))
(br 99
(br 204
(k 8 14 0x61dd309936c658ac97717730e89b36066ba232e5ac91b7ab181a6b5b0e16ecba261b67bc342afb3e14233aaf92358c7a8918395875ad136240e620cb70e10e11f41f45b2ac38413634d6b3366789187aad65b9020e10cd1eab5851b365b8668f51935942b670a4655b5a13a3945b4cd17915b6fc3744a8cb9132742dc558fa509c26daee2b8408918b1aca09d32c55aee1792642ace92041232acb516b19757c2ac91aee4eb5a0a312358c9d17e1235dca936ce10245632dc15f66cbba2216eba90205ba22bb96b2bed69ea04e9da2ad110b59772dc77aea1b6122275ad674cd1ec1975dd6307d16a3d42645aac60a12dc698999c24ead62ee32e0e1264ba82ac76bb6c4b5e07d65d9d23eb5865c4e9c216365cc0b121793849957dad0af9260a328457d8165c2a4ed36cc31592460f5624548b70c9a9656c22264979284e15dc48c1dabcae62e666cc357c9f)
(k 8 16 0x2be26632e4fcf787b62464d6513e3367444cd4d1331a664979604674bcada4d8af8afb121a65cd7967c5e4694302cbabe2f291b122d60bf284db595630478a12ca5e4f7072963284cf19314634cb1b2e0a689d1cad784e8e5284ab4cd7704cd9b2ca2cab1ad62d6bb8cf86989f5dc16ebbb5e4782dc1a699956bb876abe598bb8bdabebc9ea19f1632d657dad1ec534af93e16b2e6ac8678db58d6516316e29a284e11de30eaf8598d168458d791932e61da166678769b6b1b2e0a90cda9a709562dd335dccd11117511134c50b365cc5ec3464991f61d5f070a6624c32e3899d19723c65c8b0cdab22e6bb93ade85dccfb4247d8705b93a32e778275af3d5755ac2f2af8ca8bc96561dd30ce97768415276af2678c49811de2cc30233dbb1596959d15f0e49b157c930ed5cd7916517b5ac0fd776bd97074d735dd3358cc3))
(k 8 16 0xcb8e730d3b018948d8732e89aca05ab12c38c3ad20ce993385875e53b56c1eaad8cb93f5657f0adafe2cac3866c6193a13a668d28c392ae58898d336c0e0b1222664cb71cec3ab60e11eabfa66f28cb8395975d41ea99afe2b61cc69b0efd936181384bf8b4b2ed18cb9430e962427466ab219a3256d47d6b0b6b3603123a5bd38aeb8ba9c57859365c324394cb4cc189775a148c64c7a8c99c2b2a961c2624064b9e70b3a5d467c898f5625cd0509131eac4b0e30e5d56556c0e13a5c12da022a66d7b121c232e668898565973341f4174a11d270bfa4e81d2229c22ea618ba99a648c48c48ba85d932e091e7aad60c4b5ed09650775db74cc307344c3b6708ef36e226c3ab666c62465db116d32e624a368c65cd48d18f72fd934ed77)))))))
(br 186
(br 102
(br 161
(k 7 11 0x978c398f2ca5e55316907896f6b45a4344b7b32bead60725975ad7d18f18f5e43ac33cc308f1a25e8ab84fb0eb9b56a9b2a7a865d7919719730d230ed1952c22f2788ab30d8f0ca8cdaf2c7aa61e254d6b56409b30cf12c21c7336ab8da97919b6ad8f54cb7ada1da1e2618678c35ad63)
(br 105
(br 169
(k 7 11 0x345ab39e3ba47827430c5e91eeeb3a1b630ce7af22d611e9984e85dce52ac356ca96615b266bb91ece831e75b2a19e19e2757f58c65429d7f31eacaf21ca8fb662f210e30ceb1711cf1ab2f24d99216a75b0217929c5e4c318f4cd590ad15656c2ad331230f517a4498610e30c30ceb0b30ab23cf52d5777045bc4ccb30ab1ca8f8b78688bd1862de6491e10e55b3a15a14e7b869cc91575acb55e56d)
(k 8 12 0x68ab605aaca344f50911a2594589cab582dcadaee29c5dd330b5b3a47cc31591cd23ead87a89d0bb9cacead655866d571973820f51cadc95744d6b123055d5b5ac99b6619d326b5872a66cb83d4b70ab2d455cc30e54cdc15dc8f5f4226b28c31650ab33d9b030d79564344564ab5958f08f19e2ac998595ab346618594c33362fad185ba66cb8acadabb8ce8e519e5946185588f08f6745657965c11e186d6b3e19e35e35abeb460916a5b944c68cf584eb3a35a186be8648b71865687a95647aeee0ad6b781226d9a22d42dece91f30d61))
(br 119
(br 188
(k 6 8 0x1b929a5942e663ccdab218652d6f36c16f6e4db078b7211e2bcc71b909d31c5304eb2a76986b5829ceb04d97a6d83b4b118707917a29b7218769cc730d53)
(br 80
(k 7 9 0x32aa98a99b930c2a6998919531536e430cc765430c30d530b898663ad6ac85ad2316b36c5945bdb90b5b4e6384d9b93b418ecb96f19718e6959d5c4c358c196918a99b610e30e4f96a1930c293a5e9b6768162605536ac32ad78ccad61da58d3765c372b58c3aa665d6f30d77)
(k 8 14 0x1975ac998ca9330db5ac7f04f8cb936618d585dcc365d950c75ad71031cc326c1864f821c9d26c7903c936419da05d30c48ca993e3ac5bd7761c4cc4cc8915329c05d8ba4f9222245b16b2460871332257130caf0b596e36c29d2321436c4ccc31630c331d650cb1b62de4dc6389d30d6b0c31592fa4e82c461ac661c32c4daee63a4618e36c2d4c354c7d67448ca986d9a21530dced15361c65c6d8bb5ac6cc5aca99ea3ba18e5dd9704311220cbd3b42ded2858c9b18e1b132ab1aeecbae261830e61aa6998594594a9bba0b71122d8a98f2ac86d8c30d9afad48918ed1864d86acb798654df905b0ed18664bbabb8720490f22ee44ae2112ac81243e843963224b51233a25f4792c4550918c30c358d6b69432eb58bb96f54d6d67448c2ec6d85e85d9333d4c35ac6bcc39b31873ad530bb1532465a85d84494676861dab0712f42ecaf30d777048f)))
(br 91
(k 8 16 0xb18b1ade2de0c7595633dc68c9b83256b31cf5163186163344f736c6acb78b587cac6ce8b796347cdd0163136b28fab59331a2ac9ca22629c2245649d30ceb15b2d60e0ad2c9aee12358c2eec980531ec9b10665ac6b58b49730d7aeeb1858c7b09120c58c4189b6741715659d3824791f5adb50b49af2b6bb8b184d9696b430d595ad9931c564b9827416c8f6755b1131c119d23ec9aeeb5afa2e65dc5ccbbab20c335e186ceaeeb18c98638a71cace86191e2c6395795ad37063ab23ac6c4b588fb460bb5f5930ed1ca99aee186594b882e261b5ebb96b08363d635bd970bbab256c47d6b1771da558688c30911962664d9ee09d1f48f9ba2ca58c4cc68aee7280fa186ac9631e49b3b4c71a932a08897661aee19d5dd6b061ad6b1a6e35613734ebb9636742ee565652cc8fac2bd847d6b0cb9795ac3b4ac897ad633a48d776d45645e56b664c72c22ee2665e5595bd6d)
(k 8 11 0x99ab21594cc4cc599dabb9561d61da898769669785385e8b511f29c58ced31d230dd0acaca5dce51773c448c8994e1e21633c4bd0b19e25083c4559421e2449ca18e246558f27699e1422442f2ac8f51e409f324ac92f0638cb65d713c4d91ba26e0fa788679660ab19c9f058d791793d47931ced30c3c4b793316f23c2ac27ccb0ed36d1f0648db1d6a982ccdb23c564b585ddab2dea99e219e266728ed0bb997344db2ad9d12f2d616a55c36c7590ea9af22a629a1863b4c998f54dab0a595754c2d6564f116b31d971534cd9d16b0c336430cdb0a7266728a98810c71862d4790c3224ed47c0c3564b59e20c325eb598e2ae06d27c5ab1e0eb10ec78538cf55da30730c92d57f54d7926d6d)))))
(br 97
(br 120
(k 7 12 0x14d23d772a62e25dccb0b197765ce70c716f5dc18eb591e0ac95a2f48f0b7aee3eb3a16b5b4ac8bd18ebc9a20bd050ac6459ce03e97aca8a6af65b4d905add30bd58d7b16d67416b22cbd04597ab194208b58cb333c2ec488d7ac629a5b46044596d33d536ac17a22ce70b513a312564bd0f54bcd9022cac9425e8b133d7926c19eb58b582f49b5e55906ad4d63c0d15a42f46899ecb96f5ad6305ec7d2f41c4b5059a9a54dab0c78c96e56f5b543)
(k 8 13 0xbb9d606ead6be9ea5d89b84dc6396e17a69834d5318e2785ad6d1a639b022fe2fe6e96d03993a698b6a86b7825eb6ac22fe14a4da6e31cbb36458cbc91f26618734c34d7d16d5843bc7698e18e1dece873afa3b417934c6caa619b54dc5312b68c20d347c998e6c08778d91a60f534c9d0d331c0b88de6391e3647685b4d33bc610598cb3ac6c88897d2ee5acd31cd6f047aee15a12655c6c91eb5816f34c8f5dd650d344c2ee779d60c75ad6d2ecb5))
(br 117
(k 7 10 0x589653955319616f2dc39ca105fa5e2b24297a6c8ad94309f17ea985f8b7394ed0acaf25942da50cd90d92fc2c4d354ca715b16f58c382b7aca2ca738594bd2da15a50c4dc3c48893e2cc9b324049b46ad93665a5e1265b4655430a597a5b45b5433642146258104e9922f48718139cd354cb5)
(br 122
(br 108
(k 5 7 0x855acb70d30b7ad65b9433743c44cc851af16e50ca553431c598dd16f50c0cf54cb55e56d)
(br 90
(k 8 14 0x1a60ab057324156b79026980c915cab34dad2b418e5d854cd11367885bc789961563c427cc91772961de3689268b9a0c75aca58f16b4bd05aca99de688b28d119e7385d96f2a604eade6057715c0f2de868c810e62ec8939cd35f40a32a6558b70518bd3bd7d3442a61fc214ab0c9102de95a1765e8594d28ccb122eecbad655ca9afa698156b7957064c79165266cc9815f40ee55adeb586058703dd8161db316f5dd5334dc123c16f59410e2eec39957055334c2a6699365984e8a58f120476852c6256f124c081a2a99de78833c6990215334cc92b476b7a0a99a27786396f2dc2de248678ab1e454cc917a0f24e9a6d683c466c9798eb581664399e3bc4d8b18c08856ccd354d6d5e42a60b354d6d0cbb2abe9a219f5f41ab655c754cd3069ade3c467cab33d43)
(k 6 11 0x6982eca9a866e82da3c8bd03e89b5acb15e409b204bd06385d89115e5e8bc8cba862c48b26d6b0588bd1f4a733c18e50ca516f2f2b6852c54d7711e2a6205793bc25e518ab50cbd344f1)))
(k 8 14 0x26d9316e0d15f4e706899931c9bad61ce2facb8b0999595950cda6ebc833c2ac344e765d6b12306599ecd86793e0812f4689cebc9e21ce1973c59502f4e73c49baf216e1cc9b833d9b2ee39cf15acd9054d6f2cc1962440e6559a2728d90ac96b32cf16741e2b59530a9ade1a22465accb3c4bd5e43944f8cb1c107d65416b22cbd0bd3945a996738b2842ad614e6389b9b26785dc4598e32c14b2accf0f132c2942acad0ab1b614e6797a639ca0e931c15b39d7b3c4d904bcbd15665824c54c9f3a4c72d5891ab0c73560cb39c3c459956177394c765d9d05aca99e216b3c5972f4372625e116b15631d972d5795b49b0c71921d21a27396a01f49b31cbd13a6c96e1b21b20ad2dc594ab2d4e902d57d0e6c982acb5604e70b517a09b2f4db0a716a6780e6beab61892cada8ac96d66460439afab5866c10ee0aee0cb2f5895ac2b2568bd5956f2ace534d13)))))
(br 180
(br 190
(br 102
(br 104
(k 7 11 0x36c2ac4f86d91eed8708e528c394b117a1462ac6dc3491e222588729a11c210e15672a220d32ac34c7791e6d8888338e5174588778d305d3946928ca90f103ea765b48f09f0bf0b727617eb690e2be4ecb6966478ba44b3a0e130c394bb9a316d61ca30709862dca71770f768c2cd8727c6acc78b30e210e63ce12c5610778ce979286338af27c2ee4ecef1ca1b634ce123c394211e21522da50d870779622ace5088986578c78cb96d5dcd328cad)
(br 153
(k 7 11 0x1971c22fe618788cb99b28c31c47c3e851af2708e52dc1ba0ab26ce179434dc930d4d5dc1f4328bb9ca0e51a63e82b593704e11771561de578479a604e9c2bbbc23ae6fc3857761cc316f2261c1112708e55dcb75ac1c233a34d777041a6bbb661861de604d6b1e33a6b5775b553)
(br 97
(k 8 14 0x1f16d59709d7a56b1a15e450c2f56b2f21a61ba1527a93acaa2232e67cca828d95724654b29790b6af2e08896cc3c52f0d32acad03496b1f4bc85bd9d1430a9384ab02ace178d6b05589d53456af26981527089d9773bd6b2bde10d68a321c57c8f0b791ece8ceae22221c2a685fc888898226e0bcadea9a4e8f163c23c8997ebc8ab8479a625e2ae88897ac232e44c57da917ece93acab562d64bc384ab14607d3248993b032d772dafb8bf68c082708a91112c57967468c2fd6b0f14bc384ab2b5990f538214e2f463c2b95a0f514614e2dcb1534b08ad26c1d6548578e20ce0cecb96f084194194cb0e22a82ae899b52b5c107796232e709463c49d1f43ac2a8534f91c429ce119707150ca33820ef324f11431c20e27796216223e3487c8349b62b87097e568bd23c44c9d96d04911f31e0d22b95a17647ccba9a11e47d611f42dc23ce10b711e6d8709522f46122587)
(k 8 13 0x890890a91748042c59d0422ca2ef008648b1675c10c93c4ad1132ee33a1a62c5e55e48fa9a15688858ac24d86d83847b8652ac6d9a6152174a69de08934c889ea13b2261761ebba0bb3bc6d85589b34c571131874ed5b2b48f16f1c15e46cc675970e1224789c16d4246cbb2a0bb50c91a762227a82ac5b9a616e2ae569b68993a04791f385810698bf675131ad25e5953b09f08f2dc1d63bcb71e42c45b5431811ca8f8ca09d2dc4f9ba2fd870d9abe0cba9a5484bca31e211e6b45db6a694ad5b40faa682aedea9a58a261c23462c4eb1de9daf213a1465c4a90478c72a43acb144417644dab0a18e258ac22a6356ce94308f0fa10e27d4308455ca99463c4ad654a7))))
(br 84
(br 122
(k 7 10 0xb11922a84783e8aa5e85893a3521957b5d503443d2ac6cccb91ede823ca19a65e8598e11af17a308166659622f595275110c918e0c70f5bd0c709523da501f4cb06930ce1274ad1e130e3823746ac0fa588ab19231d870f5d50a1b0e2d6cb850ce08fa2b5796f54d)
(k 8 13 0xad0ad3242226997a39c17a2b5b91927886586e9761ba4586e94e196374324478ab344af0bd1a20ce93a5e9ce3c4c34ec11e32e61a4618639d5f0ad1ee34c5bcc7b7a395530cb9a60ab64c3d0d36a408f1f51108f2b4d119d2d633a47d110b58e76dc75472b92a6a6607d1544448f856af23684cc2b8fa2d635819c7d15ae088f87d2249d30d7706498f3442a668b0e193342bbad62ee0ab30c670d128c54c13a618ce1a251b92336d28538d164d794ec11f2546119f1f414e3448f2b461c5ecdd9ed1543dcd5b4a14d54ce56740d36948b3a58138414d68ccb0e72a6698cd953065a76bc816665abe54d9529c1541f4649e234615a2cd7705d8afb2a58824aeecf8d18b16149d30ceb))
(k 8 14 0x4ec6751301a6b58d160434a39b2a33ab6a263ac112398a707f33c21c34445a96112399561a2479c25686a4c08da14b0e6c095a1a29d81ccd33ac044ac2688da17e0e66980de518d26895a709622f40c92ed3b02ecd32c43ac5bce9325130a18ef4ec690dd09d9ba3243bb028d22280d196e6e9769d8fad4875864a2614e3ac192d28ccaf689b260a337429caf0c930c898648a73acbb6544ec14eafa261a64cc32ca70ab16e0cb18ebba66276538c2c9899a9635221ca9861abe071704cb865a660e61117dc3898f184c35dd6f3841864794317a2c42c434c639c28880c31a5c132c08922cd338422cdd2b4f52740cb18e89b2e2d65393318630e17a1ab6947295a275951ea2261d631c8b1a21366188eaf8bc8d103d5c15e53b09d1b30c35e4cb3acef0d10c31793453b50c15e3e87288133a5e82f27599634432c31c618e218644b72324ad5b4f1)))
(br 194
(k 8 13 0x1a65684eb5a0dd3851f16105bcad34c1562dcad31d131c2748c084e865b329d8b78f11972de4e86056f1e256a26ce87a8549c22de5e8698e10ab13acc889adece85bc9d6b57916530e6541d62088999520c8f0a986b5db30e18f2bea9b2ac09c22c254d3b47c13b6755f2e611f57cbd8af95320cb9b2a5985acaf98e1953026cce118731e7783c59d35aafaa622215ade99d66435ac099f5bd7929c0deaf27a8cc96f44d6b16d16d335534cc36470857d793bc2f257c9795a7882f2d98f689d67447d6d2a411ece8c398f6cc47d6d05517aaf99a1662bebc9e2a983342c4496742d613b384ab16d54ccd4442a65485192f1566683356b1927895acc871461cd2b5ac08569ad063ccd13a70b3a898346a9a3eb6ade27619a5b55316b5bc2743d2654e13351f584c3)
(br 182
(br 97
(k 7 11 0x7c8585a123454c369922f43843696f06d0db664b798e14d38a7b46d18f302372bcb7aa99520a6b4a1432f236b7adc82ec578c38af2a47d15a649e2057952708af9de2be1c255b3218e61c5dd2f1a157d6f0a6b72372918a68ad324f118114d63c6e488863db91e5990690b79c2559a619d63d6354c1c2cc88886928c788b318750c8f86d8bf9a208f674ef1b92467891a3322bc5ec47d7f6c4d182ed4d61c89584cd)
(br 104
(k 8 15 0x4699530eb08235b108d11deb3764ec16e342f58d0b8e18e5bc2ac64dbf6857f5842ad113345bc0a99a6669c22a632c679ca0db334444e520cab02a4e12dc6498e2264ec918899927885dd530caaf610ebb899b1e1ca334bf2ac57ca998e2a648c44cc93c46b0e7123394324f10ab18e3c4cd0ab1e29d96634206db3eafb0e37e664729f70dcb6a3c5bb19f1a91ca3c5b92cd771871bf0dcb6add8c95dce127647b3a32a5ec57d8750c57c32463cafbbe7888886695acc815270a5e226afade11a192548e11113d463c372d89b6444cd54d79)
(k 8 12 0x758f218e7880b73855f5bc1ce33db93c410248cbf54ca90dc9e25bc3ad532f4336af84eccd18ecc8af9e2089b36afade1995bc7a4334729c25bd9b32615236434c850409523c5bd1ca35a6647899ac7aa631e0638649e256b5aaf824647ccd58457c739e2a6b0e066ccd61c32491832996788bc98eaf8708334ab664b0a5e0e2bb6cd9932e60728cd8057923ec7aa6ca94e0c716f445770c79661a6365790c9384324655770ce9a627c34cab63ccd54d33)))
(br 178
(k 8 13 0x5dc5e85e9ca1de23c324559871631ec979360e52dc2dcef163384d1070a265382c4e10cbac677986668488ad070b3a444444b10728d11865b8619de5699a29615a52d9d0468b10bace9110538d29a2728538c318f12429c61992708f52b4cd2ad990c3b2652c52c50d9336432a64ce113b32a33ad1abe1665e58f0a6af20c97059d0889a233ae08d60ccaf2d99c123c69833a53bdaaf8ce9633bd8733553066b3a066956c78c38c3b3a7097b6f46fc33a669a619a2c419ae095a89844ccbb621b165dad05ed8f3359d34444465cd6b62199324c7b3a364c35dd6f)
(br 176
(k 6 10 0x674e1143163302708324588b7384658c094e66831e58c853845fc8994ed0ad609d364738e48c0b0e7085d8b199ad08d28c0b3a50c604334c0af6d89876acc3)
(k 8 12 0x2f2b585e58757c5ed130b1038457df53358730d630b197b0b176d970e10cd9970ae7095627d3304e9520af3bccd30d7703bd6b60463d6313304d98f6046055f28661b561876b489819eb5b5a33a35e50dad30d6318f605970a1b5a192196324f50c33353b033c6189363c3956b2c4186578f7325815e45dc705b312219218eb599a3565e59b0b1ad62c66182bcb19861c10ef3359d5ad7765c4ec324eb1220c92d6bb861ac666865d7119f362bc9eac3b6a7889d8356619335dc0329c23246daf2afb36072b66bc977067af2366bb9a6d1b0215f30c384c0b5604eb3a6b4e1069b46c0a6619d3842a466b7a0cd3853b0669ee3bc09d674a91ad334e15dc0e16b4cd0d99ab384e29520cd6cc649561de78b02bcb1e0c31ea778518eab5217773d9d1813a4e10618619c29d86755f605ab0cd05399a19ae49c215f36661aee1ad57c1d93a6d1b7a6b5b36057961d53))))))
(br 192
(br 190
(br 120
(k 6 9 0x32e23e19ace9a33443aced0619ce2a6688a9854c54c9f3bd871ee66a661b31d2bd8ef0af96d3351f066a3ecbaae05299e35661c7157c3d422ceb2a411e674c33bd6f)
(br 102
(k 8 12 0xe43243946d1842decb95b3aa3c8b595716f23daf133296598519590c384d23c384ab69d1f099b822cc296708e518e2d655a3eec8565771c15ac1e563dc154c3423b46bd8723d575341da8f86951f55d6103bd991ee15615647887394d19a22c276834d5326e0db246728ca8d78e0aeeb59ee2d6cc8af96d34a29a2a64de0572447cbbb76c391eab86647294a0b51243c8588778f22ee47c692b43943847295a529a123c5b45b4d28922d62dad195a43ade2b210e2dc7245885b95ae08c3b2ab585dcf730e34d534cd9d)
(k 8 11 0x19f0b71cec388987386991e7a86385695670b820bb9a6d7839cd344c714ce855a3e70b2a1a62cc6182b5c1137674e154c65c578384c76ac4bcb69532becc82a6559c23acf752c5849b8382619c22ee44c1a670a46ad8384c32becb91eab87595b0e598618663abe1c244c1dc1a6479ea0c338469a26e0869834ce1674cf5ac3a41dd9d0c33bc10e3b8eb09915a7a9a6061b3276861b0eaf8ceada0d319e31ce11d61d65e8d48b33d58954d6f0e1010e3e85595ace9c268cd10c70d60b531c6da3e2cced0cba6e0db2fc0936ecb50e12a4d31a247aae2be0c490e6956b34c1a6b583b91e47c6241a6478ab21c9bb3a708768a992f61ceb5bce5)))
(br 182
(br 188
(k 7 14 0x5a8e566d530cd032e6adf552db32465aabe04c9b579cb51f21b22963f21232d6f2c12e18af96373cb50c91f266bead6863b4216b30ede870c3e59b54c2a67cabee89a16c426619ea58c9b6a5a8e515315352cc715305a9a63955f5bc1ee2bcc93c5c50f11534cd4d)
(br 143
(k 7 11 0x32d63031ccb5ac31d8705faa614a638638569b67682fd61052b1263b0e72854cc715334c67454d610b595331c54cd326c33cad2acb538429c7693302ace12d4b79f2187166af93e2662bee48518d326633672426d4b3b5d10698d20ed26cc90ab1a636ce16b5533341ce5483693237423cab94a16f2dc2a42c6a98ab2b4e1079156294ed3342c62fc2acad3847383c8ab0c9584ed2d4c3)
(k 8 15 0x52c18ec3a6606496a37acdaa657d6f1c504294d324c495226c478c707698ed08e186fced1b11bf3b59b54c6c4c38335a70a92d4ed57d6f061aa6998788a598e2a638a30efaabeb7863d534cdc12cc2a6b7826c538b58999361065390a7081a726d63384b50b19c27285bcafba22a614e6f5b55c465c99a9a6698e1534cc0e566d535bcab1a51ca2465a8668d23ca16b6f5bb03645496afa82a5996f56329ac4857dab1bb65d710afac652c296bf8cf65cb79927884cd530a9a662a6b795610a153294e516a14e25e5a8569ca8982b4b530c54c58d5f0b1a66b599a638b88dfb8a0c33bd2316b4ccb79e23584cd530ed30e4cc3242e9331da73ca59521da65c99936788b785bc2a5713354b2ac0549da4d89796e6684cc9b1da6198e5986c55f30e0e557da10f1072abe63b2e1c15aca9a6614b70c66cd69c51877d4d0abe19a1da5a8e2834cc966dbd54d6f23d9d)))
(br 194
(br 90
(br 118
(k 7 11 0xb88c906557b26c0c331dbb0c76b4b70c319a778720b099a588c90e95c43ac618f50ca94b0f2b1961335ed03c49b5ec5bc30cc73bdbd1c40c71c4b104799913b2a6e88f24fcc90ce99a1d26755f0b1abecbae25485f857d9d30c47d6105097e19d58cb08afade6191e19e30cab1631532ac58cc331ce1)
(k 8 14 0x1710a12f22f2a5ba2192788b5859ba65e5cd0a9192152325d12e22f665c745d30728aa3242a6a5b8abcb7ad88364951220e71545c4a91759d04d98e7485b8598c7af2648cbae21de2dc63ca999225eca9716f42deaf8ca9ad6cc30e6556348c2a677878abe3841c248b2a5c56b0eb0a10c765458d713845d6742de48d9d19d2beca823eb5b4ad6ac2668d885d0e11921741c48fbb2ca863ca99c20708ba2a62bb762a6a599204bd792d65487a8e2648f90ccad670b8a0d9aa670847cc91c5956f43acb58e11e216b4dc58c47d5f54c78b2a0afb4a2885499f17952cc90ab26e093296648a5a46a99c2e8b3a15f3242d654ce79de0c71e264abe1c8288af94216b2be3a8af8da64b4a16b58ca98b595f5bce16b4ad))
(br 114
(k 7 11 0x34255c17a89ade2a615e2a62c4eb153384ad1b11d21533acad03a4a944c75b9a674bd5e42dece91f069ad657cab96f61c57c375612aeca81bd6c4712f4564ce8a995f2b22f8359365689b82c5133c54d5e4a7018e8f94a2b42fc55942708668c72c41de385530e15bc15abc8ef0e131c54d6f74457cf11a41d631cb10c72b4162668c71c4790a699a0bf384b791e29a558f12a4ed)
(br 120
(k 7 10 0x25e1ed58d4d16b0c95342b25ad7f3560c355c1dabbac6678919c3066ad655d9b6549b5ec2c4324a5050996324ad0659865e854c9194e15e356356ce91e29a29a29ac3ba60391e4564a68d2ce9422b2bc986669de066b320cb3ac27ccd61ca7199067b4a08f136cb99ab198623e19233dd5058d4d26c1592cca11c4cd3b55f)
(k 8 12 0x48d5715f5bc67415670a3eb58ce9610b0a3eabb2a0ef2bea98aca961d16756f5e40e147d5f0ef1a911f534e131c04db2a9db2e9b9611790c78cca3eafaa65855716b1564bc5ecde8c38ab2b5b106daa62c62c6f69995ad9d2c2b79862a60ca98e2dd6b0a699d775533bc31ca99ba99815226c508f2c382be4789b31ca9ac60e12842a6e88a9b325481d4a916f0ef2bea994224b3a27e13361c57d6354d4d02be598e258ac27687a93f1d11af7b5371ed54c6acb18a55843ac8f82dd3718e508e93746d49b8afaa658454cb0aae0e114a478915bc2a42ee7b96e9982be54dd115f2b2ccb3a15228454dd1534384384a5584a73342ccde847b620a974424b3a18e54ce92f4d9))))
(k 8 12 0xaf8d1ad62d69b831dab58417ebc867a6eab8ad88f0d3356a98b588f858b3a7698eb180d3384c35ac9f83d8549b130d63030ce10c35ed6b1730cf30d574dc67468c3a270b3abc8618d1b56b1830cd30e11eac4a66a985ac61ac6b09b20f75ac5ad3f13316b1b633c589da26619e6759719d6acc358c2ee9985c4c3986142674ab2f2b5861830e61b1ebcaae9b81ca34da333abc8af876b56b182acc71861365acd31873bd3354c6ac30c294589dab1ac2668618ed06c98699833c72aae1ab30d630b198699af62c618f55d79063ccf30dab1331daad858dab1b30d799f7b4d2b1e99b1222619e17968dbb55c31e589711716ed6365ca90c3b2e186bc830ca999a999de19d32ec393f19d1da65d6357cf1))))
(br 120
(br 182
(br 210
(k 7 10 0x5199e57aae5bc19a9f85e4b8936b196f6b41a27789d8ab32c2bc2bd9b2c65bccf2340c757d3f06689f97630e65abe1ee179344af33d5727c2cc388bb0f51130e55e5570a911f26c4cc8f9121612d456926b199633c2f2898b0abe1792b4b08d9564d139c66463cc3a9a332286675875ac32e2c2cc8a6b56578a69972f2c3aae33230eafade1b331ece81ac679521795ac396e42865e58714d674c918f2f65842f6cb9ab5357158cc3)
(br 204
(k 8 13 0x7841862d66691a296334a55641ce528618449da11a5bcd13340a95adbf2ee54c294c92d5b90c915223429464b7a159344136449da668234d90c79537d4529925aba20679125a86795219633c5acb51bd294d90ef04f88f1f421c478da5499214a0b32245488d0910a19a2468daf6822ca50da112648369521971362aba2de876826c104c795300b6a5bc0fa648de86191a54819d771ab2defabc22ee6f408f68dab08f65df57459d0d11b9136c795350cb51758913b046ab2324cd0e489d9dadc868d9d1dac4b5618657d6f584324345890e70c3345ed0cb13b34439c688dade864816647c8939ccb073ac644cd12d41667385599631ce50870d12941a23f93e0c72eece94330c26cab334ad)
(br 216
(k 8 16 0xcd1a430ca914e2b4394394a908f11a668214a7196b888f9796e56b17117164c36589052df32de5a8768728b52344916f58430e64c4d9925c48514b2662beb7b8259857cd396b61cc489d95364d430b597765c10a668d20b530c65c7696b335710166769d613e6690a0fe19a7795a64b3a0cb58c2ee6789f3351f2245fcc482ecd15dc1135e58958c35665db34ec0598eb64d772fea58bfac61933b56f54c64c2ac674c361c9f8cb8cbb7261d635adbd02accd186c383b4e0943624192ceb0ed5838664b0e163325b565c1ca32e66aaebca9a1536acb7857d7707f17f26d5347d85)
(k 8 12 0xdcb1e19ebea8616f5f465d4b19716f296c9bc2bc834467a8608fb26b8b5a1772def0af2428be866a3e10231e6885bcd15f5430b794b0a5b26f0af2e28a98d11534ccc2bda56822d9b1435f4bc82ee5599a2f261b0e1876b53f187286b1a9a1ce30c2a6769871b31533b4c3bc2d596f16f2662d66acb791ee0861dab2dea189da3e0db868a46bb95352c1563b5535bc1daa987698748c3b4c3bc25c5635e58916b2f20ed266bb8c48bcaee918c98bc8eb5fd5352c2eea5847d8f16b65c346bf9975e5630b5a665e45e4b5b2ebd8324ac98f54d6f6e46d4395931a3266a58c79595bd9b0c4a461636256b05acbf99a618b5a7e58d4d61d9d))))
(br 190
(k 8 15 0x1132ee1955acac94316b072ad689b12c9830d590f55ad7b0749895dca9877943064af22f27794364c3445dc39cad3b57b5654b0f515911e779430b59de5eca1b8a3a41a23bccf9ea44cacb12b7861c89ad617926c1ee3957956419e749610bc93647cad655571132b2b7b4a1521922245513a0fa564224393341924e82a4338e5294394891f4226168794b534a7a81dc8b15e6947286789a5284cde56f476844de52b23686ac4826d5915311319a3d42a6bb88eaf857e152663b55952c44c1ea548619debb877ab2b784787796b1b3356afaee11f57d950ed32aacaae5682767796a33c44cc73a599)
(br 194
(br 210
(k 6 9 0x2be2ae16f2d6c49520739cab5af63ae3955f44c4fc62461af21ce5ac39ce54cd59046abe2461ea67b121661ea658cf39c3bc2f2b59b315f1975ad9d14c32ea6b0e0a133465c8d02197ac49611ab5357130d63)
(br 204
(k 6 9 0x6c8ed159159234768235772b2159674ef15957ccd584748bc8bc98954c0c73a5135ac5accaab214a1cd5ad59674192ac9da1de57cee8af8674c33bc39334ad)
(k 8 14 0x4f8c30713a20bf32ab5b3a5357b030c9b16676abe0ef1da918cf011acbb2a244b50e71b24e82cd7704d90e23c32e4d98e32e5bcb357c0ae0e215c8f65c32ece9d32f2b58c93bccd30d6305ac9114d2a58912f29a2f23a56b5ec0cd2cccb16f30d5f44c16a3b5a906755f65d950ef19d1535e55f334eb0b5b2e62458d4d15f2cc312d68e88cd535793d44bc2eeb1ad627e2a60e544d6b5bc3b463c3b56f2f2a985e4c3226b5ac615b2b2a593f0b58bcaa65e8ad2b61d2b88468e90752b59d12314247cbc86395a76ac64db120638c374430d8958c3a4bca5e2f22f2124ad84e9dac48999d224639c5fcc32b434e845951975e47691aac830d330d799719e618d7b6a70d630cf1ea44ca90cf067ac665858ca10cf5e4c32356b5ec16a32e61ac61770c358ca119518958d7954c186bb8658c796f32e39cc358d6b0c317b19758d6b1530bfb2e1d2bdad6e689f97b0cb986b1b2a1d15ec30d635e5593bdbd)))
(k 7 10 0x5dc44cbb863d79312acaf62e29f8bf8356dab1e61d710c30e717f1ce65cc361c274d58e98c39db6749b28676b12b182c6668618b1af6d58754f5046ac666b2eb8858cc30b1b7a768192a18ed58d97061ac699b121ea1ea3341eac4aeeabaf2d88b08152648cd5ec13f1ee99af6ac819233a66b2e61ac6b8831eb198616330d33625a5))))
(br 204
(br 102
(br 190
(k 8 14 0xdb3466882da54966768b6af20b69a2548408cb9432c42da68952518bb854d6d16b5dca91772c48f0769ea2eed08619ba4eade1a63ac54c54c4f91eb681a2fb98f17ea984d8bf274186e091ebb95955c3ac052ba2bb8ba2ac89889b46688688549660a71e4eca2276854d77146bc8548a505b2245b41f4c902256d54ce17842a4709130895b4326b6ab2e88274dd05884e8b1745772b244892159274c2a22b78326b6aee06891ebb9125641c23a2bb9125644955d9d0698d18b13851308fad60e5222b5b2e1a314ad3abe1860a36f4674892d5c15dc19d68cc9b0e11e63c52abe14625e10eceb461466f57954d6d2b21c21de33670838464ada53af20e8b3abb9132b268c56c28d6d5e4d152c2c46e8ad9d615f23c23e5e5b333aa9ada19d57ca9a260d12a461dd72960c323dd90a3382ceaee0f26555955cad)
(br 194
(k 8 13 0x33a0a3384a10a98ab3851f0b19d7674568708eb445870ceb661d6385115e411f6d4cd9c22a67585bd772a6c3847ccd8b138423c509deb5b720eb0b194270a22072092049204648da7095a0a11de58855996ce88fadab287588f95a5842a65edbd2dab18b095355d950638a32c4658d999d14c18e8fb0e2c216b58cbb95967454d8755c16d6e4a986daca88865d771db58c5ed655ac3622beb0b9a5b5a15bcc30564c70b6aa6ab8508b305498631cb158c2c6508bf5bd1108d13a1363c85dca9bb669c1a95215611ae8959222508234a10ef54c0bb3bc8d594235112c41d1124abaee2be2bea5957565cf6742341362da598b24082496213a64ac2768b59652762d6ac86395716d5bd1113b0af23c32a4ec8f5e41527089d9ca8f95a15923c3847684693b3951f0ed2965bcb3584a7)
(br 182
(k 8 14 0x910ed23454c8909111a225ad05aa4611a76ba2708224ed56457c146c3aca5641865bd7f2f22de52cbc91ea983c854caf9922d654db92a40ce3bc8f2941c2b192263852ce105adb92a42964fdbd234ed2ac5d67436c14ed98ed55c6ad630549a214a76861ac6638bc9561a229c2a6d195618648834476bea17e63dbd1530d15ddb91772bed095230e30e47868a8652ade8885e4d106d87a2fc5291e08f61c30cef0595635ac678db0f49798e1b6372ce8394a31a63f868851af2a58294af8c79776e59d061a2263d2f5bc5e45e59d58d530ce91f15c5f98f2b231e66d5315316a1ca68a964fcab2b42acca8b7b0e1022461dcf586787371cbf912768df94b13f374d585dc8f15929429c358c73756f67413f59430c234d19a2d0af61022ad8f30ea18ca9591661ca372595871b43b430c916842cac386d8c33b48947d61)
(k 8 12 0x9d9370b3226638ab0c713b0dd655615cc674d98698eb0ab2b4775616549db0e0cf2b2bd979028cad324888ce86cb625e4d11110c73ee56d9d3b57752c36c61cad0c30c3b5e5e4ad5ac0ef774ad6c41b6678ef06dad6cb86bdb334a37acbaf232ec3869cf29221157b67434ed995f30ea981ec588508bace8244b74443bc102245a52dcad31d6316111158c31e2b563088b2ebbb5a1972f61baac83d597286b1a2230e64c5dcb196e3bc8045387796a1e83bcc316a5f98f2b5bd031e568c79a6899590edb2e30ee0aeede868d370b5b2e7048f0768a138458861c8f1742d46195ab18e098f564890c31a218618e68ac6564dd6756f))))
(br 108
(k 8 11 0x54cc48b78b55dce113f266ac857cbb9c216f57c34eaf8e154dd10e12c6c4899ab24e8b5874a66142758f50bb1531eab79866e8b782bc5acb5385630d293f0c35bd6b5645acca8c30a7186758a19ea6eaca33a15207d3942e94ac481b4529c21b67293223e18757c97b6204caca6d9590db2b263b3a25e30e344db09935a36cc76256f14b17725ed88ca96b1930b323ea5b662de97b122de0a51667287596aa5b3aa98ca9870758fe296186b7a5e61d4307f16b61d1f05aa3e1b6b78bb8b2b0e4784c8e51ba189394a531d9d5856d)
(br 182
(k 7 14 0x2ca1bf5ad330344bf23c0bcaeeb595618ea9a6618e54d630bbad62f25dd5317f58c7364c1d6ab8bc88f0eb64c0d33851f2f2b193354c63cc99432f244ca99565485e4ab0bc9566580995e4ab384674bca266882f25a8ce94a7098ea582b41b92dc7d6f42aca567433d432f21b68f8478ee2c647cbc9961772ac678c70559665e4cb44c54c2fc8f3ad6f)
(br 190
(k 7 11 0x1792adcb5ac2fc69aa605faf232d6b64c1cec9a260ceaeec9ab22b217923d77027447b263ad772a55704393315318e444ed67415632c3d157774704af8abb66adaf23ac15ace8b295e18e2cced0af4cd59016a3e99e32d9d065932bc86793689a962a611e1dced2661971a636d110ee31e5e4cb5dc34c3b8cb2b27585ac6d85599e6985dcd3179384cb44d6f)
(k 8 13 0x69869aa64585e4e10c492212634c679c2a996a2f25389d81962e95208f0d3624b5124e105d31230e4cdd105d0f2184a517908f27653824c678d354cb5384ac95a3123125283126996a2a4e12b24eb3a1d66e8625631632a45ed6f0c49572a42c670ade6d815236d371567099e2965bc6d98e76815a6d98e0e630ec48c764c33abb889b460469c2ceaf20cf0d131ce13b54b1c70db58c62431ebb861c76892b195ade8c785f8b506db0e568ed58c34436d6326e63c5ac6891a0c736c519dabbb3a30e3b4eb0b58db3841a534d6b564196284e16f40bf284e13b5135bd65)))))
(br 210
(br 108
(k 8 13 0x29631233a5b4c30bc8f519a5b8c30c336c5ec74d871ad3e6bfad6b2ac60b68f561cc316515f5b54b14d0a91ea618b687bbae2d6cb81d2eb96e19a59abeb2ac6da8b685fd6d3440b732cd0ad61ab334c313b1b5342b5ada16b2d423e6accd30d8558c5646541868fabeb6aaeb0819a17a3353b06785e9b6428d899d3356b58d6516313b13314d31250ad6d782c6cbad6ce8acaf2c2a6e089b8a1a63959b31e61d5f19d26633abcab23126a45fc3745e99eb18254c316d61c58ccf1893955f6141f3675a318e16b675a9034cc35ad591b128611eceada30e30eaf98f1ad16a1ba204a15ad635956f)
(k 8 14 0xc4ac6a688f83eb3a7256d14d2da4bc52cac963594cd06daca4bd1318925e2964bd6d02262b92f61d6d2b2226a583ae6856b244335b158d656d42c615626644cb1b2e266d7ad60e15acacaf2c285acdb2961974ec2fe61cdb5ad63595370d103e922674cd15937468d4b0488e12d42d6c49592745accd0e93758513b2c661d4d0d13561a21566694b356a185acdfb0e52c1b6c3b56ce82dca71872d6528b547d6d5842d6ce8b586d96b245bd0c3abe1b6b594b362b181d3675135ad5906dabe3126a56b1890ceb12afac6c28336bcab22222dcc7a5e18730a478c757d6d5bc2b44cc8f1d219abc8af9332decf93b1572ca1435bd2f5b4132bcab20bca26b58acaae2661d23444caf2a58708eb2b20992cc52cad17933a6586997a89ade24834cf9030956738ac913266099564b6af2a585acac9f222697adee4836c3ace70cd4bc1f466956b693b2a57d))
(k 8 12 0x2dac985b5c926e2da5849bb26b182ae498ed5b417958d532a419eb585dcdaad60cf58d6526c9b86756d5859315f0c4b7a6a6011a9033d5f6749161457c2aced1790b33b4db5b56f44c3262dabc8bc87b9ab64d6354c64d610db1774bc2443b5a961454c36c8f5b56f3ac2da0bdaeec296d2ad6b2a60cf0b6b265baca05b9a23b5656d417b3b5772d60d10db5aded595370871de19e3455f0ce91f2f2bfadaa98688ed5856317f356614bc9372c2ab8af8bba5e14e34e59469cb2b2e2eebd9dac285584cd770d157cb71b62a60b34bd653b56d5bccd))))))))
(br 174
(br 190
(k 7 12 0x2b20cbb0ebc9690e08e4b2ebcaee0649c234a5cb92392c8ac60fa73464495172079704c89baac93a0952e460434cf53247341777059b32ead97115f32e67c9d8d79a758d02857d6361591724b49522763242ee855790c93ac7d1691c9322ac9ba1d617734cf50f5764b49520679ea2c6c29da13e13e5386c5791f4eb2e4cd)
(br 176
(k 7 11 0x5cda50708708b9635734fc13a708618e70c1922334b30911c21223849d19a5b9b235a2a630661b923646699212217b09530c50ceb764d918d0cd14336431aa1802ee8a18748d092a1f49d38423e7384e986d2b925cac615b1d219b5fd796fc778749795ed8105fb3a16e30c23c5c84e9d25a4a360c30666dad30a18609b3649913aceaf2056d9d274e13bc2e2d68c09c9674adaf669577)
(br 169
(k 7 10 0x186c3832270b0eb486b460da718650d875e430634eafb22b1831a69b825a417ece85fb4e3bce08d3861da72cd5f5e57704ccdf9925482eead95275847c75992172bc99a15b18760d9d04d9322e57905e57f2ee69b827082d2ce85c9d2549de06998e54864860cc93ac69c2459d0db23c6399a5985e4c6b4e66cb957d81)
(k 8 12 0x1771592ee66ae22961a62ccf50f52662f670c9f97565d7f60419758c0e965d63364bfae2e68748324b30953a5d917f0ed2446cab2c28e696b0e758c5cc39d636c411e4089f3341633d57f39a1ce30e58cc325458c4f9d25484e97f03793ae68b9873a7e61c39d63254d96444ec2ee30e9db92f28bb85ed874edcd0ed1b6324724c0afe6682747d1770bdb0e9db9a2bebf9b2bc830cc92f21b2061ad6e491e3a433eafaf21925e4f56043bc4d867d7327c1a666d6b2ce61ab21923a45985fc36424c83116c8b5e1a55fccbb3a1976456730d631c9074b2e5fd9d30a1c965cc38d32feb882dd8331a1f71b2ce98517b39ee0b2eac82dd3317357d795dcc7))))
(br 108
(k 8 13 0x39986b18b18b999130aaca6616b5dcb18b89ce2f275aea0eb36652c8b6345e452d6d0619776cd850c52fe2d6c296d5c45fc6289fb0a5b4a90a911e5ac1c273a664ab0217213e30c5a56d061ad2bb9c21ca14b0c358da516363413e30d1f0e7ba21259d0db314bcb0270b4e63861c30c39c61b42b5ac614367cbc93b061b0e10a3356b58d8d14b06b58d306b58ad98361d6360450c605870c52c65ac1b46057b5e5ad0a7395695844ec4ece5027d8126455c2f210d570c52bd8130ce14dc186b4830d6909913e30db32bebb861819ac2ae21a6c8b6657d630335ad152b4866aeab68b18c2b6230636cceb0e14e2e5790db18630abc852ca717ece830ce131433a708c334db3061aea2f2ab8999795fcc7ada14e5e55f60553)
(br 114
(k 8 13 0x14b5f4b59790478cb60458c5f5812a432e28d7706387369418e47b02b5818e50b4a99ab20a72a4639610ad0b6952d8afab48639572d219631cbb856ad2a59815e4e107496961c2c5790a9047b02c39795f429c302bc9663025faa6758ab8db1163022a46e94e32d3b16315360433cb58690b316ebbab215733a4e8a9942bc82cc6589b83c99711ebeaee5b8b69569985088d039ac22c56916115a4ecb68558c389daf2b084e8b15f5690e1196235591e454ca929ccd)
(br 102
(k 8 13 0x2a62041424d8b731c2a42345494e2ee30d7d05490e14e558604b490e61aa66984cd5917d14e16b31caca66bc88f88f1220d326c9b97d1f42b45482a56b29c34d330a71362fa5698664831d6b5642a656af2c08b8830d772a415a618811775c4604b5952a9840ac217707d67434cd59637f4a90a95c57d5a4e10a18b30732a42a56927c2dc57c23c57c4d8e16055327d7909d0cead2b08c0975171152b4aa6619d62e2296bc85b89f2c613e58d855641856a4dcac60ba1b55ddb95c4a902c248ab22c62dc628312e58505987904f8cf3147d2e57113f2c627ed4858d7713e5c855d872c6be8106b1b52a9952c082a6c0b0a2a618abbae217b16e61826cc75ad591c1181615795d4ed)
(k 7 12 0xe1584a98998c375435210a52ce15843ac7094b54dad0e913e16b2ce4a9865b4186709ea1332ce618bfa760f507d18e0fa0ce4493a709861632ee70a66ce834cab2d64cdfd1812c6b8afa1861c261d670a71af2b447cb1ad616d63c9b09d12a638c096d2fc31ece8604b5b1ec8992315e9061aee6057154ca9)))))))))

theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  let fixed : List (Nat × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, false)] ++ [(129, false), (130, true), (131, true), (141, false), (144, false), (156, false), (138, false), (135, true), (152, false), (154, false), (75, false)]
  have hbits : (mask true fixed, mask false fixed) = (0x20008d00000000000000000000000000000000, 0x155d241200000000000008000000000000000000) := by unfold fixed; decide +kernel
  refine close_prescribed (l := fixed) ?_ (not_goal ha) (by rw [hbits]; exact closed0)
  unfold fixed
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h132, h146, h128, h150, h149, h148, h147]
  · exact hq p hp

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2.result
