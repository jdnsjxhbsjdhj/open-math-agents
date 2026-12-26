import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
Recover the other four central colors by opposition, without a global symmetry.
The branching certificate has 19973 leaves before the three automatic splits.
A leaf consumes one zero bit. A node consumes a one, a nine-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 256 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. The split positions here are encoded directly.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1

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
theorem closed0 : ClosedState 279 (0x10000b00000004000000000000000000000000, 0x4004006c401444400000000000000000000000000000) :=
  (br 166
(br 156
(br 117
(br 186
(k 8 14 0xe74840d2284e72a4152738fa2be4bc3fa5e8adb0a9b851c909e22a59530c30c7381ce149422b69a80a4a10aa942e6b0a3685b42a65897ee683e98639c57c32273ab69a873854d3721e2aa50b9ac28f21422fc618c28c1ab61834fd6d16d554e72a4df0fe9854dc30cbf19f17305e94236854d35153614508f22a654b9a2e63d8ad9952d2579ce9981ce30c692840b151ce76fc28e56d6d14e2da738bd9a330c55429457ce12846fc509522d2554850d08fa294f17f4bd18b0589ce43c39c5b44d1e5914d43c44dd5b2aac2af22fe2942941162fc5647092edf97d4dc2c4e71942668048b2faaa8b68294116738fadc8ca5485f817a458ca31e5e55539c8508508114a79828c5552f1f4c33c4d1)
(br 66
(k 7 10 0x1425a53f0b69ceb18484e71f424215e9a9ce2262aac29c246863cbfada2da1c22e645ad2d584dce11772e62ee5cc8d39c356c7ad257a6608b7845b53f04597b02836c739523225eb7abc8738d1a7e1ce15b1475a4e72bdbf0b18a713273b521e22fc2b2b98579c21a358c1d454ae626651c470af18d6d1ab57ce722cd1)
(br 54
(k 8 13 0x2a64dc2be2ca9bb026d84dd8139c1cea387390f604c31730ada8e28e99ada0e715b30cbc8f230a50b02458a39350e72b632243d475b410f51d6d5ec0c356c79142c095e2e614e37c50b029f851ce7078b0a555b109781d56d352c797d39c5b4f168d630aaaee0c35b55b063ca3ada5e55b22c2daa38618f31cead95e3169f826673ada19154c39d335e44dd3f55c2b622cdf2f21835b4ad9ce4dd810d1ada2da5f4f12aab1b7a1ab22cb18705636c456caa93f0738ee2b65548d58c5f41d53f05b4ad91a738b997d4dc6acad9e245b4615e2e69fb7e688a385f53702c5cd56d0f36c43c9b9861421423a89b8e9afe58861490a8e27e6e450ab2469ce6f839d6d16d6ac39c17339c8d63c4dc73b0a604af4cda5)
(k 8 17 0x5b4bc861a421332b6739554d42b67390f2ee0a9a1e618b69ce90839c8b3442dab49352f4910739be2dabc8345692da9f8c58b4aa62daad91614739cbeac65482f5592da17a3e8739851211ab6153309bb46058ae65dcdc9692bcd5a6613730c739be4685b4e71372547d1e42d25e80b22f48b6448d0b6bca56421e3e92a2b2254bd7a41ce998df15b0878e7605ab22c43c51ce72bd210d39be4cc1a8708e75fc39c770b1896266bf97a1be21ed496d0e71a22c6619c246b0a4883c92f1e6032932489ce15643c7984cd210650f2a39ce3e8b49332f4a906153737c382b4a661c155cad8ad95f15f1a35cd696ac8b1851c16544bc8fb46b18c285f8e71523c4d14fc2569436c1637344cb0a738908af4cc7043c4162579ce908fa2c60e72bd332f45542f4a1039c5d654a905482eb0a6f9791e461439cbd3c5ed0f10999ce1797a4912f422c6f8c30b49b69b86f99539ca90c31e239d216f455))))
(br 107
(br 78
(br 120
(k 7 11 0x59c4f828c90adac495315b08b2ec4cc69159226469ce15b2fc1a2ad98b28cf30a99131531e4b714209ab224889a8795b42fe61c2096ece8a12fc0e2204bf12e036902ce8522aa035704811e4a50b3aae1915546d17f0bfab65f8aa8d1851c8b65443c7d5b4a34d44ccbf84888b11e15b4ccbf67c54d0f614691130b6a1e5182da51a6a0b6b0e519136146908795961479234c3)
(k 8 13 0x469330c29364d4bf828448b3e2b2aba3e0a1122cf86daaeaf9861772a69980d1a3eaf9575b4db1671335d4ab99661a1e1175b40b756d33167093136bb8abada61a1e0bb59c45c61ada186ad9a67c854d5b0549321266e45090257c18356d5734c32d0f30cdf0d122e4cc2b62349f16316d4cc234d16252308b11a30cd33cc05a3442845b4d122e2e88b96d17f5641eca98a9aaa4897a0ca2ae379a3264db13304856345c99ada27eb39760912fc4c8d10d10c307f34591068b56afa8e2ce63c36d4719f44db1048cbf0ec2262465fb2a17e4691eab84ca1e2ee2bc55cbbb3e43d3356ce7))
(br 186
(k 8 15 0x15f186698e71be08783ccaf2fc810bf294290a510f10f0f3124af10f28cb106fa1e1be5f90232856461a4648437d0f073b3e2b62ecc30aab5e2f53310f37dcd113302bc9423683e8a518f12359d6d023c4cc813ccbf0499f21beb49a6126624bc8491176043e88b8d11fc9093339c65039d73123266adb2a12639c4cc69604a12a457c73873b3e1ce998df030cf95b41866fa1e1762da549ce3687399f1be0e75b53317439c6f839d6d4ce050c316d39c2ce54db3615790e72423e8f2052b0a0b17352145c688040b226256d32a90a2e3445d0146dcada9a8d11f4f1)
(br 54
(br 210
(k 7 12 0x4cc57c5cd0f1631c291a3e15f2c6d18918e745c6f9330b11021ce5e9b5734246908b110f0bb39c704f16d47d04fd692be5f8e708b3c41026e5591b911a58b6a68ada24655c1f25658f57c99aaa17e39c78861cf1091b0e2c6d8b0a1e235291b46618b68acaee99857cc337d5b)
(k 8 15 0x17d1912f2d98b3879a4643c56c548bb39c78ada1575e421e17678b661b158c6c58b625670c38d398918b6cd6967434adada856cb39e22a656d0f0dc878b0eb39572c69196959430ead845891899a1e328ad92311343c245e92344fc56c9fb0e78ada9a817730d533c43222bd774d415967461c998999a2266c897967d5b099916ab8beac6b6aaa19156cab88dad222e37cbc8ad93337a45837c468bcaaaad95e4fc18678a3627eab8b39350bf5542c42ae4795f15b4d446d7d2fc8d0e715b3e4645851e462411a519a2614f161c30c738c393f36c59d1b5a56d0d4b221a95ccb3b1211a1e2c4ada1b16442943456d625550f95941c29181e490ada738b3868ada78b0ab18b2856cdf57c4cc618f90c337d0f036c5d8f2b68618a156ce7605ed))
(br 210
(k 8 13 0x2262c41f45888d1242f44689f96909fb3aac82b6ac9ce5e87992af483e8e71be908888a1177162789551552f42fc56cb12b246b0a4881221ced48a12c521047962c28738fa15912ae08b69f233e4cd85234790529e61b6738b495514a5e8878e71f4a908d2421422eeaa87397a1be3cc1c8992358507396208f2c5850fa15b1c267c99b0a1a67c91a3c873873b0a0b139c7d07d1f25e95222e266c28d1058a423447d0ac868adac291a7884a045cb13c4264e74842da385cd132c2851cd308b0e2548e10459521335a49139cbd04a8a360c3c5130df1ce3c5211f455)
(k 8 12 0x1a6689216cc12328cd15b464439c2f91a19161cabaaa1a6bba6a0e123439d211672da1321f5553e479022cc31e618634cf96cc5dd3517d36a0f95a4146c887d4d4da8ca09a1ce3e8f22b658d555b4a90788e74842bc3c8b395522e549f20f22667c828d1726637d210992d212145c6f9421171e637db30df5b4792a45d01967ca1e3c5b30a90f12047cada3e8132698aa9527c84885b5552a4e72f417a508ca89519544c1a45e86d913175812a422e7c837d0f614604bc9171be2e8548c38e73e47d1e4614f17b455)))))
(br 112
(br 78
(br 170
(k 8 13 0xdf36c5d018634a26bc8f226659cb18caaf6ac83c814234b2ae092a39e54c684f48f4af25384a98618e56c5b5571594222b2e0af654d332f421e48ca31793166d8bf9b10e767d13195565351ab2a656c0d2285630c5aeabc862cb1a5e54c9bb0e53859d2326e1955fc5b1531835dd0f0acaee0f24a93528c5dc16748c87b62142bc8f232aac8114791424a92261830d3710f1ce4889b9426fb0a08e0e24b80a82e902558175891221375dc8f8811225e82b2558821759d0a436c7383822e87d28cab124d1)
(br 80
(k 7 13 0x2ced48e09355e42ce6184d84d9866faee14e25e618abaf22662e689ab60a38f24bc5e51330c614df59ce70c189a9895d55b2ce1752f62ae8f8e098559cc35646556348c382ac84502292a0a98f2c09f25e40565e9605a568cbc836c8112acab820bab3e6955b048b3eacb0a618565a50acab64082ea694db56c11559614df1752ae0c5aeee086d98b6155929d37)
(k 8 13 0x9ba5e44c18544cc30458e92f45d4f94cc36c4dd1334471073b0a4884d97b061a2636c810619b63885e844d7f1c43123d8c348c57caca6e4b828cc31472be59d0f1852be9b956055afe388c28ca8abafe898d2738c489b8ab21e15626a6acbf9ce43d131d238855ce715743c748d232afa1f20f9605c115b61455830a5b98691856cba8c3ada7c86ac226bd97708abf98637d8539c54c619330638492ac5b8f925c2667c8d88538df67d8539c61461cc2aea87b9a1860a32fe619333e457c35239ca3a262f26dada9a82ce246b1b5630ebf9861ce4dcdf6157d1e425ec48af959073ae6d4afa0912f47c8d10e90e0af6aca4638287ada21e1ce7c8d165458cac8b18499230a3564bd09b8924887930c43c5653737c4dc7c9a2048986b98cf8e948c67c7c87cae69b8b6a1ee68b386184d97b24673ac64dd7d6148d)))
(br 66
(k 7 10 0xb1aaa0ab2c6539420fa0d626cba89aaf2998f216d4cc5b4a708d2ce5642356d48c14e5093f0f908d29c794dc5d43625e5331e41535e5ab1794cc8b554a316d0ac96d2aa2e6b4b1e2b25b4b4863d592f2aa8b695514243c535ed3309983e4a3162ca91a538588ad88b2d2554e7344af)
(br 72
(k 7 10 0x1690c09422daaaa6a2aa68837d8509b913284bd1556f45505b5357345e4b69651a2b48c282cc2bc8f39c5e4c0a1e3c81e579087a26e694216d2ca5e8d15a5ed1b439c27e2dae484cd69302ac97a1231e414e30d37284957a40ada6ec381ad5b10f22c56c6a5636c4af30c39cd105dd5b4dcdf615a5)
(br 60
(k 8 12 0x2a65fcbc87d5d41b4d28554f95d5331350ba8ba3921f42ab0e5385d5351a52ea4a8b68c28bcaea9b8285351852c5231b41b170426ed2b0a3691a6185582da555356f463c97b4ad5843cf916d0da9ab0e5d53328c34a998678e7137095102f48919376c456cf3af26181ced2ab63825d57b17d2b69aa66368c387c97b4cc6c40e7674bdb4a998da4695e0af1672845e4b28b49651817b5ab43c43c5e4a14dc6d06d16d5d456c509ce9a856c6d1532aa15b7346d5d45f4d288d14273856da506d5d537614df)
(k 8 12 0x8113622645857868b1230c2bd0f17515e9b92e1670c348c9b9462bcab1ce0c70d25182bc9703595e559022ca0d15946f4bd5d4ad5a45f422c408c296287826cb139c4d4ba810261a5e2c56907490217d21ec2962d295e3284593726618b4dc4591b30c5ec1ce43d8522c4dcab12f16748c9bb6236a36abda665786898508b43c4fc57a6e6f91a09bab27342c46044dcc0b0a4d448dab5d57915b0ca60c2c5792bcc30ad89730c2f2ba98e2b22b25d55b2bd3305dd855d41476155b39c2bc56c5d5596153737ca1)))))
(br 137
(br 111
(k 7 11 0xc7aa61535dcab9861b62ae61ad202c58336c56c2aa908a960cc355cd31751af5e45ed5b1755fcb38ad9831a6ab866d6d069b06ab82fe6d9262eac1aa66182843caea67a1e0f60d32c6c18d289d0d181431e5398358d7b55c16735658cba9b6c48bc85e4a726d7b54c0f21365095217b5d49980d2e09523455764424407d175c126654ca95555b39c1a6c18b48c597562553039dab26d770e71b62bc694d3157274615755ed37)
(br 116
(k 7 12 0x5ed370ab21e4e8bc8aaa6605b9367885d5732a655a2e63829d632ea30a58c9115b2da4580dabcafe0bda663691a578998be89996e51c5f5811335d5bf2ae17a12246b4a08d2f230aca94e0f92b232a234b71ed335ec9d39c29c08d29c8f63c4dca388d2bcd3)
(br 115
(br 78
(k 8 13 0x30255c5dcab855d7755415730c2645e9226d8ac956b984cd8556da50c188d4bca38ada660d597f1a4791ab3c60d0ab2ee4bc66d470c3266ad82ad3318556d75099ae631eadb02df846963067da330c336cf9a2a395b0b99772ac63d5b4cda503458f56d575b431e558d59595dc2f236a8e1795d5530c31732ee9997556d35057b0634c23c1a41c46f2bcc30df8c291a1a21fd954bc14ec7aae04126ac785646fd6d1c437eb6b1ee78caaea998f603c8de4d48f0d11cc1425e899244db04dd7f2a65e88d0c1aae61845d530b68f22448d29c9b18f2ea55c30d3356d7b)
(k 8 13 0xc2826ca758c2f575068ac64881475b5ab2ac6acb197556c8b0ab181194c18ad9335b4186ad831e5fd5b6045b5696ac8b0f91420db116b98cf9572a6aaa2e2d268ac61795b417a5cc7f242222998444bfada34acaaf63286045505a5cd2f2b68d21561a47d1e42422f634b2a32a734bcb0250aea54822c5cd6d2ce618baaf20855e55708f63c66cad99e6982b2266b6b0639e1b40daa39622669a8234b4a6642ae612f66d672ac19e29d732ce17560c654a74dc4bcc78b4a6e998378b4a662229b8d622e4dc9b5ec67cb98c31a217b1ec2da5b98122d3356caf))
(k 6 9 0x13a6885d4a905a4d8b02548da09bb2a2a96d274c30af0af2dc5d45b85b85393a2d25ed754bc22c368458999575f49d2fc13a2c84e8de5798635623411a579621572fcc334cf1))))
(br 97
(br 177
(k 8 14 0x3cc74847cbbace5f45b55f060d591b447ca95a4df2fc1a52440bf55d1f274f31a51752b4e902ceaaaae4e8bdb0a2d25d455c9d2a4df34c5f46d8beada176b39530b99672fc33c176b995b09d165b90ad95e5889b67c17b30ab3b0e2ae5ed955fd230539b62ec0bb5ed7d0bb36d6d06c5a72ec2ed7b59d2f0bd9736542f667da52aed18c28af346b3865423c2a45dcc2b9a6f8bd95ec8b3eada8e7382845baa60acb0a09b6149167c6cd212d297867a360cf61c5ed7f0cf46c2c4578588a133d4756c48c67d470c394739c6896e1a26157d5b46f41a2de8da3622fa1767997745d550b68da1a234c5b58719114ad893ac28b68edaf668d7559cf1)
(br 172
(br 78
(k 8 14 0x14a518bf88614a5fc205910a45fc2fa59d7f2f425c8d164654d30c291a17b0a4810810bf1461048d164234bb93215f28ebd95734cef0ab0559025f8bd826cbf55cd33cc061c50a6624595036b3e097b0e48af6bfb0a15b2aeca97f4d4690508be1b622c5ec2292f2457f2f44bc8897f045839b46328b217e5fd77264484c18978b395e5d84ccbf1351e59b03064997e30a4d47967d5b0489c16142b673ce0b0aee8c3b4a17e56d955ec8d39c5544dd571554cc2be4dda52aa3688f8aaa669a85ecd3147266738ba8c595b5dd37614df)
(k 8 14 0x913443c46f8e748461450837dc130a1a63c4738e88af37d211c1073ae60df55569484c2b723c82aa7385a59d049284df48439c6f9116149104a8854faba2909850df18539db91e44846745098534c910948d0678b48aa14646c6984a78825e67b0e15f5a424ccf34c33cb49ce4897a08d48434456c3d246ada909223964bc39c9084d4ef13539c8d1e425073a4224218759cbf8b3ad27897a2ab7a17d0d278839d351e42da116678d1ad2169236129467897aba85d8df0df099916689461de37d11014691ab6c2855cad94637d7b33c0df7041ce67b0acf82aaf4af6f08888cf61caf0cf0e0abe6fa36022d235b5572ee26a13561d6d56c23660d6705e9a961c26a2ce33d2161d9d302adbd20aaad25e8579622b66782c4e737c7d0bb9e21942cebe855d6d2b6d2861d675545908d88b3c429345bd05097626e6f86d84cd9b2b62ece70bf1ce17e408a137dcd0578bd39c7d0bf1e639cd15d46d))
(br 78
(k 7 12 0x528810bf1462c84085f8de8410ce2c91a7782fcf13cc57c46cbf16728e778f334c18512c6911a0c8a465e815edfa662dc21eab96748c8d48417a15622c8d4cc59c67d5748cbf1950bb06559151d7b2352f39c2aae0873b0a26651856d8517b2b69a89108b2a4155445c115b4d4812fcdf0458912f42ce43ca51c1204df02d3e4db)
(br 186
(k 7 11 0x162739551b95a439c3286f9020e76fc39cf92a5cd1670df90f645355e42fc738a53440f27381a4295b91e478a6a1ce294b4981484152738f13447d02047c8ca36839c7110254837c7d1e42a412f2ec5488f39c6140a426c6d4d4df1e4690a90a50879ce4d843d472be478f2c095a1550e71946d03e9ce1de2fe738ca54819e25c5da46af828d2356c5e5473c4bd)
(br 54
(k 8 12 0x2ceaa86f91a1622f2678a39a27898107d2f25ec19130673a8ec08f20a312e148f117b0e74cc68d2f19c5a4aa86f91a16748c999e245837c74a3e30a3bc59ce71b6918c2a5e3cb0e1ce18739d331730e72ac156f39e1356bda8e0bd9ce91ace14739c2f673a46ad95e0d13c42ceaf9be8d826ac1a8e316246e5891b461d21769998b22d570ef015e99b0e9a9ce08b4d4f12aaad8789b52aa0ef36a919460cf48d2112343c1bb236d18da9bf62d23078a467146fd5556d9f091b3a1a41f44bcd11915e5c51235556915b15b24645aaeb3b7a18156c28e5dc8b9ce37caf0db1734ccaf891ab6c3857cdf46c2b63e4b11021ce5e81f258881152de85a10f1ab11f68c8b484c2922e683a4bd16233c6f8fa25e352998588a392f68c61d8522c8d82c4651473bcaf345a5)
(k 8 12 0x1f20e6b0a3a4f12f45a4548b106fa1e3c4810f11523e4ad0ab873aceb48f12ca24222eb3aaa5e836a46890ad21ce4bd55244382da8738ad17a329552a426a074a6a34b9a4686f8e2858a6a738fa3c84ade837c58b061de39d2f1d20f16cc3c4748ab9ce91a420589b34844903c469b661a62ed23484c28f20df1e2d98748e748c688dcb0a4887481cb48d9d484c2922242614790948d0d301ec9711654890955244e70af8cf2d248881067b0a588e93c41027883e8652a443c22ce7244252f5a5))))))
(k 7 12 0x19e39cb193f26e19e33628ebd9ceca80ab2c48d32a18b2f6b399e788e90b38b3a5ebd9ce8b86944e846b9e38e4281a55a58f382b9b363760e0b3ef09c75cc5f5555ec61c2da4458761461d7b1851872f69a84697ac7ab673a6619e1232f44e9de04291e5e8b139cd10ad99e13726cbd8bd93717b4cd5b39cdf))))))
(br 144
(br 153
(br 115
(k 8 14 0x2f62f6b685b5c1234324588b68508c92744b050b4a1424e8c390a46b2a3165ec36abda862ea2ee2f8b79162e66ecb75b5690654489bd16f0b991a5a58f2bc2dacaaea3daf62de5cc8b05b49d5dcb785489d1f416d63d692bcab44c644bd8c88b7af6b98bd84bd7312f5bc2840dea38bebdaaa0b7b16caac2ac8274578df8ce17e67cde99166c8b19b316564ab02dd776445bd232ec1594bcc396f1595ddbf09d1732ecb75ed6d30c2c2ac86f4c8a6a5656d061d7316d55cb7a6a30e55cb7ab2c582d2bb95e14369d6f2ecd7169057b4eb78b996f26aaa8428cf96f2742ee5ccb71bd322d4b4a13a2e6a3b12b085a5770b49754bcc7b0e1756545d4730af30ed3adea18e68978bf32454c1d461cb75ddbd05d57363c63c63d7361c63c274c90c96a42bcb75dd915b4eb)
(br 120
(k 8 11 0xc89bd05bab65b4f5b4ac085fd5b2da31e5fd690cdada06689ef389ab3eb98898d70c31ae3386a8feb4b564585dcb9986284668d8ade1591a2618cd5ec1b1554c8a2618666863d6d322c0b7a19a30a6451315b2da2b6cd89aae6c0b564e8ad8d10bb9a2b68dc97705b5a525c3a8428468531864e96e649d62ee2d2ac98104d98622d6d08b24616f28cc31231573566189a15b6fc458fad28a19770b75b5bd0c314216d30c8b15b2dc9d35c0d15b4b71592b61625dc8b83bd912d2f89815b4c333587)
(k 8 14 0x2da6182bd133a42bc2742144e9ad2341e4d69625dcb71561cb6944e81ec9d2dcad8c1865ade5dd6d30ceb0c3a5e0dea5ec381e5a510a2dae095ee182e65badac78a1865863cb76456d5d4042b0e5d4b7142759de16d1425797537c25e2dd6d0b7848aeeb69862da7785dc5bc6acbd8cd5dd6d30cdf2fd6904e8af5642bc362578d8aea3a8ac9426f82dd6d3a430c29430c5d4b7a5eac94216d60c51cb98f630e5bcc30b7ada979532dceb0a72da3a411a3551716f30cdf0979532dc2dc54d6f16f4bcc33acbf05b52f2a625e51cc33acab55416f1ec16eb796160cd50d11461a24e9862f63166544eade61ccd05b8b11a20b13445bade61ada0ab98730ccd3a523)))
(br 161
(br 115
(k 7 13 0x156688df0cf1be4f85ed6d18f58c31ebd96f5545bd6906258f5b4bb8bb95f60427c2bd915d459c2bd8f5ed170ab15f1f419ebd9220c61ec5595e6885bcba8a13524d9be8981cd6f03dac655458cbaade2bc5bc57b0e538b683256d0af5a5951630b495edf8ea0e6645a934416629d870c95d42342da645bf5ecaf37ceb0af8c78aa31ec493615f624bb18109b61c990579d63522dcdb344d7)
(k 8 13 0x1d2898cd15f2de758688df0b696f1a12b2322b6aea30213633d7557c284b3ad26fa2618156c5d49b0d5abe26d6d35c0af93a5b8e62aabd8b18564850ab1812dc9d61c990b4ada12e2bc750baae6d49a22f60975d55337ceb32419e6f82bcaf9d22da5d46055f2d26fa260ac91a1592357b2be5a429cef33c2c41ec539f26d99a15f45c07324cc937cd734c1562bccd19230e60414a16d2946d35c66820461cc08da6b84099a0db220cf2aa16d33d873026682c58f19157c116c399e6b8ba0205b1334cf5ed170b18d72dc2f65a42dd915b45ed5932444c244d7354122116529ae679a237e2ce6788b8ab0b49aa63a263ac2c45b463cbdb4a2f654d5533ccd5acf1))
(br 151
(br 97
(k 8 13 0x778e90bd8c596f61c5ed0f0c59a36ac316d595361d5f1875a5610b7b2a54c57c2cac386d85fb66caadec5aaa7585d8cb1913423355f0ca9a33545d865b120cf244478cb0972ed7b59c17b30687ac232a3062f5870cd57d553ac59c1b46697e1a91b4de992748488bdac20bb5ed6739d630b4b0e1d3244738cb5bc5a5670c3acebd8b09551952be59cf117b39d631950862f45ecd11de18b1ccbd9ceb9ab230e2de5f8d198709d2dc2deb197eaf860cb1b0eaa8dd8ddb2a0c3adeb198368d0f0aa97e1763225ccaf324e917309d32457cbd9732fcef0b18b48cf61c58ded1b42e6c3b4a18719119161d7b59c324c58bb58dbd0af17a0f2324a95d42aa159245952349d39d6d)
(k 7 10 0x659a517b59c62c3985cd170b72ce68af67380bd1d960cb739c63c694db1813250f58462cb18af9ce37a564c955462c5b4aa845ad25f857c8b18b352b085bc8b1916a431e5656f6fd6d39c58c5a413aafadadf8afb52649a27582aa5f9d22ce788778679e253862cdb344cd))
(br 163
(br 177
(k 7 13 0x619d68788b86d8eb34418675a3eb9833cf10d30cf66c30a678e948cb99860b73c4ba9a2ad817a528cd3c47382d2c4b6ad186e4bd845b66489831a63125ece71d2ca81c4bb94a334d1837261a3622d950af116739a21d231230a3462c58966c5bd7318f17b33d913c51759c34c91836c7582349d39d9562561)
(br 172
(k 7 12 0x5fc3bc738ba2fed3839c61aaabdaea2d230a0a32742b6bd9a677866cbd9a6274e730da318f3022b66043457b6151702957b59c5ec42aaa0a72bc13abd8162274a55ed6716f584c33bc2ea648aa97b0ba9cf17d7330ceb09d15e3025bdc117369415ec784eacebd9ceca8ca96f0cf17b5fd750c1aaa15eb3ad215b5d55f059cb1166af860cbdaceb49a62ce37e59d7b39cdf)
(k 8 12 0x33631e0ef275cf5cc192b98b98bd850b564e8af5556f031edcaf65845ecc7ae657ad25d419534d7305197f1f43ac2cede9e2528b3b2aba8659b118959c14ed38788eb352654cb5cd6f1bd1a25ccb58c19b31891ceb38ffae6caad28982be61457d9130cf10654d1986162699e21861951bcd33a42be619ceb983b6ad9e20b10cfabead9e239cc3069ab62c2b49be6b85cd612b616130d95057ac20519b687ab66f82bcc90c92c4584b9878ab661ad675b0213e344698e90275950fa559ce1be17b5ac64456d7b2bc2aabd8b9b024e834461ab6ba9922c25cce73ac2b6788e70b395b3c4759a232a5a430cd337cd7016629cd337ccf0654ef15e878b395b2aa788655812d22ce56d7b34cc333577)))
(k 8 17 0x6b8ba9d22d6187274ba98675817a275870cf30e356c8aeab68c39ae91848caf06f95e4288b93a1915b4af8c88e9007913adfadac89867599217737cd3078831278b7a61ada0de986678de95f37d5945c6f4c28619de03c4cf0ef28dbd13a61ada91b0e1862ee1beac86fa268baf61a60e93240645bf134d75b4ac9e28b8324624f104d17ab99860c3734b98ef565235d55b0c88c8aeabb839cbab2ab785bcc398630230236854aea6f9ae30e2deca86558706d6056116f2eab684e9752d6302c3ae67586c4b5b220539ceca93a0e71d6ca8b6b56b78c897360415f604c915f644ad9735d51354c07491a458679521551f47908d2aa17a624c0848ca36f5870ad08a312645cd34c6d0db00c96548d6fc87a467393a0a56445ec9185e8bda2e2f90f3c40be43d91352604c95d56d018717c878c39ceb6a46618177554c347cdf35d57)))))
(br 120
(br 180
(br 104
(k 8 13 0x5baea1bf694910a193f25edf88d8738a322d672140af11612e5dace9783683eaea4cc5fada16e07d5d42508b06f2eedf97d2ce36ab2618428ca9595d428c28eba98645828e50caf27ed287982f92f17e7390a3161f4ca96d2b2bab7e5f4eb0bf0c90c31a4116369220592ee8d836916469466b8b98d51861b93466191619215673851d7530d670f8ab25d57d00948d6942da56aea18e13322ce7214b744c2ec1a48b07f0b69165191a3664bc27e758f61591ec1eca986d5b48b0812ee568b685fd6d1a48d2ac1162cc58ca70d31d491058c1495a458d1851cab1bc25e239e64790208b164082095b308b5fc12f245b36544dd651a48d30ccd)
(br 94
(k 6 9 0x2f650d7519e5ac37a68d670deace61d2f17908b0d32eabc96230e99ada35a59c26ed1b4a16d2ce368978aade8b59a31876b575564c31332aa1775e44dca39860f6999ce0978bf61d33324eb)
(br 84
(k 7 11 0x32a2f25393339c14e0b14fcc3a667384fd33324eb0679160b14fc0bb5b46d61d3335c18144dbd0e6b0237a204c0bd2d28d69cd2daba8de8b1889b460c95ccb68b6b72d6b4a2da32a5b5ad1476e5751f41d45b473aea56834d132c66042ac8d869af24cd6d1b4c3)
(k 8 15 0x9988506799d1547d17913f4cd6d13319e2da6ac578d32c66199a16b2666a86ac69af27386056b13f4ccd70b10d20d35cc9bb021625e499ada6186786996330ccd1b42866683356d3cc33cc39131d653822ccd13f1166b8c94cc1372c45f92f07d095a501a47d654b680944d565750af17b34c51cbc88d034c5f0d657867114a1075a6eb286985e4452844dd650a45e4919591ab17761d9d075a6eb28322ea13ed88644b6b2a468655911335b44504f8ce2bc458fa3499a6186b9130c399a538b98e719a1e62ec3cc8b35d331372666ac302cd8ac96d61c44c51d6d6ac8b066af60b69622ad9b2f6a39a63622daa3ac60a35dc33cb146cc31b5ad))))
(br 192
(br 194
(br 78
(k 7 12 0x1171868d86456d2d64fc1cec88ac93ec3a6613e2ac2666b8d330c4cce701a53328ca50999ce5e830c910ac9ae44d333541355ccb593f0e715935d874cc8db7e4586b829ceb4fc3545e82daf614e75ac62da4dc5fc5f92f5cc35d3f16d1ce4c40f2649d62da6bb0e9996e0d730c6544ccbdab6738988739d65e8619331331e45f937354a1)
(br 186
(k 6 10 0x43c21e33da715f32d7919145c3ac4d44d44f17f19ed796d43cc3087ba60eb4fc3ac3ac8991611e1aa4598687b4e051986458a114a0fe186478229cd0a96c48b1a59104b843ccf22cc332cbd0a710f30cad)
(k 8 12 0x1ae266c892f0531aa898749632622da58c8da265e86b85192f4c446c7588d9860b1226d8ad607394226a5b48b61c9fa66f585b426c1b6445b48b098b665b58716d1ae9f88999f46dbf1b9073b2216d39c6b916998988b69ae5bd8727e098ad6c8ac687858d310a391b30c2c489ad62e616b22d870d74fd337ac27cd39870e925e35d3f236df8738d70739aec393f097b0e5ad6343ded1b44cc5ac4fd3332c3545b5f16445642b2618d51592940d7a428c678256c44c42de5383a58727e9985393328427c27c75142122284a511316330cb122deb0b5b225ec5ac8b0b5b562d6bfb0e46c0e675a7edf85b533039cd74cd8727e2d6b1a1e3685b4c304593f21e3697b045986238cb3ac2c6368739520cb4cc45d63245132f5a5)))
(br 154
(k 7 12 0x27eb689b96d17d34c2dac3a661ae9fb2216d60c0529ae5f8518fab6a661ae9fb7a2daf68da0c8a661156d0a14c45f407d5b53335ca309f9436455927451c31651aae10f30ca18d708b8a355d31644356c885888a21e2c47d5b575)
(br 84
(k 8 13 0x19e11b28c67b62c8844c588fab68116519222de588b199213e32c7573415b7941d4528f2ce82947973421e368551130a33ac9116b13356c1b50f32422c8794ac8bd22d64cc4e8bd12f28e5ac4fd3316d2f444c9d7343ac4e89b94a13a98b620a344c19eb18999d69787596d2c47d70435c5f43ac1b4d728c5ec9f97eb68ab8a38d760c694695570df8a11b5532fc97a622de266bf830cd728c46d5344dc5087843d137a5bd0325ad7346b456cb1064b5a2c4eb705a50d711e22c9786188b02e8c9705bf44c9d65465450dcd05a346988b58c37ac0eb58d315f416330deb1790eb4fdbf6b575)
(br 94
(k 8 13 0x2a6e7ba626646c9fb4e19e26630e87aa6c885acb6bd608b27eb6a1ede822c508d22445e4757b47345e4dea1eb28da2ca09f6c5792da6441ce44ca118626243c7d0946cc17d68cc361c44c44cc7162b581f50f5e4315d41860cf46dcf18e2f22f212648bdab28da04d1c44cc51cac9863480d299bca06924450936e293a061996186b292219eac8116564b114236830c6d2459104ea663ac1222c54730d6d6942ca8b85ccada8e564c31634c445c61ada0b114287af2bab5a09baf64e8b785bd316e4638899591544dc9d714113244e28aa0bcb5a488226d1a1e2ab7ab283ac4bc898aa294a115b11750c9f9332442664885fd3f3ac33d5967412275848bf219eacb9ad2bd207d2eede88b834a664e8de8ab93a61815e738d344c9886991b0b5a36f68da1d61cf1545ac998d28993ae28186588da3364ddbd594162b687a412dcd1546ec51d6d1f5131a32d64cceb695c1)
(k 8 12 0x4c4b185ec2b6bbb222c54714725ebeb462b627451c63d5b6ac9fa660bd94719e3e833d917356d18f56d6b1730f316d6ad3312f13f644162618c944c1922c5915b5790c713f34e5ed6d262b5b8a066af2538978b1b22334568b130d650eb0ea3241d44fdbf0d896d2c4cd45c15b51d6313146cc31733223b631ee099156c2b64fdc15bc51c6ac44cbdafe6aada99861cb997b5643ac8dabe0471795ecb11171756f15f1a75bc43c2c547192b6bea0618c95e5590bca36af85ed37286b78eae2830cc90a70cd45d8f04fd0f24c910a7186334ad595ad)))))
(br 186
(br 104
(k 6 10 0x2260d733ca30cd5ec33c6186790a2f6bba8e25e12e898cd0b60f318645897afa186669d60ee33c3ad2f31d630c8b1e5ec14644cacb7e18666a6eab8ac85f8cd55c4bc1564597e165294cd3ad3f)
(br 194
(k 7 11 0x56443d31035d6d0cf4c50f1533ad6b13127e246067a62d8af6b1a2e04bd3127ec3afe54c10f2144595e678bf8a326244c39ceb2744c4ad29c19e5184bda12b26c416b6ad473ad6302f5676c433dd1091873a8ed597f08b33d310dc8cf51d6d43cc3)
(br 154
(k 7 12 0x33c1d2cd98b0d35ec9b45c17f6fc9b1d65383c9893623623e8bd098b22262b98c89a109d6557f0a30f22f68b9475b45f1311d44c409d1157f3721bf1a595564a1075b2abe9862d62ee0b9aae51a621d62eeb58a9946b69868785b4d70a73ad3f)
(k 8 13 0x33c186cf89899e5186189899ebd88993706183517eca861861a2e2fccf03a96730ca34c557157029dbf654eb4fc45c618d18aba2e3b835cf31ce25e61b2a18e17eab99eb1833d311533ac27edf85ed310eb102b6a1e0758815b50f22d7906395744c33c19e63ac60d35ec3a8a155d3145c55c2c69784bd0f0a355d3168c21e1a86fc87af237e43c7d5fc5185199ebd897aa66186191b0c31435ad63043c8b44c758759861a8749461632da7586f47d14a5b51354c22c6385ed592bc162b6828ca38de9898667bfa5e835c8799e10f1a6648cf29c33c4bcd899558c758a982daa3b2a5fca99d635c1166599e8798605b30c0b128cc333c28c2da8b85b51718651b3e6b829ceb4fc1135ed1704bace28e75986b19522da19e285311594fc4c47584c50f5e4a71631592bc31d1345c28c68cd88a39d6b18de833c810cf2f628ec48d29896d43cc32f5ad))))
(br 216
(br 177
(k 8 12 0x32cd51ce2d6878698bb99232a73afa22e344b7061d8507597a5baa64fcbf13f067986ad82ddad50cb106ab2a1d6a18ca8eb032d891a5595d103493aca8c8b7a61aaa30621e658c589b17645c382d2986738382408a96944299e98a5e1b564433d85067af6578a50d344c04eb0a48a466b84bd1334417b6444bd890deb66624beaaa24629498858bdac28da0a5262c28bf189015e43c916ad850c2922caaf69793a61ace19e2ca5f56b055d91594c325e097aca618da32a554b28aa9892ca36b5a0b79662fca50bb08b3ccb70245950dab38595554bcc3344cd)
(k 8 15 0x658d595361c5ccb78c94fc322c393f55c1221f4850488692fc1863455728c9d16f2ae0b9b5a998c3aae6199aca856c6e56b2748d8555bd0f0b7a37aaa8f2b8abc9890d165419ab99671d119acf8b38e0ae6615950c32364cd7b10f312316e282f57d5540824e86199acab7a238d588da8e3822f6aaa666588dacab78c88669957048d83348d32a69aae8983356b0c796734626d1b5ec5e46549d16b09d30dab16526e48d870d719a17ade9874cc09d59d8534626d1b5bc1a6428ca84da3616719a619a632a214a906693316530d910b2986c48dae088d8b39a61a64289d2f42fd3555d310a3917040b5a6799a18519a5ac9d0c8ad6c3a6615b2aabe9890c317d4cc8d8ad887af21d335e6191b555bd12f098b0abc95b69c4704e92f30c28e61a362b699996236b2ade32211334c850d11311a6e0b4a1911957051327461d0f08993abe845c6193320429451cc3344cd55d77))
(br 210
(br 196
(k 7 9 0xa9644a50b19132ec1636448b3ac91058da330c14ab19e66687356f1cd58c58c58cd16f42b6c884893aca856caab2a344cd17b187054942e6ac698b5a27e17b45d6305fca3a26b796379416368cd113f4cca5099ade17b45d634c585)
(br 200
(k 8 15 0x14356498830c66a8eca8669a20cd3440ad9ce89931275ab0406519955657315b5dc6156b02f4a3356734cab5a61428c28c669de2fcd15b5874cc346ac81d2e68d11dc0f3334d12341733cccd0cd275955b53f12f32a5ac4fcb5c3a067a36d9898b1e28eb58f489d2ca22626cbd24439c619d62623d25e9c11176141592f5e90a570445d857aca10c318e30e45d85089a2e5e8898c7344b70798c3344cd67c25e6186a8e70cf35614a2e2d61ce35614a2ef59950564591026186a8cf45c205950bf03d90a899a25b8655ad0c3344cd5ec30e5aca70d19554bcc343d6306188a2b25b5cd1772d64cc2eef282490f5b422eb2a62e684e86199a10a2945f952cab8211b28c34c8da2632a27eb68920f62342342748130ccd34557)
(k 8 13 0x2666eccd2fa3e9950bea663683a48114758cca861d63595ad0999d20dab181cebf8cf5bc61c8bac622b0a31e19ec3833dcd2dc07d33d6d5f44cc9f8b793f8042c64cd73099b6aa1afaf48144654faadadc81cc91b3a0cf5b42b65bd9d7a5b980455c9f85eca317b33d6d744d10744f7866bc2c3a664fc19a3445ea66518cf061d335b419af0942266428d1655ad08b88d58c9f8554988c71311a2bdac667b0aac8b78aca7e1d21132dc4c5e95ec2f697b0e2aab5ac6063ac64fc31e91aae0cd28668af68b83cd3f5ad6d1632ae2aee0898861d3158d850cd0c3ac6988548bd1f4097b72618b19e6669a2bdafa0cd1573a5bf25e0428fae089789793af29521135b437e3ac855642f66192f334d1655a1)))
(br 177
(k 7 13 0x3225e8624c897a8b817b645a359cd1051dc11a2cd8978978d133467c2f650c6d68c68ab2be826250cbd73468b222f661d896d433ec38d10979675f5a10c79fd61c16e6683ad874bcd1645550e0861ccd3458959455478d910adacac48644ad95530dad0978ba15a1d64eb222cec49521d618eb393f34595)
(k 8 14 0x146dd85e4ac97aad8655590d10df9d69ab22b581d6c88e956d7707485dcc328c50c63ce79f76ddcd64430c63dcd62436e618bf9d65e87599f1de1461f431ebcaaaad8d5aeed68d198f0cd3bc5dcbf97e68ada16d35abc85e55526a155870bc97e1556b430cd12ee6689b8e398f55439cca8d1645132622f2644468689466555927454c22e698ac8cd33d43066ada0c32f55951d1b5ec1676456d0b6b062d6bfab20e6a6a0e8b8ad597f5e44d5895b450cb397f16d4d4caab2c3a7e09d5e4324738988eb61ca717930e0d7274a30cb2a62a6b58ce6189886195b2a6b6854d6b44c8b0ca97d5642a6e2828ca9b1eaa8d6b2abc839ab6a6a655890ce97d32aac8878334d13a2e2828ca9b1eaa8d6b2abc89a9956249d05b59d32aac85b5bb2a631eaaaf21cd5b4cab12c3a662b22da35d3318b2da26e0e74dd9b73c2daac979214eb4fc2ce55468cbcadaa3819a5599ea18bb8bcada50c2aaa99434c57b46d6f)))))))
(br 180
(br 84
(br 102
(k 8 12 0x2acd58d30539a6b683c8b695616d51cd36e411e29cd360417e34c34d7922c999ae0d99a6b6834d635ac2c5330af26e618478bf1431165dcab344f30d314721e4f85d55317550c11e16228e3d93669ada1811471ecd30b39471eca158cdb0d30b696b5dc34ed590f58d4733c1a460c9f0bd9a62eabb8d5ac6a385785faea999866f823cc5834c91b164599e13e1a60d29191661834ccf1470a395e15e4f90261aee77806f1e46453f4cc1fc23d5522cab08b0f243c3025b4c1b6655837c538f6204a136c1ec4888b17b51c17e458ea06f22cb101ed372848130ceb)
(br 117
(k 8 13 0x14760439c69029ce76540db7a4a76f4550324739be4cc39c649a2b6839c87a7e0f64586d90f1ce3242d0d21b6324738aaca90a0e73444647385565437e22dad0c91a242adaba864425edf97d4cc68ada1e10ab51d330910ab22cdf97d344f30abb2a1131624992234a19242ada73825c488ca902155bd17b11607960c998bda5ed5897ac6d28ed9832ae654b6aea6189a15e2ea44c5895607b25c196c0a669784cc9517d28e55867c2aafa116a38c92c4e70552ea0ea1ec8c8ab0739196f60122c2146f8a9ad6878c0afa6d836c4092e102458978b59160f260c998bda5ed5897ac6d286f5c115419551dad0d2ba9863e873861a1e34a31ca107d0d20db09728d3730c30d7716b186b1b7a2f23244cd7712f1b602a73986b68bc8b589996b035a5604bd)
(k 8 13 0x5d4e706d2ea6f86f94609b1266986f84d8ab39c790bdafa24cc92c408b43ce70bab4a0e1b46bd8da6f9b60bf3bc2f2de8b397b61c136bdaea73a5e1870bf6acba9ce1910bf695ab2ea6fa6617b34c5b44a85849b2c4e705f56d2ce589be0695a332a73a1e2da59cdf36c1556f4c09870a1654e74bd6316d36610a4647d07d29c1f56b0b6a8e6184b9730db15a43c214baaf25384d87b1160c419c116de8fa1363688e09b2843246da5ebd98608b21450dbd0c95d4d10156b9916d59754cce7060d536ac28457c5d55322d8b0a121ebd8285754cc59c17557deb0db116b38de28d4337d130ca8d2b0208c8fa6d868d131541a6b6aeabc9161a661861a663d2116186344256f427e9984cdad30c68b4a1a25dc50cbbb2a1922fd6d5d41542eeca8998d15b5751740c326d6d0c36046d3cc1b4ba97d18626c5d8688b996351c5d53322ce709b13e1361425f49f3242eab38d29754ccc337cd7)))
(br 104
(k 8 15 0x48cb116e06922c9b8eb30c5d428c8b1751169b858cf915928c2e6b194e9f9b616e30c1865d8759164fd37029cef22d2323427e518146459de102564234a314e759861165b97e08b2c42b45645ed473bcc3050cb691e568b28b10b192a2c6429f2539b6698204589165b4116ce85558b5945d445858445902254af30c639c207f11a4598309f89f8da2863386995a2c430c7b23c5fc1a648c69194568b122c51c9f87b2fe46ada1860f6ba825e348ca458479620a21a63492aac82ca6991a1a64aaee798a1853a6e0bb2542ca1a49510d750bf18b2ca708db4fc2ca0ca149021e630c5918b1a48b3acab)
(br 124
(k 8 11 0x2c4618b1823cc343c5582c64294e698618d303296b2da4595640822c1a653ac6b586993730c7936c63c17e5788122c5d53335c08b1b446862c8f11a3c8458a717932c2f2538a20539b6b58f242811a65916196196ab94e12a618d28c816e15e4f9969982dc4f996538c096d0ae5d4c343c22c4dcaaa662664dc18e99b1e36c4656b1b450c554690998f22bd770d5a6ec0b7e1865ac99b4a16b4fc29c2bcc34dc22c2bc4cca99163485b44cc857a4795558b2ace1)
(br 224
(k 8 14 0x5acc313737c1169b857ada0af554e108b079af6579869986f96b08b02b4af60ca109fa6e0eb4fd6d3cc22c644bd95e61a6614813661a6e0ae13e26d8f43c3acab1f42fc1c2578d30698beb7a618db37d370e11162ee57a66d885f875a6e0aa9429983cce117e4dc8b6ac0c32fcaaa664dcaf061aee6981a56d4fd792041a6539591794fc678bb8af0af1776f53730c1624dcaf17734c679de0d74cc30c99b62798b698106fa6e1334dc4f2845ac4fc45a663e837c57a6ed88b68d5a6e1192142ee366c5aa650b6a15343d655e4e11b45ac0c33ac1e4e16ad330b198627e77822c9fa66708fa26e6040799a69b9864cc81015e43dab4cc1a8f20aaa66d59631a4e16c495)
(br 214
(br 74
(k 7 9 0x12310a24407228869284e10ef0655734fc1428ca861d61b6509234dce161c1d68782c2489d65f8bd8bd9de3ad470d30bd9de38429ceb61c555754dcc30619de1560a622d910aab0e5d4c33ac27e2bcab11a1de114322555951a4a110f0b760425ec387d5647938533)
(k 8 13 0xa10a11c289850c779a62fd6d0b7af624656443ccb0d35ecef1d62b243c2de47ceb2fd2f0b79c22b2778d385957734e5bce15ec6d8c38bcaea75a6e6181e4bf051db908b48c5f9861422f65ccc3564ef1db2b25dc5f8b78bf30ceb022dbf34ab68b78b6b1e61d590578c32845fcc78f32f60f6759569b815e2dccb0af18e55b1e15e10a4d8a15d50f0c398f2deb6a4670a661835d45b5631754cc5ec5ece10c397534ebd986045a26564a136d371630aa96d286bd99e09b66c5b49baf66182dad29362b4564a136cd3057a665f9be05b4ab2bc26c794cc36c998b6a462f62b23c97517b2bd3730c1732f6a39a608b35d333cc0faac83e9795b42b2619760af1e699823c919475b4bb899ab261af6778a98e114730c51c708a39860cf50c8b66c51c7081a4b6a8e6788883ca660d35b54730d7b0b1a8e4642f24d8b284091e2ca4595a1222c4a734c2862862791f1592c6c3bd215344d79284db37c6d))
(k 7 11 0x1169985ac6857b51cc30a70459874ccf30f317e22c0b72663c94e11648b0e58cc33ac186ac8248a39e633ca10564af03daee2bcd330c813bc15e46455813ec396329c16d332843913318615322c6182144118699b562d6b18bd933087b3a97823c33942215b519d555871e4e1))))))
(br 102
(br 192
(br 105
(k 7 13 0x29c6186d8c326c458f234a19436c3b9531e63c88b2c44fc3cd650b130e5b5a52442f21ecdb1472b2618cf0c33cc33cef28405959154d7917922cb1179285c101ec9b0f28b888850aa66d80f2588a38ea4d848916618bd8c4afa1424888b33c116ab84dc69284f30c319e779520cf3bc5ec9b9e60a98f2618db1d49508789b88a1ae15629cdb6c42ae6193a3c822cdb1571ae19154cdb1e4a90c314e1571e48b2c4f9)
(k 8 14 0x2da22e748a9888ac29f8704b09531e4694be8b98f20f2798c33841ec0de4a9c230ceb0db0458a75cceb1331d6d2a7e0ac8a530c6d0792541e4a909f09f3823e4c355c3acd2a7e5f82ea6f8a39533acc30911593bcf30ac9756b42ac3d92a708654db0db1866f5c155c1d67983cc6fb5a14e4a9c20df03d8de2c4a73acdb4fca14dc5ac63d7909b4cc578c8a7e1421f5a50bc96218623c795942ca0e10a5a52445e46449119436c36cb111e2ca488f212251c03caf2ba9be6d942d684f847847afa708558db1e40c326c55826c47ac2328b1afa3e86188f1e423c2ae479866d84cc8f35cb13e44fc3bd950af1616557d05b54758c758ef1f2d28618a99b623c791425483e8691561e9322709221c20f92fa3ead64cc26c2b8585ab2a6479863c81330e4e29c2f48778ce89f963704e1654a12550f))
(br 124
(k 7 12 0xca254e91c299835c214db58c58d3f4642043484f8532142143c98e156748a998335c10a6381196c4310f2429963a4a70811331a4b28ab94736cc343c35c7497e1022c42544e86c59159455429cdb21449014b2217358c6b8594a736db11e43cc55db92a4d3)
(br 214
(k 8 13 0xb18878a195b4cc3ac956548c86d41fc4788a5081a43ad9528495050a6640ab21022aa464d1684464348d4a050998956a59528589050850a66408ca92a1b91945086d0685a52aa559191f46a44ab2a18b9209b58c10289b722f28c81a4d10a99a613e2ac188ca40aaad8858db91b12ca21e3ac79b7213348c5e4d89a64648b2c42fe0a5592f25086d5e1098b0e21e6fb426e40e11a4385331beaab622622da6c5b91b12115b4acaaabc902053986758e90c32667080c334c778eb5ec4cce1555b12547906f1d62c618675aaa0d358c1d6559234cdb9119444312989950618813ad79284a9)
(k 8 11 0xc30eb2ac3ad190bb8f20d358d5517d1162fc33c61a326f858cc33ac690619772da2f655c5f9bec89194446446843bcb1b22678bd8df131685110ab92326ec8b2a1374c475af2508aa87997e16558c7797b34c3ad1901b4810925f85f82ac81092698ca0810eb1a4c315618658cd35542eeb1937465b115f17e11e22cd30c31a62ad551631861b66fa32548214bf0951de5ecd30429c28c85f84588f34c14a5f8d305297e14afa1862ee558b19a6aa822e36d951a6b1937465b10699165f41a5550eb464a97f4d1))))
(br 117
(k 8 13 0xbe9869b8d893707b1864dc605eb1d460430d312844d57d3246044c4ca8a16241a36556f13554c7316d32a1dca9b220bcb2ab795369ce717d0e72aa4648b073898942325a30c35ec5189baa65e836c4dc4dd7b30c63c8b28c25c5f4e70c31ce5085097d325957f426e5f85f8b113754ce70c317e26e738f20a330c9ba3226626e1d44eb7e32abe9929aaae11954cc496d039dcd1e426c6f992c082e63a99139c1535b4e71e439d1922c39c1912ad5314604926c37ca312aca992df8ca834b0250a7e11965439c306d59536c41dc4bd7f68c7f451c64ae6465957ac25ed18de864b2a68839c77119655fd5f563)
(br 107
(k 7 13 0x13f0cf2ae1e56d2aa18631c28e61aae698b199546451cd7834cb6b2222e9187f67c1a6a198e0c967d3f08b14730c68aae17e2d60eab6a46999e627e13145cbd09b28e05cd955b4de8fe9fb3e28e28e6181b6c7a8e68aae11117e0a1654a9aae2f428e061a223297e1e5915b48b0c317e5da667388c88ca2e33e4cc2ee54d9124c30e28d7d27cc90a30a3a6aab93330cdf)
(k 8 16 0x45c77848d9f26673839d7d236162999be2ae22228c4dd352c63e4db0c7b3e1117f45fcc5a6aab9ce09baae6d8ab9ce2c61cec2b4a6f9362ce22cb18459de2ee2fc55d3737ca507786f8b9b121163244444a8a3285a306f942bd8678a311f1e6aa8ca9421e664acefe86f82ed7316f62ce74d439cf955c2dec285558537d330bd9be0f92f657cd32461b62fce707caf659d551bf2ce1bf39d350c89ce7c8f21ce0ea6f967325570ef0bf37c6fc15a5f8328796448b39d335b4614b3873a5e06492a34cf316d1bd32aa39ce15f1cea39bebd8bd81ce37ccf7f5671b13e4a3aaeb198614e30c51c889bd1170b98bd6447f67c14297833d8f25e8b8325673457b0c31a237e3447cafe54c37e51d911423259555c22cad8d282eb2226a508c965415b27c8b022d736e42ad916fc1ec3a992285114cce70678c950c16733d4358c1a15549b995146feaae17b324aa86547b39d3337d13))))))))
(br 154
(br 156
(br 190
(br 171
(k 8 13 0x3e9771331912343ac146618b9235cd0fab68bb83eada548aa8588598df235610e688d0fa6fada60830c6b84594a5486f899a76384791bb1ae6986b8469d6608384638eb6ec322b6b1e2c20fabb8235cd0fab69be1be5dc3ac3eada5484d86ed331be6b8739d660b7a1e8b68b331e19b584b694337c7346c5811a916d7353b1bb0e72cc1b6708479cd4ec791cd0db3849d8cb8ce1be45b960e95b4aab1edeb0e0b97343a454837cd71a45c8918e71f5bd3046d07d07d38463c5ccb6b764585b53b05b46d30c5b53b38439c3846bb1e0c3384e922d870eb18b3066b8b930435cd32d43164ece108799935c21e61ce12e6c19462f637c698aa8654c339d3b079b1618f654c1a766b97e1bf1143e5950c335c6546f9233846553b36c9d)
(k 8 13 0xef5d4748db1a61135ec5ed8f0b50b53a4352bdaeabb8bb82e5772d46b9a616a78aca1c23ac1ae15619e459c25a9910eb5d4b107583c8773845c96a748db57c3846f9912ea2eab9879cdf0618df1b44e9c22f237cdb60c2d41330f45a8a6cf8305d917aba85a9d22e66d9ce34c39c1cecfac21be45d811ab3020b12d468c4e8c160d9f5b55f51c32a35d6d19f60c04eb1eca9ce1992d46e4cc93a70a260e13a461cdb081d6d63c16ac4b0e1a664c62587067956cfaee89a8616a31e61d7b19504e9c2cf861dbd59464c9986ac6da1e4cdbb306b6afe1ab33ebc85a86f8e727595070a260e12d4e961d774ec2d467cbf0df1ab30e3687393a6d819f30cdb274e157d55))
(br 182
(br 90
(k 8 18 0x1ae2aa07d1e44eabe35cc30234a335cf30791020c49912bd5b2c42263a856d13205c10eb0b135c771130589ae44dcd5fc11a5fcbf22627e5485a2422fe604b11f455c30ce92e4e71570908b12bcbaaf22b6116abb0e3cc7882e4790c8ab6554af37ccf15f1462b655c2bcdc95761c55d0f0e9047db95d457ab69186e5cd07a0458921e962afb5215743c5d4c19a957d813846d0e90e92bc30e50d5518756c61c31ead96274a26044c9d39c810a3a26484748fa6181e4588ee2265d57f1e60b122c1f47913a618ad81e5b96a444c50c33d5b20458b32162c0b0e1022c595384f9060d0f51c3cc4cc5d83a489b82b9867d4712e17223533162c89ce2ee2cac38b2b9a30e63db948c2c4f156d8504f9ae2e428656d131d46ec9084ec912fc312ada264681741907d1e4489622262266548d08b2765886b9e237ccf03a88d2fc13e234d728cf31133e4c1)
(br 170
(br 78
(k 7 10 0x63db361c5fcc78898ad986cdb321c156c4cd930c3ab6ccbd20f22b240856d59102cc8fade82047d0c3922f49913121c5645791b40bf1a4c30bf3cc6d85589f1952f2bb9c20c328c6d843c6653b30cbf37ca506f9b60ac9ce998df35c3961b4e744cc1)
(k 8 15 0xbc8f91e9079182bc94a14a5e845c910578f34ccc1234382c3861cf48f26e4ac8fa15b61cac83da485bf2ae1de6fc73ab6c3861899a76bfb362b2372e6873900a422b6ac8fac7b32122c886f83c9992340c366c61cbfab246b9a30e30467db90e70f23055919b073b0e5fd596647d095bd1cd15b5e45e45e5cf5ec63c3a57964c734189234e74cc57c36ccfb12bc9821b53222eec98c8af6bcb561877a444c33689817e6fab6cfb9ac48c798733e40260c704a1b3ec4af2f684cc9d8e70ef1e4295c161c7041164ed87326ac8fa645bd1b4226385430e73d211339c7d4ec1d62eb2a19e65434c73a261ce70a2e19615627ce10c38c3b56cd83e83eb562358f05d1c12359539d330458af033c7395eeab223681bf39d13174c15e485))
(br 120
(k 7 13 0xcf27e2ae758ac863c5f9ce758518bf0bf2b613aac9ce6ba6627e13f266c58a1aca35662d5f35d170cf1774cc57cbfa761a61b41141f46d13321e14632a5fa766b8d3275570cfabe2ea114242458de9756a45b8e21462bc458b72758705193aca84585b0de95761c710d72753b04e9ce05ba46146bb93a4f8ef0ccb2a5fa66ad86989d04eb2aad95f51cc3)
(br 200
(k 8 16 0x15908b4cc850e71131222e46ba6637c15b39d331be4993a1d52443d1590b315a1b61c139d9b0e76049d04e95f6ccc0b0e61830cbf04e98657d0f08d2ea08d172ab93a739be08d09d2e41bebb98f56c2e42148d13aac9ce998f211a2a448839c795d40e737c618619723c88d27445016e2e464c4d0d250ce72345483ac89825d332e4e71170b779c1a5c111350c8d1e4186ad95715243c3d6f437c37c6ac51cb9584af8ca05c9ce7586195a3caea18f32e392e089fa86ab87dd8f08b276704a19bead856caf48c1beaba1e24631e6fd3f07393363c2ae56ce09ce43cdf67c15f39cb364dd510f04fcdf28673ab614337c61abeba8dae68878a507c9a654816c6fab62461eaea0e083d917754e72342b256cbdc0ac290a14a2b6784a90a52441e861830cd748c1225d9851f27391a4eb2a1162ee618fa85882c4df4fc6d1f513f1b47939c1ab39ceb22e0b139c6b93b37c48c60cd199f51cc357d79)
(br 70
(k 8 15 0x7a448ca51210ad977485236f40af5ccde9ce37cc1057cd1b52ea86f8eb1720df56c5cb8215b1213ac898eaab27385799e33660cea891b7a3aa2296230e75448c87b7a5cb52f48da1437a42e5950e72268b90a15930c798654ad97e44c6f4cc995564e70ac9ce6f93a2b61574ece9048857a66ada2602fc916549d099ab60652447d6f5590e90c3ab6898ad9430fa2ae56d9756422628e61af62aeca9a6b990f0429d209d37c8b99f045c91275875655f6e455c2f99721e15b34d230e58acb2e738739be608ad99921e3c80d29998219f56c7785653b55c55d0f069aae56c60a46de87a19b67c372cfb1e0df31ecf91361c09995e4fd9f63cc9baa2b628656c37d3b56455d0f0af48dbd091845a42ab867d2356d8915b21e2b691848d5b7b5851b5cd)
(k 8 13 0x14313b05fb7e99ab60dda766d95955c0429822ae56b2aea8adaea2b2266ad9572745ecab9a6b985fd3b0e714663c1b628d8730d5b0c484287c99f3327249d654db073afe6555955d2305d44e9862ea34cdf36c2eae697eaf8a38a38acaae4e83699e0b3214214ad0c1b5215e0b31be57b9ebd8afb020df56c50c39d5b6f5871b457c70451ab617f14a618bf85d39d59275e9030ce11bec195f2ae09d564069564c33bc74a461c119ead8de87097f5d4e90abafe33d5939c7d1333321f41973eaac8ab8adb3edcb5219f55ded1b40b94cd5b5d43da6146d15b15925d7517534d7317915a2f22fc6d0758bf1b430d990eb6e57557c2bea3830cdb55d0f73479))))))
(br 206
(br 78
(k 8 14 0x39d91654a18c88e10c89ce89ab657c1ce89839d13276ad836d3b57c64432273867d3b48d5b061a762fd5f2857906b93213b264911230c1a1ea98266708df246c19914ec7904897e1be32a5fa7646ac208130c2ec5f9ce1466f82459518335c26424d951ce17e519be14a654db4ec2b6bb8c7854c998a16557307d122bb9ce8983cc618f2023c3d8522e9421e4a318707962cdb0c395b266b98558a10796157744ce15541995cc910df04cd5b0f2b99ce468a184cd7332a489420ad93330d732ee0c35cc39c5baeee48485776f41335ccbbb9e382c38738df0ab1cec3b9215b5ddbd67c26673b26073a66b9b32aa8778af8d31b66f99564410233e4cd5b30c578bb85b98b45c32a0daaa902619ae175654d33c559)
(br 86
(k 5 8 0x2be048b3e322738c8842b0e91a76ad96505ece754cad8ad88538575)
(br 70
(k 8 14 0x2b648c0fa6086191701c9866f8f2aa86f83ac791cd305775846840c337ca51e406f8f261b22488cd8eb090b32186cfab6ac848caa98724460856d8763c55c2463c4c356d210ac93b554276aaa1e6faca1ce1ce75843cc317739cdf5842941861866f922b08aa848dbd33e22ec986455b6657719f1cf64c295995cd597543d1b11d137a4887353b17715544c4845cb9a2862aa89b62deaca0df35c19e87972b08bf9772ae0df1ceb28df9a95dd8709195564c1bead891ac214367c99aeec3bd20df22e2aa48cc995ebb973755591b40e7584af2260e72aa9989d91329c910a7074b2a9d8c3aca5c8678e91d61d62e690829173654e756485)
(k 7 11 0x21e179244ef1d206d2ea1f41362bc61b9a1f4b1133245593c430e4cc9109175422c4ecf107d2a41592ee73b0e4cc910af7546d0e103ea76132ac8e161c2e6ac8e14cc855545cc2eeac8e1554565750deab20f156575132c78734e74841b4ba95f0489ce3855b5e4a1))))
(k 8 12 0x50c186adb0a78856cc3132c88ab91709114e26430cd889973d870a993b61d855543724683529dab650cd89e20911532ae42b0e2b654d85555652ea32223403eab2c391a644e70a9b0e132c88a9b0aaaac20692422a5611651210c3ab20579e2acb1ebb8ac8484c315745c91595bd0f43125e565078acaf68aa8ac8aa95ebb8564f12ee62445c33eacb0ec2acade8da081033ebf902acb72328708778e7564a105c8a15dc39ceb2a41d630d593c575734bd))))
(br 144
(br 182
(br 171
(k 8 15 0x39c45b9a1be1d4c90e71e21e2b58664698b7aeadd9be07923c5f822c234cb5acaa9be1a61a62d55f3a51f15507903c84923cd33c40bf086ba99217e57cd33a45bc4984996f0bf5ec5d91a2e46787045ca1e33d870bab423e59539d2317504934c31617d5f17e16f5ec32622d6f62c8f047af6679ce2f66f8aa8ba8d32d43164d8cd8df56c5f051aea2482b4d30488b9234b522ce945c0a916add8b7ae637ac58b7976738aa9be999862ea33c0a51c5330920a3274a9a1e61834c11e8793a91813acb8bb48c2de3aa865a8a98a9b162ed3339c7c85d426c9995b1b4c337cd7)
(br 169
(k 8 13 0x1ce0f2097554c137d1306550f29c6f9d60ce96143d7730c57c31e60d0f19157c6d0b505ab3264861b2239a684d4843dab6455f6fc14a6485a8d79867885488117731e4eb22ca88786f8d72fe186af96a1ab3acafb22bc83a277491b5e406c8aee2263ad8f5ad7518916a5d46446d0c314357c1b6568cc97530d0f6fc2eac886d84e97530c1e2ba872f98a18b98c343dbf04e97530d2365443c72c3a4c355439aba8e0b32c882ea738ea9be618d72d5795bc15ac885697557c57c1c557d75645791912e6b5b020eb5540e9324eb1ae7881565cb1e0d66ed6f39d33)
(k 8 12 0x30e0c36746443c59d45c61c3c517326b788b9935ed5b1790e721439c758c33a45bc759821d22f4618c78cab2e32eb79cecea6606d9d2085324df0bc97a5dc7fc49b0e5bce755461c2d636cdf33d5f0bd82dd914cc6f9921be5ccc3833ac8b1eaa8c8abe739d618745c6782d56f18b61c3257358433ac385aadeaa8b798706486f96ac3ac20e72d4c108b8df64435633cf11be5aaeaaf9ae09f64c1cede8788c90eb39c7305c8af39c9f61c39c3c5bd5d432433ee2aaa3c57b56543)))
(br 94
(k 8 13 0x1553022aa2f2a9a261751f4bc8d0bca33226e5e49d2eacbab27381b4b93a42a6489811650c95d45c8155264bc93ab7975565d90acb0e5e5a10911725642bded1552b26c4bc93a5d46d3ac56c34d3715e1555dc1772455544c4cc286f48368911f45f0f1057a86f4b2eac9ce3a454cd18aaa660469535ed555ac26e43d532860388a91b57109115e43d8b555873adbd061c917542e2595876f431ea9aea0739221e82bd6f0b8b7ac38da2e22945c8a98c905caa673952baa2637a30e5d4cb8da37a30e5d46d3ac122ce8675876f41d6ce8da0923ac4dcc35d4f1565cd)
(br 86
(k 4 7 0x60437d6503240c94dcdf6057554d9d)
(br 78
(br 206
(k 8 12 0x186c8ac2554e71e22ae585810172508d75e553173064b2a2e6c394e08b14ec8af22de2dedf8b9b162e614e62d951f44cc91554e744c19229d4302fcc930d37078b06ad8264adb22bc8618644a1b16738b58b995360cc95842d661c5ec996f439c4c9221b632439c4c922caaaa7584dde92f205d17c5b8b99bd113172ba9421995cc8d6e41232e63d94e0b7b2a9b98664808b725975bd550e71332bc0e72deaaa660469a6354914dcc33bc0be2de469ce0cb26e4c9922661333d2399bd61d553ac1aa148428619aa3e8738c305b8eb17429085325953c559)
(k 8 12 0x56c336bc8bca8630e06abce122bfb721aac8af2a983057317932a3e8b9922aa9ce00ba5aaf2a185bc57d8150d61062c8b286bc8c0ac2a986c56f0caadebbaaa738c09553c4d702a699992d49790b78b999129ce70c9099992c085c8531decaa8e08d30c6ad9118132a4ccc954d610993a224458436c43df126448b2aaa9d60cbade9986186e4aaaf289861a66a98b0862d235bc186c2866db95e5754dc13ec795f50c39c0bb39d332bc4cc192ba8d517534d3730cef0c3014eb08f2dc95539c30c58499324eb1c51aa286615753c559))
(k 8 13 0x10a1ce3e81a637dbd644911bd0e71f4adae216f06acdf6f58754d651550f132c07d1e430caf5ec584aab0e64861cc5aca0a762c5ec35a861715bd475843165cc91554e73ac61ccc8aa9611de2b6788685871cc39d131d61ce3c47590aea85ad55073aaac9830d3755c26e48cef1ce1373bc7392226e789130649de7585c87d0e716b7344c8f20c33bc758e7244250619161de3ac78ad616b07a619a95840c30f47906f9861e2678e7034172244d50a5e91b5876f559)))))
(br 120
(br 153
(k 8 15 0x5cca18be8325bd1d65eab605f93aca81165eae205fad64e85ec9114a5eb329daaa17f2fc5fc30c744cd94ae699d3a43a45ab221623125bcbf064b0e3ac619d2ad85880b5274d7624bd97ea9855cc89622aa312a997b3225f8648529bd091136428b54ec6f45a98674b321d66440c160d9b322a9b02b686748d17a06491a2f4eb2143542e6e2b5a039dd161cc8aa62deaa86a8face93a32250c2aab797707455361caa87d32a1ef0fac399103eaa6655555bcbbb3a4e8738b8a7650c5186a86a87d6745bd5554cbd0c886094361dcd14616f2aa31ecd8fa735535b5bd14360559)
(br 171
(k 8 14 0x1712aacc8988da0a33ac18330ca34c57505d8d35d41375d4c33ac9d8b88618855648d0c8b6265430c29c619d6ba82f93b061a6ecaab24eb3a0619aa675590b522e5f8428b53a43a43a41aaac93a618c896a9d90f165322c0848d8f0c32742d461b0e13630d170bf99526c17e5a9ae0bf39ceb0bf86b1464e9470edab65ed1730dbf0b50bd3ac0d23a5470dfaf619eada2e61b5222e2f432a604784e8861b5ed08fa1a130cbd6fc30c0fa6197ad48921860eb30ca343d755b416a748c4b0216a0e9664c34ec39c27439cc10e761cb52d617551cc33ac09f1ce3249d16d304b50d313a056c9f28c9d5d4c335d7d)
(k 7 11 0x14716d54c5ac1862d6b69927585ad6d35c57d475d43acaf96500c961d6b67c75b7aac854cca9d64c457c29ceb67445c2d61f4cab3e3ad9d5649d075aa62b28b8bf869a624ec75ad65e874835cbab9a6a87d15f07492257cc8ab28b8645591873aca70c3a761d66485b8af98139cbf0d71221951ae73b1e13b1f4c92c4b55b53f)))
(br 186
(br 84
(k 8 13 0x1d62de738bb8648e735d610644eb12a73a8e04597e7385e96d35c0bf62c5e96d39ceb54c33e4cc988bd0e707a32408b2fce72d56d35c5ccaf8bd0e713a2f42f60122c1722daca9ce192a987395357dbf3ad3f025c650f2918f316b37c2fe37cdb03c832b222d48b2fce70e697a030cf936d230889362fc32ac89b673ada9885086f9925dc1d36746559150c37c1f4c958413a6184a8bf39c2d656cc337d775f45e89185189197e2661cedd98f1be1be2624eb2ac88ca1811d4c90519e608b2fce72d56d35c1922f88b0bf2be2f61311944eb222e42665faa673ada05f991172738ca324bd0de8c389bb62c094612e1b6738b52e416236ce703d85d17e0f4e70bf3249d6557d3ad57)
(br 96
(k 8 15 0x4cd470db1ce2ee604c78df35d570b115b39c43d470b98b939c39cc78df35d571f448c2143687d55c1b41ce8986d5e42a655ce70eb43c7d0de8da1bd39cb09791a42e43686f4e71f5b9734790eb0d725c04b39ceb1ae45813e6b8eb22c7107592626c79024ce73ac850d70899ce498cf1724c46d0f308b39c2b654c749ce3a81952a675916739623e96ab682f237d131d6a98ac822c50cad9532b24f8ca6b8464349ce75a662625645a87586aab28ca7e153604518eb073aa68995904997250b3a08b16e73852aae0eb153126899ce3e4b55b451c50cb0873aee05c9ce499d6abafa4e80df6055344cad)
(br 182
(k 8 15 0x2be12e1f424826c75be662c2f2164810e24584f8c30a60eb6fd8b275990458e2325810c59ce3ac19275ad637c7903ea45b02654e11d61366f9462fd530ad9ce10f7cd470619c93023698b0b78d739c70a460605bd30ce143d534cc3322f2c0aa62de32aadb0e1d61e4c0851879332ad83ad6b54d7305cc649d62fd5343c35c21e758d71bea98b957d3f1a90b9092e485fc30d5324c79030c8b24c57c9f1c91d46fc724ccb52648fa0c31240ea618f25682d8c30e11d62f8750679c21c26ba46025cc930ceb0c331626c759c2879461d6099916274e719e6b81c41e4814c4c32fc33cd498908b057d8f22e113523c857c648926f5c9070abec0826ce71d61ae3ad3118108f2bec89c22e839d811993026ec39d8f22c7d2c557)
(k 8 13 0x2be2262266f86e4c9172758c39950b998b156c18b9b325185e59944ce154c5dc45d730eb51c1773851956c3ac58418724c3d986519c2a9a6619216f2e654cafb3604f9466bb167083255332a1475cc32ab99ce0254b75cce1095325532bec09d69f86546f8e91f41ce4fd5b1a708b5cc7486f88b27e51aa67095a2ee2de5dd9906f9ceb08b08759714cd470c919930c2e4e70588a3322a185cac2c0807b1d26487388b2c5951463e824c3d99239c3a4c32e4eb0b98b16046c4c09162e628656d7709b986c58f20a21b4888c08ba26e5193a146568b98b10679ce57d43033df51ae48d77316adb523023a4458c09ed1731865193a04459b32261b926c4c5828ceb6046d584e155d7d))))
(k 8 14 0x4cd7d0e70899ce539332b42aebe8ab8899ce1611371ce6daaebe8fade8b289db3a1472ae6d8ab97e1a62fc998cab6817b2ca6f9b61be4ccb5a761be6baaebe8da17e1ceac87595f0d71d6b0875ab2d68ce8cf99d564a11610359e6ac8b08509191196755939d3306f44cab22859d1831171be6dafa2fab6aae4e82fc89ade57c1c25cca317e0e15cc39c758d72fd3f5842fcaf89faca56821ea3a662e60eb1823e8bf5841d63046984f837d3717e0e11b49530c7c93ab0b060d30a317e4eac2c8aaebe85e5530b1073962a182fd0f54d330a9ac20d73850f0b0ae61ae54d5f2c428caf8c8aa65fa7e18659430c758be95f594584e12c428c27461d0f0cf2fc1d63846d2c561645575b4b5)))))
(br 102
(br 186
(br 153
(k 8 14 0xb51d454cbf0b6826d6d2fd530a112f1592daa997e5285f85a83589b2fcd727c29476c62ca30c7ad2ac9a20ba1ec34861d6963c1d23487b5c462c62d8954ceb2acf30ac97e04eafa1d4490bf3cc28454cb497eac84f8a914ab69de1a22a4348bc85b95961cb7aa611eb89d60a90284b51ec81084df04902ac2a65ba464d9022464a8c19532e2528f27498619b644fc85f50f6c46c4b38ee14a6c55305ecb50bae2ad20a50c35f43b9531e4b492a0acb725e47910f156d882853109b13eb6854d8f30e1f5595a40f2d8842ad24ab5a3621562ce63cfab1656569344e10811a51537442d5911e459c6f5c55a42ac1e431d6938427c879ae898152b8b9a189384b54c4f9)
(br 155
(k 7 10 0x5189b2dc4f8688bb98e5581cc479c237cdb0bbb160fac18c19775fc1d636c24b1628ebbaa66186d8c318331e186bfb1607514a61a62ab82b65ec2d1a22ee5ab5a0d237e1b6c39796b5b50eb1be1be6d8e109b1a21316b4db1747d5a407d60d7915373454df50a91a2091b36cc8c4aa6e694a0775ec0eecdb32be8638d11791be408708b4ab23622bebfafa618385171792042b2789a25b88b8878d36c434c564a15e4db6b563)
(br 161
(k 7 11 0x177204b51de16a54cdf33c6d86d9f215f312b686d94617d2d463c52ada18f5f57733d5705a9c22dc3cc25e5a9c223222e4bc7c96a5b8c48f91a66d8ee0f63625e42e68b96b5f4b50bd87f16ad6860afa6999eb182ad791be1b6b88336de90a10a168bc9b30a9b32e68bc97b5b45d7142cc33d8709f37c226a3af2066cab3442c6ea86890a5a9e61792ac699b60d11022ee4296a708ea2ee3362d4b31635e40e12d49f37c2d6b569)
(k 8 13 0x2e61c230ca98cf5e4254665b95ac13a33c811be23eb5a621be3e468836c67af2d686846cd531e4608ea332344a55b454c6985b57b2b66c4d10c319e6f8618f95ad7717b0ea2942d434c47cb55ad310b9983734186bdaeeeb8618618ca28430cb50c33c4a316d09d13e6184f8c32d478afe2d62e65adcd0a90b53e452ada2d6bb99eab8748cc8d6af24289b0df1e21bed6830ce91be3a8558f12956d0a307893abdab204e9a233cf11d20d333cdf5dd1b1790df1a24286f48505a16b2cc33c709be0bdb36b6af22eb8a1be19b56c32eedaf62fe89af2d683a8bb9a238ab58d68578de0de28d0f06f1b630cd337dab5a547))))
(br 180
(br 96
(k 7 10 0x91a8e4cc17e4593e13e31e4dc8d0eb2f22981d49509b94617e5591a688518d715e0d148cb71561de4f9167982a4751221561950f9242b295645ad616e0a90ea4795668865c9f37cdb07895628e4ec9082a5bd58c1757922c22c152bc8d23c4a708d37ccf)
(br 176
(k 8 11 0x31e6241a2c799f3841375dcd09896ac5dd876742ce709430c78bdb3ad58c89a52d65e5bd4edc5058c58d874bc3e48cb06a98d59371634ed8f16716731e57863d3761c50c9b9a6ce81de204a9079d972a583191197246da8c33e448cc5a42a989093308cac69dacedeb2a1db37a3484cd7f0bf9c23061661866fa662fe63d791e5ab1790c337c978ed8688ca60cde9c257a760e137c38463c2d4f31ec6558313b78420442b7a578cd9ab26e50cd35dc59c694c48bd8c35e4694c4b2a3784d9ae1976d460c36d9730c654c48de9b83847996a34d4358dad)
(br 66
(br 206
(k 7 10 0x8b06d8559c23ea6e2323ac254e14ec1b634c910db187384a1654332484a71161b944cbba8e08b0fa0fa708b61de4bcb34ed6b03d8f2284518e10a39a6679be0f93841f27091615b1167089b9e6d580f963cc73843bcf361d330b71b615e51c8c88d384d1)
(k 8 14 0x468b19022b25dc50c5dc8111a508690bb90263ae205a9c240aca14737c58c2d9331a2798689c225e59cb88ea26e332a1aca062c898dea19022f61f45eccca86688688815c5956c40e144c5ed3b5e429c6f9790f20b65e433cdf02ca70872378f12d48166451c6f86f8a9b2a31ccf13316a79ae2069384d113b0810b51372861a595644e13e5c50af2b213b33c709be01e4e11f537079b665ed3b1530adbf63cd3b04bdbf6ecc8ab2a1b0e1593cc31e4586f98f18f705ab13731ec39c2998a392f0af31c1436d58705a9c22fe61d2f3cd3b5e433c2d4e106d4f34dd871b30b51e69b94765461d3309db0e1c2998704b19024dc999475e57f0db1874eca3851d1f22c4cc204b53cd437641e4046aee5a9a6408d103bca71a41633c4b51be4099e0a758cdb09995e1165583d8ab0bb8de2c6b9a865a80e4b525458c50d77344e16c5ad14318e14e778df1b60b520422cd13cc11655833c8b15e5a8d13856d))
(br 46
(k 8 12 0x286b59337a4204d10dc902b28b59911a21e11dedc8f362cb8b2a0b34cc33cdf0e12662765ac9b9e647c8b6ac51c2a43cc8122c232284db13b10f734cf37c316a18b28f31c29dad6cc8508a9827c7cb8ab5b321e64bc204e14ec18e708c79e69986d8a9a661c253a6ec38b58345ad0f36559706f8f22eecba864dcd305ac0f6699be11668834cdf654a90b19c532a6f9426d816347c8b5ac232509be177142788699be5a8204f11beca99e02ac670d2469a20aa08b2ac5ab825cc8138589)
(k 8 15 0x1866f82343c9becc89d8f90df36c204e161c30cd30df0d73e41420fa559027098e0d3654ad8caa8e8f83bc6f95e1a62b83c869a6e5f8689f213761c61d8f385770d305f94e37d632e211f1e65083cca14c4122ea9991f2708384df2ee2c6204709333cdf523419f4ed871a632e63d635941a2b189d9470bf16311a79be2cc8cc8b58db61d716541be3ac7c8409c2468c3aca2ee594d11713c21a21b67cb0e32e69b2ace8b18489a23aa1a45a91a1c959cccb2ab683858f0559a2342619021376549d9b60db29c3ccc31a2cc8618db1d50d2d8816629c6f3840ded09861765b8db61c344538918db285950e118636c6758c26e7789b94737c8f8f90ad98f204e10384a12d4f32bc1234dc65d4730c2d451cc33cc3e48f8f336cd36b589)))))
(br 204
(br 177
(k 8 13 0x3a47597b362468a50c4b0e18638446b62d683e5951875941f433c7996a2f6ca9796b406fbf66193605f986ca87c8c336ab5b720bf30c1e4b53cce906894a14aa98344f323443c26ca511a7c98231e06f1ae4695361cca8c999f0cf99ec78db19f306166cb8918e6b2eddad60df33d956e467c6ecbf0cfafeca85f8378e92d5873cd894ec36c36db10f930436c30c37c5ec62c9130d9522e748e699b62476c37b62dc81362fa2d47b48ce118936c29460d5b2dcc717d061892c485a8c32fc30c14ab2b62b78d28c1b2e1ad6d5895fcf34dc1171dcb719e16e5a8d316f16f57c2dc165764b514270b561b622e36ce1069b1e79b2a070b624299e3d8be87496a0f333cd33e433cad816a70a2e2dc9b0cf47c5bc15e8b9a6136189204af2d4f323543)
(br 171
(k 8 14 0x30c1bf5c4b5b8a17b45c7d56b23433ec48b59d2e6a621c230c30d7f074986caa26070a2e0c15ad0f6740de26cc33a45fc6259544c376918678b51a6b58918d356d9f06988d344234e96456d04f9953a4678c397938435c708cf03389d62416a65460cb3724e930c6f16508d624312709461867481e451ce16fc3843e4a96243e408d5ac7930ce907cad65f4c11bdb901e48d1027484f9b60b561cbc9c24d83e85f9a213a3445ab1217e22c1e4b53a40bf234d1304f30b513e36c0f63c88111a6786d9f20a32d4e10469a21f22ca3e8d15ac744fa8f911a5958767465433c6dacab690a9d8708d30812d438428c8b9891743846790a3d87088d86b9165a93e1be61cc58488812361d23c96a1e66991aa1831c9f0bca7648ce10beb9e2be312378cd86f6e4e930c37e6c4215956e4639b618f0c333a70b1604fb0eb89651910bf13ecfaf29d9313cd37)
(k 8 12 0x36c44c7899e1564f8304b68ef33c8d0b596d204f90c30508eb36c7c98e9b857c30dcf44c1ec6195951c37cad8ca889b5ac786d936060ada67b9e1ad182b6a3ea18899bb1be15961c61cdb16d226a9814acfab28ba861822fa48ce90d998248d6d51c0b31be749861d210db90db1be0ab30e678db70c5f90a1be4da768daf62262d45f8a537614a6f86c51301d646982e5ab218663c30ca50c11d2dca1e14a10a37c26ce95641d24d8855b51b51c3621b663a260db186ceab21d21823e87c98e87a6e16d33c2d4609f20db5b51b50d6f)))
(br 144
(k 8 14 0x1ae36c61834ccf06f8ef33dbd5dc30c65433db308d6c513033c6db5ae592f564694c782bc60b4a2f263db36b5775bc0c7afef09c51e13041beca9796f5590ca9d230464cd8b5a1bd654b8867b62ceaeebd858ce905dd9d2f222c813e430e6f8758c3ab2e783e4d32de61d771912f22f6dc876db958c25407b2bddb0de46aee32e58c5dd79244e90749875ec37d5917b58c30e489d6b0986152304b185095937c16e30c6f0d114e5582de58c7b65452942759b69b87486b9f21be1f26987c9566d82b24684696a6f8ef02d5ad0a1174853c4cf50c0c75b4e91f20ea2342bc6f13608d644bd85e4c89161164dada244e909113a0a32fc758df5656130d33)
(k 8 14 0x1874cc18e3dac615627cf30e930c5943cc5c458dad30d890f30b509f5b4ce99e428b1827c751a1654f315726e19561d3330ce92041dc3cc951871331e5710b889533c7998252851cc302d45d382368429026785dd4718628e8dade09b35c63868868ab2116b881e43a8692ac6890a2e22e2558558f6171195564ab4bce90d109f09f1a42da4594ab89827986ac32a45b5a4081bc26c8122c136528f2b8986998102ca99e304102619d2b1b7a17d14a2053123628618e9bac60692ac1cca526255c50c54d3714ab19e613133a40834852ae235a26c1331dca9baa988abaee26eb19027498612a0da34850d631631a48533db1)))))
(br 182
(k 8 14 0xab82d689aaea38bf9530d734439c44d7b665330dc8ef3823e46d0bb90f27c3e9c13326f8898bd9bd7841b939c7d70437d994cc12f1f4af345690214bf34426cbb98610a5ed630d11862141d244cc369557036977244344855a45a4748a996944d431171a22f22ee61a1e0c346d7b061af643d6f0cc9952fe89aae5a54709115927444cc38c15a417f1f5a50853042b259c294c317f32a89b324eaf610a063c5144d99274cb19d39a59c7485e8e95e42d62d60c713e39c7d63d9344dc1074b365ac28e89b1e0a50f23688990ab8851c36a261d25eaf2bf863c3cab20bf9a25e49d1795ec2f661ade5faa612214744c855a5bd4ccf1)
(br 94
(k 8 13 0x16e51d770bd98750c9984d9771652eee58a1ac6dea26488bc85e4999224e850c9993a6b822cb4a6613a244d12bd5948406d12c2feba8d28993b02753344c6953b09d0b1b4a9b8c89994ed7f13b33c911a10c72665e408b5e4855d451ca18c88b197b5e42753328ebf8bd94354c9144c10a3884bc99ae21a2c88d22c6136b4899a262d24cc22cb72d65f9229db7a2d6143484b5aa61332442448513326d3b0912d6147484244cf0955a4d12bc67cbd84ea662424cc6f090aa65a42f6b19694ec13aa9a664d8b49475dcc3564f1)
(k 8 14 0x11309d97e44c910489be15e77ab210a1f4266618b99ce1332bce92441871b4af04895e73827ca393330c51c2d62eeb493ea19332bcdf565211591331be898bc889b321365dc26cbbafe1dc9106446d1a435c68922de8b7843d3b58c1a43324a90a26c9da66ca8cf97b2c6326332a9a66ac9e21ae182265130d70265bd14328e3244cb2a73a263e8a39630e71790da74899ba289922079134428999422f22e69982ed3335c2844ccd12bce70bb92f2c24689995e77ab290856467cdf44c18650c65463c24cc7afecca6689816f30d9932a99ab20cc9860ee68aae03bc618851e6deace5ed994cd3b3c450c1d24c850cde8f217b3044c9ce3e85fd331336f49144c3441766b84895e9982a6cba6650cf10d108d4cc5bc5bca382fd994cc8d30cef565216749d))))))

theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  let fixed : List (Nat × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, false), (148, true), (147, false)] ++ [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, true), (174, false)]
  have hbits : (mask true fixed, mask false fixed) = (0x10000b00000004000000000000000000000000, 0x4004006c401444400000000000000000000000000000) := by unfold fixed; decide +kernel
  refine close_prescribed (l := fixed) ?_ (not_goal ha) (by rw [hbits]; exact closed0)
  unfold fixed
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h132, h146, h128, h150, h149, h148, h147]
  · exact hq p hp

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1.result
