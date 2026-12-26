import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3

-- The bitmask propagation checker adapts the Green14.W_3_15 certificate by Michael Siebert.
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
def force15 (M d b : Nat) : Nat :=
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
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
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
def two15At (_M u b d : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let d16 := Nat.mul 16 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let t2 := Nat.land u (Nat.shiftRight u d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  match Nat.beq b4 0 with
  | true => 0
  | false =>
    let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u2 d2))
    let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 (Nat.shiftRight u2 d2))
    let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
    let u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u4 d4))
    let t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 (Nat.shiftRight u4 d4))
    let u16 := Nat.lor (Nat.land u8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight u8 d8))
    let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
    let r := Nat.lor (Nat.land t16 (Nat.shiftRight b d16)) (Nat.land u16 (Nat.shiftRight u d16))
    let m1 := Nat.lor r (Nat.shiftLeft r d)
    let m2 := Nat.lor m1 (Nat.shiftLeft m1 d2)
    let m4 := Nat.lor m2 (Nat.shiftLeft m2 d4)
    let m8 := Nat.lor m4 (Nat.shiftLeft m4 d8)
    Nat.land u (Nat.lor m8 (Nat.shiftLeft r d16))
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
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  by
    simp only [two15At] at h
    split at h
    · simp [Bit] at h
    · exact (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
lemma mask_tile (g N r : Nat) (hN : N ≤ 279) (hm : Masked N g r)
    (hbound : r < 2 ^ (560 * 2 ^ g)) :
    r &&& tiles g (low N) = r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases h : r.testBit i with
  | false => simp
  | true =>
    have hue : i < 560 * 2 ^ g := by
      by_contra! hb
      have hlt : r < 2 ^ i := lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by decide) hb)
      rw [Nat.testBit_lt_two_pow hlt] at h
      contradiction
    let j := i / 560
    let k := i % 560
    have hi : i = 560 * j + k := by
      dsimp [j, k]
      omega
    have hj : j < 2 ^ g := by
      dsimp [j]
      omega
    have hk : k < 560 := Nat.mod_lt _ (by decide)
    have hkN : k < N := by
      by_contra! hx
      exact hm j k hj hx hk (by change r.testBit (560 * j + k) = true; rwa [← hi])
    rw [Bool.true_and, hi]
    exact (tile_bit g (low_lt_512 hN) hj hk).mpr (bit_low.mpr hkN)

private def Under (M a : Nat) : Prop := ∀ i, Bit a i → Bit M i

private lemma under_left {M a b : Nat} (h : Under M a) : Under M (Nat.land a b) :=
  fun i hi => h i (bit_and.mp hi).1

private lemma under_right (M a : Nat) : Under M (Nat.land a M) :=
  fun _ hi => (bit_and.mp hi).2

private lemma under_or {M a b : Nat} (ha : Under M a) (hb : Under M b) : Under M (Nat.lor a b) :=
  fun i hi => (bit_or.mp hi).elim (ha i) (hb i)

private lemma lean_rshift {M a d b : Nat} (h : Under M a) :
    Nat.land a (shR1 M d b) = Nat.land a (Nat.shiftRight b d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  change Bit (Nat.land a (shR1 M d b)) i ↔ Bit (Nat.land a (Nat.shiftRight b d)) i
  rw [shR1, bit_and, bit_and, bit_and]
  exact ⟨fun ⟨ha, hb, _⟩ => ⟨ha, hb⟩, fun ⟨ha, hb⟩ => ⟨ha, hb, h i ha⟩⟩

def force15Core (M d b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let d16 := Nat.mul 16 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  match Nat.beq b8 0 with
  | true => 0
  | false =>
    let b16 := Nat.land b8 (Nat.shiftRight b8 d8)
    let st17 := shR1 M d16 M
    let f1 := shL1 M d16 (Nat.land st17 b16)
    let st16 := Nat.land st17 (Nat.shiftRight b d16)
    let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (shL1 M d8 (Nat.land st16 b8))
    let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4))
    let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
    Nat.lor f1 (Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b)))
lemma force15Core_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {g j d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd17 : d ≤ 17)
    (hmb : Masked N g b) (hbnd : b < 2 ^ (560 * 2 ^ g)) (fb : Fact N c false j b) :
    Fact N c true j (force15Core (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  have hb : Under M b := by
    intro i hi
    have h : Bit (Nat.land b M) i := by
      change Bit (b &&& M) i
      rwa [mask_tile g N b hN hmb hbnd]
    exact (bit_and.mp h).2
  have h2 : Under M (Nat.land b (Nat.shiftRight b d)) := under_left hb
  have h4 : Under M (Nat.land (Nat.land b (Nat.shiftRight b d))
      (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (2*d))) := under_left h2
  let b4seed := Nat.land (Nat.land b (Nat.shiftRight b d))
    (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (2*d))
  have h8 : Under M (Nat.land b4seed (Nat.shiftRight b4seed (4*d))) := under_left h4
  simp only [force15Core]
  split
  · intro i _ hi
    simp [AtBit, Bit] at hi
  · have ht := force15_sound hN hj hn hd hd17 hmb fb
    change Fact N c true j (force15 M d b) at ht
    simp only [force15] at ht
    simp only [b4seed] at h8
    simp only [lean_rshift hb, lean_rshift h2, lean_rshift h4, lean_rshift h8] at ht
    have hst17 : Under M (shR1 M (16*d) M) := under_right _ _
    simp only [lean_rshift hst17] at ht
    let b8 := Nat.land (Nat.land (Nat.land b (Nat.shiftRight b d))
      (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (2*d)))
      (Nat.shiftRight (Nat.land (Nat.land b (Nat.shiftRight b d))
      (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (2*d))) (4*d))
    let st16 := Nat.land (shR1 M (16*d) M) (Nat.shiftRight b (16*d))
    have hst16 : Under M st16 := under_left hst17
    simp only [st16] at hst16
    simp only [lean_rshift hst16] at ht
    let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 (8*d)))
      (shL1 M (8*d) (Nat.land st16 b8))
    have hst8 : Under M st8 := under_or (under_left hst16) (under_right _ _)
    simp only [st8, st16, b8] at hst8
    simp only [lean_rshift hst8] at ht
    let b4 := Nat.land (Nat.land b (Nat.shiftRight b d))
      (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (2*d))
    let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4*d)))
      (shL1 M (4*d) (Nat.land st8 b4))
    have hst4 : Under M st4 := under_or (under_left hst8) (under_right _ _)
    simp only [st4, st8, st16, b4, b8] at hst4
    simp only [lean_rshift hst4] at ht
    let b2 := Nat.land b (Nat.shiftRight b d)
    let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2*d)))
      (shL1 M (2*d) (Nat.land st4 b2))
    have hst2 : Under M st2 := under_or (under_left hst4) (under_right _ _)
    simp only [st2, st4, st8, st16, b2, b4, b8] at hst2
    simpa only [lean_rshift hst2, Nat.mul_def] using ht

private def force3Lite (_M d r : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let pair := Nat.land r (Nat.shiftRight r d)
  let mid := Nat.land r (Nat.shiftRight r d2)
  Nat.lor (Nat.lor (Nat.shiftRight pair d) (Nat.shiftLeft mid d))
    (Nat.shiftLeft pair d2)

private lemma force3Lite_sound {N g j d r : Nat} (hN : N ≤ 279) (hj : j < 2^g)
    {c : Nat → Bool} (hn : ¬ Goal N c) (hd : 0 < d) (h2d : 2*d ≤ 281)
    (hbound : r < 2^(560*2^g)) (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Lite (tiles g (low N)) d r) := by
  intro y hy hb
  let x := 560*j+y
  let M := tiles g (low N)
  change Bit (force3Lite M d r) x at hb
  have hprove := force3_sound hN hj hn hd h2d hm fr y hy
  apply hprove
  change Bit (force3 M d r) x
  have hmask : Bit M x :=
    (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
  have mbit (z : Nat) (hz : Bit r z) : Bit M z := by
    have h : Bit (Nat.land r M) z := by
      change Bit (r &&& M) z
      rwa [mask_tile g N r hN hm hbound]
    exact (bit_and.mp h).2
  simp only [force3Lite, bit_or, bit_and, bit_down, bit_up] at hb
  have hh := hb
  simp only [force3, shR1, shL1, bit_or, bit_and, bit_down, bit_up]
  rcases hh with (hh | hh) | hh
  · have h2 : Bit r (x+2*d) := by
      rw [show x+2*d = x+d+d by omega]
      exact hh.2
    exact Or.inl (Or.inl ⟨⟨hh.1, hmask⟩, ⟨h2, hmask⟩⟩)
  · exact Or.inl (Or.inr ⟨⟨hh.1, hh.2.1, hh.2.2, mbit _ hh.2.1⟩, hmask⟩)
  · exact Or.inr ⟨⟨hh.1, hh.2.1, hh.2.2, mbit _ hh.2.1⟩, hmask⟩

def step (dm M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3Lite M d s.1) dm s.2) M
  let r := Nat.land (gatherAcc (fun d => force15Core M d b) 17 s.1) M
  (r, b)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j dm : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hdm : dm ≤ 139)
    {c : Nat → Bool} (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step dm (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, hrb, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3Lite M d s.1) dm s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact dm s.2
    (fun d hd1 hdd => force3Lite_sound hN hj hn hd1 (by omega) hrb hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15Core M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15Core_sound hN hj hn hd1 hd15 hmb' (land_lt_of_lt hMlt) fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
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
private def laneFlags (g m : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  Nat.sub (Nat.lor m guard) (tiles g 1)

private def present (g m : Nat) : Nat :=
  Nat.land (Nat.shiftRight (laneFlags g m) 279) (tiles g 1)

private def gatherTwo15 (u b : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, p1, p2 => (p1, p2)
  | n + 1, p1, p2 =>
    let x := two15At 0 u b (Nat.add n 1)
    gatherTwo15 u b n (Nat.lor p1 x) (Nat.lor p2 (Nat.land p1 x))

private lemma gatherTwo15_sub (u b : Nat) :
    ∀ n p1 p2, (∀ i, Bit p1 i → Bit u i) → (∀ i, Bit p2 i → Bit u i) →
      (∀ i, Bit (gatherTwo15 u b n p1 p2).1 i → Bit u i) ∧
      (∀ i, Bit (gatherTwo15 u b n p1 p2).2 i → Bit u i)
  | 0, _, _, h1, h2 => ⟨h1, h2⟩
  | n + 1, p1, p2, h1, h2 =>
    gatherTwo15_sub u b n _ _
      (fun i hi => (bit_or.mp hi).elim (h1 i) two15At_sub)
      (fun i hi => (bit_or.mp hi).elim (h2 i) (fun h' => h1 i (bit_and.mp h').1))

private def choose (g M a b : Nat) : Nat :=
  let has := present g a
  let full := Nat.sub (Nat.shiftLeft has 279) has
  Nat.lor a (Nat.land b (Nat.xor M full))

private lemma choose_sub {g M a b : Nat} (ha : ∀ i, Bit a i → Bit M i)
    (hb : ∀ i, Bit b i → Bit M i) : ∀ i, Bit (choose g M a b) i → Bit M i :=
  fun i hi => (bit_or.mp hi).elim (ha i) (fun h' => hb i (bit_and.mp h').1)

private def pickTier (g M cA cB cC cD x : Nat) : Nat :=
  let t0 := choose g M (Nat.land x cA) (Nat.land x cB)
  let t1 := choose g M t0 (Nat.land x cC)
  let t2 := choose g M t1 (Nat.land x cD)
  choose g M t2 x

private lemma pickTier_sub {g M cA cB cC cD x : Nat} (hx : ∀ i, Bit x i → Bit M i) :
    ∀ i, Bit (pickTier g M cA cB cC cD x) i → Bit M i := by
  have ha : ∀ i, Bit (Nat.land x cA) i → Bit M i := fun i h => hx i (bit_and.mp h).1
  have hb : ∀ i, Bit (Nat.land x cB) i → Bit M i := fun i h => hx i (bit_and.mp h).1
  have hc : ∀ i, Bit (Nat.land x cC) i → Bit M i := fun i h => hx i (bit_and.mp h).1
  have hd : ∀ i, Bit (Nat.land x cD) i → Bit M i := fun i h => hx i (bit_and.mp h).1
  exact choose_sub (choose_sub (choose_sub (choose_sub ha hb) hc) hd) hx

private def preferences (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pm := gatherTwo15 u s.2 17 0 0
  let base := choose g M pm.2 (choose g M pm.1 u)
  pickTier g M (tiles g 0x3ffffffe0000000000000000000000000000000) (tiles g 0x3ffffffffffffffffe00000000000000000000000000) (tiles g 0x7fffffffffffffffffffffffffffff00000000000000000000) (tiles g 0xffffffffffffffffffffffffffffffffffffffffff80000000000000) base

private lemma preferences_sub {g M i : Nat} {s : Nat × Nat}
    (h : Bit (preferences g M s) i) : Bit M i := by
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  have hu : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hpm := gatherTwo15_sub u s.2 17 0 0 (fun _ hz => by simp [Bit] at hz) (fun _ hz => by simp [Bit] at hz)
  have hbase : ∀ k, Bit (choose g M (gatherTwo15 u s.2 17 0 0).2 (choose g M (gatherTwo15 u s.2 17 0 0).1 u)) k → Bit M k :=
    choose_sub (fun k hk => hu k (hpm.2 k hk)) (choose_sub (fun k hk => hu k (hpm.1 k hk)) hu)
  exact pickTier_sub hbase i h

def pickMask (g M : Nat) (s : Nat × Nat) : Nat := firstPerLane g M (preferences g M s)

lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i :=
  preferences_sub (firstPerLane_sub h)

lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  have hM := tiles_bound g (low_lt_512 hN)
  have hp : preferences g (tiles g (low N)) s < 2 ^ (560 * 2 ^ g) :=
    lt_of_le_of_lt (le_of_sub_bits (fun _ h => preferences_sub h)) hM
  refine ⟨fun j x hj hx hlt h => masked_M N g hN j x hj hx hlt (pickMask_sub_M s h),
    lt_of_le_of_lt (le_of_sub_bits (fun _ h => pickMask_sub_M s h)) hM, ?_⟩
  exact fun j y z hj hy hz hby hbz => firstPerLane_uniq (by omega) hp hj hy hz hby hbz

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
def collect (table : Nat) : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let idx := Nat.land (Nat.shiftRight code 1) 255
      let p := Nat.land (Nat.shiftRight table (Nat.mul 9 idx)) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect table h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect table h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover (table : Nat) {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect table h code s).size ∧
      ∃ j < (collect table h code s).size, Fact N c true j (collect table h code s).red ∧ Fact N c false j (collect table h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let idx := Nat.land (Nat.shiftRight code 1) 255
      let p := Nat.land (Nat.shiftRight table (Nat.mul 9 idx)) 511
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
      let l := collect table h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect table h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover table hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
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
        rcases collect_cover table hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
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


lemma b {s : Nat × Nat} (p : Nat)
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


-- Each table entry is a cell number or two child indices.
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


private lemma laneFlags_lt {g m : Nat} (hm : m < 2 ^ (560*2^g)) :
    laneFlags g m < 2 ^ (560*2^g) := by
  apply lt_of_le_of_lt (Nat.sub_le _ _)
  apply Nat.or_lt_two_pow hm (tiles_bound g _)
  rw [shl_eq, one_mul]
  exact Nat.pow_lt_pow_right (by decide) (by decide)

private lemma laneFlags_split {g m : Nat} (hm : m < 2 ^ (560*2^(g+1))) :
    laneFlags (g+1) m =
      laneFlags g (m % 2 ^ (560*2^g)) +
      laneFlags g (m / 2 ^ (560*2^g)) * 2 ^ (560*2^g) := by
  let S := 560 * 2^g
  let x := m % 2^S
  let y := m / 2^S
  have hx : x < 2^S := Nat.mod_lt _ (Nat.two_pow_pos S)
  have hy : y < 2^S := by
    unfold y
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hm
  have he : m = x + y * 2^S := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hg : tiles g (Nat.shiftLeft 1 279) < 2^S := by
    apply tiles_bound
    rw [shl_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  have ho : tiles g 1 < 2^S := tiles_bound g (Nat.one_lt_two_pow (by decide))
  have hle1 : tiles g 1 ≤ Nat.lor x (tiles g (Nat.shiftLeft 1 279)) :=
    (tiles_one_le_guard g).trans (le_lor_right _ _)
  have hle2 : tiles g 1 ≤ Nat.lor y (tiles g (Nat.shiftLeft 1 279)) :=
    (tiles_one_le_guard g).trans (le_lor_right _ _)
  unfold laneFlags
  dsimp only
  conv_lhs =>
    rw [tiles, tiles, tiles_shift_eq, ← eq_testBit_add_pow hg, ← eq_testBit_add_pow ho,
      he, lor_split hx hg, sub_split hle1 hle2]

private lemma laneFlags_absent {g m j : Nat} (hm : m < 2 ^ (560*2^g)) (hj : j < 2^g)
    (hz : ∀ x < 560, ¬ AtBit j m x) : ¬ AtBit j (laneFlags g m) 279 := by
  induction g generalizing m j with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst j
    have hm0 : m = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < 560
      · have h := hz i hi
        cases eq : m.testBit i
        · simp
        · exact (h (by simpa [AtBit, Bit] using eq)).elim
      · have ht : m < 2^i :=
          lt_of_lt_of_le (by simpa using hm) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow ht]
        simp
    subst m
    change ¬ (laneFlags 0 0).testBit (560*0+279) = true
    decide +kernel
  | succ g ih =>
    let S := 560 * 2^g
    let x := m % 2^S
    let y := m / 2^S
    have hx : x < 2^S := Nat.mod_lt _ (Nat.two_pow_pos S)
    have hy : y < 2^S := by
      unfold y
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hm
    have he : m = x + y*2^S := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    intro hb
    change Bit (laneFlags (g+1) m) (560*j+279) at hb
    rw [laneFlags_split hm, eq_testBit_add_pow (laneFlags_lt hx)] at hb
    by_cases hleft : j < 2^g
    · have hi : 560*j+279 < S := by dsimp [S]; omega
      have hx0 : ∀ q < 560, ¬ AtBit j x q := by
        intro q hq hbit
        apply hz q hq
        change Bit m (560*j+q)
        rw [he, eq_testBit_add_pow hx]
        exact (bit_or.mpr (Or.inl hbit))
      apply ih hx hleft hx0
      rcases bit_or.mp hb with hl | hr
      · exact hl
      · exact False.elim (by have := (bit_up.mp hr).1; omega)
    · let j' := j-2^g
      have hj' : j' < 2^g := by dsimp [j']; rw [Nat.pow_succ] at hj; omega
      have hjrel (q : Nat) : 560*j+q=S+(560*j'+q) := by dsimp [S,j']; omega
      have hy0 : ∀ q < 560, ¬ AtBit j' y q := by
        intro q hq hbit
        apply hz q hq
        change Bit m (560*j+q)
        rw [he, eq_testBit_add_pow hx, hjrel]
        refine bit_or.mpr (Or.inr (bit_up.mpr ⟨by omega, ?_⟩))
        change Bit y (S + (560*j'+q) - S)
        rwa [Nat.add_sub_cancel_left]
      apply ih hy hj' hy0
      rcases bit_or.mp hb with hl | hr
      · have := bit_lt_bound (laneFlags_lt hx) hl
        rw [hjrel] at this
        omega
      · have h' := (bit_up.mp hr).2
        rw [hjrel] at h'
        change Bit (laneFlags g y) (S+(560*j'+279)-S) at h'
        rwa [Nat.add_sub_cancel_left] at h'


private lemma present_absent {g m j : Nat} (hm : m < 2^(560*2^g)) (hj : j < 2^g)
    (hz : ∀ x < 560, ¬ AtBit j m x) : ¬ Bit (present g m) (560*j) :=
  fun h => laneFlags_absent hm hj hz (bit_down.mp (bit_and.mp h).1)

private def unresolved (g a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (present g (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved g a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  have hbound : Nat.land s.1 s.2 < 2 ^ (560*2^g) :=
    lt_of_le_of_lt Nat.and_le_left hs.2.2.2.2.1
  have hno : ¬ Bit (present g (Nat.land s.1 s.2)) (560*j) := by
    apply present_absent hbound hj
    intro x hx h
    obtain ⟨hr, hb⟩ := bit_and.mp h
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h hx hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))
  unfold Bit at *
  rw [testBit_xor', ha]
  cases hc : (present g (Nat.land s.1 s.2)).testBit (560*j)
  · rfl
  · exact False.elim (hno hc)

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def advanceCheck (dm g M a : Nat) : Nat → (Nat × Nat) → Bool × Nat × (Nat × Nat)
  | 0, s => (false, a, s)
  | n + 1, s =>
    let t := step dm M s
    let a' := unresolved g a t
    match Nat.beq a' 0 with
    | true => (true, 0, t)
    | false =>
      match Nat.beq t.1 s.1 with
      | true =>
        match Nat.beq t.2 s.2 with
        | true => (false, a', t)
        | false => advanceCheck dm g M a' n t
      | false => advanceCheck dm g M a' n t

private lemma advanceCheck_sound {c : Nat → Bool} (hn : ¬ Goal 279 c)
    {dm g j : Nat} (hj : j < 2 ^ g) (hdm : dm ≤ 139) :
    ∀ (n a : Nat) (s : Nat × Nat),
      StateOk 279 g j c s → Bit a (560 * j) →
      let res := advanceCheck dm g (tiles g (low 279)) a n s
      res.1 = false ∧ Bit res.2.1 (560 * j) ∧ StateOk 279 g j c res.2.2
  | 0, a, s, hs, ha => ⟨rfl, ha, hs⟩
  | n + 1, a, s, hs, ha => by
    let M := tiles g (low 279)
    let t := step dm M s
    let a' := unresolved g a t
    have ht : StateOk 279 g j c t := step_sound (by decide) hj hdm hn hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    have hnz : Nat.beq a' 0 = false := nonzero_mask ha'
    simp only [advanceCheck]
    change (let res := match Nat.beq a' 0 with
      | true => (true, 0, t)
      | false =>
        match Nat.beq t.1 s.1 with
        | true =>
          match Nat.beq t.2 s.2 with
          | true => (false, a', t)
          | false => advanceCheck dm g M a' n t
        | false => advanceCheck dm g M a' n t
      res.1 = false ∧ Bit res.2.1 (560 * j) ∧ StateOk 279 g j c res.2.2)
    rw [hnz]
    dsimp only
    cases Nat.beq t.1 s.1 with
    | false => exact advanceCheck_sound hn hj hdm n a' t ht ha'
    | true =>
      cases Nat.beq t.2 s.2 with
      | true => exact ⟨rfl, ha', ht⟩
      | false => exact advanceCheck_sound hn hj hdm n a' t ht ha'

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | [fuel], g, a, s => (advanceCheck 139 g (tiles g (low 279)) a fuel s).1
  | fuel :: f2 :: r2, g, a, s =>
    let M := tiles g (low 279)
    let res := advanceCheck 100 g M a fuel s
    match res.1 with
    | true => true
    | false =>
      let a' := res.2.1
      let t := res.2.2
      match Nat.beq a' a with
      | true =>
        trail (f2 :: r2) (Nat.add g 1) (Nat.lor a (Nat.shiftLeft a (Nat.shiftLeft 560 g)))
          (splitLanes g M t)
      | false =>
        let z := compact g a' t
        let g' := width z.count
        let u := active g' z.count
        trail (f2 :: r2) (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
          (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False
  | [], _, _, _, _, _, _, _, h => by simp [trail] at h
  | [fuel], g, a, s, j, hj, hs, ha, h => by
    have hdead := (advanceCheck_sound hn hj (by decide : 139 ≤ 139) fuel a s hs ha).1
    simp only [trail] at h
    exact Bool.noConfusion (hdead.symm.trans h)
  | fuel :: f2 :: r2, g, a, s, j, hj, hs, ha, h => by
    have hres := advanceCheck_sound hn hj (by decide : 100 ≤ 139) fuel a s hs ha
    rcases hres with ⟨hdead, ha', ht⟩
    rw [trail] at h
    dsimp only at h
    rw [hdead] at h
    dsimp only at h
    cases hsame : Nat.beq (advanceCheck 100 g (tiles g (low 279)) a fuel s).2.1 a with
    | true =>
      rw [hsame] at h
      obtain ⟨k', hk'', hbound, hst⟩ :=
        splitLanes_sound (by decide) hj ht ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2
      have hact := active_step hk'' ha
      rw [← tiles_shift_eq] at hact
      exact trail_sound hn (f2 :: r2) _ _ _ _ hbound hst hact h
    | false =>
      rw [hsame] at h
      let a' := (advanceCheck 100 g (tiles g (low 279)) a fuel s).2.1
      let t := (advanceCheck 100 g (tiles g (low 279)) a fuel s).2.2
      let z := compact g a' t
      let g' := width z.count
      obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
      change k < z.count at hk
      have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
      have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
      obtain ⟨k', hk'', hbound, hst⟩ :=
        splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
          hclip.2.2.2.2.1 hclip.2.2.2.2.2
      have hact := active_step hk'' (active_bit hk' hk)
      rw [← tiles_shift_eq] at hact
      exact trail_sound hn (f2 :: r2) _ _ _ _ hbound hst hact h

private def cellTable : Nat := 0x8541dfcfd7e3edf4f97bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aab552a550a75329548a350a813e9e4e26d34994c255269247a391a874320d04813e9f0f67a3c1dcea74391c4e06f371b0d6693419ccc653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3a1c0d86832180b8582612

private def rejectFast (code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect cellTable 36 code s
  let g := width z.size
  trail [3, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {code : Nat} {s : Nat × Nat}
    (hchk : rejectFast code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  let z := collect cellTable 36 code s
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover cellTable (by decide : 279 ≤ 279) 36 code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ width z.size := lt_of_lt_of_le hj (width_ge _)
  exact trail_sound hn [3, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) hchk

private theorem k (code : Nat) {s : Nat × Nat}
    (hok : rejectFast code s = true := by decide +kernel) : ClosedState 279 s :=
  rejectFast_sound hok

private theorem k0 {s : Nat × Nat}
    (hok : rejectFast 0 s = true := by decide +kernel) : ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker0 : ((((ClosedState 279 (0x2000040040110000080000000000000000000000000, 0x40000000000000000000000000000820821b04c2082000080000000000000000000000) ∧
ClosedState 279 (0x80040240500000000000000000000000000000000, 0x40000000000000000000000000020020821b00c2082000000000000000000000000000)) ∧
(ClosedState 279 (0x80040240110008000000000000000000000000000, 0x40000000000000000000000000000020821b04c2082000000000000000000000000000) ∧
ClosedState 279 (0x2000000040040500000002000000000000000000000000, 0x40000000000000000000000000020820821b00c2082000000000000000000000000000))) ∧
((ClosedState 279 (0x80000000040050100000002000000000000000000000000, 0x40000000000000000000000020820820821a00c2082000000000000000000000000000) ∧
ClosedState 279 (0x2000040040110000000002000000000000000000000, 0x40000000000000000000000000000820821b04c2082082080000080000000000000000)) ∧
(ClosedState 279 (0x2040040508000000000000000000000000000000, 0x40000000000000000000000000000000821b08c2082000000000000000000000000000) ∧
ClosedState 279 (0x80000040040500000000000000000000000000000000, 0x40000000000000000000000020020820823b00c2282000000000000000000000000000)))) ∧
(((ClosedState 279 (0x80040040500000000000000000000000000000000, 0x40000000000000000000000000020020823b00c2282000000000000000000000000000) ∧
ClosedState 279 (0x2000000040050100000080000000000000000000000000, 0x40000000000000000000000000820820821a00c2082000000000000000000000000000)) ∧
(ClosedState 279 (0x2000040040110200000080000000000000000000000, 0x40000000000000000000000000000820821b04ca082000000000000000000000000000) ∧
ClosedState 279 (0x2000040040500800000000000000000000000000000, 0x40000000000000000000000000000020821b00c228a000000000000000000000000000))) ∧
((ClosedState 279 (0x80000000040040500000002000000000000000000000000, 0x40000000000000000000000020820820821b00c2082000000000000000000000000000) ∧
ClosedState 279 (0x80040040130200000000000000000000000000000, 0x40000000000000000000000000000020823b04c2082800000000000000000000000000)) ∧
(ClosedState 279 (0x2040240110008000000000000000000000000000, 0x40000000000000000000000000000000821b84ca082000000000000000000000000000) ∧
ClosedState 279 (0x80840040110200000000000000000000000000000, 0x40000000000000000000000000000020823b06e2082000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 147
(b 141
(b 167
(b 186
(k 0x8328c6956c9f24a49adaed44d4909f58a6e5e9668994e49c4417643275064992a548d729)
(k 0x8a9947144d254349528ca484f66b1b42d2345de689a829281c65eb11ae22b93b45da2a41a1a4f89ac6d15798bb2f424506b920495889dac3))
(b 161
(b 186
(k 0x236bb58c892a451906b129c4a50653cdc0ca835d91e5197254986448fa9f)
(k 0x129869e6519f692a2b4711b58a627da2e9291b829378aae41c469195625497a45d05435299b88d9c4bb1947723ca929d3f2b12f2297a6ea86448891a4b127e36c3))
(b 164
(k 0x147a48fa4fac4264a727d76252b922c6b474c358b741768651a3ad7046e7a34d6d16378fa7684aa2cf51dca31f4b925ca7a4820e7a8b186a725cb928e6ebd)
(k 0xf5475da8aaf43b5197a9468e8a35895a5b9664a9ba8ab5ccf2e4c3))))
(b 161
(b 186
(b 117
(k 0x28c898ee9489eb129c7c91e41b049310e4994e21a811b50635cdc0da831dd6a131978f37b43441be4e212f41da4a94c4ca9f)
(k 0x309866eae4c103ca5ca96e95358d4311428e62769f2538d73748af42a4e240853a27114a5ba1a28323c771c4889ac6530d22b108f25e863693a91879408889ad52b5))
(b 123
(k 0x59224112b15488d9749f3cb743ca2692a0a21a5e3ed2f20c6b4591b2e51350d2f88a464fa4453a364f9babb)
(b 179
(k 0x21a98a22dd07da9d299ba4a8882ccb2fb4a511495a297a442d9bab513779a1a8aa2213d3c96af34fa4abb)
(b 193
(k 0x88bcd0514582a2a488489ba793492e35d250d0914a62a829da86cdc8aa229f96a5caa21ac6f25d4594c9422dae1847148c8b2756a48816d22711dcdd23c810539e4da97995769f)
(b 116
(k 0x2c697d750144d172372548c44ec6b684fa0d634bd139e8599474992c445464a89a369182eede6320d7594c14898bd0fcd13e4b5b8891ad5132452f15)
(k 0x9934497102b10811e5ba1c4dd1e4816897a919494c48d9e686a2a4351598a4a875dd1cb5))))))
(b 111
(b 149
(k 0x61bec89a5a98a3695c45191b298a4a89c3c20c41902438ef1d36622f926227b1d4c4819b9160e331474774fbcc80a528a9e646d1551c25ca647c3cc32e6622372925247a8279a0e3ae3)
(b 143
k0
(k 0x10f3e47d204891c40cb1d4ad1b1f48128cd944df246dca204e552d074c4204523c8d28994e22651124698d9f61ebb0d6728e22e9f20d69f23e3a0bb79a0c891e49723d7209e3ca0c9d1748f2061eb5)))
(b 116
(k 0x44e22a91e4990e53cd153e532829b2bd091a0d3212ef34749d7c8f280a0a6cad4d7344798ba5aa366e9f216af3374d90639d9e66ca9ef944e6e23af94f8495f3114c4fb53c7946d01414d944dcabb)
(b 123
k0
(b 146
(k 0x222792a50f24495065aba1e76bd51d081458ca4a827e2a653b5ea4bad51310d5a4ed7a84fbe63a89a320fa5d2549f11d76a1a92a32651e51387aecd7)
(k 0xf3aba65ea4a8d244a36879a2232f5254cf5152b4747d0a779a628c8de3e89f76c3d135d887bccdd4752313276a32f533c7a8a68e99e87a5d6b01)))))))
(b 117
(b 155
(b 123
(k 0xdea724e26a7e8dbbd1323cd53e415cf75e8c671a26252e327d1377a0c18d2a479d244c6f41a1e6a834a3c8727c8343d139489da273f49d2f46df2b9)
(b 179
(k 0x1de8b44d5f2c49896654a26778826f071995311e562739316cb74bd08b799265c91e539aa464fb57d06c7)
(k 0x4d4fb4c4ff414479aa9e96711113549de4197a59ca47d9066c8fb5c92541d1b47d1373ba421c8323d51639aaf5)))
(b 135
(b 161
(k 0x9b9f4e94ac43a3a14794ae433e5259c749a16241d1cb93e9d32f0914190e378d63c8fb011066eb0c1de3a358e33792927cb13686f408f24f4a744cfb0f)
(k 0x9f15c3a5628f9ee89a031b2021d27138d627b8749c5155cb1c49cf7a7a3e749724551d80986dd0de8a8949ace702eac58e8e9ce79a0c79719665c95283929454fb41c5990673b8cfb0f))
(b 149
(b 171
(b 184
(k 0x7a9a49f)
(b 206
(k 0xbd3cd07454e34c4fb22c9512ab3)
(k 0x20ce33ec77a0e1f8e41a4e341af48b2cc4c64a86a3a799257d8e74c5c66b10f4885a30a3a9898627e7722c952e8105de2b43c5898c952f4da1e674a1e4ad5c93a3b073d488a6214c54cb5b)))
(b 179
(k 0xe377be423af7495f2e73ed3136494a6222307454ae7d89896d3e475311f51b3ec7971ac519)
(k 0xc751c791945d154a722cf51b2779167a8f7639726d074d3dce7782e9c54f51c7d22d1d58c1c79a9e3ea3e0db1f88a1a8a88fad26d08373b8d153be3af923e7791617b11474a938c4fbbdf2c3)))
(b 165
k0
(b 141
(b 167
(b 123
(k 0x8eaf4195665ca0e106408a57b37284f73bc4bcca91a0e9f)
(k 0x10b10788a5a79a2b3710f2544c83a7c20d725190e9fa262e4a34e93f4702f66e6da7a4a8993e172834e89b9b4831f4691549f2063e12b374949f2ce5f1d))
(k 0x106ef28cff4acb90957984fa0c7d1c5de7fc1c09541916f346d7a4fc9f29d1b779670103bbce4e5c8ca7f9ee4fa9646cf727c8341ddec3))
(k 0x7da38d69794674be49b8664a457928b69891b8982d9b48141d3f0f))))))
(b 167
(b 141
(b 123
(k 0x8f1fd1518ca148cb741c9526e5181a573373dced47916bd0e716c8b474ee7b97a2994e5c91eb3)
(b 186
(k 0x4f9326b20c672749b8a909d94cdd7a4f883954a958a268f2cc1c53a3f86d2757a59952a3)
(k 0x43515494970ba6a9323893a59838cbd3f4a47d2a547471462a46748c19d469d9489ab549d7984ddaa6b4bc9d035a3cba4e8fa408ee9787759ac622b9)))
(b 129
(k 0x1636931c38d1d45562d73650748c15935a3e3a439466181bd668708b59b0c20e1b0f09d479471d948c12ccc328c2056259c7622ef)
(b 125
(k 0x4a5131466e9d6e7454e305d5ebbca103fc2cda10e47c44eb25d5211d75a8d3a71ae447513949de6aa2a23c833bd46b1)
(k 0x8f5caa42cd428e9ded748d2f2649d3ace5091a224146d722a4b93dc40946e7284f30a95884d4d6a95c97a419428a88ea3ddf116eb0cb5))))
(b 142
(b 141
(k 0x9251c057a58bcc274f3838c780bbcff474f50b12f5e6c3)
(k 0x12b48d0143d0b051dd72977b24c30474f3012e4a945ce55e96a43ce33956228e2eac586dd3d4405723ca3a7793a75992374712cc47e52ef474c722aa3a1e7da3ae3589ead7))
(b 122
(b 113
k0
(b 129
(k 0x44c953ac2cd0f7b9b2d7284878ba6ba3eef)
(k 0x11722d0b394f5244489170102464b01778e240a169193a7ab5c9f44ceb03ea5d4644e1e4a9d22a513404e72cc72a1e2e8fa4493238ac5ba10f2e93a41a448144c979c40ba71978f2a7a0272a65ded1)))
(b 112
(b 141
(k 0x8fbbc573244551677946bd0b928d6245b5d1324a6ea3ec3)
(b 135
(k 0x1ca64c4c951c41228a9bcb98d90228d153894eef079589024c94e4792a38a3e44d72dd)
(k 0x14773a2c48887a448722c8128d624e9ead73aca9044ac5151751f6e9025c932c3089ac4fa478ca8794e50b24b5)))
(b 102
(b 187
(b 111
(k 0x23638bbce50b2159f61248b31834a2d521244515c3338b1c79)
(k 0x264ef2e4d7344c944cc3083244711e57ad311d779a6202693dc5710616a3ad32757a3bcbd1fc292eb1fd1d989e6493ec4c5fe799cb235c952c7))
(b 177
(k 0x3942c5ae5eb7489244eb3d43e962d33250f0d32295a689ca548319f4892048311372a9271588319e6a495c811f5251c572c7)
(k 0x20da2ef374a93251330c202c7a4ab64ca6e89b4c0936f175134dc419d638d6d256395261932b90fa5482ea0c7d639124c9a61f4836e8a79f53f38986b1)))
(b 97
(k 0x25d7274c04a92d425c6d2a4b963b94b10f347dc63c8fa369cad70b1405bad1324d31ea5b9de5e97261891374d331c9d3d4c93450715)
(k 0xd748b1cdd2d497284d31016e942759ca69af4c9035b45c6548e25096a75992192509f6e31c5ae8390143cf73ece5445ba699d2b1))))))))),
(b 117
(b 149
(b 192
(b 153
(k 0xcd2aa7c852847d1d41d566289365197254a54415668791a798eaa69ee8ca2a4fd431d54543c514ae0e9d)
(b 105
(k 0x23d1a528ea43a4a87a770510d4a88a3491a2a88f20d4a87b1c1726bc5a462b3371cc9f3de869da06f9)
(k 0x4348a0ea9f2741153a3a92b5b8289d638fa8909b254a5828a5165f33b093638ea8388a978df2b)))
(b 180
(b 167
(k 0x172e126c7904fae54a3aace46aa427f0747d4a9dace3aa5eef)
(k 0x1527523485294ef1de7d2542560e3ecbc36d3e4692a529264d91e438a2d5d074b4939e9278fa2b050755493611f1f4549b1a52b52b1c27e3e114754548ac1d3a27d551ed2ae1))
(k 0x838779533d26e4e97a5b053e410f459ec74a1a7e6a98a52c5444a763e875978226a274a7e0a62a5628cad63859a7d07454f3315c319)))
(b 164
(b 79
(b 161
(k 0x88cbd23a890620e1e80a0f3d27a9bc552b)
(b 182
(k 0x939f36b16b54ab7434bc9ba86e12332b)
(k 0x4ed2d48c41d122468d5550781a1e07d83c9c2560e54c0c2a4b70f9d9c295cf423b3d54a5e93a5a70be482a9a959f687895ac489839c23e50f31c82a06878fa8727ce128d5329)))
(b 99
(k 0x2c507204452543888a4ad6d2b1117ca2ae104aa4cde5c9063a4c744c834393e286933149f2040a6c594a2a8ea7a89a1df2a9)
(b 124
(k 0x2143bd42b11f438926569427ca34a908d949123da5643c5d54a541c6164a9427c9523e848df2a96383cc2ddea5)
(b 89
(k 0x22a0e34bb46f27c812543353e51936549563892a13f0544d1a58902d505593946589d24f9864d84dca52a87)
(b 94
(k 0x43cab3bc9b2c26690a46d0c952465295683933548a51edde4dbb43360e558ab429064a52a52b545060a8e855aa4a51867a51852a6ca928e5287)
(k 0x831ed1aed28c950a5389de9ba0e4a8ab1f4a52555287))))))
(b 124
(b 167
(k 0x1f6919a40e54a5092a919231a53346c2c9d11183b840d3331c53a3e91a5292a89a1ea911d9ba0a8aa72978a2ef)
(b 161
(k 0x2a2619d47d0714693e438fa44a6eb1187454e241a6e6aa0ea5)
(b 179
(k 0x2a65a449069d050c648d2f93a28c9d41ac49593a95)
(k 0x589cf0d11a4a93a2956649c1412ab3829c2838b12949585c64ad8f29da16fb022a75125098e274a9224ea06351a252b27c9d5885d414214ac8b1ed674bcb13b52b03))))
(b 114
(b 180
(k 0x54be50343c87c1cef11e7c9de879068a8f92ad0ecd)
(k 0x96c0c4150743ce94550d4787ca948f1bc43cf95494a4aa1d73292b42b68a969d28aa1f193bc48c752560677a4a8fa26838958792944d3b08746c2d073bdf2e7))
(b 99
(b 179
(k 0x10d205130c73a90a9ea261a57b1d4817c92aa90ea63cac1724f96705466522a5071d5632cc814ae22e1)
(k 0x59ae49f3ec4f6221d4954ae530313e5ca56e945491837ae49f94845d0e224fd0758d334e5c2f90892ace54fc64e7))
(b 94
(k 0xeaa13bd2d3a49b07c96e228eaaca50f91c652729de4d9d29f1ce13f0d39c3a6aa6a92b11464b64a408e8b559431143519439f616d66a3b111bc54a26e74663f0f)
(k 0x6f4aacc5b05b4a71a389166a9f69f0ab389621727527dd23a52a87)))))))
(b 107
(b 164
(b 177
(k 0x3b4234b656962145022050ea718cb924c77ace7692a498918c65b39d1a049a2a34ef454b939d0eb7)
(b 161
(k 0x4144dd0f45d2fbca926a973154fd33)
(b 105
(b 79
(k 0x44425b3d82a062e622a6a1e48e3af9123ac9731546414d0e276f95c9265196e16d4e4ed035644343d115898f29)
(k 0x9f7c9126a9449d1cc5d3b4b718c9307ca061e53a665191a6a8b107d2312c9d0f9c5aaa40a270f28e5287))
(k 0x9b94a04a71ec8724c8d10e2994e309da3589b4e92326cfb0c7a1c54ea6a8812948726c889f66a8b98aa3275a59e42268d5b94e589aa2c5f65c851d0ca718c5b94e5ca1c8b3562a89))))
(b 114
(b 180
(k 0x3e4671ec29d0eb345442e4654a4e6b8b98a9274923c2251a4381b66e8f2c4895489ebe5de2e62acd)
(k 0x246f7414db454b30751f48f548c63894a40a163cae4a295a59a168a92e1fc64ed3bc495f285a9276a829e91f42e5a51c7921e7ca1723948a948d0f3be1ae7))
(b 104
(b 180
(k 0x1d427ca2448f9415de7da2ac32048d4ed0b2a50f04f9ad527793646a2a0b72910d0e3a50f3dac40854393c5f409122d9521f83cb0ca488e8b2a4853dc27e1e77a2a5b26ceab3)
(k 0x9d967193551505b3b56696a2a7ba3c11eb22d9ee2fce9919f69685b2c4c32cc15303a2a5a74c7c878ca7c6396292a1e7ba2aad))
(k 0x1d3115047722cbf1169f16c9708f25c8a2b288ba50e45a2ab91b677a1e56a4c3e566389f64da3263859c149f36d1211f0522c22e7a10e434cdf211f0f2aa92a1cfb25c8b82ae4ed464ad31d529d))))
(b 111
(b 99
(k 0x1c4d24091a10581a1e6b9a4812556623441e0669205b72b0d51a8e22b70352d335991302cc8b05b5902a5c0db6893e443d668aa4e8ca0e519e622a83ca459a1e40c45f2e1)
(b 124
(b 167
(k 0xa3039858f68aa84a5144e114b309c23a9de7102ccdcfb256768ea26999c277a2a0f65525e1e691114291a5984a4ea9bae50f4392e52c32cdd2d4cd0f45946a9)
(b 147
(k 0x4be5a894dd4b0692a4ea095348eb1944c0c414557da3a14e7522622ef)
(b 112
(k 0x22c852e44454e42a847b2347708b81a9628287779c42b26987a9695088c0e5277a1e4294a444a54b61624e412366689)
(k 0x3cd1947ca9233153ed29097c54fb45d0742d2d27f1179856a251128507879c2115ac906fb43d1d435ded5))))
(b 114
(k 0x51a2af312a37887955ceb336cb90950895392a87599424690711)
(b 104
(b 164
(k 0x8d1c5073ed153b475081708ea4550e8ca8c3e4ef42caa56a668784560b5951516d5)
(k 0x43c47dc28a9466dd056122ca0a1e22e329f21687ab43d8867483ac0ce93e4ef6da16514d70818fc3cf94b4e926c7b59a2b11))
(k 0xb90749ce2270936458deb342c97276a595293a5e8183ab848b185461f293a1f3b45438cacc720aef111418f643a16999168928daaf3)))))
(b 123
(b 112
(b 89
(k 0xc52224d93a4fa270517ce709d256526f169198de8b3b417cd22ba861c85a5287e3788519c6d28c8b3a9daa7)
(k 0x9581a762228d77a964d93a409c43293a87882a9533215133e5ba222dd43c43a5687a9d2a29dde69038b94f926d3a09b52c148b3e5ba778779caa52345953894c15333e4dd0f94098a53d2d2a79))
(k 0xdb214a50d21428d20495294a37c912113033e4ef6dadcd5))
(b 112
k0
(b 125
(b 114
(k 0x254235c2859ae34894a229d54be422b0b3cca94a93a1cef93cc515e64bc551f46a8cef21aad9da314ed54a9674a568584e92aad5047f8c9dedb)
(b 91
k0
(b 108
(k 0x88a748f42c7993a8a94a3e9ae77a8ca90ea2392a5c9367684592a752748125c7b28632db)
(k 0x6b6ec45033edb647aa405d9ba52d56e92ea53cc035c3cba8754888cfcf33e4448ba38c54206871d62279aa5aa20af912b40e228aa6e74a3a752246f6d9f69d))))
(k 0x5290f23d52338f691be4891111fc891bcad1d47d3e5aab9254a30f32848d087889daa97c83891315234e70e179a32a925546b7)))))))⟩,
⟨(b 95
(b 97
(b 112
(k 0x4392c13c5f6b912b72ecad0e2a30ee37846222fd224fb4150d4650321cca8b)
(b 77
(k 0xb728c7322c9594f40cff49c6b4c5fa9984790d29155ba5d1ec9d91293a0699916af84a606db4c44ac528cc55fa22a4322b11155ba4b0862626e90d16948f66f)
(b 143
(k 0x23ca5a0699a1715083888d6379168d252a5a168193152d0395b6cf7)
(k 0x3fcdb3dca913e4791641822d5265224963d8ad22c55378358f6dd40cff3944491a54ccd0b22d84235123b8ca2e4896d952871111bc8629f111bdb67b9f61726f224f72a95b4b))))
(b 73
(b 112
(k 0x4308631a1c612244b1bc1338ab5caa7b29ca32b4729f281a66328a7878f698a2c93a6687a069d)
(k 0xa31fe99a1ea693343d0b7da0651d527cb04939ca7ca1ed5093d84657e849cfd38976568598612f611eca3097609469d25c5435d034e8a3c0cf94bdfa85912db))
(b 61
(b 105
(k 0x5d1c41bd1122df28f08ba391ac1214a3)
(k 0x20edb4a4a3356567cb74838b2638e30b2742ec1764b2a9ecc128e2a6d837cfd1749d1922a37881b6c592ea628c94660d1c4fe2a939fea5a072b3891afd01c466c1438c645837b04f64294689))
(b 67
(b 169
(b 105
(k 0x81cac3e5fe6e8ca63929444ff81d1d0f)
(k 0x552ecdb184fb2cc5915b318aa0f6491dd66a12348aa9eb1a7697a4e4c53b49e3a8b91549cff40c4bf2e85cfd17958d740c222db7ca3a8c9e67da629392940d274fc4f1ee2a1f3157f8668e71))
(k 0x7109238a6f0b0871cc971aca31948b6eaa49d02eb2943b7576878479c49d40cff43cb263852859532b))
(k 0x444bb6e8c32b1ba87aa50b0e259952378b2fd08a0582a3d9fa15566568de89)))))
(b 102
(b 90
(b 184
(k 0x12d4542071f389822fa2a6da174501f728768798223eff515152fcc412db64f91a2fa1e83)
(k 0x92bed0d26286966819e7673fd1522e7fa9e85a1a8aa5e81899224712760e1ba7122567330b3819f283a1e798a2d3ce720c5f7d8f3514fb8a9fe21e7797c3258e71306625d))
(b 99
(k 0x2640963117e5e72a327136c06271234ba2890e4494ac70e6478ea2391a6d96659129839298aa1a7ca1e7d8391a48d264892cc7e0f959c342534177c1ca59de95c565e49d0f394448d24ccce326d)
(b 153
(k 0x12b4750b3bc45de66e9f29c9fef72cd073b40c70b7298e8f898ca4bb42d07879ff19)
(b 105
k0
(b 117
(b 89
(k 0x16636d343898c990c683a4e7b914c70c6228d2259063d8b24c90f19)
(k 0x1d5de50a3c990752c8da5098e83083188d22f9ca6ea343f4c6779f42ea562e6afbbcf94cc7281a32248d22c81cbbd273a90740d196e863c9d194fd033e5fa71))
(k 0x8d26417c854f87f98d1a4c9fa3d9c4a131c2e8d28c98e8a94230a0c2ccdb8c98e89))))))
(b 116
(b 112
(k 0x39a243e471548e6448a62d93a87050c4515214c6444e22c9128693a3aa3c990ca4bce27d8f9174591a4819c4fb5491216427a06712252d1396ea062da96c44d97c995328b)
(b 97
(b 90
(k 0x92b6d0710725a1a12df6829fe8f1bc194ba378839946f1c9521ae77a065d1bc774cce315)
(k 0x43c5410f6935df2449de0da8f1dc876e87c8c497389ac4a60a259aa86877ca52d3e60e1ae59434558a9f683))
(b 142
(k 0x632846e83e4e26e8a66b88a2aa9085388ea328d22c9420c6a53ea7c9d1c2294174d6a91646322475286224ea3c0baf31c4aa70a5c3bc5d27d760ba9f389123485d9e6ef444c72254a83)
(b 92
(b 103
(k 0x18e490318726d779fabb36c18e5e2aa221fa632193a839c488aa489)
(k 0x38cac1c4dd4fc1d150637c9bc36e5683a2a193073edf2750c6859de6d894a744322c41cf94fc44e138825afd88be4ef3fd3343d1f455525d))
(k 0x4548645aa4973ec14a712a952039aa50f298888abcd111a4fb27d163e47131c894eb6c4583a8b2831a53a4281c4852e8ee438d7294f8275de24883bbcfd388d2832846b2147d52912bb)))))
(b 123
(b 90
(k 0xc7151c531234ef22414a8953b6c1de69514d94cd4eb305f449f220e8940ce53e4e299)
(k 0x7ca64a11c4a70e2539424f88aa851e08377964714c847912a52349f11299a395418c9f6a865224dd6da3e0ee7129d6614aef41cb3071529dc4391e4c8a52654b38da5f311))
(b 88
(b 180
(b 182
(k 0x43c2a68e3e9424794e4198e434ac215495994a8e9dc2867ebaa8a239823d9aa73a3ab081dd85065d)
(b 112
(k 0x23ac143414dee8e94e5b51d60da41ef69374ee729124e51d77dd493a72509ba2932f325de4488587a3b5d27287a161334743ca1609ab45)
(k 0x16967d1d3fd454c48ea8a8f9034e4836d9ee1eeef2a46341df28f087a7dba41a16539524c9316d8db3bd073ddf3290f9549ba388ca6d94244a1ed5132458ee238e222d0f839b6508c6c1)))
(b 192
(b 117
(k 0x11a5b071779ae508ee7f9ca87a7d152cc209ba449fa3894a08f418d71d1c4fd43cb31edde6d1de6e93950d4244a1e6306b5294e6d91ac7)
(b 153
(k 0x31c959ee8fa16ef43c7ba3aa94c42267e87c1d19071224e631942b3)
(b 99
(k 0x7334b0459a643e532539122f9066d2843f5f26ab1c9f)
(k 0xc6b3304993542a51e6a8f64c96660c741b58283c3c0adde3896623c3f51581a3a71284a7548779c4c92cc890a76a8e2a92842a5f2992a98347))))
(b 184
(k 0x8d41c20f473db6c1332f4592e53c54a90e5538ee879525084cccdbab32b2b5a5e8aa1683a8e6d8c6c1)
(b 156
(k 0x3e443d4e38acd393ccf74341c48a839129593263a721f32587c551d)
(k 0x256aca4e87a3b155256d3dd55176598284c68f2f8d644859ccd1d36c7b3fc5dc548b3892e133334747b25dba13277a2c9d2250f474a118d8331)))))
(b 179
(b 67
(k 0x5da0cad182972cc8f31c2351e5d966329829d1fa9586a9f3437d9820da8f22c831edde0da8f16566a1166194dd16cf94791a4b87d234a123e50a2d82a9)
(k 0x41d12d52841b52ec127c1de839d54e45aec115aa8d10a46942b3083a7d764490a18297348215164bb048f54854b048f31c891ecbb469ac9d))
(b 186
(b 74
(b 92
(k 0x28298954e12ec9f9ee1faf931c8d374d72268e3ddc207152c348d5dca44e5515a5de969fe819853dd075841c5aa7bda5f311)
(k 0x1528536cd531c7b2b49905d9aaef418fa5485dca47b7c83bd4a41aed111ecad38a7c89))
(b 86
(k 0x20f29354ad10d444ed4fbbcc1454d731c15986bbc8646a2a768a0a0ef92351536e228f)
(k 0x274f613a731eca13baccc72a47d0949cc5b388ca3e9aa50a7c378f607ca7cf663c44e14a4a92d8b3454553dce1375393b4133697c9de1f2f76ec44e68f)))
(b 77
(k 0x10b98bccfb3dc222c1779116b98e5d354ff08d375071c8ba4c8c2a5ccc35db645932116e5609ff19)
(k 0x88a3e939aa999941d4fc351040ca75549de46a166ab94bb0ea469924cb745291a858d24195a4b8f6c722246a328590ad7))))))))),
(b 149
(b 131
(b 135
k0
(b 102
k0
(b 116
(k 0x20325234d69122411e9125d2937d4a610fe92886468ca37cdb4dce13dcc2a91d2809e6469527b9c6851231c54d4047f395aa98a3e74882a2d016d9c69d)
(k 0x10a8aab4db48cf74049d27ca1083c55de7b9e6a937c8aa02749ee949be4f5234a51f455e6a5))))
(b 135
(b 113
(k 0x115799de979ca73a127b93a832cc1947f79966739ee77a5ea1)
(k 0xa108d42dde7ba3e5292e1de6dc2c8111af937d1f404f70f93dd1a37a3d42b727406faf9f48d779ee8f884a352f47c7d404e70b71fe4af75093a529cab3))
(b 113
(k 0x123469723fa2e9d08ab4d4a71a0e46c04e14bc275f28587cae50a3e841e164eb4c485a64ea46f946b94ef)
(b 116
(k 0x10a6ba34ad13521616a52a446835aa42aace528e323272e37c9ae98a3e6fa74253094446b315f274b6cef)
(k 0x2468d38c12345cf28d7cb95151f44551a719eed73bc154857788091b217cb6c529f26ba2a1a64b8ee37be53a778fa214f93bd093a5b6ad)))))
(b 131
(b 154
(b 117
(k 0x16a4f97ef3414f740c2e612db23cd105ccf5e647b94930b15c9124f91e35926ef136425725a97e499e6f9)
(k 0x424fb2125fa2e3e5864590a6886158bbd01394021a2d3ab979a06e14a41e73749dc2839a294842a4d0127c8b2c42429f288a63b8c25ca75f2b5))
(b 164
(b 161
(k 0xa372ac4ad4252330c7f24ca722a498e285a8e8b8d65388b24ca784a463fad4318fe9194e8f9266f976bf)
(b 141
(b 182
(k 0x9d8c25a90e45ae4a30ca55a9cb10ca5894a979ae89)
(k 0x1128d08952844a35075a8a5225725d9627dc2ca935cab01dc3e9d22e0e5d95a318fe549620669d48d7255b543f93aad9114a42e59994a5aa6a8e9d839374f5277d855a4c7f55cb91ae46f9))
(k 0x919c47f2ec1be71234404e24ec1cbb0df4993a4697244c8d6ae52a45493a388fe224df2e4bb47c5ca3e548fe9d9883456adf91893914b1204611fcd129e2ae140cd7)))
(b 174
(k 0x176162d324dd29ca368aa06db13a76b84d73dc2e4896d97e56926538fe4db9417645454db44a72395073894e2c5ae2e4bb42cad29c22cad98c5612ef)
(k 0xb53a4ed3dcfb0e54faecbf2a4e14543bc5917c6f19ce54650140c9d5f8e51217c84577a03234b56a70a9cb9))))
(b 135
(b 161
(b 189
(k 0x30cb53e4db084c55426f9f2102b72ecf929d064b9f42ecf91ad1e399ca8d07ca5d8a11f092056e4894a6196aab)
(b 199
(k 0x18aab20c7346c0f25f559768f1be99b948a94e0f2ab3956f091c6b5)
(b 69
(k 0x36c8ba6661d2d154bce510ba2a7a4bcab999ca8a8b8c2d1584c14b50ca5a9625d8b137cb54cdca61bcc8496683abe13d90c5ca6c25257ca2aab884cce5e0abb3c2dcae3)
(k 0x38e2ab52045db95174248bbe4db212539e66285bc2cbb72840adc97284c5195574b))))
(k 0x9d58bcc4254b3cc3291e3eb8d237c8f70f771a0ce7235cabb2ac216b139cf7729423dca7246bda666f8ca58956162714ea12f30d64993e5094e5b8fe4784fccd213948f2750659b8df2b5))
(b 143
(b 111
(b 99
(k 0x14b62be4fb55d7f4bce5038cc602599eee1)
(k 0x61395093841ee7cb4ee61f2d39ba965cadc468889846513479b95de4c4db2ccf73ed4b395a6c51098298a9b9e6469868b885bccfb699c20ef70bcce3415ca89))
(b 123
(k 0x12d1c489629e63c94682b4ca138c830de509ea3c9060de8d4e9ca22af53cc83394f71376d9ea79c24235e69091ea5be5a6b7)
(b 161
k0
(b 153
k0
(b 125
(b 114
(k 0xa5bd509194e50e56da2a3fa148f4dc4248f6d8f2809ca8592242a3426ef98a9be989c6106c523c315ea973ec71a0a359f6b922a76a96a09c67d9bdb69d)
(k 0x3b53a4bb150909d8abcca1414f738c10ac526898bd4f90f98a9f6f311b7db8d3ab9))
(k 0x9d2e498a2a338f23d91e3dc9719d3123d1a59adcfb))))))
(b 147
(b 125
(b 167
(k 0x172909da424b991876c84b91495c846db51f093ee6eb70734dd233951a25d23121a9abb37394734e9f6c504ea3cfb5c942539525595ae3)
(b 87
(k 0x1d256a74a128ca72a4232e549481269120cf37226123a4fb4eadce3)
(b 71
(k 0x2256f58d2140cef07dc14e3849ca77c9c62a0a8c8e53a53b17080c650d415ca20dde5ca2a7d88bb14ad394d37480de33469f62fadcad28e1337)
(b 63
(k 0x2dd1e71c24ef3147334ce5156235095246f5b874adcab4ec5c5594e0838cb9477c24fb34d6e7181bdd2b7424bb1097a9f6b946d3b37)
(k 0x19d2e46adc3a56e9d40c25dd2ab08d479ca6994e172f54ec9cc3)))))
(b 117
(b 167
(k 0x1bcdf08f84a4ab93bc4853e5084ea3d095cb8c1dcb23e858d2d371f572729dec5)
(b 161
(k 0xb1849ca890409f66e72adc528ca58abaa79cac5)
(k 0x2ddda7d9ea62a24314a174c6ce337c425d250820f4f4eba50932c0c18a5cc054a848de3c8aa6984b643014150940cca4689a44859d12e920d034252d38d62e5)))
(k 0x72a260ae918a9ba96f908296ee9939058194a0aa52ba52745cb140dca25c10eb92b61276add03554937caac5ba06052bd51255a0ee540c1c56ef969873314e51cb233e4bf77b0ce3)))
(b 141
(b 167
(b 164
(b 107
(k 0x84a355b2125bc549317f388f2468469556e54973233ec7daa63b9529d)
(k 0x5a94a8b90ae53ecb14554b1f457e9aa3a76999159bab631c712d6462af2326e96c32a494a9a2d5f65cab663a4654e2a22a550ee5c98efb1feca1f523a58ad2ed529d))
(b 124
(k 0xe591a948d23eb11f45a84bc85494e62a41d15968ccb1e462d696ada7455e4659a668a9f6c3)
(k 0x24235b0c388ce3091aab2a49711a47ab64860e888fe5262a59839d1aab4a4b1294c32d47f2e44e987071495c96ab8c566e0e25d96b2108f6193ac72e425e527b8f7889da0f7499091e2caae46b7)))
(b 155
(b 189
(k 0x1072122ec8d2748baad3d79a02d50aa5d8fa4ea4e8b88bbccc355ca50b47c0e2ab424e99485aa62f385a3ea5)
(b 175
(k 0xf7415190c39493a9ea62908b585a568ba66f3)
(k 0x1556f374b4539124ebcc2ac8929de69b1fc16ea75583bad58a58874c15193d5123f88cbdd03424ab253054eacc7aa324ccf52d41576b1fd66e98282d51a38c2cab275330ad5893a5ab55e731)))
(k 0x5aa069d135092dd1508abcd8e0aa8abcd0327556629aa5dc051f0c72acb58aa6611584c9e0e8f9172327989b072c51f2ad1531e06c3)))
(b 153
k0
(b 125
(b 99
(k 0x3e48356ce71177c97604d7ccd4594acf31e6468d048646f95ca5246a02e3)
(k 0x895da34a53e55b14a8295a55cc4c310b568729b8f22dd7661bbc202858589ba148d2257661956e30b72a88a3e845c557c922b7047adcaabb2ad1a0aa972ed4b23))
(k 0xf277aec16b237c936719ea9e9de999aa832ac2ddf2449deb1)))))))))⟩⟩,
⟨⟨(b 155
(b 119
(b 165
(b 81
(k 0x38eb30d514df3a53539d313dd1d3ecff081d656654a2e52d54295b6599fe8bcdc819fe8bc8c8194e4893a5b94a8bd0429db6599fe4d8f6639bf19)
(k 0x42c2dcce918aa549449d0dd859222327140ca731c8593addc5885b76c66521628290b6e1a8ba067fa46ef))
(b 173
(b 81
(k 0x2725ca827dddd3509ea52a942c2c0832b3bdf6db0f75ca7259a32659d28ec5c27afb14cff29d295499259d1c45e7294ab2738aaa09b6ba9f6374ab29ca9474b7a898b23)
(k 0x4bd6677a4477b6d172c422d629199a469ce7db2448dd24a8911dc831fd2315572a9))
(b 149
(k 0x88b452309d9785ca75094ae46275231555ca568e9e62ef92a4db3a50b)
(b 125
(k 0x3fcc908bc2cf22eaa4f9274ef25e4ea9422e8ebe4d622e95a46f93dcf2659d277a9c1fd4a266f94e90ab9)
(k 0x256797c9ef1750cfb1443fe2e8e87bbe5727d92a0f2f9254f795c8c2668eaccab3c88b5ca169107fae5b62887da82db1966da13234ed2b4890a54a66ef)))))
(b 129
(b 112
(b 165
(k 0x1fef949cdd081d54823ea14a7)
(k 0x39a450322e86a1224495a2333424d37c9ba1c71d3ee06266f91f32329d671f7037f9e448cf98885326df68194ea30aabe646999fe15c7f38cf73fd225554138e062150940dbab9))
(b 116
(b 166
(k 0x206a35f49d206e34d547384f5375111397ca220d6a3949f723)
(k 0x151b2cae1290a7ae3445293d42c323554de1f35525656ff13337a82bea6ea5840c72f94ed0b52e7a7aa460f2f945c6d2354b50523246952c656fb))
(b 111
(k 0x256f94d895a8df6709c53138c7b9f703)
(k 0x2067924c3edf27a93681abca301fcc6f755839d117baacdf439f6082859589b3ed46144797a81f27f9c6766ea067a8f499a466f9fe819c64d9e44cd567fa352ab7))))
(b 125
(k 0x3caad5a518ff23214a91224295268956e30852b5461d317558eac50adbd5f2699de06f57be4a32acef2a4c52e47ca96469d014ae356c2dea2452b56cd33d5177c9d2dd)
(k 0x1eeb7314cd0b73352f53546a39f2dd38ce93fcfb40d0b36cef042479779f337274872e47b996529fe7c973235b9f6147194b4e93e5626eb4cf5))))
(b 141
(b 167
(b 107
(b 129
(k 0xfe5ba3a795ad2f0c645a2a7da46b931cada2a3ba66a6a7624cc726c6d7d83f9b4711e4f727cb914646c3)
(k 0x4db2cf71ec93234b30fb619729194e8ac143690e0feb31b4ef6191a2a323455054b5211ed9648d72b7))
(b 123
(k 0x7d8b238a9a59d2d5b3bc2ccb277a741b4e26f93a6287badcb31dc9b37cb27f9732331c9ea465b94a4d9260ee451b49b59962c9)
(k 0x25e7aaccbb3bc7d194ff077974af2b522c752c3d5425d8ca629721ba919b5de3f9f6389231fd3b3749ba46243015fc5d45cf556dbaef26cc963a948d09d8298a7d86d64936b1)))
(b 123
(k 0x14b3d4ab96693962629425d97263848e0b5b3ec5adf68ab2557030713a94a53829eae752954324d2f274c5284c79190aef)
(k 0xcadd01fe1286b75234bc9777a2a8cb1cfb26cb72cc48cef2e54b4b56e829d28caac0daa51f4a113503165dedb324b1)))
(b 149
(b 119
(b 99
(b 165
(k 0x1eeb31fc6b2dc8322cb90b9ae96e910d6398be738fe65906a72827b)
(k 0x86ae521174e92a4791de39a430132ce741454d2150e6603ca3d1795a9d8e80a5e6f9de3b897a3c9120d72f911d32df25c8ee54966f7))
(b 92
(b 105
(k 0x53c5d10d4850985a2aef22a116a532c7924e42f54144e50985a42689eaf7)
(k 0x22c7940ce93dd0108dc2d666d8659798e53a445c8f25094a0e6b31e52f1ac8a2952a5398ebb0a795a02859d27bb445062a98a72a8a4250aba8b94e0caa51e53326c2994a459369129e4af5))
(b 78
(k 0x1d27ac2d09414f72ec8e9f2959de73837c04e74a941748506e66f4ad197aa9c778f71fd194159624ae774a822028ab9d31415eab3)
(b 176
(k 0x1fd4e908f263be4a8a223fbdc53ba45d9224595216e5397c1f13c8b19d962cca7194f2ef0675b8ca3f859a44f9195162b906b9)
(b 183
(k 0x3c9dd669093654d54444f2738aa279a2a72e43be9690a5e828b263a02153151474295245c2d2b7a9a265)
(k 0x151739ee81c2d154450d36cd11d27ba4273c050509b2de2a5991682926819ee39cb1a62a2c85034e616f5))))))
(b 135
(k 0xe73a5095d95e59a2e5bc041673947a8aae832adcad3861290bdc9d12b9192b5b8fe629928a884ded151099593e9eac6499ee80b8d764d851b3ac932c65142478ba4ed44ad08d97a5566f9)
(b 131
(k 0x414e339c24325718c646a463ba9af7109709223e8a3384cb244ca95bbc85a02718274d70d10a94c25de25f09445054a5551fdeeb9)
(b 147
(k 0x1092e486a0a929254352b40d01456428cbd4a0a22928a0a3d274ae1a1232f59c55e96a54ae12ef)
(b 105
k0
(b 167
(b 117
(k 0x4064a14b8cb348cc91554f454a68b91bc9332d01718f651a2a7a888ccc45ae5662835f48d0117295cbc5ce42a0bd5de9d)
(k 0x5cd5d669d10991a2e6494129a50529555de328504d69171ae47b4547f06b71946242934acf777ab53ac72dc95))
(k 0x13aef4549b38d2545caf07206b47c949d77a468a86559a32bb)))))))
(b 153
(b 131
(k 0x26c1bc9f485f2e34c442592828fe1093dccb7cb8ce93bd3ab92a4ad4649329c649333bcf71965cbe4908ba8c9ee49c25c6bb)
(k 0xad8c453cda999c4412068aa540f2b32c51eab3d45ca2a558b94cce291a742aced849d21669d2dc275338e9425b92a55922c9314558ca84c8df2d13bd01))
(b 147
(b 161
(b 119
(k 0x2744355192a2a7f85baee133729ca140d1711e84a625c9fe62a223994e8bc8c4ea1201f37c24771cca713d7691850cf2a92e52f81853a75151945d1cdeb41)
(k 0x48c268ca2e5250de5ca43095b83ecdca5494a0a1a929958abb45ccd))
(k 0x1722ae6685cc257a61bee068a9da4ea4685b8c46c24690a551f031f4ff2757658d1b03cc86074128a6ca2a6f92a51637255ebd517))
(b 165
k0
(b 161
(k 0x194c307ca12915c95e274854f45d1947532cf724d76e345c172594e853c94b91dc8f13c6322d1b32c3148a66424b922c8f24d768ba061cce320c8b1fd4124c97109859f6949ce90a825cc0d52bd)
(b 129
(k 0x2a69527422e951e99ab193b230aa588f23797a209221469d59838e3a48946bb9c4c73ecbb330855092a368ba4793a0a09ccf227a424aa9cb15e9672b)
(k 0x282bd1cce3095b8d3a13a3985d3c8fe4b9432b2ad7a17a5f4f44e8ca39986932124ecac574d6f791b1d4b))))))))),
(b 123
(b 111
(b 147
(k 0x43c8e93e2da3c8921cb744c4914cb322ca306bbe50f4f84d60ef94a97a819ba44b4c6e899a2ca327cfa4488f5a97aa9)
(k 0x23d52e53acd71ed1f22cd314772a2a8f91669a8c999a66b83da550f44d1735d3738dba75992489168facc38cd54f9162988eaa4ed41c2a5ee8e8f689c451e4cd467383d83c552a43ea8c8f22d66f9))
(b 101
(k 0x1aeb917251a264f8f67197af9)
(b 141
(k 0x107254b92f4671ecb70637ca3e5b9b625423be4395da8c4a9ae96a2a6ea1e06f5e9dc3dcc6498f6957c916b3)
(b 147
k0
(b 116
(k 0x474ca898055f3116aa2a8faa43e4eb345524a9ba48889be51671acc7c8dd09f15cca22be51b3a5527a9ae4e91248a8c116655494628d2a2777738cbd46df2266f98983499513224bd2547ca7da2bb)
(k 0x2ccbb20ca314628a319bca32a49d1e489599065e96ae7))))))
(b 111
(b 147
(b 186
(b 102
(k 0x7caecd73cd673b519)
(k 0xca7b3ca7c734c40b6b5778ca6ba3cf9304b32741aa8353a62478b68725c0bb4f83ce69890f3e4833d92e59838e52889824347a54a92526a8e2608f63bced0dc5b4c40f6437cc451e6b))
(b 179
(b 196
(k 0x6f254594ccf34dd0715a4f9ae9ba0e6b11e2998283a1c41d76a3)
(k 0x4f51f4dd414550d26e9e90e8fca488c94237193b6662cb644f5f676a3254c4d070835fde622a3e8c96721ca347eda21b294d5154466e89a4ad3))
(b 193
(b 196
(k 0x21d6d28cd71ac418d651a7c4fcf24a9467b2368a9e6439aee3)
(k 0x952f503236759ca4a9f26b90ed928c4de2a928d65190ea8a9279a3e151acc35054554547e521e492a92d928c47d16439476d88bbce3))
(k 0xa934cfb4c434dae999524484ce1b2910d41a629ec4494a6315495de2f6f94fd03374d723d2a0ef99a36bb40cdd3e4d751d1cb5))))
(b 179
(b 117
(b 175
(k 0x24a719f503224c9394e11de8d97a3285210a063bd3ed3)
(k 0xefb3b24694dcb30c46553c32a263e82557aa79f455274f60d6a73487992a3d2f66e4fb4ce3065255032a8d2488e312a99cdc8728c693eb448e966e1))
(b 112
(k 0xf67d19415d522c922d1274e30a12e53144c06d7254bd1f2095888b2f942c6d28e6e8993a1ae508f63ed308593c7b9a8fa99ab62d90e222f744d4f4c5aedd)
(b 102
(k 0x274c7454d13e4dd34ca3a3e799aa7cbbc99aa4e123e689922a8ca229bb07)
(b 122
(k 0x1de98b94e10fa8a9f6779524492ad1262d71f28390e779f60e87c9452a5488fbbc7d3ecd6d3069699cabd)
(k 0x27a5518c6b04f8eb8ce912abd0b4a5c9e4ac1c38dc27d8dd35d3738662699da21c633bced2a434e0e54adb112f5f28f11f7787dc4dae7c9ca70a0e20ef33bcf9698bfb4d7ad5)))))
(b 155
(b 102
(k 0x7de65073bd131927d9de5da0e54d9c2a2f739ca994a822a5071de83adb4788a56799253ddf733167193a40cac9089d21c271639ae434c73853f35d1b42c386229dc7d0799a2731)
(b 158
(k 0x98b044eaccf947c8f1668da167da3e7b27d13)
(k 0x2a91ec93ecdd38cbd2cc18331389c6299522a5666e98e7c9ce872627c8951a46b49487609c614edd59cacd50f9549f671829a748f5d88f2748b599aab9)))
(b 187
(b 143
(k 0x88a3d0b0ef4392a5cb54c1071a9d0eb305264a661698e699c24c4fb3bcdaa3)
(k 0x15ae923cf90e17ca3695a0e4ab24bd146328fa5e82cd3a88bbd728e88f21c07aa9276225dae4a37cb4c1958e4a97a1c307164e3255152a4c72f5f2d1))
(b 99
(k 0x3bd66d1147719663892a3d8876089995c5311c4b45546d72ec5063699a7e21ca334c959b8e25ea5e1ece32f52b166b928ce9a7be41473f778779c47d21cbd23681a54389464abe5a707)
(b 83
(b 211
(k 0x12abd3acc9384bb22a2670b6eb44375665ea2a71b5c17a43b4d1338d3328e8e17a839c69525cad27ca92cca38e851a7cb32f4e35c9d2f9)
(b 203
(k 0x9f34cbd3ac4949f2e4a369c1ce3)
(b 195
(k 0x3bcb983a36d34ccc728ce91292cdde6e892c1ce37cb44eb)
(k 0x1af371de59a6a8d9a3473a4712ec8d977071de71a369994746cef50ca33a47782a8995333bf84a5de71b24dd9b894dfcd1494e13760ef9))))
(k 0x20ebd1a2a32ccbb20e6ea8e9581c7298ea3cb34ac7b3a441da2a3a7be4d70bb839f21aed52ed0e598f21f2c97489f2ccbb5c91542ceb3e5072ed473f)))))))
(b 119
(b 116
(k 0x39576368e23e9aaa92cc23e8b09fb54e6f9699ae68a7497)
(b 141
(b 179
(k 0x29db6793e4bb0f35697659a3e859427c9ec1e6db2ed5a549f24a83d8b4411e49d0c18ebdc6b53cdc23ac156976222c15394229c931ec533e48b599ab25)
(k 0x14f7f77c7c2a5de28b6f1954edb0db5d9526b05dc7cdb5395a0d9c7a8eef35c07b9bbbd4edb45cf31d060a7ead7c83dbe4d52ed3a8b844bcdb69507694f2d1ec9d2a4b36da2a8ba3ef5))
(b 101
(k 0x3c9b4a93ac9d)
(b 161
(k 0x36d0660966912d4304db48836d228343d251bd4e5a84536465549ac2eda2e92740e55da9da28f845cac971b29d11411d293ed159ea0a869494dd235b50d8ea9db679)
(k 0x4bb740e32a61e4992abb274b3689ba7ab9ceb35cdb1d27a88b24497374f51da4a9ba434ed7aab47a87ac94f2a4a3aa96d93a639aed9)))))
(b 135
(b 117
(b 161
(k 0x43c914ac23a876d9ca74827a9c9f1e61e53ce543d0711546652e413e1e5190e549727d)
(k 0x43c793945192a1946d166839f4a97c912639031f4e97281c67d2ccdea728ca90552cd4e569164a9f628d52989961ee707d7ca62899ca4a87c9953e0f9479164f99552b9))
(b 105
(k 0x10f35b9cb30f939d8299a8c146e7609f49d36c146a3c3cb33293a226792747d6dbbc6e82ba8c5343df2388714e88a11e51a0af93945f42d0f3a4fab9)
(k 0xc72b9ee73922a32cc31cf91fd1f385070ef39acd723c8f69d304db)))
(b 143
(k 0x714e922a303e5724394c8b29c6f4eaccd509d1154e8c6b920cfb3dd464794ec736cc1)
(b 147
(k 0x1ac9d28c6507ca1ca33ebbd2b3d47921e8188ebb5b267a8a44a6698a542a52b1e4f56cad497)
(k 0xb91723e4bb39cd972b24ad2ccd30e243946878aa155074a821d665187128c8334ca15cbe495649d61c483284e50a33f8f65d8b92ec7b779c6f963a74dd)))))))⟩,
⟨(b 156
(b 114
(b 97
(k 0x2032d41c83a6e719fb03092c1d177ea42ef25a92a428b9c65a8ef38dfaf9)
(k 0x41caa489023c9ec438eeb31fc7123c8d2ec9316a409a63752b3bd1a0aab520562a301ed46b55890e47aac3e502629c6778f945d036e8b51a48116a768de8d2c61e162ef38dfaa1))
(b 112
(b 149
(k 0x1ee4dc4cfd254878576666588a2e4da5a10ea926e4af9)
(k 0x43d22548a6a29fcb12ac9b37c993bc7ea1e4aa5a1254c92a617c96a81b8c518e24c839a6491559a63b96a1f27b2c46f46c588df0f1dd2ac5))
(b 94
(k 0x1faf92a4572041c6a93289b284ef879d64c9a6ab22e71a426ea5a142fd38cdd485f2444f9484ed879d6b5)
(k 0x4c956639023aa069097654b8c574b47f3748f03fbad6a509524695658854a048326421d56508e280ac58aa3))))
(b 166
(b 188
(b 149
(k 0x494a329ca1077a851e72adc23d3ea9142538f6468bb23cd54f946b5)
(b 154
(k 0xa893699244952eca12a4ab2d4c51562692a8b9060ea7b5aa1e9f04cb1dca106e513e7b43d6aa7)
(b 179
(k 0xa31423f847a851ab727c9b2a413e85779523797e4d876a6a8f28d1aa7)
(b 189
(k 0x27cbb2aca928c524ef4c9464a83da848d1463d91e997cadc3a81ed6e9923c951c491729424687697e7b23c228e246936992a5f2a7)
(k 0x1063fadca93e48d26c1d5de7ca6e4d83ac949f2349b4dc5b4054e7aa3f05)))))
(b 180
(b 149
(k 0x1367eaccc72548328ca12dca703e51a8129d673308d538779ec9f2cc4cc8a8d7ca02b5)
(b 179
(k 0x2c4a92cc7f11e51966a8adc9b0b49ed5123c9b7792210ea3548fe918b54683496ad32a566a7)
(k 0x1175451b22f234cd1f14e8b9525096aaea6668bf499859985252dd3782aba272792dca13149b20c1e54f5d2048d9184cccaa90454d525a8abaef31d2326dfaf9)))
(b 196
(k 0x16b052c49b1fc1624cc5dfa27e875460aef31c26d1f82a3663b74eb0fa5b847adc9b2ee0a41ab228d8e16b014d51b545630f)
(b 192
(b 124
(k 0x4cc29e464c93e589c6132b389b948ba667ec0c99a4654956f9)
(k 0x3f54eb32dc09b59c15ba729f235a4607294c7b3cacd6148d4e8f38c11a4d953056e95145d137182db954546cf90ca830bf3ca6d4e9f))
(k 0x28b370eb9abe49b22e82bbd233ece53750f52448d8a779c66ea1f394949f)))))
(b 161
(b 196
(b 154
(k 0xb53f517484549564f9368a89f5a96213f592fea305)
(b 149
(k 0x829fa9f0d148952b345c27ec2b52fcb7)
(b 124
(k 0x589c4a12acb50e543d625a9a48f1417da0e90a2a7b11e839ca5ac4c265564196a1d2a11ac832d5629f)
(k 0x2a4b52842d61a8895674a465d4e92a47120eb582a4cb10379f5320f725509568991a21e7b265072356a234991ed135351eb7))))
(b 180
(b 86
(k 0x29c1d4b75893e27e3e43c3d0d0f95a90e4fb749914b5891e99a2e27c7543c715ab1421d4248936499763a9524c8a92d447a9d3efd)
(b 206
(k 0x46accfd0ab999a650891264875888e51b142d5325091eb726c0eaab3c9224c90a15cb321c8f27d1a50834e0a5aa2c9b1ac7b13e5990e3dbf562a7)
(k 0x2dcb328c8d22c5898aa70d3358be2b8e69f13e62a465a8e6879ba2a4a14cdfa2c47331426d62fd1494cc8a748e25766a83ad6da47)))
(b 188
(b 206
(k 0x83a2eb9b8c2d5c68bc3d8752d0148cdd083a9cc526ce3bc84ca9cc5a4aab05)
(b 216
(k 0x2acb543c21a9f4960a91a92a7023ceb5b82adc1fa2a468ea86b745a9324f946478f689b1413f235a8de2d60ee3)
(k 0x87a473d52441dca879f2e33750d01fa4d6a46876a351e5f8f611f0d4f823df2b72a4b1374e30537297e47a9cdf81)))
(b 168
(k 0xb545c932ac0df418da2e91a2a92c1422f5ba0a2a5664a27a6f565153453efd1fa23a4682a1a9c82cd16a7284ab27cb62849329cde2849944d4d4e49f28c912ed06c5)
(k 0x599d28aa82dd2dc992c4316b234d174e5712fc23e1e89a5668a2f41829fa9abb4e3)))))
(b 141
(b 179
(k 0x445312860b2b0b6c455150521829ea83a1a98c6c86841ac4b329ca188bf4316424993e3f966468b341e22314931fc9f23662b5)
(b 167
(b 169
(k 0xac9dd11)
(k 0x1294442234b28932287215e56d5551f9190e76a9c47a2255a467684ca0c6f2351f434ed90adc5097659962255153ed3348450c8cd226eb73ecb34c85392b372651504ca0c9facada2dc8d6ac5))
(k 0x98a47010995b89ba9c9f5a96223d3127d570505996a4fb14ab265f67aa26749265b892a46a7145838f28d89bd45452ae464dca53911e0de752654e4dc8427d6a589673182b94fd)))
(b 171
(b 113
(b 86
(k 0x126fb27ce34d52d5248a8fe3a9267598a719ca13e7531493879bb3104ccdc753f50f0c8e31108aade6e027a65beb791862c548d8784f96cc518dbb21)
(k 0xc57c9a4239ece327c5d05f9894e0f6fb62a1e759c61d70738d3eb11213f9327691e88847adc9f24e628d))
(b 101
(k 0x6ec94a72dc2432d48d6e4edba87a3c3e64649a62719babf162989d26e9befd)
(k 0x1134dd312fcfd38d6e990e34faec31ca32cc91194959da5624add5d97e0f99997eb738d328d2ac7e94e4f98a7187db14b73f532b1)))
(b 111
(b 196
(k 0x21ee31ad213b50d3a4fb4441116f98efd414be37adc3d96613f073edca50a4216a7b204a928cab2861ec5)
(k 0x18642e321a7d9da90a9d1105acdce59085ac1e2275a1eb7102389d23e92250a1e728f938d1552ce51170f3ad6ac5))
(k 0x933148da1e5aa15211ba82a4291c5c409bad10b7878fe88921445ba7d8acc85c60acb764299ad58af9))))))),
(b 113
(b 131
(b 165
(b 73
(k 0x4f9d4933b53323c27475a3a16999564cddadf0ad4984f954714cd16479862669f2e48f4eb5422d4a212ad39cf3498a73cd3e08e7527d2123a739e6849ed3af9)
(b 79
(b 167
(k 0x8b2b48f27ca307b4591e51879a2c394f9541ec8e5c91e1c67b23e421210e7175950d6d4753e9d)
(k 0x8ca9d474c420ed3210a7448a711c4c4aaa1a7d16ab125539168a83ccaa8b29d3ed5242559154848b3d8939283cd1910a2d3edf))
(k 0x13a3294f471847108b79a0b0b3b40ca93309524fa8e0f6ed27d3af9)))
(b 161
(b 93
(k 0x28cd53ad0325e559be8d38c405c66aa6a99a0a6fa1699)
(k 0x2241628990bcd2f3e4931843ab8c25e758abac4150b449265b9c61a5412130f41499097c262a85cdc34642e33091b4313175a6e5e9c60e361af4714cccc484ea4c9ab03))
(k 0x17a831a44c94a46a0aa9829d326d918b148b94798d29896276baca0811aa7949d4e7559da0752368a96bcc8f474b96aa667289f1c691c84a9195332e4ab235f303)))
(b 135
(b 111
(k 0x1c53edf779d50b294ab2860eb01225de9997a99)
(b 116
(k 0x9d7ca2a429d4a5023d3af921491295bab3384ab)
(k 0x40ceaef13a458f922d32dd03bceaa38a81d4e2498389d53eef39c9d6f89f0f67389aa2297b75de9d8e2819d5f20e33e8e248bbcf742c38dba38a464f9bf012753283)))
(b 116
k0
(b 149
(k 0x22c4ea6485146348f9529225493a1df2f071a1617014249d4ca0c808da5b873a0271a129916c7b37d22478c50f99aa1245a02a724d0a22cf929c1fd66993853a8d)
(k 0x1e6ef0b15189d40c51194ef4c92659823df2f7404ef0ef4c9aa6f8fe91242779bf0346b850939cf5)))))
(b 149
(b 119
(b 97
(b 99
(k 0x3dbe41ed0190a629707ba9de659829bdd1e458ee4ba347b8a71fc6f1dde64b9c6479d2cd0775999a4192e2dca32cd035eccae71163b9664b8fe419c60d68f22c970f925922671fd1ab9)
(b 91
(k 0x22eb728c339169a96b1250b80a15231111948b48e4a1de6748e125c9ca167093dd0b2e4a7396025ba443be4a8b94e5b8ef849f20c2b71fcb347b4411f21779727b92172a62e1)
(b 131
(k 0x2169722225ca329e02459729151d1724a47b44e311145ce939cf79288a718748cc69424e36897ea9)
(b 171
(k 0x84b8ca52dc92a8c212e34894e23d6e7297e6f1ec9997e849c652a3e8aa0c1fe4a5f91642ae44862a8491e6f82de2b21465093d9c697)
(k 0x3455f0e6418caef2447c9c297097848e65f83d5c848b9d092e4ca10b418de32adc519747d77cbc39dc620cb91f5224b873c2d4745c7d20c97548e768c7c489c2e5)))))
(b 105
(k 0x22cd528c8f93a66897458fa71a3c1aaefa7946329d41953a37d9a4294669)
(b 73
(k 0xe1355294ad150df809ca851016f93a5c99a213013349d6ad6c22d664ea5e66ccc599ca6691a23d4e709470b)
(k 0xe708fc24e751966ef38497394b911e459ca82a3e4e94ea52129986a8caa32cc73779be1729d708399ca0b4ae168d))))
(b 131
(b 114
(k 0x24244b6c09d6f9864253a9449946538de4388190e8d56c3f1751ea9)
(b 102
k0
(b 116
(k 0x36c296e9485b66a9126911f42c7137d22a511a1d679a34696a9be45aa447a026d97e3f880c946136c8d4887b9ad053cc431fd5227cd5234df1fd290919ad1a6fbcce74e9c699)
(k 0x54a9cdf1c50b244539e62b66136d5a949be2b49d48d5299))))
(k 0x82ae4892643bc8a87c9951e6d8fa449be8d2956e24ae7424f723c4a5eea2a1253a35664b83e4eb4f36c3e53a6da12693bc7c87359a2e849b620ab33e463424e747a3572a9)))
(b 153
(b 119
(b 97
(k 0x4852746c292bf3954f90be50b4446ba16748976f9668a9eb011ae8188a71a4a283157a9caef09d74a86779f23e4e581ac438a46819ae8b8ca415caa09ea1d3153552929ef94e9c6b9)
(k 0x12ab31d4a325c59946918a3274e28d1de34aa4394ef5989d5c9061cab13a87b9de81b55152e43a49238972df0e598c2d1a91))
(k 0x3e5728f4693a328e24c84e9c48924562d1))
(b 105
(b 161
(b 135
(k 0x1be9109937d22859f246a068f1e6719d67cc25170c3718fa4fa6e0a759ae64ca127c9be61469d733)
(k 0x23e2a6a956bd08f85a8e8f9f2389c60e6ab10f499c675a3cd52f4d24151f3e4df354eb46871a44a70c345a221468e85a2ebd2b532cd))
(b 165
(k 0xc30bf2ae2a242a51752527c8b6f85ca0a759a4e32dcbd48c8b2b51e519aacd)
(k 0x454999231d4693cccd2f5f26fb449930c1dab33ccb9469ee4b842646f9265153559ad709dae5a271a3a758909f6e34650f13d8cbad9adb)))
(b 147
k0
(b 161
(b 97
(b 131
(k 0x266b129c2457e61bcc934dd032e44057e5c884c55628b9a2e313380a06719a28590913584a3f2f38c4ce1271c04d142d22bd)
(k 0x99c04ab3948b354c208326cbc718e692c04e548884af4f929cab61b5ca0a4a389be399f252cbd23cb74dcf984a2e4154b22537097194c244aac71a36418ca53861b8d3784af666d1))
(b 131
(k 0x4063e4694a99af50b08fa8d7a5c96edf0eb43d6225ea528c751a4b15eb549b91e3d821e2a47adca7349d62fca746926ab)
(k 0x8d0eab34f4a52ac3791ad510646c2d7ad72c42f4e67582361258af4c38a94a2cdbed1)))
(k 0x9d59ae4c3)))))))⟩⟩⟩,
⟨⟨⟨(b 125
(b 107
(b 161
(k 0x1d48188af4ad11a4b91ec52dc14e85af4f214e8fbccc558986e5)
(b 155
(k 0x3cce752e2e7aa065891738cc589a3a7914b43d2373a270b)
(k 0xa9475011e4872050b1d48d03ac0d134e9529991a34a1640ac42669d25dee3281d5e69d1a48b204ad42d628091e2a52345d0f15540c2d0d37dceeb)))
(b 111
(b 102
(k 0x5bb84eb39c19622bd0e111cad889ce9d08ec562e0878ed35ca7d9de384ef4091529481234874ebcc113256ba16779c2879d6a088d8b8fb3bdca4548725670a34a53ed3ac5)
(b 147
(k 0x18b054750109b5e96e25c872349562c94a70445dea7a092e8117293a96449111bd4b316261ec8d20475165019583ac446f474813ec3d8ba3c8e23ab16369d)
(k 0x2f4e304ea6e9a88bcd1539c1c28d5b8715e9f654b7cef1366b92e37941539de7284e9ca9b42cef2e5e6274e1394ef25d8ad5)))
(b 116
(b 147
(k 0x2dc20aef3991e89877c951319414e068b8bd2351ec588aa4ad06ea528ec44e9454df0f9889d682a37134050e7d9271e410ef93ccac3e6066e9032eaa51a1ba54c4481a228d9bf1d3ecea9d)
(b 142
(k 0xa5235176eaa43954b2264617a811c47595846c74d73cc5d44d5210fa7c44bd37d231bc81455c29d)
(k 0x4eb850b046a74276aa5b98a5eaa50b7cca4ef38d4139ceb45408d47aa5ba5b942434a91bc3c95275054892eb3743548ecebea4a8710d919528f843c45c28d3ed3adf)))
(b 108
(k 0x28d4237a2a9d2a49536d0139ca53bc97)
(b 114
(k 0x21ae76fa368aa744093a80b6ce142ca9111274f3809ca408f3444837b8e542cbd3bcf973a8c4e942275ee809c2769de1eee188a82235ce8f)
(k 0x80c2cd52747092e509b661a161b71177a02a7077a4c6f6d87bc451e389be4b9cea92227790622234c74c53dc8f5092e7391f404e73bd4a0f30111e38b84e718a809ce9d30d1aa3))))))
(b 149
(b 119
(b 105
(k 0x3abe511354e128c8f3143560a22f2708f86a0a88a2f3b7c9c2b911e9ea0a5394670b348ba4a8ea2a11f39c948f9f28188bbc11f3b48cc594a22519c2f7)
(b 101
(k 0x28c9d8fa9c611bc8b0b994a02d50de77b7c82a3a415de8da3240b6c2e53a889b68b840c45def90ea8a966445aa8c98ae1)
(k 0x46a748b2dca73bc9736ccd06f295724192a499164792e5b84153ab904d93b0594bdcef5984f62f1123cf33dcf925cc55182062e2399a80c45293e4d539411f5128e527c9e66abdd4e79)))
(b 123
(k 0x549f2539b666ca4df1127c942779b66fadc9998a8ca220c589a0a929367cca47cc44f2808a29e4df1bddeb3)
(k 0x1026554c452923c05d88c5c8f4355252b7ce50f248d115492a174532346f4f48f23e469e6e1295beb90879755252a023a92abf)))
(b 153
(b 119
(b 101
(k 0x633ccc54543b51e77acc5111e3185854673aaaf22227ba3d173cd256297ef909d878c61f2889cc8f3a896c75172fddadf056e1e9d8ea228da4a9797ed5)
(k 0x10b66a8cb13549d2142c5be6a9ee1c567333d44ccd2498ea7983d4ba88b35be8a9aaa9))
(b 131
(k 0x79a225f91e76a167cadcad040bcdbe444654942e83fc55116fa04859ee76a3d6e37d1f3b5195f95aa90a3548e25083cd470f3bc22515879dedf38d02b1)
(k 0x7c90299a26b908f5ba6662899d148159bbc2670b44a2643cb339477a1edf0efa1be502b103be16a33e56e0eaa337d333bd6218a8f3cc7148c895c887b152938d413b5334551937c43cf98ea7566a1)))
(b 105
(b 131
(b 173
(k 0x53a4ab72f45f93e439264a45f252f32dc58c44e72e502ab266d50f98891689a0aa0835afc930de0df2543a82b71337caf6526a885a22b72f5da8f)
(b 165
(k 0x29ca342c8f3b42f4de8ca2a5c9f68ea4adf2b4d5)
(k 0x4451f252ac710699ba0b331f25185129d566a8e32307ca364637de66a9c7130bf7994e479466aa0a0c244aacd528d6228d234cc73a22f9147899da58b7d6e444851f242b7d1529c3cd4ed51957a81)))
(b 135
(b 161
(k 0x37cb344c37eaa899c682862c4d034ccdf32c9450a2659c5c29e825896e7c946799723cd3348d136f87138c17e2237a9d668111d5e85bbe443a9d4144c899f2c588a662671d544f94e5da8f)
(b 197
(k 0x10329037af4b35098a102a7315631d3b491a3a79a1a94b9c1e6f9188eb274e22ccf91c48143d4313)
(k 0x59ac5031d06f2e566589be2ec4ca3226e71667ba0a37a828c9be2ccb1414f98e838ca51f3e62725)))
(b 143
(k 0x45ae48f20c973dc4590685a36088b6ca68123d4eef1057d9e685a2216eab29ca322cb3444bd819d6b1)
(k 0x5cc153b22cc31259390288a3a5fac4479123a85106f7da0a811028b40c204a7a0a2f115e95a5bbbcf5))))
(b 161
(b 135
(k 0x28cdb2cc4bdf2859b66fc942cd7a3f946499e6730f351879b7ca35b90a5c83da9c8537d7a3e4e30f6a0af44f8de3fa9d66811115e9667194e5b885c14ad2ddda8f)
(k 0xed11b7da0a546465ca024594120a7694e8f16253a0622bd1056d90623d0b53829e0a88a046149497b14b738d62d7))
(k 0x76c050529d0b30c23d6e6197a519165694ecd)))))),
(b 147
(b 117
(b 161
(b 99
(k 0x870921c8e23ebd4a343c7c82b77ba0b2f1b87a0a1f47720c5cc24a70b6359474124e6e59)
(k 0x3e409e90adc9f1ac71a0a0493087a7d4f53895a4a594858a8f02b61e595399627952329164089bdd48121e359465c90e5921a90a9a49a4a6f5b91f09))
(b 167
(b 65
(k 0x3d642b706ba0956e307ac84aba0b144ad1b32e426fa743163684a76a184ec6d2b57d4b59d43a0a4b0f)
(k 0x314ed2b26452c923e8e2f51e40a47d4c8e281284478ab628ae69a5a4994e5b881878a0c3cc54ea6f1b))
(k 0x212ed08cc248f494a17a95671c6c47a7e9694232906538a09db1b52d3a57ca1194e323cab2bea68dea2a82ed3fe130f)))
(b 141
(k 0xb746c8ca02e537cfb3d4c504caac692b56e07190ac58a3c93af9414dd)
(b 149
(k 0x494466424d96644972e543c51e3668bec812a4df086cdd025c9528895ea195a8d8571e41f53e8123cc501f6133740adc3c87e358ae4783f1ae1250ae5a2ef3acf9)
(b 111
k0
(b 161
(k 0x7143ca72846b1fc9348c0fb375c8729647d1bc714c942b710e48952c50894c952878b9204f5394a309d5c90e5195aa95b94ecd3ac212898294e6296e87a2e54891a45cac3)
(k 0x1ca992a48906f1fe129298622a9d4648123d5272b34b3))))))
(b 155
(b 167
(k 0x242f52e5c6b52cc913746e962619564994e62826cf253aacb30793fad4c591b4c13a58a6dba154eb3149d0d24c9565a9fc9b30e461ea9d244af1fc8b19d2930cb11ec2651ead2adc6c7)
(b 177
(k 0x272b738ccd04cc8d6e71ad491224b113275a8a9099add3144e4ff5a93659b4cf515a8c8a93bd1948d2d3a58a242f5405c61394c9fce3465ba262af38c7f314ab0a3848e34b61aaaa3262ab5d6c7)
(k 0x4c42dd565a946589726299a63bdce92a45193263a1e38ceb43d8666bbc2cc992a4d37b9de0e33b01fe12eb51bbce3264a96396266c7c1fcff5a94b77a1e59962759ea0f53ae32713bd8edf)))
(b 141
(b 105
k0
(b 167
(b 129
(k 0xf55a8aafb2dc2ad868e9f68a9fcc52c4186ab6396e3c9027aa6c1e5166e96a32936409eab3)
(k 0x1fcc32cc812ecb522a6196665a7e5a8812651b2d66e1c4264e229681264871c4f2ab2d6467aadcfb0fe0aab92de2a3594613ab930df6c509d22880c2c694544ead4fb63862408f2dd))
(k 0x47c31c7f91a3659a328a84c4fec76e9367d98b01)))
(b 149
(b 167
(k 0x4ec34312c4872dcc547c8f2728ea3e2d5578790e62964598c52c4b3879368115a42962192b13ad2387885a14912649780891a8c994045d51c5956cc943c4759291ad52b2c53ac7)
(b 131
(k 0x77a651513784a4a6895e5ba2f0b20a5ba16569d2df)
(b 135
(k 0x9b57c11e757da1a5ac3c99086bbe1e8094684c544793a82932a0a4a71a028b9cf1f16a7ba3e26902719f675a030b07f5a9d64e893a7e9d42cb54dc2ea1a5ac3ddedf)
(k 0x21e8f90b0ad275466fc7d0f63bacfb2d437d3a58a4a264df5aa2f01))))
(b 135
(b 171
k0
(b 161
(b 177
(k 0x854946296e5c9c71709baec995b8b3718b7649d7093344dd722de4651955649c6b5)
(b 152
(k 0x43cfeb53352545ceb1668895a478d66681c52241a757305)
(b 182
(k 0x1054bd412d50938ccd2acc9099659466685ab1eb723cc555cdc2cca72ae1ab199b0f)
(k 0x20b4f494a70878fc4f2e50aa4ad41e53a979092d61e479326184e66f2f30c4356a4853184a3662c3d76668c309e47c2471334b9035a161e51926b53155729))))
(k 0x15650c249d2a4df)))
(b 131
(b 161
(k 0x97986912751729cad2bca943c2231751865489867a8e24493a6f85537d52282c94bd172ad02b708538cdf48ca342dea9b8672150b3a42230d7ca46a32ad9203da9c617abe4df2a4712653ab5)
(k 0x6f946c92a4af2e49d23c54a169f8e22627f4150d8a9f671a4628264c55232dc711214793ee37cad4ad))
(b 129
(b 159
(k 0x166f90b37c9431731cab1de21a8b599c68f03faad8e5ba16719521bd0f4c56709)
(b 167
(b 123
(k 0x2ac8f4249d)
(b 99
(k 0xa308528d8e4fa1eb547c81164435ea749460fc7f1bce71eeaab321cc502cc3d251dd0e164c5505460cb374849f14187a4aa5a42597a9d2bb)
(k 0x16b51d1b0bb92a6ef510249d21175ea9198f3f3143e96e5988a8d95e63c7ca38b20caa323c85638f28daac2ed1e9088f2ee4a8496b0f)))
(k 0x23d1f2dc10a8f8f8caab)))
(b 167
(k 0x29a9b08f56a36e342c4855a8784a572a0c355d3a4f74e9862731f2830f51cc34a612ef)
(k 0x1091397ba8284bbc691fc092948d2c38495a62a7aab2a42128f569727490262a030b24286a0a85a0255a36df)))))))))⟩,
⟨(b 135
(b 186
(b 167
(b 102
(k 0x7d0d60d6713e8d22f9da4cdfc952a48f0f73988a438be38b1c5fe0ea3a929ea5659872650e2b0a068fa9e959662d265575ee3d904ff)
(k 0x2cce649aa47b30483106ad09489c5b4191e22b1139894bdd250ace3359269f))
(b 161
(b 195
(k 0x1334f4ed5253127a989ef512cc2f94617d6729)
(k 0x15d4f55156d5748d3359d2b54c1f6a652ace8198f4713e8394639d82748e2a89262ea82ca4ed1ce94cf52b939675f27a79a92ada2aa8a630120a4c962768911c4edab966db))
(k 0xb12643ce02739db331da2f5677996694a2b2708fba5155191e49b1c4bcb15195a37a2659a0b03162719ee73839d32a32c49f2a48f24c5b9e894ac4ad4c65edd)))
(b 158
(k 0x8fcc535414f942d25454fb11f98a2a7dae47da0e8abbc2463e85a4a7da2a262dd49e0e9594b011274ccb147cff1fef940e0ee7)
(b 193
(k 0x151949ce769730326693a3e94a5edd4043050e269c62df074bcdd544bd13652ef4541bce73de5299a82a49daf9)
(b 207
(b 173
(k 0x12af31c676b913d51bbced0a39e96289a5ae746447d19b589528e527fa26f7)
(k 0x3fdcf33052ac5e7273dc1052a1ef11465e69685a092b199b951306b73ace34a26049998e27d1a572f9133a9843666a33885ab38b67187d2950eef))
(b 235
(k 0x81a2ca88f922e5259a2a89aa4832443dd1e8a8c645a7c20ef91c6528f8f944e2298a2a7b87b9c51f3e5154b5e6a3)
(k 0x37a2c1cdf23798e2064145a6289aa483244454e6319169f0ef418d6639baa520e7fa628a87c9141f23c2711d1f41c538882bc45294b5e6a3))))))
(b 147
(b 179
(b 167
(k 0x3ccd3444d93b5073bcaeab24f622a8a822feb124d3d94c7513)
(b 111
(k 0x1bc4cd5a779f43515a8902fa7de68ead41bdcadd2626ec1c16b3518a0e449ba9990e81a5695)
(k 0x3ee7aef0bdb067a769028996a0b6549a65ccf4d9475130dd729dab39b9947292f2d4dd77a625c8e56ca26a51a7071c63e9a6769b295)))
(b 186
(k 0x376f6f34cd0544c7d3b4d9088d1d6797b26549662677f2a5299b832a949928ca92ccb1abbbd070b93b70289922a08f635881a66899942c49fbf8829ba462205b3ba668733c2ce0a418d6b924e52f9)
(b 116
(k 0x4a44a4a5a2c44b544ce33bc41e23034b51522294a5e4a5239e9de8abcc455e610781ace99a8f3b88a0abfa566ca26f9)
(k 0x99a0260aa296b945152b03454b536494a226cbe51309e995e63e53340d0e5a8f2ef040edad3799f26c92f55cf977a032b))))
(b 155
(b 158
(k 0x1f7012e52544c20f3d92a468fa267fa6ae7365050e187a0e9fa4a918a589cc459a7e1edb2638ca7fa2719)
(b 179
(k 0x41d6a998fab1194d91316ca52979aa719f683b74bd44c5497a5896a2533b42cf352b1c364f67986ea62b18c8ca899fee1)
(b 207
(k 0xf74a4b90812756a438ca266b93bd07465462673149c7739cd91952ac90815c9325489fb9cd5384f326319519f25a926c7)
(b 235
(k 0x5453f42d073542c67e70a0a4a9fe89ccc88be405d63d85075196a599524c86541d3b29)
(k 0x1053dc4c67ec0aa3254d5133fcf327ab5a16a89f29aa3e27a2627b5b5252523d319f9ff1126237a2692a0a444f31be7a13d4a22d6623c871cc7713c6f7b87cb748b17e0f29)))))
(b 149
(b 119
(k 0x8328c8b0c748a5f1f4c4599477f1327c9623bcf9979b27098f2b455191e68ca3e8aba415a6d80962278e6518d931cf98f8b624cad28cc716e5f1d)
(b 111
(b 179
(k 0xf69523c072831dc6b4f9665b1294f98e3e92a44922873ec98835a7c8f948f656922e3)
(k 0x27eb928cf3474e32551509fcb51d85a1a88a2b01464958ba43912518fa49d1542d1d39c7d7481c67eabd4c8b18c895c87ca2a99dfd294c52b07))
(k 0x4f447d0fb8a7e74b1d43255074555b0a7c2d3f47d2b5c91187a2a1cf575a4ef454e38ebe519)))
(b 141
(b 167
(k 0x81a74a31acbd07faf4493888281a542946b59d030893a08f35a94b33ba2a4bc6b41cef1057b1d12f438824a8d70f)
(k 0x4ad032551d55c7d2243be3a5092b0113f3fcef83a027098e27e77c1e563c82ce21a8bbcc14b5012563abd0d922d5a2d926599461c2a34ea3e31c89274871f4093030ca55630f))
(k 0x2525a9c57274a1f0731c7d47c938276c798c3d62899d26ca3a8092940d473a42e51d79c04d91517bafea3a5628c6b8e9b274be4174e331d42518a9a0e6d1dcc74ec3d7ae1254a5)))))),
(b 101
(b 147
(b 163
(k 0x545166f9da26e22ef1da6fc05294643e559c7a3214761888a33bc99be52f46ddb1d)
(b 154
(k 0x29d3b1d4048b3b45c9295853f495314cd1d5052f4788ea169da5245a3c4a67e98a669d93245d442ce0b414bcdf09)
(b 82
(k 0x5854176c75294c4fb4951937d1516e8ea8a2229a9754e8a91692a3309)
(k 0x4748b1728ea6284a64416a2a0a527d9be6f053bb5517ca325c9be97a62a2a022cca35b499a168f0b9ada6653be6120a784c753143cf921323265151f2849332546c10c8b849f622e2298cbdde69))))
(b 153
(b 163
(k 0x4563296b7c6a9f28a9e659c74b9)
(b 171
(k 0x4cc4469edf2b70b4548a88a85a9e990f33da2a75)
(k 0x7b889c6f906d3d9aa599733f0d51a5178e84765288d3d257ca749909d1ee79a52719752537c757ccbc56cf95b4599d50b14556cf69292e71952599763b0f)))
(b 143
(k 0x71c25114c4f10d2458eaa33b438972df0bfa450f274c3348ba8590254a4a102a9405e2d509d3d8348f66d2754e78acc8b82fc94a7618f6a79ea99)
(k 0x274338faccf11eca337c2051e788d2389463d9016aa2c3c5463da2a233016a91e23f1177a9c4050b45cf297a64889ce8582e9e28f37c6954a5e11f11424e71bcdf6186f1dcb937d3af9))))
(b 116
(b 97
(b 147
(k 0x72b74ef48c9108b84a0a919ba94a3a8aa23371ea1ac8b849be808911acb722ddf25163246128ea02e3)
(k 0x8b718f31f1668598a3b8f3011751723e349ee809c69d092c05221bef54dd3a2eb5c598f2809aa4953a7c9be94b943dd3ab6952729152cc40c829d0c4a93d66e455c6e1))
(b 112
(k 0x38c954db747f1293e4f2709169d1f4349de1de69378ae7186d9de692549d084334581c53b5b708fa91)
(b 103
(k 0x47a450b224811c414c71204338a6796ebe52f1f42751d2451e3f925274f1405aac7)
(k 0x1166aa049b049676f91bdba70868a22f913f3c44a5e2d13adf2828fa6ba051e47cf135c7d274693bceb385aa3bcf9018975364b8379c453459d5b6a9))))
(b 156
(b 112
(k 0x695a902d10a51f5224e8809ea689ca911c69d4c9860ca9d1a4954dc38d369ea6e859010cc771a4e54ca44de20299294f926c6fa8a999de4dc941dd324a91e4948b26536e33cb74f1)
(b 102
(k 0x1033aaa4993948f83cc7c69458697c84bd227a8d337107488f3254a49d4cb742b9329288a2e8a2419d6788d2c7)
(k 0x374528344de9b43cef31d52f906f7c8ae528d25ba5e5a98e72b7c48880adcf54bcb52741e616a96e98638da299)))
(b 161
(b 97
(b 147
(k 0x13105f519264791153c749b0864792635a630911181a462129129cfb9b9093ed113da0c11da5cc50948e6e92a5c244696ba4a8a8f60a90fa9cb31ed250812466e92ade126f)
(k 0x798b9119787aa9b753b098acc7925cc720d230139523091599cac3097c24f9998d29b853986911e54f2048925c651762a3d9cad1))
(b 93
(k 0x879aa4937cc339429e02619033329429e466e9867698e978c359c7c26ea5458fa9788e906a326ca92cc7b768a09529b25cb7378849a4a0a0a7da1a8a94128e13374454edb)
(b 105
(k 0x539bef901f9d4976e8a234a8cc726ea78a7375e2d53ac22e62538478fc83888a21a4a7818a726c9712525023f3753bed31445253c94c88a4a117099ba3d02db)
(k 0x36d4e9b9167b9f26391edd03ca4ca3539aa5991652ad46f0b33452f09dc45415454e52a62db6ea0489))))
(b 96
(b 97
(k 0x13151c7c1eca929ce538cde42ce535c515c6db479470937ce12168a9f66f8db2dd3335cc737c70a8e6301)
(k 0x14a7c840a02a76d909519bedd072c2c7547a02789bec7038ca5478ea53b6cd731e12629e26f946a9))
(b 166
(b 81
(k 0x21251c2c28dba529ca5ab54094a74df514450b405194c5ba06994b9511709dab3092a63013449d53dba23edd6ba064cd1f16670ca4f37298699099709ca0f69b0de479663bca44ce4a9bc45baf9)
(k 0x23d3af92a437602689f2549867293a3da644a4a9538fe4797e88b5428a79a62991d66e7ca5225edd395011f4d1349453cd29465514c4f6a3))
(k 0x28d8a4a9a428d8e629aa889e6a51d4b5098ab6dd859a28f9aa519b642dca3983ce1688b74e531e6e99)))))))⟩⟩,
⟨⟨(b 154
(b 149
(b 131
(k 0x3bcdb2e42e5098184ea7e02739debb)
(b 119
(b 171
(k 0x46acd1922e5fa12f3039c25669e93a47a2ee731423d4a5f93a7b8e731)
(b 161
(k 0x5262ea09ce98bd497a2f093dc911172848b909ee79a3aae83cacc8b8497f0b)
(k 0x489e650cc4f90bb509664b9730915145e42a09e61297ca6cb984a66e716e9783cb948d28576549217a85c94309464f339e16f7)))
(k 0x8d2b472a028493ab93bc39e4a8482e53b0939d017c92a21292c05b608f4a90af74c4a542d1d72aec2dd42539060cab7394ad284a55749d7b98a4ba3a73848aecad2cca545e02d1)))
(b 161
(k 0x52c2d233ccf740cab3d4e11caa5a828b942619033cc914cd414550107b8a9665391e25e8b56522a0c257ad7079a9d7e488915c884c557a0f303245011c5620eb03424bf24d76cd)
(b 153
(k 0x816bac4a1404bb09d38a06548998d69f5d840de69d5c94ecd)
(b 165
(k 0x3e4db485cab9)
(b 125
(k 0x212b73291e4595b0b022d3ab93ed5184a4256a8276b6cab30cf94cc1097cadd1a13b0336d0b21572e5)
(k 0x4c4f905cb6d3b3ddf6799f2e539d0b05c82a28b5ca82bb84bed195151d6d9ee559f261858bdd270b1a8967092b48f6b9cf03))))))
(b 166
(b 149
(b 119
(b 190
(k 0xb89acb348d3184a23674d5034e442d114bcf5b3d1414e7f1ae235d07f51a627a9df21)
(k 0x464e525e91c25114c43be5e729a280884a449d40d01344d7ada34bf01bd6ebb2cca34448584a667a8bb51cf548dca68a0337))
(k 0x2a4a510985b5cef394599364a91a24ab31ec9f4c42def670a628d729debb0859ca8d5d88f4956e24b5157509395664eb4492919136999de5c9acf327505495765194ecd))
(b 199
(b 135
k0
(b 141
(k 0x59c0cf90ad4452155a9cd71ca7cb147f3bc468e584aa2a295290859aadae988b8a3ced07c8fd57214c5deb7)
(k 0xab3cc5c2f56ebb0795ea74853842957a728b92edc2cd404b130c2128bbbd7a62a66709665b98604d5b97b0b639cad7)))
(b 190
(k 0x77b5c424ef53a8a40dca68c8cf538426d5990a622cda36153126ea305)
(b 100
(k 0x1517c8d653c1519344d73bc7f1ae779ca47b145898668976f3)
(k 0x42646ab30ccd3e4ef0f266af4e1344d70ef6b99a689c2f32464e9ae276f9465a6669a280905708c5444f32f5de48cd72a4919566bb4d01334bb3443a9e64ea46e13beb68d)))))
(b 160
(b 82
(k 0xf930da6a72c48c8db12335e6e7cd36127d9a273adc5b986589a255b142ed9a639a2f31b628284b6cb12fcf3779f2689eabd)
(b 91
(k 0x42ce140cbd0bd3298a539866697eef27426eef40c80b5cb1123b58caf95b8a2c0cef20cc71958a206c326e96be50b3354ed3)
(k 0x109284ef2f48339d1b2c50b334d1384f507aaf4652edde2ed036682dd566535cb133483699ce07da2e5faf4b16d98a70956ef09329ddecd30cd12746b98e5393a618b729d5666b4c6737)))
(b 161
(b 149
(k 0x69c049ba4adb172cd2049f45cd711ea4a6646a2e52d215053942484c564abd)
(b 119
(k 0x29d233954b172a0a3a5392e738ca84c9439c6f6692123cbb3154139cca1bc5525c908de79314a319c7f2154e14184bec80c84b9234c539d2337)
(k 0x90b4e6e8084091aba92e69cddb67c9ae58986b70836d9ae12572ac4c3a5869c84e535e6e91b14cd)))
(k 0x40d7a54a469294a85a2e699a2dd0bb9b8bb2e4e77d93ee520672925235053ec7f24c5cab659a2a94a42c56994e6697a6885ec24d34849f4051556dbaf936c090a457ae7474c76e9373e5a64f986f5))))),
(b 99
(b 97
(k 0x126439bc8d28c21c556b97a779d23dc553bd46830f94790e449463e8ee226e336cef454fb06fb094a7bca506b9)
(b 91
(k 0x43a24a8bf4a94ac713e4e907bae487419f274946ef0e121cb72e91e0ba8b23d72134711c295a325f23d4755)
(b 103
(k 0x17264a0ca324c8b2f421ce928ce5418de5cbbca9)
(b 79
(k 0x465631b3852735ce73dca10718e2835c9423d9ee49b244986f4ad0ea79d27c89fa0d4f4dd2727f2b3e572879eeef)
(b 67
(k 0x8b948aab9224772547329c5485228a567b9ce80818a0dde2528328d1558942870a15e92a41a4c4c4d732562719ce809b6256b11546f779b27b)
(k 0x1c277a8cd90554196295a32872544c5294191635cef4c4db2a5154394e3da324a9bc509de93))))))
(b 92
(b 103
(b 186
(k 0x5b0e3438de1f89633a0ccf04b41a8c5885b3de526ca166b)
(k 0xa289ae43f662b1514a1252d940418d7250877a0d2b105319fe8aae4a1254d943e527690c368d61e8b6809b21dee54550b44d72509648d2167da824a8b14acf725418c862dae6527a9da6f))
(b 166
(k 0x43eb3333fd0b01e57a992548d2c666fb3e4235c28fa4677ab685c441e542539523e946152b9069729e47d1d57a284a33751a1d48d58899b751b42d2318d2b29)
(b 94
(k 0x1de7920c7536436532951f41ae3a5092a8d)
(b 76
(k 0x11d255454b42a9524692a5888d254752c543310695e96e3e8ea6c92a5386d255422551518c75235632906b58a024aca12c572fb)
(k 0x17aa9254a112ab11720f2751a46d509b2519520e2b9264a92851a17c871d4730fc431645b15c631ec4b255632b)))))
(b 155
(b 103
(k 0x2a572870ef58a2c7128c3bd46378e23b9268d1135c887c8d2f44ca377a3274846547634e50f24cd9859ea83)
(k 0x20da2a329c3648b2e4ef5e90e28912368faa91de1033cbdd333d50b3bd1f5ea4e899b236a645e8a253912b107c93329439265890b4652747cef44c931c281a1a8c8f97fa1e89bdd468d))
(b 134
(k 0x44932e73bcdb3644aa2a859de439c2a12342e87b4a8fa3491246ac4509266e90b544dd4191a43a940695ea84e71c5a207134a0c89114515894a2aa44cac79264fd3bcdd0ba5eb851aa3)
(b 169
(b 103
(k 0x2525c9aca31c49529c98a3a89a024a4b14dd1d77a0ca136428d063b90e5c8fa4a91a5724c252bcbbd06459b2808621bc8b1f56249)
(k 0xbaa1374ef4045ca3421d523e97251a0249912146ef2e49346b448e9ba809066c9429508710643a32715181ca2c8328c69508711bc3d8925d1152a44851b751ab1))
(k 0x6ca4c1bd336da9e68ae4255337ba9c7ba664a9723bc933dcf9263334654146a8c43a6634912468349053104b34a6333518eab1))))))⟩,
⟨(b 179
(b 175
(b 163
(k 0x2523eaa44c6228ca5296a6689)
(k 0x2332f444465fa5acd4e14f448531828e12d6229a9ce8ccdc968fa7396a8aa428cc4c155024892a46c46e62779468146446d352eaa4fa6483d9d4954d486a6290a228ca6a5d1f56a9f))
(b 161
(k 0x176f12b4204f64794e4890d2522a2f788a3cbb1ed3e434dc8aa1aa09ce5da42569bca8a1a8aa721ee9f909e2d5)
(b 147
(k 0x254f71927d3113f114dc29e220952d6db114f9125d8a99bc1513)
(b 105
(k 0xbb312cca303ecc4ba438d651a7c44ad65ac4c1a50a4489a329f25a9c27ecdc3e94244a8e4a5c214e4aa1622f1)
(k 0x989fb373fd133e42249598bc444d6a7e84ac166e12b0b78954414f1449f23d8ee5691e1e27b509221ec511ee7e88a789a4814aacc9f)))))
(b 155
(b 116
(k 0x77ca494a1aaaa96ff08f8b51664a96fb44c47d0794a2613f210635292a39ca51f5d8a8cc53d2cd17051e23c4b34cd3d524d544cffa08892549927cc910747a52999668747e0a294992cc953ee9711)
(b 102
(k 0x2173146d175051341c44976fb4a4a29fe569ef19)
(b 95
(k 0x132fb2ccb541ca91a451e0e4ca6a3491654b2456e2e7da8e7b9fe3d82ccaf55839294cd3952c3d8c69cacde289)
(k 0x4347916ff1fe78aa44ce22ef0f6fb36c21b473dd13a5a821b71382a0e58d1b304db3fd078c8c93c49f1334b1de7fcac1ee99599b6988f154ce62287))))
(b 167
(b 116
(b 163
(k 0x99889c438c1ca13ec951168f8fa7784a6a2c93892a50a66a9)
(k 0x27ce73ec88ad24f9f62227115d1383a974f0176931145d377794948537839118acbc3ecd28993e83a521faef27cc94554b44d37889c31f))
(k 0x25e83ca4292fd779531108acbca978a9289a6f390fa56a428a9f6a39e21fe77a2ae74851670a8c4466e3ea2a7e9fe20f374565ea588aa65e295))
(b 161
(k 0x1290fa979daa348511415371297fa0a90a229bae4afa2a7ea168690e25697a36b98284c93eb92aea5cad274e53388b6c98a2e858fb8aa0e151a0ae4a34e61a22e0a14997aaa839c489304a74ae22f1)
(k 0x950a4c4507256fd4de3685a66db47d27044d2d0793bc423e2534743a6b1b4ccfa4a828e554aa24a9296509523ed315a55525e4ac644a9f74b44c9d2b325e2ff))))),
(b 111
(b 149
(k 0x21b3341c88a768ca1e8d4bd1b0b3979f671a64a52764394646a72254871dd325287ba34b32951b3ecfd40d7241cb32961f29)
(b 143
(k 0x89acd0f47d33464a526288a52529ee8c9291a53b2951387c6c20d7252946ef25e6ca322648727ca32566273a270b)
(k 0x2330b09fc1d1b94ae41a53b0f3dc2657a87a668191212a5197287cc513859331bd193a50f295137e843a64a543dded1)))
(b 146
(b 184
(k 0x10b4c5232a4c32349d9d26192a3caccc1052b5e1e13303294bd6191b29)
(b 158
k0
(b 192
(k 0x17aa9214ab27495044caaa92ac9d61a4c1529323d864abdc2a689c15868da16a5234879134350f46d03619ae1034ca2c955c91ab3)
(k 0x434c343d132a52303dc35136b9ee8f842c7277a26d7828b37fcc48d))))
(b 116
(b 181
(k 0x2cc51264c33e5072ac8d0fa8f89a7499e859f2a5)
(b 97
(k 0x93a1add4158140d0746d0b47d250f75162286a4a4f05eaa4f7294f93596e45a0e82d547cbfc599de83a06274e11dc6b5e857c728346dae1ee59c450d41dbb29)
(b 153
(k 0xbd15283a1e5ea35051ee46a747d2acff)
(k 0x1a5468b1de9d23cab2349f0298d9dea5116206d154912349de1296bbbd3a4f8859de63037ca5de858fa8352957051ee5291a83a9e998a2819ce13a529a48d7ea16f9))))
(b 156
(k 0x106ef2f4b341c17aa93c8fa4a9062a492a1a6f3dca52cd072227ba1a59a0e5baca9c8d24a88a16f90a33e9324e87d1bc831c4c3529125591b13)
(b 161
(k 0xa735c9d05d539468390f35d4a832f4e10874ca725ea342535b2654e89882ab67e9332921f13689e4107057da261270529513132478e229499539126f0554497a4151352a0e52c3)
(k 0x6ba9c89414f944c515ba99a4e89a641667794a664e5194446eca54e1f6f582923899e4e1089979f2688ff21dc282a8e87a268d))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x80000000000040040500000000000000000000000000000000, 0x40000000000000000000020820820820821b00c2082000000000000000000000000000) ∧
ClosedState 279 (0x2000040040110000000080000000000000000000000, 0x40000000000000000000000000000820821b04ca282000000000000000000000000000)) ∧
(ClosedState 279 (0x2040040110008000000000000000000000000000, 0x40000000000000000000000000000000823b84ca082000000000000000000000000000) ∧
ClosedState 279 (0x80040040110000000000000000000000000000000, 0x40000000000000000000000000000020823b06e2282000000000000000000000000000))) ∧
((ClosedState 279 (0x2000040040500008000000000000000000000000000, 0x40000000000000000000000000000020821b00c2282000000000000000000000000000) ∧
ClosedState 279 (0x2000000000040040500000000000000000000000000000000, 0x40000000000000000000000820820820821b00c2082000000000000000000000000000)) ∧
(ClosedState 279 (0x2000000040040500000000080000000000000000000000, 0x40000000000000000000000000020820821b00c2082082000000000000000000000000) ∧
ClosedState 279 (0x80000040040500200000000000000000000000000000, 0x40000000000000000000000020020820823b00c2082000000000000000000000000000)))) ∧
(((ClosedState 279 (0x2040040d00000000000000000000000000000000, 0x40000000000000000000000000000000821b00c2082000000000000000000000000000) ∧
ClosedState 279 (0x2000040040110000000000000080000000000000000, 0x40000000000000000000000000000820821b04c208a082080000000000000000000000)) ∧
(ClosedState 279 (0x2040040118008000000000000000000000000000, 0x40000000000000000000000000000000821b04c20a2000000000000000000000000000) ∧
ClosedState 279 (0x2000000040040500000080000000000000000000000000, 0x40000000000000000000000000020820821b00c2082002000000000000000000000000))) ∧
((ClosedState 279 (0x2040048500000000000000000000000000000000, 0x40000000000000000000000000000000821b08ca082000000000000000000000000000) ∧
ClosedState 279 (0x2000000000040050100000000080000000000000000000000, 0x40000000000000000000000820820820821a00c2082080000000000000000000000000)) ∧
(ClosedState 279 (0x40040500000000000000000000000000000000, 0x40000000000000000000820820820820821b00c2082000000000000000000000000000) ∧
ClosedState 279 (0x80040040130000800000000000000000000000000, 0x40000000000000000000000000000020823b04c2082000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 97
(b 154
(b 131
(b 173
(k 0x20d7299c85194950926c99af2729da7d9e673a12f929cab0b12e5092fcb529ddf15)
(b 161
(k 0x4042eea216abb48e128dbe4ab4f51723a9090637a724b97217e5ac051798a82116b12a4d12ecb548c37a9e1315)
(k 0x5abcd338aa36267512d4b917640c550146df2e13ed0945cd736c454a72f4b92ee02dd)))
(b 147
(k 0x10b059d1f2342cbd84a36f925c98bd4ed046c25314558e14b23d7268c25196ec04b1)
(b 155
(k 0xf903cc241e613014ec8530df2c7344ef13b415f298a3a20691be6128c891c251d466028d9debb)
(b 143
(k 0x276f9374235223c9a25495658c2c167098a855cc49795709859f2ef)
(b 123
k0
(b 135
(k 0x16af3234f71e49739d173840fabb2ac812d6664c4f30a75e976589565ac262a7b855ccc8f374810bb479025ac2616ef)
(k 0x206f745cef115799225391e599f3013d40b992a12bb456024bd173847949d033d4496128c859c25194c4b585a2e262652d62b015eb74ab)))))))
(b 166
(b 167
(b 141
(b 189
(k 0x4856a8492a52b9411eb7468fe4db0ca903fa9e424d8d682b3429d1a30a0a6396a619664b835c253521d6eab05a4a68d5a89a2a847ad58e549569d)
(k 0x4956e4da3b4d41463047c85115ba9a6ea0aa93147f22294a12ba84451ac529aba4dacc156b731642ef))
(b 149
(k 0x46c0dca5496677aec5d9c2a791a08f46aecef979112c25a91f214e54b80af4d7)
(k 0x48676c74042dcc34d50916a9d1d58e66c8d1b2cc2a58ed7053c257a6bbbc274b9919ae5b97629c9b23c5197e5a9ca479142d30390cd499a220968f0fc771ec6f1fcbb90a757ae1)))
(b 177
(b 131
(k 0x14555de693a66e14e4d146d0920a5a8f3539725d962244a329ca55ebbcd705d9c28f424ad34d2f35a32798fe53898b26614957edd)
(k 0x5d4e11252fcb55eb74b145c2dcdd849c279a2e93a368096ad116e5e85bb755f638911deb13ccdd1b65e6895211eef2c4b3314812e556d7))
(b 142
(b 155
(b 119
(k 0x1c32146d094ccc745c1232180a128b9865a9c24ec8c48d2270976ef0a762a728491e464c51be4303)
(k 0x8f2b4c5294b3274919728193acd3d459b0cd709b2cdba2cd31629e677aec2d53a538c67792e4d956c7))
(k 0x834e97ee131d7a6199a176cd6996b032128b844ad4b1091a46128baf59a63bbc919de5ca02529ae6397e5ab74f5))
(b 192
(k 0x5982960a8bb4c4861a8b8b73ce12c791b94cd35ce106eaa4ab26cbd66851d52ab4d4e16b848d6e6197a5aaace10316468f468c64e9864d99a234b91bccd1e57abb72c0cd1)
(k 0x8a3d91abd34c9d30c7da464d890add7a77b94464c372a127785bac5116b93ab3)))))
(b 160
(b 141
(b 167
(k 0x2d63a35a346f20c157238483aa6c7f2a63af33ed0d4b47da4288a3a91986478fe21a6f4756654b1413a8386a467388f88a1677846cb521035aae9b2309aa3e4256b6c11f3590bbe12b7)
(k 0x3342d59a559af03384f5084aacef6aa665a99b01046add561def3669630b21612742d8eb748e1262a0a2130d6ba2e66841adcbb294e902ab1d175b94a58c24d7335dedb))
(b 161
(b 131
(k 0x12679ad4b1204751ac7f29d030bf2d63a86a368b848a4c8f1ac42d22a740e12bd)
(b 147
(k 0x21a6f05ba0e1a829768f1cd5d0fe538de41976bf04563a4682c5cb108d194812b4ab3456e5883293c2fcf25f07b5b902599bc4994e5b8de48a3d7b09)
(k 0x3d602e12c44ce0a1570b409765a85dc8cab2c4b524612d13e4c7)))
(k 0x2c4b5a2a62328f2379067ac057ae104251ec72ee0255a2e6ba3658b6c085a4526bd2c49b2b4a7415c2cd39cd1)))
(b 178
(b 161
(b 104
(k 0x37b5cd13340834792e37af5b666c84bf2d411e3795adb639a2041b6ea28f1aa01f35b54f9454d1a89bca35e96709)
(b 119
(b 93
(k 0x1064b8dedb335330836b92e3799a8f34412f211f91e599ce5c8dee52fcb50db4996e47a2b09)
(k 0xbf2523c6f1ac8d2e53308f6692e3791b552fcb520c8ba6680884b6d8e819ca1cb015d81bc8f90b6dea65))
(b 114
(k 0x90be53155962419cad337420d025ab4490847c258e5494a6b86668976212bb5d515379621f6c713cc548506db)
(k 0x2ec9331cd121c0d6b9808ca34cc76d832aed9a8b91a599a2dd35c194f93954a156f56d962395a20d36dac5aec5))))
(b 165
(k 0x5cb95231fcfb2cca91f49d2ac55d8e41a6215198a02bd84a368e976db1094ea3ad72d4c30ab5992d425f285a4211f093e46baaca530db6d3)
(b 167
(b 141
(k 0x9f485152cc934447f0de5c90e4b82eb915cc54db2b5812ce122ce22106db5a51590adc2ce22106b57d92e6049e0aa9d234a936cca1b68f3ecb945652c5)
(k 0x809af0336c2f57216b47af4db1960285952dd))
(k 0x18f3380a1668b7434e4e8b9090bb4e96ed337ca72d490ab69ea6698890d6d094c5b65ab760216646aecab4bccd30c2f64284a726fc06068db94d7))))
(b 184
(k 0xa2c0d0b1a60a75eb7503384bf2acb34c4ad1665595ad372c050520263986f53ecd725cb1)
(k 0x1bb093ec729b67096218b1129d09375a66692ef935c20ab9849f6f5014e0ac56d94e5a9ba424a7669626b8d73ed1542d0140d4537d1d4d4484d698916519665cc257aef))))))
(b 141
(b 167
(b 160
(k 0x3cc245b1a48320485a7e46952212b542ca991bcc48e168d9b6909522347f5a820e132139ddeb70852ed06549022d8ca1b73b46cef4050b48cd2c5)
(b 178
(k 0x5caa4933ec7f2ccef06b548f2b9a8634b0e61966ad841ae49f234931fd6a4b902dd09d90a12a88fe56a22b7176116b31fd5b484ef5a816d1e6d234751947f25c815492956cdb454fb20c973bcd2c5)
(b 166
(k 0x48c1563f9190e2d5666aa9ca91115da025f96684986dd01ac8391c84c6738fe7790eb724216b212ae468ea36176791a5362ecd554bcc85a4663a423fa364082751eb5549dec5)
(k 0x4860b594745cc2497))))
(b 177
(k 0xd777c350939ce9404f34645b9ae539e66e98e80bdc2ad6e4a9b644a365899a16ef31a4db204bb2c5de6398aed)
(b 147
(k 0x80a0a538d27db94ed15a8298a92a62809ea8a9f648505314833761aef)
(k 0x485565998ef791b9480bbd1b3d4ed14e5c9626e98618abb52c9550d5b244cd1a6024344654e55bdcbb079adc048d82d556f7919ea17f2124ca7314bb3cdde3fc15cad5))))
(b 149
(b 167
(b 166
(k 0xf2c34350b2350f3bce5404d70424dab94790a809ca61b1c85a4a4681a50657196121a5ca5f9093946950cf277aec42d1a9183d3947d06b62a35767592180902b5)
(k 0xa963ae4ef25c3d5de8aa0247465738f240a169483c91a5caec2e576752cc2e57687206124bb8c106f590a9e929ca4092e21654a3c0d68d5d8fe80ad4bd204e55c929485511e4972b6130d))
(b 166
(k 0xd2b91e4c37297e5a94ed50a7bad0163c2cb3)
(k 0x1e4bb56dca92c04ef42c8f2e4bf3acf52d47985eb6cc728a9ea32bb80a427ab8c1cabb80a166d91a669ce10ab52f4812cc45d7a5ac2c17a8f20642db0d6879a26daeddf0d)))
(b 161
(b 125
(k 0x47a17093dca337cab0b9479570d2466f83ccc546aeca725daa71b94ed)
(b 117
(k 0x106e53b5093dcf324c8f49497a0a76a1e58a4272b8c2f61247a4a1e48323c194836297a812ae1adb)
(k 0x3b61654b46867c97a61394d736cf52468a9ae0f6b14559a729be5e8c52f5b655a0443556689ee589c67690d29cf73b4df354b1669091212057a929624861247c344090647bb5b691)))
(k 0x101419f2769867b9a2bb35d0b2d423d0b5c9620a984a36f905cc24b5368ad588b580c2cab7590105dc24ab7b9c6234b9425015a9132372b1ccd))))),
(b 135
(b 116
(b 102
(b 125
(k 0xe219c54454e32322c5f098d15117b81c6c74f79a5a6e9d31f434e711139a5622af315b9ea9e35c74ff4952b434ba474ef39cf34091d3cd113fdeef9)
(k 0x6e94b13274711147d244bd4bc38a0654a0e189ba44ac410322904e52547d1349137552779ae4e8e2f909eaa531799fe1eebd47e22152f9394711eebd374d727652e1))
(k 0x9179ac4779ba27af37ca26a92226d9f67ba2a275110c2888d6a91cdf28f19c222f93752d548e225b031c495374fb4c5165e94ab3))
(b 102
(b 125
(k 0x14f42dee8a9f3633bce90698fa5299a161c51d1b45720e2a3cd1512a3889a18c7ce998ac4e70ba1e6f73a52b859cea3a6629eb113d4ee3a79bdd2b7c849c753d4652b048d75e6819fea2bde3ebd)
(b 105
(k 0x226e5224db03eccd62329eef901addf1d40c891f58245374374fa44a1c40d132c99e6e8414a873932459da98b04cb1f)
(b 129
(k 0x29b944088f9ef3149d3338a4681922d7194266b33dd072056252922ef)
(k 0x1f43dcd73bc514c8e2708e705f29e2a979da4bc457c8fa45bbc7138522bd2241dea1a668ca2e714c93140a268186b8f3113dd2b3a4e7465bab1))))
(b 158
(k 0x22add5897a56a3e990ed5895a5496ef90a75e84cce2ef1dc81224226669e92273b75627c82fc9d1d4c52347c97029cf52e56a627fb9d52c1)
(b 186
(b 112
(k 0x7358b5c1ed62f91e4932f41e56238932122b139926122731e49329c8754bbc95)
(b 122
(k 0x2441326b1e443a4489205de3bce73e5bab12549f2b45387d194771cdf28192a1697cbdced29cd6a9)
(k 0x3e41f5523881f96d316e83592e714c84562e7fbe45b4c4833d8dd454cf0f62a2f70dd11495413b4d6418e643be51eb124cad)))
(b 193
(b 112
(k 0x20aa40ba4d244bd3c932ef17a43b74d73e465145739263da6695)
(k 0x54bbcbd1297c9ba81a6648a2a0dd94bbc95245b613185b75153fc914cac4ad07929dba4392a4f93a5b94a56992206e72246b1cef91942ebbd52c1))
(k 0xf704cbbce28198eb139c152ef818ca3ea66208e24c9f2b30f9325ee99932639ce95))))))
(b 119
(b 141
(b 102
(b 167
(k 0x5911419e52739ee712750f47c31ce22293a8f8b31d)
(b 187
(k 0x17541d2f2c67fa1e6d1da87a5a7da7e6e9fe8c962590ef76a0687b1d15)
(k 0x63a7515114839ae8ad6c45daa8aa7e979c4455e6225772761e819fe8b8ff4a51538863c55af472c2839497faae22a026e851e628ea7af3434fb6b8f787a2b0b)))
(b 179
(k 0x53a048f42c25ef32751f505195689d4a5191ad4ed508b5383cee3354750b50531464d747d5a4893ac10e76c916589c24a840c74e74a5f2b3)
(k 0x11740c671ec713fc8f206b312e248b27f8d25098e94be48fa5285a2a79cac29df21fef93bdaa204a72c4956089d1e45b24c7329c4f255671d)))
(b 153
(b 102
(b 166
(k 0x859bb27445195744fdaef340ca394eff0576dac73fe220e6c71b44527652f9)
(k 0x38c2cb341d3d1aa7ca63113a4ed495190dd6aa62599da42e3274c046ba1e999f20d7adafe8ca5e22a8491368f94ac934658f1d))
(k 0x10123cb529cad28410f31cf65d2663a2529d244a15c9d2f923205d56c64931ac8f8e9161ee835cb540f69d1e63a2c916284918793174838a2d72b3))
(b 149
(b 111
(k 0x25e4d174954ca2c31474e92b4a32165c947011ca809461733d53d3f3961679)
(k 0xc75195b0b1b272a2e4c9ae8e9aa99853a8d5922cd9809e422d727c8da569d21471d3a4b308b51ae65e3c84cba4b314e4c91663a8e0291))
(k 0x2c40db635196253966914ac89204274ba4048b06d80bb50b51932a11721652f2c53b42d01519d24c83593ad52648591f3cd1580916a3818c05628b93aa36bb1cb5))))
(b 125
(b 167
(b 111
(k 0x22cf3094a5caa73a3a889de4e9ece123a11d879549d2e40bb1d71b8652475152e53f3be228f1119f862a3911709a64e9dea3)
(k 0x9d04ea8da67b9ca959ce749ba77adca5474e1048c8dae51c313755297a2e4592335ca351d3a0a34467ef7474f3709deb9))
(b 111
(b 102
(k 0x1cb331c4d71199fd1c35de71509dc4501385ca1ef3b385af0b071709de117314fca90f4813be76698e13bccf114631f)
(k 0x72c0498b84ed4442e5e6729c277a3a29d351f70123c9d129719f68ca2ce14461ed5))
(k 0x1294bb55725b847d3a99a8e22ae50b15546e520250880a852324c70a16f7435464e90d2949d454a107b97e1679a8e86916919aa1ef317093a4b62aa35c94ed7)))
(b 129
(b 143
(b 112
(k 0x39ac50f284e12644f29c8b0993b8e21c4da698b250a6287067508b111c4f3885226a0e328be1c2a11f4b2a303158a269692250932b9)
(b 116
(k 0x1168a9069927a264a144c912063e227318aa8c9d)
(k 0x7ba644c52a70a26a343c8f0818792a47840916311640c6629560877a053b1e51340c59184d30b1c7c92a38ba99a1a458c5460e551a7c4c66681a547722d32b1)))
(b 155
(b 112
(k 0x51204b5264714c5270ca4c8e2e73ac4e946b90a3934625c8a2266819e47fa8ce2b1)
(k 0x254b10999250348e3e38a8cb5091ba54728c95548d92556a0e31f28d0f56ce926277a06232ff1dce3472643e92a1f52b38a1e81ccd62c1))
(b 159
(k 0xb1bfcd90e95092b270b37492a479aa5c9473308b59a2a232b52ccb9a3c0c21e8e5ca0a6aa3aef)
(k 0xa30b25198213f45a8d1d3a4e26abbce149cb525416481a3a2640c4d1651f1f4a369ab6859c29996b0f))))
(b 101
k0
(b 113
(b 116
(k 0x27af322d31091cf5e682a4a7ce04b322aeb0624b8da399523c90714c994e883b74714f5030551659ca435906458ca599d6475318395291)
(b 186
(k 0x44522652e99ef91e50143cf32543994e4492e3d82d9ac4f1e433304833b83c8d69f67ac41752280a22918f2529664984b974794083e6225b1ad52163432a53aef)
(k 0xd908cb95336ca2a799f24aa022527da0a5b3cd17454f9175df2b10176a8e52a2e9892a24459374d54cd62839f30f)))
(b 141
(b 179
(b 89
(k 0x1dd0b3542ab6c8f2b49d28ce1)
(b 65
(k 0x15a458f65d04f40b54b3274a723c22cba479ac22cd2a3)
(k 0x29dba812a48728c69077174dd36e0e37872709ae288d24d1b66e8623591e349824394626adb28d527d1f254946599b61471d2ccd2859aa95)))
(b 167
(k 0x12913f4a4ff2e81de0e711a50e548679c57b45d031e694a22d70de83af641ce2774ad1c911de5192a488b1c1d5b375151b62cb5c23d3a2a95aef40cba252f73047b0b6b32b4ef1d)
(b 143
(k 0x1e72b42d3f454b30e63594e2795b1d095a2a8ebcdb6609669522a7da3a98a5270a7ea3)
(k 0x9a4a9ff474751512adb0d64a9468e912dd27a8a8389224d1663e6aa52051a2ce22cd1e7e3e879a1c591f41350e358e23ec75b6ef))))
(b 149
(k 0x2026d20442de694a2e86a626d87ccfcdb2cc9188ae5154640f2f7858ef6d9f32b07998afe36a864aa66222f7385027cc3c26301444796d9466a982859c2222812b5f31d)
(k 0x6b40972598c40c5662cc313548ea6218a8d029f8f2e128699a261667120d4625303088d0ce1949fe71958998ee2c9c51340c838e922206831ac611b48b106359169491e715ca6495)))))))))⟩,
⟨(b 125
(b 154
(b 92
(k 0x2830d46d15115b8c3c379722066b18c6f22670c3c09256e21cab93ac95a0c8410f0d415ca7c92a1754522c7916d869bc85879c3290f944e820f32b72a02fb)
(k 0x52956f90f94a972759b6116a72547b224ad4c47ba6280a52853861eb52021315da5f0d879d68f9f6fd0a64386f294872e5165b86b08b8790e398de359ef29404fb5395a558f6e5))
(b 147
(b 113
(k 0x4dc2b50a2b52e6a88794cfb454d51c5166923c23327256068592e9883ca3c97256027b)
(b 155
(k 0x10156c8f204a311207541a9ca3819d254a16779032e50f54e0b130a786a3274840a32a73a6067b0534ba1e809f63d9565690f3bc41a43013a44590f053ed4e207114053147d0f3bd4669)
(b 92
(k 0x15440a6e5395c7510f868fa31887a074140a9e106a73ac4ca0a2a40e229892a769ec5061a8a90e82a9e3a83dce47553e22f1)
(k 0x79174872e45125c54a2c44d464492e4aa1e272a72550f808d9459a421e51c0d4e237132253b99a9e859de81))))
(b 161
(b 155
(k 0x5ca95aa8321e3d8e2972a4ab1113a9721d4f238a3c418a39c421b39aca9e5211e3da9cab88a1c0419161b293ddaa8894aa3)
(b 183
(k 0x13951d0f114dc50c04970f30f47cab0875191ea522c4ae5e4452b23cb93a5e23c61e7507b8795681)
(k 0x29cd30f1c47b28cab2be3d9aa7c8de93a3e20a86a2a3cca43abec97abe9885a3ac45e28f13780875294691ec9722e1e38ad446d01a4ac674a56405294461efd)))
(b 105
(b 163
(k 0x439a48b11651a1e3e92e4a95717079449464445395638ca50ee52b2a38ba528c68a9f6459c20e143a2aff1ccdd2966210c556d298a1c2d386228f)
(b 155
(k 0x6aa1ca35248b1e420a853aa9a9892e4794652a1f130d651d31444a343898c14a33ed1669)
(k 0x20687254b947c0695192e6da7a2645a3e47be42268b9d46921d0a1c337215135184c50e5d07bc450e4544d1f0f)))
(b 168
(k 0x2766914e2b8239a4811c51f518de4bb951744c7ea26146e54ccd30108b8b83c9d4953e51e266892949722dcaf1)
(b 182
(b 70
(k 0x56a8cf945d032d4fd099c147b98afe46531899cf0f2265a8d28ba327e85cad4fda49cf010989ce666a8a0ab25da033147a92f1)
(k 0x13b137479121ed6a7ec05272723262e85bc4988b5cccfd9bafe45de25a83aad4818989aad5375053345cf10a3256969a90f313dc3c0d34175a2e113174454b3ad0b325e25a9fa71))
(k 0x1c2fd51bfd3937410534d25134b91e44cf73f5463cb9425533479b274885a5ce914a34a8c79729c2f1)))))))
(b 129
(b 155
(b 154
(k 0x1293ed052e4ef3e52d4e41de4ad1cb93ee4f0d40d070f213ef74aa923792e13e8322c971f67ca068f5ca0f21)
(b 196
(b 82
(k 0x4452b3fd554e50f3a45d4e923a8c115fe8ba1a85a1e83a5497)
(b 100
(k 0x23ca31c49508f9588f8792a3917251cb9a2aa2ae8c641a5641e1f2904ac1c71358839547922d46ff)
(k 0x116ff99a8c734146f25c518ea0ff4aa2cb920cb30893192a38a8cd35b41c0ff37a55165985558305439d34911e4c9823a471519763c9064b8304ca2d54516f1)))
(b 161
(k 0x484a345d0f4148b5241070f416b25182e53e78adb0d52555458a35d87541cf1079788f6409125a9142d5243d94669a3ca41ed0f182598f687539564787123c7b4f85d61a9eccc753c5075554711)
(b 168
(k 0x20f2709528c9f7b83da549f939e41ad464793e9e9d25156d3daab110959393ebb)
(b 175
(k 0x129365474ed0f3a410e7ba3a1e4fa4e78c6403ad4eaaf1255492664e4f8514f69ed1c632e52943db311)
(k 0xf74d5493c48b06b4f9469a91610f6922de3290877893e518691c49510ea33048fadc4414ef1264fd21e325c8f107b448a75a5e25c91f27266228288cbc4a310f1143deeb3))))))
(b 179
(b 105
(k 0x4391f0527d5f3c4115124a8d2408fa11eb51949521c7d21d1c39cae3ea0a07d47c7cb59886578a2c3dcd68f8fa3490a2628f2050f111164a9664b90e4f85d15d1f35)
(b 175
(k 0x248ca7e84498c6c9b4a24a8ba8f047a7cab1ec95114da3290a89912b50a510489256827ea667084c4b6ef53ce744d6a81)
(k 0x2bf3144c5ae6289cccf104aa7e62d51e252c732048f45d13286f13f535989ce6308a528a71f4a34091e55accab912479fa348a55dc51daa455a86f0f47d174a3a2e97a729894ad547d02ef)))
(b 163
(k 0x54a268aa7297be493c0d311f6dd2268195641d0d44df2a2898c45151d30738e4e223473a4bb22c7977d0412f98c44fb41dba07188ae52f2adf21517bd1d391e42aa8f439463cc45df17)
(b 167
(b 107
(k 0x3da549f25ca321c2e4ea4c92a549c68f)
(b 187
(k 0x77946599f6999c67d10720572ab9fe999de369c4908811a5727fa6695)
(b 195
(k 0x51972b33ed332d4951475a94b070b583a2e27c692d4a588bbc1732747a2ee3)
(k 0x88972ef2cce344ca33a48ba7689c54fb226b5aae599f60d22ba1b694151544d52153374cd0511174a53073ece3484db4f))))
(k 0x127364ab40c16a8b7fa07152cce3384dd09574874a94dd2e451c9b0349c4bad4455036ea9693a6695978a3bbd278f85a8e6b93fca33bc45d338996a4453125d413dba55707)))))
(b 153
k0
(b 183
k0
(b 147
(b 113
(b 179
(b 196
(k 0x22c1152e20a45459a48f045a160b374d44a9028094a7eb8d0702ec04c6839167b106458a2c150d3a49ac555d2182eddd15999513bdaa1747d1ac811d27b22e0e9f)
(k 0x444ed4dcaf93d4348a52a6e0453cc15aaef52d350515fca5af90a9b8ba4ac04e3))
(b 116
(k 0x1c68323c11e6b1c51545a644c92e4150b4451549d0140ce3459a44a60e38e426c898c14fd3ed0138e2a748949cc4920a9ea2a8b356229f)
(b 158
(k 0x3bd02a4a4e451014b94e6906347a324c4834cc773be2a9f1419a9f68da163ee3252d2b4bd330394f8a74f4e6227b)
(b 95
(k 0x1fae541d210dd9cc05030457da06a7a0f2745441cf64f8ba348a5c1d2742cfd4e48ad9)
(k 0x7ec650b113013bc458f64fc44406b6778e2405c70d0ef29c512053118d163d95a4891e1337eb652710d7ebbce54f8a512781a1682a0242d0152a2c8f9c9e507)))))
(b 155
(b 73
(k 0x2274b48452e731905cd2e2680a3e3c8a527e1f0543444d1237a1f031315ca3294bf4fb)
(k 0x4a9e4a346c9f3bc39093a54aa2371381a248990e44d464f8f24aa0444e0a7ea0e20e9f2249538e0620a64209ba7e87d1e61ea5))
(b 169
(k 0x2334704d226564ac6d152530325e8da3e5192f46c8995bbc3bc65af8fa408d2449aa4aa0f0f)
(k 0x8328cca6cc0c7d1474dcca27e1e51912ef2547da060e91b40d2a40a0e5587dc6d15435053650f44c264ca3b8c64ac0c27ebe05a86d7c8a37886d7d0f40bbe828f))))
(b 155
(k 0x131095228ef113a49940c3c48b1943c54d0188a321d34998c1c1127b1452a52932254854fbec9da6296a1a87a52e3)
(b 169
(k 0x93cbc51df677a328a9d3013e52b10794a2259a6a9b9513dd1571a330f)
(k 0xf70f0ef88a36868fa4aa1ef140c7ba423c5f60fb0b83d3c0db27978fa7c8fb254ef38e0206d4fa6b0726294a42e32561eb5)))))))),
(b 135
(b 101
(b 161
(b 92
(k 0x51a66c12c4b92640de794c967150695e91a8790e52858a948d5cc2c30d0f94a66ada728e92659a561a48728d39475333a4c39792ef9)
(k 0x58be4a33dc4cea27ca2eb324c265d2438a321e4a59b048a98238a66618f27487b97261cbc51304e925df29d42c5387142d665c89a52a7e419d2cf))
(k 0xf74749d92a66b33040d28ac948d94a828f39c1e6a367933304f72e5477f88fa8c4eacd334661e13a599731d0ff51972f7495f2e1))
(b 105
(b 173
(b 181
(k 0xa3934f90588eac1358f25c96425a8abe57253a3e222b929d6665252518ea1d4b91156660a6671)
(b 161
(k 0x4951526695a4adb3b411f055d6529f845ca4752354e76acc28e5288a3a0df299293ac1)
(k 0x1671d41e2295be46f3cd450b94147994bdca73b447d33599336090a7282ce5a94bf541554e53ddf28ab9c28cb9928609f31d7e9ca7b84a8e2fd19475598aaa4b1d11af73b51eb1)))
(b 161
(b 77
(b 197
(k 0x1d26f1449d24cb3114226e64e9323592e29d29415fa5d)
(k 0x1153e53b42ce50a5a59f228c5c4a5f28da2a74bf452e168da9e4a53a253477ed0c1f35d92a62599258a9fa3e4e53f45ca765260c4c748ca5c92f23))
(b 181
(k 0x94a66b30fa9f8cadb1664c8a21bc8d1451ef910f288ea51d1a9994a4c93ac1)
(k 0x1fac12cc9922a8e9f288a0e4c93985a3c3588d1845185a2a4b84bc5465305322568d144933dcb37cc8c256c12cc8711d608fa5d30835af4653a48748d320dee90e960974c31e4b924c872894733)))
(k 0x3fce52e4b31fe5ca66f943c7f838d1c25d825191a43c74b39991d0e27cccd4348cb35ca1e1cb1f0194a238cce3a5cbe50f73bf447cb3729fe8a8e26da160e259ae53330d0f24df313)))
(b 173
k0
(b 97
(b 161
(b 77
(k 0xe63ca5291acca52b4e929ca31948325c8ea3685a727ca0e3e54b41d5f0a397a744bcf98ea9674a73171d213b7ca2b618ea36fda98295faa0abf1d2754b4e6260a9bf63a5d3a50728c1face66b1)
(k 0x216353948930c1ae3a59986bd3a4f90c328c795e8618f2bd083196565997a3591283ac4c33313a529d2619667190f2318235c8f0611a9ac771e452d827c995625694e3e98713))
(k 0xb31e644823331519c5ca3fd333ddf2b1))
(k 0xf346c2c9d)))))
(b 123
(b 149
(b 105
(b 112
(k 0x22e23451bcf912989a227cbdd3102abe622379f62d9461f31144d16b94641cd12087114785d1c4f94cd0344d190392e995164aac44351e8c886b942c8ca8a86947a2e8b3de52d9)
(b 92
(k 0x36c44daa495f296bece93651d454f706f3ddf23ca262c51545a472905d469ee89835a9562399423c94e4592711)
(k 0x116b93640bafd4590eb144c27cba7ba26378329751649b5408b2ebe5720fd296525544562a3)))
(b 101
(k 0x51cbcef45517045b55625396e5cbf418d6251a3e94877c351545cfd4743bd071148cf77ca3ccf)
(b 167
k0
(b 89
(k 0x2354e5c821a9572a2f2923d336cacc9f3544554a4687291f294548d255335982ca94954cd1949d134bdb6b1)
(k 0x2942945d4f82568f1aa7c511d48d11632a9447a55b6b1364b708b29cca399ca4791a4988aa32d92c52ab3)))))
(b 101
k0
(b 105
(b 147
(k 0xf52e51307322e527e846a3e222270511318a9e4c8e3115c8479168cca5b30311326847ca4a744d1b45c931c4f21fb033ed171c51623a8f3f47c9fb1345e22ef)
(k 0x6cbd4ef2c5130528a4e20ea712644cac4b98192a145331950754cb1079bac4c364ea898755893277c0cb946d57290b98d962d50b989873ca4f748e06f9))
(k 0x2e52744cf7404e7144830b34494140c529c51e30e716797a17b037ea2e116bd1c4ab9180f27194ac68dacc6129c512e51320dcaef))))
(b 119
(b 149
(b 105
(k 0x384999293d532709f2f70f71d5464a91e2667328c758e9d2b10f58a9f2d922e478175c28f1e4938e8db7484b9d4a517546ef08b379aa21a8b444a548d177c835a94222a3b09746f41ce53dd32b9)
(b 97
(b 111
(k 0x8513cb912b7e92a831ec6f2cc7923c358f25c9dc1dca39caaa4a8fb444ef36656444f936d0341d728b)
(k 0x80b6c771e4852cc952847f2e4464f56ca020f2fd23ce5285728b11d6d9ea7091f1cd174ce02a3))
(b 81
(k 0xef47d1d3dd2918c9538412a8f589fa8b9b24c4ef8a88cb663e08b53ac4f525666b307ba15c24a91611a45a8ca123c955894ad5052bf5196c91e8e9465c83aa8c95589dedb)
(k 0xb1384f50519ed627abf495070c44c67a92a8f))))
(b 153
(b 101
(k 0xff3b446d9f1909d8e9ea7bb0411ea92ce3a278f25c9fa1ee8f274fd51ca48288ea74fd4bdfe92a3613a5987b541751e799326c8a323c212663697c2c4765e4bc54c752b47a4a23b2f43cb92a53af9)
(b 105
(k 0x252b925ce51e4d942c11ef72e65277899858b97cd0c4a50b3c9b27c838a64ab42d73230e20f28f274d9194b13492e498379631d2e4a30f7389e53220ab928c0d68f7c9aa519271d43d1928cccf5)
(b 97
(k 0x1e4a30f94e8c23cc8c38cb2172a31e53a58ccc999b211f1b49c3b9474316645947335883e6228b1dd7271166f5)
(k 0x38cc50f0f751845cf25cd0d5687ca4236865c95a58c2c5593a589722884698d191454687cccf5))))
(b 105
(k 0x2e446d197ea2ad94ed273a4f922211e459fb111bd7249a324bc0c23c513c9465c8539e4a32e539819d2ef)
(k 0x6106230ac50b1e4511033c8622c9625c9d228b6c388de4192e5c880b9c832e62a288f2858b913a98a2ad949d0333c97465b6f5254479065382cc2c9d09da165d1a686b17e8994cd0b22c8f275eaa1))))
(b 149
(b 97
(b 81
(k 0x8a9dc6d255334c5193ecd5)
(k 0x53d1544d19044ed7297ea5e819ee7da33472d67daa679a328b2b44ac8da9a5e8c9ee0e28b1dc735988b1652b2551b475b71114344d2f46e4a25a98d0d1b7e87da54f33de6701))
(k 0xef479751533c2e817686d528e8e223477cbf45ad4a28ea57ea5e4a99e12afd28d2f6da2446d2b2e87dc6d0d43d2b444949f6fd44daa0cf5288b114357f19e5393e5191f1b23295a55b679))
(b 101
(b 169
(b 95
(k 0xf6d51a4a30a9c762a9da625d4644ad478a8f671a649da625b94618c7b34932b3)
(k 0x1ab1d1e4ba52932265462a65d5fc9959a326d04cd1cb34388f22d728e9464e8a3c342eb29a3c550f4449dbe423b61b3c2cbb43))
(k 0x444ba8f1e489146438f63c8729d))
(b 77
(k 0x25711c39848b51d331e4252b918706172311046d28ea651cf29d08da569d445254cd31a98f22228ed0e764ad0358c18d4d131e68efd)
(k 0x593f4891ac651554b42c25715419ee599ca1297e8c583031e46d11121d1e5994641851a752f44501958f261)))))))⟩⟩,
⟨⟨(b 147
(b 141
(b 167
(b 180
(k 0x2e49f17495284592cc992045ca3a10eb920c9f1ed6d2db5d21822ce35920c4550e4f916b92eb14298f607bb6a3aaaaba4d9a49f23a8143c86a7)
(k 0x26b2d4bd0d41525474438b925c6b07782a7d3a5382d297869544ca3640ad29d4d58b29))
(b 161
(b 180
(k 0x1ce3ab307b9aa6d3f0714fa2a3d93259b146b28a4d87e38a7a29a2aa7)
(k 0x3dc545662a98a3611b98a4a37906c5544571d46b29d16fb4bced475352b41ec43a097292837acd6d4947b9a9164d6624bd314955b09))
(k 0xd547545131b2228ea2640911849463d83151134acc814c45158a7b2b4a38d84ab15192b51152c4a9032d78b5c2529f9036b8ca3e8a95296a1a8ea5e0b35ca2c871ec8120c4bd431d0ea9b88c0d0f)))
(b 101
(b 100
(k 0x3edde3291640a9d3137c75)
(b 154
(k 0x13f4ed1f29e8fd052f849da7d89798a026f098a2d3243966b9262ad)
(b 163
(k 0x9d3bc8aa3a475034554537a5e27a374137c7dae5012b51904d9d57a4093a43843bbd45294752054f11)
(b 82
(k 0x131849f687a074137d1546423aa28bd4e8cc444254ead)
(k 0x7325c7722c873e437d7a2e8ea5b9bc8ea1292884acd6d4a525184892dcde4593a80859af4b7988b329ca388840ce645af572692b40b5124e966889725694a222872054f13)))))
(b 105
(b 180
(k 0x9b1f8e2a704f8fdde6fa129146428aef46c8953c4c13384b5c7d46d0f539125ea0415d366294e5990e08753c75e229d3e29e2703)
(b 135
(k 0x13135d1b27c629daf90a99c4532cdc62fc24b91314cce23ed094cd153c49f40884c950f07d2e967374881c58afb5153542626ef07cc7438a7cb320652495f644e1303)
(k 0x8114e59a625b9bc43ae49b44cc527c2f5325390e59a6216c834f98a1724da648727cdf2cc873505d779f25e8752f45d316066b902518e27916698838a06bd5c8ae5393e89a32262ef40d8a8b)))
(b 93
(b 180
(k 0x9f389663d8d641b14891d427d669ea2aa7)
(k 0xa0a268ea6aed045b15321c53e404d14b91556cc4828de5b95a53a620d18acdc7b43e830909f154c54c4b925eb23153d4552f4c516213254560209f9ec548dc95094bc44d4e5c93f4117562cc5a2fb))
(k 0x1318a9c52543505445091539ba3692a863893e8123a25f0992a3e4fc0c4c5154256747d116b9ca979f313)))))
(b 141
(b 167
(b 112
(b 180
(k 0x3490c8b254929ec43adc7315c9f1d4509024592a878f68fa74219164f8f6a70ea9b)
(k 0x12a458f6c5555614f55109aae53b0927c0b639ae60a96936538f65b81a4ee87264b91cc7b172378b6398f69d3858b2924a96a6a4b51621d6e4d8ea24a713c4a11a53ae7))
(b 82
(k 0xb4b9ca72d3113cc5a5ce5396929e225b81c53b2979c1cc5125569ce04d64b8ba8a9e2274bbcb0aa2314a788a12569294753d275e715)
(k 0x7513b8abcc8127c152b9438ea4e835aa53e568754dc44ef0e74ea524fa2a849072a5e6a301dd3f2939d2544509839ae44d29494651de2a425117793699)))
(b 142
(b 179
(k 0x1a4c73bc12ef12862a7d9de3ecb31d49b41c95274d23bc752cc9d40888bc4ef3ed3741d1944d1c889368ac2ca8a5284a331f)
(k 0x14793c550b7889983a5e8da2ef3141849e608ad1e4e928e28fbede2ef))
(b 112
(b 187
(k 0x40a9c9d13427cba789c43d93ea12644c96e3d922408ae05f368de812454ed7)
(b 177
(k 0x2229fbc40aa539a52a222a74086944c3d07)
(b 182
(k 0x12743cd7174951b49953d3f274712b67da322548127475119b4a24efa3847607474acef49ce2f1)
(k 0x84c9c61a7e9ba4e9784dc44449025152a4dd1de30306f4eab2a2a4e81a6a84a2270b5c2752a4d92f164a91d48912a4493a53a051b41e8f0f))))
(k 0x106b761bbc2189a309124ea9ed742c45a1e0e23ec1c7dc3cc735c73bbe3e116c53844ddae898ee83a32618c1de5475850b78bce2aa3))))
(b 125
(b 102
(b 85
(k 0xeb35c629c231c54f10c56b93afb1d6ef)
(k 0x12721cc53ac3ce2a9f9369893a274bd3dd0920d3f3ac9b18a2fcc4e73d974e53bc8a9127097a539f2779ca7595a1e747354e13e4eb394ef629a40c538c549b6ba621c5d6549dea5))
(b 142
(k 0x37a9d151ec8725c631c4b908122d4ebd13a3d8d252a6ca90ef26d4e5c98a5293a4bb94629365c9023a92e549bee1)
(k 0xe37bd4471c24ef3b45a536e7070c75c69d91656ad284a7a3862af3137111520712ea1c9d1dc831d4815b9f65287da26929c28aa32714b9dedf)))
(b 143
(b 97
(b 99
(k 0x45483166a79c4f9)
(b 155
(k 0x13392a3abd3bd0327c61225132dce3)
(b 171
(k 0x25d0b3ccb3098c4e2aad9c67d9664b972b71ac1c70b2cd420f68344c652562ac50732c87b11522348a2388cabd)
(k 0x10ce23db146b020d42e33bc9162a26083718e2e15b8165c6a15e974a90c5389de1c6264d53c1bd424490e459462f837a84891b4792543b21d6e359024f85190645c54bd2cd8ac3))))
(b 101
(b 112
(b 85
(k 0x3daf431154ad384e30f6898ca189c69fb14788f6a70de1795a5190e298e69d)
(k 0xe23ed0c6d1445fcda2a49578899a560207b99a553a690f6438923087b0c54e3897a5b8ee328e63688ea62888de7b55c594e8a318c871bc4e98a7b27d2a5d))
(b 102
(k 0xa711d79a52316624ba12889ec9890e3ccef42d310e24192a4bc54f9629a4a911f77a6223eef4748fcc58a7895281)
(k 0xf394a12e33bc79a131556c799025c8de4393edf14e3d97a2f92e5c95a4493e106a8afcf31ec972e4ad27d02528a710178a2715205193bc25de2928f64fbed8ad5)))
(b 105
(k 0x6907129d02798f14fa225cb54a51331a6225293ea306943888a1c512f829cd28725491379724593eb3)
(k 0x4054e5d2044951f3acba40b54e50e213a6917ad53954f47c87881a9c9d1653f13a711ccba72a2ab3489f213a51cc4e30998e29fd54f94e912898621bd1d3b51953acd02e1))))
(b 135
(b 97
(k 0x13a99bce2a5e8a6b526c8903a9c4bd3162aef071a98da0ee714ea26f906944ce25a9c64d9dee5)
(b 112
(k 0x15143c7d454b90a78ebe531081c7ca74a9ca3aa2a05b3e98a3897475779c691102268b240c3bd16f127c4d244e223e913c52a2050f3bc910812dccc9f3eaa4bd)
(k 0x2229f44cca4a8a63ba665e9deb50f34c62a075839c4810f687a264ea664fa07155a9362041f5030f42d030f38a9de73bc43897a2f89a4d90e4f92b1f54a8c91)))
(k 0x50b5437ce26a9f2752443893a539064592a4d92e18ad53e4f31bd3125d42489ec3883d8de951c49b1e473225423a90f3947548acc0b548b7ce31c4e9809f23dd1d4c5ca992065a9f2409226a966c3)))))),
(b 91
(b 160
(b 147
(k 0xcf0f4d49dada32b7849011cc8134d62c73340c79ac24fb485173166e8ea02212c391898adcad2cc8ea9c5054e44c260a14eaea8b0945cbf87bbceb)
(b 167
(k 0x75b34b52ec0d6d184a6e87bbc2de128ba46c7)
(k 0x15f4dda2ef384d32d50f2024cdc297a8e849a2081d7e6e93ccd2f43ce151cd377986bb023d46bd294b32fcc3344bb809de8696a81b7ceb05fa2ebd0bb7996e5eb34eb709a65a9a30b)))
(b 178
(b 161
(b 182
(k 0x1213749148d692f50f1f6c506e9bcad5861290a9ceb)
(b 152
(k 0x5ba652143cf90bb4796a8bb745a916eb)
(k 0x6ecf44de0a5ea4e80a1ebb1aca7424345ba5ea2e80a1e629f6aabe4eb090c16b298a1e2790f8496211f21aa884aecb14892e2427297f59474569ba91c2497539d6db)))
(b 167
(k 0x121829d70313b4056e1329698a51c05092c5ca5d84ea1f093151d6db1c2f676999212ee3a2d2c51bc9f13b9fc855b2cdee1b65e977511b72134494966b92b612dd)
(k 0x69b5ce743cc32ccbd45cd137cfb404db1a62630b40c2f65a4b4b16da1e9ba662b291972b71fc93295192d5bf01639666e9eee50db829525abad15)))
(b 166
(b 167
(b 176
(k 0xbd43c485a253c8c3bda256a43050a8a64de2ba92439665db8cf313a5a90a284b76895a5d5034bc85525332b4f35d986dd)
(b 188
(k 0x4eaf25ec14f348d0f1ba689c25ba468798d010c72ed1e8197e7296a91a1e809d45e9a28199a72a4648e0299105709ba20ae1344d738d1ec5)
(k 0xb5a8ad2dd08729946a89ba81bcc3761f39525052d299a2e13af33158e5a97616edd4e5055d4cd35ceb29c5ebcc53f4ec6b1616246e5344bb3ce0729)))
(k 0x2c5af033ace11056e962779d65e9ca3bdc3331de81a52689c280aec2ed052f5ba49cf3708265312e6132f385a25494a8ba02879627596a63868962e1334a905f7993217b094451e80b1daf0b))
(b 167
(b 176
(k 0x1712ec2d5ba638bb8192f67090a2e97af5ba6b96225e856396a6199a54d0c5f91e2f94e5692e338b8a3ce743a52336b709d6e98ebd2c4bf37847af56699)
(k 0x15170c743958e66bec2e62a80a522f4dd2ee3af33bc8a92e9393b35cdb334e13957223cc52d4bb59c993963b2114a5a99a759a2e7))
(k 0x2e24937cbd32d151e1263a4287a02ef40d3d4a40e150af5325496a589d668c2c09f9bb344de2a90b44c7779c294a161a333809f6bb12a80827563274c45ca124794f01639a26199a759badb)))))
(b 103
(b 141
(k 0x45cbb3bd153d427ef3809ae628b772a0a6ec2c429726e9861e7094fca746e0258a1626471404a742cef07184a163f936f372b547284de426ec34fb425de53a168ca027485398aef1ed0b255dadb)
(b 149
(b 166
(k 0x4e99a619d6d52ec43ccd82c2c54c3f5da1e918a9aed3a42a76759ca4248323ce73bd86f9)
(b 154
(k 0x212ef3cd0b087aecef3693a61a2a8b92e17687264e525e12f9)
(k 0x19adb3ac2ee1e9b9d68b99a26f094948f27db6ef06da049d5e96a61976f9085af4c37985e93ab930df2599b65d80f3216daf4c72edde5a9d6d5)))
(b 125
(k 0x13af543c3ddc662a7691be4ed2f442e1292c045ca1a4050d3dc972c5233cdf277a326f8232998097232a2e859debd3ccb525c4e98ab16ab94bb)
(b 161
(b 147
(k 0x5cb34414812ee4211e9129e12bd1415da1e9190f4164a31411f7990a8284af484aecb19bc342ed7a424b12fcbb3148f9bbb4eb)
(k 0xd5264a90bb869ee71b44c339438d2329d32428e25182f5527aa05237c83a962f329d230425172f48a02bd43cad6ab34eb))
(k 0x7cb8cd13acf72a4a130ccd35c090c3602db3dca15e96a61871be43560a459c6a910b7694e13ae348ca92f5f251ad491669d6f5)))))
(b 154
(b 147
(k 0x3d4173252c5f7035151942d173951d1475d813b37b5a068599ab92c5f272c25313b431b09639ea4b9a26696301)
(b 131
(k 0x20282a12ef02457ab129cdd84c54d7395290b18496a5ca46738b12f4b97094230ca981894b84ef1ad0342576f9)
(k 0x1095d9c2f935cb1344374d7345f29d0f911e23d3384a62d177a16638bd2c5ae4ec041670935d1577b0c203031070b4a58e599ae68986589dee5)))
(b 166
(b 167
(k 0x61bbccd29cc531c29d9a61c8c2d29d4252982a46638f67981d66e8b9e4972d4e172af429e4eaf65e5a98e729a2369dedd)
(k 0x2f4d730ce5375170b16997670a2f294042069d3bdae20a8ba462c4f334d2345e6eef274d74059a619ea334c348cdd31ca7079a9d8e5896a6ea9270af5cad50f36b97a05ecdd7653972dd35d9b0b))
(b 160
(b 199
(k 0x2dc1eabf2051737af5b65a8daef274245b66ba06b130c2127aa16c76da02d31767994e5a84252281962ef5eb34e7)
(k 0x17a79c24f50b17995a53c0484be4e742c41509779a67c9ea85877af42f6027c8ef34db66b9143bdb67ca174f1de699ae7c9d6b6691f2619ae212ef66909384f942d7a106bd4048cb4ccd2c5b67b))
(b 142
(b 131
(k 0x172bd40cd73e4db404fb2ec176898294e147092ed15404ad48d1729de628ca73cc538be47953091bcb12e57aef)
(k 0x1c2b945cb13bd011015193a3cd625395a59986d72127aa027d9052ecdd31c29d7e47a2e0de9123c4dcdea72e612bd77b6c589de639ba3cd0940c91274b32e4f942cb12d4dd3857ae5))
(b 199
(b 161
(k 0x17ae50e590872c85415e9ae689a6588b70b7485413791e4baf4ad2c612db2e4484b91bd7a6e81be12bd539be43b34e7)
(k 0x1216db1e02e508313ab91fcad2a4c56396266be417b513e52e5c9f6599525a976619ae739a6f5))
(k 0x1dedb3e4cd374d327501344e70b13bd8a5397a6eb9436cf5729ae8a9be82a06243012e5093751d7c8a8a667c9be5394c545b66f9ad092471577c9436d05779ca7c99a3e5ba5c94e9f))))))))⟩,
⟨(b 113
(b 149
(k 0x1ef0d9990ac342c4293a61a4697a1e84a1670a2e779d6d5014d5b21698a113e479424538cb3424c7133478a659aa5860a339354f339c7f2b4b927cb34ebe4df)
(b 141
(b 167
(b 179
(k 0x315e7294e423d3a5bc84e70d54e98a6b4242d96eab)
(k 0x1da5baac79a069996e35a729d1aa4e83dab48f485155bac25993e3f8839046940d8b3708a4e862d5c1ed6e53c8453b1caa18a53354d615b553cc6315a7688ab73555723))
(k 0x51d17384c317670c3c8f214b31770142c1e6c52dc933b5768587dc3c43d4e358ee6195a49912f36ac1c839e69b8b7274852c4a7949238592123c9f43c4994e9195b1c55a22d234ebcdaae5))
(b 112
k0
(b 131
(b 159
(k 0x2a4f342d294549f4c411f0d84aaa4f90b9886776aac45952478fe4f8f33b4f94353adf1e64f91e98972388ce127355689f1dc672e48f3e53ad5)
(k 0x3cd3abb2150b29cdf0f38b9be47a6e48843d4ed54298638c8395a3badc17e6e878aa0aa8983a4c9f5dbbc1db272249d0ef31cdce55d84ea6ef36fb842dd527693e3f986968a93b5c64e9e6f9))
(k 0x62a152302ab16463391e42adcb110a94a167ca9c23df2429aa339ce988fe6fa74c3)))))
(b 117
(b 155
(b 89
(k 0xf3424cd0aa70a0a77c9d0305534de64e9b7073a44a5ee798be748b6b1)
(k 0x47a7cb32b412338c2de670a6e8782ade6d142507779f2930523094648ab62b50d414f377a1e9d9c2b7156388f21e64d34cc7858b9c2d2f48cdb778f770b14998e29d))
(b 147
(b 161
(k 0x15b0932a4e499a305054b368292a6643cd10ed5690e86a62998df3784adc2bed1a091e41a4620e6e93a1e4cdf274b14bf)
(b 167
(k 0x2a49b8922428f2e55291adc7913b8497211e519095a4fb8c40d52409a69593ac5)
(k 0x212b91bc9f3157537c18ea95b93a20ecd23282a5f2738d126f82a612b72744bca98497e5893a89314c787bb42c6666693a15333274c550e4e2ac9d1235ba0a62a260e63ba501)))
(b 135
(b 161
(k 0x4cc2b6ca9e9664fa2a1344ce42a2a7298a7a8a90e6147b8c568de9289bb34871c44d479e67c88f284b328d0d21d233e612b7222a08e348e4a13f38906610fb373e666c5)
(k 0x10b314f324d3b2bea7a1299b8c0a55262c8d2b))
(b 141
(k 0x1c4b143d09839d2890b781a1e10e7088a8940de67d9d242b34c72ad0126e9d98a7992691a163ca1ef9)
(k 0x76a8e4991271a6e858e37b84dd3ebf20485285e64244c60e9ba1305212f33e5230839551e1472aa3c872246b5488f4fb8c2b4ca8390e51890c3c8942d5f55cf948c28ca93290b3747adddecd)))))
(b 125
(b 111
(k 0x27a8ca91e4e30817c9de2b9ae216f969a2e106a3135cac5043e42816d9e688a2e0f345a22f942da68082acd30f72a9c849ae3c9ca38a2269a6a6fa240e2896a8629f72b3b4f96d9be9d)
(b 107
(k 0x3985952afbe49198aada16e53bd0f077cdd23479f23e4b725d0b1e517244852a58adb)
(b 114
(b 147
(k 0x11514c7b19c869f207c7f19dda8f055919023290aa124c2133b4051e3f9ca7d92377912a311e7caa40ca5b214899587cae552488aa9d)
(k 0xf242a16a30729e5465090a4eb5d152a4c301e642dd479e669880a14d3123479e4ef519425490156d23374d310ea93153af9))
(k 0x45dbaf9414e34250f224a10e58b9ba54842ba4f956c95a0a819f6a9225b69d))))
(b 141
(b 107
(k 0xf939523123389e70b1ca599e41adf2598a6a924c6b9622a856a44f9125238586b9855b4cd034dcf20d6438f2f954adc2ccb742e2e394ad5880a6632c5e70b3ecb3395ae89)
(b 111
(k 0x3958a7136c7d96e7993ad73547d06dcedcb0f0d25b952268c238887964811c4a96293af90db819ca879c28a9d279a1689)
(k 0x1217ca3d52448e23da2ab742cd528c41d6e7c8f21da74c0c693752b1e4f959b0ce5)))
(b 149
(b 123
(k 0x11ea11a471204db2244791240a3ea3274539029d93611f0927c9b274813c909454d50eb189033336d12314e71fc4cdee77a3c5f0299cd0e37a2552b3)
(b 131
(k 0x3acdb37ce12151f035c250d4a51f414e347a7a22ef3434e96f88b9ee8f212f32b49d11eeb6aaa420e891a5b670a3e2130b37cdb509de0ad77b6c8521c3fa8c47caa0e92ac2d0e81a3d52b7)
(b 105
(k 0x77a128a8ba6f8ef4cd3137d1eb71b610e8fbccf9435036fa122131f37ce7314104d662be4db47ae4379422d8ae2f8fa3991e2068f1cd0e39ceb3dd035158ab3)
(k 0xc54793a6dae40f6f928cca799be0fea31ecdf4093a0a7be642c53853147adc8fa16809117c8ee5ca064d9be7387ca050b4bddeb3))))
(b 153
(b 131
(k 0x47d02549de5fb7ca128cad266749468f9428a93a07721d3a5494672bcdbeb7)
(k 0x72a744d2dcc529c1e70b728b218a8e890714e8b3449c6878be35885947534454e81059a2a85aa4717793a6b89d23cad3dd032e4539de269eeb3509cad1))
(b 161
(b 123
(k 0xdb284a32c4f92246d8893456635a3e8a946a9)
(b 131
(k 0x2e4a72b49322cd11d62247f47a22459a26d90a48c10f237ca3d0b36d7e5195a37c532acad4248728c3acd2109022470b36cc21472acc4ed47d233e46288a3d6ea9)
(b 89
k0
(b 135
(b 105
(k 0xa728cf94240a30b3e56e62a3c29d1e5b9d60eb85ade126fa7e7caac2168f5b85b4fd8a3f9414450942d15539f22670975a46b3)
(k 0x1cd8aab4550937c29e121568162a82499e65c884a3cf32675f504849027c95679c8d6ea1))
(k 0x36c8118442462eb)))))
(k 0x18a3c59972ad9be099b155647d7c9d172eb7cb44bf354b130c242f92dcad3459a5998a6196215ab730dd6db)))))))),
(b 131
(b 97
(b 149
(b 99
(k 0x3590e338963b9062186938d16b91ec930832c8da34922398f6478ee3cce310cdb404ca9f)
(k 0x8321c6b24c24e0635a3c7d087799262fa32a30ca198f63dce522a3e3a91a1d37947ca336d1584ab410dee23cf74a494b94e3359e68197e9f))
(b 161
(k 0x9f24c5aa123abcc2fcb59b8f62c6960f7413ce1247a0a8faf45a9724fa2a5f81d53f2139d1ee3)
(k 0x266e342d23081c25c68c926769d291b6c893cc1470ea74897193631844a42a323c47ae49b5e85ead6160fb4eb8d29504e71ac9346606e5)))
(b 73
(b 149
(k 0x1213da2a3e9aa4251a9eab42464a3997e72a9e3aa36a5a7c799ce7aa963090e3eaa42427b1f4875b93e0cb2b2452946cf382931484f313e819951139d291ed169d)
(b 165
(b 99
(k 0x27c2dcf64f91eb505b9ec8f5a93f6b1db5b1f279ab297a82458acbe60b2b0de4bd314844fa2e1e3ea321f2b727c8b798e94560b4b)
(k 0x930ab49c3cf32d422d3e49922751f422cea5596a22d3e3e93689))
(k 0x2529349429ef9479127da121599093ef9404fb4eb6cf3075849a279a5276a828ca6e87c0d0b2f446dc65e94b08f4f8f343a1b1b4e95ae5)))
(b 91
(b 161
(b 174
(k 0x24c448ea35a7cb73b49b2b531112569264d9567122ae3)
(k 0x12f3b4f912184936bd1ac47a6a848185568f4256e359125ec3c2b6291564228c9f4ae5edd07145a128f9ca5fbcc559da97a7a79a2a0ea9f2dd2f26e42e3))
(k 0xf92a47cc2d2f4155b4ecb5224979e6828f356d2f184551f5121e705486162b6f73a5053cc7d54b74ed))
(b 161
(k 0x7e398bea308b44a7cad0912254655927091373ea0a71845a0ab955845a253e8f116829c63d89bac4832dcf922d462427b1150538d2611545a7af33e4931aa8ac153eb5)
(b 113
(k 0x9f04f91d1622cad4140aa7e2a7689322cb92b48f11579a0a9f7cbd4b1)
(k 0x13e4792a2c9460deb736cdd1140e5ea45a7e949653a58cacab0e336d3a8495a559627c84fa74dd4c4e73cd412b50924c6c27d7e5188b27cbf1f55b28dea769568d96289))))))
(b 149
(b 91
(b 161
(k 0x49480ad5055056b4242031f92848616a52651e42c995a899c84f984830accb52dcb924c9b97af490a166f899415214be66a0ab695a2a27f3d4cd2f29eb9933214552b56d1e16e9ba64f94ae12d1)
(b 171
(k 0x2f4413944be4a9f886c85194fc9972c2c4927414c7d2644ec84b99ea2a999beb5062a42e58ca2a889bee1)
(b 166
(b 167
(k 0x13339c996650b4acf309aae533b5c24e109fad48a4d92f99ac69a893b852bb4a9f290479aea6918f651a0650d791ed2f28cbd70a6608b2f54e5721)
(k 0x12908f97a56819a299294b53947d2d62b6e513f4542c9b9495a88a570505ab54a323eb62a68f2f4d12a52b94c8490827566e540d211ae5285a22e1))
(b 156
(k 0x16a72a173d3a4d10b74c9125496a529a3214ac47932243231ad6a92a66958e54f53349616f9)
(k 0x265313cce542cb538d1d3842d5e686a42479bea4a229285e5c7213152d524df4463af90894ccb9484e3395321735306ba994355d214ced687aa454d72a7a5e99a1ea4ad497aa6a4cadf309)))))
(b 116
(b 103
(b 97
(k 0xdb251a4851d419dc634a0c348527729e56d0b7296a6d89b99525809de6b)
(k 0x809de8f1293b9364050e3dd014a51e77c148309d4954b548a7c852585a12b5a5608336d3c65274855a8153aac851e849b5def9))
(b 97
(k 0x214612dc6540c6b1f25f8e93e509329cadb01a516b33297e3baf40d69f5548b118ee2d47736d220d2bd3cc27d6a92be4db948396076727c8336c9593e611dc5aca635ab6958ee80aa7252d4ca9d)
(k 0x21e36a029f36cbd07c9454faa90e1ca7cbdc8739cf394a0210f2522d0f1dcb556ce132a743e56a56922599528497a4a84fba4a93e5b614f7c9a4a9a4e32b16a7ad55b46c594053a75)))
(b 86
(b 103
(k 0x5a93c3f23c6905ac54f3445192760273a128b0e580a1277a426291e4ea649098a47872cdce3275ce14f2bc85117793ef9)
(k 0x7c97a3ea02b513e9d36c3e56a5e952729b66916e2e8e3071bbd6a519f57a4a83d50938d7ab528e028f93e425b609f4a9c72927a90a13015051d4c4e77287727ca936d3a99))
(b 147
k0
(b 156
(k 0x3497a9d24ce5214ad26c953447507d5197a4e8a3d2d5b3950b4acd22e83be028b1f4693952b15377a167293af952854dde7d22c8f52d331259092199a12a5c0459a8e80a744069652a06b5b953265)
(k 0x849525b95a3d8da5fa649f))))))
(b 147
(b 116
(k 0x82a24a52640eb095bbe4e3129829ca74905315f6848fb71c6c3e6127d888cb5414a521628b8c2521505c703)
(k 0x3e52109d3dc0489474719121d41d3194f8de949c69d424ad0fa4c8e6449cac58dac4f5))
(b 135
(b 161
(b 91
(k 0x20a612f4e318a7197b251d24fd213b537629267c97a9a89f9f238c85c68f1157991e3a8d67c897a4aad4752b504ed485c709)
(k 0xb52e461494b14243e9268296e5e9e6718f98484fc84b7455053e4bd24c27d627ca2ae35a9d5331c68496e1ed065887d2c56a2034b3cd0910980a4a90b8cca99))
(k 0xb93ea1e589571b1950924a81a1295a668d))
(b 153
(k 0x1f241bbc693949d0e23493a5f98a0de9d5053138d32b10ee1984ebe4e9348ae71ae4479365994628ce22d9c60c5779c647a656a1217cbdd013a412962d3df274ae53a8d)
(k 0xb73bc2dcbd4249d3bce34ca0c5b))))))⟩⟩⟩,
⟨⟨⟨(b 113
(b 154
(b 97
(k 0x48dca42962a3c142ece590a4f03094a0d3e478fe73be427d164889322576486470722a93a46479cf01)
(b 196
(k 0x879d4ab46ce53dcef02e516758ac049308b879420eb1547a427296214587a42754553e3fc14fb)
(k 0xf982d0c3d87cb0cbb2c42054e3d5234fa523fa183fa84c7213ec13efb83a1e4782dc162a81822d72ab0f77a916aca4643d037096248a9c1ed16a39222a6831148f1eca2a2d7670a7e4275)))
(b 159
(k 0x41cf746d2d40cd518c7f4149695a3fa0aed04fc161e769023d91b3114e5c9be479063d8c65196e568fe234ab2c4a320408647458f60eaa33fa7e6315)
(b 114
(b 79
(b 199
(k 0x23446aec6d1e4c348d012447d38488a8cb13ec5b1fc91a0e809f6064fea7)
(b 179
(k 0x1114c4ed2c42464590a22769c294a635b3d445642989ea7391b25)
(k 0x7f23451bed3108f558fa4896253c1c76a9292a4298a2b051ec7ca925595a5392129d492ba622b5154350729d1a22b213ecf74c4f723)))
(k 0x8531c3cb1225231623fcdc26337518a25691e53921769427b11131a1a76887a16621547d1445b20c913b4e783a4c87888a9cab18e0e70923435f29b84b60f350ad9b888c2e1e451c5da8d))
(b 104
(b 189
(k 0xda8b24c911e47d9ec36a647f204264ad1e48a2d9228d0fb6193727c7928c9188a02568fe22c831fc7d8aa7b2349116c459062da7e4275)
(k 0x1113abbcfb4547f264932b2a2a2a9f04fc45213a91e5b20e27c8d03acbdeea2bbc23ef2869ab159085b02dd6cea4fbbc3aa34471fe2225f21445413d5db0f))
(b 174
(k 0x1328b05545ab48d1fc57083a2daa252bb1e491384ad3a9329f0acca53e769de90856cb45343c7f235373bcbc93e47a2694ba66293)
(k 0x533a48385da7df270c448324a29b9c1ea7f3bc8d45cc4235ce989eaed))))))
(b 114
(b 85
(b 111
(k 0x43e2281a0b151129bbeceb206db1033dd0f909f673a62e310f9a9c6a0a0a88946ef)
(b 107
(k 0x1de4ad9c414ea7691a6dcdd2329c3be268fa06d11daeb0c63c91a349def9)
(k 0xfa9544cef1f67791af9384a70709fc95b39b63ca463a876c3c75a3887c84fb37d113b5f244929225114c4f723e7d9ee7cc84ed68a84eb)))
(b 141
(b 91
(k 0x77bde1e8a9d4829da9543477c1c2edde3c9c2f9)
(k 0x127444ed3e5073bc4961e9893747e2a749da7b0b151a52769ce889f2870f94464620adb87a1a46e0e224693c41beb25cca49115c7b26e949223dcc62a29cab3c4c3245de75))
(b 155
(k 0x282b12ec38c7b5887728d7649c84df)
(b 120
(k 0x2424bac48f24c9521c8d38410f31558de909da7092a53a44dd1c2498de7c9624283c9bc7f385230e198a5276a3ceaa1)
(b 101
(k 0xe34c4ed12a769ec853e470a0a989127b9f20e18fc3dda8d2b6929e22e9ee3d8b0c84893ddc675)
(k 0x1860e2e841527311d4873b5127caac950a242912568f2488fa4a9461550e1a4db114571ecf13dd3713730a0a3ebbc82b8cea10ef91f4534c40a71f5c9da73ab4308d24490e3c9f2ab468debb))))))
(b 111
(b 154
(b 120
(k 0x3e50f9494e35a7c894e40a6b93dcea778d6939ca7da3731)
(b 155
(k 0x9890645ae532fb4a4970a8a65f6133059491b41d033aa7ca70819ee964b94e0e3033ed071478289f1be06993a87541c7b44d1321)
(k 0x27c1be423d8ea2ba62438731ed2e116535c83da65312444a536359cc574f94e2e4971ec8a8f69f39d0325)))
(b 159
(k 0x754d912bf11538a0479)
(k 0x3f2046f07e378c61ca8b4966256a5c572fc5c8e546cea5f8de9b089299168a8ad1bd36092db284794f877b548f916db27d02484914441d4d2439227ba0ed32841def188a6a949da70a061ea7)))
(b 117
(b 154
(b 100
(k 0x35bbe8a4dc1482c551b0395ee989ad6909b72d151582ca41331b40cf935912fb12972898a4d1e3d8e623c83103479ee419cc4710c5b1eceb21)
(k 0xc64c8ea44a3c8739c22c9b24cf94097e3dc0d34f1d4c32122c890a9bbe0a80cc48747aace5))
(b 149
(b 155
(k 0x9b82cc4f71ac7b090a361a236db41c8d12b312148982a7ca3)
(k 0xe745932a310519972378839ac7540d0d132859df1f3290e9f15a4f91a0ea5727c81a4e42297254b50324d322349893625a731ac8a458b69f82a3c8aa4247c991d60abf))
(b 94
(b 174
(k 0xed479425b0e92da7d212b49b13650a42569de6f014cd247b9696878779ad1f3a48f3d53e1034b5594331)
(k 0x470d23a912379424a9311bd1f3b45b46a3c20e1a4dafc4a62273b4c27df2519364aa6281))
(k 0x47c94e5234bf2849b01bcea6a9334b35847458d54a48f2da2a9f))))
(b 116
(k 0x8134c2a93e0a28f45922898d23091a43902893e44584c5cb0108b2b60adb48c1d536568e23f90a46a45ba55823d169f0d655a44e1215c699)
(b 120
(b 107
(k 0x44bac7527c20315989f6e32b427d124c9daa09f616c7b4150f9095aa7)
(k 0x4dcc4892844150740d32dd43c0eb154a91a349c6869da1071548c9338c454ea7694d427d83fc04fb46d1342d033bd0743541037c84a7050f93ee0a4fb8ced4ca9ceb))
(k 0x4fa643be622d9ce75a4c132791d5a6a7))))))),
(b 119
(b 101
(b 82
(b 141
(k 0x2b4a322cbb274709aa2a2e1515766ca2a85c3cc30ed183113fd29779ea8c9f71f0f351a227f9164b986f9)
(k 0x22d86ef3ac9d13a7a8f27691661b5c3e6228c8106ad879249710f419b47923c7c98e2ecf93692e60a763ae1))
(b 154
(k 0x6bc2cd52752f45cf530ceb3e4b3)
(b 73
(k 0xe1519829d3753b0ef259ba75cbd0b2ec3558e60a5e7c9461f25ddb423c8bbb93b5b709af0f176539de126a92b48328c518da2aa5e95a2da66b9d71f1da979aa3bcd37c9d6c3)
(k 0xa361b4ce135c1de9353847b0df26c9ea1171f2ccc125cf90bea3355a614ea32cdae21eb33e47725c8b70c94eb))))
(b 105
(b 141
(k 0xc102ac75262b9834945d0f0456d9766a9f208f5cbe652518f543cf928e7f3708b83946609f20deef3e5296da2a6ac944e877d1cf94a5b651a4e252f9116a33752b8f860cf4a336c23eda51be61e69)
(b 161
(k 0x38cdef940d1520425d026eb0424e1e61a3ebb35422d764992e8188b3484754e7919502db)
(b 116
(k 0x2060b9a4db454f91fc24e697c9026a9d6719b68f0d17c8fa729b670a8c97)
(k 0x40cdd3e4e13d50f354c32ecc7182539866e91663a160f293519d67cb9cdb13f4998227e934548b445191a443cd2a7475b67592ed9))))
(b 99
(b 141
(k 0x1f68b204ad24c1964aa33045713f6c8de1942115d1670902949f2b30651bd66609461df6b35515304ff4582e65287acca3255f2691f208b9ebbce121ef911d76b65155998e11f1db1c9522d467b)
(k 0x16a713d4ef0d93286f65cc37792a7b9ce93aecd7344810ef5d946c7))
(b 102
(k 0xf6832e45c8879a5a62c9ba7a8e21e8a295116793841c4b35c9ea739de42c7d31cbb0978f4ca8b1e4879aee169a2497)
(k 0x27b4c7b1fc6d344b5204790bb7785dbd4e131db273836dea590db3291d3da05a60f6d34b8379b27c833879fe34b4ce52d4c73452aad23c0ef4bb74d940877b44d92557670986a7)))))
(b 123
(b 101
(k 0x2a4d33be4ebb45ceb35c4bc8f649525c9465b9d68a9ae699c6f9)
(b 105
(b 116
(k 0x1276ea2cdb3bc1668b729de479aa758ef6dc14799ce5aa76268fa24a8f1f5de11703244dd102489171139ccaf9)
(k 0x1769323cd51663e94624ca31bdf276b9cdb0399bc7940d664f8499e46522cdb47d075d946ef))
(b 113
(k 0x173074faec4fbe41227d5cb6cb3)
(b 117
(k 0x224cab320c20dca6e912699daa324c408832e4dd36cf734ced44a7c38cdd41840d22e7225a21944bcca49c4190e49cccfa8da2a0569f1ec6f44b449d779b6a7)
(k 0x7d146077be5b68a9ba479aa9f4899240851bbd3ab929c0ee2cbe50314461204894e9ba3e94e3c8d7374d122422cb2518fa0ded11954e3dbbd22b3)))))
(b 135
(b 117
(b 116
(k 0xd329438694152545516a90fa389124192aa324420672ca5168a8c29f)
(b 161
(k 0x1be3a4491649ab4b321c3290663a8c4ad1632952389229f052666878890d1f54594a4e74a2a92886d6427d0671cf525878949bc792a441a041ee8a9793e40a265620c5461adb21a76c3d014be3aa7)
(k 0x1e6914ace93ec38d223ea9ca31265193ef70e37698e3890e44907519263c8ed22d5204a9ed66654dc551c4495d287bec44a1e5490238a070707d6e9e68d92a44b8d4ee7)))
(b 105
(b 116
(b 167
(k 0x9dc5413b81a3ca3329ee7794f3bd3b48c452729259a4ae70a31acd2102358df514564a1ac7d36d052053f29)
(k 0x1cb0531c728e24a50b7080ac3dadc7d8ea311b3ea064a8e26e8ae375c2b309da2e7adb))
(k 0x206b31ca81b04ff43c79be410f929c6a724a71be495598474fb3d3b458d0248a3681a66f960b9cc736c14e6ea063e9e47138c1c68f399bd6608b879473d1bce94748e8df0512587be582ef))
(k 0x1a5f2a31031c5ce1c5035c9ae40d0f244a312945ae5deb32dc20c9d5686920c913dce751a16c737489)))
(b 143
(k 0xb98aa8c1ed667da6271a84ef364d5304a71de8a91d34cb922c4a5f2ef305666a9b253a741f6b9285464e9aa719153e55a53b1cdb)
(b 147
(b 113
(k 0x14e9d25c7937491414474979ba8e54a2e13e831e53aef1053292a13b29444917cae41947d7c9728ba0e95832be52a8c9ead9)
(k 0x10f2750136440dca549ea83854946ef364b941cfa6520a80a3679a2a6ea1e46da681a3a08cc3c2e37b94a9bb5b295))
(b 99
(b 125
(k 0x49dce7797280aec77bacd3454445727ba3a509ce7188eb24ad4addef9)
(k 0xef459528392a5a97251877994b9254d95d80f71d5a94eef53d6334c6505b1bdde43c6f1eda640916b34ac9528c2cd160d2ef34e52799ce71ae5f2c9))
(k 0x98b64a929cc7284ad2d45b97207ab939ca91bc6529cd972b24d3)))))))⟩,
⟨(b 90
(b 161
(b 77
(k 0x788f7170f62e872648ea8f38c6911fa5a0a8b9f28687b83a36d3105229e229c4546ceae5)
(k 0x47d4659b4d3314929566791748f0ca0b69f478d2998f691059b949a518ba166a7174ca194451351ea905d1ed1e51a6669a843948734d1738c832694299))
(b 155
(b 105
(k 0x16687365191c440c9a879ba1b67538c4cfb38c20b4f7e9f67fa0e899e2719053fce331)
(k 0x1667d8726da1e69204fd226989c68083dc05f67941c0f6718396671b240e5f60eb053f5b69a90e2264d23d66252831ddc61ff313ece341ce299))
(b 141
(k 0xa11a4fb3f5330f11f4d2839430f264c909bcee2a908c68d9fa59838c6df6f9)
(b 169
(k 0x454b9254ff20ef946d0f0656d9fe3e9464c8f629a2a50895374a138d3741e1f31)
(b 92
(k 0x284713741d6a143c8a3ec5d40c816e8ea7911340b245994207b7dc4d31389b6990a13753e8181962b311c5e22b88d9f5031c43ec8a98b7626a9)
(k 0x511c46925499192818e24a9f28d8f94ca1e0a65cc0d31485334551b3e4d943d53172848d9b21c606419f646d036ea0e20e7d3761e0e4a92cc7138d17152d9265f281))))))
(b 81
(b 155
(k 0xfb42a7ca72cc8f12a5994e3da628991e4a4fb1ecdb3548f4fb742ac714391ea9027deec98b9de7fa0299a363da2644c713ed010834fbbcb3a5883255fa99)
(b 92
(k 0x13e3d8e26c8de94a2640c5425532398f6b30dd7e89520606db1564aa0680880914816ebec26e9981a1e6e9e240c3dcf16e8e245264e6a906e9153e3789a64a963aa3e879faef)
(b 169
(k 0xfa9f0831ed3e52922dd20499047dde9f204f687a844c966374653fcf695)
(k 0x206ab284dd0de429ab0f06db753e1d6ab27d524c8a74a887a449f19483284dd40ccc2a481558b34a93e3e8ca508e32a61e12ab338ca907b4f94efb405ba055a1ce6a91ec83285df17))))
(b 171
(k 0x3f41bd1e32bbc85154e31a4375de0b387a54a10f6ef7ea45073942ad1e7c9428b8727d9c620cef254e31ec777296699)
(b 180
(b 105
(b 78
(k 0x1c56607a44388fa4ca8c47cfa3ba7c131ab8ba65219662a93238a3c226e523c9a9984d3891b4dc771a50f1138b9355687)
(b 102
(k 0x266508ca388ae810694089a538ae226e53894287264114da388dd27c5740a3c95)
(k 0x389257255913219b27f8a6872440edee89a620e24511b40c4c3e009b28f0dc10e7d375aa538e24a9223b86e184a544c810dc452b25c9e22281a0657ea7cf17b9b24315d1e6b)))
(b 97
(k 0x23c8f956728f620c4d25533266ab40e0e551dc08326a7c77729b2db0fd20c7b1cd3eef0739dce64aacc83946418813d9662cce6778ee1848307c5744d1e71)
(b 129
(k 0x388f641a54ef1dc3d9f641a2a77a7ca52cc32842944717290f394713dcdd409dea30633a90620e55409b23d9661ece28f)
(b 93
(k 0x4fc3c3e486399a6389a40d2951ec73599f6389056dc6d07097a66879150721bbc3bdb60d2955984c61e953bcf6fd)
(k 0xef29c1ed66429b6952942968329dde3492a71051bedba7c9663884923c3dacca31c52a83956811e22971f3c46943c550c6fd8a88323c7b7d845cc27b063788da3da3ddea1)))))
(b 198
(b 54
(k 0x4fc54a71ec2660e7e83dcc62aa88a66a8c6719534113ce701a61e7b4a9524c94eb308abf6627fa727685d5fe74cc6828f)
(b 63
(k 0x15699254a12a45729c651ec0e3077c9fe87b4c3e60e819294c5927b84c6266323e83a1e5b54a3c2cd2a728fa6e93273942fd)
(k 0x1c4349ba952aca727c2628f2de8227a667b9ce9114e5293ec9072a0c8f5b8ee4f9669904ce26614789f23d313592214189a3c9f2d9cea9)))
(b 207
(b 54
(k 0x7ea54dd1c4a529c8f03d9b51e38a84718e2479de59b244f91e1ece34a942262c938966991053b47bc851e53a1a8c966439fea9)
(k 0xef204a128c8f07b4090e4191e4f9c6539de52b241c44d729de7e826c1d1f40d2a50a6429d0e4f9020e28128465255461f72143c41d3e87ca4a7c4d1ea9))
(b 105
(k 0x1cc9529c990ab4163225b1343d334550320477bf65273a1c2268fa6efb43ebe4cd053f51f4de52103134552147e768f)
(k 0x389424f9faef2550f3744c4d3285fa8108f5387d4f8ee52851be50f41c71408a5c1d1f40d0f4ab244cd56082831b47b1c5ca508831c50220e7cced3747c7b0c983a2b333f52a99)))))))),
(b 141
(b 167
(b 149
(k 0x5d54ae4c31e4147212e501318215e6e5274a91f4512cc8da1885535152ce1a20272a158ab525c81)
(b 124
(k 0x934b274c34dcc748c290b196a167dab663a46690d6388fa6daa47291a4066ead846aee4623c713d4772cc2160e909f6919053ab5)
(b 164
(k 0x146b5126519363f8c65cd55231ed150b55b8a25c9624e97663952184792dc7f0853f926b52a41fd6a4d8f254a747f4303955976308ab3c9528712384a7696a365aa42b2952ed)
(k 0x45ad4c31fc972b4811a4c70b37381fc34ed908fe888b936ca94448d2cc7f2b4e79b81c48121d570b52cb91f4cd08d31956b52a646b7))))
(b 147
(k 0x8dcc505484225214dd1b52d6ed720a5b8226428dadcb36bbb482889414a7274fb8da46a58b910544a16b766ba4c5212dd1355b8989ea8942d1b82a1a83a466e98a2371931602e5)
(b 177
(b 155
(k 0x29cc5434f5424e916674a470539cdd0f2809464595ab396242aaa62848d8a7126d76f3)
(k 0x7f98b1d3f01c68eb779a0a809ee7d98ed73a4dd314b345d1f2c507232112b728cb12d48b79a027d9ee749da8294e479bacd))
(b 182
(k 0x2b63253a0a62bd4dd098c1cbb31cc3314d7518a5c9d01559baf3)
(k 0x38b1ce941c516327489898a7179b947393114e7485aadc871c5e686c8c314a67494eb3121629d24984c4e2b546d4b21c9b79aedca669f7293b4395ee6e9ce769f654c7cf5)))))
(b 149
(b 113
(k 0xb31011749d41d0f3ada2df394154d180c2c548b931485a023f8ce8d2750a3d946f9)
(b 123
(k 0x7e5f936779e4a322484b6ca91122749b464e5204f254acc8f)
(b 125
(k 0x84a1697085808275528f1ac67204697c892be4eb6fae4a3)
(b 167
k0
(b 135
(k 0x107316dbbceb3dd0272942b701753af323d016f9ee84847c15b672ae41b6ef40830aa47ba74db5c9ca808f720517425420e594bdd013bcf2b3)
(k 0x22e84bbc4ea2e85bcd013dce5098a1a298ff0b4793a429093a4a9395016d902b90a93bdbe7490a80891a050b41d016d9eebf))))))
(b 125
(b 159
(k 0x42e6276a0c51ab45b3152947cc32a4ab09d9c50955a5d1513a7c95a77952859beb125247a1698a2a16a7f18cef2a46b6fa12b9)
(k 0xb14ebe4df042ae61651a526f96210b3b2c438d235aa744930d0b7c8b93e5292740dc6746a4c11eb9718e273a161f2949e6b5468f342dde56b1576e5))
(b 117
(b 147
(b 161
(k 0x2842b4b984a4ab720a7292141a227d9d27cb14bf)
(b 155
(k 0x838cc0505424f9232719f2829267904ec66027c8f24996e82a131b)
(k 0x74a84c5404fb3b4e337c08dbd5729d504bf404fa4684fa4d430f10987a46a19daaa876c255521c9f275c611b40ac48f20d4f2ad8af9)))
(k 0x8327e8f46c98c249316e989e6979da558d6b50c598a168c9be090c6dc69196e5aca5ee848831c5232c41c6168d2e4b57991d4f4c5414628837996a5bc2d09778ef1943167a7918586e5274f5))
(b 113
(b 124
k0
(b 135
(k 0xc27f79b7c1bf318085323cb35cbaced2ac2ad6e3f90f0c2f32c45d3b5370ed7996272a6eb76f849985050ab79cdc669572338c98bae16ef)
(b 167
(k 0xfebf212e50a33916f51eb234dcb105542a46519165396280a2228691bd5e661246869da9d)
(k 0x13180985e6df2e69ba0a71a1e91bbc5191651c8b85a464e9da214519261f9daf312333adc299da9d6fa1af5))))
(b 161
(b 135
(k 0x16e8119b0b31447a1287b6c5c9ca58a12910df36d0255862c2d1ea1)
(k 0x1093947b454a105dd230508f5f92254c3ceb6db0c12187bd62a61a0e9ea6e51848de6bf6f891adcf33961658887add0930d372e5b648d472253d4550b28cdb0e26d8d641add52cd))
(k 0x11e932acb704b902db5b8429fc893ccab27c539c68f2b57e2748f09094e1e5b886db48c8b2b50b0b923c8b8796edf28d52cd314b33ace5)))))))⟩⟩,
⟨⟨(b 111
(b 169
(b 89
(k 0x204938889eca377a672f38d150518f7114dd0d455dedb1b414e6f2e4f74cc9b7d83ac6d0d1ee62e5)
(b 161
(k 0x4f94e4da0e910db539c614f1197a4a72994a9897c451b39522710a74f9c61ca4a3d8f25d91145517408d27d)
(k 0x99c558a95071939cf0336c9b38c26ce31c5332e6529788fb8dce76be42a2f794a1a92a8220a48b8e625ca66e5)))
(b 154
(k 0x20b2f3dcf141d014e4e707590aa2568839949b739c226426d323c952e73bc9f2b5218bbe4237173e489545ee85a92a0a7231446d3731405f62f645a9f0b3dc1dc9f7ba630544e42e5)
(b 124
(k 0x4550397a5686bbd4b47c1de39489f21de614dd32818ef4484ddf6ef05d9bc0d0d296f9409e333137408ca708ef205424a8f94dd321de7b2ad13171ee98898a64892ce0a748a72ec9927df6e5)
(k 0x3a8ca910ef6da04ab09b929028b94e25e8dbbd291373145cf172a241f3133dc894c44cdf686a4a90a227cbbd023edcab7))))
(b 117
(b 169
(k 0x1329f09b8da4e819da1e5f2f72241f2b36ea36a291281b9c103449947920495184754f95a548fa7cae4988da72848a7c9a21a76b6d1149d073951249d15495114bcca22a92a1a74cc4fb444faef)
(b 155
(k 0x90a0a8d38c2dc89469667da620f982a369f2dcb32b4897184fb8cb362bdc48d0d85a267ba06929f64351348d1b82bbc26244c153e5b9de7d84a5f69f62966b9)
(b 190
(b 149
(k 0x132650658fc84888de25f014166286bbc4c4ca243051ac57445365196ef713f83a0249b9c6dac2469524d839a7c8b26e3e27c9b14ca91750eb9)
(k 0x2634b2e41bdde1f2b9415211bcf747adc6511f89a423a91a4853142dde80a2ae3))
(b 204
(k 0xc55cc0c834c4dd49ce738c1bc8390a067884bdba8d915134fd3738e0a0fa5bc4d154442365e89a6f053c48338d02ef)
(k 0x3bc4dd31445de7492ab74b48384460a8ad7d0777b14419f294a628a9ce80b8c10197cc62a749f2739729487193f314b5514e52982826d1a809332142d391f5eedd)))))
(b 107
(b 124
(b 155
(k 0x404897da5289a1a9741481)
(b 85
(k 0x276b909bc0d52e753c793a5313dc44d3748e8227ea144d3740d152447999821d531327c7b1e490b8e2eef)
(k 0xf94cd7c227035489125d171e4897787ca5d327b9cc690997c9523c881914695c889ccc48a42b93dc9741dde8f)))
(b 114
(k 0x25c890f2349722665b3e47cbdc7ba24a1468f64b8f72847b1e448e2a71a5d328f12144df222f234c53f1e53713f1695a3389e8d7783e66646a3c7718d7281)
(k 0x11e39aa491404f7284eb05121c73234eb44ae493)))
(b 155
k0
(b 101
(b 114
(k 0x1215052d3a5154c4894ccdf21a829e27ba16217314167e7c925235173e642ef13182a02454ef37d113b6160dae340513098b76027c898c14ed379c281a364244d11514ed4a531495ee8f)
(b 116
(k 0x1d41fca6598809d48d1c4e625e54ace2e414852347140d021f32d0ea469fc8993e21d1a37a3f0547b7445a2e252f144d1ec5)
(k 0xfa811ec8880533fc95cef9719be8181f5de8140c14dee8f62877a07413dd0107f299361ee9128c444a685a067f32847cff11137051f4e340ce72509dc062286a6228b1382c5dbab3)))
(b 116
(b 149
(k 0x155f28185a27e0a898f9415132ec7c11f44d233145d0382b6c8ba063aa6211e48c15133e51740e3e23d0e8d)
(k 0x13f77a3d17043bbd1e388ea8192a44adc65089c0db6409f28f8e2789053bd21246f947b1423e2a99bac4c60a7c89f3a51b3e966fd))
(b 112
(k 0x7e99503099b8ceb3f5f21333ebe5bae70651bd4e10f053751a719fa1bc290e67ed1475234e329c0e6c52dcde53a04faef)
(k 0x1c5133dc90821d1e7d1214790a3a9fa789bc7910244ca7264f906b91bb51e8d7792ab7)))))))),
(b 167
(b 125
(b 149
(b 178
(k 0xaf0813cac48f25c912d5592ec504852654e51b4423d6b589720b9d34d651d462e5d9695065e9d)
(k 0x4e962a75c4a32ec2760a84ae4e731411eb94252f4ea1e8aa166296a1ec1ad368f2050b4bcc558b8d17))
(b 135
(k 0x8f2e5412bc4d1fcc548cbb24c4781c66f429ac719ec7f0d68f539164992e509725daf4a3)
(k 0x10f26c20b094051d455175ca1e53a75411fc9524c97284a32bc264c55c84854186af44ec8d4e4d9265195e242bd2e411eb984a740f28f5e93a5c98ab1719c2e5)))
(b 149
(b 117
(b 195
(k 0x524630b9849c69921d25474c505a63b4f49642848908efa5a0c34e1)
(k 0xa1ae48743c4fa1e85a1371314a343442cf747a4a739f68e850d3b21504276e24ca828f828a7ae50f36e1229eb5c8423c8a92d44d15061a6b06f4a93b4754138db6429a303))
(b 119
(b 178
(k 0x22d0a58ae4a72d48f1664854e4792e790d658966485095054e50972d1029c84f2212855cab42b23f1fcd64b966479966f875a5e8b2dc8323c6d5c95a9d)
(k 0x92ae5034744293a4cc8459572a4aa29d95b09314142855c96222f4342c993c84bd72992053a14f3cd0cc522e72a5e90a6469284912b5a2e3))
(b 113
(k 0x90d0cad4152327456a650947413236d44d633853c849d1fcf24a89e14c4f5049556c34c5)
(k 0xe3254a3274af1092751786ae48731414f86a04824388f1442e54690c349b1ec6321cf26281e46b71904af26d32b1))))
(b 153
(k 0xa1aed2f205c691a7490adc933aca343ca72b4a1344b3314b1)
(b 117
(k 0x16f0d42493504bd43d3b48c7697b2f24277a6e8793adb42c848611ad0b71a6649a0649509204505db031ad7ad1)
(k 0x4cc38cad2e57a91a44919c61c7094165ead98a75a84db17a17b09097b8d725ba752257902cd09138d3743c4b9ee979032340d0b668e32750f2ae85a1277c8db6b5)))))
(b 147
(b 161
(k 0x9aa47091375a976939a30516b0f09d6695a5995e2b6ab9a240995275d848cca6b43cdd06e9e4ad538fe5b93a853156b0d)
(k 0x43c45c99719a621e72962dd34d6a619525dbec056cce1e9398a5ba46b585bb4eb0dd2d5626f84aa1e80aec21eb125602b5718e3759a303))
(b 159
(k 0x5cc343be1a99942d14c4b1384c3133819fe98a1ec9103549865e9ba0c954b949d45e1a76b7c729426688bc357a489da58845e1adf29ca32c5930b)
(b 155
(b 177
(k 0x7fb24cd2d4d30dd8696a719726498ac7038d3269b74c77da025ba1e539927fac431d4e599a65a9ba244dd2c4b5324e93fd32bd)
(k 0x40d3314548d035eb743dd7a4e9524cb4ce12d438a2e7fa4671a12879161e4993a4713fc8b3466670b243596e12a8bb25fe878c7464b5808b5464c7819c2df))
(b 161
(b 135
(k 0xdd0b784a6e5695e9923c1bb17274a186a2a84a62212e3284dd19532b329e5ba6681845906569da9d21caf82a02df082a3ddaa78e34364a80a2a314bd13782b8cb7376662cf333dd0d3b612bb)
(k 0x45c2066669a1e80af51549ce11056fa5e7090a48986519521c6429baab88b2f13240a8e2765e70835a0a9f2dcad28ca932cdc0999bae53abd5db34c7))
(b 153
(k 0xbb3a43764e63966769d2d101c7055dc3dda5ca2ecd21f01)
(k 0xbd2ecc337c5d9da6f9d263c05170b37ba2a0b5a5666f7214e95d8999d2fb5e84793743d094cd76f739ce927517669be27ebb3a5030a8a65399798a9fa06f7434e737da2dd)))))))⟩,
⟨(b 166
(b 167
(b 141
(k 0x12504daae22629de1de7590c155f084d365256e423fbcc4860a88a02dd21262821d86a7374c5276223f9ce4a4ab5349b799051ed0903dafd6a5b95a51d6e4323)
(k 0x105187232a4e512e75a168da4a469dec735c4ed11404b52024eb1cc33be4e2ed3b3be429a884cec23d42c327488c0497928276430516a92c44970ef5e9725091a13a46af6b65692f0940646dd))
(b 177
(k 0x2ad0f424bd31ceb34487a0a5884cbcd256898a6397a75bbc1e6b169a1ed7)
(b 142
(k 0x12377b341764192e5cc8d8e8d9ea3147f3ccef4049d14eb79325d98f2369b94d73ac2ee0a12934aec7b30e467a890aee1e779ae15b4cc6531809d6dd)
(k 0x1625caee0a55a425a9a28b9052652131c11e6927e0a8c90684aee4675b94d7))))
(b 160
(b 91
(k 0x7992109d4256b237c9864499a6d9aed3084be4db919e6669098798a449ae5ebbceb)
(k 0x212a369be4bd1a6db0f966a368586dafc812d4d1424f942dde6390b36ccd35cb69e6aabe5a6693ac7a92337ccd43cbd36cbf779865d9ae7c98e0b784c8cef484b130ccd35d41464db699d67b))
(b 178
(b 161
(b 190
(k 0x6a9bea8926629f253a1211e3fae746530dba886ecc5aab28dd6f9ce849ac25dbaa0a1e53a1315)
(b 100
(k 0x69c154120d4b37cf945436d4f0f0f95ab74eb)
(k 0x36d273ad01424f9334a5a130f2426996a6fa2a5f9ca8495ca09a66d97e18ed52ccdb37dca212f937cdb2bd243e60a80a4e75a12a0884b0e1e2635137d15525091b6b08e26ba8e84c86468d)))
(b 165
(k 0x36da72139cb90cd61a928a9a6485f2859a425b0598b02aca827d93b4c64273c94699b67c9729f)
(k 0x11b69a161bb5b36c4658e98c2cdf80a12e5212eb046ced17405723954d486124fa36859254a4a9234b748413aa95c92e7dc150918e8489dd6e424bb75a6f9)))
(b 159
k0
(b 190
(k 0x34d313ec3143329d09698d32e5231e517285016ea368592ef943c3360a809a628a323c98a4b9f253bd4225a69198e62a023e5ba6d9ae1cb4b35c35c257aef)
(k 0x31e62dd3143751a5a8c56995a58bcd051426999a53bd4fb)))))),
(b 94
(b 146
(k 0x465c2713a4a925496a3a3590e4aa32db0e1439764e92b29)
(b 96
(k 0x35bbce13d4e94cc338aebcd2d51a72879ea4cdd2730f7539ea899d2e511b80b3c778ea389f2145d29d)
(k 0xf9324e52ec394bba3a5e6da2e74bbd011923d4235c2a3479d2678871dcfb1fc7c946439d2ef2f53aa1)))
(b 166
(b 92
(k 0xa7919d670c7d1b42cf9003f359e54ee59c92b29)
(k 0x70a4a8d24687264793d47990e53a4a1f264a3487144753552e4c9cc9505d518ea7096e999329d03d532a745c9d43cd53c817cf994ce50e0ef53a1c70976549928d3e546e5))
(b 103
(k 0x13185a2e72a5c3e48f4bb24bb)
(b 184
(k 0x236348c91a50e858ba3a9c2b111333c7329d625ba347f2644eb644cdb61d7133847548ce6808899e51b3d4e14cd3a44d5b3851b2650b67851ce2d944dca97)
(b 67
(k 0x364e53248d11eb149ca11cb0b4042c5277fa026cb844750e4c91a1417c9c31d479d23f95aef11e50a62739ca06553b25de999b208f94c3d3346d0b094b8d1e799fe8591ab1365c27aa034f)
(k 0x1a546ef23c23ced6db6423ca988a167092a34ac48b9d27fa1a9691e72a669c9c28e8d297))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x2040040118000000000000000000000000000000, 0x40000000000000000000000000000000821b04c20aa000000000000000000000000000) ∧
ClosedState 279 (0x2000000040050100000000000000000000000000000000, 0x40000000000000000000000000820820821a00c2082080000080000000000000000000)) ∧
(ClosedState 279 (0x2040048110000000000000000000000000000000, 0x40000000000000000000000000000000821b04ca082000000000000000000000000000) ∧
ClosedState 279 (0x2000040040110008000000000080000000000000000, 0x40000000000000000000000000000820821b04c2082082080000000000000000000000))) ∧
((ClosedState 279 (0x80040040310000000000000000000000000000000, 0x40000000000000000000000000000020823b04e2082000000000000000000000000000) ∧
ClosedState 279 (0x2000040040110000002000000000000000000000000, 0x40000000000000000000000000000820821b04c2082080080000000000000000000000)) ∧
(ClosedState 279 (0x40050100000080000000000000000000000000, 0x40000000000000000020020820820820821a00c2082000000000000000000000000000) ∧
ClosedState 279 (0x80040040130000000000000000000000000000000, 0x40000000000000000000000000000020823b04c2282800000000000000000000000000)))) ∧
(((ClosedState 279 (0x2040040500000000000000000000000000000000, 0x40000000000000000000000000000000821b88ca082000000000000000000000000000) ∧
ClosedState 279 (0x2000000000040050100000000000000000000000000000000, 0x40000000000000000000000820820820821a00c2082080080000000000000000000000)) ∧
(ClosedState 279 (0x2000040040500000000000000000000000000000000, 0x40000000000000000000000000000020821b00c2a8a000000000000000000000000000) ∧
ClosedState 279 (0x2000000000040050100000080000000000000000000000000, 0x40000000000000000000000820820820821a00c2082000000000000000000000000000))) ∧
((ClosedState 279 (0x80000000040050100000000000000000000000000000000, 0x40000000000000000000000020820820821a00c2082082000000000000000000000000) ∧
ClosedState 279 (0x2000040048500200000000000000000000000000000, 0x40000000000000000000000000000020821b00c2082000000000000000000000000000)) ∧
(ClosedState 279 (0x2040040110000800000000000000000000000000, 0x40000000000000000000000000000000821b84ca08a000000000000000000000000000) ∧
ClosedState 279 (0x80000040240500000002000000000000000000000000, 0x40000000000000000000000020020820821b00c2082000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 116
(b 97
(b 155
(b 154
(k 0x273174c50d5451312a4191721)
(b 181
(k 0x9f1b677a4674966450ff4152f3bc9a91a1cf5088c1ca51d5068d9567c9674b)
(b 192
(k 0x52cf92553720c4a9e24f9065ba1c1e566839b620cf94cda60aa8341dde45)
(k 0x8dc35053fc98a1a0efaa9163695a7a8bbec1dd3e7f883bfcfb3d66e41c845482b916478f20520c691469fa585def72345cfd4bc7f9673340c7d9b68388398d2d1b106ef2287fa546b20d0f11))))
(b 167
(b 141
(k 0x4847d2844abec4fbbc2dc8ba4a46899c4b3)
(b 134
(k 0x22ae73ed2127c7da428ac4c22c9f94bbce3)
(k 0x89cdd2328428ce39d86b28c552ec8b89d047b93e9b9378984a66e4fcec4fbbc1848b1895291a6f13a0a3c44e222191694a022932127e47170fe4a47d77a2a509c6fd)))
(b 161
(k 0x9f34c7111f51b3d010a4bf506899e2a509f94a0a889a69991b7ea9690c1ce32aa94a268195717)
(k 0x19e6b08f2dd5613c78a0a90a02ff27ce320d2b3312a1ac9522c71479378b9424ddfa26e7f9e24fa551367c6c838ea1a8b27893e5090a7e88badc4527d013c48f22d2b03))))
(b 105
(b 90
(b 196
(k 0x2050f1cc9546cef071828d27d9c64fb3cfd065598be4a9ea718ba9e946e513737902908ba06b6e9e47d2053e7280bd2b773d51f1c4ef46cd28f)
(b 174
(k 0x38a045b53d94b3d173f4e50ea409ca718d253129729f2399de38acc7288a2e8953e537348591cc434fa428f)
(k 0xef06947889a3ce5889fa718f944df640d1d15111486929ba7a05d7c8eb3b4f81f53e451a47533c711cce589c6c3987327c5d47888be5caf1)))
(b 92
(b 181
(b 55
(k 0x30a04691e4711bc4314c0ab413e83f388fe630ca3887b8fdba6b25a8d9f2749ba25b033bce9103a0b762273)
(k 0x30994eb3e5071c43ecb67d1bc1bae568a1e999374cdf2690ee408de176e5328d2374e2a5))
(b 146
(k 0xbb4447909bbe6228a9fe86a426941c3ac8a3187918c871c4a5948baf1)
(k 0x444e69f4dc1f66f7b9fe7aa0e77c84f102d9a4453bc3ea7cc612a329a453cef989ee8da064539c14a8a5278a7a9ca0a19446cc23ea7c4ccca691bc4ccd237bc6760d2f11f46141ca51bddef9)))
(b 102
(k 0x2acdd46c7189a04910714881c6231b1941487bc84ca57409e2f913e8d902988749f21546e267d)
(b 78
(k 0x1f311828fab31740fb113dd313a479559229f1c49509a7ba7a739f240c2265738956f93c6224a85922a29a62ab354146463c9d6712560a87)
(k 0xab33c6b1dc2ac6b3e8c23b9229f364a114c6f0a622b053e4d93dd2d4e43499e0f8f28aa2e7e903290d944dca8baaa96a2a7f8867ec44c62ea94c44e73fd31364d687)))))
(b 101
(b 100
(k 0x184f209261428fa6306518d1e679c65d9fa77a2cd5)
(b 85
(k 0x2427f14652a8e6891b48cf77c9a47ca568d9d6428aa1a34b3acf291c4c19cfe8aa0a459f2e3)
(k 0x3dccf689bc5d1dc8703cca5113f46738d0e2426706cfd3dcfe4845d4798c11e79228d31651b2e9fa8b28c3f5234cc557c99e87892688ca5587dbe4954c4d106f458b631c851e69)))
(b 103
(b 141
(k 0x1a446d05348a5a54833cb94fd1fa4a8928da46a58e2f9045418d24893eef)
(b 93
(k 0x3646f1e43f9de359f280946cf05d779bafd)
(k 0x48de3133edca409e4f93bcfd1643e5023b90e4290616ca321c833bd9e0959dbe5fa3c842a3c7721d1320c1860afd07d9669689c6c12a41a3663829b2899e4ef72aec71)))
(b 107
(k 0x46d468121c3c87cd2d1b48cdb34a0e77a3c1150e405054ed1b1138dbe4ef348f2910734a8fa328fe3c9221d4879f2829de693c51ec9)
(b 100
(k 0xe6d30fb429e481031c4592a31071951b3e5ca3a9ba10182914f9204a34aaecef068bbcc22d8b2329f61aa6b1116d9cce33e82da3cdb1951691)
(k 0x7922b4c8f2047f0a586279228661c9fa20ae537491349c68b07ca2cd221e7ca3e809a4f115c512ed2a0eb13033a5516688b2329a4574888d9148b43d030bb69a6e64ac67bbe43ec4cdd1c502a3)))))))
(b 107
(b 146
(b 92
(k 0x114691b481113228999a4aa21976a905d9ccd28992222902204189a4bb1755278994991d2349f23da844ccd23a92a1b4953d90a79)
(b 155
(k 0x94966a9214951e4bb2041a6463d8fe05194bc46d4147f44552809025d9de9329421db6549de0e6a92dcf23f96699)
(k 0x86a919ca708aaa47b4386d2a5263f90a4a9ccb72cc2dcd24c854a6ea5914339a4bb498e6264f68104cc8d26338f23d8fecf)))
(b 101
(k 0x1fd529318c77214874ec790a37c9323e4a946c991e6264f89dbe5ee8109346c6989a023c932cf0391a4ed404f1174b613f133bc5d1a47b98822c5c6104591be4eb265ee8f)
(k 0x20428d02499e2a93bcc903a9ce2e9994a32899101399e28fa1e8ba9dce478a914e81a1f333bc29d0f54c5c398fa5b9663f90e2983aaa4953248553b95ee79)))
(b 112
(b 141
(b 95
(k 0x1451191ded20f32399932065a5a32792dd073dca31ec99a2b94fd4544466e99a96ad932f9022cdcf28c8f62484148f1b3c4d2409fb0f)
(k 0x649dd4a388b28d9fa408714cbe40ee6929d4a04d199dd3299a1ee52224c9263b91e3c8ea329165d88f58c713dd4aef))
(b 146
(b 155
(k 0x3c94b190a58c6691e54a3d8fa4983fd0143e96794a9debb1c43491e408fe0e275144951e2918fe89995260eaf144c48cd289c141a54e3b8e31945aa4829fe1353748c6f94845bfc0666f459de3299)
(k 0x10349aa457137999323b94a8788d9ec9345d2a813bc9aa821fe7d374653bc43d2a2dbdc7b98889c0cf943cef3fd0d065548f2f71ee528f))
(b 156
(k 0x95244a91cca72645381c50ea93990279152045889ccef40c8148a2e4294a0c281244792a52a65)
(k 0x1338194d450a7329328988fa2a32e509388a8b0f226ff0e5458478e7293b4fb54839aa4a5488539cc71434f74c81458b9cc8a1cceaa908a268ea9924453a94f2ef))))
(b 114
(b 101
(k 0x1c6e73bc7b0ef52a2e0f71b264fd15b23bbdf287b4c0ef49389463f9ee879173e53343e260f999c4dc614c8339cf681077916423bcf66c9331bcef349e24c8ba48cef266779a5ee8f)
(b 97
(k 0x819bd331ce7fa426ca5405941c85a6739c67f9b2f92461fd2144dee388a641521434f74649536da67f8592544a4a707242db6cb9471837b94e22c87126647ca4fd3ed3148438dca699225913506ef)
(k 0x7d2540e23491d2a3a92277b4c8144c8508345d020de837e8e20779bd768372883093779f2711ac7f1a49120472a55a6a5)))
(b 101
(b 134
(k 0xfb1949548c5538d0f2a4ef08b7794e479c6a508dc4df623691915de54932349c6d1)
(k 0x3c94b13264391ec693641ee45265a24a87242d3c27dde8092a8784fa02ef43d4a2229f7cbf47da3e8aa0278897954651294fa42f977a1ed3))
(b 161
(b 103
(k 0x4399477164a31bc930989bdca90a0e4fa3c719ba368ca2466543dca21a87a228db951f2ca0e83)
(k 0xca41a267d23c7c926838ba718ea0ae71b452247c6d344e31153245a9c2c9229f1fa3e9f24ca0e328eaa9))
(b 141
(k 0x1ff3b838ca5188d9054ae543c27d0253a96529fa1f66f4cbe48d9f2236fb41d4e7f9e28783a9644526546246793fcf93f49943d3e95)
(b 146
(k 0x11f054547292a8a9ba23a9cf9032a9d161ca691f4451e4374d2654792aa9)
(k 0xf28b29c9f38c952648d906878e32647d21c26ea990a1ea7053b8d1b266428372bdca307ca05460e38ab3c792a51b41d4ee7))))))))),
(b 97
(b 135
(b 149
(b 167
(k 0x1c6e50fa64adcc5404db0654e8fa65acc26c5abda2e36cba4eac45acfa8e9ca20a8e958854e88e966e553d012ea46b5)
(k 0x4249b885cdd05a785ab2e5e7d1669d16e3e87a228aa428ba4e98a57b6ccd14166bece50b18e9965b9661c6cb5ac051f0979f4b533501859ca4e832adcc78fa42f7))
(b 161
(b 99
(k 0xab9ba56b30c555a1cf93345d31c6b2d484a8c1263d8d6a78baab94a5e4acb31762a0a72e96e59b8df2c3)
(b 199
(k 0x36c16ecb5d98a5196a7d16a429465695ecd39421d4e29cb784a366696aab)
(b 189
(k 0x8499b2b28ce5154408be8494e1025aadcb32459666aac8a9f2212e545466be556c3)
(k 0xf918655d2c0fadba5a5e668ba6185db6c5d07193b0ccd30c14999f294845d02ab2eccda59ca8582dd2f65aac15f8bbe56a84a5e72b0cc2e3))))
(b 167
(b 129
(k 0x41051ccc7952d0938d66439f64e9f52b2c41417d9ad6251b351f31c26cca9e96647926ab)
(k 0x8a9b6bb07f5b8ca6398a5d99a4ec8c52cca3ea4214ec32b58e0ab73a4c6693b2b0e557cc24ea565d15f276660d63dab5563b839a7c932b642cb1063f83ba42e74996e2ad214fb0d6ae3))
(k 0x2ae3f093349098e8094e5b9fe5498a70b95152ecdb3ecc9))))
(b 131
(b 149
(k 0x9d779f7171d27b9527d9942a5ee0930977902719f68508cb96027b836d172b3a5f6b1)
(b 161
(k 0x51994c30b9428bb274852e66e549866d840ae62f05043cdcf95d9868b95645c9d2d4e547c61be572e3)
(k 0xb94e9aae31c4b12a407cbed7244b8d1924d76db32498a2a3fa067b99276a025385cc54b1425c6e1)))
(b 123
(b 155
(k 0x4dcb3464857ba07291318c98a54b54b109aadd0a7f9dedb16a9b98a0e27aadc1556eb59198e4e8f54841272191abe9da828ba9680ad5c6f9)
(k 0x4662b27405332ac8ba6e8fab68ac0c1372d5b96a6393a0c3571f4c73d4816494e0455b98eab2d48131646f93bc14ef52164e8b95671848502b729cab7c962db))
(b 147
(b 117
(k 0x274890fa05932a4443509a09f51b9bbbd67284229de8d82cdea65c152d29cc5464fa50c9cb138d031372056e5887795453cde6526e439fe51a9665ace229653af9)
(k 0x388b2f90205f2cb5ba0aab1f4a93ecf5))
(b 155
(b 125
(k 0x48ce3314a90b97ca6254856be539425033dd2947ca9719de850ef919c638d1937d5b47dea808a93bcb92b62e022ad672a09565795ae345c9756d1f1c5f29d)
(k 0xef194eacc4956e5a972ab059bddbab11f4c5))
(k 0x81cdcb73742e44553d9355d1f08f7195a38a2a3f8ba7da9ec72dcb16e8205925daf6a594f1156a26e912d58e9d0712d55a2cd234ec87494b55b9727d8b92cc7931c5d64aada6f93d4e1))))))
(b 135
(b 167
(b 113
(b 154
(k 0x65b347930c10c4a42aac27e1e498f261853904cb558b41ed3e479564992e569141e5563e99a11eed3ec634352987d3c99abe559ba4cc76a433b51d29879925d)
(k 0x14e61816a8d5672c8c869663fa2a5ba46769f60baed3fc5b52c4550d270f087d3cfa7290a2130f2eb7451a1a32aaa5888a1dea34742d3e85c9470d48c7f3b59a2bf0d5547daaa598c676c3cbac9))
(b 129
(k 0x5a66adcb907d29d0f4fc9f779f671966bb31c5d0cd7da2a71a7eb10519674f20ca7869da62a7eb39369d)
(b 117
(k 0xa7559872336d4f059519b6a7a165c98695b142699a61885b2cc355b8c629de2ba7dd2d7f2672b16871aac2d1547d15394bbe9f0f)
(k 0x43cb7274e348cc50b78798a4399671aac5d1212ccc65693a275724398a0f37f43d4f1f45958b74cd40c3bcb94e9d67198a13b0f5894221e6917487274e342c7955b1cc3))))
(b 147
(k 0x2dc12b84c3cb7769be9f9fe81aecc5274a13746e94e509465598a4e95a037a1d0a51aa40c50b65a84c55b821e0a9303ec150e5190d87a9c9c94687b1576ef)
(b 161
(b 107
(b 179
(k 0x1412d45d96a8698b2932cb316a5398b150b79f96adf)
(k 0xa72cc8b26c29d76628fe4e9d60a79baec5337e8e872b49b94e1c415629be4e9d6a3037d3a8b82946918c626e631dc6fa1cad5b89fc158ab90ad7194e8a966759722b4a34dc8729d6ecb))
(b 117
(k 0x38c5d29d3f0c9a5854a1cb92d4b32b49332e6e719f44dd925b88753b34a08a7a9c9f428b2848a753cfa055a7a9c93668b5334e337d15424bb0f)
(b 112
(k 0x65395331c53f0dd2e666519f418cfa42a8429e7e87a5e3f9c6499ca21e5138c632ead420b335c94621f294ce1a9d)
(k 0x8796f0d3141756a5b9ca6298f0b053dd70543c912aa28f055550f86a8298a7515285721f4cd2756e26eb70bb055049348ce533486a8e2ec3d6adf))))
(k 0x9fadd0342c43dc26fa166384cd6670c0d0f37cc742d5666bacf73ecff10d4a6067093a6385abfdbe9e8eb8598ae5454759be819f68a872bdd3f274fb1f4454fb73a0a7ba630f59b74bb))))
(b 147
(b 117
(b 167
(k 0x121555674ed2b1de5052b4ccef59e1e3ca9c0c61fa8c9d9090e56adc164799090f3ec9ba1e4ec8636e31623e95621e9b93a7d14687a6eab3d52b30e3632895a750f3d5dec5)
(k 0x1dea909f669de5388a8948c194fa9d8849f6999fe7d8da5654854bb59a55887a9ca32443eb147a946628a30d4891353a5577cdc1095393b0f37cc5769feb1))
(k 0x485f2236a13bca393a378fea93e59a6295ab70ab425d67aa36509f2c30cd22dd6236ed43c5b98a85be5a65090b3ad0540ce53edbab1))
(b 131
(b 167
(b 111
k0
(b 117
(k 0x14f1527427d6aa0a9ee304fa4c504aa49a8d3764a467195622290a8d6e155211aca3445235387a9542d1153aef)
(k 0xa35ca75474452d4dd0f48ca72ac14e557a82abd4a791a2228cf516b51d29779c6551471148d92b5)))
(b 159
(k 0x35b84b104cd5294bbd7298962df284af30c05d3093aa926c7f2149128cab40cc32c572d5)
(b 111
(k 0x1153ece340ce5)
(b 183
(k 0x1dab5414b9434ab394ff375291ea414b528ca72bdde7d9fe819ca55986d5)
(b 155
k0
(b 199
(k 0x852aca909f29e1e485462d70f244b542972bb2741df055353f4c46345576e130cdd)
(b 207
(k 0x29ca94285a8b4851744854e555d9730f48c9d08a9725ba161e1464294e5ac3d764ebd4c319213ebb4c48f28d4f2aced16e5d956a7a161e91b84dd)
(k 0x3b49fa5e6a8c90bba0a430f8abd4ff3dcfb40c5d8b74bcab56cd587a7e99bbcdd))))))))
(b 123
(k 0x26e4993a348c76496262be4893d5170d55a9662ace331c9d7c91254b9446cb3949aa276ab2ccb17c9eaeb)
(b 155
(k 0x9badd0f14e559be7cac4b942cc50e37c9de354af3bcad4e8fa4dd17071be4ef569265398aeb275560ada7be562c7)
(b 159
(k 0x99c161e74accdf3e437dde5795a8da1e588425369dab51b4a4c54c407f51ab6130b37c3a62ea0a1a242f984bbd56c7)
(b 167
(b 107
(k 0x7d29c7942c0ff15519224ea1e8d8e2598e718d2144536b7)
(b 99
(k 0x42c5cd32cca13d4bb146589c63f9364298a1fc2ce876ea147d31435aaa628fe4da8d723d94e26f3f13428ebe9fa1e169f5763bc411f42e5de3e8830d0774fb5566c9)
(k 0x62c54a70a3b8cba459f61479fc54fb4acd387a2256b74bb)))
(k 0x70c54d52ecfb031ba4e1599466fb74e32d4c7)))))))))⟩,
⟨(b 116
(b 100
(b 192
(b 134
(k 0x14989a626382aa491434a3)
(k 0x1f4baef3e51f2068b9f265133389ba54a06812ac1ac8b5d946429020d68b204852247d54b943ee7a989de158ee1f8863585490dee82a2a4f4f71f46122d5d3bcaea5b05454c68f))
(b 168
(k 0x429332c47d399173d058996627b9220f983896a90ac83113459623098e7a8f)
(b 180
(k 0x20c735442a4e641c544aa263ea667087d48a8c589529e9c27b9421f36d3dc18cc33d89815cf5228f)
(k 0x394e982cf4a30678dcc6156a917c9539906244cf45c54e1206419f282899aa5074561a7b9c321))))
(b 163
(b 101
(k 0x750757ba8244a3d034cc0b68921c9728c8b98a1acf)
(b 105
(k 0xca99a2a732551b40c7c8f95453977a0674a8a8a846e6eff454e9988f97ba3c47c878288f2cd1321e2223f3b3dcff4450d2c513949f6e5)
(k 0x2243251e34ac46f254871e4852cc3e912588e245d8e4a91331c69224852c4fb1e5caa5)))
(b 181
(b 107
(k 0xfa50914c6488f28f2067f9de649f21ca1c488f2a539423ea13f90e7283edf22d41459479c2428e2691634fdfe7790333c4fd42631ce0a729f281)
(b 103
(k 0x269b6ef37501071779ba86a0a85a4280b3c416364298e1debb4190211154bddbae5)
(k 0xe51f51b5d99263a8c7121411b3abed11206348eadd455b640882914691d4c71212bbe52d2671b3e87fcc4f7081a1dbb1109a8d91f0572aa41d51e1d5174049a42877c14f946cfaa1)))
(b 73
(b 155
(k 0x2367c946ab2c4b325c1fe3641883829ba809fea525448e6295a4e86a428d82fa368b15590a0a8f2d882cc422d2a6e9f29bca50e1177523cf921490cdc45d263ea9)
(b 169
(k 0x23e9738ac4bb244b336c24ef93ea06639ba4a8ca252f9375038faa50120a46d2797abe6ea3ea5)
(k 0x525df2f4dd031059dc7c2cca32865e127319155649e3e1f495284829f28d9c291aae9e8f1de5d8f9415373750354882c7d425250513b8da46f94dd56cf)))
(b 64
(b 103
(k 0x9898eff1fb2739cf740490b745260a3e848cc47131cbb97a4240bbc86a0a46cef3fe223c89fbdd49405373fe42e5)
(k 0x72a0483254795890a389c2a321cb32448a9464786321c7328d0d3a515988b323c872462273882acc8522458a8ce521e92a9))
(b 55
(b 208
(k 0x102a31de2e8f946cfaa94048da0a8b9f280a8420acf43882aa4f940a02ab39446dfe7e882cbcab2c5217798e6ea020f3313bdcaa5)
(k 0x236bb03cc05ca63a4e589224090745d15485dea5384c908dc14fa6ea2e7e98e8fa06a9020ab3779cd225d94a42877a048f3951b44992ab))
(k 0x2545d224395527509531dca48912a5)))))))
(b 111
(b 155
(b 158
(k 0x2653d465f7271a49f3c4a95247e9f67f9468088f444ff28de2a489745cff47cfd404f731)
(b 102
(k 0x113b3c45293c44c61a7ba728d877bdc2940439cc4831c6221942d25c8b1f51b20499226335f48408aef4c54f88a368ba3e90a3278a2733)
(b 95
(k 0x7f8aea936cfb02d7d9ec9f3c43048b2ccd2479061f6653fc893d8897893f310f13ee629089490d177ba02e3)
(b 88
(k 0x13e71bdd050434cddf1124f19071a29fe3d9129988f969ba60cc42ce8a77a6696a92a09fe264b32a62236e332b222989e2a492e14f113fdde7b87b9ad5222349434f73c47b5988dc15c739)
(k 0x1c6a536cef11e44aa49f07b7d913405c6549de9907194cb3458719f6832cd32449133c4f727c4a5ee98b8d1e1c47729c2ce2652a62549c6a48f68b2263d9c61524b38c7b218dd99a3e7279)))))
(b 169
(b 158
(k 0x46425e7a96a5e4fa328fbed491129b84ac7d0153cd24788f3bc7d4f812b4b80c551746d2f46438c7cf731)
(b 193
(k 0xdb087488d26ebbd333fc40b1c295de893e51f038d330136dde6ea5a8aa9e7f9f249e3e651311b5fe979c6809b695)
(k 0x1298dbfd111317fc7d1922a77c04db0f97b9ba989b61b63e8f7114352745dde8ca068f87c9f4dd11b3ebbcdb40d1f518f947d0336d2b47)))
(b 183
(b 158
(k 0xb6bbced08f9ba4e4fa56aaa9e8fbed0746447823dde65789468aa6e7d92f3c5072ad15404f731)
(k 0x135523aa8c952250110e485c651a2a7dbe438d2a7c8fa8187928e0254a0edd132224991b48f134f23e8ba55902388516bf5558d4603da8eeaaec45293dd0503dd553d88ce50eef))
(b 197
(b 85
(k 0x4dd571f1f4db40c20b4997a6e83bbc3fd566e9f313)
(b 92
(k 0x1e2a937478a247101d3d9568984abed1578a6436cf643a8e369563590149cab47d4f284f174946451e24c93e3d880a62fb445ba1ed925d)
(k 0x113373746d1c47d3c4f9147449226e83dc9d312a4a327dd2452543c92225c953d9f278874a453e519741edd2778749552b80a3e899153a5e299)))
(b 92
(b 204
(k 0x1e4871341c873a49f38c6d9f683821c45afc45294851538dde833841f71338e56829d283a2a6f10e1e32b28d071edfe969ba8a846cdefb3c515415d331)
(k 0x4c5ff1b2ad07384c71d4c913237abe64a0e70952f91297b84ac85f6839d2dd))
(k 0x41d1336d374ed2b47d313a46da0e2274728cab4e65e90a56ef))))))
(b 101
(b 134
(k 0x94a1aef3ece94151f40c6938c10674bbe6273bc4217397d9c643a329094701077cc4e71d546ad226282ff405053bd0e226ff45529434ed5192ab309fbfc79898858e291a2b13519c674aac9f)
(b 92
(k 0x273033fe264ac7ce91c6519d26d12a8ba66519d30115574a728094617687454a3989f64a8a33e5177bbc428cd27493e719eeab)
(k 0xe13bc952a4e9224871e41d2ef22aac504e7819ee1e9f277a9e1d2ef36a66226f93bce927ce32a487254fa034be50373a62a3282e93dd5681)))
(b 156
(b 107
(k 0x87999cc951f29ca3e88a1a8aa0e8ba06810539ec873c926aa81e626ff4050740c8946d46cf)
(k 0x4c91222e71b1d2aad2443292a99a7e28cb33e95a4e5337899ea93249fa0e8fa0620e8d9f52b1bb1f40dfa809e22364a9c6a71ac872a4ad0473e9e28fa0241a8d9ebb))
(b 161
(b 107
(k 0x98a2aa322e98ba50d073999ca8b8479ec5d264a51a48113247902439c67bcde7279)
(b 117
(b 81
(k 0x10540c4ddb672c4d0b4052b27e1f6cf45511415376d9c678a021379ca9c991317fa8c9f72dd453926479664c94a6f2526d90228f117e9e28091121dcb49)
(k 0x40a8c9f174892445296c9938c5160a9c83960aa527ca3949d213e811f5493c4a51329c94ae588a1ca08ff0fa52ca4a75250d43a2a76a426f))
(k 0x1fa518f27d23c551d4ad24421ca3408e94aca37e96620dca67881394cf3c91ea50e55ba566091e08f78cc5d2328ba4b9461a53f1fa3a966818d2528fadb1c689a0a60b949591e99bc4f2a9)))
(b 166
(k 0xa93749f2ccf92ac549f255c5c7d9667f952819f2fd1765295a51848d0eb1aacb73ed21254ad4b9661569931cbb27ca328e9ca2660a56639467faa407139d15325292a7f94655accf2e5)
(k 0x3941cb19519f6a933c98ac67c8711e44146c9921cf99caacad0a32b58e909f64f8f253a72488fb11f7da22e93e52128d2b40d1538d763a4ad25412b31244890e472a64e39c89974aad2f01))))))),
(b 147
(b 105
(b 90
(k 0x7c9a53346cd9244245a70f30c69986dd0694085a9592261bbc3ed29b6a2a86a4a6cab68c9c703)
(b 180
(k 0x218c6398e22da7c05e1f9cc5b4f9665ca44791dc9b816d231d515314f97259a3c950b969a3a53a626c92a87)
(b 135
(k 0x236879c7313750321e252911c52b7c8f96ea071d11d478fa51a1e4386b43c8741522ef)
(k 0x94a3c711bc770dca72549103ec6cd63992a34ced4d53147840bbd0e4890ca30fa479828796653946439e497))))
(b 113
(b 100
(k 0x7967bce626c840c355777cac1e5ba48b0cf913d889f60c77f8aa4a3591546d3141d0394ae47cabaa187cca51e46cef98877c35331954540d573e55d2dc7477a3a76aca86a32575353bce3436630f)
(k 0x2442461e9730cb929c791314b91e8e8d29510f4792a5b95a7192e81))
(b 117
(k 0xb95e898a5636f33651d12b4a91671a3a5cb7471c0c4088b3b4e33ea064f9ba1f5312444c5bae340d2b0f0714387101932a0445518814e8a72e51d2052225691374818f248994489168e9c53eef)
(b 141
(b 93
(k 0x7cc74cf097a55f281ae425572d70fb458b21652f46e22ef2b44bcca3ea0e6e91b4a89ec44fb4c519494dd41cb30f)
(b 85
(k 0x1866546d033b427e3a6794661be47992a4792e439463ce3ad709b8a5e69f93735cb2819bb0f21a439464e929445312752587894a7e3aef)
(k 0x591f50f3e5930ee45c6d0310f2ca5681a542fe8b3493a8e90e47846dae7b1a51d514b940d2a232954bd1d41d0323a94a7ea7a0ef91de9ea9e6ba62a2a3283c6d3e71)))
(b 149
(k 0x4acc4a330d0f0976b83d9551e518b71d3643d9e64091e71895a2aa0a1aef4050f4951d14777ca42a8fa95a7e40cc5194f9e443d113cd15779c66c83dbe413ef94f5a25b8e897cacd72e4c33ce6291)
(k 0x4f52525297a4a98c3c19502598b24fc7457d1d166ae7c89f494cb2b04be224d29d1b4f906c3))))))
(b 149
(b 154
(k 0x22b313ed2f4b53f29e79a4e8a853da31d4fd2f47972f930c39e52409727b91e50a2ab313e459477da1aa0a5287a3a4b9ded512a8393e488a72460250a7e1f650cf4e71225393e8eca61ebb)
(b 82
(b 196
(k 0x284b343d3342c3bd3e458b69a8e2bb)
(b 168
(k 0x4f5d2d1404c34550f35c3a6c2388b69598687a5f45)
(b 182
(k 0x8bd1443cd97795b8ea7f1111d7cca519)
(k 0x92b9d4544495364e911d7ca329f9ae61af4302e792a2279851dc31939d11a2a1a1f25b8e91f07165929e621e9f4ccc111db0a7af92cca3889aa145a3c5c5b21b0f25d1d23e52ef))))
(b 100
(k 0x1313ed291de41cf7474631c6226ba2af9152619ae779a6a31221613cbbe02106459c4951de0e4561ebb10f88952619ae20e2a3cdde1aec343df6d5)
(b 190
(b 88
(k 0x51d072a445454166f7476baa29aa969828a9b31102b59b9c59ad27c9458a9ef290955998331)
(k 0x182972ec9522a989f68f1166a8e21334757b2f479ae618631c5468114e20479458ee5092227ea34ace9388e613187a049122daeb3))
(k 0x54b9c2a4a37c8811c56711305154c43a51d609aa61853b54b3111409e68ea2aa34c4af490fb6a98e23cc1548f2182a929d1522aa34a5025d848b54a32ece74c4c14388f05b2ba2c7335ca321d6737)))))
(b 143
(b 112
(b 101
(k 0x28c2553f318d2198ef2516ee312a6c927514953653187836a745f16499a54f92b63a7b)
(k 0x11d4e9c414f38862a3c48ca4591e61a046125410271194594e91e1117c9c50f4a9868fb4c1cd4e3d9724a899b44958798691))
(b 142
(k 0x9fbbc23a8323c815ea4a4f82fe9da3ca5de50d257d858e3e85bcd1d71a84252e31ed4e5ca2a47946c7)
(b 122
(k 0xa34fd1540cbd254fb43c9112b4ba1e519f64892ad3)
(b 102
(k 0x8fbfd1143413141a863e69af4f926613b99c7d3f509a6ef12d2c9e685bec77a8681838bccad69825c8734d2449e9298ab67b18d255088ebe58f15)
(k 0x14294a2b1d4fd113fced364285864890295bbc58dfe94a1e8eaa288a6643df68a9254a51d111999a62c84fc454240bbc28f5146e3a76b8df28f)))))
(b 141
(b 167
(b 82
(k 0xff20e7fa2a6792f7798e0ff4aca51749c5931d154967f471ce88b0caca2273acab6a7a7f9e6223378ac3c63a2a7f8e22c70f8384fc44ad45c9d779671d)
(b 100
(k 0x38c4547474a343c4094632a061492a5c547474d538c1c474b6a3b11414ff3b51eef)
(b 123
k0
(b 73
(k 0xff116519065ca52bd23a88a1e9492eef111459aa5190ea90a9439462e51643d2ab3)
(k 0x95045ae49159877a2aaeacd0e5692e8ec948f28c13f38a748b4091e40c714a8fa16e76a3c8b28d5208f548e3112b52257)))))
(b 179
(b 117
(k 0x1a4811f4ef21c9f0e11a5164190e5993ea113e3d8fa2aa0695)
(k 0x952751512a5e922549de8ab0413af35ea2a599de7db5450966519de7da0e479528a8811949d1f4348c64a95240a850760d1c255665ec2c7da6e59a7a478fb3d9aa839c20a173acca34a64a3bd3f1f))
(b 175
(b 161
(k 0x93cac7d12ba2a4f2f23a8aaba93a3623a651f6c71f15b27ce2253634463e24a810439ed0d1b3250c9c47da3cfcc3)
(k 0x27ed93fcbb2a4292f338c9c255fe8a99e5c9aa8f9871b09eaece2479665e92a9ba2a60a4b03))
(k 0x53ca12050b2a422d3a5991e5492e08b34bbd0351c7c47d46c3))))
(b 135
(b 117
(b 95
(k 0xbd4541edd25e9fe38cccb338c47e56489c71b0f64a5c6ada2a5e8ab0f0f703)
(k 0x873ebbc7140cc711f5e9de20669388779ec692f4faa3097bbcca87a7c81a563e8a74747d779720e3569f503115569dec727e1e91))
(b 125
(k 0x38cef39c9481ed7a7bca4ef2a5f2989f68f1a41e6953e4d24e90e3e9027788ea549d1c47d23c834c62aa3)
(b 93
(k 0x2bc3cb933c29dde7318c7b08ecbc9ec3d37405de3e92ac116612a388cb1f15d523d854e5f1d2e4e958d431299da7aa1c3ddef9)
(b 105
(k 0x3e6a6999c43898251d3c0577cd4ce2aba4e8da6608718a8c9523c9f81c7c0ca573bd034092b0f)
(k 0x266b38ebe47c8b2195de83a3e0ef3d9f45925666a1897a8d1b17f4cdde4ea9e8aa3e83be4e1254e213e4e9c46525606c9)))))
(b 153
(b 119
(k 0x18e7b7ca66aba2ea195283d3cbb40c3a4f62c95263cfc31d3a5485d906609a48f15b36a7a8c88f2758e4b8b27b509670f)
(k 0x47cb53ac59a3a9f9c6f94c450a0f0f0a32a6627188ea530f5d85447b8e9e6e37c9aac7))
(b 129
(b 161
(b 179
(k 0x1113da849d3dcb32b6a3a862c93a6aa3e8141c5096a408fabb)
(k 0x97a3e71204bb0e2608e95d9aa8fcfceb2847d2be519728e9ce979da8f91d39c8131ced4e84fd3eb927497a7ea347c46cfb1d88be4444a350966c3))
(k 0xa111674c6cd91c694be461c0cc7))
(k 0x23c262ff3d8d294a3a81a02a3))))))))⟩⟩,
⟨⟨(b 111
(b 155
(b 117
(k 0x7142d3f310a3389564ec1c6f051c2e6213b2929d0b599a4ef10b55838c1cf7519ba74a342247959946116b338d075c9d299)
(b 149
(k 0x44421e625187ba64c309993ae52b4c50f59ca43de22869f6f9)
(k 0x8596687a39f21c2f741ce95198641d1f42cf9958874ad0b0f7a6a8cc3a19c42cd0788a82779ee9ca32116b0c352555473c1d454ad190a3aaddeb48872349959bde5303)))
(b 99
(b 77
(k 0xda7b25c7c9ae819defd0f9398b68f1154f966790779b62a5da061ecb37cba48b0ea4c894a7c8d398b63e4ef1bc49e528ac0d16b90ef8e9ee3dd0720677975194f9074588dcc4ef2cc69234b2a3)
(b 117
(k 0x47a8cd720c175662aa0e469dc46c8959a2c8a972209ae7c8fa08244ace36558a5174393f5de6d21e4588dacc835c9f220dd20728f22c8346c11f4d444e93abbd4659)
(b 101
(k 0x3bc8f354c1154ab0b660acca3)
(k 0xb30f1f4a39322cb5d3f46d1f28e6086a74a3eef05951862598eeab077a1da28d8a32cbe49482ec1c8d2662a7182caace37ca3e39cc107734be4175163c932449572947d6703))))
(b 169
(b 101
(k 0xc32e4a30e254a1c459aa608ca18d1ea52cc295c6328aa7d966990f939d72878b323ce32a63a2a6ff35d633a459c3e62237734bd1d2ece943d4311197ae692a628fab681a762a329a1d1dde5d)
(b 77
(b 173
(k 0x2525c9f25d58ca353d1505d8d9532b3a519099599c677a2a167294ed3f4b54553ce72ea3347)
(k 0x4ae2a1669928e3a9fa7693b5ce91612cd114552b3863a73976f904bd3f456a7612e88d94646a3e5d97566ef))
(k 0x4cc6c21e8d2c8ca3c8d1164f93bd1b3e933130a395269188c2288f28f87c995330307798d4a3491abb)))
(b 92
(b 211
(b 77
(k 0x23b2908ec45f28aae53151423a5d26636d7)
(k 0x94a36083296b9f674c4c14b1b6ba0e8791a36aec2e5f28a9db030778aa1a5c9ae2a5f6dd07225e5d1d4bb184c63c8aa0a2f9688859545b38cda22a5d1bd52a1))
(b 204
(b 167
(k 0x4442a4ba83ceca5384838de7488b444e141cbaef4ac83841cb6dd889a28d9c29596638ca316d771d1118e8c668952959663797313)
(b 182
(k 0x2071d08b9897231acc3be6289a3aa5071c7606475ba74a3707)
(k 0x107087dc4de0e28b1cd728eacca31075c9063c8de438738ea1ebb226879420bab3295de474ed81c7c2573151dfe55a1e475de0ba8ec45bad5)))
(b 190
(k 0x8725c6f3eca34e4ed3a45a4b37ca2a7d837a0eef40d1b44d1551652b907635ad2a29da2a2519ac43889d31d0a5778de74a1e1327322c0f98c571ed6644c8aa1edd4b52746d0b2ae0f31)
(k 0x175dea1a56989c43beaa4765698a86a10586ab4552d39779ff1320e7c8b94c515889f6dd))))
(b 183
(k 0xab0f92648b8da56328689949727ca9779562ae86710ab938b97c860994f92addeb1c4c94a2654a2aa143c88898c46528ea1a7dacaa8a1e1e665444fb6a888cc4a34ad0f25d1d8a889d1d2f3bdf2dd)
(b 71
(b 167
(k 0x14b77b753b58c3a6228ec0c41d16439664c94b13)
(k 0x132dd3bc10eef88a1f1318244e1ea8a7228eef6e9329585151642932b381ca444d0f5994a95a0ed515988850975de54d294be625c9ce20f47214ab1e52f3462715))
(k 0xd721e7c84c945ae41ce91e4b3385571308b1e653030a329d123b9723e843a9c7527cf955aec27f0742dde8d9d24adf21ee8eca606710f97da2a3bcf741d1d2e47ba3a839736943e52dd)))))))
(b 116
(b 167
(b 99
(b 101
k0
(b 181
(k 0x554fa64344e64f9a441d3e229442acd247916a9)
(k 0x22e22ef384fd4ac418e71d0b393a3a779ee54845accf738841a7c8b4aca237c8c1c5ce93a52729525588ab9d07474f732c0c20c9f28916144693f43941d2b2664e1bc8b115debb)))
(k 0x394a30b3458fe438379947504799652716883762293b951342aa4599fa1746f1d54f47a84459fa618195ba8572a643990e8b9665093e4c825e0e511a4b32edca0ea4cd3c264a25dc1c692cd1eab))
(b 97
(k 0x459870349cf33a481aad1f42c7d2844dd668f88b27cf5107134dc658a9ee85b5cdd23685a46819ba1171b41cfb2a42363edd948cae5)
(b 107
(k 0xbabb07bca5153991e103949cd67050e98a88a7b8234a67359c4c22e5d949cae1)
(b 117
(k 0x8f42a2ca31f4752cc1f66f68a840f741c148d9488a49c8347dc22d8fa5183a4e67527c77898751c5072355116683838c1c4577a268dca5169d)
(k 0x989430544c44e0e8f9422e9c23ea16a31162527323c7d1ba388ba46a268b549c25091347c711746f11f81894c0d1b389ea8b2853ab3)))))
(b 107
(b 101
(k 0x517cc8d3b40d153d4e11d2529267b9eb130f989a5e709eb172643e4b28d9d224ca525e263b47b17505384a38e9328f0a32c87c8da7b21cba2895214ce10ef2e8eeb18daf91f5269d)
(b 96
(k 0x20e74a3a708ba8c9ee9394a428f21f27ba0f230ef91a2a3c9d3133d4cb25077c4d467ca1e74a3a7ac5c70a062c6f743e46308f77a9d2e52062e9de3e5d239dea0a6871ec991d493182e9898f29d)
(b 91
(k 0xc1779d3131c4384752a5de73163898e31710e20f3f29e3a8b8f274a3c8294670aa25da1e73841503a3a2e83a1f2947dde859d2e5)
(k 0x3e4ef092a4df323305150872ca528ac4cf50749a5264c8ba609ea538f69d03aacd1e4e94e8b8a7739328c8611f513166990b2a77b94a79))))
(b 117
(b 101
(k 0x89c3d1d13e36bbc458ec770948ce75439463c8da8f2140a622a1cea46946458ef474ba9d)
(b 161
(k 0x8f378d72e9ee59912a71d48e946839668d0439b46f4791a748f2a508ec1d4e298fa518ea748ee294de4588a146893a51a9d)
(k 0x14f6b9f246a744f946709f253b941f485539fa5291a3e4712353a44b9c8f)))
(b 112
(b 101
(k 0x28c68c5d0f264a53a4f51e45194a368fa2e8f27c932fd0ba3ca3c195460f9518f274982450f743946531f4ea3792f3b4e129d1735c3a50f77a567e8a71146f2a4778ebe4ba9d)
(b 91
(k 0x10337429c71949bae530d0f1ca08ad04ee9d2a489818c2e7105608421876f56d0b30a468f8a56e87322d3913c8728c793a4e2ef)
(b 156
(k 0x8b194891ea689ca378f29908722cf5328f2a50fa37912389ea3e41d2697ca1e94c4c994ac710f92ea2a459330330481bd4ca9d)
(k 0x4e9dc8929ca507145912112c321c79185393a51d52926519130c4f9174713a53aef))))
(k 0x3a51e6f0731948f1c5a22e9ca44c5d264f94ea5c8513aa102eba5de3bd13374d65084547d468d0fd2a48925d82479ca4298618236b94d744c8f2a532037ba582d1174fd2950b26542b7)))))),
(b 123
(b 141
(b 167
(k 0xb12dc7f2e40b283255625d9034454b5cb6ca10ba8f8b22293d174f7979155754983bbc07348a52333b94e47a26b3)
(k 0x2260e6d8ee5888a8fc0c7d33cff4545c820d6ef313d4751979ac5b63fa3e0ed3bcb5152556653b5c49cdb47d625196e5d966b1a2e53841c54b329e0eef))
(b 161
(b 143
(k 0x41984a12f4911447905da3afe2463646df27ba3e36ac49e91b8aa22359077ca06a884fa0ca31b681a2e52b90e6588be289f28997281acca7)
(b 101
k0
(k 0x979154b47c791bc5511b8f88a41af40bb0344c9a7ca3eb110343966838a720d2f4451346c455da46e5072a9d76309228996e1667d274bd17a59a2a498f6a73791238cf928cb720e43aec9f44d06d1)))
(b 143
(k 0x3dd46a1089c54aa1069f1bc817191e20d7ab136cb3041b8de6889f6598e336cb3898b394ae4a7)
(b 101
k0
(b 155
(b 116
(k 0xf946ce7495313ec98c350303cdad77114141f3114c666ff03eaa5f3130bb6d83ebe49554a2624a8b44d66116a91157b29)
(k 0x252412aa0dee539febb44cf92cc0bd3ca4c5ea0ca344d7644c7959b9c266f954a266d912b1))
(k 0x5eaec833dc890918e840d2a5897af30a925676b1be57289b6cc9))))))
(b 119
(b 147
(b 116
(k 0x1112449d19c7f25c530594c6d632922a32cd291768a88db8d257d8599a5251ae227a85d38c6f1a45488b3d79a068b)
(b 161
(k 0x92d2c29da2549023d9e41e679198f34b85941a8c409761cc7b24cb33c9520f6b129d293594b35d1f275471d)
(k 0x25de6f5255151bc7935c1c66b45a8e80931519664b83e652e325ca33ccb38eac48c9daa48f68e8b33b5ea8a9f2d9)))
(b 155
(b 116
(k 0x47cb22e8f36b494690695d9c27993c266bb459067099428cb1349ae4eca4ff)
(k 0x549a24ecace740425db273ba48c9b273a02f508cb84ef4192e4dc8315c4f1fc97495ee4dd030f26943507494f573a8c1ace26e9c61988174966818465c27140d464a976b1))
(b 135
(b 171
(k 0x7b4b8f2e91ad2b1d2b1254b30e774a3e1f5aea3)
(k 0x25d531d0229e5ce4b9eea31ec4b8fa7794e59895b75632f051b768a589ee93a6663c7c3050205d53966ef8e89ea9dd27b80ae91779ee3da0c7951a3e9d))
(b 143
(k 0xa358a2ea12447d0b937562164913d5466394f0108b5c8ba63946305ea9d)
(b 153
(k 0x12f371dc839b2958f251a745087fa2d7232cbce93d43a4b20b222c2cf579a3301)
(b 171
(k 0x7d4aaeca33d4550b24a88ab1063a8c72719ee8e8ee4ccf77a88a91)
(k 0x146a91722568b1cca31ec915892e508aa3ecbc793d4859ea116654455250832a2c7749c7b1ccef2447d15576129a3aed0b1eca7244550bb173d4f31f)))))))
(b 135
(b 111
(b 95
(k 0x13398952712ecb338cdb0e3978aa156024adb6475aedd)
(b 158
(k 0x224ab15809cadd22a97bbc9d3e4a947c275de93a9e6e9ca71)
(b 186
(b 143
(k 0x7c8e29d38d1f0329751339acc6b0a3988d61ec6b47966db)
(k 0x274ba3090e3590244a2680976ef15723db68a98251a9e36912dd048974b22a6db47ca3054a04dda9974ca19e8b91e5d1b4ff1dc7b274e2f9))
(k 0xd72ccef36cdd224374aa6b9121ca151151f1aeb19de5d41cdb38a8c999f2938b213a912045977a361caef6b8bb448ef39459194db35c891b5bb2b))))
(b 96
(k 0x89a8d2b3a4ad3bc35877a74f744d1d1f2738663c9d27d609b6a9)
(b 86
(k 0x8ab1d133bc2e9ca4a8aa3e9b60ba9f1f447602e3394e977aec9d)
(b 81
(k 0xa9099a8d52e5274374fa598b3254a34adcaf736d0114772a2a6d832a6f1d4ace9304e55dbbcd7)
(k 0x15d46569d2a90a3608ba809cabb21c3990e4aacc4a8954ace9569664393a252b71ac24d0e59c751516ee9305de6f)))))
(b 111
(b 147
(b 186
(k 0xdd0dd328d65c92e518f6f33b41351e3c92e5c90e518244732b21c6f176ae59bbc478ee398d63d9464a94725ca340a32a7966d707b9a90e2a93a1cc8f44c479eca38884ad1c4aaec5d2e4a927652f9)
(b 116
(b 164
(k 0x25ad5116298ae438ee37c556d035d3c666a8df290d71a4b54183893c691bd173d)
(k 0x22e36ef4c42e8dea7a631541ce31035a9de89894cc5258da2afb2da9e9460ca348a4710d22cc0d16494d66aa0f11))
(b 193
(k 0x6ea5662ab8eeb6bcc8940503394d901ee2a88b4de6d73e41073d4c53e9ba2a23731454b516471504f6a4a4a47d2251c6f1e5314bd3725d4547e52ef)
(k 0x79a2298b5c134a31a4a92041d699ca2c91240cd3374e546c38a041650640a62a3465ae5a8465e6d754d013651f46c6cc0d2b47))))
(b 143
(b 112
(k 0x4e9dc1c6f79489d3946da39b20769d3063a98a1c0d2ef88ae49490e4589e2ca265c8ae3985740a8c95)
(b 154
(k 0xa3a1cb93941428ebcc958591d2562a8dc04f912b50a26409f294a36819231f)
(k 0x51d0b1193698251893a66e12ec7c9d11380a3e53c2ec7d2544ce315172a794780afe4e9cafb2062a85a4ac5d46cc128e81bf8717291d354c14ae021752b60d5f07189902509a7472453b4063eef)))
(b 141
(k 0x93bcc9ba4b034541c68e55d274e9bab18651753d9363eef0e23d80ba48d763a8bbbc950774392a5cace5e28f2f28c7153c1a49138ae53a1df1128d29454b315283a5277ae63ef9)
(k 0xdb533e4e31222e51d719664ac0440df671b9447e0e0aabb204a9384929c703103439464cd3147cfb38e567172942c9))))
(b 143
(k 0xab472752b09d69942ad29ce3071368fe4053ab91313ea56719ea7287ca756628438d6e518fe7d1346510b5b9b5071c67ca529d394b35c94ec93bcdb)
(b 147
(b 113
(k 0x1ba9525d1b3bc7a91d3d52a3e92e95a3277b6422877be53a20ef33d4ca38c671a47d1dc6d1fd2ab9)
(k 0x11d2a9727d394d92240a92ce3a7d77a0683a5672972206b93652b7c9ea6507c9dc5d33c89699674acf53e5036c91b13d79a53031f57295))
(b 155
(k 0xf7599e4e93d50720ce31670120659ae4146ef2e5767c96a959eac73841d2b3738f26c859994835c9460ca739feb73641955298a527d9c65dae52ac9)
(k 0x1e6b931c1debb438ba0e28b2a4c75cb4d2b3a4b5))))))))⟩,
⟨(b 141
(b 167
(b 178
(b 119
(k 0x106b90a47a98e30976ef22c61b249516e41ad42e5064a92e56916790b9418728e9924a9861dcb9474f281)
(b 129
(k 0x16a7d9fd15315212bc3d56aef0655591eb3)
(b 114
(k 0x3cd2cf53749546c3d4fe4c91ab51bc102ab10cf5ba8deef)
(k 0x90b1d72ef3ecb311a5d880ae5de8a9b6568fe59880bbcdb27c5525c52d467f2cc8d2bd6add0f55aa2a9da968d9225d8275225aae4bb7790246b14ab))))
(b 160
(k 0x16a62a17234ed4b46c1fe464c9b696a428dadc55a428ea1285b241bf11a5a4640836c74f58588eda5218daf43d64a8d8f590a5e64855adcc72f612ef)
(b 166
(k 0x2dd0f0b0bd55b1aaba36b49e521123558ee4092a63890b54952057ac93148884798a8d8e9665199684ad44264682a3690bbc91a3a85a225a98e2132377a4299)
(k 0x22cff5d29c3294e534b51505e2990e4e94e4ca6cb513e53962629720f29b22d7a6b))))
(b 171
(b 161
(k 0xa703caf4ab6da16ed37cfb3a55b4542ecbd2acda4c8b57a86b274c525cbd2ad8f0d)
(k 0x5a9aaed0b55eb74c749c56d7a4c8b5434994b509495b6e50e54ca46b192a639ea474f55a9baadb7ce917a6e9be74c2d15))
(b 155
(k 0x14e59c8c2d411b45c857a77c351d29dea8ba22db0315eac7868bd1bcc7264a77bb54df)
(k 0xed3d52f77af45b81e5da54af4df2328dad414e1add7aa2a8b9f64143160a43a8e11b84af5057a94665bb51517a236ba95a47a92bd7a9325797651956439970d77b6cf7))))
(b 149
(b 167
(b 113
(b 178
(k 0x4ecc92ac3d1d57c36d25aca3a1e8daf542cb10af8ea971121e8e847b8cbd1f48ea34991ea9d9dedb3583bee66d64aec1df213593e62a223f8a238cf54ba96476b701)
(k 0x1ad1111a80a3a87a126a8fef74544ee1e849ea859329186b1d47d24c7b2657623cc51fd5b25e02e3))
(b 129
(k 0x23c53e2a23c953d51d869aa6d444f71ea0f577a430d929213be12889f41de814247f2ce1b0f)
(b 117
(k 0xa8c2cd6b8e2d4b1411961a43a161b4db1547d4cc246d83938d09858a2212f74840d725507370d455de0b2db494f71f5328f)
(k 0xee2b91e1e916991b4ef0f542532289aa790779c6f56da9e729ee810b187886a128f85856a3c8510d36a05de72892bd50b54d2321532c7))))
(b 166
(k 0x2b74f80a52bb17a80992589765ab54810d19ca525e902132d15a89ca64cd43e4a1625ca1e130b)
(b 178
(b 165
(k 0x10142cc92f4bb1de4c8d629e128ca9e928fa1df25395090997295a2d6793bd3b408a947c857a2a2a712e58d6b3bd329d8f32143d6adb)
(b 161
(k 0x31c1668185ab642932d12f42ee4a132d15aa13012165bb3445cb59ca12908a0a9d2123d96db0b9a05a28baa69dab68099a648ada3cb55d98f0f)
(k 0x11b58c3cb910f6da2a73a2e859f62b6b5264d552dcb0137ceb)))
(b 184
(k 0x42ce5132929aa8b8995a89ea473956cd5729f66fc04eb1ca19490a12989664daf4c5090c0532b53550f6d9bef5)
(k 0x484e53ecf519a8588db6c1d67a62a630f48cd57d9ce236db7a873a2b2510b98aa2ad88b6a9668ac251703db6e62b504e5b6b58e9ce859f67291d42d232cc55454c784a6602e3)))))
(b 165
(b 147
(b 113
(b 97
(k 0x10d4ecd9424df08186bbcff083908ee5398a4991e3d0a725e427c9664e95e3b92651994b9)
(b 85
(k 0xfc979f277a0a6c9fe13c3f90c344c4bd1f94e4793eed0d6c5)
(b 49
(k 0x2e5310fc87a361f25d2466b1e8a3484caed0a7a89f2baa7284a626c9fe25c3d3bc85196430d)
(k 0x42bbc3fca71e976790c4185de4c4d5314f23e94e4047b1fc9d0f4539f425d3a309263d91d3f9943161a82a320f72129cb33e61e7f9e71621))))
(b 117
(k 0x1e50f14b32886cec652750952cb2f92a411f254c8a0946363c8539bc32ab4932e48f84af446e0a9286520c8f29e126a84ea641ae12bd24aad9947d13a628fa5ea061aef)
(k 0x893e4a90ed8491e92909549ca71a3221a53c84d910d495de8cc6c3be1a24b633bd01909365cbe4df3fc065a8964de3f90d479165989e5cc2532bd)))
(k 0x24228c34d537ca91c65796a8c8a79466d8598613a5ac34eb3bdf2a397a6fb1c812ec4fd665e9766f8b3047ce60a848b54861a1764e96f8b214b52cc47abad526e4aef7c986c9))
(b 161
(b 125
(b 155
(k 0xb1a15bf0d0914e5324295251956d5)
(k 0x11ebb21a478baa320429d762ec850515da74af2adf30f3a5170df86a2a8793210e8f2d4a32e5762e41869e8f424e90b9a4ad616d108bc361621b09174146b9869ee9d4bd017c840c3556eb))
(b 117
(b 135
(k 0x1250ec4d2e47720c7d1ee2c89a8f46c43cde568a7479730904f419725191e4994eb5)
(k 0x315472047907240a8c8db421cab64286f43485409aa5ac3c828504b30f1465392647c2501495da7fa2a1ad5b2acb515b4ea369296ab9c3ccb0a78796e51a465ea061adb))
(b 189
(k 0x264b52e45c8c2a3a166d8b521ca33149d4cb44e93e42ada24e9b61025caacbd36d225481fce34895e5694654ae4a74cb34144b5205f26897a859d2c9)
(b 93
(k 0x424f920432a5e1332f4e9a22e502cd394a79b6929d684a027285ea746509d5ba04a93959a2cda363)
(k 0xdb0d8793a5ebe4db2a4992ac1f61255a7e8796ad139443db67c8f251956cd1be559ca5e81e56b0d344c56d9d67c817b0da0a129299af945d153459363)))))
(k 0x5e82c53a5953df23c8878f2f942d23404b95a9fe44952db3ac205f2c9394246f905c9534f479562b4b94c4ab84c2dd62acd522417ab930daa5592e689be992a5ca87b1ccd))))),
(b 147
(b 111
(b 193
(b 99
(k 0x12a891c48d164438b275052808b28c9f67ca0a81974438e62d94e0c4f64195a0fc3116c731ecea79)
(b 92
(k 0x1526f4443da2254a065d0f930872449ba8d079a092e75)
(k 0xa651a2c7b21c22e329704aa2c97348f64491a0f2a72545128c8d3444755251976663a9cc3d95a0b694c6f8c9e51d5383d9a4754b8712547917438a3546cf)))
(b 184
(k 0x4ba1d252551d504a30a5a54d20d31b1e45d518ea46b3c0f2a38984a9c45d1bc758da3a9d)
(b 211
(k 0x11d819e42ea26a90714e8de4b81ca74ea34839a54a31c48b05180ab68aaaa9d2a4ba94c6c1bd2a12acf2e91b0b)
(k 0x1412a42d99e23d034dd3a9295256916ef11f0b1a485a267493a8199e2528f494cf8e84761a39ca5013ec46df68ea2a9d33ee66f))))
(b 116
(b 99
(b 193
(k 0xca7311c311e48906529946338e2448f28d10339a524b87e338e27517a94a263a4f932a069914f8882a4ea735148b1e60a29f1181a025d)
(k 0x46c993cd0140cad9f2b088ec46067da02999751307f98a52a0892c4df66f))
(k 0x4962a8f45cf3092c04e6449328b81ccad2546a8c88879a2d1140cca2481d6565311143974a3399153e4a7c448d4c4dd3ed1ea9))
(b 108
(k 0x13b193d41123c9453a4a8d24ca4b010993c895a0ca3264971bd3aef0958a9267683dbd47924d3ad9)
(b 114
(k 0x991123656b3bd2b06f469b31720d3299952650ed6c9de4b94654a3c2252e2e8de7a8925484cc14f56c8454df293a5de9d)
(k 0x792ea747524c8b2544a5164e845cac5d0d674a4c2e8de8f77aa4418f23483ca569924d1d2a46923c971f5dea3)))))
(b 142
(b 111
(b 103
(k 0x4ac51d0e41a1e5ca3afd13145b94711de459469d02ab246b98a020dd219ac46e82959fa5d406228f)
(b 67
(k 0x384439164a9cc509464a91a7d84ad1d0f4ad16fd21e889ae649f679a2a7c87ea9d2b77a747da5670a0a7ea167ba021c2bd234fb4550b14f7cbf6228f)
(b 166
(k 0x272e52e48d274395c24ea5c9510e275114e51a7da62a308d709ba879f68f)
(k 0x2a49712e13a4aa3c9798ae643cb92749722c951477e93b1d9490f7d9bca324e8e93a3848b988329ca38ca4d27da222f48f3aa032b))))
(b 129
k0
(b 116
(k 0x10117a4c888b85014690152a8c14a6b479fa4692a398a52f429646dd1397b9e6f972aa43e4a62e8e23a833a945f1e4735192b434f70f791c451d454f940cef44c48dee6b8ba70ca5069d)
(k 0x7b22c23d397ba3a50aa495295012628089d35d42418445c28d0998ba724e9f6ac9e4a142d017b94aa3))))
(b 102
(b 111
(b 103
(k 0x31a3c53cba8d9f4248722b8d2830aa8c92e710e28d992469de4e8ca759531f1114793a7d92e46916f9106308fa439125491a1fad12b4e30b)
(b 67
(b 182
(k 0x832b99e4e90e31038a1c957e99e0f24721d3a4b0471a4837e992439de6523c21e8a8e91edd)
(k 0x54c9c34a7f1d4ad2f435033251b23aef046b463a70a7e7b99280867cad333848c892549c2648c646bf662275df1f3ec11e8daa9fb0b))
(b 91
(k 0x5f4ccf9275010c4713a4dd23e8ba2a85a22808e433dc272a06998717e8e585a2a6ec647293a38a7e9ca66859f2479baf7)
(k 0x263154649d3e52939c389f20719892e2a873ec1336bcc62a35e567b9ca8c89997b310ca93a668e99f1944d013ecef07972bde3e69))))
(b 116
(b 103
(k 0x8acc4a94a517494e50f368a2e72c2cf922a85a020bb1f3e63a8f05d47d06454fe449f29d)
(b 91
(k 0xd72f49d3e442e667c97a3940423f316b9524550b3cce73bda2808f9708e13bd3347cc94e974385554cd0f374f38f8e21c29d2a5f2f7)
(k 0x652e9eed107e995a2954cce51e4a12243c9ae0bb153dd3a4aa650b)))
(b 119
(b 166
(k 0x4ea64692a42a317728ba2ca3a7901c622e14693254942f91e647a670b)
(k 0x13a7b2247f24c7942c99132126992863e448d7859c25293b0105d4ad32469f2708d225cf947c9d4994aef10b4c868a669eb9841a754ae7))
(k 0x1de6ba64f720ca923ce52241a63e8aa4e9539c39ce277a741aefd808ae479c24e9de729ce3ccf9384834a50b7ba34133151e5ce7785d05d8aa16a5464f74191f254d727542ad))))
(b 97
(b 182
(k 0x9d2948b2a46b8f64eab4c91013f5ae233014a8f53453ab702eb250b6b9371742946271a1a832253ab9)
(k 0x252b92f4d707bbbd6e719425eb446b96ec917a3291a4b893b94a5174f75c92639aa41e51e7283bd4ae55694e5099211e50b5ca55c83c8dea9235012e4a52857b0b))
(b 92
(b 167
(b 111
(b 186
(k 0x1525d2949d07b3792b1acea0d66f3dd1a1ad4a064d3c6b71871a0cf65490c5491a5293a5b064a75c6732eca416d4a4697a3d95b324e142cfd2a51546c2a5c28ad3cbb11)
(k 0x37a570f44c21a4e88a268725c3bcfb3791149cba10d4ab925421e0a71aaa4aa1ef7))
(k 0x4ebbc0baef2dcdea944ca50f768823646f74150d47473454175a25e94b113ed521cc4b1d4c90f75497a388ea8aca4fb2953ab9))
(b 103
(k 0x25da2368feb94744961e5c835c3c6f989ee1ad1112e3a80ac4d9)
(k 0x46b5c8b1e47f2f43bda22891a72a266c92aa929c9711598a227d9ee1d7153ecf746d2d3b4de14f2b3dc954450d4e51a22a0fdc4ed434fb3dc475a27bca48ea1eaa9de7bc44bab1)))
(k 0x2841755a5ba75132548a9174a4f33fd1512e561ac95454de142871c2778e264a748d254bab1))))))⟩⟩⟩,
⟨⟨⟨(b 125
(b 111
(b 124
(b 155
(k 0x1de8b25cf728c44d054b9ee3d9c731133348de5592efb)
(k 0x1526922c974c471015d53114c50e3787795ca92aceb1722a989de38898c54f64c5c67dbf4878c65c8ea569125487b45ad49b9fa719d60deef214d52ece187822607134c5b681))
(b 154
(k 0x1ed2ae71bc07b92c3dce1f32172a2a9b01be523db94b590a9c14d1641936b90a726cea09b72c846b454f6ad)
(b 114
(k 0x88a9cfb2a477a2a7da6280bf4485de7db940be85539469892ab506d8b46f2a8fb234f20fd77be6224c5c281)
(k 0x13725394ad2d51703d924e54dbf41d62e7ea628a96a409b6eb07dbf4de07e6b15c22c8177886709363b4f60f71737c3d2d9087bc3c712348122a16a8526e1e0eb0f7ebbcfb36e22a7))))
(b 107
(b 159
(k 0x7554b9d3140515)
(b 124
(k 0xe5569464a9e48524c5b23c1c70147a84809b60f2734dc758b9053bcfb1d4713e5ca97)
(k 0x4050f13132a5c7795a8092ea7284e71f27791a8094208f7cab5cee301d5caef3c91a22e809e56a5083ddf2e30753cabeef2a40eabb43df2859b626f214460298a351eb7)))
(b 147
(b 116
(k 0x40d8a9511685194e33acad226478ca9926ca102231782b74e3549ca8d1034151e7da2229305444fb8b9ca75)
(k 0x4998aef25440480a14754c83be42e550531098c061a8f469523bd424aadc416025494226e992848107182a1e757792aad))
(b 155
(k 0x106e32ec7bab4c526ca314e8091e4994656ad471844dc6b53bcdd4c92e4dae44054e1217ba0aa0a1b170a326643015ba627183e66e51add768d)
(k 0x2a5015b88f5d9c22a517374e31556b4bd0b404e15c94e262e72dca92d4e345423d1554a0a4dae5d695)))))
(b 159
k0
(b 141
(b 111
(b 124
(b 179
(k 0xa3bdd59505154d45e62aa39b69a9c3291b64f9ee3da27210b3459072a4a7214812d66e359062cca9789454f4ef4f9073bd154c4f711)
(b 155
(k 0x7bca427d324b84aacd214594f0507b4a93e1e2b328c7b4592efb)
(b 167
(k 0x484b33eca91c533038ca53ea48f68aa267d24238aa63e8a5c452177a2f2f0753e932709df1f045aa572999c277a96f1)
(k 0x4552144422a8b7da1a236538e28b8288dc14fd88b6c4554e389ce145a4a9e22f1))))
(b 114
(k 0x166a1254991ec4850747e0a76a2a989ce7e9294843db9cf1879073e4fd20e90c3e8e5522a949da7b87bcde4335087be5073c62a76b844694e11582be42cd4f0f438245fa77c3ce93c4f711)
(b 104
(b 179
(k 0xf74548b4e541384ad09f3a8a68a91a1573d4384fc1c571448d26c3f454f604f4dbdc1f22c5153eaa96d6711)
(k 0x116fb06f6ac85153a41e2b377a368aa6e302877ca2e83a3f1109b88a0e09b97c45f294a5a939d28abf4ad))
(b 179
(k 0x15192b9c3a4ea83a1a8b88a70cc4570575983aace9b3da0e22c452d07359a4237859a2c872ec9b98887087229e2b32362305)
(k 0x25f11455072be11b88acd311bd0726c976da2e789072ec8b13c6f4849b72c1527)))))
(b 107
(b 114
(b 167
(k 0x2f3153b45464a76a7a9bb9d0d414999d2aea5a9ba2a22b37a4c4418d024b831a5d32454f62aaa4c8d354b47147d0543d1b21)
(k 0x4dd6a91c051b42cf10246430145d0b3de6e78bbc1ee3ac8c3f9096674a1aa0b941d642a8a82889667389bc148d44e630f))
(b 104
(k 0x3d9323aa0b2143c829363d8b67da7c5f2b40eaf7406428a81eeed469264fc8c48516829d4997c84fc44ef0fcd54561eb505b479168787ca1e5b26c6713e8786623a2c7b24622b3)
(b 174
(k 0x87889164c9140cdd28990ab32ec3a4aa8ba7c8d04c52e455c90e1728b599762ec8b215174fb94173379490a4592959bc4245ca4fa224784a53ef93950f3bd6d095729d3315d92e93)
(k 0xf939d294353113186a22b5))))
(b 113
(k 0x2467b4a48553bdce94c4fb02254e857da1a5693ec51325992605b90a9c995153146822e62b327c932347f16d2b05)
(k 0xb70a9499130f12321a889d28d9d48d415de1fa829d43ea0a9587a0edb024d2a9f2e49b8289941d6e48499105229f24ca54ef36c7d2b58ae5))))
(b 117
(b 153
k0
(b 156
k0
(b 147
(b 111
(k 0xef3951b2042463698a5afd25527092c0d315ca0a89a2a87a02e33a420cca1de9f1231b4a52d7e9d25592a4341dd3244c14ef3f4599464fbedcac5)
(b 161
(k 0x37462882a648d2ae6e509ba551378291a909ba88a4e4f95665032c14991f48791f37376829391141537928baa6efb445fa75)
(k 0x728ca8d1f4a1046c0e4271a0a7ea1e953b4ab44c2ad2583a061276ea34c53282ae0b313edca5f9fa1ba99414e3107989f6e52fc88a62fd4a882cc54f484e3082cc5ba81a4f250957d9bafd2fceab9)))
(k 0x829ee8f2fd01035cc61a2629b24298a54e938c47e0a86a028d5c890a6c719663784bd72999889b38e429524693a629ba068fa1e8d7bb94ef))))
k0)))),
(b 147
(b 161
(b 119
(b 178
(k 0x7aa0541424b51ac9d04590a823fa622fadca93143c99614c831e5022e92e1fd212048f09d2cd04c5444d6a7)
(k 0x454205663597305405031415389e5c953090b729e0a90a228085ba446a8f6a784a2eed))
(k 0x417ad6e6e7c88aa29941ad2e289468b97206b82a1af532856c35412e49d07ac355a4eb751142ad45d8b9224a7828fe4990d6eb34a91237cb0c1954e1baa8a82769ad6a176652756e5998ad1))
(b 165
(b 119
(b 176
(k 0xcab7514a72a247a6c8691e3387e27c84b9)
(k 0x102791949d49cdf57451566909b28a8b97c9bf25242809b26ea368aaaea29be2635751d374052732ad45463206590e2e1a98a168d9f2475199d8546431929e02e5))
(b 113
(b 71
(k 0x14b5d8ba950dda7a422e9c644a464ed5d010e64fa1684912909b281c9c25d3a71a46f914b486126c880da5217c9bf37)
(k 0x7ca5d0130c1c89e5398a49c9d404f937d5719d2e1054b3748919c7a122e35ca14338721ba44aed231e95a8097295))
(k 0x8cb764e650656291e4996e539121bb21415452e61240a55371274aa125388a2473b7ca36c3)))
(b 167
(b 149
(k 0x1ad0d255032424e8e5254d1938e3275371744ed3ccab52824d8970f447882791464227479355726faf435a1285ab64ba5e8aa06408655049d4241c69e2eafe3cc861ab1)
(k 0xbd48c2557a919722ec0c9d1c65e86b4ea960bd9096232b8e06bb))
(b 173
(k 0x23d16a3a82bd2d6588ca92aecc34042e6024aad422d01589860f2b31728c936a92dc972d5015eb94df)
(k 0x26f0934c6884eae4b542cb11638b96a668d146d5951c9d4251143562e56e9a661952fb48cbb0b971a1672a46395a701)))))
(b 155
(b 119
(b 142
(k 0xff274f922c852443593b0142c22eb148df288a16dd30cb50a39e552152c32e47f918ce8591688a5e80c0c29e1a81a7697a0213aa72e612ef)
(b 177
(k 0x1e5f258a02714d4f512ec6a02b09d2978bab3a6a8496722deb191a27c9ea1743edbb673ca02e3)
(b 167
(k 0xd6b93cca49d45cd148d013146ea1290a36669625a9ea63a02e3129504f25c96a0b93cc5d4f245ba147539e4b145d634bc4593a41ae592485513ed09505eb0d)
(k 0xf53dd6353cb140d1d444ff3bc545ee7485162e819e4e96e96a38dde5cca5010b92ddde8c8b57a992df))))
(b 111
(k 0x34c389f6969d2849fe3ed19859637cb2429e86a223cc2df61298bbed093e50b59b740d18682af9425ba8d96a7ba0281b8cd5)
(b 135
(k 0x2c685b8caf08cab4c985b1c9d334e137cc302eb8e167b9fe4ea526fad4a93bc0fb719ee793fd925aa466192ab3)
(b 123
(k 0xb7434d538c202b526dc653819a81245c691936b91c4ff29d9263be45b880c64f948dea40c852247111592b32a4ef)
(b 131
(k 0x97c0c9171a46c97c9deb929cdd)
(b 129
(b 95
(k 0xcae32bc212b722dc691ae4ff29cdf)
(k 0x22ccae32bc57972228ee7a9a693912b31c4a937c38d8e7c9360208e465718c64dbe572988fe539466f87a8f46f1349b9f2939125134c0ef37209e499a9e8195945cba1eb339b85cc34637c9956685))
(k 0xef080be5c6389f65495a0fb85b74a92168093a5395a3749d7ca5277952e342b1cb3254b7)))))))
(b 131
(b 149
(k 0x2125d85ccbd7a56bdc2f5765895a919c673c0ce13a429d7a3dd0d3ec146a73293a5ecbd767095eef12f6aa1717)
(b 161
(b 119
(k 0x22ea70857ca6e5c85a5aa050108329d3a8aa36688935aa45031336aa2e6fa5248aa4409165491e498409bc4f4448f1754ebb)
(b 154
(k 0x12f4ebe51730c68812309919adf22ead4a90d182a1214e8123cb527427cd6659b88124c84a1a94a466b101cba75f2bb)
(k 0x978e5aa54a8ebb345173e4245f256813ef935a74935a9125489b9ac892e4933e4a39f29ba74ad5d95f05)))
(k 0xe35db241bd4ebd1fc9b48c09fb4a6657a422ce9d45d375cb8df2749da91b8503)))
(b 135
(b 171
(k 0x4ce16e33150552c3e586174b51ac6d109719129199576639be0e6a72cc39be4df5ebbd19)
(b 167
(b 99
(k 0x32b74b795e56b1ce12469784bcc2c3229ba38cbd374baef1415e992484f72cc656e9c34f)
(k 0x5abbcc93149b2ccc711758d4f425baa9922709de6396b2f48c25f2322942478ba62a366385048b0952d1723c5d46cc75e902c3))
(k 0x53df636a2e4eb74ed3fcc30dd5a97697a125e876c145996ae331471a2e84af586414b34dcfb3dcff4252f08330e1a97c553aef)))
(b 123
(k 0x5ac24a17a98e254b3116061671777962d3)
(b 171
k0
(b 141
k0
(b 167
(b 99
(k 0xb94bcaf2b523022bbedea7aed172c48bad6229ea3bc459782e5232f51d531e445a7af4e1063d8c796e9ea5882fac4e19783caf4b11c4fb1fd15194e1a7b2537)
(k 0x865dda45f53d15979361774f204912c51710942886339ea5d5eb74b531ce1))
(k 0x97afe9d77962a79be859d2dd)))))))))⟩,
⟨(b 123
(b 112
(b 141
(b 89
(k 0x14ef144c510ea78a0f5b24e78ade87a5e13e751be8e4922e818979be4e8da0e9f9de6b9da5d24e3493e77a644dd4544d316ba068884fcc5454741d636d7295de0caa728c99254a549612db)
(b 95
(k 0x3c491294510a7a3a366b9a48136c4d83fa23371ece73152527d024dce743cf735c9f29cd2f913699)
(k 0x1ba690e71a4ee3c8a28894e32be40f23bbe50253a4e34a36195dea511f9b86a4bd27778b281a1e838a71749f205ae910a744c9f17c8f165ae4d8f299)))
(b 156
(k 0x99a3df289899be5135a93677b44849ca992241525d3e8f24d8ea4a8c21525d1d48905d89a3e3aa748fa54de529094d46f4b52526c10333548ee528e34d9e5f2dd)
(b 161
(b 81
(k 0x13368ad49b084a9c7568a44f901a4a6dd5151e45912818a2224eaa91223b936a5053b44fa99)
(k 0x4241d51247916a91b650461224571fcc52e82da7d1f38cea9107d5398a3f89a4485d13489898a73b5c63a93e99))
(k 0x4a4e51095a5755151394a32989aa15240996665a533425f2dd3ac99))))
(b 113
(k 0x284518ba50b7c7939ceb4a450b54d108f5486ea4c7b738e743cdf5087b27ca3062a851e4f9a251975de72be4808899547f27d29689ea6394299)
(b 114
(b 97
(b 141
(k 0xf937a62a2c543cd131bd251ee2a8f80cf2d76a2a6f20db67bb5c454455113dbe5271887b449eeef)
(k 0x424d7112db47c913944d5aeb19ee449ca833d4c737c791de0f66d1fc418de3f9eea7a4e47955011e5ae6fa84e7))
(k 0x9153bbc79274810ef6fb1c3f883a74817c94a77829cce479264aa24a56da3e48b4c40a3e6b87f3bdf2379c6529be23c9891e5510c7c9ae2a9bdb6a1))
(k 0x425da77a241def92250369a649d084b6cf92549f355a6a524414a796d9be4c9eea91024c8dd6a9be13e54974811fc992544994e12f77a24fe84a95b6a1))))
(b 120
k0
(b 113
(b 101
k0
(b 135
(b 116
(k 0x5b4ea7c751fca50694593e7588b244fe3e94a089be4c23f96c7d02b8d305478f93f94c73a2d3ab3)
(b 86
(k 0x1473727c122f31fd3144d33011b49d43c0f34c56e9927ca380a1f0b39d290f67ba524fa22899528aa12212a32647f584e727ddef9)
(k 0x5d22c7f38c9d2a444e664c8e64585d2049538c9922df2b3027e027b9ce7297481294755987b9cab33bc9f7c9e50b)))
(k 0xb9404152a55c9063e94680bacd5264ef0994e9aa85b94e1)))
(b 125
(b 116
(b 103
(b 142
(k 0x2227f038c45294ebc469222929ae348f378aa4ef)
(k 0x56b8c7f25ca93c41ad520b6a92262ba6ce34e8fe56be4719e68f9ca6e9de4d9529489d0cd2548cef1a51338df29909d3892e359f6778c679872a44eb404fedf))
(b 99
(b 97
(k 0x72cdce3375174044de2a7d9c6d7)
(k 0x398d6d31455287071bad3691a2a388fe75078aa4ba388de98a4a153273a9f6df095088aa5a6f91951748cd7438919fd1740a027287cc44d7424dd4fc71394ead5))
(k 0x23c48cdf3aaa4812b4548ea11592add372a4da9916e6a9be70a0222247aa50b37de2489d695)))
(b 108
(b 167
(k 0x174f64aa84e725ceb2a4991d64b95250829ddf1d4fd153cda6a53941ed421ed2e8a89b1ed09454a92641ee1297699c69d)
(k 0x1029578c55a6a303e8ba3d9e247c55a6d725ceb39439de638c9528c973c5ae759ca1c53f48c7b2a5153c4a138d4b0b))
(k 0x79c554647b4c42546eb2640d2f34a94e174a31f5423a9be548d347c25e2a7d9c7012a532d73941edae1eca125dbe7189711562a124562276b4cf339ce3285f29d)))
(b 105
(b 112
(b 116
(k 0x38b14a5194951f47522c0d3136e8e24a8fa45a747f0388ca4aa750f1fcd21f26927cea4149d1fd4122cfb39d090714b53b132ec0c374d78f87f1949f7c9e27787cb14fa81)
(b 161
(k 0x299e51e45922409742665d1cd1e489324f994a51134c9221fe2a9393e5386eb6c911d4a7a285b94f33195027d)
(k 0x1bb1f5a5032544751f514a64a84e8fa5d1448125666226f98789944c3f8fa879e333206aba26879023c4811f666f932b9cd7)))
(b 116
(k 0x1133c426681328d6899ce1ee9d2044558a5b8d65d44e5284be4a504c523055551177884a3cf18993b4b53d45513035c250e3e8ca3a9134fca5f2db)
(k 0xef264e70997c80c5327d0813e8ca4491edb778bab7)))
(k 0x1153dc7951453254e55b9ce9924426c773bdbab32244ea3e10577a45b68aa16448fab9)))))),
(b 147
(b 161
(b 178
(b 96
(k 0x1219290248848a652372af4d134c62a6248cbd3749d9093eb5)
(b 85
(k 0x314a71c4d1224cd394d32bcb3035c856e6286b1fc7953946b53ac29cf25b99608356bd6426291e44848a9cad224d6bd)
(b 217
(k 0x1062c96a53a12bb09d368b2849962826f7aaf4cd344eb14f488359bc5949576449a628d6a6890a66b74e5)
(k 0x395212b4395224ca2ebd2bc424ca479a6bb0b79194ea891e87a2282a622eadd43d3e62ad4eb))))
(b 160
(b 119
(k 0x82adca74247b26c14f2384a0b4509184a4a87a2e69a225acbc84a46699164950941511504d34891e6b11b44a124894e81)
(k 0x1a6c3204ad20a8d9f287a124989bc250f53aecaf246809372752382a22518bb48e1eb5))
(k 0x11b5e8bb87a2afb29c6e94e909123f9261fc3fa9c891ec8f2052124d7b093ac224bd5c91662a5e106b924c8b5d92e569665490214e479728306125d3e6b13d6b05)))
(b 165
(b 113
(b 167
(k 0x12576a12a0972276e3406426b1772f1ba90a465ea042429d86a0297)
(k 0x859ca6c9bf39404415be86c6c5151e434ed514fe5cc248ca0a5c98a6cc548a872a64c5456329f99a4250148dda202e54fc6755d2f2b2a723c1e5ba809b24ea5e1b21))
(b 131
(k 0xe55ec64ed364e30f237a12a59b24595e5cb74f9)
(b 119
(b 141
(k 0x90a131941482a16dd0a8c355590c6d15)
(k 0x10d6e9f3411017ca7e8d9b28a9bf251458583cd5c05392e79acb74a914717214fe1a8d890c6602e507f3b53228a628691280898ab4a723c9b24d059097309))
(k 0x72adc86a0a90a4684a362768f0f992890c66128a995babb2a489))))
(b 149
(b 167
(k 0x14f2053b0a73550924c57909365c9e42a30d5054f4752535aec2ed8a13b2127d5b205093154186832a74972c425d3e5c9e5aab5)
(k 0x53c8145c5162e90a362d61e2c54f2ccd907971a1e579668b11bb4a1f0d72becbb))
(k 0xc280a46e5123849238797aed1019197af90fb1025abb49d2c61e6f8bd0d69d52d0f4052f505f2bb0bd37e169092a8d9f607945a1a5a9330130cb72c5ca82b4ceb))))
(b 167
(b 129
(k 0x2f5170b3a09365057a810b5719363f916758da4e9869fbd4c748cbb0b523dc63f9362168f5e88f2d46aa1a2e90ea08f26d9fa2e08ab32dcaf2c4bb878a7c34bb2bcb126c31e9e369367aaf53add)
(b 149
(b 117
(k 0x9cc2c77c252143442dc6a3a9a919f610ae3878b542d1d435094689943d094353a6b)
(k 0x396167a95e5a9b517056b948d85a1453d4785ac45a4b22e64649932a3a9e29f9f3562e9d0f224b0b45cda2e96a849ea2b44861a794ed0948dca109728bad53dd213d4779726f98e9091e7ac353abd))
(b 117
k0
(k 0xa5c340d6812d4514ea02429863882057b2f0ed50e5e9d25e40c8d22091a0af54b0e5230e329d3a3f90ab57ab34b142c30c86a5a91c04f545d0b5e9627d8c32c4ad4ecf548c91c2c4be130171b1ceb))))
(b 155
(b 177
(k 0x514b54ca1e74b44712f4913fcf50de5a94e45a7a58b4ca91468c94e6a95249871464d56ea1e0976f9ab013ecf52a57a484fb2a70148cd171b1ceb)
(b 142
(b 159
k0
(b 125
(k 0xa75ea2eff2e49b1fcb143c851ba8cbd4e31c621ae32f45d4e8ce42a1e45bbc38d725e8e20e2af8c92f01)
(k 0x91a45729930c6129cb51c42657add2c414f235a9ba22d1743425e4991bfd111971a471adc057ad3)))
(k 0x9929c7117ad32a4b12d42dcff466468d8a8c8cb718e5ac6493808993fdea879d6df)))
(b 159
(k 0x868714350b5ea2e58b7421eb345e0a2f517859fec9)
(b 149
(k 0x1aaef42c29ef74fe1627f0d235092751777b44f51177796e58884bdcf585b34214bb38cfb23ce76899a10943c2cd5274cd7b9d30f)
(b 161
(b 131
(k 0x13a3c9a261a64a9214713d4a3082ae53242a0204ec165eb9488e27ab550f)
(k 0x1bec321a18abb084cbcd6bd46c716a96a5b96701053c3515265665182d56f0545d256f98a21a4d10f71a3c53a2b091c6358ba49a0297ad576d1))
(k 0x63b7cd506b6f9ee8598e8d9d2bd0bd80a2a2d50b354b929cb738ca366976f543cd1)))))))⟩⟩,
⟨⟨(b 141
(b 119
(b 81
(k 0x1da7cab44dacc8f2ecc707f729de3e9f28296eab06d326066ea029588b2143f1ecab2ce1624649b1cb30ec4f22df23dc8f1217bb548b03f2c8f627916b34addea7)
(b 161
(k 0x3554e559665da567cc3c22c5956942558d6a088b2cd4ee9049d049d5d9362cc6d2148b23d4ec3)
(k 0x10f7f9649795a48d0f08b97b0cb25dbe4dd206879ca7d9da15a38aac8f1a4bb2c4a131dd30b061c0dce7d9da7b9bac9036aecad81a025898e538e937dcb2b)))
(b 111
(k 0xc90275c2a38c87b9ad92e53a5051c24e98aa0a5aad8d25bbe4146a9105ca0d6e52a4e12dc9d4acb25d81453af94acfb42cc92a58f0f)
(b 123
(k 0x64c0c1bc715b9661572cacd4eef1232c8712ed41274934bcb377be4c7)
(k 0x7ca750f37cb328cc536ca12dc3e9da146ef1ac4150c697caecad2a40f2f74054e26e790a33bccb538e2e543d6e8297663887a9c16646878f243dc2b731df2ab))))
(b 129
(b 155
(b 112
(k 0x29c5d0c4911c44d881944ab43d4e3e8be8484dbdcef3ecff0b4e2793741fd4e38a8c708fe719bab9)
(k 0xb107fb1d035c962df3ecf729c384106f742b1c8b1f44b254eb5c8e253853bdd0358a8c45c7d3847bac4df4c4fb2f4e221f333eca33bce1639225c9232e4b137c0f2b1bbaf4e33ee06ab))
(b 159
(k 0x414b3354dd2a666733dd0f28cef42cab1de1ff333bce150886ae5ba58a3c13150ae4ef2a4b15183fadc9b22c9323d5648986146a129cb14bd6709)
(k 0x2e4a34950f4cc9d0d18499a16666b74bb31cb136517485037bb84e73ecff25e5ca2e539525b89e9eea30718bacd09285272dd865584e91e87a9cab284bb1664d9424795663ae57aef)))
(b 125
(b 155
(b 119
(k 0x4acd67912b7c8a0cad0b3c85aa71a491085a3e56b10077198ba5cf25890a34922ab)
(k 0x2a5d23cc8d0f2150b0857c93a6f95651abc0ae35b75232447f518ea879c61c2dd48cfb3fcef244a94eae414ee1b992b29ce33861e3853ab1))
(b 153
(b 167
(k 0x10f47aacb9424087d3cd6e34798a8bac4518a7b8cc525ce91e4a3589260f26f579961365d1bd4d3dc4b056e30e380a0a94a2e3f02b48cbc1760a87aaa209223cd6c88a0a4e5ee949ad729d)
(k 0x29e728f274e911e6f95e55b44629c655c04ef))
(k 0x1e6d62ca3c9d09d414e324c9728cf257976918d262cac26d725e93a23ca32bc12ebd3c9772b56df2dd1172457222e792ed7a85bbca9)))
(b 149
(b 117
(b 167
(k 0x411a52123cbd0694e9036892a9d824af4e34151d0e54d4565f2b1294fe868aa1ee1097cad3aef)
(k 0x504d1424bd09f4795a6897b052742565685899aa5092752f7092f42d7a2130b68bdce70d28597aad9c30136c4eaae15abd978fa70952ef))
(b 119
(b 81
(k 0x20a7796e9d11715df28591e4eab44e87e47890ce5aa81a16a710153a16729f28183bcb2a71a2f922d0325656b3)
(k 0x2151ef91a274c2cef3ac249de9d0b984865cbcdf354f9778016cb97ace161deb313af940cad42e5691))
(k 0x5cbe4212b92cd177c9d72b0b984a2f0b1365b98a579d23e5054450b40d175cb842cc212a35cbdd15485333a4df7094e0adbad724aacce982aa47b853bdc1fdee82916b95492a5095ecd)))
(b 153
(b 117
(k 0x20a95109358ea87b8d190ea248ca4aa6e87adc12f5cb8df27ba3277a1e9d)
(k 0x55acc6526618a65394a781aa40a293a66eb1347529c9d849be748932de060eb5cadc9329cc51054bd7259a74e37ca844e80a27f54a8cf91c4a143d6ecd))
(k 0x84962569257a6d85399a6db94bb54a170316e13784adc0e4ca4ea56c55d94e72891adc5b94e619c6549569143c7113a5485cc249d43d6e13a54c250f43503718ad5eaed9aef)))))),
(b 111
(b 89
(k 0x3dc3c6911d7790e988c65ea0e3cd29454db4c5093aa8c6f2e49526c0f57f2d455728da99)
(b 119
(k 0x1dcba78acc0cb012cc7717516991d4314fa4a8ee228a23cc8b1950f424ef3a85f1947b1dd32a30f22127d394f9109279f27b349e24a872228738f64193c7711b175c6349bd329b)
(b 124
(k 0xfb1fa0d3e4594648994a50a546d16409d2439067c8d27d1de40cf11a5464ccf93954f47d074f897bbd4a7102461f3349d032e8a31ecdb1dd032e5021553295)
(k 0x10918410295879f277a7c8b0ba6d8e209a691c5ca4a9668a83e9a4617c9de9b0ef329c612f9ebbcf9388ef294913e932454e322a0ef3d41e1e81a36aba7cf92656a75))))
(b 116
(b 100
(k 0x3eca891e16e52599ca8a9f7053cc6e872a4f29455123cd033bcea35a2c2a4ea40be513)
(k 0x7578a2c4791237ab48744c38a0a47902329064492a11e693c4653e8929d44a5e6690bd8198a44bc5160fa8789aa42065e1166eaccd27c88a7890e89a6c495ba899062267121c8f394fa4a936a5))
(b 156
(b 167
(k 0x8f26c24d52518ca3a88b24c9bbc91c990a928e1e4c840a52e34dbdc26d7ae5)
(b 181
(k 0xef43c6508351b95032d426cef3889a8796a93)
(b 202
(k 0x1f44740c1071d77a3e74a07790a34191ea8aba81a5a4aa8b370a37893256a24529323cd1d5196ae5)
(k 0x4787a0469102e54041365d6e9ca5a91277832c95114248fb8e661f4e50e5599e50120c892d49491265a5a644de12819261c7090fb0f2d5033c438e1e8924e66ed))))
(b 161
(b 76
(k 0x1b47d15465394fb455130a0c25c6898eeb3212718c22ba6c205e223cfa6191226cba3a926a90898a9361133d799f2768195135ba64910f68984ab4455123a91524df64c844974651c475799f29f)
(b 86
(k 0x1130c515ce28490e89a8c9124c9b1379ea2676a9422a43adcc523cf6203154d51d71a6445889c547b799f6889f29f)
(k 0x8993f314242d662888fa5491e409e3332624f8d649a6c4ca2676a127c844e36db3c4f988c7422e2a84a3689a22f3)))
(b 166
(k 0x1293bacc264de4f9e651d1410982acd7a268c21c64fca5113cdf29b2241c709a2a1e889363cd514d5f21455b98a9926ca2a268dbcd035a44dbe65283)
(k 0x13d79a12a2a2a88adc3cca687a2247a943cce23a98aa326c455327da2638a229f))))))⟩,
⟨(b 129
(b 155
(b 116
(k 0x12b114a42549f6ca433141cfb38ce93c44a91e4393148d07524ef319c659c1448ee61a49f829f624ea941cfb789c6f90ce3591e4f8ee4b8f299)
(k 0x24f2343c265825193e4a84a9a4b353a1e7909728cf287a0eef3a4439264a8fe032ba64677a4c992548a3c8439f24a9eaa90f9439ea4ac8c793bcd221af511774c1c793bcf611f314453ed9))
(b 113
(k 0x1a61e83b9c73a1e98a4e0e9839062677a5c0f2754fd334ddea44c953d5f277898a4c8f25c9508f9892ef527e0ed90e32cc694792a4b839914751f46b1e53eb9)
(b 92
(k 0x1f274a5d0f1133a69e7592a4d529174e926e4fc44957c8f2d90ea788fa758ba349c2719324a8f118ce322216abe42a42709a444505309524ca7df2b9)
(k 0x1263f8f64cb64a33bc4c5c2919529a9323ca5c81a1e89853db2779145d38c9f44e0e7085cbed291df05265213dce17c877c8c83b650f3dc1c53e429124aae46c8ea4c9e62e73))))
(b 125
(b 96
(b 134
(k 0x86bd529464f109ece62a87b9cfb03ae2af528d0f2a829ba4f528d5245d373ed0b43c94a62eb3cc4c1666e5a94a7893b3ec3a66e87b6cd21cc04e1)
(b 155
(k 0x1a4a53a42520274a9e1058cb6cef9c9f7370e436e26779530f0899c5ea87874c5cf5549de7d9d4f9)
(k 0x8dbad01264a93e4e105392b333e4e134932528ea8f0311e4ea758f61d2ef1e4f59b8359d47b478789e4e11150139c5c7a9de10a69266027c8721ea69295d61013f9a47936c453be1eb5)))
(b 101
(k 0x1473375a04f521c3ad46cf0a9438ba3c8e32ec851fd13878f73ad463da3ce9)
(b 146
(k 0x7b7492a4090aad21c4295a9f9c25d9de2d50f226e921cbb6d8eb254e943cf154a4c1b713969523c52a5a8f68f)
(k 0xeb429a4b52a4993bc2173745e72809d287834ad40d28553932e5101348ea879d68f205ee38c0f70f2554e408a743bad173c41d6691759e40a8c99739e493))))
(b 113
(b 146
(k 0x6910322a029527c11e631cc9f82a0680ae446531828f693891c64ed4460e81ba44369283a4e9b9da26e794cd0141c4549e42f5)
(k 0xe943d213d50726445ca543cf2ef11495101349c64f8452941fc97256626912e9f38e0a2dd32b9))
(k 0x204409274dd0f4791213e653c52ad941c2248a348fa3a888b65070319d63674c4c4dd0731c151eb9)))),
(b 131
(b 164
(k 0xef51aecb12fc8b29c932e47f1456349327d6a5883f8ea695c9c42257658a1c5d97e4995a539727cc2485b5c24e909dd474f489195454556a1123ba7d76246f94552927d729d)
(k 0x14d7f217c9f68ca9cb12e48924ce73b4ef0ef27d15449f28f82e6529096261be5454ad154e9af05090aa695a06f74047d1333ebbd768a8ef414e75c94edd))
(b 111
(b 164
(k 0x22c9e4fad4b91dc4bdde729f299a06b69c41c5de4a5f2998e530d1281a1c4bdde7c9ca359aa998692347b44c242d6661736d4cd2f7c9128aa569d)
(k 0x4fbe4892d4ef4551940c455de739ca2e49a9724392b37415f2b70e290a3e5ca66739da9b9ee8a88a9c4875547b20d3747dde4542752e8fcb535065a992e77afe43953371edf2c5))
(b 123
(b 114
(k 0xd6f946a3c1c60612184a3c41bcd0539df253039e7b0339576349b68aa244b5da98a4288a0220c8d799ee20c8f1bc9d7c9cad70752251a929e6ef)
(b 104
(k 0x266729464dacd153cc4de2290a12969e64dbe482bbcd7)
(k 0x27cef27443a128926c7792d144f912d389124aa358a8ca12b324c459264489f4ea123f862cdc7b27d060f93bc8d351d4ef224478ee9d4247f46ad4bf)))
(b 143
k0
(b 113
(b 155
(k 0x1134742c5d1b4951dcf91f4484f662a6e7da824fa3279a0cef085414b7228b7849e64f84794c831ad3a3fae490a06a2891aec7545d19c686d38890b14a74666a4861225290a3cf91dd3a8d)
(k 0x1493ea0c8f1ec6503dbbe2b011ce7993e20c9f9095a8888b1dc835c8771ea3cea6651fc4593e358feb93a814d1a28c84775b44de52b947a029d))
(b 155
(k 0x8981a5485465093cc692947d10a2aa0611f2170a622b6b91951f528fadd2863492181a663e8f97094a9d)
(k 0xfa528ca9b91a7986520cb91f5334ebe427d723ba4210947dde651a47b5291a4a841dad09444b96db7489)))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x80000000040040500000000000000000000000000000000, 0x40000000000000000000000020820820821b00c2082002000000000000000000000000) ∧
ClosedState 279 (0x80040240110000000000000000000000000000000, 0x40000000000000000000000000000020821b04c208a000000000000000000000000000)) ∧
(ClosedState 279 (0x2000040040500200000000000000000000000000000, 0x40000000000000000000000000000020821b80c2082000000000000000000000000000) ∧
ClosedState 279 (0x80040040110200000000000000000000000000000, 0x40000000000000000000000000020028823b06e2082000000000000000000000000000))) ∧
((ClosedState 279 (0x2040040110000000000000000000000000000000, 0x40000000000000000000000000000000821b84ca08a800000000000000000000000000) ∧
ClosedState 279 (0x80000040240500000000000000000000000000000000, 0x40000000000000000000000020020820821b00c2082002000000000000000000000000)) ∧
(ClosedState 279 (0x2000000040040500000000000000000000000000000000, 0x40000000000000000000000000020820821b00c2082082080000000000000000000000) ∧
ClosedState 279 (0x2000000040050100000000000080000000000000000000, 0x40000000000000000000000000820820821a00c2082080000000000000000000000000)))) ∧
(((ClosedState 279 (0x80000000040050100000080000000000000000000000000, 0x40000000000000000000000020820820821a00c2082002000000000000000000000000) ∧
ClosedState 279 (0x2000040040110000000000000000000000000000000, 0x40000000000000000000000000000820821b04c2082082082000080000000000000000)) ∧
(ClosedState 279 (0x2040040118020000000000000000000000000000, 0x40000000000000000000000000000000821b04c2082000000000000000000000000000) ∧
ClosedState 279 (0x40050100000000000000000000000000000000, 0x40000000000000000000020820820820821a00c2082080000000000000000000000000))) ∧
((ClosedState 279 (0x80040040500200000000000000000000000000000, 0x40000000000000000000000000020020823b00c2082000000000000000000000000000) ∧
ClosedState 279 (0x2000000000000040050100000080000000000000000000000000, 0x40000000000000000000020820820820821a00c2082000000000000000000000000000)) ∧
(ClosedState 279 (0x2000040040118000000080000000000000000000000, 0x40000000000000000000000000000820821b04c2082000000000000000000000000000) ∧
ClosedState 279 (0x2080040040110200000000000000000000000000000, 0x40000000000000000000000000000028823b06e2082000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 85
(b 161
(b 119
(b 154
(k 0x3dc5c2a2dd909ce425f28a9da8f2c4c719c29cf25898eab122b308f195526394abb)
(b 160
(k 0x84d24a75b54b3cd0f48c1430948db6669ec5499a1173c916a9424b72ccbb2c4a56dcdc8d)
(b 142
(k 0xdb90a9c868b929e134914e509627b0539e5ba588978cea7294eb2c522508a55da3491afa8493687aaaa0890c254f25)
(k 0x3daacbb0aca22a784a6290a3c48acc2cd5b46862a2c7f25cb3a4811f2154b6c932e4e737cab2ce6e0dd6fe8d152ecab2ccf931e4a28257234b31fd2531492c45490832ba927ca1655c854f0d))))
(b 131
(b 111
(k 0x1230f1d4df354a327cf32ec24556e3)
(k 0x71956a9294f337cdb1f2b9384753740f2ed24485559467086f494dd22ee311728c9a70cdd52b721e3a8479d49b2a5c6518155f29b9568f21c9328c7d2456ebb))
(b 125
(k 0xdb9bab51729d0f2e4a13e4eb0c55d9f26e9d6a5084ab5ca71916499427ca1e429764698aab18a729e6719f20db5395c8d1ece13ccb738e1e14f0938dd6b1)
(k 0x10f0f99ba1eb722cb9554d7504930a7718ab244e14dc2562909759510b3878f6b713717e1a7ba96889f2c569ac4435f209aa543d8a10990bb4931377d9ea92a628ea2a81a2291b15b6709e671aecdd))))
(b 153
(b 131
(k 0x9d01fd52a31edee47add153b4bf37c14f90a52e37cac47c9e676a1e4dd0f3ccb145413a9f90be5c6bb)
(k 0x11e6b847ae4a31ec81acd4272bdced079be523242b74c4e37b838cd57ca748f37c953ad72c7081a35eebb098bcdda2cce33cd3b7c9d28aa061ae6aa3428e6ea6be4394f962acce32edeeb1))
(b 141
(b 167
(k 0x91adcb13142c53e61c3cdd2465b859a9e965c9766e9e443df6ada0a94a423fa9a4da2b1b1212ed8a5b9369ba462dd215548d1d54b27c7d2e52d24d566b8b14fc7d2745559cd7879baa9)
(k 0x21eb185bdced1622a4d74bd05484bb31dee26e5baacb3274b176a166a9b674c0c52956242b743d9af50b72cd56528852949d5d99a0b72cbdc27566539b71b42d62e5))
(b 149
(b 131
(k 0x48d0d0a979ae51538cdf36cc3071a9d3b4964240daa5b9726faf4bf)
(b 119
(b 166
(k 0x91cae127b2e4532a41c67954942263054e61652a3c2354e4e952d5085509864894e4ea222358d575335d54552c99a9d371ecf2b3)
(k 0xf90f3989c61e53b4ace37cae45384ecf28d284b92a5f26da16599d275c249d96685a1a3e9bee7))
(k 0x1e442dee212b32e5f2a122ca711e629667384e5ee99be5093cd0b5caa4245ee4687942ceb5cb1cdb0599ce50953097c84cdf2978fab3484bf0f28297ea946cc77ba3ac3)))
(b 125
(b 159
(k 0x1093da36ab0ad84946b1474972e40bd47bde125c9cb0b)
(k 0x58bcd032b4b93e4e330d23076c6d0b2b4bd3a61281a3adb0555571752cb17b9c6a39b608d559e4a59d848dee791aa51ac49136e56162e32e616e5))
(b 159
k0
(b 165
(k 0x30c5591b1e49d5ba5608f53b8cdf5e93e0771bcb95ea749326c1d5c64ea7ca35d85fa1453c5d232942deaa53be453890b8d41495b624a3f5d832aed1e6faf552cd)
(k 0x246f738cb15151d3cced06b55a3a2e48f484b184829d6247aacd528cb37bb5ce70cd8d9d2689ee91a162f55b2c45e87b9f29d28cb1669cf1b4ec79c2dcabb))))))))
(b 91
(b 153
(b 117
(k 0x105445ee87a0276a744956e828ea8c9da49a1e798819f28f2fcb926dc63dd371950f1593de42f94eb342629d40d191294853182b75eee5)
(b 125
(k 0x38d117c9ca79bdc0adc85f2f74e9ae85a1e799c6809beb909bbdd8a8c8ea8796e18af94e9be799c6b1)
(k 0x2e51e81bdc11eb72e440d3a6b9f2b37ba66a13942327f519423d8e24e97e719da6f9225cb341cad7489053e5a6799c63c92a77a1eb1)))
(b 161
(b 125
(b 119
(k 0xa37ba032542c915045d9469191e3cc241cc5c2c62e28833c243148829dab1742d233c884a94ab3ed0d40d76e5)
(k 0x1768f30cb72a44356e6e94edb2acb145c116b1629ba21adb2acb15bb4c798bb2dca74366e146b12ac3154abb8785da9646e5))
(b 117
(k 0x72c3c75065769568781961ea94bd9a799cab72469ba02589f2878b172b147ca12978ea72b8c72af42f48b2a64210dab9aca97c8fa17b094051156e5edd)
(b 141
(k 0x1daa095a88a1ea72c47b99a5487c9233743d31444e755962b70e26196e568f2549f252942c51f286a429799add)
(b 105
(k 0x29cc33742ae46799ba718ca619727cb34eb)
(b 101
(k 0x14f234848b21648b74919ae6e8dd5e9e671b0cab)
(k 0x424cd020a9cdaa18fa52af473072a9d566694a6d98a87a466e81bc6553accb12fd8614eab11680a47091cc15d46cd0b35391197b7475a6a338f291b957a91))))))
(b 105
(b 149
(k 0x22e73b34c738ceb047c2cb33ae0a424cd538fa63bdce90919551d2e4e734f161eebb0de539d7094cd1739cd3a192e81925434c730d0934eb6f9)
(b 159
k0
(b 141
(k 0xd75bd6cb126662a1e2882ae7e6bcdc7527490c3e8681839d6eab31cc5918ab57c7f1d493274c5adbe4db)
(k 0xdb5bc2cf92ec96a4638db6559626382dd56cd47429e468ca0a7d9e66aa53090a35b95659bddaf03))))
(b 177
(b 159
k0
(b 149
(k 0x59b8ca5334979ee42a026891e8b9ca3dd09394f2bd0e745811ef75ec1521848989c6f372aecd30a523d255e884a9602749b62e5ca8b9a6c7)
(k 0x2f47d85ebdcf3091a8de65bc25ae748b1294ab2dc7948ca749d1d72b1ced3344de066396262a4672a1ed3)))
(b 193
(b 125
(k 0xd72f5012e4b110171b6c2c5ee5cb94d32466e972589b622e91bddca699e4bb)
(k 0x2125e986f92cccd45c4bc5928dee9104edc6bd7ca0666a2e7921212f5e92a229a2f739cf3504794cdba76aecb1157818b27299a508f2d3))
(b 81
(b 149
(k 0xc345ceb3dcdb35ccd294bb053b8e02d106b5d97a4ba2e52be41ef055d9a28b94e8c99ae50f76a9765c96ec7)
(k 0x8188b8f32acb9adb161cc8dca5d98658a02c736c4e9ca529ae0e55fa02a75583e4deb763b4ceb))
(k 0x7cb45172025ba466d972c72fcab334b1244e5162389228b942669ae619b66eb4ceb)))))))
(b 141
(b 161
(k 0xad0ed2ec412a66e3eadc9f1fc56e1a56d4935696292bb918659bb142ecca538215730d638fa5092266952dd)
(k 0xd70a5aad1b76c04c7274e73ecc53d4166b17b98e5d862c15233cb94a91f65b93a9b848d56a72dcf25d98e05cb1d3b0548c358ca3e89a3a92e38b1552f9166858f25d9ce749f2088d6d8e94be552dd))
(b 125
(b 161
(k 0x126539c7090855c9d62edc63da3c859725690a5882430b71a1a8342576e5)
(k 0x1092130b0f78487b4b95a2028f45cf53e485274276f9479ea71a2e84aa572dd2c41c6f74796225cb984bac2f52e0f371c2d7242d62e5))
(b 149
(b 117
(k 0x3bc23e127ac84a12e53d274bf39411eb97a84c5ca22ae49f1364f9e5ee749e705123090b95ef3b39cf2109195eeb939c9d54942958195cf25434f72fddef9)
(b 105
(k 0x47bdc3291e82af4479165b972cd2fcc304edee77a3d7af9)
(k 0x66c6c9702bb357a8b0ef5e9aa59a9c1b51684a2e3d9f25f99a3e48f619a2a10e52e4db8294e6295a5b97e414848ca4ea2ef922d860db1c994df28c7b3e43e5aabf0f76a87e9d0b3829167cb957a79)))
(b 117
(k 0x20dda62bbce32c49d2e4d12127ba76919ea85b94f9)
(k 0x14c8f5f832c949d1fcad2dcbf54922cd2e4ab3ace50919c465668eb24a849da4797ebd212c30575e96e589c606b55c949f38d4ecd4886d91671af4b150bbcd1))))))),
(b 117
(b 95
(b 97
(b 143
(k 0x10b41d5b225034ec5ca8e23283d7e762068ca2a7595a62db09e37accff)
(b 88
(k 0x1525c912598ef2913c7b123548c244a62ff)
(b 55
(k 0x11a6b23c8b29477116b306753a4c731ec31de6126c76e9ca4487331ca92e6068587ba344b24cb39987cc8d337f8f761)
(k 0x1474697247c0cdd2a4f933c47a629186b10d312a837ca47317552c70a92358e4496733037aa58e7ca66ff))))
(b 169
(k 0x8aa1f3746471374456e2f9129819ba96a2a9f9fe2a5f287a344a4dd4fd8e9393e7f9234553f2a4ff1adf2a508ad152d3fd8e285159fa5e043ca552c759d2f4de0625f294ad4793854a761e5d)
(b 193
(b 125
(k 0x3ab5c4a4624689d43ca22694a1fe3ad1d37135274fd0f2eaa50b)
(k 0xf275164a911940d2743f0635d031649d30c1440de6ed081b6cea2894a1d4e246952d91fe819ba538dd2066e9b67548d3f2ca172f))
(b 217
(b 89
(k 0x51d15405074ed570458c8de1ec9c5998e7ba0eb3c0c598de4990e7698e8d10e379163d9465992616729454ff6c9da5d)
(k 0x145230933aa66389ae08a933dc71234b32964679274dd4ec49e46818061fe24c0cea1bc751cd3a234d929dbaa9))
(k 0x28b23165034bcd72747942c3a82eccc213650f29d524bc592a4211ae549d4f9124a5236764bca50848d85dcc374e26ba1e2e4ff31d0f037a7716879ff33548f211e7ca0f371af231f70f4c61651)))))
(b 103
(b 161
(b 195
(k 0xfd35934a12e47d11d88a6e7ebe40726d2da9c0ba9d1c8921b5fa9ba0c6199ea09e62c71d2e4c391879a2b874450795888a3a5d7eab671)
(b 74
(k 0x107949326d1f494a16d922c47e5292a56919e68883f68e5d4dd0b8eb1c4a61a41d378ea768f9fa7ba467f9f6f9)
(b 206
(k 0x28c8b29c28d8e839da83)
(b 217
(k 0x1b4d93949941c1b53a50836c752b38c148b11d8fa2a51a4e0ab299ba16c7)
(k 0x24ec32e4791c48ea3ca71079482b8e8f27ea2a8311d478ee20f273f52b47d0653820d7295ca43e64e9fa531dc38fc11e876e94e24ce22698e4a51d51d114ed1547d0b48cfd4193255)))))
(b 149
(k 0xda991e4772a47d07e9de32d9139474fd54a56062878aa027db1c2e5275485caa63a96a4a8fa468a88ebcdfaf9)
(b 167
(k 0x26f114151f4751541d1348c0a4714388f1f4715caa4073155c8d628cc251d2f91a6f0b1728e9b659a2a51986fd)
(b 125
(k 0x5c94643aa49ba7efd29c8308d3591e418499a48720ce2539332b029388aa3091a0e29321c83234e51c9330b)
(k 0x1e4fd2e44acf27ec9c2a60a4c84d85a26216899b3393894ee507759906318f21b641286561154198d133661614624cbc79246228fa6cabe106399794f0b274e2d7)))))
(b 143
(b 97
(b 112
(k 0x5237a2ca128ca7)
(b 147
(k 0x3ccac7d474a311d51a5286a322a8fa8306d4f882cad0344d074e8fab9)
(k 0x13ab90a3419722685cd7d012528acbcea228f21aca32e52b06e9ad723c8e4daef2147d10b498b220c6f8aa322e60e4f9f655)))
(b 99
(k 0x2cca325e206db41cb3454512c94f2b0f93a8f63b9464593e08b29ae4ed364baef)
(b 79
(k 0xdb1d4a512a7284b32e50f1649f13e3e49f28cb28394f3b0a73ca5e475464fa0e5cbbc20b2929d1531d423c9b72b)
(k 0x28c0f9aa9a42156c4585a566ea845111e4995a5084998cdb29cd27d20e50966568b31454e85))))
(b 99
(b 167
(k 0xaa590de8e8553b94e7fa2a3eaa4a1039264aa97bbcfd1de4ca06a302c9bd327eb0c37952459c27e9321d60e4f8459a566b9)
(b 175
(k 0x82a8ead9c2e51724688a9fa8e8a95208ab92353fada1e70a252b12743e2a95ab68ea82a39ce29d47889da304414b270a0c6f0b9379c41c4a2a71f652ef)
(b 191
(k 0xb954b947d284710713490e8c96687882499862844fa2438912a910ec7264ba554ac3895220c9914ea91c4e1639823e9d4305de44877a84895193254897934c7264a11f57245)
(k 0x1de53b948c9669f8f653a244d041cfcba3d94ec71525098e55d154150147d231f537778ef55d471f4e1879d48789aab8e23e85cca51147c54d1dca85))))
(b 123
(k 0xf938a3422d127c9de7688a9f2cc1156e8e26942844a1e779646d3a9f222a9c0def9394b32c841a1d1299093369324291a2287bbbdf2a1)
(b 91
(k 0x83b94dd264b32b47131cf921e439291dc8f638fa8398244aa4899b63aa061399994df27fa1e63a8ca1)
(b 101
k0
(b 87
(k 0x6343ca73ec4cacc792b42086e9a572538fa2766987a262693244aa471)
(b 79
(k 0x9798e959323e8e327089ada0e8aa765484651141eb69da24792664e95b7424c9a4c9ba38a0e28ea941d2f4e4a3265130307d8fa0281a565be6e2d6451f4a92652b93bbc2e48754932f9)
(k 0x1a49941c49be4fd))))))))))
(b 123
(b 112
(b 95
(k 0x15b3a9ca79164b94cc40cea252d940c2d236b699a250f3e4fd12b4be2a9ca5a414d572aae51e1e22aa7999b62753b7c9a4395295c8ee99)
(b 89
(k 0xee9d28ca51333494622d3252a26710e63191649cb50f0c651b741cc692ca66528da46932a7)
(b 97
(k 0xe55ca064d4b441d1609eb97c8919b48b779c4a7)
(k 0x8b08aa2dba7c9de7ba9c8f1dc728052ef3bbe4d23094e25e83bbce51038a9f28b1e4e22ae7143c29ceaef36445be4b29d08b7c8196328b23dba175de5c8779dce2a5))))
(b 104
k0
(b 114
(k 0xa312a8a8fe3d8d6478a6419428fa667f9ca993749d0f75094a4a83fa0e9524cef3dd32f9)
(k 0x1bcf922c892549f36c1f26945a8c77823ddedd1c49d214a1255f2728f244a9441883254a11562a7da3e6d845c549f7787128ca52553727ca17c9ca99))))
(b 125
(b 108
(b 147
(k 0x1be0693a6632f54447d28cf310d7a8498f6f528e32799f288a741e6991a5461bc993cd0b8aa2295)
(k 0x5292a919f25480e2d73abd4548e25ba551d8a9de9905d264ca498fa42d2a318d223a7f1c51f42cf91ac7c9de8aa0d4aa3))
(b 104
k0
(b 114
(b 147
(k 0x8abcd191294aaa496a6294a56378954ae2a42d054547b7984b5af0148e329910d94a2a959e68c86f1749544817de727154451d489a1a8aa32d73e5329d)
(k 0xf794aa47b42c0c634c552a7c83cc2c21639959267bb5d17274f9469de70952a31d4154a305d6ea5a958f68cc55ae7c812e5a3dc543dd06f92a53a454a34647f20c8f1ecf724d2a99))
(b 103
(k 0x7f047c44fb25d3211521a3c7154be50b10679a02988e24ea22274fe08f88b74ff3e4633cd1527552d50837785d404fe54912389e6a3)
(b 99
(k 0x37906d506f29854a56733a912db1c44fc7520daa7d8de389164151116479224831033a9172b6d974a31ae478a62a8be328389947f3e5461aa5d48cef4346f3ed0699)
(k 0x2ea2c7325c7d2843f8d6459f2419ca37a64890de1328b08b438c65d548ce4192e1a45d1c4791145118d4695))))))
(b 103
(k 0x89112226776ea5a47942285f28e946b3)
(b 99
(b 112
(b 167
(k 0x1373f52f58d474e503111aea2a132771663a053bdcb7119ca1c1a6520693b952208e31145ae4a3)
(k 0x94e0cd5164f549c3bc7c328de45a2653952769734714e4ca0a4149929e3ee50ca3788a7694eef2ce0ba6582a0ea5a270f22622a772e5294c8de7694ed7))
(k 0x132f50714594629e5d214a31329191e899df077cae4a1354a7))
(k 0x59a14b71f48b29c8d08ac44e55b88b0654586637a8e0cb15435728eb5c795993e3e94653a6447d052e5290444c73b22d72f942946a9))))))⟩,
⟨(b 147
(b 111
(b 124
(b 161
(k 0x4c53e711f427df6989228111141916438eea504526a36439f299)
(k 0x1292364e9228197a44c3d3f2549693f4b632a8a825ca1a1f428e66a2a1e694fc38a96624ab944ce224c85b20c8b4cc195324e8fa4aae652f9))
(b 89
(b 79
(k 0x111425de5ea5b2f41c38d4283c3d1537c4c9229897e518ee8cc6c81)
(k 0x2fc3141c5f52c4513159b2ebf88a78c6c2b45f4c566e52ae95895c26368388ddfd097292a04538e8e4ad2e069904f07a62598be22c6b568b681))
(b 119
(k 0x12a4cd044e8be4aa62b322d110998e817c7622a30691ec9e2b84cc24511744537a6c222849a5363b9424a8ea06527a2c533e49518c5f1d4425c6831dd32b9)
(b 161
k0
(b 99
(k 0xfa8725414d31438f641aa2285514d9166f0a51944d7283bc75f298a2a87931154511950f4aa7c4aa12878d62366944d1d728348a4df1ad117c909174993947125606b9)
(k 0x2a30f4c51b40c711ac530f94f8d6a895a9b035b95f61328321cb32448b8492ab9))))))
(b 116
(b 103
(k 0x6b84b8ce53bcf10ba77871c25ba4a8359364391f0972a6443e127794238c4c9f26294a8a26ee323e94a4a98aa2e584a5a8a8ef0504fc1652979252e2439061519ade52935cdd13849bef9)
(b 79
(k 0x2f43f37c6b14b38d0584a22dd13e4c97aef43c44a1e4f9be8d899509a62229f285df2f1be4ca1228b0927e5e8e9092549f82c0c888d696a2a07f372cce32b48f28495849bef9)
(b 97
(k 0x62ca5f27d103729f2888fa6f9f6651c63949f818fa950e5348fa3c8d6418ba0ca8fa569792309718359a48924442466831097293a359de8b9b8eebd)
(k 0x11d4ebe412538d2a50cbc9d5993e20e3eb94bd284f13be0a89974374e545887994fa97a068994207d84a229d37c6d2849f7c8f910547942448fa47422dc7094dacd7a69))))
(b 141
(k 0x12982c0ced4dd072946555d1543c4c98625e51c251d3eca12a49f415113aaae13f31444ed52bbc3bd2d628b4cdd0f26c87a0a4da7e52569252a3374fc7b4a5138484da7c6b314ef1d622f9)
(b 161
(b 103
(k 0x23ac51ac6ea7c97a849b23c4c58a4fa2283)
(b 79
(k 0x832a417e4a47a84f92b45b95a2b9bc15aa924cde51cdc37a1a82a2a4ca3a889f29f)
(k 0x899296e2b8418de9902fa04de419ba6515e6e789f49f28445056c25113ebe406f49a84a92e81bd36a9409222126f20c3f13cc516e7b23d1111532bd)))
(b 101
(b 176
(k 0x15b1d4f9194f5294b392a3a94a7c9ec4c94a3ac947ac4c3a8a8a2a94af52f3795a7c94a0e63aaf4952951ee3)
(k 0x28b31444ed2224fc6423e0a9893e8c94176a222666f2669f43ced445f31d09f7c8cb13))
(k 0x10f76932a337d1326c98a225ea1e76a36232c572a26a5072a95169f))))))
(b 141
(b 123
(b 167
(k 0x87c1c1ce774a91e4e93e84acd1107b4c93eef3cc12711424f32746b529029b)
(b 175
(k 0x146ef2544fe7a8d89f77a2a4aa1e8926ca5)
(k 0xfa7523c932749b264a131c1130f40a366e98f37069508ca4f9de3e98e2884fa84c74c84ca247d31ceb2712f77a4e789069b86ea6c8f63a94206b33ec9b7882aa948927e4e26cb387a7e95)))
(b 111
(b 179
(k 0x1164fa84810ba599e29541c4a8f1254a140c552e8c74093e838ca3e8285367b194d29d2364a93a2a95a233153ed313a51b41d0916cd2892324e83be4a89154f120d424593e75)
(b 167
(k 0x4a65e78acc7d3bd113cc51e0e978fa129b49dce744445902b9389424a98e13f79a95369d)
(k 0x1d5e71b03a93e5d389324d92a44c0d15052cfc7d62bbc2d6c3c564e7484aa74754fc9b818711d4a12053f225def1)))
(b 103
(b 167
(k 0x1094bcf124692c2d1544c4953691a3e97a26f73bc454ef78a3e329361e41f8d68fa5e4127e54a5e9536883904c720c6b4ecdc2227183a46599de4d8b926de69f)
(k 0xb94c4ed22a388faf33dc9f12f8f9e688a623753e8da2aef0126a9b7b1de60b99b9369fb1d196e876c75054f51527ddef1))
(b 99
(b 167
(k 0xa94fd1511379a1210325739da474444a5528396692a0a0a46b889cc4da2659bdc2a52a4d81a60f03264554fccb370a92cd0f8882da54a910f34c1d2394a7e9f)
(k 0x389bb574dc226528f9367da2a3ec9d3f1667d843ab65d26cb33ee524dd271ee2a91863aa505204e11f4639467e95))
(k 0x1d5e7155552311551936599ecfb06ecddc2b3a7a308fa3861e1035c8de47aa4fb26d8e97840c8c9b2cdf3290e244894c0d153a4f31c4ba3e4a33f)))))
(b 149
(b 103
(b 116
(b 167
(k 0x12d4a6a6a39b49d085d3cda7293a9f9e24f8fc4d5119b9c61df0992823d7a4d8f337496526b)
(k 0x1743cd11425319b93d71a4b012744de52929c6e511e8093e788439374f2cc7772c1451602389e23a8e33c50f4046b418eec7))
(b 101
(k 0x132bd05d9e91685a0a4fc044fbc50f0f788a3a8aa1277a16f9)
(b 86
(k 0x10709bb14e345a33011ed1d424f73bc39dca17a8898a98cdce38093a47a64f108f98a127b93626dcec727c26e523dd3d4b51d73a2a7793ef9)
(k 0x13739428b0149e0e8ecf4c742cc343c729073bd1d9ba164ed1d42dc6f91de739166189b39cef42c9f7c8e326d1d4c5097293122ce746505809e4f1))))
(b 119
(b 97
(b 171
(k 0x92c44f347509464392d4729c6a9ab622839ebb474f55b54e4a1467d1e4415ece12d66e65065168d23c8f520cb91bc799b88a9108379a4a8c9ee848de7b)
(k 0xef174f9274a7ae4e71e4a1145738ca4ddde0f2e35c93a3d85d155431f039d6669328a2378f222a4a718f6e5))
(b 79
(k 0xf125446602738f2a31bc930f1299f25c88a1e2b324cdea1)
(k 0x2849d093ae479599464987b49c979def14fcb92cd425d07d20d465493a0e70526c7922cc55c853cdaf94048b42c1be527ba028c9be8497298cbd4269)))
(b 123
(k 0x4bd0677942650a109f50c14c739cba2ccd3271c6509e2f925422dde7394675)
(b 161
k0
(b 99
(k 0x194265c64a4991a566b910734b9c167052864e80bc43cd093dd2f50a2238d1d4449b2cd3f0a92cd3e78937295c8194d23d9376d495cef9)
(k 0x212b338ce7080b8d06598e32cd729904ecbb294447126ce35ca2af1))))))
(b 153
(b 181
k0
(b 111
(k 0xaaa6c89204c5094c3cf979a068ab8c751033c420cf62cd311bd2b0f2e8e92847b3e4830f33e50f62a8c445f29b34841a62a33a893a67011199a88a969e6e540ce34caf49f)
(k 0x4a4b98ea02f11328093a2b9c6788ea2232f1d43d9365189e478e33e4d30f0aa4e9f21272926de68abc4994fc2ae691d5e66fc05423c4c507cca51e328e23b8fa44922419366913a72a029938d72bd)))
(b 123
(k 0x26ca527cb52dc89083ca56e4f9f698889bcd36132bd26cdf808c68313f328834c88a8388ebccdf52a12ef0652f47d5185ec94691ec41cf65ea0d325a52526d3f41df21124e94ab33be26e7)
(b 111
(k 0x9b0e24d90e41972489a4ad079bed46718d256922810834d91631946388ee3d95aa5)
(k 0x1dcb7739729908b39c834c90e40a74b524c9b04757a41b9d464793608784b8c4a51d5ea0c7d3ec7718c38d067ca6d7249a94ad))))))),
(b 134
(b 147
(b 161
(k 0x8f52967052b4a3455010a582bcca71164c94e528d6619260a2c9636594550d51bec1d54e5c93a3e51a1e4832e5321072f06d4a11347916a52349908f264b2b31125ea364ecad6311)
(b 111
(b 185
(k 0x25675419c4b26ba8c52a3c16506348f69d2ac11546838de89155458f63ba268e90659a64264ba95)
(k 0x59224e92ac0d271958f2119519d46f235122748b2f5330325444ab6a1a0e445199591147532dd))
(k 0x3ac6512a7295052548d132839e6116992cd2588a0298a2a82888b5cab1f4a53e626b904a9ed4e528b6469564e90645a62d9)))
(b 149
(k 0x1425292aa72e42354650a632f04cc4572f93845396698b64868419f30d43d1b7d9d2a8a8e3be228e8ef1bd3143cd94762ab1)
(b 135
(b 161
(k 0xb1112418e9454f921d1aa30ea418de49a565990ea7049b0cc21ca2a3a91258a16a10a745830c4c4d4dced1e50f85a9428dae2f8d641a56619d27c874cc50e99)
(b 181
(k 0xe2b12e4792643e6167d2348d8d24c8f235e16a1)
(k 0x13b58a8ca72cc931e44ae66a10a597a3a739327c847d4675174952cc1ee6299295631b10376a3a12a5d2652f2250543ced589f226305554a33e5730b)))
(b 123
k0
(b 143
(b 161
(b 103
(k 0x21c7913c28e3e7c9647ca16919b48b079e1e16589ac1c483518b63790e5086d1f4871dd732f)
(k 0x11eb91462f5423c9620daa74ea2a5d142519124595a4994e750a320cb220c8b5c90e538f21bc792e4da99))
(b 177
(k 0x203194c4829f24cae4276a57cb9c929ce7d9e69ca5682a5e8c83da5eb32948f98ac42e54a508f25893244c4c92a628a9662e27924ca78ca1ad9)
(b 185
(k 0x539463ca2a4cb9c8ab64b31f25592a5193245ae44ad1e349461c54a4c87b1bca58a8449a49526566b1)
(k 0x1629d9a45d0b12ca65151e44adda8c9328a972f522438a76588ea529153c85cb8cb32c5322c51313))))
(k 0x4650543c1a47b50956479264cc2c2cd7279be4f5))))))
(b 99
(b 123
k0
(b 143
(b 161
(b 116
(k 0x4a60e368ea8323c51365131f42826f2c506439649f11597a0e958a23aa2c46cb79494641d2f53c5546d0699)
(k 0x9320c156524f9168382ea0c6f22c39188a22645f3e4a711c5b1449594e8336895a0ca52ca1ca09423a9320bb4127c8b44c2fa36a7a6506a3))
(b 185
(k 0x264e7089bb5ead928cf73e5290a2256831dc871ecba448888fab311cfb38d552f47143cd210eb328cbd4cac4222b16da2a979f2141419648b446260a5a0ac45149d1327d553de52b9)
(k 0xb358a02991460b2b112d2c93e3bae53287c4c39cd94c942f548c6d254809422c4593dce749d0181883a64693d4a10835c946a0a6649966272b)))
(b 147
(b 161
(k 0x49c34b30a52c91a872c420b571c8a24ca2658a56e90a52c8624688aa31f6889b224b157c825c55238983953c5144c99554368b32b2960ab9)
(k 0x11b022a2459819f24a844c9d334c5451f24aa8a449571d8dac4f52368e9ea55a524ab644751150606445294c501366362ad1b41c5055295be626b9))
(k 0x3ba4c1b28b20e530f0b194a8cf920e5991e518515fe88ca51654ae4f5))))
(b 92
(b 204
(b 161
(b 135
(k 0x8d51a62748d63c87c89a0e499134c94e41d4a830b15193e45a0a0eab152966b90b1456227c931828f976c743fe668aa3a172b14dc8943cc31e652399da6f)
(b 143
(k 0x1070a383a3a959d4b31bcb106d35906308e63ca641478b978b14746d41cd6a5)
(k 0x1f288a0e1f24cc1d2b46d6220e8ebe54add2ac1f293468de28956166b92351d1e46f3a97a02d97cad621622d9650d44c418b71d28d4adb)))
(b 146
(k 0x61ca4a50b989a56599ead723499a2a82a363e4d72aca589a565852b81b6ce1)
(b 116
(k 0x1f34f40d072cca515544e3683a0a8a9132c52926606db0a53e4998da0a1169f2c49989b5c4ee5e445f281a3a031bee36db41d1d434f958b7418dfee1)
(k 0x21f133fd234c40f27589b5cbd49c89374e111b7fa664c9123e489264792f4954cdb6878474d71b2243943ca3254b36b8fb4450f20683ab31d6e9c2b1))))
(b 197
(b 192
(b 91
(k 0x4acdb07cb0cb941e0a97bbcf744cd943ce11ee2c4993be1a2d9b2879c6dd)
(k 0xbd36c508f26cb5ce144c172f93bcbd255a23bca12c50f365136b9c2256b13dcd941dba510b9385626890e4a8fa2e4951e4374aab11f4bd6b98699))
(b 168
(k 0x1bc8a61bbd0f3dc236f73c9424c837c3c995ca4677b5c20cb92367296a2a989de46c994550f4bd62dd)
(k 0x3a51aef3e4ab2f49543cd923a6c96277b5ce1074b6e0a7fa1e709bacf868bfcab338d944ce13fc2c6564996670c16e24148d43c6926487c4ce11eeb331)))
(b 211
(b 149
(k 0x2c42c63677a2a87bed1d364f713986a364555f8784bd730d8e85cbdd0f474b183ca4e1)
(b 143
(k 0x794ad03284b12069ba642c52971a6e4c9b291c6c1ae5620ef71cd72518f2ef)
(k 0x132b94b50f06944cf72c61e96a2a749fe172f911387ca6360a23aa8499075509335f4dd0f05c9f65298c1c7922a48d3743cbd94932769bdded111b7c8e28197a4a9327a89baa55f265dedb)))
(b 143
(b 76
(k 0x2e3155146b3b428b1b5cbec46d0e779425c8f27b8632cdb329)
(k 0x375ee899b27a9dea11ac11b98a1dee4aa1e51966b10f78ea56949e5072b21baef3e515888b3295077d895a768dd7c35c743e5df0744e52b9))
(b 149
(k 0x8a9625ccc4f9474f727e988b4d851f5ca3a538f270a2b1105c94ed235abaaba62878e141d2f7791d6ca2b29)
(k 0x8ec3c81bdd0110594a2698a367dae4989722891a2baa2ca60e3c9114a4931ec6b8e88ed14f9564ed3ed1537bbc7aa06468de2471146cfb5c86f264d955451235050e9365265296237c75dedb21ee1))))))
(b 197
(b 91
(k 0x54a25373e495384b12650730c255623cd054ad23455de89b450f13e4a877c1c4aa0e874bc5b5896625552dd)
(b 111
(k 0x27c27cc2459c4592f47d2ac374921ca7295071439f28797a3e94655944890716b912559a45e9062c8ee4a90e59915465076e912749c299)
(k 0x12aa70996b9ba939c26da26831bcb32a4ab0d1264d73c8da4f91255bbc54894b6ca749906449322ad3ed901cb5d3e598fa519125592ab9)))
(b 116
(k 0x449d4953748b2ac7c81cac48b6b9de28b296e9b29f1bcb307cc4e2274a2a6e9b2a9)
(b 111
(k 0x28c2561e282a377b449f2ac13ee9a284ccdc9f7792adb08b21cef1e4895388951a624ed2a1130b4dd1b2cc51af5134cb5c4f9c677946449321dea7224773dcf92550e98843a64a3474954c5aedd)
(k 0x224a714e3b4d129cd7779e49f2546e91210edb28c9f41dde87a34ab3847a9264f95635d4ed9)))))))⟩⟩,
⟨⟨(b 147
(b 113
(b 116
(b 103
(k 0x265294851527ce30ee23c7f0ce3ca5cc63bc57131319df374044bb8c9f41c14272a4c1529444c6d9)
(b 95
(k 0x25e62809a50717425e7d9eb3140cfd3492141d153f511a4848976734f91422df64b8c64f966e3)
(k 0x8a71a64a920a949f654a220c6551c5169f0889ac18cce2032142d0f4a527458f29734871a0c228728b40d3285)))
(b 146
(b 95
(b 55
(k 0x10540cfd3d4d349c40eb693a141229f32aaa8c92e94a4f0712f7aa2a88a2e9384bb4d4f08ba5a4e919960e51dfb49)
(k 0x7ba49450727c2026941d16418634f84590d07214793dcd483ada22a651ec9727e92f5))
(b 165
(k 0x21b6d25e8da4e4b8798ad2422e4337033d250d9091283a168aa02a5)
(k 0x1d70b525371014451686a9425cd20eb81a72691149724d01428da4f9014dc465fa88a528691275cad0b529e50714f42c7d29622464a54c5178287b1f5194c4a523288a466583a06e9)))
(b 141
(k 0x4dc14ea5728fa778293234592e9590aa524c9f829e50708982a969199e8aa544589ba4f1946dca5662a0a582d24cf90bd40697aa9d214293e4a84c6ee7a93f6d0b6a9cd33745d0782c3ced)
(b 161
(k 0x5254743c3ec8a87cdd1708b22886baa927486aa5c829f688a1e98a2c729764f92ea73b4f2a5)
(b 96
(k 0x71c3ce93d50d087a14953493f050f29e92a63bec0a6853487aa14f68393e4cc641a52a7a94a4fa1f21)
(k 0x3dab40592b9ed4e569263189e45a14e327c3edc65693e952721ea8c9c68b29dca7499e8a820b3f98a228b29ced4861ea5))))))
(b 117
(b 141
(k 0xa791a2280a1a27e1eef46c88a0a869051051b44d0d3edca8a86aa541c414fb7290549d0d1edde2ae6541e1e7d26a67a0a909f68394b41507225ca8a85d879e295)
(b 116
(b 103
(k 0x4fbbcdd11b7792a878facf1ba77bf426f1b7da2683a46879fa94846d0e1e52a7798c22625338862da0e0ae5)
(k 0x11e729f42247d67aa487045728a346cdd3aa64fd2449f0cf56e0a7ea2a819e27d9217190520cfd28d3e95))
(b 146
(b 95
(k 0x233033c41ee1e2956747dca788f167964fd20a8c9e2949fa6f1233d5ca237473d5fa939e349)
(k 0x879953706d539eaa7902206792b4f1404f5679d4fd03be22fd166563e9d23f4ef879ea233013a4a5a1a80abf0f3f486bd5caa5))
(b 161
(k 0x519ed273c44527276a427dcdc21ca38988a9b8b6064791bd1e20d3149d374546f679d43b94e0c1a4995fa14f39728e521ccf379d247840a7c86a6e591b44fa6e909f6e53c506a5)
(k 0x7d3f4954848949cc753d030ba3c8d21398cced0f14b8ca46899e4fd5149952912e5)))))
(b 116
(k 0xfb0e53ecea809464dd17428f23292a9922c7d87dce505194399d4f24150338c7d455173c5160ea32c5c6939622a9)
(k 0x25c215ca3784650f17395b2202e54ba64a90ea4c882a027aa652e4092a22c930e988a428699e7aa2a9925c3c62e956c906ad))))
(b 103
(b 129
(k 0x21f1713f3fdea3c9152cd0727e1eb516a4b85ac3cf521d1f175ce4785ac551343c44e1ea96c9114fca347c90a2294a9689a3e91a2f0f778b54fca92cd1f69be41dda6479064b9cef1)
(b 125
(b 117
(k 0x77c3cb923ca13dc0deef39d9e54bc4b508b3193742c59124692d46567887b8d157ec04719b2878de3e4fb21c0cf21435c6831dca35c83697251a0cb529ddee5)
(b 116
(k 0x28d590a33f96a7dc04e351d11087c4cf95a8718d22ba6eb58090118c80a1a90b8dca850174d6f145d1e5a82ba155921c97729faa9)
(b 108
(k 0x10f0e2788cad925ca144cf91e2a93dce33bc7ea2a779c63790a4559e4bc041ad523f92e779460717acc4e33bd06e5)
(k 0x479d6d93dcf910f758395ea5589a5c22671a146d3acfb418ca0f589c54fb4bc04ef))))
(b 159
k0
(b 141
(b 113
(b 155
(k 0x246971fcb302e429aa8b29c3f9de548e32b01e512b319d16478fe4192e950a9989667d906227314866ef527c3f92a23d52599f63e513085479063f92e90c14fb3193eb9)
(k 0x4bd232e47557cf508b4ad4b3ca5e8389b8c47727d7207f2bd2d072cd2a22b4957d1941d372cdeb01))
(b 155
(k 0xde799198c52cca37acc43aa6aa9520cef08385a367d832a544d599235489ba1d2377ce486a4698a0e04d59ca54b41cef27cb71de838290d2cd233e62226f1f52df6b9)
(k 0x8a98c85a4ef147d0708f26916418fa40a0eef2a51b031a8cca549372a4f12427d4049f5c878cdd1b3f52af9)))
(k 0x47cef10777c3c3bd1e6cbc456cc6232632cd9e41cfb38c63465fb011c6272909e50f2ccf97b87bc3d11405b274891be4fb404d94c420cde3b90a80c8572e5)))))
(b 95
(b 129
(b 155
(b 116
(k 0x2b033d26427f13c5f21cb518d2908b478e691a222baa418456154e6888f923cc69f0229fd323a8c6ad85941c4718d3e4583e9f2fb22cd2a3)
(k 0x2663ca64b5304a71946f2a4195524fa0e53976d9088a1e692dd523d93e41c7f2a56ad3))
(k 0xd260a5c9f3dcb728c1e48a458ce27cba87ae4a7))
(b 125
(b 163
(k 0x1724c94288a166ca3c3d5173662a7ba02ad29c3191e7daec0a332ae62e53cf745d45194972841bd16318e67b9b3313ed11479cea9)
(k 0xb942cfd1ec6940473a62348818a9c6ad29c20222a5e2a3fad42b8a2388ba1733747946a9))
(b 159
k0
(b 141
(b 77
k0
(b 113
(k 0x2cc990895560f3543c69082a6a6915c631d5164f8fa3d8bc3ed164ca424fbd418d2e25c475560e8783ee8a978ee86a3287a2c931ed6645)
(k 0xa71042034b44a3620acc9f1f4992a44f9ee7fa0a7c95287882be51943e6e2a48911499839547c97b044b66b72741c8abe50b22a1e264ff4549bbe4b305153c3d0ef1)))
(k 0x1b24cae4cf1c61c6991bcb37b81ee3278acdb225e4527ce32a422df62dcaa54946995cb94e7)))))
(b 117
(k 0x4dce33cbdd071bcb327c3dce96e9ead944c43e725684d5ef0f414f9225527d9324fb4c1a566718834a4f9435110e645bed3e13f8fc14f9129485119bb1cfb2244f894bdd274ecd278b7552b9)
(b 113
(k 0x14efb404994c498b641eb1398a5c549c68991e4b8c6b90b929c97348ae718f6c9089aa4ea5988a4b8ba26ea941c45878f64c844cf2a907590a9c7b0d297265ea3d51325c34a645d15d72d3)
(k 0xd306527d16519f6b9364b71b205532be47d264d905b7c90e6cc447ca0a94a7e6c8be7fa2d72a925ca70e328d720ae7928e98887889167da521945f3751340ce934ae5524b94ec7)))))),
(b 73
(b 117
(b 99
(b 167
(k 0x6b1c47d1950328ea987591aae879493b66627c770fce72e4468a28f1f686b512182a6e8792f88a5ae113790ada769ce09b79db52143d2594a931b)
(k 0x8da7d214cd011698da6611b4fb94b790a228490587bdc4a642e70caed1033b91287a666e9523e811e7a9f4a4b92dd33266935a89e9ec829623e937293b636f3))
(b 149
(k 0x12982a7c892cca32d4db1f42b51a738facd2b680a163e831b948d1f5f26da56a5)
(k 0x252829f6f9225314850939ced40d190a5728fa66866ac47d46ca50485f2cd43d3e5194ab52a4ea1169f234a31f421e7a56ac49b44bcc3e4db3e91a08f1c51aad24c7b21d9a0757ca0d4ab7)))
(b 111
(b 164
(k 0x3aa427da7688a1e8aa127b13a8a90e56a6285a8c43e8e999f23888b44986888c20ef10d1d1154cad25ef93a87b1c53ad5)
(k 0x166ef36c6a9b685a668a8ed2ce3251877d1d1528cdb07b356428890ef987a9c36d663d9467b9da73a2a09f94c14b51eca756d2d385f29d10f36cb91c4e7445f20ef43c4443d2ae759946b7))
(b 113
(b 167
(b 99
(b 174
(k 0x9f25af321eadaab112b69baf2a7c8549)
(k 0x11149b55290657bada84853238b67b4b4baa1294aba969da8f09f238ca91972878d67d0358a6a791a660a2a71ed49445ba5c8ca242f74a51d5b4fb4261e14f294f52128d152e5e753))
(k 0xe74452d48c1d54699a1e5c95af312a47adc1b69e13e8b2b5354a5ca88a1e97b741ca853364256a1e4fa223b586a7))
(k 0x2426193aa313a53a6645a2a8c9bab3334ed08b7992604779a154e5682255a5394af34dd0f2a59a2b6f361838bcc5d215333b53ad5))
(b 123
(k 0x1af230226b6ed84a2a7c92a4e9ee739e677adc9f1f2479da3a8fe3888dc151277929424ed46d0f44487be4ef53accd5)
(k 0x3d50b152252879e6f94ea2a8592a44ae421d5285890a94a726e90be5012424e91eed6d92ab7)))))
(b 91
(b 113
(b 167
(b 99
(k 0xada4699b14ad3ece71436e9e687db4918ee2b27714d1123e8625f5b99c144a557328949ad15474ee25f5b1466627cf3314518782ea7c14cb68f2dc7f2b64353)
(b 179
(k 0xa750c9f315230c547af26aa123d9ac16d3e53cbcb3)
(b 149
(k 0x5b4dc0b6a5c6ca55f4952d475235dc4851139d4b35287094cd2f)
(k 0x4ecf3121799d4ef4cc314823aa2215209b14b71d4a74ccb64a4b71d49329e6a23cf384cdc0ef294b58a889e68484a5eec51ec534a6a790a6723))))
(b 142
(k 0x58a0a6e94e0d653a7c0d6a772b164284bdc84bb44dd316292687a6a6e9da84bbc092b11c49d4f9da3e87d5680beb1a2ab28a906c524c710660fa751684838a2ccd294672754ef3)
(k 0x757983bab4a55b9161de79a1f3d4a5263bca526ea3a16e543d3330d1562833a2c8f3b49f4ccb14553abb29c29e1e514a742d3d22dca96a128a9dab3)))
(b 117
(b 89
(k 0x17cfa9f986f34cce73ec1f4b1a1a7685b94163531c986ef384ed40c23dca20a06768ed254cd61840d46c558d6cdb)
(b 161
(k 0x10e38bccf94241c55a3e94a7cadc2075f388ea9ba1e7c8cac512b978aa0d68082c8b52952708fadd)
(k 0x7579b353306ea95ca6696e8fc2c9d43c3b51e458d63e9b61ba531953340df2a91216e88cd8c988f73e642dd40dca8aa5a588fa4aa1ee1)))
(b 111
(k 0xa7598ba3d90aef36c4a9e6087905f2592547d5396ea91849d12b6293a79840e5a597c851a0ac53cdde71072bcd5b46424c3daa13381d05054650f599b689)
(k 0x2a4769b638946449e677adc9135412144bb4f33bd6e25a81bb50f13353bbd666a9f2c3))))
(b 103
(b 113
(b 167
(b 99
(k 0x4bc63730e44bf175303acdc732314451d4f0e71628a931b0772a85c9dc8f20c759b8d611f214f8fa16c833dd0c739e60a68f20d72848ca16c831c47f0fe7b216435b)
(b 149
(k 0x888e4b68515b4aabe0b75b42b94289f46526a0733fa9a127aa464dc7b27e864d523565493cce7426b66d)
(k 0x3ebcc6d17413ebb2158a3fa4a3d984b70f37a90a84a369a9d416d0a3099a978ca1728524c7f2dcba3bcc55ed5b4d50b36cdc3a8a2419ce849720aa7b668fa2e5211f65f23)))
(b 177
(k 0x909f682b9422daa3f8c6f33b4185e6449da289baef)
(k 0x8f829623a9ba978fa1de90c04fb39c418f645bcc939eaec4c5e66e98a53a0a7ac54ed04fc860a8aa2284a326e8f67d84ea9c451dcb924c4e97645a8e9f215e67a9dad5)))
(b 89
(k 0x8558c541c56261b541159a97c2c629da7aa2a6b9badb)
(b 105
(k 0x8fbbcdb2863a96e79b0e9b87d54d436e92e91ab6f9)
(k 0xf31f2249863947d1ed764899a9bc6cd73745b9621f2b72c4a7374e25998a0725bbe4f3149404f372b74935dc2c41562489e66ea6e126714dcb71f4486e63e905061328e23ec86028fb7576ef))))
(b 117
(b 100
(k 0x37419a595884a506b1184714156a4a9524485aa740e28358916cd374959ebcc27ab17998a389ba8fbbcdb3840aa81a74b254833506f30720c2551ae8681a74955a9def9)
(b 82
(k 0x832b48910644ac48530cdb2548d823adc2f22cb323d6a9d)
(k 0x13af9384a9374ef12a9292608b5cad4933853a548cc49cf95a856de69d818951dcb93e47d5163644937779ba450894a8b1224db51952384234ac7101de6ef911ad4a9206ad9953a57)))
(b 113
(b 167
(b 99
(b 217
(k 0x3cceeed5250939d110b327ce7b49f6849e6b90852096e478359ec8f17a5ea384123c7f2b45ba9a0b21)
(k 0x444f32369ea4688a4e97897873a110481946a69f10535a072512fb9d240aaa9e2d032e57b10a523283da7d112e48f1ccdc59aaea4972908664a5215353d4d509454f743))
(k 0x22c16d8a38a7c85146539624f972e508f538ae4f8931162aa7cb979a0acd))
(k 0x9bab661962f327429dcab327c8f0f33972e19a7b2549d079bbce2b1b7853954853847d254c327420d3e429464493ab1a3879a7427c9d1c4ed79b34e1414dd3bcb10a77989f29c9d909c258b96b6d5))
(k 0x95598b20769ecfb53b6ca34493a6a9dec30ef629528a91287a5221e94d1575455094652d5999a0893dbcced2a4e156c38a4a82ab69bbbdaa27689274ed6d84fa0aa4ab6c5274f343d371edf2b1))))))⟩,
⟨(b 85
(b 111
(b 147
(b 161
(k 0x43b46828295aa72829aa0a90adc9f06b98bad110fb4152254a4205f55a4483122a72a471a0a2272a4a449d6c5)
(b 159
(k 0x4a60685b15092768aa16829f2ad2a49f)
(b 167
(k 0x9d5b97669c84ad1e50b284a91379982ccdd3a0731b6382ca773769a1654b1511)
(k 0xc509f3153a56c14a12a50b29c46cc75393a6b9c68798aed0c52ed058d99a819c650838d0645a9c9728d8e54820cc78da74bf424d32a61efb))))
(b 159
(k 0x424cd48bbc4a5166faa49d1c4a32cc1eeb33bd156bb842b4a72748b5592e1ceef2249d519bec7)
(b 161
(k 0xc50c56a835a9ca12255651b5cb73e4bb43c18a5f3e4fa42dca6f8f31acf91849b9f2308e253b1556156a72ccdf2ee1ed1063519c622d1528d1f3e54e4b93e888a928d1f3e56ecd)
(b 153
(k 0x13f4dc890b34eb5ce32ec9b93a71b3414715669670f)
(b 155
(k 0x44915051052dca769accf92d40c2b542d5616a66a7c9d5da0642966e3)
(k 0xc2e33141f9770f47c5d2dca12742a5152ce1e14f8dbccc50b755aa4b314e4ea962ad529fc3df285b4cc304ebe6368591213af9639c6d7))))))
(b 135
(b 113
(b 167
(k 0x9ac452d4550907f79a466e84f9e5c62e4fb4452d31d54a70486fea79559a728f300cfa55891954613748543ca116854984792e4bb430c3175ba2b4b987c3473a425b9e62ae467592148d2d4761eed)
(k 0x19a87b7cf710a7bb74bb07f79b94ab045cc5e684a1a738f241972599ee76a16eb0555273d5d8fa7684f946f3434a148d3718443d52b76f9665385d858908ca9313347adcb3454b9a6e66a9d56ef))
(b 117
(b 161
(k 0x7ca6cad2ac6b0ed4c5054459a93043b35563e9063281f646cd519663795ab70ca519ca4f899cfc713e556c5)
(k 0x4a5c6f743c934cd0b40c09a87aa56e79866a6687a3ea927c4f9ee73aadc6156b94cd8af9))
(b 105
(b 161
(k 0x4f48f28d56c5454df1462428f4cdf29b884cdd2143d056da1606117c5a8f28ca721d56b704d228caa78ba099be48aa7b14b729cfa0a6c529c8b1cd56b3)
(k 0x710ab335d7033ecf742414333628ba14b8baade61750975be50b36c0def9508ba6d95a084d350af927e7c8ba81b7d7261837a12f93dc1f24d428a69f8cab91f566dd))
(b 101
(k 0x47d6ef318a5c93a56be4db03cbe53a8fa166d8fab32066fa2a5ca16e12ac42c7d3e50f2156e628b7134452156621323414f338c4d1cc8522cad2e4b31e50f24d56ef)
(k 0x7170ae4c5454c328cb736d0b3e4ad)))))
(b 131
(b 117
(b 167
(k 0xef28c9b4449f0ed54a8679a3e4a53e43b8c16c831bc9390a222e491a1e9ba3c65549e6b711b2a6425ca6e88a469d)
(k 0x384932dc3861eef34c0e151ade1e0f345a7cb71e6a326d1211f3d5524f93b0f42d1ce5061779e6519b611ea918c913956e1565bbbc9b34ce54293b37))
(b 113
(b 167
(k 0xed3ce1e18dc65bbd459c7d549aa5598622c8c4f8d6798c27196e539da3fbad11)
(k 0x3d055bcd527d8fe71a47174dc9130c1be7f355ea37d0f51c8b385de719ca850a3a3aaa31a524790a869da99853bcc1c5e68aa7cb96a89899ca929c27d528a84fa4e628b38d56eb))
(b 114
(k 0x21b6ca3385526502aa8d52619564ea523bdb7171526d8a3aa5de61879b7dc272a1421e5323ca35498670bac9193a2746f1fcb910f2aa468f28c47c4552f9)
(b 116
(k 0x20ad58ba1e9b88f7c8df1f298a3d293a5d670aa44390a0e2e16f8a93adaa9d)
(k 0x7593e328be47aa4d309899c895593a6e88aa8ef54dd17214dd1124e88a9b9ba4790adb04fbacaa7982abbe4636d3af954afce1)))))
(b 123
(b 141
(k 0xc57ca8c9f11b4e9360cb3751d1744accbf1f2249126da2e5b8caab)
(k 0x9d0c73c8e339c855db94a9099c24a37396a11e3caa48326ca32ddf2dd3d4db35c08523c451756a23d5251c849b7c87c954bf6da3e559aea1))
(b 107
(b 141
(k 0x1373ed053d50343c2ce2ee546c5397e79972d709f2cd4e5d9721094daaa5494454a1ced35463455e60f2b318cdb0454394647aa56ef9)
(k 0x16e4e87caddb67398a8789111e629468a89a238d66d9e4a724c9b22c9d75b1cf52e4d7))
(k 0x7f6f946eb21e6395a5b8e22c8d259b4ca13d442cbb26c26df25da758e598fae53840f962a5d3a212ef27479194d3285173e55a2a4550c5879de919c632be4795db6c7ca3648a1650912328fad7))))))
(b 117
(b 99
(b 153
k0
(b 141
(k 0x3cd0f8499a891ce10ec3799db1b093799ce599dab5043d0ef38d8e281887d0d6af9)
(k 0x236ed1c4e93e43e4e943a0a729c67dae4c313e6191ea19aa5c9daa789f1dcb724c8f2e43313587a0a8ca2db6252874849f3ed117cb34e7)))
(k 0x10f4db8ce5052d36b17196e7c926db058986897996e7cb4c06155a3c915b9365895a4593e829e621e22be43096a39aac7134c911f4e54989327cd3394c344b34e1))
(b 113
(b 131
(k 0x10f1ec3da867a9da9d42c7593e262eb4e91230962df0f923c9f2c4f60c24ebe50b4c52949aac106a72253e1528b30d261eb472acd35ed3339488be53ad5)
(k 0x13a5991e8a946559628584ed0cb9374633b4b724df2d1354215464f89f5891e59952186d5286879217996e88a5a3cddaf94553ad3))
(b 105
(k 0x1f27d1ce1f2dd36cab5c962d13acbf30c9e926173154450e768bf275be1725fa1d566189d17c8b3e41f25543a4237a62b730d1e30daacd)
(k 0x47aacdd53c8b2e4c348b343e63608987acd15354f924c9f6197e087a1cfa6694638a9c28de6892cd050891c5666d90f7ca7562d3344e1))))),
(b 147
(b 117
(b 161
(b 179
(k 0xa9be53f20a59a7a43453af63ea06a9a369fe147ccf5034104e9274766c945054540a1a92abaa68a6cc5255052709)
(b 174
(k 0x16b4ea1337175270a7cfd679bbd52530c24ce6a7979494d184892a7d534e843d9d2546c7940d0347)
(k 0x28d47364d12453909e3795ab72e4c349453d3a9190286a22146f92e49fbd4c340c5190e8aa0682c5)))
(b 167
(k 0x39a84790b0bd6426f9563d5435553d879640b293349ea598e33cd2c5b98a5c9c68194299040a8cb962a6e7a94e4e5214f5293ed5d719394a5214f42bb9740a7b414961f1b)
(b 165
(k 0x84cfca104cc1612929526293b274dc4266e8ca42a791e929c662c6c2d6cd46d2792840a76ada24a3c6d4b5ee82284b34648106f24c814668e1674b516ceaea26130f)
(k 0x10f049d1d1b8493e47becd137c66a4e6191d51cc38d84251e4ea4c4268ea08a3e16363c9528187bb4ff))))
(b 123
(k 0x2656ef529cfb414e33b4eb40c93a6a14196a364361282bae0688aa4829325588bc150f212eb5496eef)
(b 111
(k 0x4667287b94eb425053ec5ed3b4fd0f484f2f92a42d6594754707d4e94e5bc6d117ca3276a0ad3)
(k 0xf943d032e43c9727d8408e6b321c937790f03ea070f5990e6296eef38ca33b552d13d413aef4c96e5091256956cd))))
(b 123
(b 161
(k 0x47c2d4eb11463499164fa2a6688da12c91948f8f932ab344ad9525a9321a30926503729568f8b5c7d172d592b31574be1e7188a7aace252a7049cfe7a8aad5a284a4ebb)
(k 0x55d769f47c46dd216b152cca356d1f7a88fba49b23e6296a87bec62c5606d32a424cc923c8155946819aaeb091acdee54a6271863c3ca938c126a96296671ad4eb6ab94d1))
(b 131
(b 113
(b 167
(k 0x1f613740a8ca0bd4d177a96c91021ea9327ddead9f70f4b416768a8c9f2450243cf5474e9499332315e3585da061e4e8fe11e81127217a841a7d72e3)
(k 0x3a5773d37ce50d148e5e172992ac40946498babb9b82ed73373849d3468e7286fb844fa5eab8c223c9f28d024eaee1eef14e5184fd1d274c5196a81fe1e91a428ca4dbef5))
(b 117
(b 161
(b 179
(k 0x282a709f428e69301bd3e55aba6ea9a7422e4a519474e84a49f215388aa9e9ea9c933e4df2768281)
(k 0x11f0519eac98fd5c814141029f649c6d10b9a0a727a9c64f54191be45193e49a0a4fd3a4c83eb24b729ce340a07470fb4091e8490e6894148cb72754737))
(k 0x12148d15080a1dc6e12e4e93ec448e21130f1c50518e2a1152aa329f7d88f55d2109f5ca42f9225c6f5))
(k 0x70aacdf394102f946d22204a30fa48be4f72aceb648d238854d3aef204f940cc94c912b90a33759244932809ca75a0610f71a2aab37dc2b1)))
(b 135
(b 167
(b 113
(b 179
(k 0x2ed7c1751e5193e1cd8756d3ab31ac4295a5096e5983f8b51d5193e81141929418e9fe949f60a6a15c68f19cdf4f4a34764293)
(k 0x2cd01274aaa7e96a4213f2caccef6e96e8a89d91a8c5553e4ea46969025bae40af974fa9facd92504ad27c23d020d68f14d27212cdc71d))
(b 117
(k 0x599c68f424265021dea328592969c67d4052317b9ea9e9287e35a124a5234ec7954d030f)
(b 129
(k 0xb30fa5c8e657a84851749131c2cd42146b33ed1b38cfa4cac4242e35895513f3cc7566628a311c9b039c768296acd729d)
(k 0x9fa1e4e9e48ba647156c4ea1e5c8a7a0448e7f0f77a06a103cabd32879421368758840a7572c7))))
(b 117
(k 0xa321251a46aa89f28d6a71cbc5acfc21b1523d4e8da7e4fe4a14e818489f24c4a5268537d6b0f)
(b 152
(k 0x274ed2c4c73944961e6498e489ca21eb328e388bab928d3a4cbbcff40470856dca9387a8e5c81753f051e4a32dc9305d24e0a4fa430f395deb5)
(b 112
(k 0x374ef394b51cb1d0dd4a5092d5ee4bc7d3dd3f395de80a8c13a7d374a13adde9fa3e80a0672ae4375028f8fa72a1228e812755b1036ec7d423ecab88670aaaafabaef3fcf7404e55a9630f)
(k 0x40ce5374eb32429e4ea5eef519c315)))))
(b 155
(b 125
(k 0x21ea7424e940cef1de7b9d3290ef5a95e5884eb14e35c88cb14af2e5ead51d6df0ad26d629193a22e9d4c84753a58b8d6af9)
(k 0x15b4c4df4f52948c2653a53acc59be46f9667c93687a62b116a8794e7c96208ba04f33921d0f5b972ab))
(b 111
(k 0xb344c0dd27b8fa4c5c25ab4c1578bcfcb553d929d8fa8788718aa393a8ec54dd14f325726ebec0b2ab64acc102b32c936a596b0f69be484a3681855acdf20f28795af92a4df639ba98bad01)
(b 107
(b 141
(k 0x16b5746c4c5d30f4642d5d27b9465985054d1fcb349ad47926d158784d90e599e4712e4992d56e28cb945408b8dce4f25c88ab331d92f9)
(k 0x4ece4e90548f2d4df2820a35f5aace9ba4b1b11b3a566166b98498a5490f24cc521ce90f93c9df171030963bad01))
(b 153
k0
(b 105
k0
(b 159
(k 0x17287be51b1ecc529caf)
(b 129
(b 112
(k 0x4134c79155889a6a33745d0459051b4ddde69a3ab923e93a46a6a7e8ea6ef5)
(k 0x1ac7d28d5324576ef38c7f05d51850525485eaef3a51d38d26b526c1f53e458fe7a825bbc6721499174f763a3a4d833882c728ca146d02b9))
(k 0xa3ae4b543c3123663a2a5395a9196e5987dcf448e1e933dc0592ae1e1eadacd6ad3))))))))))))⟩⟩⟩,
⟨⟨⟨(b 141
(b 167
(b 129
(b 165
(k 0x82a2ab3484fb4dc1269d289163d882b7cf2bd)
(k 0x12336af5565995e7931cc518e3f93659a8c136b33c98e2e946629631d1360daef23d2146c9b1457aab845c6c911448da962887991916479b5560baa1144852c46948d8ec3))
(b 161
(b 149
(k 0xdab9afe28aecf52455b1a44ea8294a129182eae6225cd4380b1d17)
(k 0x30cbb544691e40e576389363c8d237adc0da9f505235d9aa9bb145c9863c98a2ec7a986458d25d8f3213a4155423c95a4e976827b86d3a4f51445d2ec36a027a9e66ebd))
(b 185
(k 0x1c58b154dc0e58afb5349b034b1e827f8ee4da6e08f61d6e4223cbb274ad1fc7926d72bd)
(k 0x12137523091c75ba3a849b0c4d1757ac73d414f23559263a9ca7d93a6e8e505582cfe6d0e451114b95e80abc8e4a3955a9c75274379167a8ab26cd52e4ff2427b3271d36af6b679))))
(b 155
(k 0x18a559c4691e4a91ea979ee7d9fe136793d54e0c5779e4f52cca93ece92ad16bd15a7b823e5abd315fe74884af5de7d956c7)
(b 111
k0
(b 161
(b 119
(b 125
(k 0x2ea6b19cd51ecdf23c5d0bb424fb42d0656ae49b03dc268291b0cf5)
(b 90
(k 0x4245d3ed0d3d43a61286cdc749f686a22848d30b3fc4352b3caaa14edb7a98721)
(k 0x769e4b930c910b9419ea3c8b93e9d2244833147f23c9b768354a6792ac9b2cc8f1ec59bd4e9539b4419da3e9aaa9)))
(k 0x1ca469bb14af2dc7d1c421a6b29d1b56d763495e5c96e48b74b32029b8a74347d6ea4697b6cab3245381e556a71c4693148b91a423798e4e814e51639423c93e3baad92c3))
(b 171
(k 0x41636ab242978e2ada561d2459e4914ac771c6967a8e948636bd1ea34a16dd0bd0e5198d8927d98a9181257ae93ed1931616c7)
(k 0x639da6f9ce7d9fe74a2e06f22e427f94edb31ce92cc38952958f29f99208b85c84a96eb7deabd))))))
(b 149
(b 155
(k 0x38acccd2a49089094e479670d2a5ea889d27b9aa444b9245217caf41528d7b9aa858a35695e5e9f2c7)
(b 99
(b 125
(k 0x7a946c6ada9ef93dcd13a4eb4041f2bb90a227b8ba5495e146eb14459404915c915065232a4913dd5aef)
(b 117
(k 0x1c4db4acbd3243d5922cbe50f12145511369ee84a1e7c82da9c6f1dc7d3248b7a9774fd2b52d572cbbca9)
(k 0x2a42a60ab93dcaf054c15d6d13e42e5de7c9ea3d4b30fd0137cef3dc29dded50f680a2e7abe4f236c7d22d52bd09f8f6f52bdf27b946c9)))
(b 92
(b 117
(b 167
(k 0x62c69358f46d404554545064284a7680bbc156428798e485dec9)
(k 0xa89a30b13b414c942e429cabaa7a2a87bd5093a41216dd061a85a12ef0ef84a62739394855d0e471c2490bbee20f537c8484a42a7366b701))
(b 119
(k 0x1163931c691163488b7798e0da638e46f114693d6167ca444860a8aa168498e77b247ba12828de86832bd516a9)
(k 0x28a2dea68a02b336cad2a4c50eb68a023f880bbc7f4895248c2828586bbcd1454e31d6a956992c7)))
(b 71
(k 0x1eb250ef6d96684a2e38a563486ac2d175fc92bd4f21bef542552bd17a7792254b1cf912156e027c86b10e4593e888df8b355de173013e446946ef43c9584952bb)
(k 0xc945acd212bcad2dca32a4b90b951b1c24aa731c7b43dde7b8b94ed21276ef325f2bb085ab4a95e8f92a58e1117c9eadf28cc5649a317)))))
(b 129
(b 161
(b 92
(k 0xa1045be5ea5089ebd164a92ad23244cd0ba509224fa467ab0c8728cc51154394643521495ea5ea16bb)
(k 0x485f2f52a4c7186919662b94610ac328c5763863c3d770928263a1e61922a198a66891c3cb307b7cbd57a0b2a329c7d4bc072772c8a2638faf506b53af5769d))
(k 0xf95ea36859fe6383fb1cf928cb384a2eeb1638b94208b508f64e8b2bd2bd9a63bd4bb))
(b 125
(b 155
(b 161
(k 0xad2f46a94e9121e8545ca93d4c528c2b4a386956458a2c2e127fbac4248337c5d2157218a591acaf2b546538e29d)
(k 0x488d33b2a47cbd49d2c4919ee58891af5f2689ea7d87ab55532b056bfd8a7188d244fb3d57a5885ea3cab05ebfd1f5b50c5128c11f5b388fe42952ad2c5d70b))
(b 159
(b 92
(k 0x157092a4f5071a829d7c89b2f61254c6c5e9fe1acbd56c5d29c50c527115a878e69e052932c4bd2e6130b25215615d04e31fd4d86aba8b936242a353d397b85ca74ad514c328c4999651aae12ef)
(k 0x7f15d3110a4595aef4eca948c24c7b61a16579625c90a15a7f519530902e536a38d8504df42c34674a4e93dc84a1a909ee578358ac7f56936a33fdde9d))
k0))
(b 135
k0
(b 117
(k 0x2bab69ff094045e9fe2761ef548c21a5ed052340429f3f0f3fd1e0b3410a47d0530f1c5234e92f25e90a969baf44866e8d9daa6c3e12ef)
(b 111
k0
(b 161
(k 0x16e29d09194f5164a908372916479da23d4e25f2384a457a38b6c11f0f7a85ba9c8f3942124e964de1ed165388b47af522cd)
(k 0x1c50546d3b58ced284c31860db82a74ed13a6fa0a459414151ebd48d52cd))))))))),
(b 147
(b 111
(b 141
(b 179
(k 0x1293cd3112c488fa44a373d24ab325409522db6cf19)
(k 0x95095959da61a3ad73648cc0c9e9466c9475fd4f30d3779c6c9798651952a1a6e22cb330c87a3854a45674bc7195bbc8e986bf92a2551d2a50328e9ef9))
(b 117
(k 0xf346c1950ee52d4d940cf90f94f8ee8dc74394f345825c0ce54fae459d4e3b90e519a24f827ccae52f4a72463f0f)
(k 0x43cf4791942742e188cb2b1141e4f65c94f38ad4c328c9512e518f244c7143838a26e53ccd93e4ef43c1c57287c0d161acef21cb91c522a9)))
(b 113
(k 0x17a4aa2d053b422829d1e22af440d7a9d3c8e24bbbc4dc9d195473c8657a9f2083233d52ad907ca749f9e96611647d3c671152ab9)
(b 117
(k 0x28c6504494ebd275e610f9e9f5f2d30ed5e93a95a3a7ab64d11e64f881a2cc327d1321c7d549221ca81994f946d4f44d3ab9)
(b 105
(k 0x254ef2563e92e375031f313254915cb4519364d311648a1e51a3a6e92a1828ebbcf90a7b6c3ca36998610345bed293ccf944572bd)
(b 119
(k 0x59a746b47441a8cc3073618d651a9c0daa777972dd040d16b94e84abcced5698647845b0c9524c6b1f49d53823a9d8da3e85a32ed2fe8cbccdd40d1543d313e546d3)
(k 0x28c890d7245664f87cacd2ad31f479))))))
(b 123
(b 117
(k 0x46d128f93abd115371942757a59be49f0f74dc6553916172a94bca15e82a57b1d444d32cd157cb7429cf2328fa5ea0217aa7739f24e85ea749f1f2a95cb9411b1acdd47aa572739264f92241912d1)
(b 167
(k 0x5193aef2dcbd2d4e72c4275465b97228d624fb4c23cd70a6b63dc8f2a8472c4f797a840f735a3cd55c942589cea909137899aceb947d375492a2a5620b29b9169d1b4b10b99bafe2aa55a6b3)
(b 112
(k 0x194951524a9a6588d5370b944d520794a9132922dba255a658d1c5e92a97a6e5c9921133c972a932489729ae0458bd2aa958ccc0aaa922c7d6e9621625ea45a71f)
(k 0x13753d330e52b464a70d377ac42f5a6106b12f4a722d423e93a549a264c7c3edee6b97a698952848b17ad324562d5))))
(b 119
(b 102
(b 187
(b 141
(k 0x165166388b489ee548f24d0edad92245962979b4589267b9f5191167c9da8ca0622a5e9d)
(k 0x638b4ef48a0c7d10148848935a26b9de728ca3eae429cda5d9ca689e4418249ec7d22ce53dd8e77ac410124a4685b5cda26a3297a849d))
(b 99
(k 0x1b4d1162808a2328f210f249b50150b84e73bc12f36d3d377c8426ba0238b4ce5)
(b 143
(k 0x85a84d353c3edaaada2aa7c04e5)
(k 0x18e549234f02d5dc3c7b952a79ce3c92a77b94d311d4bd76879d60f750be50f2c4509d3017084b0d542de7013dc4a5f285c3da61475da25ca450b134cfa489525098e6e85a75870ac5ca71))))
(b 112
(k 0x318da9123c9327443c63508ee6e9ca7922cd1069be5162c9de6b9ca68942b912209d87be5a63e9628f9d6729a295)
(b 117
(b 116
(k 0x25ef9374a93947c9a66e93b7294280a5e8f1f4892443e4e140ce545a7483)
(k 0x47d011e46d091568f25094e3e9c31d394058a0da2915691e50ba42c4a1489064792654849b9da2728f20f6a12a48f69c3c9d))
(b 122
(k 0x4ac3df2d335d1f374793448f2243842d87a84b53944a9ca748fa14e3d3961ea914e7492a9d)
(k 0x2849d22c913647094e4e872ae43954f44572879de76942f95496a8f1a6122a72549d958dd4bd012763a1a6a728495394f92d49d87854a3d72d5)))))
(b 111
(b 112
(b 141
(k 0x1231f0b98f9464893af92241dd725084ebbc6543885dfc9d4489bbe52b0f)
(k 0x712ec7d206953bd0f08b4aa449d1ca3e94e43c3e8e2e54c46d45832b94591c53ac9224a10874e9ca538a3448da4a92206d218c651a54b921d42d7))
(b 117
(k 0x8eb8cfb4bc7d274c908f934e244a1e3eb45010749f6715193e4e9c6e5)
(b 102
(k 0x3a5194acd763c7d2f274258a16b9f28cc54d314f3ddae639a6fb25e87838b24c78f9ca808d395864ccce5344d331deeef116232e51f50f44495639de47da63c88fa2c871f5a2a9)
(k 0x1a69523ae321ce94ac74a1e95bbc07b7db4e1e548e27c90f284953ec913dd1d1c4b9142ef6bb544a9224e9c2449ae0e938a5c9d1e426245b94e295649422551f11f7792a8a90e4ec3da6c1))))
(b 135
(b 117
(k 0xb90715193e0f972a1eb9549940e2a35c90e37906569267d)
(b 89
k0
(b 105
(k 0xf732ca4b702463e3899572a32741bd2a3e87d7787ca751f46c4d21d0f254dd24572b30879f2654b93a4a895a2c7d11f44d0f32be5ce51ddec1)
(k 0x192b91c54659a540a47124546738de4b8f27492a9d42cc1))))
(k 0x14459ae471244e12eca30b932992878fe389de51b4c9523eeb0d9609668f8f2518e207132b04a34a9de63b94dd404489f26491f3e4a12746d245721728b3e566859aa53982d7))))))⟩,
⟨(b 100
(b 111
(b 175
(b 82
(k 0x13504743da62dd14e94550111177a0c4561e17c2f7f8d6419df31)
(k 0x9898cfaab0754192a408da268ee9916c41a62ac8b69a916d50e6129398d655244435c87318c7598a6a1de751748141845a04b68f))
(b 142
(k 0x88be4ff4550f21e7fa227b9f731)
(b 54
(k 0x21e55bdc0f7a8a4295a3e22a4a1a76bbc3bcf718ce90d6ff1d51e3bcf731464e3172a4a3223c7b36ce33be6315)
(k 0x4d443dde5524410f77a3c8a6d8d28b2026d8318f71145d0122dde9a9534916c40952478516da2a7786d9e51143c552ac8a1f4832e93333))))
(b 116
(b 90
(k 0x59194f9083ca4aa9936c09cd60d33341c9621826275af85d3341c59284c68f)
(k 0x20411f11399221aa319e46aa2a779563dc5518d1e73829141adaa2e91e174831acf2488d51318aa0a36d073bd1588914e67d20e99))
(b 141
(k 0x24305919f67fb94654cccf11788a428da5e80a0aef055828ea3f9de5dc3c445063991648a6e4c9ee2d8ba3fbe428b2972a1e779f21f4d523a7a478464e6453d50622cb707)
(k 0x793e46915465205172ec990f63aa0e3188e2d9c632c040faab3191e498b67194229d067c9323fbdc114f61331954e289e4e322e2e4c8aa13271a0cf71945b175f239410c8a71a0cea0da4538e0eef))))
(b 82
(b 111
(b 90
(k 0x41ce26d8cc5518ce3405310229887fcdd194860e26e31bfc533be2ad9)
(k 0xef219574109e99655014c457083c3e627188795dce7fa5442a9c7785583a62508f2388218f21d1c5060db0d204fb2da028f))
(b 101
(k 0xeb4054d01c445f28094e4745c8f22c3bdf28b9b287840c4dd6428b5be5173bd2f514d33648b210f95b94e5d)
(b 146
(k 0x3fc651e441e62488f21e51eab34cef4047789a498fe9920c428f2808a2418ca4c842b4cef1e4da2cd150cc5b19516a7)
(k 0x55264790791b54e4cb9c8b21e1192291c5b1377da0e8a964ff24c8f2427fa2a8b539221de41b95153fd32d3))))
(b 154
(k 0x1df234c9fc9116c40d21455293bd32831cc4050a4ca9c2994241962428ea1c5de808ef284834c414e42358ee278beb94ca2cb3)
(b 181
(b 90
(b 111
(k 0xb61c85a22aa51e811033a9c485103389de99)
(k 0x419d4933ec7910f69acc0a6e523d216c907204728d28f0455ae62819f686acd72a91b21ca553bd064289a1ca552cc7148c16711229f7375ca648a88abad0f45c9921642a1))
(b 94
(k 0x3d477265070651d5b22a90683a04790b6289427c9561e4ca17679194e73aaa43b8e6318b620e4ca041c4c6a134cce3acf23ac811947316c75103759ba9fa6e879e5075491485)
(k 0x288c6b3048ce2b740a847529c042914522d8fa635c8f216c691e5522b9a64196250833ae4852a4551143d1e448deea120c16d523cac50253a3c1c572358551d506588e699)))
(b 73
(b 199
(k 0x29ceb10f549567ba424c9f2b920cb129e95a2a8d962429da889ee7a9f2d9053c15ca0b2a787a2a222fb48d157cb4c1169524d66908fe8a93301)
(b 208
(k 0x69bd445bbc1e646779627f9fae507ac5519435236cbac455a6589ce2229322c1071190c8d1b77be422d2a589564c94f01)
(b 226
(k 0x1233bcfd0d3256468d9de5390a1fa8b58b9412399bfdb258bac7d96677a6688c04999528d962739667da0269828622f73bced3ed0191be41f25098c5b4787ca85261b685538b3404ef459063bd630f)
(k 0xef14e4aa36589dee53f46cbac3a9624aa4675c0408b54ae60a809ce5096277c3c73942589a69093548e02126b3284a720c7f215eef9))))
(b 199
(b 55
(b 141
(k 0xaea1e8b23c9312614588c3d668a9b641a9cb1082ae521729f28aa9699)
(k 0x1523187a3ca3c265663c8c68b20c11f0f5490a7d93241bdc549161069924c3294e47acd1118c22e0e7aa068da22a9a7881bad17444f73cb642a51e4c9eeb1))
(k 0x1669503aaa5b27ba4c832c42e4fe289f66d9213e515699ee59962991624592a3a9b2488472cd4e1fcb93fcfb3dcb32c53257))
(b 208
(b 55
(b 94
(k 0x1ceb32853103e1790741511238ff14b28c1cdb33b640e71148d217c8416ae658b894b660eef)
(k 0x17291599cc1fb073bd328318c0675ca65a6588415b659a46991d4a76c8c65484bc9e358ce99779428b))
(k 0x22ca9254810d945906539fe599de99))
(k 0xf959916a92148310a45966a7)))))))),
(b 155
(b 184
(b 165
(k 0x6581a2ec934c3feb2c30de61b54b50b55eb7cb7314ad4848d890c25867fa96569a63e816643011454b9be299fe552b454506b4b1a2795a6fa8a7fa156a32b6ce1)
(k 0x636671749c45e46ff3a4dd4251b0c9376528dbecdb384618619aab336d2131da668a767099a5e8d12d4d56ec041d2c9599aa2557a6599a0a926c2a319aaab37c1469622acd0938d8703))
(b 166
(b 167
(k 0x1032d56e9098ed32e4cd3849d31409b53c8da671b0c4d9235ba3a4392e4e93e539466398a094d5607234449d5c89cc0d1d4450959b2410b7b6e93ab39869da365a8a3ca5014bcb0c8e06bd)
(k 0x11b34d1740ce111d73a228bb24242d38b884d8d33244b52ccef4e6466e82f54e8496eab28cb5314b9819c329053c24ef5496a1732340cb530d8e40d2f48cc72d5016e9c2699ead5))
(b 178
(b 112
(k 0x172d32dcf50535bb0c2e516489de9196a36ca73fc652e4b73bdeabd14681851e06459ba69ae4797ca3a1863ebe5eac9)
(b 130
(k 0x849ba7aaf4d330cb531cdf)
(k 0x6dbd53330d033bc3fd727a9869487a94e5795a5ba0669dcdf26f9bc0ef5ea42f534cdd6d9be99a0613a5b97a539c657b24b534df281088be6669193548e06549b68d85eae48728ddf3d)))
(k 0x81acca7314ef3d46e9f68d9de7a9f290830cb591be54b3ed174ec91bbd1b848273097cc9430d3b7ca727a9972181b8cff))))
(b 147
(b 165
(b 113
(k 0x1050ca40ac25e8f920d0948484a426549d26ed2cc8ea4a909bae33fc17b1b53dde329bac69fe28cef3fd6690c3448602938daa28a29fd4b4852784a36405be595ff19)
(b 141
k0
(b 119
(k 0xed4143bd2140c345a61a4d972a2a432537d193fc1ed0d23d4e10da89bc7f5b89b434ff195255997309)
(k 0x21a92bbd1b13a32acef9225274643761a4363693a327f83bd02b723690c66127d0849ce4e7c9025ba9ec3))))
(b 161
(k 0x2e4bd2acb52cca306565a0a559a29293a66a2e628919229cc24fb4949d5e96aed040a757a176c54395e5996a246b52ccc55180fa8184aec23e8292a6290a2ebd21d970d)
(k 0x10955d175ee025ab751b1a680bb50537c5c84ec34b9172b537d7652d0d0b984af47d20484a1ab56e98632cb1375532ec84b0d4b21a8ea9635972b569be4ff)))
(b 131
(b 161
(b 119
(k 0x39a2ea726cd11f49122a53922849be5a9f25db2c9d1ee3595245a2e3fa124dae4e9)
(k 0x1a291a4a43a9c43a1a65b744991e28309435154392165b8c9d21a8287ca7dc64993ab53a4204f74ea128b8fe4843ac550d4cc45502909ee9288113e1286a02f945dc6b9))
(k 0x20af97ba2a809da0b99cc551b414f709b5894e0829f1ad6a579054851524e90a3b415cbe51771b840b96aa2e9995f01719d2176e37d9392e525385014a5330ca5e9624e5725195a32d3984c2deedd))
(b 135
(b 161
(b 113
(k 0x21aa3404bd3a52f2ac2ee02e33dc9d)
(k 0x166e3314b708d47a66196e38490232c73204a33ea1abb3a44790209159b8c812dd96359d2bd0cb309227482dcf2628d6a8c5c913a502ab055a3659ce4f2519d29d))
(k 0x2a74f3ecb545c6e96ae143447933424cb2cc4552a65ad517719f6749bf013b4ff))
(b 123
(k 0xb38cbd4f73ed1731c559be3f936224a759c0d150b38493a869f68a9ea12364aaca73d44d256fe3ed2140c9b41515b287b977232e4ab26cb34551e3ecb326e96f9)
(b 167
(b 141
(b 107
(k 0x1ad729d1ec6326cb12bcb306d5c9ee4a98ec924c4d90e5788a368b25351548d2a11b0952c8765972b7)
(k 0x374b3454c9314fb10e62a347781fd2292ae4af63962a59667081761a7bbbc8d32cfb454b35a9929d))
(k 0x1093dc404575c8cae32d44a91a589ea0f485244478ba4096ab13bcf597871a3d1d2e41728f71c24cb3d438deeb580af4e1084cbd627b9c21953a639027ab24ab))
(k 0x46a5e819d27ab74266f70652e64a84b8c7492a7a97242d394cd1d45ce924af532853b8cb332ce93d4e62e4b31e4cb29c58a54c73d51e38ce93d44f5aaf5ba07f42d6eed3dcb3455193a5a701)))))))⟩⟩,
⟨⟨(b 155
(b 161
(k 0x43d254749321ac53dcb713ea8c151338c4f6264497a1ab134f4cd82a0e7da3ef3)
(b 131
(k 0x10e8924cdd38470af4113053851aad3ecb92c482a6ce31e62291670913415127c9626f9f69f)
(b 156
(k 0x44ac53b3d52342c17b0dada1e14b2326d0f2dc8985b1c59a1e4688d91a0f13)
(b 116
(k 0x2767b276ea3af33ec8593a13ae14ed1b5ea465b844acc1a56628a74414f2a511e4493a08f4ec15c28d6ea2729)
(k 0x44e3670ca412f5a5bb29449693cd192b53970a268d3ec11f79cee0a86889899f68d9e41131b31dc64e889ca58a7d8a33157ab1)))))
(b 99
(b 156
k0
(b 153
(b 181
k0
(b 171
(k 0x1ecc737c1d5be3da22dd)
(b 166
(k 0x2e51b2741d1b2865288b742e32782a5e8ea5699a4a8fa36f9)
(k 0x88c3d1541d052cc9f09f6e8877996662a726f887374bd314b327c6988ae43751a8a9e67197a8396608d94ae46f2f4c527cb3588adc3c3760a93a367ca2a62ca51908e43c45431d))))
(b 149
(k 0x20a8f21d41444415128c9057998e88bdd1b11d3cc8baaa7e869ee49c894ad1b22e220236675b93a24a11445953c21c531be4e0a6a149c9f16e0a45aa51b94ae501)
(k 0x6f46c7c9129388eb1636b102352782ca6066f9f6b940482a0e1a471164c74ac7d5894a5088dae5f313))))
(b 120
(b 149
(k 0x4abdc14a97ca47d8ea3270a847c92a6d97a379c2b921e3e894a7ca982b34ef)
(b 131
(b 119
(k 0x82a3c831f46b3cc732c4799263b47547a845ca6c7b)
(k 0x2d8dea8aa4ad879de4d93e91a4d190b14fa2a13e752ad1a11343a24831ad528f9f677bcc43d1e7992a24d3322542559de3d9624d97246529224455c27c9d53ee3))
(k 0x4651aa12e48e96276a022272971a32db)))
(b 92
(b 149
(b 192
(k 0x29f054bce131453e1a829121d48d29676b91117089da3a9f2a60acd13982a4a97a228385cc15073166681a36f7)
(k 0x12f3a51550449a831d0cd4fa3a508235c3634dc8927d7225eef1e4a1029a1df245a3e3c936b9404e13364b11))
(b 131
(b 154
(k 0x46e4a9eb9d134554111d50666ed)
(b 119
(k 0x445de94a16f9222e111f81a23051125549354a16ed)
(k 0x1298d9def944c39e5a88826cef8eaac1c8d240aa682ed1813b51d3bd2688c143850eaaa4a8f8ea37a1a7b9ce246f71d52d4347bc45157c837aa60a2a5112254d1cf2d42ddab7)))
(b 153
(k 0xc550a1e769be18b1177a02bd)
(b 135
(k 0x87d3c94bdc23aa11d4f77cc6ced4045060a0a7058e9057b9da809cf031ce5ba0a62a46314e787c4c314e799a826f9ee5047cd553f44e221f276aa3554fd1382a2aef)
(k 0xeabd0bd81a2644a825b81d63b034460ab9404ed0bd48e229ba0680a4a8aa5e899f249d3753d334953921e0a5bbbce3)))))
(b 85
(b 131
(b 204
(k 0x4dc449065b90e15cbd21d26a90bd1bd529b1d4952c41154f4eaef46de6a3088bbd03798d582a269f)
(k 0xb7445051d4bd1bc89038df2b939d529b2545ba8cb1087ca5c688a7c17ae738c6f20c89545522f4e72ad364a8894f94658cccf3))
(k 0x2f42f5720892f676b91e4f717ab18193343e26d146cc711ae11265b906588934143b62289a0a8aa1a26d7b4138c475e6718fa8aa1a26d7b33689c2ef))
(b 197
(k 0x11d2cc508a1505264a9626e9bc11add949be7da7c112db829f6b9095405ba5088d28c8926cb96895658bcc2e5524a9563bc5b2a4dd3851a1de5e912a316cc725562c5)
(k 0x59c7408d5897d464d9164383a59a7797d27110936f9bc475263a9293bcdf1bdba58a8a9f054b6d7a6685ea84950ea82aa5bab90a33749f384ab4683bd5644a8c95588de07cacc9f6dc4572c5))))))),
(b 141
(b 167
(b 178
(b 119
(k 0x29659916c325cad23c23d6a408f259bd43391e3b83919c8f1a506b9)
(k 0x1addeb92bcb30b54eabea5a827781e4ef16aac1e4fe2a91ab52cc6f9badc1eab528e2a146b97d890ad5b628cad2d4c377b1427572349763c84ebbc552cc791f4db25c8aa42f52356add))
(b 166
(k 0x446528da4337047af58643ad259c15170bb659565193a6390e132ab2f42237f36bbd8723)
(k 0x18a4db0cf52e44fe227d9aca34844fcef9b98a0849fd1155adcb5274c73a4c5919f62431b1a4e93d50b09b55a36859e57aed)))
(b 171
(k 0x82bbc4e57a989ba7d9ea375274152548dde84c34e91baf703fb7d6e639767483496adf1e51b2ed093557a62bb407f6fad5ea8d956638db2653d28cb3354df30dcb19)
(k 0x1056f9daef45ce93fd1b3745e9fe6ea36414d54552344446e6e919423e9570d375de8bb6cf7084c8dee8ea4e8da4a749f67a9be77891bbcf51ea77b6cab46cdf8685a98af548cfb4b616e5)))
(b 149
(b 166
(k 0x394b90b54955b80a52bb3343261e75a367a9765aa02d513b778794057a4ec9d5d96210f5dc8d474056af9)
(b 178
(b 167
(k 0x9d4ed012643bdea5c85cc053a188da42517274f2bd13b47aec429629da025d93b404bb1b721878909de8ab6c9d405eab5)
(k 0x5061f15689d6ef3ed1739416aa38a91e599aa72c0410f8cad4fb80829d2187ad5253354f2f5de75b6cbb176484cd2ec9d39443d21538c24ca02829b2b56d9d68b992f5))
(k 0x7cb6d012f4fb2ecb139427a539c9664d9aa7d9d694a2a749be5da121ca22b215aa0adb354c9335eb19)))
(b 161
(b 178
(b 155
(k 0x2dca7a8bd4a35ab6c48cb55ba1ed13ac3ad5653a8262a1ec30f542db61eadb91a0287af410adf5c94e5e99661a1ec7)
(b 113
(k 0x123659925ca1e5193ad11239b83e4aaf52a5233449d87a1680b340799bc8425ea323455ea518b5a74a71fc4f3161edb)
(k 0x242eb36cc91216398664a1e7b93e8f0ab87a6e7c9371accd30cc94e9a243cc93447cb345eb6d034111543da27c986116bd2044eadd0f3259b251f28790f649a309)))
(b 166
(k 0x84a0ad12f4cd3249085ecdd9a629ea939d67298ed518e13784add0523ceb315a25e887a46b52f59b0b11e849566185ea44222772053b2342d9af9)
(k 0x9d2f59a45c1443e0ac928d01314c70795390f24a62a6e829921972343d6b0b688809aab50b5879230b6693a6187ac3c99245f211ebd2750f087bd53a5e98a2796e51ad4c36dbb4e5)))
(b 165
(b 131
(k 0x1be6dadc42dda6daf4b93544362a3f97a0ab0f324bd85a461218ac3df20ed4ec3cbd2dc7f03da9e424fc65b6b5)
(k 0x87accc33e405940be49d1c576509ca081868485071972942992a50b5e876c3cf9454ff0e58ca4a76c048797a8c93e49a84b905ec85233e505868628fe4fc3dda1511fa9c9f41632795ab6d27))
(b 177
(b 117
k0
(k 0x2c61e9f97aa79427495617adf43cf729cf915a7b9f22f61f174644795a3fa620fe325cc258eeb0286970f28d2376b6c07f53c66027da6262a1e098cb523809f70d15a146ad4c4c532e0274c658ee5))
(k 0x14116a8693a90be4df464ff34413af7435f26f9a212155bdd091726fc04e93ec9dbe50f72a2a5db1ca91176ab24cd))))))⟩,
⟨(b 167
(b 141
(b 117
(k 0x27a499ee77966838447792a4e94a59af44a4b341c95bc93241d3e399dc81)
(k 0x22a45466748c5b4d49d2048b107949da3ba1e77841a6622739fe3fd517badc9f11e409221169929c8f1dcb25e946b106553840a74993b9354a833a8c531ec8b16cb2b3))
(b 156
(k 0xceb308a59a6b110da4a95251aec2f5464c93a5382ccfa732ed52d1)
(b 161
(b 180
(k 0x2cd07aea1abaa2a9ea5f591262ea0c2460e59ae44fcb29792f5466683bdc52646a9848b44a99d86d24d5d1ad473de662a2dd5a53d5265f1d)
(k 0x2ba5dc744ed3f6ea66a385ca469115420ccabb2d5472870e292cda447baecb5574d60bb68c14a4c541525b6893b1d3dee21ee4cb465f29))
(b 166
(k 0x94a8c912655d5451108eda57668ab29a822ae48fc3c23d52b4966539473388b74ed3fceb1115988f2e54276932d7)
(k 0x3cc3cd76a92525d93ed124406b54cd622dd28427cdd5c9e7273acd71295ca86549a2a083750259ae623133b427c835d962518a34a4916885490679a5251ae5ba2d8f659926769d66b8bb35d431d)))))
(b 147
(b 161
(k 0x2a49f154a716aeb1646e94ea511d979523749187a3eb10b216283488f26e912d7)
(k 0xb14549504aace5a4193e53b5cbb0952c51d2d4a779c0d1309f2a4b529de676a270f10f44d728aa3a2c5e68ca22dd))
(b 117
(k 0x1454ac0cbd3fc4fd0680bbc22c7d9e92b0f45473844c0515939ee4f4f73b4e7819fe132891f43eba4bd77a26d12d47b942809464f824d7a6f254b32dcb54dca33449f9794add)
(b 142
(k 0x1f5064aac443d664fa3e4c94a50b4cb92a4b50b37b8de1e6b9899161023cccca922562dd)
(b 112
(b 149
(k 0x8bbbcb14bd0f1c71522d130a93e87b539171f14e54a6e16d6289853b9da26b91733)
(k 0x87a551f4b5153ad333445e8b23e8529988b065458fac95391222d6a4c9d2ef028cb2ef2f91668a5a264d122d4e4092ad7))
(b 113
k0
(b 102
(k 0x13d43da6f327a22a265890e53bbc838fa509a64596240a26d70b2162c926503254a70da3e94e45902a144dae20eed14e5bbbd1540cb1699526882c8fa45af4812a5bb1f)
(k 0x2c93e5b9421da5a4ab5cd12f4a7)))))))),
(b 135
(b 161
(b 103
(k 0xa8a344a6a253a2a7d43ce930454e3a9785da39828a9d271)
(k 0x24c24cb138845926a72a4fa4f88b2a44a5062d9828a8ae3d916a72e4a34497451a5649986748ad27cb328c4a53e3ea4e3a8d1613c835c74b371824e3b335151b3e50e99))
(b 111
(k 0x262ff51c894652b3a45197a7492a95932719131b0bd468f2349130322a5991a3e8de9593212947c752af906f4a94a598da1c90e349130f)
(k 0x3cd1b45412b3387932389d281a2626483235f244b9c388fa46a263c8ba0ba8b3e4514a93e4494ab9)))
(b 149
(b 111
(b 95
(k 0x2225d5952921a8aa228f4642e50f94a2b31)
(b 75
(k 0x1193ecd551d1d2028ec54f911b95a8e1c68f8ea1f29)
(k 0x11147527131889f6719e622a1a1c477264a52363b4309921c1de52a11f4a72e8e94751a44cbc284babb932719725e825e8777974a54748f388fa879131b)))
(k 0x12f14a4c84aa365f014a5313e42a5274bd863e88b264a95e88eca511455454c54aef3844a52a5e91636a3e1294aa2c6d28c9f97894bcd117c9c2b908acfdea8e88aa54b32a48d29632d9))
(b 147
(b 161
(k 0x11d3e93a389daf90b94e8452a5323eaf495a5e4ca3a22ac44151551d72978979de565197a23d571b4a71f4a98e986a5)
(k 0x2c423ab17987accd1d6caf423abd769e6679863e97212a5cb3d1d225192947d58a271b1294c83bc756289c0c254ee898296524c8fa46c75135c9b2f9))
(k 0x2c488a3ab94050f364f5))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x40050100000000000000000000000000000000, 0x40000000000000000000000000820820821a00c2082000000000000000000000000000) :=
(b 181
(b 103
worker0.2.1.1.2
(b 79
worker3.1.2.2.2
worker2.1.1.1.2))
(b 187
(b 97
worker0.1.2.1.1
(b 103
worker3.2.1.1.1
worker2.2.2.1.1))
(b 193
(b 103
worker2.2.1.2.2
(b 91
worker1.2.2.1.2
worker2.2.1.1.2))
(b 103
(b 205
worker3.2.2.1.2
worker2.1.2.2.1)
worker3.2.1.2.2))))

private theorem closed1 : ClosedState 279 (0x40040500000000000000000000000000000000, 0x40000000000000000000000000000000821b00c2082000000000000000000000000000) :=
(b 157
(b 131
worker1.2.1.1.1
(b 123
worker0.1.2.2.1
(b 135
worker1.2.2.1.1
worker2.2.1.1.1)))
(b 169
(b 117
(b 135
worker2.2.2.1.2
worker3.1.1.2.1)
(b 111
worker1.1.2.1.1
(b 119
worker0.2.1.2.2
worker2.2.1.2.1)))
(b 163
(b 141
worker0.1.1.1.2
(b 117
worker3.2.2.1.1
worker0.2.1.1.1))
(b 181
(b 97
worker0.1.1.2.2
(b 103
worker1.2.1.2.2
(b 91
worker1.1.2.2.1
worker3.1.2.2.1)))
(b 175
(b 141
(b 97
worker2.2.2.2.2
worker3.1.2.1.2)
(b 117
worker1.1.2.2.2
worker0.1.2.2.2))
(b 187
(b 97
worker0.2.2.1.1
worker3.1.1.1.1)
(b 193
worker1.1.2.1.2
(b 199
worker1.1.1.1.1
worker1.2.2.2.1))))))))

private theorem closed2 : ClosedState 279 (0x2040040110000000000000000000000000000000, 0x40000000000000000000000000000000821b04c2082000000000000000000000000000) :=
(b 123
(b 113
worker3.2.1.2.1
(b 111
worker1.2.1.2.1
worker2.1.1.1.1))
(b 135
worker2.1.1.2.1
(b 111
(b 141
worker0.2.2.2.1
worker1.1.1.2.1)
(b 107
worker2.2.2.2.1
worker3.1.2.1.1))))

private theorem closed3 : ClosedState 279 (0x80040040110000000000000000000000000000000, 0x40000000000000000000000000000020821b04c2082000000000000000000000000000) :=
(b 141
(b 111
worker0.1.1.2.1
worker3.1.1.1.2)
(b 125
(b 107
worker1.2.2.2.2
(b 117
worker0.2.2.1.2
worker2.1.2.2.2))
(b 129
worker2.1.2.1.1
(b 117
(b 155
worker0.2.2.2.2
(b 169
worker3.2.2.2.2
worker3.1.1.2.2))
worker1.1.1.2.2))))

private theorem closed4 : ClosedState 279 (0x2000040040110000000000000000000000000000000, 0x40000000000000000000000000000820821b04c2082000000000000000000000000000) :=
(b 91
(b 123
worker3.2.2.2.1
(b 117
worker0.2.1.2.1
worker1.1.1.1.2))
(b 103
worker0.1.1.1.1
(b 97
worker2.1.2.1.2
(b 67
(b 111
worker2.1.1.2.2
worker1.2.1.1.2)
(b 85
worker0.1.2.1.2
worker3.2.1.1.2)))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1
  · exact close_prescribed hq (not_goal ha) closed2
  · exact close_prescribed hq (not_goal ha) closed3
  · exact close_prescribed hq (not_goal ha) closed4

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3.result
